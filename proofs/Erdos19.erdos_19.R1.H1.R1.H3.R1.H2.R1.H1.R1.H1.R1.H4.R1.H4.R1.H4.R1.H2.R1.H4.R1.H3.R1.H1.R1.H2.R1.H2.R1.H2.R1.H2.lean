import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2` (L_4 != K_6, |W_0| = 0, |W_1| = 4, 9 isomorphism classes).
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

namespace E19NonK6_H2
open Finset E19CertV2 E19K6Bridge E19RootBridge E19NonK6
open scoped Classical

-- Class 9 (ncands=44, norbs=8, nauts=4)
private def l4_9 : List Nat := [0xf,0xf0,0x701,0x1811,0x922,0x1242]
private def cands_9 : List Nat := [0x412,0x482,0x114,0x214,0x414,0x224,0x424,0x1024,0x144,0x444,0x844,0x184,0x284,0x484,0x884,0x1084,0x1104,0xa04,0xc04,0x1404,0x118,0x218,0x418,0x228,0x428,0x1028,0x148,0x448,0x848,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0xc08,0x1408,0x1420,0xc40,0x1180,0xa80,0xc80,0x1480]
private def compat_9 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xfffffbfffec else 0x3ff7fffdffc) else (if i < 3 then 0xfffffeef6e3 else (if i < 4 then 0xfffffddefc3 else 0xfffffb3dda2))) else (if i < 8 then (if i < 6 then 0xfffff7def17 else (if i < 7 then 0xfbffef3dd0f else 0xfbffdf67f1f)) else (if i < 9 then 0xffffbfef0fb else (if i < 10 then 0xf7ff7f3d8af else 0xf7feff9b8ff)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xeffdffe06fb else 0xdffbffd07d7) else (if i < 14 then 0x3ff7ff305ad else (if i < 15 then 0x9fefff903ff else 0x6fdfff6077f))) else (if i < 19 then (if i < 17 then 0xefbfff6767b else (if i < 18 then 0xdf7fff9abd7 else 0xb6ffff199af)) else (if i < 20 then 0x79ffff25d2f else (if i < 21 then 0xffbdb8ffffb else 0xff7bf0ffff7))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfcf768fffee else 0xff7bc5fffdf) else (if i < 25 then 0xf8f743fffbf else (if i < 26 then 0xf99fc7fff7f else 0xffbc3effeff))) else (if i < 30 then (if i < 28 then 0xf4f62bffdff else (if i < 29 then 0xf66e3fffbff else 0xef81beff7ff)) else (if i < 31 then 0xdf41f5fefff else (if i < 32 then 0x3cc16bfdffd else 0x9e40fffbfff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0x6d81dff7fff else 0xed9d9eeffff) else (if i < 36 then 0xde6af5dffff else (if i < 37 then 0xb4666bbffff else 0x78974b7ffff))) else (if i < 41 then (if i < 39 then 0x79ffcf7ff3f else (if i < 40 then 0xb6fe7fbf9ff else 0x6f9dffe77ff)) else (if i < 42 then 0x9f6bffdafff else (if i < 43 then 0x16e7ffb9ffd else 0x29d7ff75ffd))))))
private def modes_9 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[0,1,2,3,4,5]]
private def badCols_9 : List (List Nat) := [[0xfffffffffff,0xffcedff3b7f,0xfff127fc49d,0x7dd37974de7,0xbee5eab97ab,0x0,0x0],[0xfffffffffff,0x3fffffffff,0xfff127fc49d,0x7dd37974de7,0xbee5eab97ab,0x0,0x0],[0x3fffffffff,0xfc3fff0ffff,0xffcedff3b7f,0xfff127fc49d,0x7dd37974de7,0xbee5eab97ab,0x0]]
private def auts_9 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,6,5,7,9,8,10,12,11],[0,1,3,2,4,6,5,7,9,8,10,12,11]]
private def chkMode_9 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x3 0xffffc 0x3ffff00000 0x70001d 0x40038000e0 0x801c000700 0xf03e000f802 0x10424110904 0x20840a21028 0xcf0894c2253 0x69910064400 0x96602098080 badCols_9 m U b0 b1 b2
private def c9_0 : Cert := .s 0 0x186700080b0 0x26243825112 0x7f5a3025020 [(20,.s 0 0x192580080b0 0x26243821112 0x7f00b125020 [(31,.s 0 0x180108080b0 0x24082021110 0x3c002925020 [(35,.s 0 0x4802000190 0x18080008030 0x1c80010c100 [(12,.c 1 0xc002001080 0x10880001110 0x18802100090)])]),(32,.c 1 0x980081090a0 0x600b829102 0xe1031200b0),(35,.s 0 0x80a00008192 0x620b001030 0xc6803104102 [(39,.s 0 0x92a02000090 0x8a200101122 0x18801105030 [(15,.c 1 0xe003000110 0x800008032 0x6803108100),(38,.c 1 0x4a00000112 0x18200001030 0x18800104102)]),(40,.c 0 0x1280a001090 0x6009001122 0x54801104110)]),(43,.c 1 0x890580000b0 0x20043821110 0x2901a1250a0)]),(21,.s 0 0xa611322d080 0x98680208122 0x3e623025030 [(27,.s 0 0x8000a2290a0 0x90620208112 0x50728025030 [(38,.c 1 0x24008229020 0x10620208112 0x50728025030),(41,.c 0 0x906022080a0 0xa0008208102 0x30628000030)]),(36,.s 0 0xa400222d080 0x90620200112 0x35622025010 [(5,.c 0 0x9062020c010 0xa4002200122 0x35622000110)]),(42,.s 0 0x10630208090 0x6003221100 0x56622021010 [(5,.c 0 0x10610208010 0x6023200120 0x56603000110)])]),(27,.s 0 0x2484a00d080 0x10608829122 0x34f600200b0 [(42,.s 0 0x1062a009090 0x4848829100 0x54e20020010 [(5,.c 0 0x10622008010 0x4848008120 0x54c60000110)]),(43,.c 0 0x20442024090 0x80848801130 0xa0d20824100)]),(35,.s 0 0x84802009180 0x106a0009032 0x94e21004110 [(37,.c 0 0x1280000d000 0x4a0000011a2 0x588200000b0),(39,.s 0 0x80200d082 0x18681009120 0x18e200000b2 [(38,.c 0 0x1860000d000 0x4880001122 0x1ce20000110),(43,.c 0 0x8422000090 0x80800001130 0x88c21004100)]),(42,.s 0 0x4a00008190 0x10621001030 0x54c20000120 [(25,.c 0 0x802008100 0x10020009030 0x50820000110)])]),(43,.c 1 0x890500000b0 0x20443825110 0x295320250a0)]
private def c9_1 : Cert := .s 0 0x2620e101480 0x12888a19822 0x34924b18890 [(24,.s 0 0xa0a40218480 0xc0405309822 0x60d641100b2 [(40,.s 0 0x10840200410 0x451010b2 0x509043000a2 [(41,.c 0 0x10000200490 0x20005000032 0x30001300400)])]),(30,.s 1 0x86442000410 0x1104c018832 0x5340a118c00 [(7,.c 1 0x90044100092 0x2448000c10 0x43404100482)]),(34,.s 0 0x20408009410 0x4808a090a2 0x65d80200090 [(11,.s 0 0x20488000410 0x4888a00822 0x65d00200810 [(7,.s 0 0x20500000090 0x80008a00c12 0xe1480a00402 [(35,.c 0 0x400000492 0x80808000810 0xc0c80000402)]),(43,.c 0 0xa0400200410 0x80808a00820 0x21d00800810)]),(43,.s 0 0xa0400201400 0x81008a000a0 0x21508001090 [(35,.c 0 0x80400000480 0x80808001020 0xc00000410)])]),(36,.s 0 0x91202218c00 0xa4004b09022 0x35024111810 [(7,.s 0 0x90200a00490 0x20204101012 0xb1000b01c00 [(29,.c 0 0xa0000200480 0x81000a01002 0x21020001090)])]),(42,.s 0 0x6202000490 0x10a0ca19830 0x56800b18c00 [(29,.c 1 0x40808219080 0x600a809420 0x6822210490)]),(43,.c 0 0x80802a10c00 0xa000c3010a0 0x20920910890)]
private def r9_0 : Cert := .s 0 0x48250a18090 0x26247025032 0x6e1a3a35000 [(8,c9_0),(10,c9_1),(11,.s 0 0xa2bd0000090 0x82685920822 0x61c44120032 [(21,.s 0 0x8310200890 0x2620f020030 0x6f083220800 [(1,.s 0 0x8310200090 0x22606020032 0x2b403220800 [(27,.c 0 0x602220022 0x24008200880 0x245000200b2),(38,.c 1 0x24600220000 0x9014200822 0x9710020810)]),(34,.s 1 0xa4400200010 0x80192008a0 0x695900000b0 [(17,.c 2 0x1489020800 0x48199200080 0x49000200810)]),(43,.c 0 0xa0003220080 0x8901c200820 0x29111020810)]),(25,.s 0 0xa09c2000010 0x8909c000822 0x69958100810 [(17,.c 0 0x80042120010 0x805c000812 0xc9198120800)]),(27,.s 0 0x803408000b2 0x24a48020810 0xe4800920022 [(34,.c 1 0xe4848000080 0x408820822 0x24d400200b2)]),(38,.c 1 0x68644120010 0x4a50800832 0x25d94120800),(39,.c 1 0xaaac0000080 0x82685920822 0x20d441200b2)]),(20,.s 0 0x19358018090 0x26243821032 0x7f00b13d000 [(31,.s 0 0x18010818090 0x24082021030 0x3c002935000 [(35,.c 1 0x18800018090 0x4082001030 0x480211d080)]),(35,.s 0 0x92a0201c000 0xca2091010a0 0x588001180b0 [(1,.s 1 0x18a00010092 0x620b001030 0x6803114082 [(15,.c 1 0xe00b008000 0x808008032 0x6803100010)]),(38,.c 0 0x1820001c010 0x4a08001030 0x5c800110000)]),(43,.s 0 0x80042125020 0x9059811080 0x891181300b0 [(41,.c 1 0x89018010090 0x20003800030 0x2901b110080)])]),(27,.s 1 0xc0848219080 0x2400a82d022 0x24962234090 [(33,.c 0 0xa00a10092 0x24208021030 0x64800a34002),(34,.c 1 0xc4848209080 0x2040882d022 0x24d40224090),(40,.s 0 0x10842200090 0x20048821032 0x70908225000 [(38,.c 1 0x24048221000 0x10840a00032 0x50908025010)])]),(34,.s 0 0x2045002d090 0x84840a00032 0xe5d80225000 [(24,.s 0 0x805102280a2 0xa0841209010 0x60c40024032 [(39,.s 0 0x88500209080 0xa0840208032 0x28c41005010 [(17,.c 0 0x80040228082 0x8441200000 0x88500020012)])]),(39,.s 1 0xa4440025010 0x8040a080b2 0x2858022d080 [(35,.c 0 0x8400009090 0x84880000032 0x8cc00005000)])]),(35,.s 1 0xdaa80018000 0x86287005022 0x1482301d010 [(7,.c 1 0x9aa80000082 0x822a5001010 0x40824004092)]),(36,.s 0 0x91002218080 0xa4004a2d022 0x35024035010 [(30,.c 0 0x11042018090 0x84044020032 0x9500003c000),(33,.c 0 0x200210090 0x24204825032 0x25004235000)]),(40,.c 0 0x26153025090 0x18044a00032 0x7e083a25000),(43,.c 0 0x88150a10080 0xa0007225020 0x28063834010)]
private def c9_2 : Cert := .s 0 0x9a290a18c08 0xa26e2025049 0x78402b3d805 [(8,.s 0 0x9b39800c008 0xa26c2821109 0x3943a129041 [(21,.s 0 0xa060222d001 0x99098200100 0x3953a025041 [(37,.c 1 0x58010208001 0x2200022d100 0x32130025041),(42,.c 0 0x10610228001 0x4000a201100 0x50622020141)]),(35,.s 0 0x82a8000c109 0xca68a001008 0x48c22100141 [(40,.c 0 0x1280a005009 0x4a088001108 0x58800100041)]),(42,.c 0 0x12618029009 0x4204a801108 0x50622120041)]),(26,.s 0 0xa2286025409 0x9a0c0a18848 0x79104a3d805 [(35,.c 0 0x92a8201cc09 0x8a284001048 0x58800019805)]),(27,.s 0 0x90a02a18c09 0xa0068225048 0x7080893d805 [(32,.s 0 0x90002a18409 0x80408321808 0x10500938041 [(2,.c 0 0x1040a029401 0x80008a09040 0x90500a20005)]),(34,.c 1 0x60408025409 0x80848a09048 0x80c00a2cc05)]),(32,.s 0 0x82502020409 0x9a000a18848 0x18402b38c05 [(12,.s 0 0x82502001001 0x9a000a00440 0x18402b01405 [(16,.c 0 0x82102010401 0x8a000a01000 0x8100b10041)])]),(35,.c 0 0x92a8201cc09 0x8a6a0001048 0x58c00119805),(36,.c 0 0x90202a18409 0xa0460325048 0x3140093d805)]
private def r9_1 : Cert := .s 0 0x12a8aa18c08 0x224ec125048 0x71d04b3d804 [(0,c9_2),(1,.s 0 0x1b21a01cc08 0x264492010a 0x1953c138842 [(2,.s 0 0x240e025402 0x1a068a09040 0x19504a28006 [(28,.c 0 0x2245222d000 0x10260a00042 0x32622025044),(33,.s 0 0x9208200404 0x20004a25002 0x2900c025044 [(35,.c 0 0x808005404 0x820c001002 0x8a00000044)]),(35,.c 1 0x1a40a00d400 0x82c009042 0x2c02004406),(41,.c 1 0x18008a08402 0x2242e008040 0x23402a00406)]),(12,.s 0 0x1a20aa11400 0x391c001102 0x19930b10040 [(34,.c 0 0x8418001400 0x808a01142 0x9d00200040)]),(21,.c 0 0x1921a218c00 0x2240422c102 0x3b538034840),(35,.c 0 0x1280a01cc08 0xa60c00010a 0x18e20118840),(41,.c 0 0x1b21a018c08 0x2240c80010a 0x39434118840)]),(8,.s 0 0x99318208008 0xa2442a25108 0x3b43a12d040 [(31,.s 0 0x18010a08008 0x20482225108 0x38402925040 [(35,.c 0 0x840200d008 0x10880001108 0x18c02100040)]),(35,.c 1 0x1a60a009008 0x80828009140 0xc2e02104108),(42,.s 0 0x12018209040 0x264a821108 0x50602320048 [(29,.c 0 0x201a029008 0x42008a01108 0x40022220040)])]),(28,.c 0 0x92290a18808 0xa26e2025048 0x70402b35804),(39,.s 0 0x9a282a18808 0xa24e4125048 0x38504b3d804 [(35,.c 0 0x92a8201c808 0x8a6a4001048 0x18c00119804)]),(43,.s 0 0x8100a214c0c 0xa0444b21008 0x2152c131844 [(35,.c 0 0x80802014c08 0x8042c001048 0xc20110844)])]
private def r9_2 : Cert := .s 0 0x82802890183 0x9a6240c1400 0x59fa0850507 [(20,.s 1 0x9a282800503 0x83b90011080 0x41912950583 [(19,.c 0 0x10a12080401 0x8000981102 0x59990101001),(38,.s 0 0x4310001400 0x10880811103 0x54810950401 [(36,.c 0 0x10200011401 0x4000901102 0x15000110001),(39,.c 1 0x18b80010001 0x4280801102 0x4900111001)])]),(21,.s 0 0x80112280583 0x986242c1000 0x596a2040507 [(16,.s 0 0xca390210000 0x82286001403 0x48022250403 [(36,.c 0 0x80202210403 0x84024201000 0x5020010003),(38,.c 1 0x4010210003 0x8224241400 0x483b0050403)]),(37,.c 0 0x12130001481 0xa004241102 0x58020240405),(38,.c 1 0x4010201001 0x18624240502 0x597b0041405)]),(28,.s 0 0xc2292800186 0x92680011001 0x50422850107 [(19,.c 0 0x412081001 0x10220880102 0x506a2001005),(38,.c 1 0x14010011001 0x620841102 0x506b0050005)]),(38,.c 1 0x14800811001 0x8624041502 0x59fa0850405)]
private def r9_3 : Cert := .s 0 0x10602220489 0x24900a0012c 0x34f00122505 [(16,.s 0 0xb12210409 0x24004a20028 0x24914132001 [(36,.c 2 0x1000912020 0x206820421 0x4322009),(37,.s 0 0xa110a10008 0x22804020029 0x28800b32001 [(10,.c 0 0x22900010409 0x2004a00028 0x20900b12001)]),(39,.s 0 0x8300a10008 0x20006220029 0x28002932001 [(35,.c 1 0x4a00010009 0x8206000028 0x8802112001),(38,.s 0 0x8300a10008 0x24004220028 0x2c000932000 [(0,.s 1 0x24300010009 0x8204a00028 0x8100b12001 [(17,.s 1 0x8200010001 0x4204922000 0x4104130001 [(21,.c 1 0x8000210001 0x4000222000 0x4000030001)])])])])]),(26,.s 0 0x18202a00428 0x20804202089 0x399008000a5 [(17,.s 0 0x12202020081 0xa204a02000 0x19100a20005 [(38,.c 1 0x4004220001 0x18200a02000 0x19304020005)]),(37,.s 0 0x22800000489 0x1a004802028 0x389008000a5 [(21,.c 1 0x38000202081 0x2004202420 0x22100000485)]),(38,.s 0 0x24a00200408 0x10004a02029 0x35900800025 [(39,.c 1 0x34800a00009 0x8204202028 0x18b00800025)])]),(28,.c 0 0x106102200a9 0x26002a02108 0x36602120125),(36,.s 0 0x10602222421 0x24000b02180 0x354001200a5 [(3,.c 2 0x1000902100 0x10402800581 0x10600102409)]),(37,.s 1 0x1a000222028 0x20900a02181 0x229001200ad [(10,.s 0 0x22900000489 0x12000802028 0x309001000a5 [(21,.c 0 0x10100202481 0x22000202020 0x32000000405)])]),(39,.s 1 0x18602220009 0x24900a0012c 0x24f02122105 [(7,.c 0 0x20900222081 0x18600a02108 0x38e0012000d)])]
private def r9_4 : Cert := .s 0 0x80802a94101 0x9901428002a 0x1981091010d [(7,.s 1 0x9aa10000089 0x8260490410a 0x1c14104085 [(21,.c 0 0x82610004081 0x9a204200102 0x19400204005)]),(33,.s 0 0xa00a90101 0x901428002e 0x981091410d [(38,.s 0 0x4210304008 0xa0481012b 0x5800b14105 [(39,.c 1 0x8a00810109 0x420420402a 0x4800b14105)])]),(34,.s 0 0x80400204029 0x84810a8010a 0x5c10080025 [(39,.s 0 0x88400284028 0x80800a80103 0x8c0000002d [(38,.c 1 0x8400204009 0x4800a0012a 0x4c00004105)])]),(37,.s 0 0x1a010a10008 0x280400012b 0x18800b14101 [(2,.c 0 0x12810004001 0xa004a00022 0x18810a00005)]),(38,.s 1 0x4800a10109 0x1901420002a 0x19810914101 [(2,.c 1 0x18004204001 0x4810a00022 0x5814004005)])]
private def r9_5 : Cert := .s 0 0x80810a10409 0xa600622002a 0x66802970001 [(36,.c 0 0xa0002210409 0x84004b2002a 0x25004130001),(39,.c 1 0x88800a10009 0xa600622002a 0x26802930001)]
private def r9_6 : Cert := .c 0 0x20006280501 0x19010a8002a 0x7901410010d
private def r9_7 : Cert := .s 0 0x10012200429 0x24004a0018a 0x740141000a5 [(39,.c 1 0x180042000a9 0x24002a0010a 0x240061000a5)]
private def orbs_9 : List (Nat × Nat × Cert) := [(4,0x400010,r9_0),(6,0x9000240,r9_1),(12,0x60001800,r9_2),(13,0x80002000,r9_3),(14,0x30000c000,r9_4),(16,0xc00030000,r9_5),(19,0x30000c0000,r9_6),(40,0x30000000000,r9_7)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_9 : checkModesOk l4_9 cands_9 modes_9 badCols_9 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_9 : checkVmCompatOk cands_9 0x0 0x3 0xffffc 0x3ffff00000 0x70001d 0x40038000e0 0x801c000700 0xf03e000f802 0x10424110904 0x20840a21028 0xcf0894c2253 0x69910064400 0x96602098080 compat_9 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_9 : checkCandsComplete l4_9 cands_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_9 : checkAutsOk l4_9 cands_9 auts_9 orbs_9 = true := by decide
private lemma nodup_9 : cands_9.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_9 : chkMode_9 1 (((1 <<< cands_9.length) - 1) - (((1 <<< cands_9.length) - 1) &&& foldOrbs orbs_9 0)) 0xa40142000ab 0x88603a40f08 0x486161406a7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_0 : checkCertG chkMode_9 compat_9 0x10 0xfffffb3dda2 6 r9_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_1 : checkCertG chkMode_9 compat_9 0x40 0xfbffeb3dd0f 6 r9_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_2 : checkCertG chkMode_9 compat_9 0x1000 0xdffb6bd0587 6 r9_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_3 : checkCertG chkMode_9 compat_9 0x2000 0x3ff16b305ad 6 r9_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_4 : checkCertG chkMode_9 compat_9 0x4000 0x9fe16b901af 6 r9_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_5 : checkCertG chkMode_9 compat_9 0x10000 0xef816b6042b 6 r9_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_6 : checkCertG chkMode_9 compat_9 0x80000 0x79016b0052f 6 r9_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_9_7 : checkCertG chkMode_9 compat_9 0x10000000000 0x6c016b005af 6 r9_7 = true := by decide
private lemma orbs_ok_9 : checkOrbsG chkMode_9 compat_9 ((1 <<< cands_9.length) - 1) orbs_9 = true := by
  change checkOrbsG chkMode_9 compat_9 0xfffffffffff [(4,0x400010,r9_0),(6,0x9000240,r9_1),(12,0x60001800,r9_2),(13,0x80002000,r9_3),(14,0x30000c000,r9_4),(16,0xc00030000,r9_5),(19,0x30000c0000,r9_6),(40,0x30000000000,r9_7)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0xfffffffffff - 0x10) &&& compat_9 4) = 0xfffffb3dda2 by decide, orb_ok_9_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x400010)) = 0xfffffbfffef by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffbfffef &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0xfffffbfffef - 0x40) &&& compat_9 6) = 0xfbffeb3dd0f by decide, orb_ok_9_1, Bool.true_and]
  rw [show (0xfffffbfffef - (0xfffffbfffef &&& 0x9000240)) = 0xffff6bffdaf by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffff6bffdaf &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0xffff6bffdaf - 0x1000) &&& compat_9 12) = 0xdffb6bd0587 by decide, orb_ok_9_2, Bool.true_and]
  rw [show (0xffff6bffdaf - (0xffff6bffdaf &&& 0x60001800)) = 0xfff96bfe5af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfff96bfe5af &&& (1 <<< 13)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 13) = 0x2000 by decide, show ((0xfff96bfe5af - 0x2000) &&& compat_9 13) = 0x3ff16b305ad by decide, orb_ok_9_3, Bool.true_and]
  rw [show (0xfff96bfe5af - (0xfff96bfe5af &&& 0x80002000)) = 0xfff16bfc5af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfff16bfc5af &&& (1 <<< 14)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 14) = 0x4000 by decide, show ((0xfff16bfc5af - 0x4000) &&& compat_9 14) = 0x9fe16b901af by decide, orb_ok_9_4, Bool.true_and]
  rw [show (0xfff16bfc5af - (0xfff16bfc5af &&& 0x30000c000)) = 0xffc16bf05af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffc16bf05af &&& (1 <<< 16)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 16) = 0x10000 by decide, show ((0xffc16bf05af - 0x10000) &&& compat_9 16) = 0xef816b6042b by decide, orb_ok_9_5, Bool.true_and]
  rw [show (0xffc16bf05af - (0xffc16bf05af &&& 0xc00030000)) = 0xff016bc05af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xff016bc05af &&& (1 <<< 19)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 19) = 0x80000 by decide, show ((0xff016bc05af - 0x80000) &&& compat_9 19) = 0x79016b0052f by decide, orb_ok_9_6, Bool.true_and]
  rw [show (0xff016bc05af - (0xff016bc05af &&& 0x30000c0000)) = 0xfc016b005af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfc016b005af &&& (1 <<< 40)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 40) = 0x10000000000 by decide, show ((0xfc016b005af - 0x10000000000) &&& compat_9 40) = 0x6c016b005af by decide, orb_ok_9_7, Bool.true_and]
  rw [show (0xfc016b005af - (0xfc016b005af &&& 0x30000000000)) = 0xcc016b005af by decide]
  rfl
private lemma no_targets_9 : noTargetsOrbs orbs_9 = true := by decide
private lemma close_cls_9 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 9)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_9 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_9 vm_ok_9 comp_ok_9 auts_ok_9 nodup_9 root_col_9 orbs_ok_9 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_9 Pt]; decide)

-- Class 10 (ncands=44, norbs=5, nauts=8)
private def l4_10 : List Nat := [0xf,0xf0,0x701,0x1811,0x922,0x1224]
private def cands_10 : List Nat := [0x212,0x412,0x242,0x442,0x1042,0x282,0x482,0x1082,0x1402,0x114,0x414,0x144,0x444,0x844,0x184,0x484,0x884,0xc04,0x118,0x218,0x418,0x428,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0xc08,0x1408,0x1140,0xa40,0xc40,0x1440,0x1180,0xa80,0xc80,0x1480]
private def compat_10 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xffffff7ffd8 else 0xfffffeffab4) else (if i < 3 then 0xfdfff7fffc2 else (if i < 4 then 0xf3ffeffeea1 else 0xf6ffbfffe63))) else (if i < 8 then (if i < 6 then 0xdffefffff1a else (if i < 7 then 0x3ffdfff7e15 else 0x6ff7ffffe0f)) else (if i < 9 then 0x777fffffe25 else (if i < 10 then 0xffffffbb1ff else 0xfffffed69fd)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xfefffbf85ff else 0xf3ffefd43f7) else (if i < 14 then 0xf9ffdfcc7ff else (if i < 15 then 0xefff7fe35ff else 0x3ffdffc2bbf))) else (if i < 19 then (if i < 17 then 0x9ffbffc1fff else (if i < 18 then 0xbbbfffc4bff else 0xffef7a3fdff)) else (if i < 20 then 0xffdef63fffe else (if i < 21 then 0xff3dec3fbfd else 0xff3decfffff))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfeef03bf7ff else 0xfdde837fffb) else (if i < 25 then 0xf33d80feff7 else (if i < 26 then 0xf99b83fdfff else 0xf66783fffef))) else (if i < 30 then (if i < 28 then 0xefe07bbbfff else (if i < 29 then 0xdfd0777ffdf else 0x3f306cf7fbf)) else (if i < 31 then 0x9f905feffff else (if i < 32 then 0x6f603ffff7f else 0xee673bbffff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0xdd9ad77ffff else 0xbb19ccdffff) else (if i < 36 then 0x7725acffeff else (if i < 37 then 0xe6efbbff7ef else 0xd9dfd7fdffb))) else (if i < 41 then (if i < 39 then 0xb1bfcfdcff7 else (if i < 40 then 0x727faffeee7 else 0x6ee77ffbf7f)) else (if i < 42 then 0x9ddaffeffdf else (if i < 43 then 0x1bb9ffc7fbf else 0x2775fff7e3f))))))
private def modes_10 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[0,1,2,3,4,5]]
private def badCols_10 : List (List Nat) := [[0xfffffffffff,0xfff39fedf6f,0xfffc61f2793,0x7774a676bff,0xbbb94abffb5,0x0,0x0],[0xfffffffffff,0xfffffffff,0xfffc61f2793,0x7774a676bff,0xbbb94abffb5,0x0,0x0],[0xfffffffff,0xff0fffdfeff,0xfff39fedf6f,0xfffc61f2793,0x7774a676bff,0xbbb94abffb5,0x0]]
private def auts_10 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,2,1,3,4,5,6,7,9,8,10,12,11],[0,2,1,3,4,5,7,6,9,8,10,12,11],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,8,9,10,4,5,7,6,1,2,3,11,12],[0,9,8,10,4,5,6,7,2,1,3,12,11],[0,9,8,10,4,5,7,6,2,1,3,12,11]]
private def chkMode_10 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x1ff 0x3fe00 0xffffc0000 0x1c0603 0x200000 0xf007c0381c 0xf00f801c0e0 0x11108444a00 0x22210880025 0xccc2132954a 0x66642032000 0x99984000190 badCols_10 m U b0 b1 b2
private def c10_0 : Cert := .s 0 0x48907038085 0x2aa25200c02 0x6630807840f [(19,.s 0 0x488070b8080 0xa925200c04 0x421480b840e [(34,.c 0 0x2a104090400 0x8400088884 0x22508000c8a),(38,.c 1 0x4004088c80 0x20924218404 0x20948090882),(41,.c 0 0x1020a8484 0x28825288800 0x2890d02040e)]),(20,.s 0 0x20252100880 0x40104938005 0x6435c030809 [(37,.c 0 0x48104038081 0xa014100800 0x42148138009),(39,.c 1 0x68100138005 0x212900880 0x4034a838085)]),(23,.s 0 0x44100828481 0x28020a58c00 0x6c14807000b [(34,.c 0 0x108808483 0x28000858c08 0x2850805000b),(35,.c 1 0x60800818401 0x4000868c80 0x484807008b)]),(28,.s 0 0x48907038085 0xa815000c02 0x4610007840f [(21,.s 0 0xa112000482 0x48010238805 0x4610007840f [(26,.c 0 0x40014038405 0x6010240c80 0x4600006808f)]),(34,.s 0 0x8004018481 0x2114048c04 0xa500050005 [(1,.c 0 0x8104058084 0xa014000802 0x2500058006),(3,.c 1 0x2104018401 0x414008c88 0x500050881)])]),(30,.s 0 0x8905028085 0xe805240800 0x614006800f [(10,.c 0 0x8845000085 0xa905200c00 0x614004040d)]),(34,.s 0 0x8404000881 0x2a104008406 0x22508040c0b [(16,.s 0 0x810405008c 0xa00c000c02 0x250805040e [(0,.s 0 0x8404010001 0xa000000c80 0x2408040489 [(32,.s 0 0x8100010081 0xa000000c00 0x2500010401 [(3,.c 0 0x100010081 0x400000800 0x500010009)])])])])]
private def c10_1 : Cert := .s 0 0x29a55010402 0xc80586f084 0x65630063482 [(0,.s 1 0x29805a1c401 0x601484b488 0x46c61256081 [(17,.s 0 0x28a72000080 0x1825224001 0x29254060009 [(23,.c 1 0x29800a00001 0x864088 0x860260081),(37,.s 0 0x9805020081 0xa835204000 0x3000264009 [(30,.c 0 0x9844020001 0xa805204088 0x3000260081)])]),(25,.c 0 0x41032009481 0x28810215400 0x69820058009),(33,.c 0 0x4982401a001 0x8a05205480 0x45220049489)]),(3,.s 0 0x2826a0a480 0x2125480c408 0x63a70240000 [(16,.c 0 0x2a26810480 0x1c30200008 0x3602a40480),(17,.s 0 0x826820080 0x21a70204000 0x21254860008 [(37,.c 0 0x1834020000 0x2820244080 0x3050060088)]),(34,.c 0 0x2101480a480 0x200484c408 0x23410040000)]),(21,.s 0 0x29252003482 0x8014a3d004 0x65244878402 [(37,.c 1 0xb010041480 0x4001423d400 0x42044078082)]),(25,.c 1 0x61010061480 0x883001d404 0x8802074082),(37,.s 1 0xa805061080 0x981500c402 0x41470061482 [(16,.c 0 0x9805010402 0xa811041080 0x3420040482)])]
private def r10_0 : Cert := .s 0 0x491164b3081 0x2a21088d604 0x6334c43060b [(11,c10_0),(18,c10_1),(20,.s 0 0x41106532081 0x2825090c204 0x6d35c430209 [(12,.s 1 0x63212801280 0x11c415005 0x2306d10281 [(30,.c 0 0x1144401001 0x2000805284 0x3104500281)]),(37,.c 0 0x49154438001 0xa018004288 0x43104528281)]),(21,.s 0 0x2a212083680 0x491146bd005 0x6334c43860b [(23,.s 1 0x2d00082b480 0x40100a1c401 0x4414803308b [(9,.s 0 0x28000203280 0x49100839001 0x6114823020b [(38,.c 0 0x1100818083 0x20040a08200 0x25148010203)])]),(38,.c 0 0x1104498083 0x2025028c604 0x2535c410603)]),(24,.s 0 0x22210082680 0x401110bc005 0x62348038607 [(36,.s 0 0x410010b2081 0x2220100c604 0x632480b0603 [(28,.c 0 0x4101003a481 0x2011004604 0x43000038207)])]),(29,.s 0 0x9106493083 0x2a20008560c 0x23324410603 [(17,.s 0 0x91064a0081 0xa220884204 0x3304c2420b [(41,.s 0 0x1126420081 0x28020804204 0x2910442020b [(19,.s 0 0x10220a0080 0x2802400420c 0x290044a0202 [(32,.c 2 0x10002400e 0x2200428c 0x20080202)])])]),(23,.s 0 0x1100013483 0x28000805608 0x2912001020b [(38,.c 0 0x1120010083 0x20020804600 0x25100010603)]),(38,.s 0 0x1124410083 0x20220004604 0x25304410603 [(19,.c 0 0x4004090280 0x21100484406 0x25120400682)])]),(34,.s 0 0x9114493083 0x2a01808560c 0x23504410603 [(15,.s 0 0x1104c8a083 0x2801888820c 0x29514400203 [(37,.c 1 0xb104088001 0x8418080288 0x1504408283)]),(23,.c 1 0x29100013401 0x400805680 0x50801228b)]),(35,.s 1 0x63212081680 0x81089f005 0x2a4a01268b [(17,.s 0 0x1012ca0081 0x2281888420c 0x23840420203 [(33,.c 0 0x1800020081 0xa0800420c 0x1200420203)]),(22,.s 0 0x810097085 0x22210489600 0x22a4001460f [(38,.s 0 0x4800080081 0x20a5000c604 0x24250480603 [(16,.c 1 0x4810090001 0x210080684 0xa00410683)]),(42,.c 1 0x40810083001 0x221008568c 0x2a00402683)]),(38,.s 0 0x1840010083 0x20a1080c604 0x25258010603 [(19,.s 0 0x800088280 0x2104808c406 0x25840000602 [(16,.c 1 0x4800000680 0x1808090004 0x1000090682)])])]),(38,.c 0 0x1114490083 0x2025088c604 0x2534c410603)]
private def r10_1 : Cert := .s 0 0x18c4a9001 0x250289b24 0x475b420b01 [(10,.s 0 0x216884d00 0x199a00425 0x443880c4905 [(22,.c 0 0x44d0000421 0x230284504 0x44600484121),(29,.c 0 0x106800421 0x220884d04 0x43000c4921),(30,.c 0 0x144800405 0x5a84d20 0x41000c4905),(34,.s 0 0x948c0500 0x110804c25 0x5000c0125 [(27,.c 0 0x4880c01 0x8800524 0x408080901)])]),(14,.s 0 0x401d6421001 0x290a85124 0x40725da4101 [(18,.s 0 0x296805100 0x431221025 0x44602864125 [(30,.c 0 0x45021001 0x1a05124 0x4004864101)]),(38,.c 0 0x1e4500021 0x230b84104 0x4314c80121)]),(18,.s 0 0x406029025 0x271209900 0x44650060925 [(23,.c 0 0x40c0829001 0xa48920 0x44420061101),(31,.s 0 0x283001100 0x1229825 0x44202068105 [(34,.c 0 0x480009801 0x9124 0x400040901)])]),(20,.s 0 0x256100b00 0x4188929005 0x443d8421b01 [(5,.c 0 0x2c2900300 0x40104529820 0x4430ec28300)]),(23,.c 0 0x41c8029001 0xa09b20 0x44528820301),(29,.c 0 0x41060a1021 0x220081b04 0x4300420b21),(42,.c 0 0x19e081005 0x211281b20 0x40388400b05)]
private def r10_2 : Cert := .s 0 0x880c6480420 0x88c20284845 0x4c0e64442d [(23,.s 0 0xcc0200c21 0xc008844408 0x4cc28240869 [(43,.c 0 0x440a00c21 0x80008804408 0x84400240821)]),(24,.c 0 0x800d0080c01 0x19004424 0xc00010c0861),(28,.c 1 0x88c10200c01 0x1640444c 0x44c06640841),(42,.c 0 0x8086080401 0x888204c2c 0x488006c0821)]
private def r10_3 : Cert := .s 1 0xc0c04b04004 0xfc801021 0xcea704045 [(9,.s 0 0x808a6900200 0xc38301025 0xc0402e00265 [(30,.c 0 0x844101001 0x80800b00224 0x80040c01241)])]
private def r10_4 : Cert := .c 0 0x8822104001 0x808a0300a24 0xc8080004a01
private def orbs_10 : List (Nat × Nat × Cert) := [(7,0x33000012090,r10_0),(8,0x300020100,r10_1),(10,0xc0402,r10_2),(12,0x18c09048,r10_3),(25,0xcc0c6000000,r10_4)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_10 : checkModesOk l4_10 cands_10 modes_10 badCols_10 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_10 : checkVmCompatOk cands_10 0x0 0x1ff 0x3fe00 0xffffc0000 0x1c0603 0x200000 0xf007c0381c 0xf00f801c0e0 0x11108444a00 0x22210880025 0xccc2132954a 0x66642032000 0x99984000190 compat_10 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_10 : checkCandsComplete l4_10 cands_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_10 : checkAutsOk l4_10 cands_10 auts_10 orbs_10 = true := by decide
private lemma nodup_10 : cands_10.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_10 : chkMode_10 0 (((1 <<< cands_10.length) - 1) - (((1 <<< cands_10.length) - 1) &&& foldOrbs orbs_10 0)) 0x11921132001 0xc21704a74 0x1154822421f = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_10_0 : checkCertG chkMode_10 compat_10 0x80 0x6ff7ffffe0f 6 r10_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_10_1 : checkCertG chkMode_10 compat_10 0x100 0x447fffede25 6 r10_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_10_2 : checkCertG chkMode_10 compat_10 0x400 0xcccffec486d 6 r10_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_10_3 : checkCertG chkMode_10 compat_10 0x1000 0xc0cfef04265 6 r10_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_10_4 : checkCertG chkMode_10 compat_10 0x2000000 0xc88a0304a25 6 r10_4 = true := by decide
private lemma orbs_ok_10 : checkOrbsG chkMode_10 compat_10 ((1 <<< cands_10.length) - 1) orbs_10 = true := by
  change checkOrbsG chkMode_10 compat_10 0xfffffffffff [(7,0x33000012090,r10_0),(8,0x300020100,r10_1),(10,0xc0402,r10_2),(12,0x18c09048,r10_3),(25,0xcc0c6000000,r10_4)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0xfffffffffff - 0x80) &&& compat_10 7) = 0x6ff7ffffe0f by decide, orb_ok_10_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x33000012090)) = 0xccffffedf6f by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xccffffedf6f &&& (1 <<< 8)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 8) = 0x100 by decide, show ((0xccffffedf6f - 0x100) &&& compat_10 8) = 0x447fffede25 by decide, orb_ok_10_1, Bool.true_and]
  rw [show (0xccffffedf6f - (0xccffffedf6f &&& 0x300020100)) = 0xcccfffcde6f by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcccfffcde6f &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0xcccfffcde6f - 0x400) &&& compat_10 10) = 0xcccffec486d by decide, orb_ok_10_2, Bool.true_and]
  rw [show (0xcccfffcde6f - (0xcccfffcde6f &&& 0xc0402)) = 0xcccfff0da6d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcccfff0da6d &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0xcccfff0da6d - 0x1000) &&& compat_10 12) = 0xc0cfef04265 by decide, orb_ok_10_3, Bool.true_and]
  rw [show (0xcccfff0da6d - (0xcccfff0da6d &&& 0x18c09048)) = 0xccce7304a25 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xccce7304a25 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0xccce7304a25 - 0x2000000) &&& compat_10 25) = 0xc88a0304a25 by decide, orb_ok_10_4, Bool.true_and]
  rw [show (0xccce7304a25 - (0xccce7304a25 &&& 0xcc0c6000000)) = 0xc21304a25 by decide]
  rfl
private lemma no_targets_10 : noTargetsOrbs orbs_10 = true := by decide
private lemma close_cls_10 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 10)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_10 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_10 vm_ok_10 comp_ok_10 auts_ok_10 nodup_10 root_col_10 orbs_ok_10 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_10 Pt]; decide)

-- Class 11 (ncands=44, norbs=8, nauts=4)
private def l4_11 : List Nat := [0xf,0xf0,0x701,0x1811,0x922,0xa44]
private def cands_11 : List Nat := [0x212,0x412,0x442,0x1042,0x282,0x482,0x1082,0x1202,0x1402,0x114,0x414,0x424,0x1024,0x184,0x484,0x1084,0x1104,0x1404,0x118,0x218,0x418,0x228,0x428,0x1028,0x148,0x448,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1108,0x1208,0xc08,0x1408,0x1220,0x1420,0x1140,0x1440,0x1180,0x1280,0xc80,0x1480]
private def compat_11 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xffffff7ff6c else 0xfffffeffad8) else (if i < 3 then 0xf7ffdfffed1 else (if i < 4 then 0xf3ffbfffe33 else 0xdffefffff0e))) else (if i < 8 then (if i < 6 then 0x3ffdfffbe89 else (if i < 7 then 0x4ff7fff7e07 else 0xdedfffffe26)) else (if i < 9 then 0x757fffdfe11 else (if i < 10 then 0xffffffad9ff else 0xfffffedb1fd)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xfdfffbda3ff else 0xfcfff7c67ff) else (if i < 14 then 0xefff7fe1dff else (if i < 15 then 0x3ffdffd13df else 0x4ff7ffc0fbf))) else (if i < 19 then (if i < 17 then 0xebefffc4dff else (if i < 18 then 0x757fffc22ff else 0xffef6e3fdff)) else (if i < 20 then 0xffdefc3fffe else (if i < 21 then 0xff3dda3fbfd else 0xfedef17ffff))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfd3dd0ff7ff else 0xfc47b1fefff) else (if i < 25 then 0xfbef0fbffff else (if i < 26 then 0xf73d8affffb else 0xf34787ffff7))) else (if i < 30 then (if i < 28 then 0xefe06fbdfff else (if i < 29 then 0xdfd07d7ffef else 0x3f305afbfdf)) else (if i < 31 then 0xbfb07ffffff else (if i < 32 then 0x4f4037f7fbf else 0xeb4727affff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0xde46b57ff7f else 0xbf39dafffff) else (if i < 36 then 0x750592dfeff else (if i < 37 then 0xdcdff5fef7f else 0x747ff3de6ff))) else (if i < 41 then (if i < 39 then 0xe3efafefff7 else (if i < 40 then 0x717f9fdfef3 else 0x4be77fe5fbf)) else (if i < 42 then 0x4ed6fff7f2f else (if i < 43 then 0x3fb9fffbfdf else 0x575ffd3e9f))))))
private def modes_11 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[0,1,2,3,4,5]]
private def badCols_11 : List (List Nat) := [[0xfffffffffff,0xfff3b7f6fb7,0xfffc49f97cb,0x57549e53bff,0x6d6572bfe9d,0x0,0x0],[0xfffffffffff,0xfffffffff,0xfffc49f97cb,0x57549e53bff,0x6d6572bfe9d,0x0,0x0],[0xfffffffff,0xff0fffcfe7f,0xfff3b7f6fb7,0xfffc49f97cb,0x57549e53bff,0x6d6572bfe9d,0x0]]
private def auts_11 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,6,5,7,9,8,10,11,12],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,9,8,10,4,6,5,7,2,1,3,11,12]]
private def chkMode_11 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x1ff 0x3fe00 0xffffc0000 0x1c0603 0x3000e01800 0xc00700000c 0xf00f800e070 0x14109052200 0x21210280091 0xcac22524d26 0x40440000000 0xbfb848391c8 badCols_11 m U b0 b1 b2
private def c11_0 : Cert := .s 0 0x44147108009 0x121ab08e00 0x45305a40721 [(2,.s 0 0x4105108c01 0x41478100604 0x47d65c00a01 [(18,.s 0 0x44664008401 0x214240c04 0x46c60c40801 [(36,.c 0 0x44444008401 0x1014040c04 0x45c60440005)]),(21,.s 0 0x4105108c01 0x40460300604 0x4656d000a01 [(35,.c 0 0x44040008401 0x9200e04 0x44840200205)]),(33,.c 0 0x44460108401 0x209100e04 0x46660400205)]),(22,.s 1 0x41204408401 0x8255000728 0x8158448309 [(38,.c 0 0x44250008401 0x1210400620 0x45048040321)]),(29,.s 0 0x4105008809 0x1220a08600 0x7301a40f01 [(39,.c 0 0x8020008001 0x1221a00e00 0x9300a40601)]),(34,.s 1 0x3604008401 0x821d200f08 0x8510248329 [(23,.c 0 0x4410008401 0x8019040f08 0xc400840329),(38,.c 0 0x4600008401 0x1218200e20 0x7400240321)]),(35,.s 0 0x44840008001 0x819200e08 0x44050240629 [(36,.s 0 0x44041008009 0x1018048a20 0x45801040221 [(10,.c 1 0x41800008001 0x4051008428 0x4858040409)])]),(37,.c 0 0x44147108009 0x212308620 0x4631d040601),(39,.s 0 0x8250008401 0x41219a00e20 0x49040b40221 [(32,.c 0 0x8040108401 0x41010300e00 0x49140200221)])]
private def c11_1 : Cert := .s 0 0x44470020049 0x1212e22224 0x557e8a00225 [(18,.s 0 0x21294820004 0x44472422001 0x65660040065 [(3,.s 0 0x10452422009 0x41230a20020 0x51602e42001 [(31,.c 0 0x402422009 0x41000260020 0x41482442001),(41,.c 0 0x60462000009 0x20002662000 0x40420860021)]),(21,.c 0 0x444e4020001 0x30002222004 0x74462040061),(40,.s 0 0x10406c20001 0x41070020004 0x51462440021 [(33,.c 1 0x50440020001 0x222420004 0x40640040025)])]),(20,.s 0 0x44155020009 0x1218a22224 0x55305b00261 [(31,.s 0 0x44080020001 0x1001222224 0x45000302205 [(3,.c 0 0x1120009 0x41000302220 0x41081020221)]),(41,.s 0 0x2000d120009 0x60040302204 0x40149820221 [(38,.c 1 0x64040020001 0x8a22224 0x44040b00221)])]),(24,.s 0 0x40470020009 0x1211a22224 0x51620e02245 [(31,.c 1 0x41001020001 0x40062222c 0x481402209),(41,.c 1 0x60460020001 0x122222c 0x40460e0220d)]),(26,.s 0 0x2005c020001 0x61030202224 0x51068420261 [(34,.c 0 0x14022041 0x21410220224 0x3140c002201)]),(41,.c 1 0x6404a020001 0x2042260220c 0x568c20229)]
private def c11_2 : Cert := .s 0 0x24004104c49 0x61208b00624 0xc7a04a04b21 [(12,.s 0 0x60604001409 0xa0208200764 0xc0c00301361 [(14,.s 1 0xc604005001 0x20c20434c 0xc00301349 [(41,.s 0 0x24004105001 0x2800830030c 0xc804204309 [(34,.s 0 0xc404001001 0x28004204204 0x24408000305 [(3,.c 0 0x20400001009 0x20000004000 0x408001001)])])]),(38,.c 0 0x64600001401 0xa0208200764 0xc4c00300361),(39,.c 0 0x28208001401 0x60600200620 0x48408100241)]),(16,.s 0 0x60400110449 0x21208b00c24 0xc3e00a10125 [(14,.s 0 0x20404110009 0x21208b04004 0x3e00a14101 [(6,.c 1 0xae04010001 0x1a0ca04004 0x1400b14041),(39,.c 1 0x28400110001 0x21200b04000 0x1608810001)]),(26,.c 2 0x80400210164 0x200c200825 0xa2008100d41),(39,.c 1 0x68400110401 0x21208b00c00 0x41600a10061)]),(34,.s 0 0x4604004449 0x120ca04e24 0x87400a00325 [(39,.s 0 0x8200004441 0x21608004e00 0x29400800221 [(21,.c 1 0x20400004401 0x8008204e00 0x8400200261)]),(41,.c 0 0x24004804c01 0x2040020062c 0x6408004b09)]),(39,.c 0 0x28008100441 0x61200304e00 0x49208a00221)]
private def c11_3 : Cert := .s 0 0x10400913401 0x8011104e0c 0x9841005236d [(26,.s 1 0x43404015401 0x80014044724 0xd0400151361 [(11,.s 0 0x40404110001 0x1010102a04 0xc1400052365 [(40,.c 0 0x10004100801 0x41410100204 0x51400040b21)]),(13,.c 0 0x2004102401 0x41410101404 0xc3400043161)]),(32,.s 1 0x43400101401 0x8010102f0c 0x4850000332d [(6,.s 1 0xa110004c01 0x41410002604 0x41500104a41 [(12,.c 0 0x40400101441 0x8010106604 0x48510001205)]),(14,.c 1 0x3400101001 0x801010430c 0x851000130d),(43,.s 0 0x100100c09 0x1410102604 0x81500002a01 [(12,.c 0 0x80000101401 0x41010260c 0x80500002209)])]),(35,.s 0 0x41001045468 0x10010016405 0x51801053021 [(9,.s 0 0x4801005801 0x41810000224 0x55001004a61 [(3,.c 1 0x41800001801 0x811004228 0x10010001a09)]),(11,.s 0 0x44801000049 0x10810012804 0x54001052025 [(36,.s 0 0x14010000849 0x41011042024 0x55801040821 [(16,.c 0 0x40010010049 0x1011040824 0x41800050025)])]),(38,.c 0 0x44010004441 0x1010043424 0x45800045021)]),(36,.s 1 0x51400112401 0x8011104e0c 0x9841005236d [(38,.c 1 0x45000104c01 0x410102604 0x84400046b61)]),(37,.s 0 0x10400112449 0x44011104424 0x56401056021 [(9,.c 1 0x46011004001 0x41000022c 0x54401104249)]),(38,.s 0 0x44400901401 0x10102e04 0xc4400042365 [(14,.c 0 0x4000905001 0x410100204 0x4400044341)]),(42,.s 0 0x40010811401 0x8011002f0c 0x5800011234d [(18,.s 0 0x48010811001 0x18010002c04 0x50000050d41 [(3,.c 0 0x40000801409 0x10010012c00 0x50000853001)])])]
private def r11_0 : Cert := .s 0 0x60464111409 0x21201b06e04 0xc1660a53365 [(15,c11_0),(17,c11_1),(22,.s 0 0x643d5005401 0x2029840260c 0xc4105444369 [(16,.s 1 0x41284410401 0x82dd00442c 0x8805845014d [(41,.c 0 0x60044010409 0x28009044524 0x48048450105)]),(36,.s 1 0x45185004401 0x80d440260c 0x8c15104436d [(27,.c 1 0x45004404401 0x800c00460c 0x8c000400369),(40,.c 1 0x51004400401 0x805500462c 0x1805044030d)]),(39,.s 0 0x282d8003401 0x60291044620 0x58008442241 [(32,.c 0 0x60150001401 0x28010006620 0x48100402241)]),(40,.c 0 0x40245005409 0x214044724 0x50001441321)]),(25,.s 0 0x243d0004c09 0x61292a02620 0x47108a44b21 [(6,.s 0 0x44350011401 0x212206640 0x4610a050241 [(11,.c 0 0x44042010041 0x121aa02a00 0x45340a52201),(23,.c 0 0x44050810401 0x12006640 0x4404a050241),(36,.c 0 0x44050010441 0x1012006600 0x4514a050201)]),(12,.s 0 0x303d8001401 0x64292206408 0xd4108244129 [(9,.s 0 0x642d0005001 0xa0292200320 0xd4108204321 [(3,.c 0 0x202d2001009 0xe0290204220 0xd010a001201)])]),(16,.c 0 0x202c2010409 0x61298a04c20 0xc3002a54121),(40,.c 0 0x10252000409 0x41210a04e20 0x53002a40321),(43,.s 0 0x4350000c09 0x1212a02600 0x85100a40a01 [(27,.c 0 0x4002000009 0x120aa00e00 0x85200a00601)])]),(27,c11_2),(28,c11_3),(31,.s 1 0x43480011401 0x8081206f0c 0x4840035330d [(5,.s 1 0x7480010401 0x8081202628 0xc400352209 [(11,.s 0 0x4480110001 0x8001302a08 0xc400252229 [(36,.s 1 0x5480010001 0x8081002a08 0xc400052229 [(20,.s 1 0x5000100801 0x8001102228 0xc080002a09 [(16,.c 0 0x80110001 0x1000100800 0x1000010021)])])]),(12,.c 0 0x4480001401 0x8081202628 0xc400342209)]),(38,.s 0 0x4080104c01 0x41400303404 0x47400045901 [(9,.s 0 0x4080104801 0x41400300204 0x47400004b01 [(12,.c 0 0x44400101001 0x80304204 0x44480000305)])])]),(32,.s 1 0x63460101401 0x28000306f0c 0x4856020332d [(6,.s 1 0xa100104c01 0x41460302604 0x41560004a41 [(12,.c 0 0x40460101441 0x8000306604 0x48560001205)]),(43,.s 0 0x140101c01 0x40030260c 0x80500000a09 [(36,.c 0 0x140100c09 0x1400102604 0x81500000a01)])]),(35,.s 1 0x70840011001 0x801206a0c 0x4004025326d [(10,.s 0 0x64040010449 0x21001243424 0x45841051021 [(40,.c 0 0x10040000409 0x41001241424 0x51801041001)]),(36,.s 0 0x44840010009 0x1801044a24 0x55000050265 [(13,.c 0 0x4801000849 0x41840002004 0x45041040821)]),(38,.c 1 0x44840001801 0x20800206204 0x20040041a65)]),(37,.s 0 0x64460110449 0x20201306624 0x46660252205 [(26,.c 1 0x32004006401 0x40464214624 0x42460152241),(40,.c 1 0x12201004401 0x4066020462c 0x42461140209)]),(38,.c 0 0x64460901401 0x21200306e04 0xc5660242365),(39,.s 1 0x68460111401 0x21201b06e00 0x41660a53261 [(40,.s 1 0x58460001001 0x9201a04e00 0x41660a41621 [(20,.c 0 0x8040901001 0x41201304a20 0x59240200221)])]),(40,.s 1 0x50664001401 0x1205a04e04 0x41460a41325 [(3,.s 0 0x10440000409 0x41201a04e20 0x51600b40221 [(12,.c 1 0x50201001401 0x660204628 0x40461141209),(29,.c 0 0x10020000009 0x1221a00e00 0x11200a40601)]),(20,.s 0 0x40244801001 0x205204b24 0x50000b00325 [(36,.c 1 0x10005104801 0x41040100224 0x41045004b01)])])]
private def c11_4 : Cert := .s 0 0x840502bc00a 0xa00020ee8d0 0x341982508d2 [(12,.s 0 0x202d00410d0 0x64292286008 0x541082c40da [(43,.s 0 0x84050281008 0x80202082090 0x431820208a [(18,.c 0 0x250003088 0x4212200012 0x8400024208a)])]),(33,.s 1 0x5420001e002 0x224a024810 0x9204807a842 [(3,.s 0 0xc024002c008 0x8200206e810 0x52208040812 [(16,.c 1 0x82200044808 0x40242014010 0x4004805080a)])]),(36,.s 0 0x810020ae048 0xc40500bc810 0x551ca012002 [(18,.s 1 0xc100006c850 0x8405202e008 0x140d004085a [(16,.c 0 0x4201004a 0x41012044810 0xc10c0054002)])]),(37,.s 0 0x300c221a002 0x6401208c018 0x560082d600a [(6,.s 0 0x20020c0040 0x44042216000 0x461480d0002 [(28,.c 0 0x4010014042 0x40102006000 0x46110050002)]),(7,.s 0 0xc208e080 0x1411029c002 0x1610a052082 [(42,.c 1 0x420000c8080 0x401229a000 0x54198250082)]),(32,.c 0 0x6004228c008 0x2201200a010 0x42100286002)]),(42,.s 0 0x440102b0048 0x200120e2890 0x74188250892 [(15,.c 0 0x40002048088 0x4012280810 0x441082c008a)])]
private def r11_1 : Cert := .s 0 0xa00050ec8d8 0xc04606bf000 0x705e90518d2 [(23,.s 0 0x4c4708b0000 0x280130e28d0 0x744690508d2 [(3,.s 1 0xb00080ec808 0x404630bc010 0x4046885080a [(13,.c 1 0xe04700a0008 0x130e2810 0x4046184081a),(28,.c 0 0x9040203c008 0xc001106c800 0x50403850002)]),(14,.s 0 0xc450890000 0x280110c40d0 0x344480500d2 [(25,.c 0 0x200008c40c0 0x4052094010 0x340580500c2)]),(15,.c 0 0x80180c8880 0x4c473080010 0x44468840882),(43,.c 0 0x80402882080 0x84051090812 0x445a052082)]),(25,c11_4),(28,.s 0 0xc98010640c8 0x88c1043a800 0x5150145e082 [(12,.s 0 0x8c04403088 0xc8815044000 0xd050144608a [(6,.s 1 0x4c814001002 0x8c05406000 0x410443042 [(32,.c 0 0x8410400040 0x48010007000 0x40500401002)]),(38,.c 1 0xc4c00400080 0x80810007002 0x410441082)]),(26,.s 1 0x5100401e002 0x4144048c0 0x9240045a0c2 [(17,.c 0 0x140600c0 0x41410422000 0x514000400c2)]),(37,.s 0 0x14110018042 0x40411004088 0x5650005008a [(13,.c 0 0x404100000c8 0x4111002002 0x46501040082)]),(38,.s 0 0x84810028840 0xc1800466080 0x45010044882 [(34,.c 0 0x141002a0c0 0x4010024802 0x85400042082)])]),(33,.s 0 0x2201065858 0x44660416000 0x56469071812 [(15,.c 1 0x4e660000008 0x201448810 0x4446904800a),(39,.c 1 0x48660015000 0x201446850 0x50469051852),(43,.s 0 0x240013002 0x4601400818 0x8440045200a [(27,.c 0 0x20001100a 0x4608400810 0x84400411012)])]),(35,.s 0 0x208410418d0 0x44800296000 0x740090d08d2 [(3,.s 0 0x20841040818 0x40800297000 0x700090d1812 [(15,.c 0 0x41840040008 0x801288810 0x410082c8002),(36,.c 0 0x840092008 0x41801044810 0x510080d6002)]),(15,.c 1 0x440010c8890 0x1048288002 0x1849040892),(36,.s 1 0x45040094002 0x90c6850 0x4841050852 [(40,.c 0 0x410400c4000 0x10001084812 0x51800040002)])]),(36,.s 0 0xcc4600b0048 0x890014e4810 0x555e9054002 [(13,.s 0 0xc94640a0008 0x880014e2850 0x415e1040852 [(38,.c 0 0xc44e00a0040 0x810004a2812 0x45460042002)]),(15,.s 0 0x490010c8000 0xc460480818 0x4556904000a [(26,.c 0 0x41464088000 0x4c8810 0x41468040002)]),(26,.s 0 0x8104c0a4002 0xc04204b4810 0x41468050042 [(40,.c 0 0x414640a4000 0x4e4810 0x51460040002)])]),(37,.s 0 0x22085048018 0x644e021e000 0x56569050012 [(6,.c 0 0x44460090040 0x105286002 0x4656d050002),(7,.s 0 0x404e4088080 0x1410029e002 0x56568050082 [(24,.c 0 0x404e0088080 0x1000129e002 0x52420212082)]),(19,.s 0 0x200408e008 0x4446109c010 0x565e8012002 [(41,.c 0 0x64464010008 0x22001086000 0x46568092002)])]),(38,.c 0 0xa00000ed8d0 0xc44606a6000 0x644e80408d2),(39,.c 1 0x280010cc8d0 0x4046069f000 0x705e90518d2)]
private def r11_2 : Cert := .s 0 0x44664814000 0x2209227804 0x46469531840 [(25,.s 0 0x44200214040 0x225a027800 0x46158a31800 [(36,.c 0 0x44050030040 0x1012026800 0x4514a012000)]),(28,.s 0 0x49410021040 0xc115026804 0x47d05c05800 [(16,.c 1 0x49814010004 0x8c05104840 0x2410d10044),(20,.c 1 0x4b010821000 0xc115026804 0x44105905840)]),(32,.c 1 0x4b460025000 0x100226804 0x41560501840),(35,.c 0 0x44840211000 0x1809006804 0x45008212044),(36,.c 0 0x4c464030000 0x9009026804 0x45468512044),(39,.c 0 0x48440011040 0x8209a06800 0x40660f17000)]
private def r11_3 : Cert := .s 0 0x88c62521080 0xcc915224024 0x4652f5040a0 [(11,.s 0 0x8af900880 0x44c62312004 0xc44490108a0 [(28,.s 0 0x8416902080 0x4c111010820 0xc4d021120a0 [(2,.s 1 0xc4801000880 0x80c10112004 0x501912880 [(26,.c 0 0x40404100080 0x10112804 0xc0400012084)])]),(32,.c 1 0x88062100880 0x40422302004 0x405400008a0),(39,.s 0 0x84c0102080 0x48009210820 0x40400b120a0 [(29,.c 0 0x8000802080 0x8001210800 0x20212080)])]),(13,.s 0 0x88c42123080 0xcc915220024 0x46507d020a0 [(29,.c 0 0x8020821080 0xc105222004 0x6125000080),(31,.c 1 0x4c402522080 0xa001221024 0x2483503080)]),(16,.s 0 0xc8885804080 0x88c22710024 0x4242b514080 [(28,.c 0 0x48015804080 0x8412510024 0xc2c03514080),(30,.s 0 0x8846500080 0x8807214024 0x82000710084 [(23,.c 0 0x88041004080 0x88002110024 0x3914080)])]),(23,.c 0 0x88462120080 0xcc019024004 0x444239040a0),(31,.s 0 0x8402521080 0x4c001224024 0x44483504080 [(37,.c 0 0x40083104080 0x4402300024 0x46401004080)])]
private def r11_4 : Cert := .s 0 0x1aa6b02004 0x44c63100818 0xc564020212c [(27,.c 1 0xccc06100008 0x9a06a00834 0x5608b0012c),(28,.s 1 0xcc81000010c 0x89c03102800 0x151290212c [(26,.c 0 0x41404100000 0x10102804 0xc1410000920)]),(32,.c 1 0x8802230210c 0x41462100810 0x4154020212c),(39,.c 0 0x94c0102000 0x48201a00810 0x41620b02020)]
private def r11_5 : Cert := .s 0 0x82d8003108 0x44396404030 0x4c92c106128 [(34,.s 0 0x684005010 0xc218006008 0x8c410001138 [(32,.c 0 0x8410001018 0x8110006000 0x80500001130)]),(43,.c 1 0x84254000008 0x206503010 0x4158101018)]
private def r11_6 : Cert := .c 0 0xa004822100 0x8300020010 0x2320002100
private def r11_7 : Cert := .c 0 0x8482522000 0x48000024030 0x42402506100
private def orbs_11 : List (Nat × Nat × Cert) := [(0,0x201,r11_0),(1,0xc0402,r11_1),(6,0x30000008040,r11_2),(7,0x10080,r11_3),(11,0x1200804,r11_4),(12,0x5000001008,r11_5),(29,0x20000000,r11_6),(31,0x80080000000,r11_7)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_11 : checkModesOk l4_11 cands_11 modes_11 badCols_11 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_11 : checkVmCompatOk cands_11 0x0 0x1ff 0x3fe00 0xffffc0000 0x1c0603 0x3000e01800 0xc00700000c 0xf00f800e070 0x14109052200 0x21210280091 0xcac22524d26 0x40440000000 0xbfb848391c8 compat_11 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_11 : checkCandsComplete l4_11 cands_11 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_11 : checkAutsOk l4_11 cands_11 auts_11 orbs_11 = true := by decide
private lemma nodup_11 : cands_11.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_11 : chkMode_11 0 (((1 <<< cands_11.length) - 1) - (((1 <<< cands_11.length) - 1) &&& foldOrbs orbs_11 0)) 0x8c525a0018 0x48314aa6024 0x42f0ed44130 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_0 : checkCertG chkMode_11 compat_11 0x1 0xffffff7ff6c 6 r11_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_1 : checkCertG chkMode_11 compat_11 0x2 0xfffffeff8d8 6 r11_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_2 : checkCertG chkMode_11 compat_11 0x40 0x4ff7ff37804 6 r11_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_3 : checkCertG chkMode_11 compat_11 0x80 0xcedfff37824 6 r11_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_4 : checkCertG chkMode_11 compat_11 0x800 0xcdfffb0213c 6 r11_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_5 : checkCertG chkMode_11 compat_11 0x1000 0xccffe506138 6 r11_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_6 : checkCertG chkMode_11 compat_11 0x20000000 0xa304822110 6 r11_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_11_7 : checkCertG chkMode_11 compat_11 0x80000000 0x4a402526130 6 r11_7 = true := by decide
private lemma orbs_ok_11 : checkOrbsG chkMode_11 compat_11 ((1 <<< cands_11.length) - 1) orbs_11 = true := by
  change checkOrbsG chkMode_11 compat_11 0xfffffffffff [(0,0x201,r11_0),(1,0xc0402,r11_1),(6,0x30000008040,r11_2),(7,0x10080,r11_3),(11,0x1200804,r11_4),(12,0x5000001008,r11_5),(29,0x20000000,r11_6),(31,0x80080000000,r11_7)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0xfffffffffff - 0x1) &&& compat_11 0) = 0xffffff7ff6c by decide, orb_ok_11_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x201)) = 0xffffffffdfe by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffdfe &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0xffffffffdfe - 0x2) &&& compat_11 1) = 0xfffffeff8d8 by decide, orb_ok_11_1, Bool.true_and]
  rw [show (0xffffffffdfe - (0xffffffffdfe &&& 0xc0402)) = 0xffffff3f9fc by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffff3f9fc &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0xffffff3f9fc - 0x40) &&& compat_11 6) = 0x4ff7ff37804 by decide, orb_ok_11_2, Bool.true_and]
  rw [show (0xffffff3f9fc - (0xffffff3f9fc &&& 0x30000008040)) = 0xcfffff379bc by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcfffff379bc &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0xcfffff379bc - 0x80) &&& compat_11 7) = 0xcedfff37824 by decide, orb_ok_11_3, Bool.true_and]
  rw [show (0xcfffff379bc - (0xcfffff379bc &&& 0x10080)) = 0xcfffff2793c by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcfffff2793c &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0xcfffff2793c - 0x800) &&& compat_11 11) = 0xcdfffb0213c by decide, orb_ok_11_4, Bool.true_and]
  rw [show (0xcfffff2793c - (0xcfffff2793c &&& 0x1200804)) = 0xcfffed27138 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcfffed27138 &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0xcfffed27138 - 0x1000) &&& compat_11 12) = 0xccffe506138 by decide, orb_ok_11_5, Bool.true_and]
  rw [show (0xcfffed27138 - (0xcfffed27138 &&& 0x5000001008)) = 0xcaffed26130 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcaffed26130 &&& (1 <<< 29)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 29) = 0x20000000 by decide, show ((0xcaffed26130 - 0x20000000) &&& compat_11 29) = 0xa304822110 by decide, orb_ok_11_6, Bool.true_and]
  rw [show (0xcaffed26130 - (0xcaffed26130 &&& 0x20000000)) = 0xcafded26130 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xcafded26130 &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0xcafded26130 - 0x80000000) &&& compat_11 31) = 0x4a402526130 by decide, orb_ok_11_7, Bool.true_and]
  rw [show (0xcafded26130 - (0xcafded26130 &&& 0x80080000000)) = 0x4af5ed26130 by decide]
  rfl
private lemma no_targets_11 : noTargetsOrbs orbs_11 = true := by decide
private lemma close_cls_11 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 11)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_11 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_11 vm_ok_11 comp_ok_11 auts_ok_11 nodup_11 root_col_11 orbs_ok_11 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_11 Pt]; decide)

-- Class 12 (ncands=44, norbs=12, nauts=2)
private def l4_12 : List Nat := [0xf,0xf0,0x701,0x912,0x1222,0x1414]
private def cands_12 : List Nat := [0x821,0x841,0x1041,0x881,0x1081,0x1801,0x442,0x482,0x124,0x824,0x144,0x244,0x844,0x184,0x284,0x884,0xa04,0x218,0x128,0x428,0x828,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0xc08,0x1808,0xc20,0x1140,0xa40,0xc40,0x1840,0x1180,0xa80,0xc80,0x1880]
private def compat_12 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xff7ffeffdd4 else 0xf1ffeffefd0) else (if i < 3 then 0xf6ffdffffc9 else (if i < 4 then 0x1ffdfff7fc4 else 0x6ffbfffffc3))) else (if i < 8 then (if i < 6 then 0x77bffffffc0 else (if i < 7 then 0xfbfff7fff3f else 0xbffefffff3f)) else (if i < 9 then 0xffffffbd8ff else (if i < 10 then 0xff7ffee6cfe else 0xfefffdfc2ff)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xfdfffbea3ff else 0xf1ffefe61fd) else (if i < 14 then 0xefffbff1aff else (if i < 15 then 0xdfff7fe17ff else 0x1ffdffe0df7))) else (if i < 19 then (if i < 17 then 0xddefffe25ff else (if i < 18 then 0xffef7bdffff else 0xfff7bc3feff)) else (if i < 20 then 0xff5ef63ffff else (if i < 21 then 0xff0dee3fdfe else 0xfef781bfbff))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfdef41df7ff else 0xfbdec17ffbf) else (if i < 25 then 0xf18dc0feffd else (if i < 26 then 0xf6b3c1ffffb else 0xeff03dbdfff))) else (if i < 30 then (if i < 28 then 0xdfe83bdbfff else (if i < 29 then 0xbfd8377ff7f else 0x1f882ef7ff7)) else (if i < 31 then 0x6fb01ffffef else (if i < 32 then 0xeeb39dbffff else 0xdd8d6acffff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0xbb0ce67ffff else 0x7781cefffdf) else (if i < 36 then 0xbb5ffe7fdfe else (if i < 37 then 0xe6f7ddffbfb else 0xd1efebee7fd))) else (if i < 41 then (if i < 39 then 0xb15fe7fefbd else (if i < 40 then 0x70bfcffefd9 else 0x6ef3bffdfef)) else (if i < 42 then 0x1ded7fe3ff7 else (if i < 43 then 0x1b5cfff7f77 else 0x7b9fff7fc7))))))
private def modes_12 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[0,1,2,3,4,5]]
private def badCols_12 : List (List Nat) := [[0xfffffffffff,0x77b9cef6dff,0xfffa537b7eb,0xbbdca5f4bf5,0xdded28bfff4,0x0,0x0],[0xffbffffffff,0x7ffffffff,0xfffa537b7eb,0xbbdca5f4bf5,0xdded28bfff4,0x0,0x0],[0x7ffffffff,0xff87ffeffdf,0x77b9cef6dff,0xfffa537b7eb,0xbbdca5f4bf5,0xdded28bfff4,0x0]]
private def auts_12 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12]]
private def chkMode_12 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0xc0 0x1ff00 0x7fffe0000 0x20000 0x8001c0301 0xf003e01c46 0xf007c00e098 0x11084242500 0x22108434800 0x44a108800c0 0xeef2111922b 0x994c2000034 badCols_12 m U b0 b1 b2
private def c12_0 : Cert := .s 1 0x6f2b221c400 0x403300a0dd0 0x2118a63c1c1 [(12,.s 0 0x5340211c0 0x21096a85010 0x2118a6241c1 [(13,.s 1 0x612b0041080 0x3308a2050 0x1806630c1 [(25,.c 0 0x40232022041 0x402300c1090 0x201080630c1),(27,.c 1 0x412800420c0 0x208883010 0x882410c1)]),(18,.c 1 0x613300200c0 0x232845010 0x1084610d1),(33,.c 0 0x2000211c0 0x21282604010 0x2108e2241c1),(42,.c 0 0x506021150 0x41084a85000 0x41188620151)]),(13,.s 1 0xf283a02081 0x2118d2850 0x211aa2500d1 [(17,.s 0 0x48633022041 0x412b0290890 0x230802720c1 [(23,.c 1 0x630a0050880 0x8020822010 0xa080072881),(38,.c 1 0x50b2010080 0x300a2811 0x21082272081)]),(22,.c 1 0x612b00500c0 0xc230082010 0xc0804520c1),(42,.s 0 0x48503202040 0x42080ad0810 0x2188052841 [(36,.c 1 0x41001852040 0x2101882810 0x2108050041)])]),(18,.s 0 0x49633020481 0x40230c1cc50 0x2300087c0c1 [(27,.s 0 0xc603858040 0x45200800c90 0x410080584c1 [(37,.c 0 0x406020084c0 0x41208800411 0x34080400c1)]),(32,.c 1 0x4d000048050 0x4001280cc81 0x4110040cd1),(38,.c 1 0x5030020481 0x3241cc10 0x2100207c081)]),(23,.s 1 0x49120028510 0x420a081c880 0x218c030d91 [(41,.c 0 0x8400820580 0x21080800810 0x21084020581)]),(24,.c 0 0x400110205c0 0x6109009cc10 0x2108c03c1c1),(26,.s 1 0x4e3000205c0 0x6120209cc10 0x2110603c1c1 [(22,.c 1 0x4c2000005c0 0x6120049c410 0x2100409c1c1)])]
private def c12_1 : Cert := .s 0 0x4873b020140 0x522f4095804 0x121cc631941 [(15,.s 0 0x8503228140 0x120d4288804 0x121cc420941 [(33,.s 0 0x102c6008041 0x8208420904 0x1a0cc020145 [(21,.c 1 0x1a000228040 0x240208904 0x10208020145),(36,.c 0 0x248008140 0x1200420801 0x304c020141)]),(36,.c 0 0x444008140 0x101c0a0801 0x3549420141)]),(36,.s 1 0xe1221020140 0x2275095800 0x8205c431141 [(32,.c 0 0xc0050001140 0x41110084800 0x81104000141)]),(41,.s 0 0x28603000140 0x102d4081804 0x300c4601941 [(17,.s 0 0x184c7001041 0x110a1904 0x300c4220145 [(33,.c 0 0x8200021140 0x102c6000805 0x300c4220941)])]),(43,.s 0 0x80213020140 0x2294095804 0x82084631941 [(27,.s 0 0x80209000140 0x2281091804 0x2088211941 [(25,.c 0 0x80202000140 0x2200091800 0x82008011141)]),(32,.s 0 0x80114001140 0x94085804 0x180200941 [(25,.c 0 0x116001140 0x80014085800 0x80100000141)])])]
private def c12_2 : Cert := .s 0 0xe962009c404 0x50270022c41 0x331014be045 [(8,c12_1),(12,.s 0 0x90574023040 0x61096285004 0x7118a622041 [(18,.s 0 0xe0270041040 0x50332026004 0xb0108462041 [(34,.c 1 0x71010023041 0x18405004 0x10000462041),(36,.s 0 0x40270007041 0x41338420000 0x21100066041 [(43,.s 0 0x80010023041 0x1218405000 0x1200066041 [(32,.c 0 0x80000041040 0x1100000000 0x81100040041)])])]),(33,.s 0 0x90240023040 0x2120a406004 0xb100c224045 [(31,.c 0 0x80200023040 0x20288006004 0xa0080420041)])]),(18,.s 0 0x58623022441 0x6027005cc04 0x3210047e045 [(27,.s 0 0x8860304a440 0x12208012c04 0x92000058841 [(36,.c 1 0xc020101a040 0x1209002801 0x3008058041),(42,.c 0 0x58403002440 0x42008050c04 0x12000052841)]),(36,.s 0 0xa066105e040 0x1211022801 0x2310047c041 [(42,.c 1 0x41001056040 0x41022801 0x2100474041)]),(43,.c 0 0x80210022441 0x212054c04 0x2101472841)]),(21,.s 0 0xd840022a041 0x4205029c804 0x32178032841 [(33,.s 0 0x8820002a040 0x12248016804 0x12040238841 [(41,.c 0 0x18200022041 0x240002804 0x30040220841)])]),(25,.s 0 0xd033002a440 0x42212094c00 0x1210c0b2841 [(41,.c 0 0x10202022440 0x20210082c00 0x30004020041)]),(26,.s 0 0xc8604000441 0x6120009cc04 0x23105418045 [(17,.s 0 0xc8601028440 0x61200094c04 0xa1004038045 [(37,.c 0 0xc0600020441 0x4120008c404 0x3004028041)])]),(27,.s 0 0x4860100a440 0x52280090c04 0x1208801a841 [(36,.c 1 0xc020101a040 0x1209082801 0x3008018041),(43,.c 0 0x80201002440 0x2280092c04 0x82088010841)]),(31,.s 0 0xe82a001c440 0x402300a2405 0x2218143e041 [(11,.c 0 0x88281002041 0x402110aa804 0x601a0028045)])]
private def c12_3 : Cert := .s 1 0x372a321c000 0x3318a0184 0x2118e23c185 [(11,.s 0 0x84761820184 0x65293a88800 0x6118e228185 [(39,.s 0 0x48000a28180 0x100d4a88801 0x701ec020181 [(33,.c 0 0x8200028180 0x102cc000801 0x38084220981)]),(40,.s 1 0x14301820184 0x60213a88800 0x6010a228185 [(29,.c 0 0x4020820180 0x14002880804 0x100002a0981)])]),(12,.s 0 0x80574021184 0x61096a85000 0x6118a620185 [(33,.s 0 0x80240421100 0x128a204085 0xa1082620181 [(26,.c 1 0xa0004021180 0x1206005004 0x1200420181),(40,.c 0 0x202401180 0x10208024005 0x30002620181)]),(40,.c 1 0x50010421180 0x12a85005 0x6012ae20181)]),(22,.s 0 0xcc670000184 0x6520049c000 0x2901409c185 [(31,.c 0 0xcc230008180 0x64280094004 0x28090410181),(40,.c 1 0x5c230000180 0x6023009c004 0x28000418181)]),(30,.s 1 0x2f20189c004 0x40241820180 0x610002bc185 [(32,.c 0 0x41140208084 0x4c000a8c100 0xd100000185)]),(39,.s 0 0x48320020180 0x602b0a9c000 0x2018c23c181 [(40,.s 1 0x58220020180 0x60230a9c000 0x28008a3c181 [(32,.c 0 0x48010208180 0x50100a84000 0x18110000181)])]),(42,.s 0 0x40503220104 0x52080a94000 0x1218c030105 [(36,.c 1 0x41101020100 0x2001894000 0x210c030101)]),(43,.s 0 0x84301020184 0x5293a94000 0x118e234185 [(37,.c 0 0x81292a00081 0x2188a4104 0x308e220181)])]
private def r12_0 : Cert := .s 0 0x85769822400 0x62918d3884 0x3188671c81 [(4,c12_0),(6,c12_2),(8,c12_3),(14,.s 1 0xc9330020484 0x562f4885400 0x171c4621085 [(18,.s 0 0xd1670020401 0x48212045484 0x1b101461081 [(23,.s 0 0xca460041480 0x41100824404 0xb100061085 [(40,.c 1 0x52120020484 0x48020845400 0x8100061085)]),(38,.c 0 0x85470000481 0x14102424004 0x11110460481)]),(24,.c 0 0xc1050020481 0x50094084404 0x11085020081),(25,.s 0 0xc4320020480 0x56202085000 0x121040a1481 [(28,.c 0 0x90010021401 0x4012005400 0x16100020001)])]),(15,.s 0 0x1e4c7a08000 0x1010aa8485 0x171cc420481 [(11,.s 0 0x9503a28084 0x140d0a88800 0x151cc020085 [(18,.s 0 0xc203848084 0x15351820800 0x19108060085 [(34,.c 0 0x4400808880 0x15018820005 0x11400060881)]),(33,.c 0 0x9202028080 0x102c8000804 0x190c4220881)]),(18,.s 0 0x5203828481 0xc259840004 0xb100460485 [(34,.c 1 0x17000828481 0x18c08004 0x1000460481),(40,.s 0 0x14203c08001 0x4319820484 0x12100460481 [(39,.c 0 0x8200048480 0x10310820400 0x18108460081)])]),(33,.c 0 0x9202028480 0x122cc000404 0x1b0c4620081)]),(25,.s 1 0xe22300d1c00 0x10332022400 0x1210c0f3801 [(7,.s 1 0x94200022481 0x62020d3800 0x221280f1c81 [(26,.c 1 0xa4300020480 0x6202091800 0x21040b1c81)]),(38,.s 1 0xb4030022400 0x320d0c00 0x1400c0f2801 [(32,.c 1 0x940100c0c00 0x112002400 0x801040c2801)])]),(26,.s 1 0xe6205811800 0x53018a0484 0x3104431c81 [(39,.c 0 0x48300420480 0x60200890c00 0x20104c30081)]),(39,.s 0 0x58220422401 0x402b0ad0480 0x30188672081 [(11,.s 1 0x18200822001 0x402d0a40880 0x701a8262081 [(19,.s 2 0x20188080800 0x100600a2801 0x70108222001 [(7,.s 0 0x8080202081 0x100000a2800 0x301a8220081 [(30,.c 0 0x8040022080 0x20100082800 0x28100220081)])])]),(30,.s 0 0x48200822480 0x202408d2000 0x600006f0481 [(32,.c 0 0x48000242480 0x40882401 0x40140240081)])]),(40,.s 1 0x56220051c80 0x60338880404 0x20108651885 [(17,.s 0 0x44621020481 0x56210091804 0x32000271c81 [(23,.s 0 0x50420020401 0x42000851c80 0x32000071881 [(2,.s 0 0x420820481 0x10000811804 0x32000071c81 [(42,.c 1 0x12000051c00 0x40000821404 0x40000070805)])])]),(24,.c 0 0x40001000c81 0x50018090404 0x300000d0881)]),(41,.s 0 0x46c1803800 0x52118a2485 0x21080261c81 [(22,.c 0 0x46c0043080 0x25210082404 0x21080441481)]),(42,.s 1 0x430c1813800 0x1098a2404 0x21c8631c01 [(18,.s 0 0x2441853800 0x41009822404 0x43000471c01 [(32,.c 0 0x41140001404 0x40000802c01 0x1100842005)])])]
private def c12_4 : Cert := .s 0 0x90e64182812 0x1086a16282 0x11b88790a90 [(8,.s 0 0x80760c20180 0x21282a9c810 0x2118e63c182 [(20,.s 0 0xf28180 0x210c2a1c810 0x2108e434182 [(40,.s 0 0x328182 0x10002a1c800 0x30008030982 [(22,.c 1 0x10000400182 0x2000001c002 0x20000518180)]),(43,.c 0 0x1082b10080 0x80000e24900 0x8108e430182)]),(35,.s 1 0x11900e28180 0x200c2a1c810 0x2018e434182 [(29,.c 1 0x11800a20182 0x82e14810 0xa2034182),(43,.s 0 0x80100a20180 0x1882e04800 0x198e024182 [(16,.c 1 0x1884210082 0x80006c20102 0x80088230180)])]),(40,.c 1 0x10320420180 0x20222a9c800 0x2010ae38182)]),(10,.s 0 0x806e0050480 0x10a00ca4610 0x1088c470292 [(15,.s 0 0x542828480 0x10a08d88010 0x10b041e0492 [(31,.c 0 0x280008482 0xa08ca0410 0x988520082)]),(20,.s 0 0x80044020482 0x20086c14012 0x20082134480 [(27,.c 0 0x82110480 0x90000800410 0x9008a010082),(40,.c 1 0x10000020482 0x20002c14002 0x20000134480)]),(25,.s 1 0xa0222010680 0x10328024410 0x10106070292 [(19,.c 1 0x90006010282 0x40a4412 0x2012a030690),(35,.c 1 0x10804050082 0x80006024412 0xa0128070490)]),(32,.s 0 0x80140000480 0x10800884610 0x10904040292 [(31,.c 0 0x80080000282 0x800884412 0x980000690)]),(41,.c 1 0x20200420680 0x10ac0880410 0x108c4460282)]),(15,.s 0 0x1542a28080 0x10a08f88810 0x11b041e0892 [(31,.c 0 0x280808082 0xa08ca0810 0x988520082)]),(17,.s 0 0x81464022282 0x10a06986812 0x31a003e0a90 [(16,.s 0 0x814e6212082 0x108048a2012 0x11882370080 [(33,.c 0 0x12c2212080 0x90200022010 0x91084270082)]),(31,.c 1 0xa0280802082 0xa008a6a10 0x8a0120292)]),(18,.s 0 0x81662812280 0x10a08c06810 0x11802450a92 [(32,.s 0 0x1142002282 0x10800806812 0x11900040890 [(43,.c 0 0x81100802080 0x802806a00 0x1902040282)]),(41,.c 0 0x442002a82 0x11a00c02012 0x31e00040880)]),(41,.c 0 0x4c6002a82 0x11a04d82012 0x31e80380880)]
private def c12_5 : Cert := .s 0 0xc1ce2202002 0x10892a52 0x6198aa10250 [(17,.s 0 0x80660822250 0x21292a92800 0x21082270252 [(20,.s 0 0x80000922050 0x210d2a12800 0xa1082230052 [(42,.s 0 0x41000922000 0xc2a12810 0x41082230002 [(6,.c 0 0x40000322040 0x410c2210810 0x1082032042)])]),(35,.s 0 0x80c60822010 0x21092a12800 0x21882270012 [(6,.s 0 0x80460022052 0x1892002802 0x21882260050 [(16,.s 1 0x81800022052 0xd0252002 0x800a0270050 [(25,.c 0 0x2012042 0x800022002 0x800030040)])])]),(42,.c 1 0x41000a22040 0xc2a90a10 0xc2072242)]),(18,.s 1 0x41800052052 0x52c02a02 0x2012ac50250 [(33,.c 0 0xa0240052040 0x1202402a10 0x2100a050242),(43,.c 1 0x81800042042 0x12812a02 0x8010ac50240)]),(20,.s 0 0x912052 0x610d2202802 0x6108ae10050 [(43,.c 0 0x80000902042 0x1092212802 0x8108ae10040)]),(22,.s 1 0x41a10082002 0xc0412252 0x202f0090240 [(43,.c 0 0x80080012242 0x1a10082002 0x1a80410240)]),(33,.c 0 0x802c0012240 0x21202202810 0x2108a210242)]
private def r12_1 : Cert := .s 1 0x51a30800740 0x602b261cc10 0x20086a5c342 [(7,c12_4),(13,c12_5),(17,.s 0 0xc0670020750 0x6129229cc00 0x21086278352 [(20,.s 0 0xc0000320550 0x610d221cc00 0xa108603c152 [(23,.s 0 0xc0000928500 0x210c081c810 0xe1084034502 [(40,.c 1 0x50000020502 0x2000081c802 0x60000938500)]),(40,.s 0 0x50000120440 0x6001221cc00 0x3000223c042 [(8,.s 0 0x40012028102 0x10010104842 0x70000320140 [(16,.c 0 0x10010110042 0x40012020102 0x50000230140)])])]),(23,.s 0 0xd1c60020600 0x6000081cc10 0x3180487c202 [(8,.s 1 0xd1800828100 0x200c081c810 0xe0084034102 [(29,.c 1 0x11800820102 0x80814810 0xa0034102)]),(31,.s 0 0xc0820028610 0x40080814c00 0x880030a12 [(41,.c 0 0x20602 0x880800c10 0x20880020802)])]),(35,.c 1 0x91830020540 0x200f221cc10 0xa008627c142),(40,.c 1 0x50230020740 0x6023229cc00 0x20002278342)]),(19,.s 0 0x6104229c600 0x40520600d50 0x2152c09c142 [(31,.c 0 0x2008001c242 0xc0020080d12 0xe01a8414540),(40,.s 0 0x50402218240 0x6012028cd00 0x30128010742 [(22,.c 1 0x50020000740 0x6002049c400 0x2000009c342)]),(43,.s 0 0x80100200540 0x1002294e00 0x110e010342 [(22,.c 0 0x80000000740 0x1000494400 0x81004094142)])]),(20,.s 0 0x6109231c400 0xc0010c00d50 0xa108ea1c142 [(30,.c 1 0x61000a1c440 0x40600d02 0x4091c142),(40,.s 0 0x50012108440 0x60010e14c00 0x30008b14042 [(8,.s 1 0x30018000142 0x12e1c802 0x2000ab1c140 [(42,.c 0 0x50000b10040 0x40002604900 0x1000ac10142)])])]),(27,.s 1 0xd1a00040540 0x40202a18e10 0x8000aa58342 [(31,.c 1 0xc0a00800540 0x280018e10 0x80088818342)]),(30,.s 0 0x20140a08340 0x41a00e08c00 0x61b00040542 [(14,.c 0 0x40140200740 0x41a00e04400 0x1b00044142),(16,.c 1 0x41a40000540 0x200e10400 0x40250142)]),(32,.s 0 0xc0110008550 0x41892204e00 0x1986240352 [(23,.c 1 0xc0100808510 0x1188080ca00 0x11984040712),(40,.c 1 0x50910000540 0x4001220ce00 0x102248342)]),(43,.s 0 0x80210800740 0x1a92604c00 0x1886a44342 [(16,.c 1 0x81a10000540 0x292e10400 0x80084250142)])]
private def c12_6 : Cert := .s 1 0x11814023160 0x40096a85080 0x601aa2221e0 [(18,.s 0 0x402700410e0 0x50a32c26000 0x309084620e0 [(36,.s 0 0x40270807060 0x41338420080 0x211008660e0 [(35,.s 1 0x1800846060 0x58823080 0x201200650e0 [(22,.s 0 0x400430e0 0x1800406000 0x218200440e0 [(28,.c 0 0x10001020 0x1810400000 0x1800040020)])])])]),(20,.s 0 0x14123160 0x41096a05080 0x610882221e0 [(22,.s 1 0x610144011a0 0x100d4005040 0x100c05001e0 [(13,.c 1 0x61000403020 0xd00010c0 0x805020e0)]),(30,.c 0 0x400231e0 0x61000a06000 0x610003201e0),(40,.s 0 0x400100211e0 0x50012904000 0x300003201e0 [(27,.c 0 0x400002011e0 0x50002b00000 0x100081001e0)])]),(22,.s 1 0x418144011a0 0x100d4085040 0x300e04001e0 [(13,.s 0 0x2404030a0 0x41a90082000 0x618a04000a0 [(6,.s 0 0x40270003060 0x41ab0400000 0x21880002060 [(19,.c 0 0x40060003060 0x610a0080000 0x21080402060)])]),(33,.c 1 0x212000001e0 0x102c4005000 0x100c44011e0)]),(30,.c 0 0x2400231e0 0x41a00a86000 0x619002201e0),(33,.s 0 0x2000231e0 0x2128a206000 0x210862201e0 [(40,.c 0 0x2211e0 0x10202204000 0x302080201e0)])]
private def c12_7 : Cert := .s 1 0x11800a285a0 0x40d4a88840 0x61c54205e0 [(18,.s 0 0x42038480e0 0x5a59820c00 0x39084604e0 [(40,.s 0 0x4213808ca0 0x14309c20040 0x12110060ce0 [(35,.s 1 0x10810040ca0 0x12c28440 0x21010688e0 [(27,.s 0 0x20484e0 0x10808000c00 0x128010408e0 [(23,.c 0 0x808020 0x10808800000 0x10800040020)])])])]),(20,.s 0 0xb285a0 0x140d4a08840 0x160844205e0 [(25,.s 0 0x20285e0 0x16014000c00 0x160041201e0 [(27,.c 1 0x160000081e0 0x2108c00 0x8100de0)]),(27,.s 1 0x16008a08520 0x80a088c0 0x881005e0 [(36,.c 0 0x4008808160 0x5000900880 0x30081001e0)]),(36,.s 0 0x40008281e0 0x5050900800 0x30041201e0 [(22,.c 0 0x40040081e0 0x5054100000 0x10005001e0)])]),(25,.s 0 0x2020285e0 0x14a14080c00 0x169040201e0 [(27,.c 1 0x160000081e0 0xa02088c00 0xa08080de0)]),(27,.s 1 0x11808a08520 0x80a888c0 0x20890005e0 [(33,.c 1 0x122000005e0 0x1280208c00 0x10882081e0),(38,.c 1 0x140002005a0 0x1080288c00 0x10880081a0)]),(33,.s 0 0x2000285e0 0x122c4000c00 0x120846201e0 [(36,.c 0 0x400281e0 0x1200408800 0x32040201e0)])]
private def c12_8 : Cert := .s 1 0x15a11002ca0 0x4203c56040 0x20138054ce0 [(9,.s 0 0x4243846260 0x45211822c80 0x611280644e0 [(22,.s 0 0x4240046260 0x45210402480 0x610300444e0 [(40,.c 0 0x402304006a0 0x54230004440 0x340004400e0)]),(37,.s 0 0x40272806660 0x51238020400 0x13000866060 [(7,.s 0 0x2600224a0 0x11202806600 0x130000602a0 [(27,.c 0 0x2028026a0 0x11208802000 0x130000404a0)])]),(40,.s 0 0x40232040ea0 0x54230824440 0x341080608e0 [(24,.c 0 0x400110404e0 0x50010024e00 0x300080602e0)])]),(17,.s 1 0x41a31000ca0 0x14223826040 0x36010062ce0 [(16,.s 1 0x11a10822420 0x2528500c0 0x210724e0 [(38,.c 1 0x14030022420 0x1072010480 0x10000720a0),(42,.c 1 0x41001822420 0x10043812040 0x10000070460)]),(30,.c 0 0x42418220e0 0x45a01806c00 0x638000604e0)]),(30,.c 1 0x45a018024a0 0x24241856840 0x221004544e0),(37,.c 1 0x51a300004e0 0x4023a806400 0x20028420e0),(42,.s 0 0x40003806460 0x51108410400 0x11100856060 [(11,.c 1 0x11001842060 0x40003802800 0x4010a040060)])]
private def r12_2 : Cert := .s 1 0x45a018225a0 0x142c5896a40 0x101e41307e0 [(12,c12_6),(15,c12_7),(18,c12_8),(21,.s 1 0x560002201e0 0x40a50386800 0x20b281a61e0 [(9,.s 0 0x402702002a0 0x542300a6840 0x361002220e0 [(27,.c 1 0x56200002060 0x40200280a80 0x82022e0)]),(16,.s 1 0x54a00022160 0x40258210080 0x203321e0 [(19,.s 0 0x40600221e0 0x14008092000 0x100002b01e0 [(42,.c 0 0x40040222160 0x50000290000 0x10008032160)])])]),(22,.s 1 0x652100025a0 0x142c4096240 0x100d44107e0 [(20,.s 1 0x650140025a0 0x140c4412040 0x100d01105e0 [(14,.c 1 0x510104005a0 0x440d4004440 0x40c45001e0)]),(29,.c 1 0x14820002560 0x10a0094680 0x10804123e0),(35,.c 1 0x118004025a0 0x200d0016440 0x200844141e0)]),(25,.s 1 0x54a30022560 0x40232094e80 0x2010a0323e0 [(20,.s 0 0x400101205e0 0x52016014c00 0x3200c0309e0 [(13,.c 0 0x44000122060 0x46012010880 0x220180328e0),(38,.s 0 0x40041205a0 0x14006014800 0x30008030da0 [(28,.c 1 0x14010020520 0x20012014c00 0x20002130120)])]),(26,.s 0 0x40060203e0 0x44a04084c00 0x62b000205e0 [(16,.c 1 0x44a000205e0 0x202090400 0x60301e0)]),(37,.c 0 0x402320207e0 0x50a38086400 0x128000a21e0)]),(27,.s 1 0x45a018025a0 0x14281892a40 0x100880107e0 [(20,.s 1 0x51000802560 0x42088010c80 0x20809129e0 [(38,.c 0 0x40001025a0 0x15080012800 0x110880105a0)]),(37,.s 1 0x52200002560 0x41280880680 0x10880023e0 [(35,.c 1 0x118000025e0 0x2080802400 0x20880001e0)])]),(28,.s 0 0x11122560 0x11890004e00 0x33980022360 [(16,.c 1 0x14800022560 0x1090012400 0x1081130160),(38,.s 0 0x4000122720 0x25090006800 0x21180024520 [(40,.c 0 0x10120720 0x14010004c00 0x34100020120)])]),(37,.s 1 0x41a000225e0 0x122c4886400 0x120e41201e0 [(9,.s 0 0x40260022660 0x412a0884480 0x30840220e0 [(40,.c 0 0x402200206e0 0x50220884400 0x120000200e0)])]),(41,.s 1 0x252018225a0 0x142c5882a40 0x100c41207e0 [(35,.c 1 0x210000225e0 0x108c4802c00 0x108c50209e0)])]
private def c12_9 : Cert := .s 0 0x40770103240 0x41a380a0814 0x21d08362044 [(16,.s 0 0xc8630050050 0x40a72182004 0x8017d2054 [(17,.s 0 0xc8630022040 0x412b2290014 0x1082372040 [(24,.c 1 0x418c1012040 0x800110a2014 0x800c0070050),(30,.s 0 0x8240012040 0x41a000a2004 0x41840270040 [(20,.c 0 0x48000222040 0x41040210004 0x1000132044)]),(35,.s 2 0x80250014 0x88400022054 0x30262040 [(25,.c 0 0x80030010050 0x812022000 0x800072050)])]),(27,.s 0 0x88681052040 0x41a03282014 0x4188a250040 [(20,.c 0 0xc8000302040 0x41082210014 0x108a112040)]),(31,.c 0 0xc82b0010040 0x40a30482014 0x881512040),(36,.c 1 0xc1a61002040 0x211492010 0x800701d0040)]),(22,.s 1 0x492f0000240 0x40a30582014 0x208c01c2244 [(12,.s 1 0xe1070001040 0xa10583014 0x80a601c2044 [(31,.c 1 0xe0090001040 0xa10483014 0xaa0182044)]),(43,.c 0 0x80200142240 0x1a90082004 0x81880440040)]),(24,.s 0 0x80041042250 0x418110a2804 0xe1808060054 [(31,.c 0 0x80001022250 0x40891082804 0xe0888020850)]),(25,.s 0 0x40338021240 0x40a32082810 0x2290a062040 [(20,.s 0 0x80000122050 0x2012003800 0xa2018021850 [(42,.c 0 0x40002102040 0x40008021810 0x2008123040)]),(43,.s 0 0x80202042240 0xa180a2800 0x82908060040 [(12,.c 0 0x80118021040 0xa12083000 0xb080e2040)])]),(31,.s 0 0x8200023250 0x40a90082804 0x609a8020a50 [(20,.s 0 0xc8010102040 0x42090001814 0x22088103840 [(17,.s 0 0xc8010022040 0x42090001814 0x2080123840 [(41,.c 0 0x28090001040 0x10022814 0x20080122044)])]),(37,.s 0 0x80228022240 0x40a80082014 0x42888020240 [(28,.c 0 0x80010022040 0x890000214 0x2880022240)]),(43,.c 0 0x80200023240 0xa90082804 0x80988020840)]),(37,.s 0 0xc0670102040 0x41a180a0214 0x3808162240 [(21,.c 0 0xc0460220250 0x40a18382004 0x2a001a2250)]),(39,.s 0 0x48330022040 0x40a78080a10 0x20948262240 [(20,.c 0 0x48000222040 0x40050300810 0x20008122050)]),(43,.s 0 0x80100103040 0x18180a1a04 0x1908362244 [(33,.c 0 0x80200023240 0x1208002804 0x81008260044)])]
private def c12_10 : Cert := .s 0 0x80470021750 0x11a12185404 0x13b015a0350 [(18,.s 0 0xc0270041650 0x51a32024404 0x93901460050 [(34,.c 1 0x51810021650 0x10405404 0x12000460250),(39,.c 0 0x48230044440 0x50a70020610 0x10900464240)]),(21,.s 0 0xd0040221250 0x4a010284104 0x9a130120150 [(33,.c 0 0x88200020350 0x12240005004 0x12040221350),(34,.c 1 0x40810021350 0x12010085004 0x12000220350),(35,.s 0 0x88060201140 0x10800224014 0x92960020150 [(28,.c 1 0x90800220150 0x8010205004 0x8a110021150)])]),(26,.s 0 0x88404021350 0x1a06185404 0x3b015a0750 [(42,.s 0 0x8407021350 0x41004085404 0x43100420750 [(20,.c 0 0x48000021550 0x41002504404 0x3004124154)])]),(31,.s 0 0xc8231021550 0x40ab0084604 0x82980420350 [(20,.c 1 0xa090005440 0xc0010421514 0xc0080524140)]),(39,.c 0 0x48270000750 0x50a304a4400 0x10940520350),(42,.s 0 0x40040021750 0x51002184404 0x131015a0150 [(34,.c 1 0x11000021750 0x40000085404 0x42000420350)])]
private def c12_11 : Cert := .s 0 0x8503228140 0xa18388c14 0x2b041e0d50 [(22,.s 0 0x186d4000440 0x1210488414 0x110c41c8044 [(8,.s 0 0x8440008150 0x11a10188004 0x11a40500150 [(26,.c 0 0x8400008140 0x1a00588014 0x1a04180144),(31,.s 1 0xa90008040 0x8210400114 0x8080108144 [(19,.c 0 0x8000008140 0x80088014 0x80400140)])]),(35,.c 1 0x9090048440 0x10854000414 0x108c4448040)]),(30,.s 0 0x8101228140 0x1a40388804 0x3b001e0144 [(10,.s 0 0x8201028440 0xa40180404 0x28001e8044 [(32,.c 0 0x8000048440 0x840080404 0x940048040)])]),(31,.s 0 0x291108440 0x82180a0d14 0xa188028144 [(35,.c 1 0x890008440 0x8018020d14 0xa189028144)]),(36,.c 1 0x1908028140 0x211188810 0x230d160150),(40,.s 0 0x8503228140 0x10a18388804 0x12b001e0940 [(10,.c 0 0x18503028040 0xa18188404 0x12b001e0440)])]
private def r12_3 : Cert := .s 1 0xc8238020740 0x522f4091c14 0x120cd631b40 [(13,c12_9),(14,c12_10),(15,c12_11),(18,.s 0 0x49e3b020604 0x50330410c50 0x33908070244 [(12,.s 0 0x90570021050 0x41a18401004 0x71b00060054 [(25,.c 0 0xc0230041050 0x50a32020000 0xb0908060050)]),(30,.c 0 0x68201050440 0x41a40020e04 0x23900470244),(43,.s 0 0x80200050440 0x1a18020e04 0x3909470244 [(25,.s 0 0x80308020440 0xa12000e00 0x290a060240 [(16,.c 0 0x80210010440 0xa1a020400 0x808070040)])])]),(20,.s 0 0xc8002220550 0x520dc211c04 0x920c4131950 [(22,.s 0 0x980d4011440 0x60010401514 0x700c4110144 [(36,.c 1 0xe1054001140 0x14411010 0x80040110140)]),(36,.c 1 0xe1004021150 0x205c011800 0x82000130950),(41,.s 0 0x10094101440 0x8050021d14 0x38084220144 [(25,.c 0 0x10121550 0x10016001c00 0x30004020950)])]),(25,.s 0 0xc0230021740 0x52232090c10 0xb21080b0950 [(26,.s 0 0x80006021340 0x40a04081c10 0xe2b00020540 [(16,.c 1 0xc0a00020540 0x202090410 0x80006030140)]),(35,.c 1 0x90810021550 0x2012011c00 0xa2128030950)]),(32,.s 0 0x48040201750 0x50894280c04 0x109c4000b50 [(36,.c 0 0x80054001340 0x41814080810 0xc1900000140),(43,.c 0 0x80000201740 0x894280c04 0x80984000940)]),(35,.s 0 0x98494011440 0x1858021c14 0x1388d430044 [(8,.s 1 0x91801220150 0x20dd211804 0xa20e4031950 [(22,.s 1 0x118d4011040 0x8014401114 0x280e0010144 [(43,.c 1 0x81804001140 0x94011004 0x80080410140)]),(39,.c 1 0x108b4010040 0x807c020910 0x28088230140)]),(21,.s 1 0x90800220050 0x2050211804 0xa2068031850 [(39,.c 0 0x18000210050 0x850220800 0x30828030050)]),(29,.c 0 0x180a0011440 0x1820420c14 0x13880030044),(41,.c 0 0x184d5001440 0x1810421c14 0x318c4020044)]),(36,.s 1 0xe1220020150 0x274091a00 0x82045431350 [(27,.s 0 0xc0608000340 0x41200090810 0x3009010340 [(12,.c 0 0xc0600001140 0x41200080010 0x81408000140)])]),(41,.s 0 0x8601020750 0x102d4081c04 0x300c4221b50 [(22,.c 0 0x28610000540 0x102d4081614 0x300c4401340)])]
private def r12_4 : Cert := .s 1 0x5ca38020104 0x612b2a9c010 0x2b18b63c104 [(11,.s 1 0x1ca18820104 0x61292a88810 0x691ab328104 [(26,.s 0 0xac406800100 0x458040a0814 0xe1901920104 [(15,.s 0 0x8503828104 0x1a00988810 0x1b04120104 [(38,.c 0 0x4404120104 0x5006088810 0x1102028104)]),(33,.c 0 0x88200020104 0x21202000810 0x21006020104)]),(30,.c 0 0x4c001a28100 0x1a40b88804 0x65b001a0104),(43,.c 0 0x84209820104 0x5a93a80800 0x198a320104)]),(12,.s 0 0x91e74181000 0x116c25110 0x31b007a0110 [(2,.s 1 0xc0a10c20100 0x102d4885004 0xb01ec421100 [(20,.c 0 0xc0010d20100 0x100dc805004 0xf00c4621100),(21,.s 0 0x80570021100 0x10a18085004 0x30b002a0100 [(42,.c 0 0x40440220100 0x50000285004 0x10108021100)])]),(27,.s 1 0x90008001100 0x41882a81010 0x4188a300100 [(33,.c 1 0x90200001100 0x1082201010 0x128a200100)]),(31,.s 0 0x80030521110 0x40890885000 0xe0980420110 [(33,.c 0 0x80200021100 0x280404010 0xa0080024100)]),(42,.s 0 0x40140621110 0x51002b84000 0x111045a0110 [(34,.c 1 0x11004021110 0x40004885000 0x40000620110)])]),(20,.s 0 0xc4000d00110 0x6509a21c004 0xa3086e1c110 [(17,.s 1 0x56010820104 0x210d2a1c010 0x6108233c104 [(26,.c 0 0xcc000120100 0x6500281c014 0xab00603c104),(39,.s 0 0x48010820100 0x200d0a1c010 0x6008033c100 [(40,.c 1 0x58010020100 0x60010a1c000 0x28000338100)]),(43,.c 0 0x84000920100 0x5092a14004 0x83082234100)]),(30,.c 0 0x4e040208100 0x61000e1c004 0x2f000114104),(39,.s 0 0x48010308100 0x50084e18010 0x3809c010100 [(14,.s 0 0x48010400110 0x50094804000 0x10084500110 [(21,.c 0 0x48010000110 0x50010104000 0x10000300110)])]),(40,.c 1 0x56012c00100 0x6001821c004 0x20002f18100)]),(26,.s 1 0xcd804020100 0x2400689c014 0xaa103c3c100 [(33,.c 0 0x88200028104 0x21202414010 0x2b006034104)]),(30,.s 0 0x4c240020104 0x65200a9c000 0x2b101638104 [(35,.c 1 0x9800a28104 0x20040a1c000 0x2a101434104)]),(43,.s 0 0x84209820100 0x5293a94004 0x318a634100 [(35,.c 1 0x81810820100 0x9aa14004 0x82183630100)])]
private def r12_5 : Cert := .s 0 0xda440219810 0x448002ae004 0x36968033810 [(9,.s 1 0x5e000220210 0x40250286804 0x303280a6214 [(43,.c 0 0x84208022204 0x4210286800 0x2108224204)]),(20,.s 1 0xec00022a000 0x12058219814 0x1e040133810 [(14,.c 0 0xd4040221010 0x4a010204004 0x1e010121010)]),(28,.s 0 0x9c400229010 0x81020e804 0x36900027014 [(16,.c 0 0x9c400012010 0x4810022004 0x10800230010)]),(33,.c 0 0x9224001b010 0x8208026804 0x3a048231014)]
private def r12_6 : Cert := .s 1 0xe923009c404 0x502f0401610 0x310c01dd204 [(13,.s 1 0x49a30182004 0x402f0411210 0x208c01d3204 [(38,.c 0 0xa54e0012000 0x4010482214 0x21080550210),(43,.c 0 0x81090011200 0xa10483004 0x1a801d2204)]),(35,.s 0 0x89c30004404 0x100f0411410 0x318c0055004 [(15,.c 0 0x18cd0000400 0x1010408414 0x118c0048004)]),(38,.s 0 0x944f0000400 0x2101049c414 0x350801dc004 [(9,.s 1 0x150b0000600 0x80030484414 0xa1080440210 [(30,.c 0 0x1040084604 0x4000400400 0x250000c4004)])])]
private def r12_7 : Cert := .s 1 0x730c081b800 0x8000082e414 0x921e0131c10 [(9,.s 0 0xd8420800610 0x40120026c04 0x32100862214 [(30,.c 0 0x41040822600 0x8000846804 0x6b100060404),(31,.s 0 0x400a0004e00 0x48020822414 0x2a180026804 [(43,.c 0 0x80000822600 0x80806804 0x82180020c00)]),(36,.c 1 0xe0000822210 0x1120806800 0x3120060210)]),(18,.s 0 0xc9c0082a400 0x1004081f814 0x73840071c10 [(29,.c 1 0x13800051c10 0x8000827404 0xa020072814),(32,.s 1 0x4980084b000 0x8004080ec14 0x88140041c10 [(40,.c 0 0x48800809c00 0x1010080c004 0x50900040c00)])]),(35,.s 0 0x88c0082a410 0x120c081f804 0x329e0031c10 [(36,.c 0 0x8046081b010 0x180082e800 0x23900031010)]),(39,.s 0 0x4800082a400 0x200c081e810 0x601a0134400 [(40,.c 0 0x68020818400 0x50020024c00 0x30100938000)])]
private def r12_8 : Cert := .s 0 0x402201d1e10 0x54a22026400 0x369000f3810 [(15,.c 0 0x14a02028400 0x2300080c10 0x16900160000),(43,.s 0 0x84202022600 0x62000d7800 0x82100171400 [(35,.c 0 0x80000051c00 0x802027400 0x2900072800)])]
private def r12_9 : Cert := .s 1 0x47a01053010 0x842010ae800 0x82120179010 [(9,.c 1 0xe4201022210 0x5321086800 0x3120060210),(41,.c 0 0x4601123000 0x5a00082810 0x21800061000)]
private def r12_10 : Cert := .s 0 0xea0102600 0xc02000ae404 0xc2880068200 [(4,.c 0 0xe20122610 0x4028008e400 0x42880068210)]
private def r12_11 : Cert := .s 0 0x8400002a610 0x40800d6804 0x801a0170c10 [(34,.c 0 0x40001a604 0x40000a6c10 0x4000078214)]
private def orbs_12 : List (Nat × Nat × Cert) := [(0,0x1,r12_0),(1,0xa,r12_1),(5,0x20,r12_2),(6,0xc0,r12_3),(8,0x100,r12_4),(21,0x4200000,r12_5),(22,0x8400000,r12_6),(23,0x10800000,r12_7),(25,0x42000000,r12_8),(36,0x11000000000,r12_9),(37,0x22000000000,r12_10),(38,0x44000000000,r12_11)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_12 : checkModesOk l4_12 cands_12 modes_12 badCols_12 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_12 : checkVmCompatOk cands_12 0x3f 0xc0 0x1ff00 0x7fffe0000 0x20000 0x8001c0301 0xf003e01c46 0xf007c00e098 0x11084242500 0x22108434800 0x44a108800c0 0xeef2111922b 0x994c2000034 compat_12 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_12 : checkCandsComplete l4_12 cands_12 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_12 : checkAutsOk l4_12 cands_12 auts_12 orbs_12 = true := by decide
private lemma nodup_12 : cands_12.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_12 : chkMode_12 0 (((1 <<< cands_12.length) - 1) - (((1 <<< cands_12.length) - 1) &&& foldOrbs orbs_12 0)) 0x8868005b400 0xa000a6e14 0x9a1179214 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_0 : checkCertG chkMode_12 compat_12 0x1 0xff7ffeffdd4 6 r12_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_1 : checkCertG chkMode_12 compat_12 0x2 0xf1ffeffefd0 6 r12_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_2 : checkCertG chkMode_12 compat_12 0x20 0x77bffffffc0 6 r12_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_3 : checkCertG chkMode_12 compat_12 0x40 0xfbfff7fff14 6 r12_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_4 : checkCertG chkMode_12 compat_12 0x100 0xffffffbd814 6 r12_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_5 : checkCertG chkMode_12 compat_12 0x200000 0xfef781bfa14 6 r12_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_6 : checkCertG chkMode_12 compat_12 0x400000 0xfdef01df614 6 r12_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_7 : checkCertG chkMode_12 compat_12 0x800000 0xfbde017fe14 6 r12_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_8 : checkCertG chkMode_12 compat_12 0x2000000 0xf6b201ffe10 6 r12_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_9 : checkCertG chkMode_12 compat_12 0x1000000000 0xe6f211ffa10 6 r12_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_10 : checkCertG chkMode_12 compat_12 0x2000000000 0xc0ea01ee614 6 r12_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_12_11 : checkCertG chkMode_12 compat_12 0x4000000000 0x805a01fee14 6 r12_11 = true := by decide
private lemma orbs_ok_12 : checkOrbsG chkMode_12 compat_12 ((1 <<< cands_12.length) - 1) orbs_12 = true := by
  change checkOrbsG chkMode_12 compat_12 0xfffffffffff [(0,0x1,r12_0),(1,0xa,r12_1),(5,0x20,r12_2),(6,0xc0,r12_3),(8,0x100,r12_4),(21,0x4200000,r12_5),(22,0x8400000,r12_6),(23,0x10800000,r12_7),(25,0x42000000,r12_8),(36,0x11000000000,r12_9),(37,0x22000000000,r12_10),(38,0x44000000000,r12_11)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0xfffffffffff - 0x1) &&& compat_12 0) = 0xff7ffeffdd4 by decide, orb_ok_12_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x1)) = 0xffffffffffe by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffffe &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0xffffffffffe - 0x2) &&& compat_12 1) = 0xf1ffeffefd0 by decide, orb_ok_12_1, Bool.true_and]
  rw [show (0xffffffffffe - (0xffffffffffe &&& 0xa)) = 0xffffffffff4 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffff4 &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0xffffffffff4 - 0x20) &&& compat_12 5) = 0x77bffffffc0 by decide, orb_ok_12_2, Bool.true_and]
  rw [show (0xffffffffff4 - (0xffffffffff4 &&& 0x20)) = 0xfffffffffd4 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffd4 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0xfffffffffd4 - 0x40) &&& compat_12 6) = 0xfbfff7fff14 by decide, orb_ok_12_3, Bool.true_and]
  rw [show (0xfffffffffd4 - (0xfffffffffd4 &&& 0xc0)) = 0xfffffffff14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffff14 &&& (1 <<< 8)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 8) = 0x100 by decide, show ((0xfffffffff14 - 0x100) &&& compat_12 8) = 0xffffffbd814 by decide, orb_ok_12_4, Bool.true_and]
  rw [show (0xfffffffff14 - (0xfffffffff14 &&& 0x100)) = 0xffffffffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffe14 &&& (1 <<< 21)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 21) = 0x200000 by decide, show ((0xffffffffe14 - 0x200000) &&& compat_12 21) = 0xfef781bfa14 by decide, orb_ok_12_5, Bool.true_and]
  rw [show (0xffffffffe14 - (0xffffffffe14 &&& 0x4200000)) = 0xffffbdffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffbdffe14 &&& (1 <<< 22)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 22) = 0x400000 by decide, show ((0xffffbdffe14 - 0x400000) &&& compat_12 22) = 0xfdef01df614 by decide, orb_ok_12_6, Bool.true_and]
  rw [show (0xffffbdffe14 - (0xffffbdffe14 &&& 0x8400000)) = 0xffff39ffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffff39ffe14 &&& (1 <<< 23)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 23) = 0x800000 by decide, show ((0xffff39ffe14 - 0x800000) &&& compat_12 23) = 0xfbde017fe14 by decide, orb_ok_12_7, Bool.true_and]
  rw [show (0xffff39ffe14 - (0xffff39ffe14 &&& 0x10800000)) = 0xfffe31ffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffe31ffe14 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0xfffe31ffe14 - 0x2000000) &&& compat_12 25) = 0xf6b201ffe10 by decide, orb_ok_12_8, Bool.true_and]
  rw [show (0xfffe31ffe14 - (0xfffe31ffe14 &&& 0x42000000)) = 0xfffa11ffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffa11ffe14 &&& (1 <<< 36)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 36) = 0x1000000000 by decide, show ((0xfffa11ffe14 - 0x1000000000) &&& compat_12 36) = 0xe6f211ffa10 by decide, orb_ok_12_9, Bool.true_and]
  rw [show (0xfffa11ffe14 - (0xfffa11ffe14 &&& 0x11000000000)) = 0xeefa11ffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xeefa11ffe14 &&& (1 <<< 37)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 37) = 0x2000000000 by decide, show ((0xeefa11ffe14 - 0x2000000000) &&& compat_12 37) = 0xc0ea01ee614 by decide, orb_ok_12_10, Bool.true_and]
  rw [show (0xeefa11ffe14 - (0xeefa11ffe14 &&& 0x22000000000)) = 0xccfa11ffe14 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xccfa11ffe14 &&& (1 <<< 38)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 38) = 0x4000000000 by decide, show ((0xccfa11ffe14 - 0x4000000000) &&& compat_12 38) = 0x805a01fee14 by decide, orb_ok_12_11, Bool.true_and]
  rw [show (0xccfa11ffe14 - (0xccfa11ffe14 &&& 0x44000000000)) = 0x88fa11ffe14 by decide]
  rfl
private lemma no_targets_12 : noTargetsOrbs orbs_12 = true := by decide
private lemma close_cls_12 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 12)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_12 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_12 vm_ok_12 comp_ok_12 auts_ok_12 nodup_12 root_col_12 orbs_ok_12 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_12 Pt]; decide)

-- Class 13 (ncands=45, norbs=13, nauts=1)
private def l4_13 : List Nat := [0xf,0xf0,0x311,0xc21,0x1412,0x944]
private def cands_13 : List Nat := [0x1041,0x1081,0x122,0x222,0x242,0x182,0x282,0x882,0xa02,0x224,0x1024,0x284,0x484,0x1084,0x604,0x1204,0x818,0x128,0x228,0x1028,0x248,0x448,0x1048,0x188,0x288,0x488,0x888,0x1088,0x508,0x1108,0x608,0xa08,0x1208,0x1808,0x1120,0x1220,0x640,0x1240,0x580,0x1180,0x680,0xa80,0x1280,0x1880,0x1a00]
private def compat_13 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x1fdfffbffffc else 0x137ff7ffdffc) else (if i < 3 then 0x1ffbfffdffd3 else (if i < 4 then 0x1ff7fffbfca3 else 0x1fcfffeffea7))) else (if i < 8 then (if i < 6 then 0x1f3fff7fff1b else (if i < 7 then 0x18fffefff607 else 0x15fffbfffe1f)) else (if i < 9 then 0xdff7ffffe27 else (if i < 10 then 0x1ff7fffb31f7 else 0x1ff3fff759ff)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x18fffeff05bf else 0x1ebffdff87ff) else (if i < 14 then 0x137ff7ff43fd else (if i < 15 then 0x1eefbfff25ff else 0xbd6ffff11ff))) else (if i < 19 then (if i < 17 then 0x1ffd7bfeffff else (if i < 18 then 0x1ffbcf71fffb else 0x1ff63ee1fdf7)) else (if i < 20 then 0x1ff0d7b1fbff else (if i < 21 then 0x1fce3e8bffef else 0x1fefad8fffff))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0x1fdcd787fffe else 0x1f3fc07dffdf) else (if i < 25 then 0x18fe306bf7bf else (if i < 26 then 0x1ebfa05fefff else 0x15fd707eff7f))) else (if i < 30 then (if i < 28 then 0x137cd037dffd else (if i < 29 then 0x1fbf8d5dffff else 0x1f78c735ffff)) else (if i < 31 then 0x1eee2ccbbfff else (if i < 32 then 0xdfc3aeafeff else 0xbd416a37fff)))) else (if i < 39 then (if i < 36 then (if i < 34 then 0x7fc53b6ffff else (if i < 35 then 0x1f73dff5fbfb else 0xbd2fff379f7)) else (if i < 37 then 0x1ecfbfcfbfef else (if i < 38 then 0xbc6ffaf7fee else 0x1e3fed7fefdf))) else (if i < 42 then (if i < 40 then 0x133bd77fdfdd else (if i < 41 then 0x18afbcffa7bf else 0xff7afff63f)) else (if i < 43 then 0x56f6ff57bd else (if i < 44 then 0x17df3ffdf7d else 0x1d47fff7eff))))))
private def modes_13 : List (List Nat) := [[0,0,2,3,1,1],[0,0,1,2,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_13 : List (List Nat) := [[0xfffffffffff,0x1ffffefbffff,0x17fdf197cb7f,0x1b5ed62f578f,0x0,0x0,0x0],[0xfffffffffff,0x17fdf197cb7f,0x1b5ed62f578f,0x1dff7a69f5ff,0x1af6b4f3ffb5,0x0,0x0],[0x1ffffefbffff,0x3ffffffff,0xffc0fff3eff,0x17fdf197cb7f,0x1b5ed62f578f,0x0,0x0],[0x3ffffffff,0xffc0fff3eff,0x17fdf197cb7f,0x1b5ed62f578f,0x1dff7a69f5ff,0x1af6b4f3ffb5,0x0]]
private def auts_13 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
private def chkMode_13 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x1fc 0xfe00 0x3ffff0000 0x10000 0xc000e060c 0x3000700011 0xfc00f8038e2 0xc430820024 0x1739c114cb58 0x15052205000 0x1a0284010180 0x1caf2848a403 badCols_13 m U b0 b1 b2
private def c13_0 : Cert := .s 0 0x10221055854 0x4832c886d0 0x15a52b1de06 [(8,.s 0 0x3141348006 0x6116808500 0x15272f85906 [(9,.s 2 0x15240681006 0x236c81300 0x3146b00206 [(16,.s 3 0x2173100100 0x3100591006 0x1043810206 [(21,.s 0 0x2121081100 0x6100a00200 0x4020891306 [(40,.c 0 0x10000010004 0x200200 0x10000010306)])])]),(16,.s 0 0x6113848500 0x1210049d800 0x15052b14d06 [(29,.c 2 0x7842300406 0x10022215500 0x1104011d806),(35,.s 2 0x5840700006 0x10010615900 0x11040915806 [(25,.c 1 0x1000514006 0x100900 0x1802014106)])]),(35,.c 2 0x5846300006 0x10236405900 0x11240f05806)]),(26,.s 0 0x4830048250 0x10024485c50 0x1585078da06 [(32,.s 0 0x4100001050 0x14200e50 0x5110205a06 [(40,.c 0 0x10000000014 0x104000410 0x10110200206)]),(37,.s 0 0x6030040840 0x10024085c40 0x16050285006 [(9,.c 1 0x4281206 0x6034000240 0x16050200006)])]),(31,.s 0 0x4832808250 0x10020685cd0 0x14892c8da06 [(36,.c 0 0x4832808e40 0x10204818c0 0x5892808686),(37,.s 0 0x12020885800 0x6012a00680 0x140b2085e06 [(6,.s 0 0x6030800040 0x22285440 0x6090885006 [(9,.c 0 0x6032800040 0x20281240 0x6092a00206)])])]),(32,.s 0 0x4112800200 0x30100200cc0 0x35012814a46 [(4,.s 0 0x30100000804 0x4112a00490 0x34012814a16 [(12,.c 0 0x20010800010 0x100a01494 0x20110011206)]),(12,.c 0 0x201102004c0 0x100801200 0x21010a106c6)]),(37,.s 0 0x12201855804 0x22022a804c0 0x30230095ac6 [(30,.s 0 0x220208000c0 0x6200891600 0x240600106c6 [(11,.c 0 0x6020800800 0x220090c80 0x6240810006)]),(38,.c 0 0x6201040200 0x22020280cc0 0x24220094a46)]),(41,.s 2 0x21040781006 0x4a12c8d600 0x5872b08616 [(16,.s 0 0x20030140010 0x4802d89610 0x2583281c606 [(21,.c 0 0x4820848610 0x20020a81010 0x2480021c606),(30,.c 0 0x4820818610 0x20020c81010 0x24840018606)])])]
private def c13_1 : Cert := .s 0 0x89060342040 0x224495045 0x8d856b1e605 [(27,.s 0 0x4810048640 0x1048300040 0x58d0319605 [(14,.c 1 0x80354405 0x6890140040 0x6818014005),(37,.c 0 0x10240640 0x6008011040 0x60d0211604)]),(31,.s 0 0x4832c08640 0x81020686040 0x589288d605 [(37,.s 0 0x6030800040 0x88022204640 0x8e090807204 [(19,.s 0 0x6012800040 0x88000085240 0x8e092806204 [(21,.c 1 0x80000207204 0xe080800200 0xc080085044)])]),(39,.c 0 0x812608240 0x9000484440 0x989220d205)]),(32,.s 2 0x89000217005 0x4112a02600 0x4012815645 [(26,.s 0 0x4010000241 0x9004202440 0xd110203205 [(14,.c 0 0x110000040 0xc100202400 0xc014004045)])]),(37,.s 0 0x6032840040 0x88060282440 0x8e252a17004 [(9,.c 0 0x4032800240 0x88260283040 0x8e056a12204),(26,.c 2 0xe004202404 0x50287400 0x2024085044)])]
private def c13_2 : Cert := .s 0 0xc03b840101 0x89268f83004 0x8585631a705 [(11,.s 0 0x4032840901 0xa2c490c00 0x85856b10505 [(32,.c 0 0x89100200000 0x106010c04 0x8d010a10905),(37,.c 0 0x4032840d00 0x88268280800 0x8e056a10504),(39,.s 0 0x12240d00 0x9240580800 0x9056310505 [(35,.s 1 0x1204610804 0x8010100901 0x1a16010105 [(30,.c 0 0x804010800 0x8200400900 0x8844010105)])])]),(14,.s 2 0x4280c494005 0x433ac80500 0xc016916505 [(21,.c 2 0xc2804216005 0x84320282500 0xc00c894505),(43,.c 0 0x6913d40400 0x82120580100 0x4832894505)]),(32,.s 2 0x99000213005 0x16a02700 0x10106811605 [(38,.c 0 0x1104010004 0x80100202600 0x85004010305)]),(37,.s 0 0xc03b840500 0xa22c891000 0x86056212504 [(9,.s 3 0x1807b800100 0x88208a13004 0x10247011204 [(19,.s 1 0x82004212204 0xc004881300 0x16043091104 [(28,.c 2 0x12004091004 0x80010081300 0x8a004012204)])]),(40,.c 0 0x8038840500 0x98228a82000 0x12214090504)]),(40,.s 0 0x80205c2100 0x88a1c30a600 0x10830698705 [(23,.s 0 0xd40101 0x8080070a600 0x10a00818705 [(19,.c 0 0x180100 0x80000b0a200 0x10000898305)])]),(42,.s 0 0x44012840101 0x40204491600 0x5056b10705 [(29,.c 0 0x41040340004 0x40026001500 0x5060311305)])]
private def r13_0 : Cert := .s 0 0x46913848600 0xc330c608090 0x95a1e815e15 [(1,c13_0),(6,c13_1),(8,c13_2),(13,.s 1 0x31285614084 0x24097902211 0x15b128d4205 [(29,.s 3 0x10063106010 0x84312095 0x100c7050205 [(36,.c 0 0x4823040200 0x1024012080 0x25882012205),(41,.c 2 0x20042202005 0x4820216200 0x6842110215)]),(30,.c 0 0x6800810210 0x2240c82014 0x24844012285),(37,.s 1 0x30285216004 0x26097800200 0x142120d4204 [(7,.c 0 0x6013840200 0x12200a84080 0x14292096204)])]),(19,.s 0 0x6013908210 0x8b040380090 0x9d052a1da05 [(26,.s 0 0x8010308a10 0x18040185011 0x1305420ca05 [(38,.c 0 0x41040308804 0x46000088810 0x7044304215),(42,.c 0 0x1040300014 0x40010181010 0x41054204205)]),(31,.s 0 0x46012808810 0xd100028c880 0x17092885015 [(9,.s 1 0x80080a01285 0x4e012800210 0x16092081015 [(36,.c 0 0xc9000000004 0x48080081080 0x85092801205)]),(39,.c 2 0x13000085885 0x92288080 0x1801220d815)]),(41,.s 0 0x6012900211 0xb000195010 0x2d012a14205 [(15,.s 0 0x20010808001 0xc000899010 0x2d050310015 [(25,.c 0 0x9000108010 0x20002088000 0x29000190015)]),(30,.c 0 0xe000810210 0x22000881010 0x2c040010205)]),(42,.s 0 0x4012900211 0x1040185090 0x45052814285 [(21,.c 0 0x4000800210 0x40000a80090 0x44000215205)])]),(20,.s 0 0xc812908600 0xa822c100080 0x3483281de85 [(42,.c 0 0x40000110004 0x224105480 0x44232815205)]),(29,.s 2 0x1d2800215885 0x840c2208680 0x1402201de15 [(26,.s 0 0x6020041011 0x11064004410 0x5704020d805 [(9,.c 1 0x6004001201 0x1064200214 0x57040200005),(35,.c 0 0x4820000010 0x1064200010 0x15840205805)]),(36,.s 0 0x81021040880 0x4822019e00 0xa5880018685 [(42,.c 0 0x41020040000 0x40080011484 0x50a2011205)]),(41,.c 2 0x22002211405 0x484220c600 0x6820019215)]),(30,.s 1 0xa2004401885 0x2c808818e10 0x6840419605 [(33,.s 0 0x8040800091 0xca00809610 0x64840008e85 [(37,.c 0 0xe000800200 0x2240801480 0x2c040000e84)]),(42,.c 0 0x40004800600 0x44000411090 0x4044811615)]),(31,.s 1 0x84092208680 0x18088c05815 0x5481240de05 [(36,.c 0 0x44812808e00 0xc9008408880 0x8d89a801605),(37,.c 2 0x96000205884 0x80092200680 0x1801a805e04)]),(39,.s 0 0x9205054010 0x38002401815 0x31a1461ce85 [(32,.s 0 0x9100000010 0x116200680 0x19012215a15 [(41,.s 0 0x28010000410 0x8002214211 0x20110015605 [(36,.c 0 0x9100010000 0x112001600 0x29010010605)])]),(37,.c 0 0xa001240200 0x22016000480 0x38210215a84)]),(41,.s 0 0x20108040005 0x3308411010 0x27812818615 [(14,.s 0 0x20018840011 0x690aa00410 0x26b10014005 [(22,.c 0 0x4812840410 0x20000c00010 0x24812014404)]),(21,.c 2 0x22000211405 0x4b00208600 0x6808819215)])]
private def c13_3 : Cert := .s 0 0x184210e7810 0x88a1c20a690 0x14cb02bdea1 [(23,.s 2 0x1f0000215881 0x9c0a08680 0x1080081fe11 [(19,.s 2 0x1f0000095801 0xc0289280 0x10000a1ca91 [(13,.c 0 0xc0802010 0x30000a80090 0x300c0096201)]),(33,.s 0 0x70000042810 0x640203490 0x70440a04e81 [(15,.c 0 0x400848010 0x20200a09080 0x30440200091),(35,.c 1 0x20040206881 0x30200801810 0x10a40005081)]),(34,.s 1 0xa0080a04281 0x6048001b810 0x540855211 [(40,.c 2 0x90400a00281 0x180180218080 0x80812211)])]),(25,.s 2 0x1e0002014621 0x7a20a0480 0x84200b62b1 [(11,.s 1 0x800800308a1 0x8422020c10 0xd820d0421 [(33,.c 0 0x8402040430 0x8a000000a0 0xc02020c91)]),(15,.c 0 0x284200e0090 0x88222008010 0x204820b80a1),(35,.c 1 0xa0280014021 0x280a0022090 0x8220340a1)]),(30,.s 0 0xc80001a610 0x8862c0a3810 0x4c600b9ea1 [(41,.c 0 0x28428022010 0xca0809b610 0x24c60038621),(42,.c 0 0x404200a1010 0x40244000480 0x44600b16b1)]),(32,.s 0 0xc100010030 0xa05042024a0 0x3c404035c91 [(9,.s 1 0xa40042102a1 0x38404023010 0x14500031221 [(28,.c 2 0xb04040102a1 0x80114001080 0x8100013231)]),(28,.c 0 0x10500015020 0x881040024b0 0xb8410017811)]),(41,.s 0 0xc828058230 0x8228287410 0x24a100bd221 [(34,.c 0 0x20408242010 0x421800b010 0x2441021c221)]),(42,.s 0 0x404200e1010 0x442802004a0 0x46a40b5231 [(28,.c 0 0x484050410 0x40210081010 0x404940146a1)])]
private def c13_4 : Cert := .s 1 0x248856186a0 0x304a58a5810 0x14c400fde22 [(25,.s 0 0x502048430 0x201204a88a0 0x20422034e12 [(31,.s 0 0x4204a0810 0x2240cea0 0x4800ac2b2 [(35,.c 1 0x4248a0 0xa0020812 0x882004022)]),(33,.c 1 0x2020002caa0 0x20c02020c10 0xc0204c6a2),(35,.c 1 0x200004348a0 0x20822020810 0x802014022)]),(28,.s 0 0x10501054820 0xb044896a0 0x10c1401ce92 [(31,.s 0 0x810008690 0x10400485810 0x10c9000ce82 [(5,.s 2 0xc10080412 0x10080485c00 0x1001040d832 [(9,.c 0 0x10400000010 0x80481030 0x10490000222)])]),(41,.c 2 0x20400491012 0xa10485600 0x910018632)]),(32,.s 1 0x4004a11690 0x30504820a20 0x34400031812 [(14,.c 1 0x20404234480 0x24100820030 0x4504014022)]),(33,.s 0 0x801a486b0 0x30600821810 0x30c4022cea2 [(38,.s 1 0x24a01008e00 0x20401024890 0x4c4006c682 [(21,.c 2 0x20400220492 0x4a00204680 0x4800028a12)])])]
private def r13_1 : Cert := .s 0 0x184290e7810 0x881c82020b0 0x14df28ade20 [(0,c13_3),(1,c13_4),(16,.s 2 0x1e48006186a0 0x104706a5880 0x1cc280bfe30 [(23,.s 2 0x1e0800618680 0x10540685880 0x10c0089de10 [(13,.c 3 0x9400c6010 0x10400612090 0x10d008d0200)]),(25,.s 0 0x88100442030 0x205224a04a0 0xa84200bea90 [(35,.c 0 0x8800012030 0xa8002022090 0xa08204348a0),(42,.c 0 0x404200e0010 0x40002400480 0x4204b42b0)]),(32,.s 0 0xc100000030 0xa8010222490 0xb45100358a0 [(9,.c 0 0x30500020020 0xc100013030 0xbc410230290)])]),(22,.s 2 0x1f0400425880 0x48c0c086a0 0x1cc0082fe30 [(25,.s 2 0x1e0802408680 0x480424880 0x8c0202ee10 [(5,.s 0 0x20480042010 0x4000202ac10 0x6048042ca20 [(35,.c 1 0xa0000426820 0x20080020810 0x882404020),(43,.c 0 0x80000068810 0x482008c00 0x80480424230)])]),(26,.s 0 0xc000442230 0x4881400a410 0x54c1042da20 [(30,.c 1 0x404421c10 0x4c80002aa20 0x4c44008630)]),(28,.s 0 0x18001447810 0xa8480002490 0x70c9040dc00 [(5,.s 0 0x80104a630 0x10400407810 0xf0c1000ce20 [(31,.s 0 0x4008000ac20 0x5040040f800 0x90490004430 [(9,.c 1 0x80010003210 0x480400220 0xd0490000010),(35,.c 0 0x810000010 0x80080002030 0x10890405820)])]),(9,.c 0 0x8481003010 0x78000402090 0xf0490001200)])]),(26,.s 0 0x184200e7810 0x8044202430 0x14c702ada20 [(32,.c 0 0x18400027010 0xc104002430 0x14510225a20),(42,.s 0 0x4200e5010 0x4024000630 0x444102a5220 [(30,.c 0 0x404200a1010 0x40044000400 0x44600a1230)])]),(33,.s 0 0x18401066810 0x82402030b0 0x14c52a2cea0 [(41,.s 0 0xc81284a610 0x8240203030 0x24c52a28620 [(14,.c 0 0xc812840010 0x28400a22410 0x24e12024020)]),(42,.s 0 0x8442b0 0x642a01410 0x404522246a0 [(38,.c 0 0x40000060010 0x440204490 0x44640024200)])]),(41,.s 1 0x24802a28620 0x284280a7010 0x4d608cd220 [(28,.c 2 0xc00085220 0x20110089400 0x28018006630)]),(42,.s 0 0x404200e1010 0x400c02004a0 0x44f28a1230 [(14,.c 0 0x40030840010 0x40a2a00430 0x444900a40a0)])]
private def c13_5 : Cert := .s 0 0x44309010208 0x50108225c81 0x1c2c0137a0b [(22,.s 0 0x4801410a08 0x80c2402c02 0xd8c003628a [(12,.s 0 0x48801011008 0x480c0400480 0x18c003140a [(9,.c 0 0x49001020080 0x480c0401000 0x10c0030282)]),(40,.c 0 0x800400208 0x10000420480 0x1888003220a),(42,.c 2 0x44002010608 0x10c2024480 0x5000434288)]),(25,.s 2 0x143802024480 0x38201060b 0x900013628b [(11,.c 3 0x108b82100008 0x8000110483 0x80203080b)]),(35,.s 0 0x4801011800 0x9248302802 0xd840337083 [(31,.c 2 0x14800225081 0x9088200082 0x19008027803),(40,.c 0 0x8800300080 0x18208112000 0x10a00230083)]),(36,.s 0 0x48009012209 0x4c388003480 0x538003120b [(11,.c 3 0x10038800080a 0x4000010c81 0x400803000b)]),(37,.s 0 0x6201010208 0xa0c0202482 0x1c2c0037a0a [(27,.c 2 0x6000210688 0x100c0225c80 0x10008035a08)])]
private def r13_2 : Cert := .s 0 0x4491b840208 0x49148382482 0x1d852b17a0b [(15,.s 0 0xc03b848000 0x8228c9100b 0x545231808b [(17,.s 0 0x4201018008 0x9040708082 0x1d24013100b [(25,.c 1 0x280520081 0x9080118002 0x900203008b),(27,.s 1 0x11080320080 0x4080119001 0x15008031009 [(30,.c 0 0x28080 0x48008000 0x4040031089)]),(31,.c 0 0x11000028000 0x8080608082 0x1d08002100b)]),(31,.s 2 0x15480481081 0x1068808a 0xc0a8a0100b [(25,.c 0 0x9420008000 0x2488088 0x94a200000b)]),(40,.c 2 0x1060849000b 0x218788080 0x8020b1008b)]),(17,c13_5),(22,.s 0 0x48081052802 0x44812c01a08 0xdcd281268a [(14,.c 0 0x48481042400 0x4c812c02088 0x4c9281440a),(40,.c 0 0x10400440000 0x810c00688 0x18c9081220a)]),(29,.s 2 0x107842301480 0x2201520b 0x41040312e8b [(31,.s 0 0x51020006800 0x44802202e88 0x158a200420b [(12,.c 2 0x4280000120b 0x1080201480 0x102020068b),(37,.c 0 0x6002000208 0x12020204c80 0x140a2006a0a)]),(40,.c 0 0x2800142000 0x10020302480 0x1282001020b)]),(31,.s 0 0x4c81a802208 0x58408287c80 0x14c92885a0b [(36,.s 0 0x49008002802 0x44012882e89 0xd49a80120b [(35,.c 0 0x812802800 0x9008002882 0xd89a801003)]),(37,.s 0 0x6012800208 0x12400a85c80 0x1c492087a0a [(27,.c 1 0x10480205c80 0x6090000200 0x14418005a08)])]),(33,.s 0 0x46013842801 0x41640303c80 0xf452b0068b [(14,.c 2 0x4c12a00489 0x48200206482 0x4e01290200b),(35,.s 0 0x9041102802 0x4202803801 0xd852b00083 [(40,.c 0 0x8800902000 0x18200302080 0x10a10800003)]),(40,.c 2 0x1041020068b 0x2200a00480 0xa01090220b)]),(34,.s 0 0x52501055800 0x43140302082 0x15452917a0b [(27,.c 0 0x12400155800 0x3048300080 0x15450215a89)]),(37,.s 0 0x800924220a 0x10008097c80 0x1e012a15a0a [(30,.c 0 0x6000013800 0x8882e88 0xe04881120a)])]
private def r13_3 : Cert := .s 0 0x40011868901 0xc924078b802 0x8d850b32723 [(14,.s 2 0xcc01ac80101 0xe2c494400 0x6d16910521 [(1,.s 0 0x25215e0120 0x6b16d00420 0x4c328b4502 [(21,.s 0 0x24218e4020 0x6a04810420 0x4c202b4502 [(32,.c 0 0x504010020 0x4100a00520 0x4404834102)])]),(13,.s 0 0x23215c4020 0x2d04712020 0x4e36894101 [(17,.c 0 0x6903500020 0x2304716020 0x4a06034101)]),(17,.s 0 0x2101524021 0x86b0c510020 0x4802234501 [(39,.c 0 0x2903700400 0xa304514000 0x8802234501),(42,.c 0 0x40204014000 0x44002700420 0x4204534121)]),(21,.s 0 0x23290c4020 0x82d04210420 0x4e2c894501 [(39,.c 0 0x2901240400 0xa300080100 0x8804214501),(42,.c 0 0x404200c0100 0x40204214400 0x4624894121)])]),(25,.s 0 0xb100552022 0x82b02508620 0x9c220ba702 [(0,.s 0 0x4080005ae20 0xc16200aa800 0x1c220b0721 [(20,.s 0 0x880011a620 0x886201a2800 0xc220b8f21 [(42,.c 2 0x40002010601 0x6220a0500 0x4001b0321)]),(32,.c 0 0x500020120 0x89102002420 0x89400032b01),(39,.c 0 0x802048e00 0x9200098800 0x9802030701)]),(11,.s 0 0x2300550820 0x8b102500422 0x896200b0902 [(35,.c 1 0x80200120102 0x9020510820 0x9802030122)]),(42,.c 1 0x4220e0700 0x1200550220 0x416200b0100)]),(26,.s 0 0x4b14034a002 0x46104408621 0xd4607a3323 [(11,.s 0 0x6920440820 0x9464700c00 0xfd50320123 [(19,.c 0 0xb040300022 0x2004180820 0xd050280903)]),(28,.s 2 0x11c04489600 0x48010483102 0x4a90410a622 [(0,.s 3 0x89101c8020 0x8000103521 0x9040c1301 [(42,.c 0 0x404000c1100 0x41004100420 0x1410181321)])]),(35,.c 2 0x14804021001 0x9064202102 0x19040723023),(40,.s 0 0x125200e8020 0x2104408621 0x184206a2303 [(20,.c 0 0x18420180020 0x800410a620 0x104240a8303)])]),(27,.s 2 0x15c08018600 0x18021901 0x6800139e21 [(21,.c 0 0x2400248520 0x6808018220 0x14c00231f01),(30,.s 0 0x440008c00 0x6808018820 0x6c40031521 [(9,.c 0 0x2400021120 0x2048000020 0x4440031301)])]),(29,.s 2 0xd1040203002 0x482001b720 0x87840318622 [(0,.s 0 0x821058e20 0x81060302800 0x5840319721 [(40,.c 0 0x800158620 0x90020302020 0x10820018701),(42,.c 0 0x41040140000 0x40020201500 0x5060111321)]),(11,.c 0 0x6820050820 0x81060300c00 0x87840110122)]),(32,.s 0 0x10500011820 0x88100202622 0x98410831b03 [(36,.s 0 0x81100020022 0x100013a21 0x85010830f03 [(34,.s 0 0x1100010022 0x84110802221 0x5410811303 [(11,.c 0 0x500010820 0x81100000022 0x5410810903)]),(39,.c 0 0x9100010000 0x110000e00 0x9010031b01)]),(38,.c 0 0x500020800 0x84100202500 0x4400030f03)]),(34,.s 2 0x15600411201 0x80250703102 0x86040b1a223 [(11,.c 0 0x2400150820 0x83240700022 0x85450a10903),(42,.c 0 0x41440340000 0x40210c01100 0x5450b10321)]),(37,.s 0 0x122018c1820 0xe000a12620 0x1c2100b1b02 [(30,.s 0 0x8a040800022 0x2200890e20 0x88240033b02 [(38,.c 1 0x840000a2d00 0x2200030a00 0x4240090702)]),(43,.c 0 0x2001850a20 0x92000aa1020 0x140100b1f00)]),(40,.s 0 0x182005c0000 0x8880031a620 0x10a104b8723 [(23,.s 0 0x10200550000 0x80800f0a600 0x10a00818703 [(19,.c 1 0x80000a02303 0x918200 0x10000098103)])])]
private def c13_6 : Cert := .s 0 0x6113d00029 0x8238c510420 0x140b2835c09 [(21,.s 0 0x46181010420 0xd2100225801 0x1c0a8835c29 [(26,.c 0 0x12120024820 0x4a104200420 0x5c020225809),(33,.c 0 0x46201001008 0x4a000a04420 0x3c200825829),(41,.c 0 0xa128804020 0x22100220420 0x2c028835009)]),(30,.s 1 0xa024c020c20 0x2e020831801 0x6040011429 [(22,.s 0 0x8040400820 0xe0004420c00 0xec040031028 [(23,.c 1 0x811408 0xe0000c00800 0xe0040011008)]),(42,.c 0 0x40020820000 0x264800420 0x44040031429)]),(36,.s 2 0x8d006011409 0x160396020c00 0x64038831809 [(5,.s 0 0x81309400020 0x20136420c20 0xa1238031809 [(31,.s 2 0x8100a401009 0xba000420 0x40080401c29 [(17,.c 0 0xc1000020800 0x40088400c20 0x81082021429)]),(42,.c 0 0x1220400020 0x40016420420 0x41230031009)]),(22,.s 0 0x9001c00800 0xe0016420c00 0xed010831008 [(31,.c 2 0x8d002401408 0x92820400 0x44010c21808)])]),(39,.s 0 0x22111520801 0x12306505400 0x38210035809 [(31,.c 0 0x12000425800 0xa082400400 0x18090025809)]),(41,.c 0 0x6300511028 0x212ad04420 0x24238835009),(42,.s 2 0x44006011409 0x2a6824400 0x4020d35029 [(28,.c 0 0x40004014000 0x40280501420 0x94114429)])]
private def r13_4 : Cert := .s 0 0x58001065801 0xce30c500020 0x36110725c61 [(1,.s 0 0x22131560860 0x3146504422 0x2527003584a [(21,.s 0 0x6281851020 0x32024820c60 0x342a023184a [(14,.s 1 0x200a5a24000 0x26185010420 0x402087440a [(6,.c 3 0x3a0040042 0x24214440 0x4874002),(33,.c 0 0x6201840028 0x22000a00420 0x2420002400a)]),(32,.c 1 0x14004831400 0x20100a20860 0x3400021184a)]),(23,.s 0 0x32000840440 0x23c0d01000 0x311c0114442 [(3,.s 1 0x212c0501400 0x32080814800 0x11040114c0a [(32,.c 1 0x30000015c00 0x21100800800 0x1100081500a)]),(11,.c 0 0x2200c40800 0x21c0900400 0x13c0510802)]),(31,.s 0 0x40a0400c60 0x11022425840 0x1509002442a [(37,.c 1 0x100a2025c00 0x6090000060 0x1603002580a)]),(40,.c 0 0x12120560020 0x2304510420 0x1023003000a)]),(3,c13_6),(16,.s 0 0x22131560860 0x8b142704420 0xbd070035841 [(23,.s 0 0x3100d40400 0xe2100700040 0x71000815c41 [(30,.c 0 0x2040800400 0xe2000c01000 0xe0040010c41)]),(27,.s 0 0x3008144020 0x22010320c60 0x35018035841 [(30,.c 0 0x48000020 0x20008020c40 0x26040031861)]),(42,.c 2 0x44002211401 0x1072224400 0x5020535021)]),(23,.s 2 0x1e1040701400 0x10380401841 0x13040b00c41 [(14,.c 0 0x22180540400 0xc2300700040 0x60080a04441)]),(25,.c 2 0xe8002020c41 0x1013a2004400 0x23020524861),(29,.s 0 0x72021040840 0xc6084001001 0x350e0301c61 [(14,.c 0 0x46081140420 0xe2020200040 0x240a4104461)]),(30,.c 0 0x48040000420 0xce20c401000 0x26040421c61),(31,.s 0 0x42010420860 0x8b008604420 0xcd098025841 [(40,.c 0 0x8088000420 0x98008600000 0x12090420421)]),(36,.c 0 0x49001040420 0xcc30c401000 0x25110421c61)]
private def r13_5 : Cert := .s 0 0x6913d40028 0xa25207a2060 0x24c328b404b [(26,.s 0 0x6110540029 0x4a104702022 0x4c4302a600b [(6,.s 0 0x8020742042 0x6034400041 0xe4103a6003 [(32,.c 2 0xc010222003 0x504206000 0x414024043),(35,.c 0 0x4830400040 0x8024702040 0xc810326003)]),(35,.c 2 0xc010222003 0x824206000 0x814520023)]),(27,.s 0 0x22010340060 0x6008110029 0x24410234049 [(31,.s 0 0x6080000021 0x2018200068 0x4490224049 [(35,.c 0 0x810200060 0x4088000060 0x4890224001)]),(35,.c 0 0x4800110020 0x20018300060 0x24810234041)]),(31,.s 2 0xc2c202a6000 0x84092a02009 0x4432ca4069 [(1,.c 1 0x4a06a4000 0x6892800060 0x6c328a400a),(39,.s 0 0x8080000040 0x812680048 0x8892224009 [(37,.c 0 0x20000a4000 0xa082200000 0x80900a4048)])]),(33,.s 0 0x2001164023 0x6a12900028 0x24c12a2404b [(13,.c 2 0x4c12a02009 0x20200226040 0x26012920069),(39,.c 0 0x2803340008 0xa200104000 0x28812224049),(42,.c 0 0x400164020 0x40200300020 0x44412a24009)]),(39,.c 0 0x2903340008 0xa100594000 0x28812234049),(42,.c 0 0x4201e4020 0x40000710020 0x444328b4009)]
private def r13_6 : Cert := .s 0 0x32421868860 0x8b040f8b022 0xbd460332a4b [(25,.s 0 0x8b100542020 0x225225a0860 0xa94200b2a4b [(15,.c 2 0x8900201000b 0x204220a8040 0x204205b006b),(35,.c 0 0x820410860 0x89022502842 0xa9800132023),(42,.c 0 0x14205e0020 0x40002500020 0x414200b0209)]),(27,.s 0 0x3440348020 0x22018028861 0x25c50331849 [(9,.s 0 0x12400121020 0x22018300060 0x34410231241 [(30,.c 1 0x6008011201 0x20400020260 0x26440031001),(36,.c 0 0x1408020000 0x20018001040 0x25410030261)]),(40,.c 0 0x12400160020 0x2818308020 0x10c10238009)]),(28,.s 2 0xc800001320b 0x13041008b840 0x32500590a6b [(35,.s 0 0x20011000841 0x89000503802 0xa9810112063 [(40,.c 0 0x8810100020 0x98000502020 0x10810410003)]),(36,.s 0 0x60111048860 0x8910048b020 0xe9010012a4b [(34,.s 0 0x1501058020 0x2010040b861 0xa1410410a4b [(42,.c 0 0x1400050020 0x40000401020 0x41410010209)])])]),(32,.s 0 0x30500020860 0x84100a02229 0x3d400830a4b [(12,.s 0 0x8100801020 0xa8400a20060 0x2050003124b [(36,.c 2 0x8900001120b 0x20500021040 0x2040083026b)])]),(35,.c 0 0xc821810020 0x89060f03002 0xb5840332863),(42,.s 0 0x40000860020 0x1440f81020 0x45440330209 [(29,.c 0 0x1060340020 0x40020001000 0x45040310229)])]
private def r13_7 : Cert := .s 0 0x525200e8840 0x46114008209 0x1d4703a2a4b [(5,.s 0 0x125205e1820 0x3144702020 0x114702a3a0b [(15,.s 0 0x100204c9020 0x1444308020 0x1147078100b [(17,.c 0 0x11000028020 0x40709022 0x1104432000b)]),(35,.c 2 0x10804021801 0x1074202002 0x11040723823),(42,.s 0 0x4140229 0x1440781020 0x41454220209 [(29,.c 0 0x1060340020 0x40020001000 0x41044300229)])]),(12,.s 0 0x4b140348002 0x42904489208 0x985432024b [(29,.c 0 0x42820048040 0x1060301042 0x4384430820b),(34,.c 1 0x14401241 0x43544308200 0x145034004b)]),(22,.s 0 0x800044284a 0x11404420840 0x1dc1002a20a [(30,.s 0 0x4800400a48 0x40004422842 0x4cc4002220a [(15,.c 0 0x400028040 0x4004408008 0xc44042004a)]),(42,.c 0 0x1400460000 0x40004400000 0x45410020208)]),(35,.c 0 0x4830000840 0x9064302842 0x1d850322003)]
private def r13_8 : Cert := .s 0 0x2810348220 0x32408120860 0x34c90229a41 [(3,.s 3 0x102018108028 0x6080301021 0x24088021809 [(30,.c 0 0x22400028820 0x2048008020 0x24440021809)]),(30,.s 0 0x20408020840 0x4808009200 0x24c40028a61 [(37,.c 1 0x20408020a00 0x6000001a60 0x26440021000)]),(36,.c 2 0x21410021841 0x104880009220 0x24818028a61)]
private def r13_9 : Cert := .s 0 0x8304134a022 0x6802009228 0xb5860302a4a [(0,.s 0 0x81061342840 0x4822009a60 0xb584030a221 [(3,.s 0 0x51021008800 0xc00c030a820 0x150e2101029 [(41,.c 0 0x1040308020 0x2002000b020 0x25062300009)]),(31,.s 0 0x40802008a40 0xd1020202840 0x158a2008221 [(12,.c 0 0x40800008260 0xc1020200040 0x18a0009221)]),(42,.c 0 0x1060340000 0x40022001000 0x45040300221)]),(31,.s 1 0x900a0202840 0x6882008228 0x54822000a4a [(12,.s 0 0x8002020024a 0x42820009040 0xc288020822a [(36,.c 3 0x4002000004a 0x40800009260 0x88000822a)]),(36,.s 1 0x81082002002 0x40a0008a60 0x8580000a22a [(42,.c 0 0x44080000020 0x41002000000 0x50a0000228)])]),(42,.c 0 0x1060340020 0x40022001000 0x45040300228)]
private def r13_10 : Cert := .s 0 0x4081220aa08 0x514004ab800 0x15c92220229 [(1,.s 0 0x12400828860 0x6812c89228 0x14c92020a4a [(21,.c 2 0x680028120a 0x104800a1840 0x10400a28a6a),(36,.c 3 0x8000006a 0x4812c89260 0x4812828a0a)]),(6,.s 2 0x8dc12a0a200 0x82080223001 0x6812c29241 [(19,.c 1 0x4092003201 0x8b080a08000 0x8d012280241)]),(23,.s 2 0x91400a02209 0x80080683800 0x42000c89a09 [(35,.c 0 0x800c00800 0x91000602800 0x11880801001)]),(37,.c 0 0x124000a1820 0x8a080202020 0x1c4920a1a08),(39,.c 2 0x190004a1001 0x892681208 0x10812228a09),(43,.s 2 0x85012600209 0x104806a1800 0x144120a9a29 [(35,.c 2 0x91002221801 0x4892200000 0x14810421821)])]
private def r13_11 : Cert := .s 0 0x32501048860 0x8334070b022 0xb5452b02a4b [(42,.c 0 0x1440340020 0x40200501020 0x45452a00209)]
private def r13_12 : Cert := .c 0 0x41000060000 0x40240781020 0x5052b20229
private def orbs_13 : List (Nat × Nat × Cert) := [(2,0x4,r13_0),(4,0x10,r13_1),(7,0x80,r13_2),(8,0x100,r13_3),(10,0x400,r13_4),(14,0x4000,r13_5),(16,0x10000,r13_6),(26,0x4000000,r13_7),(27,0x8000000,r13_8),(29,0x20000000,r13_9),(31,0x80000000,r13_10),(34,0x400000000,r13_11),(42,0x40000000000,r13_12)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_13 : checkModesOk l4_13 cands_13 modes_13 badCols_13 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_13 : checkVmCompatOk cands_13 0x3 0x1fc 0xfe00 0x3ffff0000 0x10000 0xc000e060c 0x3000700011 0xfc00f8038e2 0xc430820024 0x1739c114cb58 0x15052205000 0x1a0284010180 0x1caf2848a403 compat_13 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_13 : checkCandsComplete l4_13 cands_13 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_13 : checkAutsOk l4_13 cands_13 auts_13 orbs_13 = true := by decide
private lemma nodup_13 : cands_13.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_13 : chkMode_13 0 (((1 <<< cands_13.length) - 1) - (((1 <<< cands_13.length) - 1) &&& foldOrbs orbs_13 0)) 0x32101068861 0x6b12c89228 0xbd852b22a4b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_0 : checkCertG chkMode_13 compat_13 0x4 0x1ffbfffdffd3 6 r13_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_1 : checkCertG chkMode_13 compat_13 0x10 0x1fcfffeffea3 6 r13_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_2 : checkCertG chkMode_13 compat_13 0x80 0x15fffbfffe0b 6 r13_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_3 : checkCertG chkMode_13 compat_13 0x100 0xdff7ffffe23 6 r13_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_4 : checkCertG chkMode_13 compat_13 0x400 0x1ff3fff7586b 6 r13_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_5 : checkCertG chkMode_13 compat_13 0x4000 0x1eefbfff206b 6 r13_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_6 : checkCertG chkMode_13 compat_13 0x10000 0x1ffd7bfeba6b 6 r13_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_7 : checkCertG chkMode_13 compat_13 0x4000000 0x15fd707eba6b 6 r13_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_8 : checkCertG chkMode_13 compat_13 0x8000000 0x137cd0369a69 6 r13_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_9 : checkCertG chkMode_13 compat_13 0x20000000 0x1f78c334ba6b 6 r13_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_10 : checkCertG chkMode_13 compat_13 0x80000000 0xdfc12eaba6b 6 r13_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_11 : checkCertG chkMode_13 compat_13 0x400000000 0x1f7353f4ba6b 6 r13_11 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_13_12 : checkCertG chkMode_13 compat_13 0x40000000000 0x5252fe1229 6 r13_12 = true := by decide
private lemma orbs_ok_13 : checkOrbsG chkMode_13 compat_13 ((1 <<< cands_13.length) - 1) orbs_13 = true := by
  change checkOrbsG chkMode_13 compat_13 0x1fffffffffff [(2,0x4,r13_0),(4,0x10,r13_1),(7,0x80,r13_2),(8,0x100,r13_3),(10,0x400,r13_4),(14,0x4000,r13_5),(16,0x10000,r13_6),(26,0x4000000,r13_7),(27,0x8000000,r13_8),(29,0x20000000,r13_9),(31,0x80000000,r13_10),(34,0x400000000,r13_11),(42,0x40000000000,r13_12)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffffff &&& (1 <<< 2)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 2) = 0x4 by decide, show ((0x1fffffffffff - 0x4) &&& compat_13 2) = 0x1ffbfffdffd3 by decide, orb_ok_13_0, Bool.true_and]
  rw [show (0x1fffffffffff - (0x1fffffffffff &&& 0x4)) = 0x1ffffffffffb by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffffffb &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x1ffffffffffb - 0x10) &&& compat_13 4) = 0x1fcfffeffea3 by decide, orb_ok_13_1, Bool.true_and]
  rw [show (0x1ffffffffffb - (0x1ffffffffffb &&& 0x10)) = 0x1fffffffffeb by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffffeb &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x1fffffffffeb - 0x80) &&& compat_13 7) = 0x15fffbfffe0b by decide, orb_ok_13_2, Bool.true_and]
  rw [show (0x1fffffffffeb - (0x1fffffffffeb &&& 0x80)) = 0x1fffffffff6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffff6b &&& (1 <<< 8)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 8) = 0x100 by decide, show ((0x1fffffffff6b - 0x100) &&& compat_13 8) = 0xdff7ffffe23 by decide, orb_ok_13_3, Bool.true_and]
  rw [show (0x1fffffffff6b - (0x1fffffffff6b &&& 0x100)) = 0x1ffffffffe6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffffe6b &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x1ffffffffe6b - 0x400) &&& compat_13 10) = 0x1ff3fff7586b by decide, orb_ok_13_4, Bool.true_and]
  rw [show (0x1ffffffffe6b - (0x1ffffffffe6b &&& 0x400)) = 0x1ffffffffa6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffffa6b &&& (1 <<< 14)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 14) = 0x4000 by decide, show ((0x1ffffffffa6b - 0x4000) &&& compat_13 14) = 0x1eefbfff206b by decide, orb_ok_13_5, Bool.true_and]
  rw [show (0x1ffffffffa6b - (0x1ffffffffa6b &&& 0x4000)) = 0x1fffffffba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffba6b &&& (1 <<< 16)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 16) = 0x10000 by decide, show ((0x1fffffffba6b - 0x10000) &&& compat_13 16) = 0x1ffd7bfeba6b by decide, orb_ok_13_6, Bool.true_and]
  rw [show (0x1fffffffba6b - (0x1fffffffba6b &&& 0x10000)) = 0x1ffffffeba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffeba6b &&& (1 <<< 26)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 26) = 0x4000000 by decide, show ((0x1ffffffeba6b - 0x4000000) &&& compat_13 26) = 0x15fd707eba6b by decide, orb_ok_13_7, Bool.true_and]
  rw [show (0x1ffffffeba6b - (0x1ffffffeba6b &&& 0x4000000)) = 0x1ffffbfeba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffbfeba6b &&& (1 <<< 27)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 27) = 0x8000000 by decide, show ((0x1ffffbfeba6b - 0x8000000) &&& compat_13 27) = 0x137cd0369a69 by decide, orb_ok_13_8, Bool.true_and]
  rw [show (0x1ffffbfeba6b - (0x1ffffbfeba6b &&& 0x8000000)) = 0x1ffff3feba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffff3feba6b &&& (1 <<< 29)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 29) = 0x20000000 by decide, show ((0x1ffff3feba6b - 0x20000000) &&& compat_13 29) = 0x1f78c334ba6b by decide, orb_ok_13_9, Bool.true_and]
  rw [show (0x1ffff3feba6b - (0x1ffff3feba6b &&& 0x20000000)) = 0x1fffd3feba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffd3feba6b &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0x1fffd3feba6b - 0x80000000) &&& compat_13 31) = 0xdfc12eaba6b by decide, orb_ok_13_10, Bool.true_and]
  rw [show (0x1fffd3feba6b - (0x1fffd3feba6b &&& 0x80000000)) = 0x1fff53feba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fff53feba6b &&& (1 <<< 34)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 34) = 0x400000000 by decide, show ((0x1fff53feba6b - 0x400000000) &&& compat_13 34) = 0x1f7353f4ba6b by decide, orb_ok_13_11, Bool.true_and]
  rw [show (0x1fff53feba6b - (0x1fff53feba6b &&& 0x400000000)) = 0x1ffb53feba6b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffb53feba6b &&& (1 <<< 42)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 42) = 0x40000000000 by decide, show ((0x1ffb53feba6b - 0x40000000000) &&& compat_13 42) = 0x5252fe1229 by decide, orb_ok_13_12, Bool.true_and]
  rw [show (0x1ffb53feba6b - (0x1ffb53feba6b &&& 0x40000000000)) = 0x1bfb53feba6b by decide]
  rfl
private lemma no_targets_13 : noTargetsOrbs orbs_13 = true := by decide
private lemma close_cls_13 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 13)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_13 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_13 vm_ok_13 comp_ok_13 auts_ok_13 nodup_13 root_col_13 orbs_ok_13 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_13 Pt]; decide)

-- Class 14 (ncands=45, norbs=8, nauts=4)
private def l4_14 : List Nat := [0xf,0xf0,0x311,0xc21,0x1412,0x1844]
private def cands_14 : List Nat := [0x1081,0x122,0x222,0x142,0x242,0x182,0x282,0x882,0x902,0xa02,0x124,0x224,0x184,0x284,0x484,0x504,0x604,0x818,0x128,0x228,0x1028,0x148,0x248,0x448,0x188,0x288,0x488,0x888,0x1088,0x508,0x908,0x1108,0x608,0xa08,0x1208,0x1120,0x1220,0x540,0x640,0x580,0x980,0x1180,0x680,0xa80,0x1280]
private def compat_14 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xdffeffffffe else 0x1ff7fffbfad1) else (if i < 3 then 0x1feffff7f5a9 else (if i < 4 then 0x1fdfffdffec5 else 0x1fbfffbffda3))) else (if i < 8 then (if i < 6 then 0x1c7ffeffee15 else (if i < 7 then 0x3fffdffdd0b else 0x16fff7fffc1f)) else (if i < 9 then 0x1effbffffc55 else (if i < 10 then 0x17fdfffffc2b else 0x1ff7fffb63fd)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x1feffff6d3fb else 0x1c7ffeff0bdf) else (if i < 14 then 0x3fffdfe87bf else (if i < 15 then 0x1b7ffbfe0fff else 0x1f5fdffe2bff))) else (if i < 19 then (if i < 17 then 0x1bbefffe17ff else (if i < 18 then 0x1ffdb7fdffff else 0x1ff71ec3fbfd)) else (if i < 20 then 0x1fe8fda3f7fb else (if i < 21 then 0x1fe36fe3ffff else 0x1fdf1e1bfff7))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0x1fb8fd17ffef else 0x1f9edb1fffff) else (if i < 25 then 0x1c7f00dbefdf else (if i < 26 then 0x3f8e0b7dfbf else 0x1b7ec07fbfff))) else (if i < 30 then (if i < 28 then 0x16fda0fdff7f else (if i < 29 then 0xdfb60effffe else 0x1f5e1a5b7fff)) else (if i < 31 then 0x1efd16d9feff else (if i < 32 then 0x1df30ecbffff else 0x1bb8d936ffff)))) else (if i < 39 then (if i < 36 then (if i < 34 then 0x17f8b5b5fdff else (if i < 35 then 0xfe86da7ffff else 0x1de77febfbfd)) else (if i < 37 then 0xfe3ffe7f7fb else (if i < 38 then 0x1f1fdf5f7ff7 else 0x1b9eff3effef))) else (if i < 42 then (if i < 40 then 0x185fdaff2fdf else (if i < 41 then 0x147fb6ffee5f else 0xc776effefde)) else (if i < 43 then 0x33ef9fe9fbf else (if i < 44 then 0x2fdf5ffdd3f else 0x1ebedffdfbe))))))
private def modes_14 : List (List Nat) := [[0,0,1,2,3,1],[0,0,1,2,3,4],[1,2,0,3,4,0],[0,1,2,3,4,5]]
private def badCols_14 : List (List Nat) := [[0x1fffffffffff,0x1ffffbffffff,0xdfb6c9fcf87,0x16fdb493c3ff,0x0,0x0,0x0],[0x1fffffffffff,0x1fffe36fbf7f,0xdfb6c9fcf87,0x16fdb493c3ff,0x1b7ed8f3ff99,0x0,0x0],[0x1ffffbffffff,0x7ffffffff,0x1ff81ffe7cff,0xdfb6c9fcf87,0x16fdb493c3ff,0x0,0x0],[0x7ffffffff,0x1ff81ffe7cff,0x1fffe36fbf7f,0xdfb6c9fcf87,0x16fdb493c3ff,0x1b7ed8f3ff99,0x0]]
private def auts_14 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,9,8,10,11,12],[4,5,6,7,0,1,2,3,8,9,10,12,11],[4,5,6,7,0,1,2,3,9,8,10,12,11]]
private def chkMode_14 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x1 0x3fe 0x1fc00 0x7fffe0000 0x20000 0x18001c0c06 0x6000e00018 0x1f801f0070e1 0x3a8e124952a 0x1c5702492a54 0x4e12481c000 0x90248020380 0x121c90100001 badCols_14 m U b0 b1 b2
private def c14_0 : Cert := .s 0 0x9160e1805a0 0xc0a0b037412 0x53c20bb69a3 [(15,.s 0 0x1144d1809a0 0xd08cb202802 0xc1c021a81b3 [(18,.s 0 0xc020c042000 0x9160a8009a0 0x5100086a9b1 [(32,.c 0 0x901000421a0 0x81008042810 0x111080289a1)]),(23,.s 0 0x90848802802 0x114c91809b0 0x81e009aa1a3 [(25,.s 0 0x110408009a0 0x108c2000812 0x18028281a3 [(20,.c 0 0x100401008a0 0x10042028810 0x9281b3)]),(42,.s 1 0x10248828881 0x114c9180930 0x416001a8123 [(35,.c 3 0x401080130 0x201828091 0x102480a8821)])]),(32,.s 0 0x10949000802 0x110c93029a0 0x19001281b3 [(43,.s 0 0x80040308800 0x10c1220830 0x81100128123 [(35,.c 0 0x840220810 0x80041208820 0x80900028111)])]),(33,.c 0 0x110043029a0 0x40881202812 0x51a001081a3)]),(18,.s 0 0xc020e056000 0x9160a0011b0 0x534000769a1 [(23,.s 0 0x9120a8009a0 0xc820a025010 0x590008749a1 [(13,.s 0 0x208062000 0x19400042030 0x19608820121 [(7,.c 0 0x1000840080 0x8600042000 0x9600820091)]),(34,.c 1 0x90008810981 0x98408025030 0x48000074911)]),(32,.s 0 0x88000066010 0x830080438a0 0xb108024991 [(40,.c 0 0x10000046800 0x13000020810 0x3100066001)]),(39,.s 0 0x88000062010 0x8140a042080 0x9008030991 [(33,.c 0 0x1000042080 0x8200042010 0x9200010981)])]),(30,.s 0 0xc0806016402 0x83402801ca0 0x43840816893 [(19,.s 0 0x40844016002 0x80040803490 0xc2800894483 [(5,.s 0 0x82004080400 0xc0800016420 0x42840096011 [(23,.c 0 0x40040096000 0x80800880020 0xc0840816411)]),(39,.c 0 0x80840802480 0x8040082010 0x88800890483)]),(20,.s 1 0x82002900c81 0xc0042017410 0x42140816823 [(26,.c 0 0x441128a0 0x82040003810 0x820001104a3),(39,.c 0 0x80040800c80 0x8042102810 0x88100910493)]),(32,.s 0 0x82040002880 0x1840007810 0x83900004483 [(5,.c 2 0x82000000431 0x1900004020 0x1840006c11),(39,.c 0 0x80840002880 0x9040002810 0x89900000483)]),(39,.s 0 0x9440002800 0x80840802c90 0x89c00810483 [(25,.s 0 0x8040000810 0x1842800880 0x9800810093 [(10,.c 0 0x1002800480 0x8002000410 0x9040810081)])])]),(31,.s 0 0xc020e036402 0x9928a081430 0x5b0008b7823 [(7,.s 0 0x3006082880 0x8282027010 0xb3008a5c83 [(16,.c 0 0x286090080 0xb2020a1010 0xb080830483),(42,.c 0 0x3000880880 0x40080081810 0x43280820483)]),(8,.s 0 0xc028e016400 0x8b20a021c10 0x4b180836901 [(19,.s 0 0x8a00c080400 0xc0088036410 0x4a0008b6101 [(12,.c 0 0x400040b1000 0x82088081010 0xc2008830101)])]),(32,.s 0 0x9b008020800 0x90088007010 0xb100027c03 [(5,.c 0 0x80080006010 0x83008022820 0x3188024c11)])]),(32,.s 0 0x18009025810 0x110093029a0 0x91001255b3 [(35,.s 0 0x90808026000 0x901090011b0 0x29002269a1 [(39,.c 0 0x80808202880 0x8000222810 0x88908020181)]),(37,.s 0 0x92008022800 0x910091011b0 0x3100122da3 [(14,.c 1 0x82008124c01 0x91009000590 0x131000209a3)]),(43,.c 0 0x88000105410 0x81001220c20 0x9100125933)]),(39,.s 0 0x80a0a032402 0x8960a180410 0x9c009b2903 [(7,.s 0 0x800a02c80 0x9400382810 0x9c009b0483 [(25,.s 0 0x1000a00c80 0x8002100c10 0x9000b30093 [(35,.c 0 0x802800080 0x8002020010 0x8800a30881)]),(33,.c 2 0x9000800413 0xa00110090 0x800b12c83)]),(21,.s 0 0x89400382000 0x80a08222412 0x9e081b0d03 [(25,.c 0 0x9000300800 0x802220c10 0x9800130513)])])]
private def c14_1 : Cert := .s 0 0x8c4352880 0x944222f80c 0xd980d7d487 [(19,.s 0 0x4804881480 0x400812b700a 0x4682083e48b [(30,.s 0 0x4844800480 0x4004001700a 0x4680089c48b [(39,.c 0 0x840010080 0x8040082008 0xc800890483)]),(39,.c 0 0x880090080 0x80002a2008 0xc880830483)]),(24,.s 0 0x1600508480 0x4020143640a 0x4340093e88f [(32,.s 0 0x900002c80 0x1001106808 0x390012c48d [(1,.c 0 0x300010a880 0x1026800 0x310012c083)]),(35,.s 0 0x4801c00880 0x40401016808 0x46800c3e085 [(33,.s 0 0x4801010880 0x20100e808 0x6a0081c085 [(42,.c 1 0x2201808881 0x40801000808 0x42a00008005)])]),(38,.s 0 0x140010a880 0x201006808 0x560012c48b [(2,.c 1 0x4200120481 0x60000e408 0x440102c005)])]),(29,.s 0 0x4a02110480 0x4060242740a 0x4482013688f [(36,.c 0 0x1220401480 0x40202407408 0x45020034083)]),(33,.s 0 0xa84151480 0xb200203c0c 0xf880950887 [(14,.s 0 0x4a00140480 0x1280204408 0x780094488d [(1,.c 0 0x3000100880 0x280204800 0x7200904083)]),(15,.s 0 0x1204108080 0x44a0024200a 0x45800948887 [(31,.s 0 0x1204008080 0x44280002008 0x45080808087 [(11,.c 0 0x4004800880 0x4008000080a 0x4420080808b)])]),(42,.c 0 0x3200001c80 0x40a80341408 0x43880940887)]),(37,.s 0 0x3004501480 0x40c80457402 0x43840176887 [(25,.s 0 0x3000101480 0x882055400 0x38c0174885 [(1,.c 1 0x40135801 0x3080001080 0x3042030883)]),(32,.s 0 0x940040480 0x10c0147000 0x3900125c85 [(1,.c 0 0x3040100880 0xc0027800 0x3100125083)])]),(42,.s 0 0x1000e01c80 0x40c80541408 0x41880b68885 [(1,.c 1 0x40c21881 0x1480709000 0x41440128803),(30,.c 2 0x40c0080080d 0x1440108088 0x1000d09c85)])]
private def c14_2 : Cert := .s 0 0x1800502d800 0x90c81140a68 0x8c980d6d343 [(21,.s 2 0xc4800220043 0x850030d340 0x1c00012da03 [(5,.c 3 0x506008220 0x4400124021 0x4106220801),(25,.s 0 0x10802000800 0x1800030da00 0xc80212d203 [(8,.c 0 0x800030d800 0x802220800 0xc80012d101)])]),(25,.s 0 0x10880144a00 0x1400280092a 0x688096c323 [(12,.s 0 0x882140200 0x4002801102 0x6880960b0b [(29,.c 0 0x101300 0x480202100a 0x4820120b03)]),(29,.c 0 0x10800024802 0x14002100928 0x4820124323),(39,.c 0 0x880140a00 0x8002020808 0xc880960303)]),(29,.s 0 0x90020000a40 0x50400505928 0xc402012434b [(35,.c 3 0x420401360 0x400425829 0x90020020849)]),(37,.s 0 0x90885140a40 0x50501401922 0xc2980160343 [(14,.s 0 0x90800144200 0x90580400162 0x2d00564b23 [(24,.c 0 0x801024800 0x82401500a40 0x82900124343)])]),(42,.s 0 0x50881140800 0x10401c01b20 0x4088096030b [(15,.s 0 0x5000100090a 0x10c81540a20 0x4088016830b [(23,.s 0 0x50881140800 0x10401800b28 0x40880968301 [(1,.c 0 0x40000000802 0x800800 0x40000828003)])])])]
private def c14_3 : Cert := .s 0 0x1414dc00903 0xd0cc9140868 0xccb80d4d343 [(17,c14_2),(21,.s 2 0xc4800200143 0x870030d240 0x1c00810db03 [(5,.c 0 0x8020e10c200 0xc4f0a000020 0x4490030ca01),(25,.c 0 0x1800010da00 0x10802200800 0xc80210d303)]),(25,.s 0 0x108c0144800 0x1404280092a 0x68a094c323 [(12,.c 0 0x48c0140800 0x4200190a 0x68a294030b),(39,.c 0 0x8c0140a00 0x8042000808 0xc880940303)]),(29,.s 3 0x420401360 0x60050502b 0x1022800084b [(43,.c 0 0x80000104108 0x84c00401022 0x482010490b)]),(37,.s 0 0x9204d100a40 0x50cc9445820 0xc2980144343 [(33,.c 0 0x50004004902 0x10881141860 0x42a80144143)])]
private def c14_4 : Cert := .s 0 0x91400184108 0x92023a00244 0x7420ba474f [(18,.s 0 0x81400044108 0x94102c40040 0x17500c2410d [(9,.c 0 0x1000064000 0x14502440008 0x17100c24201)]),(22,.s 0 0x11000504108 0x920a1400240 0x8302012474b [(2,.s 0 0x10000504108 0x90881400400 0x8280012450d [(29,.c 0 0x90000104108 0x90800420400 0x82012450d)]),(35,.c 0 0x10801024000 0x92021000248 0x82820424341)]),(31,.s 0 0x81002084508 0x94182800440 0x171008a410d [(1,.c 2 0x86102800043 0x1082024240 0x151008a4003),(9,.c 0 0x10080084200 0x130020a0008 0x7180824601)]),(32,.s 0 0x11001024004 0x92001300248 0x83100124647 [(8,.c 0 0x81800104400 0x82001220444 0x3900124145),(35,.c 0 0x90800004200 0x92001220044 0x290002424d)]),(35,.s 0 0x10401084108 0x14803020040 0x6c20aa430d [(43,.c 0 0x80400084108 0x84801220000 0x6c208a410d)])]
private def c14_5 : Cert := .s 0 0x14411c4108 0x49c1640442 0x7d20d8470f [(5,.s 0 0x80a8a144600 0x8362ae00424 0x78e0b64205 [(19,.s 0 0xc0084000 0x48080a0420 0x68e8a24601 [(43,.s 0 0x880084000 0x82020a80020 0x868a0a24401 [(30,.c 0 0x40084000 0x80800080420 0x86840804401)])]),(32,.s 0 0x80880344200 0x83008260024 0x3988124605 [(30,.c 2 0x3040000025 0x900104220 0x80840104605)])]),(17,c14_4),(25,.s 0 0x11040104100 0x1484204040a 0x7820b44707 [(31,.c 2 0x700280040b 0x8200430c 0x14080804407)]),(27,.s 0 0x1408184508 0x4988600442 0x7d20d8430f [(18,.s 0 0x1008004108 0x2408c00244 0x700084434d [(32,.c 0 0x8044200 0x3008000044 0x310004430d)])]),(33,.s 0 0x11001104108 0x10a81200442 0x3a2090450f [(18,.c 0 0x1000044004 0x14000840140 0x1720080410d),(38,.s 2 0x4a00200443 0x10a0304148 0x1120110450b [(2,.s 0 0xa80104400 0x14200200508 0x148a0104105 [(24,.c 0 0x200104508 0x4a01000400 0x480010410d)])])]),(40,.s 0 0x14900480402 0x11480784048 0x7d2090460f [(18,.c 0 0x1400044008 0x14100440040 0x17500c0420d)]),(43,.s 0 0x814001c4108 0x84981640402 0x7d20d8450f [(30,.s 0 0x81040004404 0x84d00c00402 0x794088400f [(20,.c 0 0x40404404 0x82000500408 0x86140904007)])])]
private def c14_6 : Cert := .s 0 0x1104d028004 0xd0cc9142068 0xc5980d6a147 [(9,.s 2 0x45c80382028 0x180e0a203 0x11549d8002b [(17,.s 0 0x40805262002 0x14503e40028 0x54900c2a223 [(19,.c 3 0x8120a220 0x84a2200b 0x100010a002b),(20,.s 0 0x7108200 0x10103e02028 0x14100d28223 [(42,.c 0 0x10001108000 0x5000142002a 0x40000b2820b)]),(31,.s 0 0x4000602000a 0x14182c02020 0x54100c2822b [(36,.s 1 0x10004c08201 0x11080422028 0x4110202822b [(38,.c 0 0x1000020000 0x4080000000 0x5000028201)])]),(36,.s 0 0x11005028000 0x14103c0202a 0x5100e68223 [(42,.c 0 0x11001a40000 0x4000166002a 0x5100082820b)])]),(18,.c 2 0x15500c00029 0x4040004a228 0x4410ac42001),(25,.s 0 0x11040300020 0x4842a0000a 0x15800908223 [(31,.c 2 0x1500080002b 0x80008228 0x4082800003)])]),(19,.s 2 0xc0880282149 0x408022a062 0x140490a012b [(23,.s 0 0x90849800002 0x100c9082168 0x808008a812b [(42,.s 0 0x50848020002 0x100c9800120 0x408008a8123 [(3,.c 0 0x10848800000 0x500c9020008 0x408008a8009)])])]),(21,.c 0 0x9160e100120 0xc4b0a202042 0x55d00128127),(25,.s 0 0x11040840120 0x48c2140008 0x15880928125 [(1,.c 0 0x100c0100000 0x11042028000 0x5080928003)]),(33,.s 2 0x44880802047 0x128010a168 0x1100190012f [(18,.c 2 0x44000000169 0x11200808064 0x1100084210d)])]
private def c14_7 : Cert := .s 1 0x14004ca1401 0xd0c825c3048 0xcc8a1162445 [(9,.s 0 0x100a54c1200 0x50c024b3008 0x449a1872601 [(20,.s 0 0x18005101200 0x50003033008 0x4c100d30601 [(29,.c 0 0x50000511000 0x10022403208 0x44020130601)]),(36,.s 2 0x1d002032009 0x1a2c03608 0x4101c71401 [(42,.c 0 0x11000421008 0x50081441400 0x41020860609)]),(39,.c 2 0xc502c00409 0xc82032208 0x4900cf2401)]),(16,.s 0 0x908841c1040 0x19423481004 0x898a117004d [(10,.s 0 0x19406580400 0x800a3c00440 0x994209b0049 [(2,.c 1 0x2530409 0x90482c00400 0x9802583000d)]),(23,.s 1 0x100008b1001 0x90c821c1048 0x88881170045 [(36,.c 1 0x80000870009 0x99080041040 0x19003031009)])]),(32,.c 0 0x90881141040 0x1900102300c 0x89980160445),(36,.s 0 0x19005021000 0x900a3043048 0x8d0a0c60441 [(42,.c 0 0x11000421008 0x50081441400 0x41020860409)])]
private def c14_8 : Cert := .s 0 0x91406180520 0xc4882232442 0x57c209b0327 [(3,c14_7),(12,.s 0 0x808841c1240 0x3422e81004 0x878a0b70247 [(8,.s 0 0xc08861c0040 0x34024a1004 0xc7980170145 [(21,.c 2 0x44800220045 0x1500391140 0x814021a1005),(23,.s 0 0x10020a0004 0xc0c821c1040 0xc1880960145 [(16,.s 0 0x80002020044 0x80c82151000 0x880970145 [(19,.c 0 0xb0000 0x81000 0x830101),(36,.c 0 0x1000800100 0x1000 0x1000830101)])]),(29,.s 0 0x1400581100 0x448024b1040 0x45c20130105 [(43,.c 0 0x81000180100 0x84c00431000 0x58201b0105)])]),(32,.c 0 0x80800141200 0x3080221044 0x83900160207),(42,.c 1 0x2020f81205 0x1c804a1000 0x43820a60207)]),(18,.s 0 0x89004062020 0x94502452100 0x1f100830325 [(6,.c 0 0xb404040000 0x10100c40140 0x1f500c30101),(42,.c 0 0x11000040100 0x40400460020 0x53000820305)]),(22,.s 0 0x40804432402 0x11081500520 0x53820132327 [(6,.s 2 0xb000420403 0x880510140 0x10881120443 [(29,.c 0 0x11000500500 0x800430442 0x11820130103)]),(39,.c 0 0x80800500600 0x9080422404 0x89800130307),(43,.s 0 0x83004020404 0x80881110420 0x3880530107 [(29,.c 0 0x81000100500 0x80800430422 0x1820130107)])]),(24,.s 0 0xc0800032402 0x81401180500 0x43c009b2307 [(6,.s 0 0x8000a0440 0x3401180000 0x7d00130543 [(23,.c 0 0x1401180100 0x801800440 0x1c009b0503)]),(32,.s 0 0x83000022004 0x80001102300 0x3100120707 [(35,.c 0 0x80801000200 0x101002100 0x82900020305)]),(38,.c 0 0x81400182100 0x84801022402 0x5c001a0707)]),(32,.s 3 0x180202362 0x2080322045 0x82100020427 [(35,.c 2 0x1a000020065 0x900000360 0x82900222005)]),(39,.s 0 0x89402180400 0x84882232442 0xdc009b0303 [(2,.s 0 0x88002020404 0x80882312400 0xc800930105 [(34,.c 0 0x80800a02400 0x88400222004 0xc800830505)])])]
private def r14_0 : Cert := .s 0 0x9960e181420 0x822aaa02645 0x5b52099132f [(4,c14_0),(7,c14_1),(11,c14_3),(14,c14_5),(15,c14_6),(17,c14_8),(18,.s 0 0xc020e052000 0x9960a00102c 0x5d100c53105 [(6,.c 3 0x500050148 0x640c800009 0x6200c41041),(9,.s 0 0x4400c050000 0x1940a003028 0x5f400851221 [(22,.c 0 0x1b00c000000 0x50008413028 0x4b000052209),(32,.c 0 0x1b008000000 0x10108003028 0xb100041221)]),(37,.c 2 0x13400401025 0x40500453120 0xc220a042005)]),(22,.s 0 0x1004d01010b 0x1b069401024 0xcb8a011214f [(9,.s 2 0xb00040042b 0x408a0112228 0x50849512403 [(12,.c 2 0x4080041100b 0x30a0501200 0x304811000b)]),(10,.s 0 0x1004d110128 0x1b0e9002044 0xb02051052d [(42,.s 0 0x40008100508 0x11049400420 0x5306110010d [(31,.c 2 0x13000400025 0x40080400128 0x4200800050d)]),(43,.c 0 0x8b004100400 0x800e1400424 0xb0e111010d)])]),(24,.s 0 0xc4b00010402 0x81601180508 0x47d0099030f [(6,.c 0 0x3600180408 0xa01800440 0x7d0099014b),(13,.s 0 0x1401180100 0x490100240a 0x7d00980707 [(33,.s 0 0x3001800004 0x4001102108 0x7200900507 [(35,.c 0 0xa01000000 0x4001002108 0x6a00800105)])])]),(30,.s 0 0x9444181020 0x80842802648 0x8dd00991663 [(2,.s 2 0x4680280200d 0x8442113028 0x8a400901425 [(32,.c 2 0xa04000002d 0x80900102028 0x80840103405)]),(37,.s 0 0x3044182000 0xc0c42003460 0xc3902190443 [(9,.s 0 0x3044182000 0x40d40013022 0x43900190603 [(25,.c 2 0x1800001023 0x2040111220 0x2002100603)])]),(42,.c 0 0x1040181000 0x40c4000002a 0x41800981603)]),(35,.s 2 0x46822a0220d 0x18502093128 0x9a628a81225 [(6,.s 0 0x10a0c081000 0x12420a81048 0x6b28a10141 [(39,.c 0 0xa08800040 0x8608280008 0xcd00890141)])]),(38,.c 0 0x9960e181420 0x802aa20264c 0x1d4a0181367)]
private def r14_1 : Cert := .s 0 0xc0a0e052402 0xb029b800db0 0x59c009df9a2 [(21,.s 0 0x80a0e202c02 0x2941038f810 0x99f0a19d5a2 [(42,.c 2 0x60818001412 0x316001891b0 0x11018380da2),(44,.c 0 0x1020c080da0 0x10820830d410 0x1890019d9b2)]),(29,.s 0 0x9060a1805a0 0xe0a0a017412 0x51c201969a2 [(28,.c 0 0x11200081da0 0x80230001410 0xd18200969a2),(44,.s 0 0x102081805a0 0xa08015412 0x1108201941a2 [(11,.c 0 0x100081009a0 0x110028001810 0x100a201041a2)])]),(30,.s 0 0x944418f800 0xe0852002c12 0xc9d0219d4a2 [(23,.s 0 0xc0842002c02 0x2845018f810 0xc9c0298d4a2 [(16,.s 0 0x180040800402 0x29450081030 0x189c009914a2 [(25,.c 2 0x29000801032 0x20840111090 0x8029004a2)]),(44,.c 0 0x401808a0 0x10804000d810 0x880098d4b2)]),(37,.s 2 0x1e2802001412 0x215001910b0 0x41c42182ca2 [(14,.s 1 0x3440104880 0xa0852000c12 0x83d020804a2 [(44,.c 1 0x840104c10 0x102040080880 0x29000804b2)]),(28,.c 2 0xc2910000412 0x10500908b0 0x41900083ca2)]),(44,.s 0 0x100044000c02 0x940011890 0x10890019c482 [(5,.c 0 0x144080820 0x100840000c10 0x90019c430)])]),(32,.s 0 0x900810dc00 0x1a0099042c12 0x19910014f1a2 [(35,.s 0 0x1800900d810 0x190819002800 0x8890000f1b0 [(37,.s 0 0x112018000800 0x10809007810 0x1029100061a0 [(43,.c 0 0x80800004000 0x82011001810 0x2910004920)])]),(37,.s 2 0x1a2091046012 0x311911001b0 0x11008146ca2 [(12,.c 2 0x103010001012 0x80180141190 0x80098140882)])]),(37,.s 0 0x9120e080da0 0xe0a0b057412 0x153c100d69a2 [(20,.c 1 0x9020a114da0 0x1a220b003410 0x1520040129a2),(31,.c 2 0x143000007112 0x100800918b0 0xd020a086da2)]),(44,.s 0 0x88c150c80 0x820908dc10 0x108a809dc182 [(5,.c 0 0x204880820 0x100208088410 0x88895cc30),(40,.c 0 0x1020408c800 0x108801d0810 0x100a0095c402)])]
private def r14_2 : Cert := .s 2 0x360b1a00040 0x959119d100 0xb668b8d040 [(1,.s 0 0x226ca00040 0x296d918d000 0xf520b9d042 [(22,.s 0 0x1206d008040 0x39049505000 0xb03011c042 [(31,.c 0 0x1300c409000 0x18080401040 0xb00801c002)]),(40,.s 0 0x12024a80040 0x1149018c000 0x7120b1c042 [(33,.s 0 0x13024008000 0x14090310040 0x723011c002 [(23,.c 0 0x210108000 0x11280800040 0x1101091c002)])])]),(18,.s 3 0x20110050140 0x20614c0d000 0x1060844d040 [(38,.c 0 0x960c00d000 0x20218040040 0x1d40004d140)]),(22,.s 0 0x1004d014100 0x3b069409000 0xb8a011c140 [(28,.c 0 0x1b020409000 0x10810401040 0xb86001c140)]),(35,.c 2 0xce1108d000 0x2131a10140 0x1a668a8d040)]
private def r14_3 : Cert := .s 0 0x44944212002 0x230f1a02080 0x4ff20c1d082 [(2,.s 1 0x24b00d01080 0x1406d2617000 0x6c9e5a16004 [(15,.s 1 0x642e0a080 0x1648d0302000 0x44e87508004 [(32,.c 0 0x8c1100080 0x120141202000 0x20990108084)]),(37,.s 1 0x102652100080 0x60ac0417000 0x142c97016004 [(32,.c 0 0x901001080 0x122011103000 0x29c0106084)])]),(20,.s 0 0x820450d000 0x144302412002 0x4e120b1d082 [(24,.s 0 0x20051c000 0x140201402002 0x14600091e082 [(32,.c 0 0x2001108080 0x100101002000 0x210010c082)]),(30,.s 1 0x6040902080 0x12804040f000 0x4e10650d002 [(16,.c 1 0x40c11080 0x12a000501000 0xa046110002)]),(41,.c 3 0x4010421a002 0x2020b06080 0x42326c00082)]),(25,.s 0 0x4802800002 0x200c2215000 0x78e0a1c082 [(39,.c 0 0xc0210080 0x9042200000 0xd880810082)]),(44,.s 0 0x824540d000 0x104941210002 0xeb20c1d082 [(31,.c 3 0x100184010002 0x10800080c080 0x830440d002)])]
private def r14_4 : Cert := .s 2 0x13d412005004 0x140712018302 0xc9100217106 [(27,.s 0 0x44908010002 0x101408206100 0x6dd00015306 [(15,.c 0 0x20800202200 0x10140820a004 0x65908008306)]),(35,.c 2 0x15cc12001004 0x10071201c300 0x9820020f204)]
private def r14_5 : Cert := .s 2 0x14b082014000 0x104302808302 0xd4188814102 [(2,.c 0 0x9430c800100 0x1c028a014000 0x5e18081c104)]
private def r14_6 : Cert := .s 0 0x100204800102 0x64a11010000 0x14f820818106 [(14,.c 0 0x3021000004 0x120a11004000 0x7a20804106)]
private def r14_7 : Cert := .c 0 0x4000c014100 0x491b800000 0x4e92081c304
private def orbs_14 : List (Nat × Nat × Cert) := [(0,0x20001,r14_0),(4,0xc18,r14_1),(6,0xc0060,r14_2),(7,0x100080,r14_3),(21,0x603000,r14_4),(31,0x90480000000,r14_5),(33,0x120240000000,r14_6),(35,0x1800000300,r14_7)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_14 : checkModesOk l4_14 cands_14 modes_14 badCols_14 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_14 : checkVmCompatOk cands_14 0x1 0x3fe 0x1fc00 0x7fffe0000 0x20000 0x18001c0c06 0x6000e00018 0x1f801f0070e1 0x3a8e124952a 0x1c5702492a54 0x4e12481c000 0x90248020380 0x121c90100001 compat_14 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_14 : checkCandsComplete l4_14 cands_14 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_14 : checkAutsOk l4_14 cands_14 auts_14 orbs_14 = true := by decide
private lemma nodup_14 : cands_14.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_14 : chkMode_14 0 (((1 <<< cands_14.length) - 1) - (((1 <<< cands_14.length) - 1) &&& foldOrbs orbs_14 0)) 0x1a06d008a04 0x13455bc01828 0x6e120c1f326 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_0 : checkCertG chkMode_14 compat_14 0x1 0xdffeffffffe 6 r14_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_1 : checkCertG chkMode_14 compat_14 0x10 0x1fbfffbdfda2 6 r14_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_2 : checkCertG chkMode_14 compat_14 0x40 0x3fffdfdd102 6 r14_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_3 : checkCertG chkMode_14 compat_14 0x80 0x16fff7f1f006 6 r14_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_4 : checkCertG chkMode_14 compat_14 0x200000 0x1fdf1e01f306 6 r14_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_5 : checkCertG chkMode_14 compat_14 0x80000000 0x1df30e81c306 6 r14_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_6 : checkCertG chkMode_14 compat_14 0x200000000 0x16f83581c106 6 r14_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_14_7 : checkCertG chkMode_14 compat_14 0x800000000 0x4e13f81c304 6 r14_7 = true := by decide
private lemma orbs_ok_14 : checkOrbsG chkMode_14 compat_14 ((1 <<< cands_14.length) - 1) orbs_14 = true := by
  change checkOrbsG chkMode_14 compat_14 0x1fffffffffff [(0,0x20001,r14_0),(4,0xc18,r14_1),(6,0xc0060,r14_2),(7,0x100080,r14_3),(21,0x603000,r14_4),(31,0x90480000000,r14_5),(33,0x120240000000,r14_6),(35,0x1800000300,r14_7)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x1fffffffffff - 0x1) &&& compat_14 0) = 0xdffeffffffe by decide, orb_ok_14_0, Bool.true_and]
  rw [show (0x1fffffffffff - (0x1fffffffffff &&& 0x20001)) = 0x1ffffffdfffe by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffdfffe &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x1ffffffdfffe - 0x10) &&& compat_14 4) = 0x1fbfffbdfda2 by decide, orb_ok_14_1, Bool.true_and]
  rw [show (0x1ffffffdfffe - (0x1ffffffdfffe &&& 0xc18)) = 0x1ffffffdf3e6 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffdf3e6 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0x1ffffffdf3e6 - 0x40) &&& compat_14 6) = 0x3fffdfdd102 by decide, orb_ok_14_2, Bool.true_and]
  rw [show (0x1ffffffdf3e6 - (0x1ffffffdf3e6 &&& 0xc0060)) = 0x1ffffff1f386 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffff1f386 &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x1ffffff1f386 - 0x80) &&& compat_14 7) = 0x16fff7f1f006 by decide, orb_ok_14_3, Bool.true_and]
  rw [show (0x1ffffff1f386 - (0x1ffffff1f386 &&& 0x100080)) = 0x1fffffe1f306 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffe1f306 &&& (1 <<< 21)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 21) = 0x200000 by decide, show ((0x1fffffe1f306 - 0x200000) &&& compat_14 21) = 0x1fdf1e01f306 by decide, orb_ok_14_4, Bool.true_and]
  rw [show (0x1fffffe1f306 - (0x1fffffe1f306 &&& 0x603000)) = 0x1fffff81c306 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffff81c306 &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0x1fffff81c306 - 0x80000000) &&& compat_14 31) = 0x1df30e81c306 by decide, orb_ok_14_5, Bool.true_and]
  rw [show (0x1fffff81c306 - (0x1fffff81c306 &&& 0x90480000000)) = 0x16fb7f81c306 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x16fb7f81c306 &&& (1 <<< 33)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 33) = 0x200000000 by decide, show ((0x16fb7f81c306 - 0x200000000) &&& compat_14 33) = 0x16f83581c106 by decide, orb_ok_14_6, Bool.true_and]
  rw [show (0x16fb7f81c306 - (0x16fb7f81c306 &&& 0x120240000000)) = 0x4f93f81c306 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x4f93f81c306 &&& (1 <<< 35)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 35) = 0x800000000 by decide, show ((0x4f93f81c306 - 0x800000000) &&& compat_14 35) = 0x4e13f81c304 by decide, orb_ok_14_7, Bool.true_and]
  rw [show (0x4f93f81c306 - (0x4f93f81c306 &&& 0x1800000300)) = 0x4e13f81c006 by decide]
  rfl
private lemma no_targets_14 : noTargetsOrbs orbs_14 = true := by decide
private lemma close_cls_14 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 14)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_14 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_14 vm_ok_14 comp_ok_14 auts_ok_14 nodup_14 root_col_14 orbs_ok_14 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_14 Pt]; decide)

-- Class 15 (ncands=45, norbs=4, nauts=4)
private def l4_15 : List Nat := [0xf,0xf0,0x311,0xc21,0x1142,0x644]
private def cands_15 : List Nat := [0x1081,0x412,0x812,0x222,0x282,0x482,0x882,0xa02,0x814,0x1014,0x124,0x1024,0x184,0x884,0x1084,0x904,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x848,0x188,0x288,0x488,0x888,0x1088,0x508,0x908,0xa08,0x1208,0x1408,0x1808,0x1410,0x1810,0x1220,0x580,0x980,0xa80,0x1280,0x1480,0x1880,0x1a00]
private def compat_15 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0x11ffefffbffe else 0x1ff7fffdffd9) else (if i < 3 then 0x1feffffbfe39 else (if i < 4 then 0x1fdfffdfff67 else 0x1cfffdffff07))) else (if i < 8 then (if i < 6 then 0x1bbffbffff8d else (if i < 7 then 0x167ff7ffdf0b else 0xeff7fffff23)) else (if i < 9 then 0x1feffffa5cfb else (if i < 10 then 0x1fe7fff6b4ff else 0x1fffffef63ff)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0x1fdfffbeb1ff else 0x1f3ffeff0bff) else (if i < 14 then 0x167ff7fe0ebf else (if i < 15 then 0x11ffeffe85fe else 0x1f7fbffe4aff))) else (if i < 19 then (if i < 17 then 0x7ebfffe14ff else (if i < 18 then 0x1ff5dbf1fffd else 0x1feb3771fefb)) else (if i < 20 then 0x1fe0efb1fdff else (if i < 21 then 0x1fff9e8ffbff else 0x1fde7d8ffff7))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0x1fd8ef87f7ff else 0x1ffb377bffff) else (if i < 25 then 0x1f3f80efefff else (if i < 26 then 0x1cfe60dfffef else 0x1bbdc0fdffdf))) else (if i < 30 then (if i < 28 then 0x167b207bdfbf else (if i < 29 then 0x11f8e0b7bffe else 0x1fbd9aedffff)) else (if i < 31 then 0x1f7b166b7fff else (if i < 32 then 0xefa355bff7f else 0xdd86d97ffff)))) else (if i < 39 then (if i < 36 then (if i < 34 then 0x1bf0cbb5ffff else (if i < 35 then 0x7e82732ffff else 0x1be5fff5fdfd)) else (if i < 37 then 0x7e3fff2fcfb else (if i < 38 then 0xddeff9ff7f7 else 0x1b3fdaffefdf))) else (if i < 42 then (if i < 40 then 0x163fb6ff4fbf else (if i < 41 then 0x47f75ffdf2f else 0xdeedffbfee)) else (if i < 43 then 0x11b5ebffbfde else (if i < 44 then 0x6be7fe9fbe else 0x4ca7ffeff7f))))))
private def modes_15 : List (List Nat) := [[0,0,2,1,1,3],[0,0,1,2,3,4],[1,2,3,0,0,4],[0,1,2,3,4,5]]
private def badCols_15 : List (List Nat) := [[0xfffffffffff,0x1ffffdffffff,0x13f9e33e979f,0x176ba6a3ffba,0x0,0x0,0x0],[0xfffffffffff,0x13f9e33e979f,0x1dfeecf7adef,0x1eff71d9deff,0x176ba6a3ffba,0x0,0x0],[0x1ffffdffffff,0x7ffffffff,0xff81ffe7f7f,0x13f9e33e979f,0x176ba6a3ffba,0x0,0x0],[0x7ffffffff,0xff81ffe7f7f,0x13f9e33e979f,0x1dfeecf7adef,0x1eff71d9deff,0x176ba6a3ffba,0x0]]
private def auts_15 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[6,5,4,7,2,1,0,3,10,9,8,12,11],[0,5,10,11,8,1,6,12,4,9,2,3,7],[6,1,8,12,10,5,0,11,2,9,4,7,3]]
private def chkMode_15 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x1 0xfe 0x1ff00 0x7fffe0000 0x18000e0306 0x2000700c08 0x800000 0xfc01f007071 0xc061109400 0x132182200098 0x44a24020022 0x1994c885a1c4 0x1e3f10494a01 badCols_15 m U b0 b1 b2
private def r15_0 : Cert := .s 0 0xf103701004 0x11a051b0cf4 0x1eb406a94d3 [(3,.s 0 0x5027050305 0x8a004eb86d 0xdead8bb70a [(20,.s 0 0x1008a100807 0x5404910325 0x1da8c0bbb0a [(6,.s 0 0x582101003 0xa001a8841 0x5f840b930a [(18,.c 0 0x4006050209 0x300049841 0x4b0411920a),(23,.c 0 0x5006110309 0x300980841 0x5b040b934a)]),(18,.c 0 0xc002040209 0x304059821 0x1cb0010b20a),(32,.c 1 0x1880882a822 0x1510c013308 0xd80413830f)]),(30,.c 0 0x5046010309 0x10a404a2861 0x15b040b370e),(32,.s 0 0x100049407 0x18800862865 0x1d92503b74a [(27,.c 0 0x502001030d 0x108000825 0x592003972a)]),(40,.c 0 0x502505030d 0xe008e9425 0x15a254b9f0a)]),(8,.s 0 0x8142701003 0x10a409a0cf1 0x1eb256a15d2 [(27,.s 0 0x800121403 0x228100891 0x6b206215b2 [(19,.s 0 0x180491 0x8301803 0x6020281592 [(5,.c 0 0x8300101 0x2028000820 0x2020381581)])]),(31,.s 0 0x880101403 0x2005a0871 0x6aa50a1512 [(39,.s 0 0x8080080403 0xa2244a0800 0x20a4120d33 [(35,.c 0 0x880100401 0xa004500821 0xa8a0400510)])]),(34,.c 0 0x10002120cd1 0x6425100121 0x1e825221dd2)]),(9,.s 0 0x63140205 0xa500e4b027 0x1a36172b6d2 [(26,.s 0 0x44040405 0xa540e4b003 0x1a10470b6d6 [(31,.c 0 0x100255 0xa00450a005 0xa08040b652)]),(27,.s 0 0x8028403 0x6108601024 0x6120329697 [(33,.c 0 0x200100495 0x4008100225 0x62002096b2)]),(31,.s 0 0xa001101007 0x20052a455 0xe081029632 [(29,.c 0 0x20000215 0xa00040a065 0xa0a000b612)]),(38,.s 0 0x442068403 0x6740642044 0x16100328697 [(23,.c 0 0x10002120495 0x4200d02245 0x16100a28692)])]),(13,.s 0 0xa421a0491 0x5065900825 0x7b256a2496 [(18,.c 0 0x802140491 0x4225442801 0x6925300cb2),(31,.s 0 0x1800180015 0x6225502805 0x78a5080c32 [(17,.c 0 0x1081100005 0x7001502024 0x6080020c31)]),(34,.c 0 0x2120c95 0x6425100025 0x6825222c92)]),(18,.s 0 0x4023050001 0x10a04040cf1 0x1eb216194d2 [(20,.c 0 0x10802140091 0x4204050861 0x1e9041198b2)]),(23,.c 0 0x10a021a04d5 0x5025910825 0x1fb256b94d2),(27,.s 0 0x2100709007 0x5008110825 0x7b006b94b2 [(29,.c 0 0x1020010015 0x808081c85 0x39206994b2)]),(29,.s 0 0xa102609007 0x1c00090425 0x1b920689cd2 [(31,.s 0 0x880001407 0xa000408865 0xb8a0019412 [(19,.c 2 0xa080001c62 0x20098870 0x80089417)])]),(31,.s 0 0xb001509004 0x1a051b0874 0xaa804a9453 [(38,.c 2 0x7000418802 0xa800b0c50 0x2a005a8457)]),(34,.c 0 0x10002120cd5 0x6405100025 0x1e805229cd2)]
private def c15_0 : Cert := .s 0 0xe025480804 0x88a004ba018 0x46aa5028c3c [(9,.s 0 0xa00102b00c 0x60215000414 0x2e08002b638 [(22,.s 0 0x40080400024 0xa000042a414 0x640a5028638 [(12,.c 0 0x80401004 0xe0004420024 0xa00a0021218),(39,.c 0 0x80400404 0x60024420034 0x280a0020618)]),(29,.s 0 0x80000424 0xca01000b004 0xa0a000b638 [(41,.s 0 0x20020000004 0x800000b00c 0x280a0009228 [(10,.c 0 0x80000424 0x20020002004 0x280a0000628)])]),(43,.s 0 0x201028414 0x8200100100c 0x6280029638 [(26,.c 0 0x80001404 0x82004008004 0x2084009618)])]),(12,.s 2 0xe0a040b1828 0xa4010830 0xa304a101c [(37,.s 0 0x82030000004 0x802140b0030 0x2aa00a1014 [(42,.c 0 0x80081000 0x42000080004 0x20a0031014)])]),(28,.c 2 0xe80002a018 0xa0012c20 0x890028c3c),(41,.s 1 0x40a5010824 0x20a8002a008 0xca214aa00c [(10,.s 0 0x20020420004 0x8a0449200c 0x28aa00a2428 [(24,.c 1 0xa800b2028 0x20081000400 0x20a004a240c),(38,.c 0 0x20000400404 0x4080412004 0x24a800a0408)])])]
private def r15_1 : Cert := .s 0 0x10a120a0414 0xa11060b824 0x1eb252bb618 [(14,.s 0 0x8a4b0a8410 0xe46d400028 0x6a243ac41c [(31,.s 0 0xe00150000c 0xa045a8434 0xea810ac418 [(29,.c 0 0x8080480420 0xa020484004 0x28a000843c)]),(32,.s 0 0x8069024008 0x1884d100430 0x1492012441c [(15,.s 0 0x2112400c 0x1080d100014 0x1092002c038 [(38,.c 0 0x4100100004 0x10008104004 0x14908028018)])]),(40,.s 0 0x41304004 0x6465500028 0x16a242a440c [(15,.s 1 0x10e004a8028 0x16024024000 0x6a2518800c [(21,.c 0 0x4425080004 0x10e000a4000 0x14a25228024)])])]),(20,.s 0 0x90c1a100210 0x8861c0ba828 0x1eb001ab21c [(31,.s 1 0xc8a900ab008 0x24084010a30 0xca041bba2c [(37,.s 2 0xce010010230 0xc0a900ab000 0xa001bb234 [(26,.c 1 0x8888001b000 0x2084080210 0xa804109004)])]),(41,.c 0 0x20408100004 0xe0c03b820 0x2ca001ab20c),(42,.c 3 0x100500180214 0xa0000bba18 0x1a00a12b00c)]),(27,.s 0 0xa004a9404 0x28410a1c 0x6b202b9638 [(41,.c 0 0xa080a9400 0x20028400824 0x24a202b960c),(42,.s 0 0x2041021c 0x84a1c04 0x400202b9618 [(32,.c 0 0x100009404 0x40020030814 0x128039e18),(37,.c 0 0xa9404 0x42008000004 0x20280b9610)])]),(30,.s 0 0x80852000218 0x902140b0c20 0x16b406a161c [(13,.s 0 0x52400a14 0x40a144a202c 0x6b402a2a18 [(10,.s 0 0x842080218 0x6340602020 0x4691428063c [(17,.s 0 0x5200021c 0x6110602024 0x26140220638 [(42,.c 0 0x2420404 0x42100602004 0x2140222618)]),(41,.s 0 0x4044000220 0xa40602008 0x2480420062c [(19,.c 0 0x20040000404 0x4044080020 0x2400028240c)])]),(41,.c 0 0x20040400004 0xa044a2824 0x24a402a2208)]),(41,.c 0 0xa004a1404 0x20044410824 0x24a402a1608),(42,.s 0 0x100024a0414 0x2100611804 0x521402a1418 [(9,.c 0 0x10002420404 0x42100601004 0x12140221618)])]),(31,c15_0),(34,.s 0 0x30402020410 0x48c0420b028 0x3e82122bc1c [(9,.s 0 0xa00320b004 0x30401020434 0x3e02422b618 [(42,.s 0 0x40003008404 0xa40102300c 0x5a02002b618 [(21,.s 0 0x40001208004 0x8401023004 0x5802022b210 [(10,.c 0 0x8001200204 0x50021022004 0x18420222610)])])])]),(41,.s 0 0x8a0108300c 0x4025410a24 0x2ca240bb608 [(21,.s 0 0x20001028404 0xa05093824 0x2ca002ab600 [(29,.c 0 0x28000080404 0x880029b820 0x2082020b604)])]),(42,.s 0 0x2341020c 0x4a10060b004 0x1a1212bb618 [(11,.c 0 0x8103203004 0x50021000804 0x181202ab818)]),(43,.c 0 0x80a020a8410 0x82100601824 0x6b252a961c)]
private def r15_2 : Cert := .s 0 0x1060050318 0xa05006b002 0x1b8a003b79a [(6,.s 0 0x8c0041402 0x5050250308 0x78a023174a [(15,.s 0 0x5080240200 0x3020060048 0x60b022820a [(35,.c 0 0x880240000 0x6020040040 0x68b0208008)])]),(21,.c 0 0x10040060490 0x5070050300 0x1d82023b792),(38,.s 0 0x10840060490 0x205004a002 0x1780003a79a [(31,.c 2 0x680003a402 0x1080012318 0x181002871a)])]
private def r15_3 : Cert := .s 0 0xd025480348 0x280004be050 0x258a502971a [(33,.s 2 0x27001016308 0x28001f402 0xd08100174a [(4,.c 2 0xe080017402 0x20001e310 0x1081001712)]),(37,.s 1 0x60a5016100 0x8800a9612 0xe825029542 [(36,.s 0 0xa00002a040 0x4d025004040 0x70a502b402 [(4,.s 1 0x4208002f002 0x50a4000010 0xf02502b002 [(10,.s 0 0x8081004002 0x4a025022000 0x30a0026412 [(38,.c 0 0x1000020010 0x7000006000 0x6080020412)])])]),(42,.s 0 0xa0000aa040 0x48020090350 0x20a003b712 [(24,.s 0 0x2001028002 0x1092250 0x420800a8652 [(8,.c 0 0xa0050 0x42001080140 0x2081020512)])])]),(42,.s 0 0x9021490348 0x480004a8050 0x10a103971a [(13,.c 1 0x40080022402 0x10210a2218 0x10a140040a)])]
private def orbs_15 : List (Nat × Nat × Cert) := [(0,0x800001,r15_0),(2,0x100824,r15_1),(28,0x80418000000,r15_2),(31,0x20080000000,r15_3)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_15 : checkModesOk l4_15 cands_15 modes_15 badCols_15 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_15 : checkVmCompatOk cands_15 0x1 0xfe 0x1ff00 0x7fffe0000 0x18000e0306 0x2000700c08 0x800000 0xfc01f007071 0xc061109400 0x132182200098 0x44a24020022 0x1994c885a1c4 0x1e3f10494a01 compat_15 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_15 : checkCandsComplete l4_15 cands_15 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_15 : checkAutsOk l4_15 cands_15 auts_15 orbs_15 = true := by decide
private lemma nodup_15 : cands_15.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_15 : chkMode_15 0 (((1 <<< cands_15.length) - 1) - (((1 <<< cands_15.length) - 1) &&& foldOrbs orbs_15 0)) 0x546f050308 0x4a548e4f002 0x1fb256bb7da = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_15_0 : checkCertG chkMode_15 compat_15 0x1 0x11ffefffbffe 6 r15_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_15_1 : checkCertG chkMode_15 compat_15 0x4 0x1fefff7bfe38 6 r15_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_15_2 : checkCertG chkMode_15 compat_15 0x10000000 0x11f8e027b7da 6 r15_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_15_3 : checkCertG chkMode_15 compat_15 0x80000000 0x6fa254bf75a 6 r15_3 = true := by decide
private lemma orbs_ok_15 : checkOrbsG chkMode_15 compat_15 ((1 <<< cands_15.length) - 1) orbs_15 = true := by
  change checkOrbsG chkMode_15 compat_15 0x1fffffffffff [(0,0x800001,r15_0),(2,0x100824,r15_1),(28,0x80418000000,r15_2),(31,0x20080000000,r15_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x1fffffffffff - 0x1) &&& compat_15 0) = 0x11ffefffbffe by decide, orb_ok_15_0, Bool.true_and]
  rw [show (0x1fffffffffff - (0x1fffffffffff &&& 0x800001)) = 0x1fffff7ffffe by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffff7ffffe &&& (1 <<< 2)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 2) = 0x4 by decide, show ((0x1fffff7ffffe - 0x4) &&& compat_15 2) = 0x1fefff7bfe38 by decide, orb_ok_15_1, Bool.true_and]
  rw [show (0x1fffff7ffffe - (0x1fffff7ffffe &&& 0x100824)) = 0x1fffff6ff7da by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffff6ff7da &&& (1 <<< 28)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 28) = 0x10000000 by decide, show ((0x1fffff6ff7da - 0x10000000) &&& compat_15 28) = 0x11f8e027b7da by decide, orb_ok_15_2, Bool.true_and]
  rw [show (0x1fffff6ff7da - (0x1fffff6ff7da &&& 0x80418000000)) = 0x17fbe76ff7da by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x17fbe76ff7da &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0x17fbe76ff7da - 0x80000000) &&& compat_15 31) = 0x6fa254bf75a by decide, orb_ok_15_3, Bool.true_and]
  rw [show (0x17fbe76ff7da - (0x17fbe76ff7da &&& 0x20080000000)) = 0x15fb676ff7da by decide]
  rfl
private lemma no_targets_15 : noTargetsOrbs orbs_15 = true := by decide
private lemma close_cls_15 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 15)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_15 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_15 vm_ok_15 comp_ok_15 auts_ok_15 nodup_15 root_col_15 orbs_ok_15 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_15 Pt]; decide)

-- Class 16 (ncands=52, norbs=1, nauts=48)
private def l4_16 : List Nat := [0xf,0xf0,0x311,0x522,0x944,0x1188]
private def cands_16 : List Nat := [0x821,0x1021,0x441,0x1041,0x481,0x881,0xc01,0x1401,0x1801,0x812,0x1012,0x242,0x1042,0x282,0x882,0xa02,0x1202,0x1802,0x414,0x1014,0x224,0x1024,0x284,0x484,0x604,0x1204,0x1404,0x418,0x818,0x228,0x828,0x248,0x448,0x608,0xa08,0xc08,0xc10,0x1410,0x1810,0xa20,0x1220,0x1820,0x640,0x1240,0x1440,0x680,0xa80,0xc80,0xe00,0x1600,0x1a00,0x1c00]
private def compat_16 (i : Nat) : Nat := (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 0xffd7fbffffe9c else (if i < 2 then 0xffcffffdffe74 else 0xfebfeffffff23)) else (if i < 4 then 0xfe7ffffffee71 else (if i < 5 then 0xf5fffff7fff0b else 0xf3fffffffbe8e))) else (if i < 9 then (if i < 7 then 0x67fe7fffffe0a else (if i < 8 then 0x5efdffbfffe21 else 0x3fdbffffdfe14)) else (if i < 11 then (if i < 10 then 0xfffafeffd39ff else 0xfff9ffff4e9ff) else (if i < 12 then 0xff3ff7ffe47ff else 0xfe7fffffce3f7)))) else (if i < 19 then (if i < 16 then (if i < 14 then 0xf9fffffbe17ff else (if i < 15 then 0xf3ffffffd1ddf else 0xabf7bfffc15ff)) else (if i < 17 then 0x9f6fffdfc43ff else (if i < 18 then 0x3fdbffffc28ff else 0xfffcff273ffff))) else (if i < 22 then (if i < 20 then 0xfff9ff9d3fbff else (if i < 21 then 0xffe7fdc8fffff else 0xffcfff9c7fffd)) else (if i < 24 then (if i < 23 then 0xf9ffffc2fdfff else 0xf5ffffa3bffef) else (if i < 25 then 0xcdbfdf82bffff else 0x9f6fff886ffff))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then 0x5efdff853ff7f else (if i < 28 then 0xfffc4e7fbffff else 0xfffa3a7fffdff)) else (if i < 30 then 0xffe791fefffff else (if i < 31 then 0xffd738ffffffe else 0xff3f85ffff7ff))) else (if i < 35 then (if i < 33 then 0xfebf477fffffb else (if i < 34 then 0xcdbf056ffffff else 0xabf710fff7fff)) else (if i < 37 then (if i < 36 then 0x67fe0a7ffffbf else 0x67f87e7fbfdbf) else (if i < 38 then 0x5ef8ff3f3fb7f else 0x3fd8feff5f8ff)))) else (if i < 45 then (if i < 42 then (if i < 40 then 0xabc7b9fef7ffe else (if i < 41 then 0x9f47fddcefffd else 0x3fc3fbfddfefc)) else (if i < 43 then 0xcc3fc7efff7fb else (if i < 44 then 0x9e2ff7dfee7f7 else 0x5e3defbffef73))) else (if i < 48 then (if i < 46 then 0xc1bfdfe3fdfef else (if i < 47 then 0xa1f7bffbf1fdf else 0x61fe7ff7fbf8f)) else (if i < 50 then (if i < 49 then 0x1b61feff7fbf else 0xc2ddf8feff7f) else (if i < 51 then 0xb43bfdfc7eff else 0x6d87fbfdfe3f))))))
private def modes_16 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_16 : List (List Nat) := [[0xffffffffffff,0x76df6bb5dafff,0xbb7bb6db7fed7,0xddeddd7fedb6d,0xefb6ffeeb75ba,0x0,0x0],[0xfffffffff,0xfff1f8fc7e3f,0x76df6bb5dafff,0xbb7bb6db7fed7,0xddeddd7fedb6d,0xefb6ffeeb75ba,0x0]]
private def auts_16 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,7,6,8,9,10,12,11],[0,2,1,3,4,6,5,7,8,9,11,10,12],[0,2,3,1,4,6,7,5,8,9,11,12,10],[0,3,1,2,4,7,5,6,8,9,12,10,11],[0,3,2,1,4,7,6,5,8,9,12,11,10],[1,0,2,3,5,4,6,7,8,10,9,11,12],[1,0,3,2,5,4,7,6,8,10,9,12,11],[1,2,0,3,5,6,4,7,8,10,11,9,12],[1,2,3,0,5,6,7,4,8,10,11,12,9],[1,3,0,2,5,7,4,6,8,10,12,9,11],[1,3,2,0,5,7,6,4,8,10,12,11,9],[2,0,1,3,6,4,5,7,8,11,9,10,12],[2,0,3,1,6,4,7,5,8,11,9,12,10],[2,1,0,3,6,5,4,7,8,11,10,9,12],[2,1,3,0,6,5,7,4,8,11,10,12,9],[2,3,0,1,6,7,4,5,8,11,12,9,10],[2,3,1,0,6,7,5,4,8,11,12,10,9],[3,0,1,2,7,4,5,6,8,12,9,10,11],[3,0,2,1,7,4,6,5,8,12,9,11,10],[3,1,0,2,7,5,4,6,8,12,10,9,11],[3,1,2,0,7,5,6,4,8,12,10,11,9],[3,2,0,1,7,6,4,5,8,12,11,9,10],[3,2,1,0,7,6,5,4,8,12,11,10,9],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,5,7,6,0,1,3,2,8,9,10,12,11],[4,6,5,7,0,2,1,3,8,9,11,10,12],[4,6,7,5,0,2,3,1,8,9,11,12,10],[4,7,5,6,0,3,1,2,8,9,12,10,11],[4,7,6,5,0,3,2,1,8,9,12,11,10],[5,4,6,7,1,0,2,3,8,10,9,11,12],[5,4,7,6,1,0,3,2,8,10,9,12,11],[5,6,4,7,1,2,0,3,8,10,11,9,12],[5,6,7,4,1,2,3,0,8,10,11,12,9],[5,7,4,6,1,3,0,2,8,10,12,9,11],[5,7,6,4,1,3,2,0,8,10,12,11,9],[6,4,5,7,2,0,1,3,8,11,9,10,12],[6,4,7,5,2,0,3,1,8,11,9,12,10],[6,5,4,7,2,1,0,3,8,11,10,9,12],[6,5,7,4,2,1,3,0,8,11,10,12,9],[6,7,4,5,2,3,0,1,8,11,12,9,10],[6,7,5,4,2,3,1,0,8,11,12,10,9],[7,4,5,6,3,0,1,2,8,12,9,10,11],[7,4,6,5,3,0,2,1,8,12,9,11,10],[7,5,4,6,3,1,0,2,8,12,10,9,11],[7,5,6,4,3,1,2,0,8,12,10,11,9],[7,6,4,5,3,2,0,1,8,12,11,9,10],[7,6,5,4,3,2,1,0,8,12,11,10,9]]
private def chkMode_16 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x1ff 0x3fe00 0x7fc0000 0xff8000000 0x70180c0600 0x38060300003 0x1c018000180c 0xe00000c06030 0x0 0x76d86a351a800 0xbb43b0d8400d4 0xdc2dc5002c361 0xe1b60062b158a badCols_16 m U b0 b1 b2
private def c16_0 : Cert := .s 0 0x300349805402 0x66bc4c0002 0x2024e59c1440 [(16,.s 0 0x300119c14002 0xe4ec0d0000 0x20a475d40042 [(33,.c 0 0x100244854002 0xe210480002 0xa0409d0040),(42,.c 0 0x4004c814002 0xe4384d0000 0x4a4201c4042)]),(25,.s 0 0x108768845002 0x24421a000402 0x24c460841440 [(31,.s 0 0x306080004402 0x208052841002 0xe0c0841440 [(27,.c 0 0x308040805402 0x20408a000002 0x804a801440)]),(37,.c 0 0x20a660801002 0x240312004002 0x4a520004040)]),(39,.s 0 0x10a30c0c4002 0x280299c01002 0x20a015cc1040 [(10,.s 0 0x100308404442 0x8029d800002 0x8015c40440 [(42,.c 0 0x4000c004402 0x8018c40002 0x48000840440),(45,.c 0 0x300084004442 0x280118000002 0x8188040440)]),(38,.s 1 0xc080040040 0x204085c05000 0x208209c41002 [(32,.c 0 0x280100005042 0x20c004c00002 0x88005841040)]),(42,.c 0 0xa00c8c1002 0x40018404002 0x4a0040c4040)]),(42,.s 0 0x4000c084402 0x4478c41002 0x404609c1440 [(37,.c 0 0x2460801002 0x40010404002 0x42420104040)]),(43,.c 0 0x204309c04402 0x8267c0c0002 0x206465dc0440)]
private def c16_1 : Cert := .s 0 0x10212c0c2002 0x28401bc22602 0x206025ce0640 [(12,.s 0 0x128003042 0x40601c4ca002 0x4420250c9240 [(23,.c 0 0x40212880b002 0x46032080200 0x44411800a242),(25,.s 0 0x200120003042 0x60201a04a002 0x442028049240 [(38,.c 1 0x400002048040 0x400120001000 0x2804b002)]),(45,.s 0 0x2020240c1002 0x204110008202 0x21240c8240 [(27,.c 0 0x2c001042 0x204008080002 0x200020009240)])]),(15,.s 1 0x40020c8040 0x204111c80002 0x202031c48402 [(26,.c 1 0x80010008040 0x8011c400002 0x128408402),(27,.s 0 0x100028080442 0x28400bc00002 0x204021c88440 [(42,.c 0 0x28880442 0x4400a400002 0x44020088440)])]),(42,.s 0 0x288a2442 0x40201e442002 0x4420240c0640 [(38,.c 0 0x40002c842002 0x44022400000 0x444008042042)]),(46,.s 0 0x104128820602 0x48201e0c0002 0x4060248e0640 [(24,.c 1 0x80011000240 0x841300a0400 0x4029080602)])]
private def c16_2 : Cert := .s 0 0x40a44c8cb002 0x24421b422602 0x64e6051e8640 [(11,.s 0 0x10a76c0c4002 0x20421bc20602 0x20e4658e0e40 [(20,.s 0 0x10234c0c4802 0x604608820602 0x2060449e0e40 [(28,.s 0 0x200304920402 0x6022100c4002 0x4021001e4c40 [(44,.c 0 0x200200864402 0x700210180400 0x100010940842)])]),(46,.s 0 0x104328820602 0x40025f080002 0x4077820e40 [(18,.c 0 0x500260040402 0x4332020600 0x404100060a42),(37,.c 0 0x2320820202 0x402073000000 0x353000a42)])]),(14,c16_0),(16,.s 0 0x10a56c0d0000 0x244219410202 0x24a6651c0242 [(23,.s 1 0x410110240 0x445d0880000 0x44388180202 [(29,.s 1 0x44010010240 0x4030880000 0x40028080202 [(32,.c 0 0x110810202 0x406020090000 0x6030800242)])]),(31,.c 0 0x30005d410202 0x40e0880d0000 0x60a011540242),(46,.s 1 0x4011110240 0x41740c0000 0x26d1c0202 [(42,.s 0 0x4005c010202 0x4020280d0000 0x42030140242 [(38,.c 0 0x40004c050002 0x4028110040 0x440020140042)])])]),(29,c16_1),(31,.s 0 0x1040c8823602 0x40a01e4ca002 0x40e0849e8640 [(24,.c 1 0x4004011028200 0x40d0081440 0x89082642),(45,.s 0 0x3040c0021602 0x20a0160c8002 0xe0841e8640 [(27,.s 0 0x300048021602 0xc08c088002 0x208004128640 [(25,.c 0 0x1000c8001442 0x20400a020202 0x20c080028640)])])]),(32,.s 0 0x204140c23602 0x68a4160ca002 0x40e5045e8640 [(24,.s 0 0x141023402 0x48a41008a002 0x40a441089440 [(9,.c 0 0xa140002002 0x480400083042 0x8a041001240),(38,.s 0 0x4041003002 0x48810000a002 0x40c101008040 [(34,.c 0 0x4101002002 0x80400003002 0x84001001040)])])]),(43,.s 0 0x20424d822602 0x48a4180ca002 0x60e6011e8640 [(22,.c 0 0x424c420602 0x8a6180c8002 0xe4004e8640)]),(44,.s 0 0x5084480ca002 0x20421b422602 0x60c6011e8640 [(23,.s 0 0x50844880a002 0x420a0a2602 0x50c600128640 [(28,.c 0 0x2008a2402 0x50801200a002 0x508200188440)])])]
private def c16_3 : Cert := .s 1 0x4084188040 0x2241d1e81008 0x200271d01448 [(18,.s 0 0x310242301440 0x264390400408 0x74182348040 [(29,.c 1 0x4012448040 0x224110601008 0x200020049408),(43,.c 0 0x220300248400 0x284250400400 0x80040148040)]),(25,.s 0 0x2068809408 0x663b2000400 0x64388008048 [(44,.c 0 0x1002e8000440 0x22421a800000 0x2240a0808440),(45,.s 0 0x221a8000440 0x20205a001008 0x2000e0009448 [(38,.c 1 0x82008040 0x1e0001008 0x68009008)])]),(27,.s 1 0x4084188040 0x2240c1e81008 0x210049d01048 [(10,.s 1 0x5508008 0x200e0c00448 0x100a9100440 [(21,.s 0 0x100068208400 0x2800a1c00408 0x200009e08048 [(42,.c 0 0x68a08400 0x40020400408 0x40008208040)]),(45,.c 1 0x80004108048 0x1800e0000408 0x100a8100440)]),(29,.s 0 0x10002c208000 0x2a4021c00008 0x224009e08040 [(12,.s 1 0x2000005408000 0x20c81040 0x28088040 [(21,.c 0 0x28a09000 0x244021400000 0x240009208040)]),(19,.s 1 0x1408008 0x20020c80048 0x29080040 [(45,.c 0 0x100028080040 0x2a0008000008 0x220020088040)]),(42,.c 0 0x64024800000 0x28608008 0x64008208040)])]),(37,.s 0 0x32120208000 0x2900f1c01008 0x202051d09048 [(33,.c 1 0x10508048 0x20250e01008 0x22200300040),(42,.c 0 0x12060809000 0x70030600008 0x62000308040)]),(40,.s 1 0x4084088040 0x1041d1c81008 0x200251c01448 [(42,.c 0 0x10044889000 0x54010400408 0x44004088440)])]
private def c16_4 : Cert := .s 0 0x220159c33008 0x1c0488096200 0x3c0051c05a48 [(20,.s 0 0x120058913008 0x4407880b6200 0x140390125a48 [(43,.c 0 0x220340826200 0x680418082000 0x80318124240),(45,.c 0 0x120108134208 0x2004d8091000 0x300050105a48)]),(29,.s 0 0x120128036208 0x600019c93000 0x300031c05a48 [(42,.c 0 0x4200088b6000 0x38413048 0x440020085240),(43,.s 0 0xa0128024000 0x600031c80200 0x280019c04240 [(13,.c 0 0x20109822200 0x80038082000 0x21880240)])]),(33,.s 1 0x4002000a0840 0x500050c81208 0x100010412a48 [(14,.s 1 0x90840 0x100050c85008 0x250c01808 [(43,.c 0 0x8240084000 0xa0210c00000 0x28040c80040)]),(43,.s 0 0xa0210820200 0x400240482000 0x80050402240 [(39,.c 0 0x200c22040 0x88210080000 0x8000482240)])]),(39,.s 0 0x108108037008 0x200099c92200 0x308011c01a48 [(42,.c 0 0x80b6040 0x8018c13008 0x48000881240),(43,.c 0 0x200109c26200 0x88018082000 0x208001c80240)]),(40,.s 0 0x1501c8085000 0x210419c20208 0x240181ca4a40 [(13,.s 0 0x110058823008 0x50489080200 0x140051002248 [(32,.c 0 0x10040883040 0x10510020008 0x1010a2240)]),(46,.c 0 0x110059801208 0x4501880a0000 0x40191820a48)]),(46,.s 0 0x1601c8031000 0x400019890208 0x60191820a48 [(43,.c 0 0x20119820200 0x480048080000 0x80051800240)])]
private def c16_5 : Cert := .s 0 0x2a0200811c40 0x602614046408 0x482004157a40 [(27,.s 0 0x12008c816800 0x640408012608 0x260080900e40 [(12,.c 0 0x8c807200 0x660408002000 0x260084104240),(43,.c 0 0x280004804600 0x620408002400 0xa0008902240)]),(31,.s 0 0x220010810608 0x402084056400 0x602014146248 [(12,.s 0 0x220080841000 0x602014006000 0x422084146040 [(9,.c 0 0x220000803040 0x602084042000 0x402004141240)]),(44,.s 0 0x120080854400 0x600010010600 0x220090940240 [(13,.c 0 0x120010800600 0x80042400 0x100010142240)])]),(32,.s 0 0x220100904600 0x682414040408 0x402504144a40 [(12,.s 0 0x222110803000 0x402404006200 0x200014905240 [(18,.c 0 0x220100006200 0x600410043000 0x400000145240)]),(13,.c 0 0xa2100800600 0x2414042408 0x80004942240),(16,.c 0 0x220100810200 0x402414054008 0x602004944240)]),(42,.c 0 0x20000911440 0x402414056408 0x442004147240),(44,.s 0 0x320200804600 0x200610052c00 0x100000156a40 [(46,.c 0 0x120210900600 0x400200050400 0x100010150a40)])]
private def c16_6 : Cert := .s 0 0x18204c857800 0x46798022608 0xc43c0971e40 [(41,c16_5),(45,.s 0 0x38004c051c00 0x200590024608 0x80188175a40 [(37,.c 0 0x202110024208 0x824c0011800 0x280050111a48),(38,.s 0 0x38000c055800 0x2044c0000008 0x80448151848 [(32,.c 0 0x204104104000 0x280440051008 0x84140151840)])]),(46,.s 0 0x1463cc020600 0x482008851808 0xc4380971e40 [(28,.s 0 0x80310831c00 0x402284040408 0x82094951840 [(42,.c 0 0x402004871400 0x40010010408 0x442004140040),(44,.c 0 0x100280860400 0x400210010c00 0x90970840)])])]
private def c16_7 : Cert := .s 0 0xa568a47008 0x246219422600 0x248661861e48 [(16,.s 1 0x44011410240 0x4570e44008 0x40669840208 [(31,.s 1 0x4081010240 0x2040d0e04008 0x200059c00208 [(18,.s 0 0x508040050008 0x4090614200 0x408080244248 [(45,.c 0 0x108040054008 0x204090210200 0x208050240248)])]),(45,.s 0 0x300108214200 0xc478050008 0x208460240248 [(37,.c 0 0x200100214200 0xa470010008 0x20a060000240)])]),(31,.s 0 0x10a048207008 0x206089c22600 0x308041c21648 [(18,.s 0 0x608000245408 0x3040d0402400 0x508050443048 [(9,.c 0 0x3000c0203040 0x600000402208 0x8080240240),(17,.c 0 0x200080222040 0x700050402008 0x1080d0240040)]),(28,.s 0 0x2080a26400 0x50a010403008 0x508080821440 [(24,.s 1 0x4000011020008 0x90204448 0x81002440 [(12,.c 0 0x2011207000 0x40a080002000 0x408011001040)]),(45,.c 0 0x200080225400 0x30a010000408 0x10a080204040)]),(46,.c 0 0x1020c8201200 0x406009820408 0x4081a20640)]),(43,.s 0 0x206109e26600 0x8a478042000 0x20c461c60640 [(33,.s 0 0x6200226600 0x8a050842000 0xc240860640 [(22,.c 0 0x4200624600 0x8a250040400 0xe040460240),(46,.s 0 0x6200220600 0x482040840400 0x84240860240 [(28,.c 0 0x200a60400 0x482210000400 0x402000860040)])]),(46,.s 0 0x402168a00400 0x86031020600 0x404109220240 [(18,.s 0 0x80160060400 0x400030200600 0x80050240240 [(38,.c 0 0x80160240000 0x404020000000 0x480040040040)])])]),(44,.s 0 0x100248202840 0x204619c20600 0x20c001e62e40 [(14,.s 0 0x300208204400 0x20c670c40400 0x8468a40840 [(24,.c 0 0x49204400 0x10c438000000 0x108461000c40)]),(29,.s 0 0x100038202400 0x604021c20600 0x204019e22a40 [(18,.s 0 0x200020260400 0x704010402400 0x500020062840 [(9,.c 0 0x300020202200 0x600000442000 0x100020040a40)])]),(46,.s 0 0x500248200400 0x4211860400 0x400009a60840 [(9,.c 0 0x100208200200 0x400249840000 0x100041840a40)])]),(46,.s 0 0x46309220600 0x402068841008 0x44261861e40 [(28,.s 0 0x402320240400 0x231821408 0x402001861840 [(42,.c 0 0x402020861400 0x42030200408 0x440000240040)])])]
private def c16_8 : Cert := .s 0 0x4119036200 0x1884e8013008 0x10c471001a48 [(10,.s 1 0x80011000848 0x580158006008 0x400128006c40 [(31,.s 1 0x81000040 0x5000c8006008 0x400009006408 [(28,.s 1 0x81000040 0x100090006008 0x11002408 [(46,.c 0 0x30080000440 0x510010000008 0x500081000440)])]),(34,.c 0 0x190100004440 0x20408002c08 0xb0009002840)]),(37,.s 1 0x400401010248 0x480550025808 0x82051003a00 [(29,.c 0 0x22120031840 0x482030006008 0x400001017a40),(31,.s 1 0x81010240 0xd0025008 0x2051003208 [(46,.c 1 0x11010248 0x200d0021008 0x30081020200)])]),(40,.s 0 0x114049021200 0x410518006008 0x404101026a40 [(31,.s 0 0x110049025200 0x414088002008 0x400001026248 [(28,.c 0 0x10080021040 0x510010006008 0x500081006040)])]),(41,.s 0 0x20119013000 0x500428016208 0x100031005a40 [(31,.s 0 0x20019012208 0x500088013000 0x500011001248 [(14,.c 0 0x100088015000 0x20019010008 0x20081004040)]),(43,.c 0 0xa0120000040 0x400438006000 0x480009006240)]),(46,.s 0 0x100159011000 0x4040a8030208 0x40f1021a40 [(43,.c 0 0x4061020200 0x480138000000 0x404109020240)])]
private def c16_9 : Cert := .s 0 0x260308012600 0x4bec52000 0x2406a4840e40 [(3,.s 0 0x620308046408 0x2002b6c00600 0x4000ac846a48 [(16,.s 1 0x10410248 0x5b4c44008 0x6ac840200 [(46,.c 1 0x40010010248 0x201b4840008 0x402ac840200)]),(34,.s 1 0x2000406000848 0x500c04608 0x8c02e40 [(18,.c 0 0x200102404440 0x220400042c08 0x60002442a40)]),(42,.c 1 0x12400248 0x40001cc46008 0x400028046600)]),(12,.s 0 0x42c847000 0x6039a402000 0x607a0841040 [(9,.s 0 0x201ac802200 0x40040a443000 0x4004a4841240 [(33,.c 0 0x206801200 0x420200442000 0x20006042240),(42,.c 0 0x20028803040 0x40040e442000 0x440424041240),(45,.s 0 0x2201a4000200 0x20000a041000 0xac041240 [(34,.c 0 0x220106000200 0x200408041000 0xe041240)])]),(45,.s 0 0x220108001000 0x2000b6044000 0x201ac044040 [(34,.c 0 0x200404045000 0x22010a000000 0x20508041040)]),(46,.c 0 0x40022c841000 0x603b2000000 0x460188041040)]),(14,.s 0 0x360300014400 0x4b6c50400 0x2606a4840840 [(27,.s 0 0x36000c014000 0x4aac10400 0x2604a0800c40 [(43,.c 0 0x2a0008804400 0x200424400400 0x8042c004040)]),(43,.c 0 0x220724840400 0x280210404400 0x80424844040)]),(43,.s 0 0x220108c02600 0x8043c042000 0x200424c40640 [(33,.c 0 0x80214800600 0x420200442400 0xa0010042240),(46,.c 0 0x20124800600 0x480038040400 0x40000c840240)]),(44,.s 1 0x12450840 0x202b0c00600 0x2002a0042e00 [(27,.s 0 0x520408812000 0xaa412600 0x5004a0000e40 [(45,.c 0 0x320020000600 0x20048a010400 0x10002a010a40)]),(34,.c 1 0x402050840 0x20400c00600 0x200000442e00)]),(46,.s 0 0x42000c850000 0x4039a010600 0x440384040e40 [(29,.s 0 0x20128810600 0x40001e050000 0x400024840e40 [(42,.c 0 0x20028810440 0x40001e050000 0x440024040640)])])]
private def r16_0 : Cert := .s 0 0x14438c036600 0x847ac53008 0x4c7e0861e48 [(1,c16_2),(15,c16_3),(19,c16_4),(20,c16_6),(21,c16_7),(24,c16_8),(37,.s 0 0x62380026200 0xa472c03008 0x487e0805a48 [(16,.s 1 0x8010410048 0x603d0c04208 0x4a3a0004200 [(34,.c 0 0x2100014040 0x222400c00008 0x260000c10240)]),(40,.s 0 0x412040c03000 0x50790024208 0x442380426a40 [(45,.c 0 0x202050021008 0x12580004200 0x210150004a48)]),(43,.s 0 0x22a460802000 0x280310026200 0xa720024240 [(22,.c 0 0xa0320024200 0xa670400000 0x8a440004240),(46,.c 0 0x20360820200 0x482230000000 0x402100020240)]),(45,.s 1 0x4000412000848 0x5d0025208 0x21a0024a40 [(39,.c 1 0x12000848 0x190025208 0x200180004a00)]),(46,.c 0 0x2072801200 0x4623a0020008 0x60392020a40)]),(40,.s 0 0x41004c847000 0x54398420608 0x444384066e40 [(34,.s 0 0x11010c046000 0x214408c20608 0x204004c62e40 [(12,.s 1 0x404400040 0x10100c05200 0x10108006240 [(18,.c 0 0x210100006040 0x204400443000 0x50400041240)]),(42,.s 0 0x1000c406040 0x14408820408 0x44000c22640 [(18,.c 0 0x54000024600 0x10400402048 0x44000442640)])]),(44,.s 0 0x210208864400 0x3042d0402400 0x110058446840 [(9,.s 0 0x1002c8002200 0x410008c42000 0x10280840a40 [(45,.c 0 0x310048000200 0x10088040000 0x200000040a40)]),(46,.c 1 0x4010040840 0x42d0820400 0x10288060c00)]),(45,.s 0 0x214048021600 0x1009c044008 0x204084064e40 [(32,.s 0 0x210104004600 0x204050041408 0x10140041a48 [(17,.c 0 0x10144060000 0x210010000008 0x200044040840)])])]),(41,c16_9),(43,.s 0 0x856c866000 0x284018402600 0x20c464c40640 [(33,.s 0 0x4244c20600 0x480210046400 0x404000466240 [(39,.c 0 0x204406440 0x84210820600 0xc000c62240)]),(46,.c 0 0x4164820600 0x480038040400 0x404108060240)]),(45,.s 0 0x30400c034600 0x847a051008 0x20c460061e48 [(31,.s 0 0x3000c4024600 0x20801a041408 0x8088065248 [(16,.c 0 0x30001c014208 0xc0c8050000 0x208050040248),(38,.c 0 0x308048041008 0x204086004000 0x800e044048)]),(32,.s 0 0x208560065408 0x204016000600 0x8476041a48 [(16,.c 0 0x204100014200 0x8474050008 0x20c064040240)])]),(46,.s 0 0x40026c841408 0x443b2020600 0x444188061a48 [(16,.s 0 0x1000ec850000 0x444308010208 0x443a0840240 [(28,.c 1 0x10050048 0x40194800008 0x403a0040000)]),(44,.c 0 0x1042e0820600 0x40023a040400 0x404088860a40)])]
private def orbs_16 : List (Nat × Nat × Cert) := [(6,0xfffe070381c0,r16_0)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_16 : checkModesOk l4_16 cands_16 modes_16 badCols_16 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_16 : checkVmCompatOk cands_16 0x1ff 0x3fe00 0x7fc0000 0xff8000000 0x70180c0600 0x38060300003 0x1c018000180c 0xe00000c06030 0x0 0x76d86a351a800 0xbb43b0d8400d4 0xdc2dc5002c361 0xe1b60062b158a compat_16 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_16 : checkCandsComplete l4_16 cands_16 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_16 : checkAutsOk l4_16 cands_16 auts_16 orbs_16 = true := by decide
private lemma nodup_16 : cands_16.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_16 : chkMode_16 0 (((1 <<< cands_16.length) - 1) - (((1 <<< cands_16.length) - 1) &&& foldOrbs orbs_16 0)) 0x10162b05614 0x18b848243a 0x1191a746a0f = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_16_0 : checkCertG chkMode_16 compat_16 0x40 0x67fe7fffffe0a 6 r16_0 = true := by decide
private lemma orbs_ok_16 : checkOrbsG chkMode_16 compat_16 ((1 <<< cands_16.length) - 1) orbs_16 = true := by
  change checkOrbsG chkMode_16 compat_16 0xfffffffffffff [(6,0xfffe070381c0,r16_0)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffffff &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0xfffffffffffff - 0x40) &&& compat_16 6) = 0x67fe7fffffe0a by decide, orb_ok_16_0, Bool.true_and]
  rw [show (0xfffffffffffff - (0xfffffffffffff &&& 0xfffe070381c0)) = 0xf0001f8fc7e3f by decide]
  rfl
private lemma no_targets_16 : noTargetsOrbs orbs_16 = true := by decide
private lemma close_cls_16 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 16)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_16 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_16 vm_ok_16 comp_ok_16 auts_ok_16 nodup_16 root_col_16 orbs_ok_16 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_16 Pt]; decide)

-- Class 29 (ncands=44, norbs=12, nauts=2)
private def l4_29 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0x1904]
private def cands_29 : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x282,0x882,0x1082,0xa02,0x1202,0x414,0x224,0x244,0x284,0x484,0x604,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x608,0xa08,0x1208,0x1408,0x1410,0x1220,0xa40,0x1240,0x680,0xa80,0x1280,0x1480,0x1600]
private def compat_29 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xfbffdfffffc else 0x9ffbffffefc) else (if i < 3 then 0xffffffbfd73 else (if i < 4 then 0xff7fff7fad3 else 0xfefffdfe98f))) else (if i < 8 then (if i < 6 then 0xfefffbffac7 else (if i < 7 then 0xc7ff7ffb82f else 0xeffdffffc3b)) else (if i < 9 then 0x9ffbffffa15 else (if i < 10 then 0xedefffff92b else 0x5adfffff887)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xff7fffc77ff else 0xfefffde8fef) else (if i < 14 then 0xf9fff7e8fff else (if i < 15 then 0xc7ff7fe0fbf else 0xb7feffe37ff))) else (if i < 19 then (if i < 17 then 0x77f7ffe07ff else (if i < 18 then 0xff36ff1f7ff else 0xffedef1fffb)) else (if i < 20 then 0xff1bdb1fff7 else (if i < 21 then 0xffffb8fffff else 0xfec770fefef))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfe9bd87ffdf else 0xf9c745fdfff) else (if i < 25 then 0xfdedc7bffff else (if i < 26 then 0xfb9bc37fffe else 0xfff83efffff))) else (if i < 30 then (if i < 28 then 0xc7c035fbfbf else (if i < 29 then 0xb7b03fd7fff else 0xefe82fbff7f)) else (if i < 31 then 0x9f981b7fefd else (if i < 32 then 0x778675cffff else 0xedc565bfdff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0x5a83517fbff else 0x3f12db5ffff) else (if i < 36 then 0x3f3fff5f7f7 else (if i < 37 then 0x5adff9febcf else 0xe9efe7fddff))) else (if i < 41 then (if i < 39 then 0x58dfd7fdbfe else (if i < 40 then 0x7f67fe3fbf else 0xc5ed7ffbd3f)) else (if i < 42 then 0x2db7ffbabd else (if i < 43 then 0x173afff7efd else 0x1217ffefbff))))))
private def modes_29 : List (List Nat) := [[0,0,1,2,3,4],[1,0,2,3,4,0],[0,1,2,3,4,5]]
private def badCols_29 : List (List Nat) := [[0x7ffffffffff,0xbfb8cbf7e5f,0xdbdb1779ab7,0xcec9793affd,0xf7f675dffaf,0x0,0x0],[0xfff7fffffff,0x7ffffffff,0xbfb8cbf7e5f,0xdbdb1779ab7,0xcec9793affd,0x0,0x0],[0x7ffffffff,0x7f87ffef9ff,0xbfb8cbf7e5f,0xdbdb1779ab7,0xcec9793affd,0xf7f675dffaf,0x0]]
private def auts_29 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[8,11,2,12,4,6,5,7,0,9,10,1,3]]
private def chkMode_29 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x7fc 0x1f800 0x7fffe0000 0x8000e080c 0x1000701030 0x6003802001 0x7807c00c1c2 0x4100000 0xbf388a17650 0xc8c90038800 0x12121040284 0xe5e4248052b badCols_29 m U b0 b1 b2
private def c29_0 : Cert := .s 0 0x3422541a82 0xd02505f008 0xa00113ca5a [(21,.s 0 0x840305c08a 0x14004062a42 0x1800123ca48 [(28,.c 1 0x16002006ac8 0x80011056008 0x90003250ac2),(29,.s 0 0x2420220202 0x400220e80a 0xe402028a40 [(16,.c 0 0x2402200202 0x402021000a 0x2020030248)]),(37,.c 0 0x2406200882 0x800025c00a 0xa004078840)]),(23,.s 0 0x840055d082 0x102484180a 0x902413c850 [(9,.c 0 0x1430061a02 0x902455d008 0x8000d3ca02),(28,.c 0 0x1000551882 0x11000845048 0x10010114852),(40,.s 0 0x10400449002 0x495180a 0x10404130810 [(36,.c 0 0x1000158802 0x11404060008 0x10400930802)])]),(27,.s 1 0x85008020a1a 0xb51a088 0x573a92 [(34,.s 1 0x7009008818 0x408112088 0x100115b812 [(9,.c 0 0x1400141a02 0x500105b008 0x9118a0a)]),(37,.c 0 0x1002551882 0x3008049008 0x2000138812)]),(28,.s 0 0x10305700a 0x14300540ac2 0x10010517ad8 [(36,.s 1 0x11000106ac8 0x13016008 0x10103150ac2 [(37,.c 0 0x1002150882 0x3010044008 0x2010110842)]),(37,.c 0 0x2555882 0x2210045008 0x201011085a)]),(31,.c 1 0x7024006818 0x1000350e2c8 0x11024541ad2),(32,.c 0 0x1502401882 0xd00411f008 0x810013c85a),(33,.s 0 0x221041882 0x800415f00a 0x820013c8d0 [(9,.s 0 0x21069a02 0x224153008 0x8004132a0a [(14,.c 0 0x25140a02 0x20004400a 0x204120a00)]),(37,.c 0 0x2024141882 0x820005d00a 0xa00413c858),(40,.c 0 0x10201108800 0x20405300a 0x10000171812)]),(40,.s 0 0x1040254100a 0x400505b802 0x10001138818 [(36,.c 0 0x1003158802 0x11404042008 0x10400130802)])]
private def c29_1 : Cert := .s 0 0x850255c086 0x6905842802 0xa81193c814 [(19,.s 0 0x12121884882 0x1c00419e004 0xa111918816 [(27,.c 1 0x86000192084 0x108a812 0x80008110896),(31,.c 1 0x1600410a004 0x4025002892 0x118c816)]),(27,.s 0 0x355a086 0x2808040802 0x2800532894 [(34,.c 1 0x6008112004 0x409008890 0x115a816),(38,.c 0 0x1558086 0x4808040802 0x808530894)]),(29,.s 0 0xc22400812 0xc00091e006 0x88a013c814 [(33,.c 1 0xa80011e004 0x20026812 0x8200138816),(37,.s 1 0x2800024812 0x8800251c004 0x88020130816 [(34,.c 0 0x8420118004 0x2020004802 0xa000118816)])]),(31,.c 1 0x1680410e004 0x4007402890 0x114c816),(33,.s 0 0x1000105e006 0x12a04104800 0x2814172816 [(7,.s 0 0x2804142082 0x820105c002 0xa81513e010 [(11,.c 0 0x2200100882 0x8205046000 0xa011144812)]),(39,.s 0 0x8001140006 0x2a04042002 0xa804122014 [(11,.c 0 0x8201040004 0x2204102802 0xa000140816)])]),(40,.s 0 0x1000345a006 0x14804d00800 0x814172816 [(34,.c 1 0x14004912004 0x440180a810 0x5158816)])]
private def c29_2 : Cert := .s 0 0x14234c5ca0 0x40041c7206 0x90b9100e26 [(6,.s 0 0x6125140822 0x5120c3046 0x6494b03804 [(22,.c 0 0x4034443004 0x2121041842 0x6195802806),(33,.c 0 0x221043026 0x2204100840 0x2014143806),(36,.c 0 0x1434142004 0x31230c0842 0x2185902806)]),(21,.s 0 0x4230c4ca0 0x40042c6006 0x8031200c26 [(9,.c 0 0x4230c4220 0x40042c6802 0x8412200a02),(37,.s 0 0x24020c48a0 0x42c4406 0xa010200826 [(29,.c 1 0x8a000084004 0x422084c20 0x88020200c26)]),(40,.s 0 0x10003040822 0x4414042406 0x10412202804 [(19,.c 0 0x10010082026 0x14005080c00 0x1202806)])]),(23,.s 0 0x14244c5ca0 0x9c5206 0x9034100e26 [(40,.s 0 0x10010580822 0x110044c1404 0x1000941806 [(34,.c 0 0x1400141006 0x11004041c20 0x10000900826)])]),(32,.s 0 0x4104500c22 0x502087086 0xc416101c84 [(36,.c 0 0x506100086 0x1100086802 0x9014100804)]),(33,.s 0 0x2025141a22 0x200047086 0xa214100a84 [(40,.c 0 0x201041026 0x10004143802 0x10210100804)]),(37,.s 0 0x20301c5822 0x4064c5484 0xa48a500886 [(36,.c 0 0x1422140086 0x30240c4800 0xa09c100806)]),(40,.s 0 0x11403480820 0x140040c3406 0x1091043826 [(20,.s 1 0x11003080c20 0x4412182004 0x5001143c26 [(43,.c 0 0x1141026 0x100020c3802 0x10012100804)])])]
private def r29_0 : Cert := .s 0 0x120165b026 0x15e046a06c0 0x18c980f32c6 [(3,c29_0),(4,c29_1),(11,c29_2),(14,.s 0 0x13216400a6 0x29061c4202 0x3a94720284 [(10,.s 0 0x4027c4086 0x29058c4400 0x2991b20006 [(29,.s 0 0x20704006 0x2c002a0402 0x2c80da4004 [(25,.c 0 0x22204006 0x2800300402 0x2882124004)])]),(23,.s 0 0x30544026 0xc040e0282 0xc00da4284 [(36,.c 0 0x1420840086 0x18241c4200 0x814920206)]),(34,.c 1 0x6004104204 0x14210440a0 0x1125340226),(38,.s 0 0x121704026 0x4904280282 0x8905a4284 [(18,.c 0 0x8005402a2 0x4014044002 0x4894300280)])]),(20,.s 0 0x102115b026 0x15e228e12c0 0x18c981b22c6 [(10,.s 0 0x315b086 0x12c000e1402 0x1ac981b2084 [(23,.c 0 0x8030159006 0x10c000e1482 0x18c009b8084),(29,.c 0 0x2211b006 0x2c200a1400 0xac801b2006),(32,.c 0 0x10211a086 0xd000a1402 0x8c101b3084)]),(32,.c 1 0x8d002190044 0xc120ab0e0 0x8d00133086),(37,.s 0 0x1030159026 0x3e220e1000 0xac08130046 [(7,.s 0 0x3010149022 0x1e020e1080 0xac88120082 [(16,.c 1 0x2a08110002 0x161a0200a0 0x10101f0022)]),(31,.c 0 0x1020049026 0x28021c1042 0x3880108004)])]),(23,.s 0 0x10c300e12e2 0x8004459406 0x18c00cb82c4 [(36,.s 0 0x1030058006 0x11c240e02c0 0x10c008b02c6 [(39,.c 0 0x1024040086 0xc008e0202 0x9c040a0204)])]),(25,.s 0 0x1320510a6 0x12904062202 0x1288a231284 [(6,.s 0 0x1030249026 0x2806043042 0x388422a004 [(16,.c 1 0x2806010044 0x1032060060 0x1104270006),(32,.c 0 0x1114009026 0x902002042 0x1804023004)]),(10,.s 1 0x12804063402 0x8026018484 0x810a27b006 [(28,.c 0 0x2253086 0x12900201402 0x12910052004)]),(15,.s 0 0x1020490a6 0x12904062202 0x1288a221284 [(29,.c 0 0x1020009226 0x3822023000 0x2880222206),(36,.c 0 0x1102048086 0x12904062202 0x13888028204)]),(36,.s 0 0x1022050086 0x13824062200 0x1a898030206 [(32,.c 1 0x8804012004 0x1016022080 0x9110030006)]),(39,.s 0 0x1222010a6 0x2904222202 0xa802021284 [(18,.c 0 0x2802041282 0x8004043022 0xa800200220)])]),(29,.s 0 0x3c204a9220 0x5220013406 0xac000b2246 [(21,.s 0 0x2c202a0222 0x400021a006 0xac000b8244 [(10,.c 0 0x8020218006 0x2c00282402 0xac000ba004)]),(31,.c 1 0x5000000646 0x280048a460 0x2820083206)]),(32,.s 0 0xd100ab0a2 0x4104410406 0x8c004b30c4 [(36,.c 1 0x9004012004 0xc140aa0c0 0x8d000b00c6)]),(37,.s 0 0x3e106a8020 0x1204651406 0xac080f1046 [(7,.s 0 0x2c100e9022 0x1204641482 0xbe886a0080 [(16,.s 0 0x1600650082 0x3a042a0400 0x28180f0002 [(5,.c 1 0x280c050002 0x41c0a00a0 0x6002f0082)])]),(31,.c 0 0x1004449026 0x28000c1442 0x3884080004)])]
private def r29_1 : Cert := .s 1 0xece028a7000 0x42129082a5 0x10d281a7285 [(6,.s 0 0x42571049820 0x40221c1045 0x6181b08825 [(13,.s 0 0x40561042024 0x1023c8841 0x404d032a805 [(33,.s 0 0xa21100860 0x20004a005 0x810168845 [(42,.c 0 0x221100821 0x40200042004 0x40000160845)]),(35,.c 1 0x802300045 0x5300a060 0x170342005)]),(16,.s 1 0x428230d0060 0x4452180045 0x4321350025 [(17,.c 0 0x121310025 0x46342a00000 0x42040130045),(23,.c 1 0x40800190045 0x450880060 0x20950025)]),(17,.c 0 0x4021309025 0x42342a01000 0x46100928045),(33,.c 1 0x42a00100005 0x211008860 0x21141845),(35,.s 0 0x2971009020 0x4062101045 0x6981b00005 [(18,.c 0 0x4050049021 0x2842101040 0x6880b40001)])]),(11,.s 0 0x100211c5aa1 0x446528c7004 0x504d8302a85 [(32,.c 1 0xec000186881 0x452087024 0x4542101885),(37,.s 0 0x42470041820 0x223c5085 0xa0883008a5 [(33,.c 1 0x48200100085 0x2230000820 0x2000145885),(41,.c 1 0x20002380085 0x2412080820 0x20203418a5)]),(39,.s 0 0x213c18a1 0x44428c3204 0x8442300a85 [(33,.c 0 0x211412a5 0x200043800 0x8200100a85)]),(41,.c 0 0x20021140aa1 0x204120c3004 0x490b03a85)]),(16,.s 0 0x1211500a5 0x36f000e0200 0x12c08bb0285 [(25,.s 1 0x60002110084 0x12832020220 0x12908330284 [(18,.c 2 0xa210000 0x100121002a0 0x30008340280)]),(28,.s 0 0x1101500a5 0x36b000c0200 0x12800b90285 [(24,.c 0 0x13100a5 0x34a00280200 0x10810190285)]),(30,.s 0 0x1011500a5 0x12940060200 0x12800b30285 [(38,.s 0 0x141210024 0x14900300280 0x10840130284 [(18,.c 0 0x108001402a0 0x4040050000 0x10840310280)])]),(42,.s 1 0x46200910085 0x142218a0220 0x101083b0285 [(18,.c 1 0x56200900281 0x4200850020 0x10008350281)])]),(18,.s 0 0x1001014d2a1 0x42e42047000 0x52c88b02281 [(38,.c 0 0x50c50145280 0xc00004d020 0x188883082a0),(39,.s 0 0x2c00043020 0x242141281 0xac00102281 [(21,.c 1 0xa840042001 0x4420022a0 0x8402240281),(23,.c 0 0x8000141021 0xc40041280 0x8c00900281)]),(41,.s 0 0x120492a1 0x22800143000 0x2882b02281 [(34,.c 0 0x1492a1 0x22400043000 0x2400b02281)])]),(21,.s 0 0x2806300c025 0x36c400a2200 0x1ac022ac205 [(7,.s 1 0xec0020a4081 0x245308e020 0x6450222081 [(35,.c 1 0x6842002081 0x2805100e020 0x2c003204081)]),(28,.c 0 0x30011004225 0x36802086000 0x2810282205),(42,.c 1 0x46002002205 0x140210a6020 0x100022a4205)]),(24,.s 0 0x1000118c2a5 0x70e48087000 0x40c90123285 [(38,.s 0 0x10c410a92a0 0x4040185004 0x18c98124284 [(42,.c 0 0x40001185224 0x140000a5080 0x50088120284)]),(39,.c 0 0x11012a5 0xe400a3000 0x8c00122285)]),(30,.s 0 0x12940009220 0xc040907005 0x1a980124205 [(7,.s 0 0x400010d0a1 0x2940807000 0x6980920081 [(39,.s 0 0x40001010a1 0x2940803000 0xe900900081 [(17,.c 0 0x8040101081 0x6140803020 0xa100120021)])])]),(37,.s 1 0x42e020a1080 0x8232188025 0x2840812d085 [(43,.c 0 0x301090a5 0x20220a5000 0x2008120085)])]
private def r29_2 : Cert := .s 0 0x1002559881 0x27e000e3400 0xac981b2881 [(3,.s 1 0xe9000067018 0x442516889 0x1308371891 [(15,.s 1 0xa704010a008 0x442463091 0x2308369019 [(23,.c 0 0x1400549081 0x21040841008 0x20040128011)]),(23,.c 1 0xe8000910889 0x1450c20018 0x1010175891),(28,.s 0 0x1002557088 0x25300241801 0x110316819 [(37,.s 0 0x2012445088 0x20200155801 0x2010310819 [(36,.c 0 0x1002150881 0x3000044008 0x2010110801)])]),(37,.s 1 0x6a248114008 0x2064a420891 0x9000175819 [(21,.s 0 0x22442020880 0x28040054009 0xa000270801 [(42,.c 0 0x40002050881 0x2000064008 0x2002230881)]),(43,.c 0 0x2541881 0x2048045008 0x2040120811)]),(38,.s 0 0x405c8245008 0x4000555880 0x188730898 [(39,.c 0 0x4540700880 0x100261018 0xc000161890)])]),(4,.s 0 0x2864a45c081 0x26a48902800 0xa81017c811 [(19,.s 1 0xe801008e011 0x6000186880 0x6118108811 [(16,.s 0 0x20008110081 0x62108880000 0x42110910011 [(38,.c 0 0x40118110080 0x4108080000 0x4000110090)]),(23,.c 0 0x18c881 0x68000884000 0x68010108811)]),(31,.c 1 0x4284000a811 0x4042502080 0x2400014c811),(32,.s 0 0x20d42400880 0x2c04011e001 0x891013c811 [(42,.c 0 0x2514881 0x44100006000 0x40100130811)]),(42,.s 0 0x42002546080 0x208854801 0x42000132811 [(38,.c 0 0x40000550880 0x4008044000 0x4000530890)])]),(14,.s 0 0x4427c4881 0x46b008c4400 0x42990b20881 [(36,.c 0 0x1442140881 0x439008c4000 0x42990920881)]),(21,.s 0 0x40012058881 0x26c000e2400 0x2c022b2881 [(30,.s 0 0x2840022080 0xc040058401 0xa80027a001 [(11,.c 0 0x240881 0x6040042400 0xa040202801)]),(39,.c 0 0x4022c0881 0x68000e2400 0xa800222801)]),(23,.s 0 0x440599881 0x210408e1400 0x29010178c01 [(35,.c 0 0x1040559001 0x21800841480 0x8810918081),(42,.c 0 0x40000590881 0x10004e1400 0x1000971881)]),(30,.s 0 0x1840063080 0x5000159c01 0x888013a881 [(32,.s 0 0x940023080 0x4100118c01 0x880013b881 [(36,.c 0 0x9000118081 0x1940002800 0x8900138801)]),(37,.s 0 0x2840101880 0x8040059401 0xa880178801 [(36,.c 0 0x1000158881 0x3840060000 0xa880138801)])]),(32,.s 0 0x502518881 0x249000a3400 0x88101bb801 [(36,.s 0 0x1d02000880 0x900019a001 0x8910138801 [(42,.c 0 0x1002110881 0x41100082000 0x40100130801)]),(42,.c 1 0x44000110c01 0x40024a3480 0x1001b3801)]),(42,.s 1 0x46200110c01 0x42024e3480 0x81f3801 [(36,.c 0 0x41000150881 0x30020e2000 0x2088132881)])]
private def r29_3 : Cert := .s 0 0x13c200e1300 0xd02285f005 0x1ac8a2bc205 [(4,.s 0 0x1252a500900 0x1c12885e005 0xa01017c915 [(19,.s 0 0x18128118105 0x16128886800 0xe010918815 [(31,.c 0 0x100a0000105 0x1602018e800 0x6080108815)]),(31,.c 1 0x16800102105 0x2240a910 0x4020144815),(33,.c 0 0x823005c005 0x12a00102900 0x1a80017c815),(35,.s 0 0x1292a508000 0x18128856105 0xa810154015 [(38,.c 0 0x812055c104 0x14928040000 0x1881851c014)])]),(11,.s 0 0x3522c41900 0x10201c7205 0xa198900b05 [(21,.s 0 0x120300c4a00 0x80020c6105 0x1a002200a05 [(34,.s 0 0x12420000a00 0x18020046105 0xa000244a05 [(38,.c 1 0x1c400000204 0x4020200900 0x400244b04)]),(38,.c 1 0x1c000000204 0x4030200900 0x2c4b04)]),(33,.c 0 0x230045005 0x12200102b00 0x1a000145a05),(38,.s 0 0x105004c5a00 0x40001c5104 0x1c198100a04 [(29,.c 0 0x420401304 0x4020185800 0xc480500a04)]),(40,.c 0 0x104025c1801 0x10008c3104 0x11090100805)]),(20,.s 0 0x13c200e1300 0x522295d005 0x1ac981bc205 [(13,.s 0 0x1422148005 0x118200e2300 0x188981a8205 [(32,.s 0 0x502108005 0x9000a2100 0x88101a8005 [(36,.s 0 0x9402108005 0x1900002100 0x8910128005 [(19,.c 0 0x100108105 0x1100082000 0x9010108005)])]),(33,.c 0 0x8230048005 0x10a00102300 0x18800168205)]),(32,.s 0 0x10011c105 0x4d020a1000 0x8c101bd005 [(36,.s 0 0x9000118105 0x1902084000 0x8910138005 [(34,.c 0 0x50011c005 0x1100000100 0x900011c005)])])]),(22,.s 0 0x12928428200 0x10128857105 0xa890075205 [(38,.s 0 0x802045d104 0x14920041200 0x1899043c204 [(27,.c 0 0x459104 0x4800061200 0x808438204)])]),(28,.s 1 0x97800882300 0x12817105 0x12b02295205 [(18,.s 1 0x96800842100 0x12817101 0x85202255001 [(9,.c 1 0x84a12800201 0x4202856100 0x1010257201)])]),(32,.c 1 0x8d000016105 0xc020ab100 0x8d000b5005),(33,.s 0 0x12a20020200 0x200057105 0x1a800075205 [(15,.c 1 0x12a00008205 0x200022100 0x2006b205)])]
private def r29_4 : Cert := .s 1 0x1a80201c405 0x404500e3400 0x810a2ff005 [(11,.s 0 0x10442784801 0x500000c7404 0x48098343805 [(23,.c 0 0x484501c5005 0x100004c5c00 0x18000d00805),(32,.c 0 0x542485801 0x40000187404 0x48110102805),(37,.c 0 0x484520c5005 0x20005c5c00 0xa08a700805)]),(20,.s 1 0x4a80011c405 0x4420e3400 0x181081ff005 [(23,.c 0 0x484501dd005 0x108000e5400 0x18800938005),(28,.c 1 0x12802097005 0x10186400 0x102151405)]),(22,.s 0 0x1010845d005 0x52908802400 0x42890877005 [(39,.s 0 0x2900462000 0x100041405 0xa800023005 [(23,.c 0 0x8000441005 0x800841400 0x8800820005)])]),(23,.c 0 0x480500dd005 0x10c400a1400 0x18c00874005)]
private def r29_5 : Cert := .s 0 0x12c425c1008 0x42008e1a41 0x1a898120a49 [(2,.s 0 0x52c50181800 0xc28a881005 0x1a888120845 [(15,.s 0 0x4042589005 0x32c480a1040 0x16c80920005 [(33,.c 0 0x200009005 0x12a00100040 0x12800121005)]),(22,.s 1 0x4e818800005 0x34000c20840 0x38018021845 [(43,.c 0 0x10401005 0x12008021840 0x12010820805)]),(41,.c 0 0x402181005 0x22800881800 0x2890920805)]),(15,.s 1 0xa6208908008 0x1064ac20241 0x120001e9249 [(35,.c 0 0x42449041 0x36a40101200 0x12888940241)]),(41,.c 0 0x20412461001 0x228001c0a08 0x2890921a01),(42,.s 0 0x500000e1a41 0x62029c1008 0x12088120a49 [(22,.c 1 0x16008820a49 0x40008c00008 0x50000061a41)])]
private def r29_6 : Cert := .s 1 0xb5808900a48 0x4845885c009 0x18a0075ca41 [(4,.s 0 0x2044244c811 0x36a00944008 0x1a898108819 [(16,.s 0 0x60458050001 0x36a0a900008 0x12800150019 [(22,.c 2 0x18810018 0x4008c40009 0x34010040011)]),(42,.s 0 0x40000044811 0x16202944008 0x12088100819 [(22,.c 0 0x50000440011 0x16008404808 0x6080840811)])]),(25,.c 0 0x73810148a00 0x29002054048 0x1a888310a08),(37,.s 0 0x43e50700008 0x2120865c041 0xa880158009 [(11,.c 0 0x69650040041 0x23208504808 0xa080740841)])]
private def r29_7 : Cert := .c 1 0xac00209c045 0x52c520a4a40 0x1a800238a05
private def r29_8 : Cert := .s 0 0x69090018004 0x33802104a40 0x1a880130a14 [(27,.c 0 0x41002018004 0x3808100a00 0x2802130a14)]
private def r29_9 : Cert := .c 1 0x1280018c245 0x40040084850 0x21000108a15
private def r29_10 : Cert := .c 0 0x49450118005 0x138000a4a40 0x1a808938a05
private def r29_11 : Cert := .c 0 0x20410118005 0x22800080a00 0x2800138a15
private def orbs_29 : List (Nat × Nat × Cert) := [(1,0x4000002,r29_0),(5,0x1000020,r29_1),(7,0x80,r29_2),(8,0x20000100,r29_3),(10,0x100000400,r29_4),(12,0x3000,r29_5),(18,0x40008,r29_6),(21,0x4000200000,r29_7),(25,0x2400000,r29_8),(31,0x80080000000,r29_9),(36,0x1000800000,r29_10),(41,0x20008000000,r29_11)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_29 : checkModesOk l4_29 cands_29 modes_29 badCols_29 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_29 : checkVmCompatOk cands_29 0x3 0x7fc 0x1f800 0x7fffe0000 0x8000e080c 0x1000701030 0x6003802001 0x7807c00c1c2 0x4100000 0xbf388a17650 0xc8c90038800 0x12121040284 0xe5e4248052b compat_29 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_29 : checkCandsComplete l4_29 cands_29 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_29 : checkAutsOk l4_29 cands_29 auts_29 orbs_29 = true := by decide
private lemma nodup_29 : cands_29.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_29 : chkMode_29 0 (((1 <<< cands_29.length) - 1) - (((1 <<< cands_29.length) - 1) &&& foldOrbs orbs_29 0)) 0x4865059c005 0x12b08c80a08 0x1a90013ca55 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_0 : checkCertG chkMode_29 compat_29 0x2 0x9ffbffffefc 6 r29_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_1 : checkCertG chkMode_29 compat_29 0x20 0xfeffbbffac5 6 r29_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_2 : checkCertG chkMode_29 compat_29 0x80 0xeffdafffc19 6 r29_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_3 : checkCertG chkMode_29 compat_29 0x100 0x9ffbafffa15 6 r29_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_4 : checkCertG chkMode_29 compat_29 0x400 0x5addafff805 6 r29_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_5 : checkCertG chkMode_29 compat_29 0x1000 0xfeedade8a4d 6 r29_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_6 : checkCertG chkMode_29 compat_29 0x40000 0xffedaf1ca59 6 r29_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_7 : checkCertG chkMode_29 compat_29 0x200000 0xfec520bca45 6 r29_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_8 : checkCertG chkMode_29 compat_29 0x2000000 0xfb89813ca54 6 r29_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_9 : checkCertG chkMode_29 compat_29 0x80000000 0x7384018ca55 6 r29_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_10 : checkCertG chkMode_29 compat_29 0x1000000000 0x5ac589bca45 6 r29_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_29_11 : checkCertG chkMode_29 compat_29 0x20000000000 0x2c101b8a15 6 r29_11 = true := by decide
private lemma orbs_ok_29 : checkOrbsG chkMode_29 compat_29 ((1 <<< cands_29.length) - 1) orbs_29 = true := by
  change checkOrbsG chkMode_29 compat_29 0xfffffffffff [(1,0x4000002,r29_0),(5,0x1000020,r29_1),(7,0x80,r29_2),(8,0x20000100,r29_3),(10,0x100000400,r29_4),(12,0x3000,r29_5),(18,0x40008,r29_6),(21,0x4000200000,r29_7),(25,0x2400000,r29_8),(31,0x80080000000,r29_9),(36,0x1000800000,r29_10),(41,0x20008000000,r29_11)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0xfffffffffff - 0x2) &&& compat_29 1) = 0x9ffbffffefc by decide, orb_ok_29_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x4000002)) = 0xffffbfffffd by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffbfffffd &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0xffffbfffffd - 0x20) &&& compat_29 5) = 0xfeffbbffac5 by decide, orb_ok_29_1, Bool.true_and]
  rw [show (0xffffbfffffd - (0xffffbfffffd &&& 0x1000020)) = 0xffffaffffdd by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffaffffdd &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0xffffaffffdd - 0x80) &&& compat_29 7) = 0xeffdafffc19 by decide, orb_ok_29_2, Bool.true_and]
  rw [show (0xffffaffffdd - (0xffffaffffdd &&& 0x80)) = 0xffffaffff5d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffaffff5d &&& (1 <<< 8)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 8) = 0x100 by decide, show ((0xffffaffff5d - 0x100) &&& compat_29 8) = 0x9ffbafffa15 by decide, orb_ok_29_3, Bool.true_and]
  rw [show (0xffffaffff5d - (0xffffaffff5d &&& 0x20000100)) = 0xfffdafffe5d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffdafffe5d &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0xfffdafffe5d - 0x400) &&& compat_29 10) = 0x5addafff805 by decide, orb_ok_29_4, Bool.true_and]
  rw [show (0xfffdafffe5d - (0xfffdafffe5d &&& 0x100000400)) = 0xffedafffa5d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffedafffa5d &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0xffedafffa5d - 0x1000) &&& compat_29 12) = 0xfeedade8a4d by decide, orb_ok_29_5, Bool.true_and]
  rw [show (0xffedafffa5d - (0xffedafffa5d &&& 0x3000)) = 0xffedaffca5d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffedaffca5d &&& (1 <<< 18)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 18) = 0x40000 by decide, show ((0xffedaffca5d - 0x40000) &&& compat_29 18) = 0xffedaf1ca59 by decide, orb_ok_29_6, Bool.true_and]
  rw [show (0xffedaffca5d - (0xffedaffca5d &&& 0x40008)) = 0xffedafbca55 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffedafbca55 &&& (1 <<< 21)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 21) = 0x200000 by decide, show ((0xffedafbca55 - 0x200000) &&& compat_29 21) = 0xfec520bca45 by decide, orb_ok_29_7, Bool.true_and]
  rw [show (0xffedafbca55 - (0xffedafbca55 &&& 0x4000200000)) = 0xfbedadbca55 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfbedadbca55 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0xfbedadbca55 - 0x2000000) &&& compat_29 25) = 0xfb89813ca54 by decide, orb_ok_29_8, Bool.true_and]
  rw [show (0xfbedadbca55 - (0xfbedadbca55 &&& 0x2400000)) = 0xfbed89bca55 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfbed89bca55 &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0xfbed89bca55 - 0x80000000) &&& compat_29 31) = 0x7384018ca55 by decide, orb_ok_29_9, Bool.true_and]
  rw [show (0xfbed89bca55 - (0xfbed89bca55 &&& 0x80080000000)) = 0x7be589bca55 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7be589bca55 &&& (1 <<< 36)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 36) = 0x1000000000 by decide, show ((0x7be589bca55 - 0x1000000000) &&& compat_29 36) = 0x5ac589bca45 by decide, orb_ok_29_10, Bool.true_and]
  rw [show (0x7be589bca55 - (0x7be589bca55 &&& 0x1000800000)) = 0x7ae581bca55 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ae581bca55 &&& (1 <<< 41)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 41) = 0x20000000000 by decide, show ((0x7ae581bca55 - 0x20000000000) &&& compat_29 41) = 0x2c101b8a15 by decide, orb_ok_29_11, Bool.true_and]
  rw [show (0x7ae581bca55 - (0x7ae581bca55 &&& 0x20008000000)) = 0x5ae501bca55 by decide]
  rfl
private lemma no_targets_29 : noTargetsOrbs orbs_29 = true := by decide
private lemma close_cls_29 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 29)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_29 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_29 vm_ok_29 comp_ok_29 auts_ok_29 nodup_29 root_col_29 orbs_ok_29 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_29 Pt]; decide)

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
    (hW1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 4) :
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
  have hW1' : (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 4 := by
    rw [hW_map 1]; exact hW1
  have hmem := nk6_cid_mem_H2 hcid hL4_tgt hW0' hW1'
  simp only [nk6H2Cids, List.mem_cons, List.not_mem_nil, or_false] at hmem

  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_cls_9 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_10 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_11 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_12 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_13 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_14 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_15 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_16 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_29 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7

end E19NonK6_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro L _L3 _hsize hlin _hcov _hMcore _hlo hL3_le13 _hLlo _hLhi _hsupp hb4 hn4 hno3 _hWne2 hno7 hdisj hW0 hW1
  exact False.elim (E19NonK6_H2.solve_main hlin hL3_le13 hb4 hn4 hno3 hno7 hdisj hW0 hW1)
