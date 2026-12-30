import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1` (L_4 != K_6, |W_0| = 1, 6 isomorphism classes).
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

namespace E19NonK6_H1
open Finset E19CertV2 E19K6Bridge E19RootBridge E19NonK6
open scoped Classical

-- Class 21 (ncands=38, norbs=2, nauts=48)
private def l4_21 : List Nat := [0xf,0xf0,0x311,0xc22,0x544,0xa88]
private def cands_21 : List Nat := [0x1021,0x841,0x1041,0x481,0x1081,0x1401,0x1801,0x1012,0x242,0x1042,0x182,0x1082,0x1102,0x1202,0x814,0x1014,0x224,0x1024,0x1084,0x1204,0x1804,0x418,0x1018,0x128,0x1028,0x1048,0x1108,0x1408,0x1410,0x1810,0x1120,0x1220,0x1240,0x1840,0x1180,0x1480,0x1900,0x1600]
private def compat_21 (i : Nat) : Nat := (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3f3efdff8a else 0x3dffffffb9) else (if i < 3 then 0x3cfdfffd88 else 0x37ffffffc7)) else (if i < 6 then (if i < 5 then 0x33fffbf782 else 0x17e7ffff82) else (if i < 7 then 0x2ddfefff88 else (if i < 8 then 0x3fcfbf457f else 0x3effffdcff)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3cfdffc47b else 0x3bffffe3ff) else (if i < 12 then 0x33fffbc16f else (if i < 13 then 0x2bbbffc17f else 0x1e7ff7c47f))) else (if i < 16 then (if i < 15 then 0x3fdfef3fff else 0x3fcfa13f7f) else (if i < 17 then 0x3f7ff4ffff else (if i < 18 then 0x3f3ee07ffe else 0x33ffe177ef))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x1e7fe05fff else 0x2ddfe13fbf) else (if i < 22 then 0x3fe79fffff else 0x3fc09f7f7f)) else (if i < 25 then (if i < 24 then 0x3fba7fffff else 0x3f303dfffe) else (if i < 26 then 0x3cf0bffdfb else (if i < 27 then 0x2bb03fefff else 0x17e09fffdf)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x17c79f7f5f else 0x2dcfaf3f3f) else (if i < 31 then 0x2b3a7deffe else (if i < 32 then 0x1e3ef4dffe else 0x1c7df7dcfb))) else (if i < 35 then (if i < 34 then 0x2cddeffdb9 else 0x23bbfbe3ef) else (if i < 36 then 0x13e7fbf7c7 else (if i < 37 then 0x299befefbf else 0x1667f7dfdf))))))
private def modes_21 : List (List Nat) := [[0,0,1,1,2,3],[0,0,2,3,1,1],[2,3,0,0,1,1],[0,0,1,2,3,4],[1,2,0,0,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_21 : List (List Nat) := [[0xfffffffff,0x3ffdfbffff,0x3f5ebfd72e,0x3faffd6d5a,0x0,0x0,0x0],[0xfffffffff,0x3fffffff7e,0x35f4e9f5ff,0x3af9b37feb,0x0,0x0,0x0],[0x3ffdfbffff,0x3fffffff7e,0xfffffff,0xff3e7cf9f,0x0,0x0,0x0],[0xfffffffff,0x35f4e9f5ff,0x3af9b37feb,0x3f5ebfd72e,0x3faffd6d5a,0x0,0x0],[0x3ffdfbffff,0xfffffff,0xff3e7cf9f,0x3f5ebfd72e,0x3faffd6d5a,0x0,0x0],[0x3fffffff7e,0xfffffff,0xff3e7cf9f,0x35f4e9f5ff,0x3af9b37feb,0x0,0x0],[0xfffffff,0xff3e7cf9f,0x35f4e9f5ff,0x3af9b37feb,0x3f5ebfd72e,0x3faffd6d5a,0x0]]
private def auts_21 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,7,6,9,8,11,10,12],[1,0,2,3,5,4,6,7,10,11,8,9,12],[1,0,3,2,5,4,7,6,11,10,9,8,12],[2,3,0,1,6,7,4,5,8,10,9,11,12],[2,3,1,0,6,7,5,4,10,8,11,9,12],[3,2,0,1,7,6,4,5,9,11,8,10,12],[3,2,1,0,7,6,5,4,11,9,10,8,12],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,5,7,6,0,1,3,2,9,8,11,10,12],[5,4,6,7,1,0,2,3,10,11,8,9,12],[5,4,7,6,1,0,3,2,11,10,9,8,12],[6,7,4,5,2,3,0,1,8,10,9,11,12],[6,7,5,4,2,3,1,0,10,8,11,9,12],[7,6,4,5,3,2,0,1,9,11,8,10,12],[7,6,5,4,3,2,1,0,11,9,10,8,12],[0,4,8,9,1,5,10,11,2,3,6,7,12],[0,4,9,8,1,5,11,10,3,2,7,6,12],[4,0,8,9,5,1,10,11,6,7,2,3,12],[4,0,9,8,5,1,11,10,7,6,3,2,12],[8,9,0,4,10,11,1,5,2,6,3,7,12],[8,9,4,0,10,11,5,1,6,2,7,3,12],[9,8,0,4,11,10,1,5,3,7,2,6,12],[9,8,4,0,11,10,5,1,7,3,6,2,12],[1,5,10,11,0,4,8,9,2,3,6,7,12],[1,5,11,10,0,4,9,8,3,2,7,6,12],[5,1,10,11,4,0,8,9,6,7,2,3,12],[5,1,11,10,4,0,9,8,7,6,3,2,12],[10,11,1,5,8,9,0,4,2,6,3,7,12],[10,11,5,1,8,9,4,0,6,2,7,3,12],[11,10,1,5,9,8,0,4,3,7,2,6,12],[11,10,5,1,9,8,4,0,7,3,6,2,12],[2,6,8,10,3,7,9,11,0,1,4,5,12],[2,6,10,8,3,7,11,9,1,0,5,4,12],[6,2,8,10,7,3,9,11,4,5,0,1,12],[6,2,10,8,7,3,11,9,5,4,1,0,12],[8,10,2,6,9,11,3,7,0,4,1,5,12],[8,10,6,2,9,11,7,3,4,0,5,1,12],[10,8,2,6,11,9,3,7,1,5,0,4,12],[10,8,6,2,11,9,7,3,5,1,4,0,12],[3,7,9,11,2,6,8,10,0,1,4,5,12],[3,7,11,9,2,6,10,8,1,0,5,4,12],[7,3,9,11,6,2,8,10,4,5,0,1,12],[7,3,11,9,6,2,10,8,5,4,1,0,12],[9,11,3,7,8,10,2,6,0,4,1,5,12],[9,11,7,3,8,10,6,2,4,0,5,1,12],[11,9,3,7,10,8,2,6,1,5,0,4,12],[11,9,7,3,10,8,6,2,5,1,4,0,12]]
private def chkMode_21 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x7f 0x3f80 0x1fc000 0xfe00000 0x3060c080 0xc1830001 0x302000306 0xc00040c18 0x1444801400 0x2180092100 0x2818200028 0x1220104042 0x3fff5ebaf5 badCols_21 m U b0 b1 b2
private def r21_0 : Cert := .s 0 0x402221c02 0x28384200a0 0x2d18a07f2a [(2,.s 3 0x20826988 0x41c602c80 0x38e0450c [(12,.c 3 0x820c24108 0x38600004 0x818a05108),(35,.c 3 0x820806180 0x4622480 0x20a24504),(37,.c 0 0x400220c00 0x20c24084 0x1404a04d0c)]),(4,.s 0 0x2102807280 0x18401390 0x2118e26502 [(26,.s 3 0x200220412 0x104006310 0x310206782 [(29,.c 0 0x100222300 0x20020410 0x124202702)]),(29,.c 3 0x2a220402 0x120802110 0x100a23702),(33,.s 0 0x24110 0x18622480 0x218e04510 [(12,.c 0 0x200820000 0x25010 0x218e05100)])]),(6,.s 5 0x2910826308 0x400221c40 0x506e07f08 [(27,.s 0 0x100822308 0x400021840 0x508807f08 [(7,.c 1 0x4000004c0 0x408020000 0x108804548)])]),(26,.s 2 0x104006388 0x2a34000020 0x291022672a [(11,.s 0 0x10220022 0x230000820 0x22422410a [(32,.c 3 0x20220802 0x124004008 0x11020482a)])]),(33,.s 3 0xa008069a8 0x418602c80 0x818e24528 [(12,.c 2 0x18601000 0x2a00805020 0x2818e24128)])]
private def r21_1 : Cert := .s 0 0x2210403 0x1000000081 0x1000a1450a [(18,.s 0 0x250482 0x2000081 0x2a1450a [(36,.s 0 0x2040088 0x210483 0x2002a1440a [(8,.s 0 0x50482 0x804089 0x1000a1450a [(25,.s 0 0x2002004080 0x210483 0x2000a54502 [(3,.s 0 0x2044480 0x210083 0x100221450a [(23,.c 0 0x2040000 0x2000000000 0x2002800108)])])])])])]
private def orbs_21 : List (Nat × Nat × Cert) := [(17,0xffd5aba74,r21_0),(37,0x3002040081,r21_1)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_21 : checkModesOk l4_21 cands_21 modes_21 badCols_21 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_21 : checkVmCompatOk cands_21 0x7f 0x3f80 0x1fc000 0xfe00000 0x3060c080 0xc1830001 0x302000306 0xc00040c18 0x1444801400 0x2180092100 0x2818200028 0x1220104042 0x3fff5ebaf5 compat_21 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_21 : checkCandsComplete l4_21 cands_21 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_21 : checkAutsOk l4_21 cands_21 auts_21 orbs_21 = true := by decide
private lemma nodup_21 : cands_21.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_21 : chkMode_21 1 (((1 <<< cands_21.length) - 1) - (((1 <<< cands_21.length) - 1) &&& foldOrbs orbs_21 0)) 0x8008cc139 0xb0cba80 0xa00a17ffe = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_21_0 : checkCertG chkMode_21 compat_21 0x20000 0x3f3ee07ffe 6 r21_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_21_1 : checkCertG chkMode_21 compat_21 0x2000000000 0x1002a5458b 6 r21_1 = true := by decide
private lemma orbs_ok_21 : checkOrbsG chkMode_21 compat_21 ((1 <<< cands_21.length) - 1) orbs_21 = true := by
  change checkOrbsG chkMode_21 compat_21 0x3fffffffff [(17,0xffd5aba74,r21_0),(37,0x3002040081,r21_1)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffff &&& (1 <<< 17)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 17) = 0x20000 by decide, show ((0x3fffffffff - 0x20000) &&& compat_21 17) = 0x3f3ee07ffe by decide, orb_ok_21_0, Bool.true_and]
  rw [show (0x3fffffffff - (0x3fffffffff &&& 0xffd5aba74)) = 0x3002a5458b by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3002a5458b &&& (1 <<< 37)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 37) = 0x2000000000 by decide, show ((0x3002a5458b - 0x2000000000) &&& compat_21 37) = 0x1002a5458b by decide, orb_ok_21_1, Bool.true_and]
  rw [show (0x3002a5458b - (0x3002a5458b &&& 0x3002040081)) = 0xa1450a by decide]
  rfl
private lemma no_targets_21 : noTargetsOrbs orbs_21 = true := by decide
private lemma close_cls_21 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 21)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_21 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_21 vm_ok_21 comp_ok_21 auts_ok_21 nodup_21 root_col_21 orbs_ok_21 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_21 Pt]; decide)

-- Class 22 (ncands=43, norbs=4, nauts=12)
private def l4_22 : List Nat := [0xf,0xf0,0x701,0x912,0xa24,0xc48]
private def cands_22 : List Nat := [0x1011,0x1021,0x1041,0x881,0x1081,0x1801,0x422,0x1022,0x242,0x1042,0x282,0x482,0x1082,0x1202,0x1402,0x414,0x1014,0x144,0x1044,0x184,0x484,0x1084,0x1104,0x1404,0x218,0x1018,0x128,0x1028,0x188,0x288,0x1088,0x1108,0x1208,0x1210,0x1410,0x1120,0x1420,0x1140,0x1240,0x1180,0x1280,0x1480,0x1880]
private def compat_22 (i : Nat) : Nat := (if i < 21 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 0x7f9fdfeffc8 else 0x7e7f7ffff48) else (if i < 3 then 0x79ffffbfdc8 else (if i < 4 then 0x3ffffffffc7 else 0x7fbfdfefc0))) else (if i < 7 then (if i < 6 then 0x3ffffffffc0 else 0x7efffffb73f) else (if i < 8 then 0x7e7f7ff8d3d else (if i < 9 then 0x7bfffffd8ff else 0x79ffffb8c7b)))) else (if i < 15 then (if i < 12 then (if i < 11 then 0x6ffdfffc2ff else 0x5ffffefa3bf) else (if i < 13 then 0x7fbfdf816f else (if i < 14 then 0x6bcffff887f else 0x5ebff7f853f))) else (if i < 18 then (if i < 16 then 0x7fbff6e7fff else (if i < 17 then 0x7f9fd1a7ffe else 0x7dfffb1ffff)) else (if i < 19 then 0x79fff18fdfb else (if i < 20 then 0x77fef85ffff else 0x5ffff4777ff))))) else (if i < 32 then (if i < 26 then (if i < 23 then (if i < 22 then 0x7fbf02efef else 0x7577f10ffff) else (if i < 24 then 0x5ebff0a3fff else (if i < 25 then 0x7fcdcffffff else 0x7f834fefffe))) else (if i < 29 then (if i < 27 then 0x7f763ffffff else (if i < 28 then 0x7e631ffff7d else 0x77f0bf7ffff)) else (if i < 30 then 0x6fe8efffbff else (if i < 31 then 0x7e05dfefef else 0x75621bfffff)))) else (if i < 37 then (if i < 34 then (if i < 33 then 0x6bc14ffdfff else 0x6b8fcfedffe) else (if i < 35 then 0x5e9fd7e3ffe else (if i < 36 then 0x74773bfff7d else 0x5e3f77fbf3d))) else (if i < 40 then (if i < 38 then 0x7177fb9fdfb else (if i < 39 then 0x69cfffbdcfb else 0x572f97efef)) else (if i < 41 then 0x3c9fdfcbef else (if i < 42 then 0x6bbf4fa7ef else 0x7fbfdfefc7))))))
private def modes_22 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[0,1,2,3,4,5]]
private def badCols_22 : List (List Nat) := [[0x7ffffffffff,0x3ffb5daed7f,0x4ae974bffe9,0x55b2dffa5ea,0x675ff96cb6c,0x0,0x0],[0x7ffffffffff,0x1ffffffff,0x4ae974bffe9,0x55b2dffa5ea,0x675ff96cb6c,0x0,0x0],[0x1ffffffff,0x7fe7f3f9fdf,0x3ffb5daed7f,0x4ae974bffe9,0x55b2dffa5ea,0x675ff96cb6c,0x0]]
private def auts_22 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,6,5,7,8,10,9,11,12],[0,2,1,3,5,4,6,7,9,8,10,11,12],[0,2,3,1,5,6,4,7,9,10,8,11,12],[0,3,1,2,6,4,5,7,10,8,9,11,12],[0,3,2,1,6,5,4,7,10,9,8,11,12],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,8,10,9,4,6,5,7,1,3,2,11,12],[0,9,8,10,5,4,6,7,2,1,3,11,12],[0,9,10,8,5,6,4,7,2,3,1,11,12],[0,10,8,9,6,4,5,7,3,1,2,11,12],[0,10,9,8,6,5,4,7,3,2,1,11,12]]
private def chkMode_22 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0x7fc0 0xff8000 0x1ff000000 0x603018001 0x180c0000c2 0x6000060304 0x78070381c18 0xa8944a0000 0x14321002500 0x2140090c840 0x40000000028 0x7ffcae572b7 badCols_22 m U b0 b1 b2
private def c22_0 : Cert := .s 0 0x408dc208401 0x51111240c9 0x988d4ac4c8 [(9,.s 0 0x408dc308200 0x21111820248 0x98d128449 [(19,.c 0 0x40141000248 0x2188c808600 0x98d088449),(22,.c 1 0x61011000049 0x15c108201 0x40005508648),(39,.c 0 0x1001020249 0x10c908401 0x9005828448)]),(18,.s 0 0x480d4048008 0x91d91840c0 0x4100508c4c9 [(35,.s 0 0x60050084041 0x20101144008 0x8110c0449 [(15,.c 1 0x60011044048 0x95000c400 0x8010c8449)]),(41,.c 0 0x111040049 0x2009c008401 0x18d0884c8)]),(23,.s 1 0xe8dc000008 0x80d18a00c0 0x80d0a04c9 [(32,.c 1 0x4a810020049 0x114800401 0x400048a04c8),(42,.c 1 0x46011020041 0x89c800401 0x4088d0a04c0)]),(37,.s 0 0x42044208008 0x31091840c0 0x100508c4c9 [(28,.c 1 0x610110040c9 0x2118108401 0x300120c4c8),(41,.c 0 0x220090000c8 0x20104008400 0x2005088449)]),(41,.c 1 0x20011420049 0x499c008401 0x88d4a84c8)]
private def c22_1 : Cert := .s 0 0x42051660801 0x18bc808109 0x288d4ea988 [(9,.s 0 0x111020a01 0x18bc808009 0x898d6a8808 [(30,.c 0 0x4808a09 0x10410a0801 0x1805ca8008),(40,.c 1 0x1089c008208 0x1011c20a00 0x88d4a8809),(42,.s 1 0x40111020a00 0x18bc808200 0x98d0a8801 [(22,.c 0 0x40014008a01 0x1129000801 0x1035408200)])]),(32,.s 1 0xa814808901 0x1100020889 0x1014ea8188 [(18,.c 0 0x40004048909 0x1110080881 0x49814088188),(42,.s 0 0x40014808901 0x11000a0881 0x1814ca8180 [(37,.c 0 0x42014808900 0x3100000880 0x1014888181)])]),(38,.s 0 0x41061220881 0x488c008809 0x98ad4a8088 [(23,.s 0 0x405c000801 0x40021820809 0x440150a0088 [(31,.c 0 0x40081020888 0x40a0800800 0x440010a0009),(35,.c 0 0x40041020809 0x4030880801 0x48110a0008),(39,.c 0 0x9020889 0x4024800801 0xc005020008)]),(28,.c 0 0x40001620809 0x5018008801 0x4811428088)]),(39,.c 0 0xc00a989 0x1021860801 0x900502a108),(40,.c 1 0x1089c008109 0x3011c60801 0x288d4e8988)]
private def r22_0 : Cert := .s 0 0x4405420b309 0x11391240c1 0xd0254ae3c8 [(10,c22_0),(11,c22_1),(18,.s 1 0x79011004049 0x8bc148101 0x188d18e1c8 [(12,.s 0 0x1011001049 0x8bc148101 0x188d188148 [(32,.c 0 0x814048109 0x1110180041 0x1804089148)]),(30,.c 0 0x1001044049 0x844108101 0x180518e1c8),(32,.s 0 0x40014048109 0x11101840c1 0x4980408c1c8 [(41,.c 0 0x110040049 0x20814008101 0x9040881c8)])]),(23,.s 0 0xa0f10212c0 0x1c1d4800108 0x20258a0149 [(13,.s 0 0x408dc000009 0x2031820041 0x288d0a2048 [(39,.c 0 0x8009020048 0x8024800001 0x5022049)]),(27,.s 0 0x2019020049 0x4030880301 0x1e0010a1348 [(42,.c 0 0x42009020240 0x6030800300 0x440110a0141)]),(35,.s 0 0x401510a1041 0x4030800309 0x49010a0348 [(40,.c 0 0x810000309 0x118a0041 0x108010a0148)]),(42,.s 0 0x46094000300 0x20a18200c0 0x40150a03c1 [(32,.c 0 0x42100020240 0x2014800301 0x1140a01c1)])]),(31,.s 0 0x410812250c8 0x140a010a300 0x50011ae3c9 [(41,.c 0 0x408000a388 0x200a1020040 0x40210aa149)]),(35,.s 0 0x40051225049 0x14130182301 0x48011a6348 [(15,.s 0 0x4405020b309 0x101310a4041 0x48010ae348 [(41,.c 1 0x20801020048 0x2413000a300 0x40110aa349)]),(41,.c 1 0x20011020049 0x4130082301 0x48010a2348)]),(37,.s 0 0x430412050c8 0x211c10a100 0x101508e1c9 [(29,.s 0 0x430202050c0 0x200c10a108 0x102408e1c9 [(41,.c 0 0x220080000c8 0x2002400a100 0x200408a149)]),(40,.c 1 0x3011004049 0x1001c108101 0x100d18c1c8),(41,.c 0 0x220090000c8 0x2011400a100 0x201508a149)]),(40,.c 0 0x10110242c9 0x1001c108101 0x100d5ac148),(41,.c 0 0x200094200c8 0x2413400a300 0x40154aa349)]
private def c22_2 : Cert := .s 0 0x200090a58e0 0x34164107b00 0x40051b2760 [(28,.s 1 0x22801025860 0x24118107b00 0x4011032760 [(7,.c 1 0x32010000920 0x6101120880 0x110305a0),(36,.c 0 0x2001030a20 0x7110100300 0x11011023d20),(40,.c 1 0x2811024a60 0x10018104300 0x9130960)]),(31,.s 0 0xa1030860 0x25080180b00 0x140211a3760 [(7,.c 0 0xa10208a0 0x34080180900 0x40211b0520),(14,.c 0 0x80090120 0x40a1124000 0x100210a4520)]),(35,.c 0 0x200010b5860 0x34160107b00 0x48011a2760),(36,.s 1 0x30010a0820 0x16164102b00 0x40051b2720 [(12,.c 1 0x6004101120 0x11210a1000 0x10051b0120),(39,.c 1 0x9001020820 0xc124102300 0x4005132f20)]),(37,.s 0 0x20004015d20 0x22129105840 0x20250825e0 [(30,.c 0 0x2004110920 0x20410848c0 0x51865e0),(40,.c 0 0x2004010920 0x20091848c0 0x100050841e0)]),(39,.s 0 0x80090208e0 0xc124102300 0x4005132f60 [(14,.c 0 0x800c000120 0xc121124000 0x25034520)])]
private def r22_1 : Cert := .s 1 0x7b0810248c8 0x61dc002b00 0x50150367c8 [(4,.s 0 0x30810b48c0 0x698c100d00 0x180d0a45d0 [(9,.s 0 0x88c100a10 0x11210a0050 0x188d1b0c40 [(28,.c 0 0x1011030240 0x118100a10 0x1909120c40)]),(13,.s 0 0x30a1030840 0x288c100810 0x182d1a2040 [(28,.c 0 0x11030050 0x3818100800 0x2801122850)]),(28,.s 0 0x1818014500 0x6111124840 0x3809020d50 [(7,.c 0 0x2010000980 0x6101120810 0x11030510)]),(29,.s 0 0x288c110900 0x30a00a48c0 0x80c1a41d0 [(38,.c 0 0x1020034050 0x488c100810 0x18ac0a48c0)])]),(5,c22_2),(12,.s 0 0x89c010108 0x51911a0040 0x180d0a1148 [(29,.s 0 0x2000031048 0x18ac101100 0x288c1a0148 [(38,.c 0 0x88c011008 0x5020121040 0x18ac0a0048)]),(37,.c 0 0x3001001048 0x211c110100 0x1015090148)]),(19,.s 1 0x730810848c0 0x61e4002b08 0x50050967c8 [(27,.s 1 0x74000086b00 0x2009004848 0x6001092748 [(29,.s 0 0x60020014840 0x26008004a08 0x6020092248 [(8,.c 0 0x62000004848 0x20028084900 0x2008090148)])]),(35,.c 0 0x60001014848 0x34160086b00 0x44801082748)]),(20,.s 1 0x590f10240c0 0x41dc102308 0x50250367c8 [(35,.c 0 0x40011034248 0x14170106300 0x44801122548),(37,.s 0 0x42054010100 0x31091040c8 0x110150165c8 [(29,.c 0 0x42004010108 0x3028104040 0x410240061c8)])]),(29,.s 1 0x6a0a00248c0 0x708c002b08 0x40240363c8 [(35,.c 0 0x60000034848 0x24020006b00 0x44800022348)]),(35,.c 0 0x60001034848 0x34150006b00 0x44811022748)]
private def r22_2 : Cert := .s 0 0x480f1025040 0x8194100138 0x10025026578 [(22,.c 0 0x40051005078 0x10134106100 0x5502578)]
private def r22_3 : Cert := .c 0 0x480c1021078 0x18184800100 0x5822178
private def orbs_22 : List (Nat × Nat × Cert) := [(0,0x7,r22_0),(16,0x7e0a050280,r22_1),(20,0x30180c00,r22_2),(23,0x180c06000,r22_3)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_22 : checkModesOk l4_22 cands_22 modes_22 badCols_22 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_22 : checkVmCompatOk cands_22 0x3f 0x7fc0 0xff8000 0x1ff000000 0x603018001 0x180c0000c2 0x6000060304 0x78070381c18 0xa8944a0000 0x14321002500 0x2140090c840 0x40000000028 0x7ffcae572b7 compat_22 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_22 : checkCandsComplete l4_22 cands_22 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_22 : checkAutsOk l4_22 cands_22 auts_22 orbs_22 = true := by decide
private lemma nodup_22 : cands_22.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_22 : chkMode_22 0 (((1 <<< cands_22.length) - 1) - (((1 <<< cands_22.length) - 1) &&& foldOrbs orbs_22 0)) 0x60001025af8 0x3016400ed00 0x480056aa578 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_22_0 : checkCertG chkMode_22 compat_22 0x1 0x7f9fdfeffc8 6 r22_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_22_1 : checkCertG chkMode_22 compat_22 0x10000 0x7f9fd1a7ff8 6 r22_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_22_2 : checkCertG chkMode_22 compat_22 0x100000 0x581f5427578 6 r22_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_22_3 : checkCertG chkMode_22 compat_22 0x800000 0x581c5023178 6 r22_3 = true := by decide
private lemma orbs_ok_22 : checkOrbsG chkMode_22 compat_22 ((1 <<< cands_22.length) - 1) orbs_22 = true := by
  change checkOrbsG chkMode_22 compat_22 0x7ffffffffff [(0,0x7,r22_0),(16,0x7e0a050280,r22_1),(20,0x30180c00,r22_2),(23,0x180c06000,r22_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x7ffffffffff - 0x1) &&& compat_22 0) = 0x7f9fdfeffc8 by decide, orb_ok_22_0, Bool.true_and]
  rw [show (0x7ffffffffff - (0x7ffffffffff &&& 0x7)) = 0x7fffffffff8 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffffffff8 &&& (1 <<< 16)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 16) = 0x10000 by decide, show ((0x7fffffffff8 - 0x10000) &&& compat_22 16) = 0x7f9fd1a7ff8 by decide, orb_ok_22_1, Bool.true_and]
  rw [show (0x7fffffffff8 - (0x7fffffffff8 &&& 0x7e0a050280)) = 0x781f5fafd78 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x781f5fafd78 &&& (1 <<< 20)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 20) = 0x100000 by decide, show ((0x781f5fafd78 - 0x100000) &&& compat_22 20) = 0x581f5427578 by decide, orb_ok_22_2, Bool.true_and]
  rw [show (0x781f5fafd78 - (0x781f5fafd78 &&& 0x30180c00)) = 0x781c5e2f178 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x781c5e2f178 &&& (1 <<< 23)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 23) = 0x800000 by decide, show ((0x781c5e2f178 - 0x800000) &&& compat_22 23) = 0x581c5023178 by decide, orb_ok_22_3, Bool.true_and]
  rw [show (0x781c5e2f178 - (0x781c5e2f178 &&& 0x180c06000)) = 0x78045229178 by decide]
  rfl
private lemma no_targets_22 : noTargetsOrbs orbs_22 = true := by decide
private lemma close_cls_22 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 22)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_22 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_22 vm_ok_22 comp_ok_22 auts_ok_22 nodup_22 root_col_22 orbs_ok_22 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_22 Pt]; decide)

-- Class 23 (ncands=44, norbs=9, nauts=4)
private def l4_23 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0xa84]
private def cands_23 : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x1082,0x1202,0x1802,0x414,0x1014,0x124,0x1024,0x1044,0x1104,0x1404,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x488,0x1088,0x908,0x1108,0x608,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0x1240,0x1840,0x1180,0x1480,0x1900,0x1600]
private def compat_23 (i : Nat) : Nat := (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0xf3ffeffdffc else 0xcfff7ffffbc) else (if i < 3 then 0xff7fffdfef3 else (if i < 4 then 0xff3fffbfa13 else 0xfdfffefff4f))) else (if i < 8 then (if i < 6 then 0xfcfffdfee07 else (if i < 7 then 0xcfff7fffe15 else 0x79f7ffffe07)) else (if i < 9 then 0xb75fffffe13 else (if i < 10 then 0xffbfffe79ff else 0xff3fffb09f7)))) else (if i < 16 then (if i < 13 then (if i < 12 then 0xfeffff7a7ff else 0xfcfffdf03df) else (if i < 14 then 0xf3ffeff0bfe else (if i < 15 then 0xaefdfff03ff else 0x5faffff09ff))) else (if i < 19 then (if i < 17 then 0xffabbf8fdff else (if i < 18 then 0xff5ef78fffb else 0xff056d8fbf7)) else (if i < 20 then 0xfefcdc7f7ff else (if i < 21 then 0xfdf3f87ffef else 0xfcc56c3efdf))))) else (if i < 33 then (if i < 27 then (if i < 24 then (if i < 23 then 0xfbf3e2fffff else 0xf7dee3dffff) else (if i < 25 then 0xf3c561bdffe else (if i < 26 then 0xeffc1f7ffff else 0xdfeb1feffff))) else (if i < 30 then (if i < 28 then 0xcfc50dbffbd else (if i < 29 then 0xbfdcd75ffff else 0xaec44d3bfff)) else (if i < 31 then 0x7fe3baeffff else (if i < 32 then 0x79c168bff7f else 0x5f812da7fff)))) else (if i < 38 then (if i < 35 then (if i < 34 then 0xb744659feff else 0x5f2fffa79f7) else (if i < 36 then 0xb71fff9faf3 else (if i < 37 then 0xacfdfd7a7df else 0x78f7fcfef4f))) else (if i < 41 then (if i < 39 then 0x71f7ebfdf7e else (if i < 40 then 0xb35fe7fdefe else 0x8efd5ffbfbd)) else (if i < 42 then 0x4faf3ff7fbd else (if i < 43 then 0xa65cfffbeff else 0x59a3fff7f7f))))))
private def modes_23 : List (List Nat) := [[0,0,2,3,1,1],[0,0,1,2,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_23 : List (List Nat) := [[0x3ffffffffff,0xfffffdbffff,0xd7cf25f4e9f,0xebf54bb9b37,0x0,0x0,0x0],[0x3ffffffffff,0xd7cf25f4e9f,0xebf54bb9b37,0xfd577c9ebfd,0xfeaded2ffd6,0x0,0x0],[0xfffffdbffff,0x3ffffffff,0x3fc0fff3e7f,0xd7cf25f4e9f,0xebf54bb9b37,0x0,0x0],[0x3ffffffff,0x3fc0fff3e7f,0xd7cf25f4e9f,0xebf54bb9b37,0xfd577c9ebfd,0xfeaded2ffd6,0x0]]
private def auts_23 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,5,7,6,9,8,11,10,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,2,1,3,5,4,7,6,11,10,9,8,12]]
private def chkMode_23 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x1fc 0xfe00 0x3ffff0000 0xc0007060c 0x3000381830 0xc001c02001 0x3000e000042 0x51032084800 0x860c0500090 0xa0544018200 0x48a10820104 0xfffa924f5eb badCols_23 m U b0 b1 b2
private def c23_0 : Cert := .s 1 0x22090b08211 0x130ee315800 0x1054095a19 [(17,.s 1 0x2210c121211 0x52042425008 0x51060784211 [(11,.s 0 0x1002a600218 0xa2100428008 0x9206e020a11 [(20,.c 0 0x50022000208 0x2010e108008 0x50020128a01),(31,.c 0 0x82000208 0x30002028018 0x10084020a11)]),(15,.s 1 0x208c328010 0x130c2700008 0x110404a8011 [(29,.c 0 0x2024000000 0x60508008 0x2044520019)]),(31,.c 1 0x20086000211 0x11080025000 0x10020a1219)]),(22,.s 0 0x50020604018 0x330c411008 0x53036095211 [(11,.c 2 0xa2104018801 0x7033a008210 0x1000e410a19),(15,.s 0 0x228600018 0x3004418008 0x323e090011 [(40,.c 1 0x204218011 0x12210600000 0x2014090019)]),(41,.s 0 0x1000615008 0x20220400018 0x1232095211 [(37,.c 1 0x22230000200 0x2002484008 0x232090209)])]),(32,.c 1 0x2112100211 0x13000905800 0x1012881a19),(33,.s 1 0x30200108210 0x1246015808 0x11044195a11 [(37,.c 1 0x22202008200 0x10244014801 0x2046090a09)]),(42,.s 1 0x60088b08210 0xce211808 0x40044191a11 [(37,.c 0 0x2002800208 0x2000e088008 0x2040898a01)])]
private def c23_1 : Cert := .s 1 0xe12868250 0xa44464c05 0x1476288a15 [(12,.s 0 0xc005c0040 0x40230c01250 0x40e36180215 [(16,.c 1 0x882981004 0x402b0500050 0x40a32090015),(17,.s 1 0x144521040 0x4a2021210 0x442580251 [(43,.c 0 0x22180240 0x40026401000 0x400005a0251)]),(30,.c 0 0xc020c0040 0x230801250 0xe72080215),(31,.c 0 0xc80000010 0x94801240 0xc12880255),(32,.c 0 0x800580044 0x100c01040 0x912180215)]),(16,.s 3 0x230414401 0x80002c8c444 0x82082398005 [(4,.s 0 0x10a0604804 0xb2888440 0x101249cc15 [(33,.c 0 0x1000404844 0x202488440 0x100209cc15),(35,.s 0 0x800680040 0x1000c1c840 0x1812094811 [(29,.c 0 0x800400050 0x20c08040 0x820010811),(31,.c 1 0x812808050 0x1880014800 0x101209c811)]),(42,.c 0 0x40080610010 0x82c08440 0x40002098c15)]),(11,.s 1 0x2880f00844 0x422b2300400 0x40a30410805 [(15,.s 1 0x2880b08804 0x20b2700040 0x832010805 [(33,.c 0 0x2000500044 0x202408040 0x2002118805)])]),(35,.s 1 0x2880f00040 0x20b238c000 0x812498001 [(36,.c 1 0x812908040 0x1880500000 0x1012018001)])]),(20,.s 1 0xe00968640 0x1a26064804 0x140410ce05 [(28,.c 0 0xc00140440 0x110400c844 0x1c14104e05),(32,.c 1 0x1800920844 0x802104601 0x1102020a05),(42,.c 0 0x402148600 0x40006800440 0x40404128a05)]),(31,.c 1 0x1804824844 0xc92028610 0x141608ce15),(32,.s 1 0x900820844 0x2812424610 0x2112080a15 [(36,.c 1 0x1800820044 0x812420611 0x1112000215)]),(37,.s 1 0x2044820845 0x24124ac600 0x4760c8a05 [(33,.c 1 0x2244004804 0x2402408640 0x44608ce05),(35,.c 2 0x2012888201 0x86480c800 0x856480a41)]),(42,.s 0 0x80000668400 0x402c00650 0x80446028a15 [(19,.c 1 0x80044060004 0x400c68650 0x80440888615)])]
private def c23_2 : Cert := .s 1 0x21b4c465804 0xe12868680 0x1450c1de05 [(19,.s 1 0x20f0c0e8600 0x10a40464084 0x1044049c605 [(12,.s 1 0xa00871280 0x30b0c460004 0x2010c090285 [(30,.s 1 0x20a40861004 0x10a08060280 0x10048081205 [(34,.c 1 0x240821005 0x10208020080 0x10448080005)]),(34,.c 1 0x1020c021004 0x600c20080 0x10408c80005)]),(23,.s 0 0x400848680 0x3014c014080 0x1044089c605 [(35,.c 1 0x2090c808200 0x10840014080 0x1004089c201)])]),(20,.s 0 0x1002075880 0x2051e808680 0x141093de05 [(29,.s 0 0x20030880 0x424809600 0x400938e85 [(35,.c 1 0x820909200 0x20804100880 0x20024010a01),(41,.c 1 0x20000921c04 0x20100680 0x20020030a05)]),(33,.s 1 0x20604108600 0x1202005884 0x140011de05 [(40,.s 0 0x10000100084 0x600008680 0x10404118e05 [(12,.c 1 0x204101005 0x10200000280 0x10400110205)])]),(35,.c 1 0x20910908280 0x1180e105800 0x1014815a81),(40,.s 0 0x10000140084 0x414809680 0x10410938e05 [(32,.c 0 0x10000100280 0x110801480 0x10010921e05)])]),(21,.s 0 0x10042604084 0x20416808680 0x10450c3ce05 [(35,.c 0 0x10844604800 0x30012c0c080 0x856010a81)]),(29,.s 0 0x20010280 0xc20c09400 0xc44410e85 [(17,.c 1 0x20400429600 0x44021881 0x464400e01),(41,.c 1 0x20840c01c04 0x20001680 0x860410a05)]),(40,.s 1 0xa44869805 0x10a10460280 0x554010a85 [(10,.c 0 0x10000430080 0x10310c00400 0x54830c85)])]
private def c23_3 : Cert := .s 1 0x22080b18030 0x130aa705804 0x1000495835 [(8,.s 1 0x2090308510 0x130aaf05800 0x1010c1dc11 [(19,.c 1 0x32088809010 0x2080484500 0x30008090111),(41,.s 1 0x22090b00110 0x3082705c00 0x21010c15811 [(29,.c 1 0x2000101510 0x20020c01c00 0x22000d10811)])]),(10,.s 1 0x22080b80805 0x120aa700410 0x1102a090835 [(28,.c 1 0x22088300805 0x12090700410 0x1010010c35),(33,.s 0 0x2002010430 0x30202500400 0x32000590835 [(36,.c 0 0x1002400404 0x20202100400 0x21000510015)]),(42,.c 1 0xa2080b80824 0x208a700410 0xa000a090815)]),(28,.s 1 0x22090308030 0x13088705804 0x1010415835 [(35,.s 1 0x20810309030 0x10888504800 0x20098018811 [(36,.c 0 0x888500000 0x21088018000 0x1810510011),(37,.c 1 0x20808008800 0x12018404000 0x2810010801)])]),(33,.s 0 0x13000415020 0x3020050c010 0x23002199035 [(11,.c 0 0x12002010030 0x30202508000 0x22000518835)]),(35,.s 1 0x22880b08010 0x130aa705800 0x1800415811 [(5,.s 1 0x800914820 0x3082a508000 0x2000049c801 [(31,.c 1 0x20080888801 0x10882004000 0x802090821)]),(19,.c 1 0x3200081d010 0x2888401000 0x10800494011)]),(42,.s 1 0xa2000b89804 0x208a700010 0xa000a090815 [(5,.c 0 0xa000a088004 0x8ad00020 0xa0080598805)])]
private def r23_0 : Cert := .s 1 0x1a44465924 0x10e3a868610 0x1450c8de15 [(3,c23_0),(6,c23_1),(7,c23_2),(16,c23_3),(20,.s 0 0xb043a848000 0x1002e100321 0xa141092da05 [(10,.s 1 0xa0014920520 0x1102a100c04 0xa1010820805 [(32,.s 0 0x102000c00 0x11002820520 0x11100920805 [(28,.c 1 0x1000100d24 0x10010100401 0x1110000805)]),(33,.c 0 0x1002000420 0x30202100400 0x31004100825)]),(32,.s 0 0x10800104104 0x11100825020 0x1812921325 [(11,.c 0 0x10802100100 0x10112800220 0x810920b25)]),(33,.s 0 0x11006005804 0x30602008000 0x2140410da05 [(5,.c 0 0x3040010c000 0x10202004220 0x20406108a25)]),(35,.c 1 0x812909201 0x3082c104800 0x2101e000a21)]),(21,.c 0 0x10412604610 0x70844c0c100 0x40c56020f15),(31,.s 1 0x494808730 0x11082025804 0x14108ade15 [(35,.s 1 0x20812808230 0x1884005800 0x1016085a31 [(40,.c 1 0x90809230 0x10884000800 0x814080a31)]),(41,.s 0 0x20080800010 0x1080025924 0x210128a5a15 [(10,.c 1 0x1080020924 0x20092800410 0x210108a0815)])]),(32,.s 0 0x800484d04 0x3100c25420 0x38128a1b35 [(40,.s 0 0x12000c21020 0x10900480904 0x28108a1b35 [(10,.c 1 0x100000d24 0x12010c20410 0x21108a0815)])]),(37,.s 0 0x1203a860000 0x1062a408700 0x2454c28e05 [(14,.s 1 0x220128a0201 0x2844424104 0xc560c0305 [(27,.c 1 0x2848020104 0x2410c24200 0xc50880305),(33,.c 0 0x20400484000 0x2202404200 0x22446080205)]),(19,.s 3 0x50040080101 0x3040cc08600 0xe00ce8601 [(2,.s 0 0x12000c40200 0x10608488400 0x2444888605 [(41,.c 0 0x2000440600 0x20200c80400 0x22040080205)])]),(35,.c 0 0x1086a400800 0x3202e808000 0x2854400a01),(41,.s 0 0x2012440600 0x20200c20500 0x22052820a05 [(29,.c 1 0x22040820904 0x2020420600 0x60000b05)])]),(41,.s 1 0x21a40c65804 0xa12060630 0x1050485a35 [(8,.s 0 0x20000c60410 0x1040405d00 0x210528a5a11 [(29,.c 0 0x20020820800 0x60401500 0x20040c21e11)]),(29,.c 0 0x860400400 0x20020821824 0x20840420e15)]),(43,.s 1 0xa14860730 0x11a2a465804 0x1010c85e15 [(42,.c 0 0xa440610 0x80004c21420 0x8000a8a0a15)])]
private def c23_4 : Cert := .s 0 0x10064054020 0x38329804804 0x2055e098e24 [(13,.s 0 0x1003a840220 0x3042e182000 0xa05d0980a24 [(16,.s 1 0x20280d00804 0x100ba182000 0x20010492824 [(42,.c 0 0xa012000 0x8ad00020 0xa0080592804)]),(22,.s 0 0x10230440200 0xb0504400820 0xa0732082a04 [(27,.c 0 0x410082200 0x40000402020 0x40418480a04)]),(33,.c 0 0x202002200 0x20406082820 0x30640180a04)]),(20,.s 0 0x10032044220 0x1862190c400 0x2051e108e24 [(16,.s 1 0xc201900c04 0xb003a108400 0xa4010018824 [(14,.c 1 0x28209900004 0x4012104000 0x2401a010024)]),(38,.s 0 0x1042014c600 0x14032804020 0x2451e108e04 [(33,.c 2 0x30004004824 0x604108620 0x440210ce04)]),(42,.c 0 0x409148600 0x8000b800020 0xa0506108e04)]),(22,.s 1 0xa830c040804 0x1061a4cc600 0xa0512098e24 [(29,.c 0 0x8020010200 0x424008420 0x28400418e04)]),(31,.c 1 0x28084800804 0x1049208c600 0x20416098e24),(38,.s 0 0x10060054020 0x3053c80c600 0x4450898e24 [(25,.c 1 0x2034004c804 0x4602840600 0x440814e24),(33,.s 0 0x10040014020 0x1060008c600 0x4444098e24 [(41,.c 0 0x4000014600 0x240004420 0x24040090a24)])]),(43,.s 0 0x10032044600 0x18225814020 0x80016090e24 [(27,.c 0 0x8000014600 0x18804420 0x88010890a24)])]
private def c23_5 : Cert := .s 0 0xb003a868000 0x10c2e500420 0xa0d50d38c00 [(13,.s 1 0x80bc4062800 0x30e3a860000 0xa05d0810820 [(20,.s 1 0xa0804920820 0x1083a102000 0xa0510872800 [(33,.c 0 0x30002102000 0x206002020 0x30600110800)]),(22,.s 1 0x20e04462800 0x90a3a060000 0xa0410410820 [(32,.c 0 0x12022020 0x10102002000 0x10810420820)])]),(24,.s 1 0x844110c20 0xb0812128400 0xa0051038800 [(34,.c 0 0x10041100000 0x417000020 0x10452120800)]),(31,.s 0 0x492008400 0x30084820020 0x38412838c00 [(35,.c 0 0x92000020 0x30080818000 0x10816010820)]),(33,.s 0 0x14042010000 0x4406508420 0x10640518c00 [(41,.c 0 0x20002500400 0x242000420 0x24040510820)]),(38,.s 0 0x1086a140400 0x3043e808020 0x24c50938c00 [(32,.c 0 0x10802100400 0x14012820020 0x4910120c00)]),(39,.c 0 0x1042a540400 0x3013a028020 0x8454530c20)]
private def r23_1 : Cert := .s 1 0xa8e118e8000 0x1086e066400 0xa045409e420 [(2,c23_4),(9,.s 1 0x20b1e060220 0x54a41566000 0x50072584220 [(11,.s 0 0xc846042800 0x431b822020 0x58854d20a20 [(29,.s 0 0x24000822800 0x4844502020 0x20860d20a00 [(39,.c 0 0x20020020800 0x8064000020 0x28040520a00)]),(31,.c 0 0x880020800 0x38084802000 0x30812820a20),(41,.c 0 0x4a01460800 0x2c041d02000 0x8a52122a20)]),(23,.s 0 0x50860144000 0x3412e086000 0x44842982220 [(31,.c 0 0x802086000 0x30004806020 0x30882880200)]),(31,.c 2 0x48816080220 0x30084020020 0x300120a6200),(39,.c 0 0x10032060020 0x3016e404000 0x80505a4220)]),(11,c23_5),(20,.s 1 0xa0814928420 0x1c822106400 0xac51287a000 [(24,.c 1 0xa0811128400 0x10806104420 0xa0416038020),(27,.s 0 0x418008400 0x4008832020 0x4cc1013a400 [(14,.c 0 0xc00104000 0x18824020 0xcc10930020)]),(33,.c 1 0x4206102400 0x3040010c400 0x2440601a020)]),(22,.s 1 0x8a0446e400 0xb0e3a0e0000 0xa041049c420 [(32,.c 0 0x10002486400 0x18900404000 0x88120a2420)]),(31,.c 1 0x2809482a000 0x10c82084400 0x20c128b8420),(32,.c 0 0x10802084400 0x1c100006000 0xc8128a2420),(38,.s 1 0x24a108e8000 0x10a6e064400 0x4054094420 [(34,.c 1 0x4210820020 0x1026e024000 0x4454084000)])]
private def r23_2 : Cert := .s 1 0x88bc4062804 0xe10c68250 0x815f0a88a14 [(14,.s 1 0xa291b80240 0x2886704010 0xd160d0250 [(2,.s 1 0xa2c5b04004 0x6092780240 0x45560d4204 [(4,.s 0 0x500650050 0xc213c80240 0x4556094214 [(31,.c 0 0x8080010210 0x492880040 0x8416094214)])]),(17,.s 0 0x40c1700040 0xc487480200 0x4421a4250 [(32,.c 0 0x8000580240 0x6102400040 0xe0021a4210),(37,.c 0 0x2000420040 0x8045404040 0x24460a4200)]),(30,.c 2 0xae13800210 0xc241884000 0x6012080250),(38,.c 0 0x4c023c0000 0x4312800240 0xc14994250)]),(16,.s 1 0x8e281b80804 0x209270a050 0x8501209a814 [(29,.s 0 0x820400804 0x2090a050 0x680051a814 [(39,.c 0 0x2020010010 0x8020000840 0xa000518814)]),(35,.c 1 0x2012b0a050 0x6881780800 0x181209a810)]),(20,.s 1 0xe00968240 0x5a06062804 0x1525108a04 [(28,.s 0 0x441104a200 0x5005002844 0x9c14108a04 [(32,.c 0 0x4010002240 0xc900102000 0x9810100a44)]),(39,.c 0 0x22140240 0x8526008000 0x1500128a44),(42,.c 0 0x400148240 0x80101820840 0x8440692aa04)]),(24,.s 1 0x2844020844 0x2413028210 0x1c56088a14 [(43,.c 0 0x40804000050 0x13080240 0x418160a0a14)]),(25,.s 0 0x3000660044 0x883c0c00840 0x835c2028a14 [(13,.s 0 0x801c2242804 0x402c02240 0x80fc0420a14 [(36,.s 1 0xe00860250 0xac2462004 0x14c0400214 [(32,.c 0 0x802400050 0x1100c00240 0x1802822214)]),(37,.c 1 0xa40c60844 0x2a02062200 0x2540400a04)]),(35,.c 0 0x40c0600840 0x7180c08200 0x3842800a50),(38,.c 0 0x4402a48210 0x4342000040 0x1440828a54)]),(37,.s 1 0xaa44820804 0x24104a8240 0xd740c8a04 [(13,.s 0 0x44442044 0xf00480840 0x2c54882a04 [(17,.c 1 0x2404022200 0x2140420840 0x560080a00),(29,.c 0 0x2020000200 0xc20c00840 0x2c44402a04)])]),(38,.c 1 0xb44860844 0x4e10068210 0x1574288a14)]
private def r23_3 : Cert := .s 0 0xc8c4440100 0xa4389488004 0xaa8448a8194 [(9,.s 0 0x6081c60090 0x341cd404004 0x1a0408a4394 [(33,.c 1 0x30244404004 0x6200000290 0x12040484214),(35,.c 0 0x4881480000 0x341cd404000 0x12840884290),(42,.c 0 0x6081c60090 0x2418d480200 0x820408a0294)]),(14,.s 0 0x6081470090 0x241cd404004 0xa8400b4194 [(23,.s 0 0x40c0054080 0x2618c800090 0x2840894114 [(34,.c 1 0x4c004104 0x6088800090 0x2440884014)]),(33,.c 0 0x6004010090 0x24600080080 0x22444494014),(34,.c 1 0xa044424104 0x6089020090 0x449484014)]),(16,.s 0 0xc881480100 0x34089c08004 0x1a808090194 [(33,.c 0 0x6000410090 0x14200400000 0x32000098094),(43,.c 0 0x50000410010 0x18009c00000 0x40808090114)]),(34,.c 1 0x1824c000104 0x6289c20090 0x124408a0094),(40,.s 0 0x12000c60090 0x10b45400104 0xe8448a0194 [(15,.s 0 0x12000460090 0x18a45c00100 0x28440a8194 [(31,.c 0 0x80828010 0x18084000100 0x108008a8014),(38,.c 0 0x14000060010 0x4a44800100 0x108440a8114)]),(31,.c 0 0x10080820010 0x8084000100 0x108008a0014)])]
private def r23_4 : Cert := .s 0 0x50c1644804 0x6cb81408100 0x4ba42004b94 [(23,.s 0 0x4482240290 0x249c0008184 0x1c42804b14 [(37,.c 0 0x400844200 0x2210200c000 0x2c42800b04),(43,.c 0 0x2a40210 0x41002004100 0x41800804a14)]),(34,.c 0 0x4483600010 0xe281400180 0x3442004894)]
private def r23_5 : Cert := .c 0 0x20420008010 0xe020000380 0x26c40008a94
private def r23_6 : Cert := .s 0 0x8849040900 0x3000900c004 0x1a850004b04 [(34,.c 0 0x2019000000 0x8409000900 0x12450004804)]
private def r23_7 : Cert := .c 0 0x10248290 0x38008000080 0x3005800ca14
private def r23_8 : Cert := .c 0 0x9240290 0x8080 0x80049000a14
private def orbs_23 : List (Nat × Nat × Cert) := [(0,0x3,r23_0),(5,0x1428,r23_1),(6,0x2040,r23_2),(19,0x1b0000,r23_3),(25,0x6c00000,r23_4),(29,0x3a0000000,r23_5),(37,0x3c00000000,r23_6),(39,0x3c000000000,r23_7),(42,0xc0000000000,r23_8)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_23 : checkModesOk l4_23 cands_23 modes_23 badCols_23 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_23 : checkVmCompatOk cands_23 0x3 0x1fc 0xfe00 0x3ffff0000 0xc0007060c 0x3000381830 0xc001c02001 0x3000e000042 0x51032084800 0x860c0500090 0xa0544018200 0x48a10820104 0xfffa924f5eb compat_23 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_23 : checkCandsComplete l4_23 cands_23 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_23 : checkAutsOk l4_23 cands_23 auts_23 orbs_23 = true := by decide
private lemma nodup_23 : cands_23.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_23 : chkMode_23 0 (((1 <<< cands_23.length) - 1) - (((1 <<< cands_23.length) - 1) &&& foldOrbs orbs_23 0)) 0x48c064098c 0x4799808690 0x11c50c3cf1c = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_0 : checkCertG chkMode_23 compat_23 0x1 0xf3ffeffdffc 6 r23_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_1 : checkCertG chkMode_23 compat_23 0x20 0xfcfffdfee04 6 r23_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_2 : checkCertG chkMode_23 compat_23 0x40 0xcfff7ffea14 6 r23_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_3 : checkCertG chkMode_23 compat_23 0x80000 0xfefcdc7c394 6 r23_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_4 : checkCertG chkMode_23 compat_23 0x2000000 0xeffc1e4cb94 6 r23_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_5 : checkCertG chkMode_23 compat_23 0x20000000 0xaec40008b94 6 r23_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_6 : checkCertG chkMode_23 compat_23 0x2000000000 0x78c5904cb04 6 r23_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_7 : checkCertG chkMode_23 compat_23 0x8000000000 0xb005824ca94 6 r23_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_23_8 : checkCertG chkMode_23 compat_23 0x40000000000 0x80049248a94 6 r23_8 = true := by decide
private lemma orbs_ok_23 : checkOrbsG chkMode_23 compat_23 ((1 <<< cands_23.length) - 1) orbs_23 = true := by
  change checkOrbsG chkMode_23 compat_23 0xfffffffffff [(0,0x3,r23_0),(5,0x1428,r23_1),(6,0x2040,r23_2),(19,0x1b0000,r23_3),(25,0x6c00000,r23_4),(29,0x3a0000000,r23_5),(37,0x3c00000000,r23_6),(39,0x3c000000000,r23_7),(42,0xc0000000000,r23_8)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0xfffffffffff - 0x1) &&& compat_23 0) = 0xf3ffeffdffc by decide, orb_ok_23_0, Bool.true_and]
  rw [show (0xfffffffffff - (0xfffffffffff &&& 0x3)) = 0xffffffffffc by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffffc &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0xffffffffffc - 0x20) &&& compat_23 5) = 0xfcfffdfee04 by decide, orb_ok_23_1, Bool.true_and]
  rw [show (0xffffffffffc - (0xffffffffffc &&& 0x1428)) = 0xfffffffebd4 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffebd4 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0xfffffffebd4 - 0x40) &&& compat_23 6) = 0xcfff7ffea14 by decide, orb_ok_23_2, Bool.true_and]
  rw [show (0xfffffffebd4 - (0xfffffffebd4 &&& 0x2040)) = 0xfffffffcb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffcb94 &&& (1 <<< 19)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 19) = 0x80000 by decide, show ((0xfffffffcb94 - 0x80000) &&& compat_23 19) = 0xfefcdc7c394 by decide, orb_ok_23_3, Bool.true_and]
  rw [show (0xfffffffcb94 - (0xfffffffcb94 &&& 0x1b0000)) = 0xfffffe4cb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffe4cb94 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0xfffffe4cb94 - 0x2000000) &&& compat_23 25) = 0xeffc1e4cb94 by decide, orb_ok_23_4, Bool.true_and]
  rw [show (0xfffffe4cb94 - (0xfffffe4cb94 &&& 0x6c00000)) = 0xffff924cb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffff924cb94 &&& (1 <<< 29)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 29) = 0x20000000 by decide, show ((0xffff924cb94 - 0x20000000) &&& compat_23 29) = 0xaec40008b94 by decide, orb_ok_23_5, Bool.true_and]
  rw [show (0xffff924cb94 - (0xffff924cb94 &&& 0x3a0000000)) = 0xffc5924cb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffc5924cb94 &&& (1 <<< 37)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 37) = 0x2000000000 by decide, show ((0xffc5924cb94 - 0x2000000000) &&& compat_23 37) = 0x78c5904cb04 by decide, orb_ok_23_6, Bool.true_and]
  rw [show (0xffc5924cb94 - (0xffc5924cb94 &&& 0x3c00000000)) = 0xfc05924cb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfc05924cb94 &&& (1 <<< 39)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 39) = 0x8000000000 by decide, show ((0xfc05924cb94 - 0x8000000000) &&& compat_23 39) = 0xb005824ca94 by decide, orb_ok_23_7, Bool.true_and]
  rw [show (0xfc05924cb94 - (0xfc05924cb94 &&& 0x3c000000000)) = 0xc005924cb94 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xc005924cb94 &&& (1 <<< 42)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 42) = 0x40000000000 by decide, show ((0xc005924cb94 - 0x40000000000) &&& compat_23 42) = 0x80049248a94 by decide, orb_ok_23_8, Bool.true_and]
  rw [show (0xc005924cb94 - (0xc005924cb94 &&& 0xc0000000000)) = 0x5924cb94 by decide]
  rfl
private lemma no_targets_23 : noTargetsOrbs orbs_23 = true := by decide
private lemma close_cls_23 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 23)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_23 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_23 vm_ok_23 comp_ok_23 auts_ok_23 nodup_23 root_col_23 orbs_ok_23 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_23 Pt]; decide)

-- Class 24 (ncands=50, norbs=5, nauts=16)
private def l4_24 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0xa82]
private def cands_24 : List Nat := [0x1041,0x1081,0x1012,0x1022,0x414,0x814,0x1014,0x124,0x224,0x1024,0x244,0x844,0x1044,0x184,0x484,0x1084,0x904,0x1104,0x604,0x1204,0x1404,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x488,0x1088,0x908,0x1108,0x608,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0x1240,0x1840,0x1180,0x1480,0x1900,0x1600]
private def compat_24 (i : Nat) : Nat := (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x3cfffbfffeffc else (if i < 2 then 0x33ffdffff7ffc else 0x3fcfffeffffb3)) else (if i < 4 then 0x3f3fff7fffdf3 else (if i < 5 then 0x3feffffabbf8f else 0x3fdffff5ef78f))) else (if i < 9 then (if i < 7 then 0x3fcfffec56d8b else (if i < 8 then 0x3fbfffdfcdc7f else 0x3f7fffbf3f87f)) else (if i < 10 then 0x3f3fff7c56c37 else (if i < 11 then 0x3efffeff3e2ff else 0x3dfffdfdee3df)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x3cfffbfc561be else (if i < 14 then 0x3bfff7ffc1f7f else 0x37ffeffeb1fef)) else (if i < 16 then 0x33ffdffc50dbd else (if i < 17 then 0x2fffbffdcd75f else 0x2bbf7ffc44d3f))) else (if i < 21 then (if i < 19 then 0x1ffefffe3baef else (if i < 20 then 0x1e7dfffc168bf else 0x17ebfffc12daf)) else (if i < 23 then (if i < 22 then 0x2dd7fffc4659f else 0x3feaefe3fffef) else (if i < 24 then 0x3fd7bde3fffdf else 0x3fc15b63fffbb))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 0x3fbf371ffff7f else (if i < 27 then 0x3f7cfe1fffeff else 0x3f315b0fffdf7)) else (if i < 29 then 0x3efcf8bfffbff else (if i < 30 then 0x3df7b8f7ff7ff else 0x3cf1586ffeffe))) else (if i < 34 then (if i < 32 then 0x3bff07dffdfff else (if i < 33 then 0x37fac7fbfbfff else 0x33f1436ff7ffd)) else (if i < 35 then 0x2ff735d7effff else (if i < 36 then 0x2bb1134fdffff else 0x1ff8eebbbffff)))) else (if i < 43 then (if i < 40 then (if i < 38 then 0x1e705a2f7ffff else (if i < 39 then 0x17e04b6afffff else 0x2dd11965fffff)) else (if i < 41 then 0x17cbffeafffab else (if i < 42 then 0x2dc7ffe5fff9b else 0x2b3f7f5fdfd77))) else (if i < 46 then (if i < 44 then 0x1e3dff3f7fcf7 else (if i < 45 then 0x1c7dfaff7ebfe else 0x2cd7f9fdfe7fe)) else (if i < 48 then (if i < 47 then 0x23bf57ffd5ffd else 0x13ebcffef3ffd) else (if i < 49 then 0x29973ffdcffff else 0x1668fffe3ffff))))))
private def modes_24 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_24 : List (List Nat) := [[0xffffffffffff,0x35f3c97cf25f7,0x3afd52ef54bbb,0x3f55df2577c9d,0x3fab7b4aded2e,0x0,0x0],[0xffffffffff,0xff03ffc0ffff,0x35f3c97cf25f7,0x3afd52ef54bbb,0x3f55df2577c9d,0x3fab7b4aded2e,0x0]]
private def auts_24 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,9,8,11,10,12],[0,1,3,2,4,5,7,6,9,8,11,10,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,1,3,2,5,4,6,7,10,11,8,9,12],[0,1,2,3,5,4,7,6,11,10,9,8,12],[0,1,3,2,5,4,7,6,11,10,9,8,12],[1,0,2,3,6,7,4,5,8,10,9,11,12],[1,0,3,2,6,7,4,5,8,10,9,11,12],[1,0,2,3,6,7,5,4,10,8,11,9,12],[1,0,3,2,6,7,5,4,10,8,11,9,12],[1,0,2,3,7,6,4,5,9,11,8,10,12],[1,0,3,2,7,6,4,5,9,11,8,10,12],[1,0,2,3,7,6,5,4,11,9,10,8,12],[1,0,3,2,7,6,5,4,11,9,10,8,12]]
private def chkMode_24 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0xc 0x3ffff0 0xffffc00000 0x30001c00074 0xc000e000388 0x300070001c01 0xc0038000e002 0x1440c82032080 0x21830140c0500 0x2815100544010 0x1228420a10820 0x3ffea493a924f badCols_24 m U b0 b1 b2
private def c24_0 : Cert := .s 0 0x201114213986 0x1804a4880702 0xc1c3a812294 [(17,.s 1 0x701a020010 0x2081f0020c04 0x18e000d16 [(23,.s 0 0x382100800912 0x1094820506 0x18705c020010 [(25,.c 1 0x1012020414 0x206150000c04 0x6042800112)]),(34,.c 1 0x7058020010 0x200510020c04 0x44c000516)]),(30,.s 0 0x80504a80b02 0x2001084012586 0x2081440892290 [(25,.c 0 0x2081100a92300 0x80002880d06 0x2001042012812),(42,.c 0 0x1104a10906 0x4c0882502 0x41484090414)]),(37,.c 0 0x202100a13982 0x4a0800706 0x42422012290),(38,.s 0 0x4014012986 0x1804a4881702 0xc0432812294 [(21,.s 0 0xc0020a00112 0x100492802506 0x1c44a2000490 [(26,.c 0 0x4424200012 0x100084a02404 0x140420802092)]),(45,.s 0 0x204000812182 0x80490880706 0xc4482092290 [(26,.c 0 0x204004012082 0x484880606 0x44400892290)])]),(39,.s 0 0x9014012186 0x180184081d02 0xc1112012894 [(9,.c 0 0x108110012200 0x9084000c06 0x101016012812)]),(49,.s 0 0x2200124a03982 0x494000706 0x2040caa802290 [(16,.c 0 0x24810302 0x200190801506 0x24098e011010)])]
private def c24_1 : Cert := .s 0 0x201114233982 0x1804a488070a 0xc1c3a832298 [(2,c24_0),(24,.s 0 0x20013420191a 0x100487082502 0x1404b20a0698 [(16,.c 0 0x201035010102 0x180181081708 0xc111601021a),(36,.s 0 0x201001201982 0x1804a1080708 0xc142200029a [(13,.s 0 0x201020201b0a 0x100401082502 0x341402281c10 [(43,.c 0 0x280420201802 0x1001002402 0x81422002010)]),(17,.c 1 0x1003020410 0x804a1000c08 0x80482000112)]),(43,.c 0 0x280580201812 0x31022402 0x804b2022090),(48,.s 0 0x13400191a 0x2100087082102 0x21000b2080298 [(10,.c 0 0x2500228a 0x1000184000402 0x1000103002090)])]),(30,.s 0 0x14081298a 0x1021084a80502 0x1061046212090 [(9,.s 0 0x20180800602 0x1044812802 0x21086010c10 [(34,.c 0 0x504000a02 0x21004002402 0x21440002210),(48,.c 0 0x1104802202 0x2000082800c02 0x2001046002810)]),(17,.s 0 0x2110480090a 0x482820502 0x214c6000410 [(43,.c 1 0x10c0020410 0x582000c02 0x80442800012)]),(34,.s 0 0x8050420090a 0x21004082582 0xa1440002098 [(42,.c 0 0x500280d02 0x21044082100 0x61404000412)]),(43,.c 0 0x81100a10882 0xa00c0802400 0x21082010492)]),(37,.s 0 0x200520a0191a 0x22082802502 0x604a2020698 [(16,.c 0 0x202081030a 0x220180801502 0x262102010010)]),(38,.s 0 0x224006a00902 0x1804a088151a 0x2e0426220298 [(13,.s 0 0x24014002902 0x18042488170a 0xe0432802218 [(21,.c 0 0x4404a00502 0x180034202008 0xc042280051a),(45,.s 0 0x204004000502 0x8041480230a 0xc4402800618 [(19,.c 1 0x44012002010 0x410882008 0x40406880012)])]),(16,.c 1 0x144082091410 0x1000b408160a 0xc0016800112),(28,.s 0 0x24010800982 0x804808a130a 0xe0492000298 [(21,.c 0 0x80480a0011a 0x4010800102 0xc4482000098),(45,.c 1 0x44100a0080 0x200092020218 0x204082800192)])]),(39,.s 0 0x8810400090a 0x1010940b3582 0xc1112032898 [(9,.c 0 0x9114012200 0x108080000c02 0x1016012812)]),(41,.s 0 0x2052400091a 0x1210940b3580 0x41c3a032092 [(9,.s 0 0x20034000602 0x101184012802 0x21912010c10 [(34,.c 0 0x504000a02 0x121014002402 0x21400002210)]),(43,.s 0 0x21030002882 0x80180011402 0xa1912012090 [(17,.s 0 0x80420000c02 0xa1110020000 0x21502000412 [(31,.c 0 0x81020000802 0xa0090020400 0x21080000412)]),(34,.c 0 0x80500001802 0x21010002482 0xa1400002090)])]),(49,.s 0 0x200114233982 0xca480070a 0x4043a832298 [(48,.c 0 0x134000b8a 0x2000084803502 0x200003a802290)])]
private def c24_2 : Cert := .s 0 0x20d164004122 0x20004961c2106 0x20455825e02a0 [(10,.s 1 0x2007080422284 0x2084e2006406 0x8040e4206a2 [(20,.s 0 0x2491644000a2 0x8208c002426 0xc310a502080 [(34,.c 0 0x28244c000422 0xc310c4020a4 0x41500500482),(35,.c 0 0x2010245020a2 0x80104000426 0x281900402080)]),(32,.s 0 0x2081640202a2 0x2082004002426 0x20c290a022280 [(34,.c 0 0x8250c000622 0x28204c002024 0x240440020482)]),(35,.c 0 0x2010244022a2 0x80004004426 0x281800406080)]),(12,.s 0 0x8524045102 0x2007084002126 0x204fc2a044020 [(7,.s 1 0x100cc80440084 0x1b0001006 0x603c4000a2 [(14,.s 1 0x1008c80401004 0x10b0004086 0x301c4010a2 [(38,.c 0 0x5022 0x26 0x4000004080)]),(36,.c 0 0x88428000022 0x810880010a4 0x1c00000086)]),(22,.s 0 0x4882e044022 0x80494002126 0xc0c8a441100 [(37,.c 0 0x4a0044126 0x42002002022 0x40482441104),(48,.c 0 0x8002c044122 0x2080096002024 0x20000a2441102)]),(28,.s 0 0x1008500045022 0x80090002126 0x10c8c8a044100 [(38,.c 0 0x4480040122 0xc0010006026 0xc0482045100)]),(43,.c 0 0x88422044022 0x81180003024 0x5d02041002)]),(27,.s 0 0x100188004122 0x20004301c2106 0x21005a05e00a0 [(36,.c 0 0x428004126 0x3010800820a2 0x201420122184),(45,.c 0 0x200508044122 0x98182024 0x4805e0182)]),(35,.s 1 0x8101c2004 0x201130406284 0x19044002a2 [(8,.c 0 0x1120104122 0x300010402106 0x301900400020)]),(37,.c 0 0x200520044126 0x2082102022 0x404a2560384),(43,.s 0 0x2881e0004022 0x412142026 0x80582560080 [(36,.c 0 0x288462104020 0x81080002026 0x1402120082),(38,.c 0 0x204082040022 0x80430006026 0x2804a2064080)]),(44,.s 0 0x8424044126 0x1411844222a2 0x41502560384 [(38,.c 0 0x4424040126 0x100086006022 0x40422064384)])]
private def c24_3 : Cert := .s 0 0x2c816400012a 0x1024160c2502 0xd45034c0428 [(12,.s 0 0xc012400102a 0x100ac14042122 0x10dcc21440108 [(25,.s 1 0x100a012043000 0x16111402108 0x14003401122 [(29,.s 1 0x1003003043000 0x82121402108 0x80102401122 [(38,.c 0 0x4020000022 0x2022 0x4002001000)]),(36,.c 0 0x9000001122 0x88001002108 0x9100200002a)]),(27,.c 0 0x528041122 0x2001018002020 0x2011420440102),(36,.s 1 0x1001001003000 0x8c21002108 0x8c00001122 [(40,.s 1 0x1018c00002000 0x1020003008 0x11000001022 [(8,.c 0 0x1000001122 0x2102 0x11000000020)])])]),(20,.s 0 0x208865000522 0x1c211440202a 0xc0903500508 [(27,.c 0 0x200528000122 0x101018402420 0x1420502102),(34,.s 0 0x280504000522 0x1c3054402028 0x4140050050a [(24,.s 0 0x80404100522 0x1c1114002028 0x4150100050a [(45,.c 0 0x200400000022 0x1002022 0x400100000)])]),(36,.c 0 0x24906000012a 0x180801002502 0x1c1002102028)]),(27,.s 0 0x1201108000022 0x1004300c2122 0x12115204c0100 [(10,.c 0 0x2210520000022 0x1000402422 0x2011428402000)]),(35,.s 0 0x82404052a 0x301114002022 0x211900440500 [(19,.c 0 0x20112440002a 0x10014082022 0x211910402000),(43,.c 0 0x280120040022 0x81810002420 0x11030442002)]),(36,.c 0 0x288462080502 0x1c1000082128 0x5140300042a),(49,.s 0 0x1208164400522 0x1500202a 0x1040112400508 [(34,.c 0 0x200504000522 0x5500202a 0x40410400508)])]
private def c24_4 : Cert := .s 0 0x10c311c024028 0x1824ac0c1522 0x1055431460182 [(2,c24_2),(9,.s 0 0x209164004222 0x102c96042422 0x15d83440600 [(49,.s 0 0xca6000622 0x1200154006022 0x1200d83404400 [(39,.c 0 0x8004406022 0x194000622 0x182402200)])]),(13,c24_3),(20,.s 0 0x24916400012a 0x100496100502 0x415835000a8 [(27,.c 0 0x4a0100122 0x3011104004a2 0x201588400180),(35,.c 0 0x8103400012a 0x380904400580 0x3011105000a2),(37,.c 0 0x4a010042a 0x202100400122 0x240582400588),(43,.s 0 0x2884e0000022 0x11014004a2 0x81582500080 [(28,.c 0 0x208482100022 0x80110000022 0x80583500080)])]),(25,.s 0 0x2208062044102 0x18010008152a 0x2094103440028 [(17,.s 0 0x28816000412a 0x12060502 0x94103440428 [(36,.c 1 0x11003020400 0x208061004508 0x218042000122),(37,.c 0 0x20012004412a 0x12002000422 0x210022460500),(44,.c 0 0x812004412a 0x100002020022 0x11c023440100)]),(28,.s 0 0x10208502a 0x1208010040122 0x121c0034c1100 [(43,.c 0 0x280102041022 0x88010004020 0x1c003444002)]),(36,.c 0 0x209061004122 0x180001081508 0x9100200002a),(37,.c 0 0x212004412a 0x202002001420 0x210022440102)]),(30,.s 0 0x5840c452a 0x1041044020022 0x10514804e0580 [(43,.c 0 0x81100044022 0x904c0000420 0x11480460482)]),(35,.s 1 0x108004c1480 0x201120085428 0x111044001aa [(28,.c 0 0x2801000c5108 0x80810080122 0x100104440aa)]),(39,.c 1 0x1480804e1480 0x10119008542a 0xc10144201a2),(45,.s 0 0x28250c044122 0xc309c080428 0x5541144018a [(17,.s 0 0x28210c004122 0x49406050a 0x96489440428 [(36,.c 1 0x11001020400 0x80489004508 0x90480000122)])])]
private def c24_5 : Cert := .s 0 0x208464844542 0x182114412848 0xc0d0ac50d0a [(7,.s 0 0x208464844442 0x182194000848 0x84580c40c8a [(27,.s 0 0x201108c00882 0x1100480844402 0x12015004440c0 [(28,.c 0 0x1000408844802 0x200190800042 0x1200580444080),(29,.c 0 0x2000028044002 0x101180000442 0x20011204400c0)]),(35,.s 0 0x200904040c02 0x8003480404a 0x80820c44488 [(36,.c 0 0x8102080480a 0x380800800480 0x3010000008c2),(44,.c 0 0x904044848 0x100024800042 0x820c44082)]),(36,.c 0 0x288460804048 0x101080000c42 0x8140080088a),(49,.c 0 0x2208464804002 0x194000c4a 0x2000580c00c88)]),(31,.s 0 0x220b064014902 0x4008484054a 0x2047000c50c08 [(27,.s 0 0x200028844902 0x1101080c10502 0x1201020454040 [(28,.c 0 0x1000018810902 0x200080844142 0x1200010454000)]),(28,.s 0 0x20808084410a 0x2004010810942 0x2044080450808 [(43,.c 0 0x84010810802 0x288080844040 0x208010454002)]),(43,.c 0 0x85000c10802 0x2880e0844400 0x209060454042),(44,.c 0 0xd00441090a 0x1400a4844102 0x41020c54848)]),(36,.s 0 0x209060014848 0x100400802542 0x41c0a810d0a [(43,.c 0 0x289060814802 0x80c00802400 0x1c02010c42)]),(38,.s 0 0x204024014902 0x14001484250a 0x44002850c48 [(34,.c 0 0x200404040d42 0x1c0014006048 0xc440004450a),(43,.c 0 0x84000812802 0x200030844402 0x280022056040)]),(49,.s 0 0x208064816102 0x110c00d4a 0x4090e412c08 [(34,.c 0 0x40c000d4a 0x200154006040 0x240500404502),(48,.c 0 0x10c404d0a 0x2000074802102 0x2000122c00c40)])]
private def c24_6 : Cert := .s 0 0x914c00490e 0x21024961c2102 0x20415825e0a8c [(23,.s 0 0x1018600490e 0x21020549c2102 0x20500829e0a84 [(27,.s 0 0x1108804906 0x21000909c2102 0x20111801c0884 [(17,.c 1 0x11010060000 0x198024804 0x10180800906)]),(35,.s 1 0x10810042084 0x111400280e 0x11004880382 [(14,.c 0 0x81004804b0a 0x190010880384 0x11814000886),(20,.c 0 0x111400298e 0x180804800102 0x181010902084)]),(36,.s 0 0x8100088438a 0x1900c2882b04 0x11082120886 [(42,.c 0 0x1000984902 0x1100c0882104 0x51080000806)]),(38,.s 0 0x400484490a 0x100096082106 0x1400828e4288 [(43,.c 0 0x4002844802 0x80090802006 0x80082064080)]),(43,.s 0 0x801c0804802 0x10862006 0x90182040884 [(20,.c 0 0x80180900802 0x50802006 0x801c2000880)])]),(24,.s 0 0x10011400490a 0x20004871c2102 0x21404921e4280 [(36,.s 0 0x100010490a 0x100483082102 0x1414820a0a88 [(43,.c 0 0x80481104000 0x1001022802 0x81482000882)]),(43,.c 0 0x502144802 0x80090022002 0x80483144080)]),(35,.s 1 0x108005c0080 0x2091000680c 0x30014406186 [(9,.s 0 0x904044802 0x130014002006 0x30800444204 [(36,.c 0 0x1000004a02 0x130000002204 0x31800000806)]),(36,.s 0 0x2100000298e 0x180800004102 0x1b1000106084 [(19,.c 0 0x100008480a 0x20800082004 0x31000002886)])]),(38,.s 0 0x24006044906 0x18049400210a 0xe048206428c [(19,.c 0 0x440400480e 0x20094082002 0x6041200608c)]),(40,.s 0 0x4914c00490a 0x1024940c2102 0x515820c0888 [(9,.s 0 0x10586000802 0x10a054046002 0x18482044200 [(36,.c 0 0x8440004202 0x101080002a00 0x11402000802)]),(17,.s 0 0x814c04490a 0x180494020102 0x1984ca044000 [(36,.c 0 0x1884c8004102 0x100002090a 0x191482000808),(37,.c 0 0x50204490a 0x12080000102 0x10482064000)]),(43,.s 0 0x881c0004802 0x1010042002 0x91182040880 [(34,.c 0 0x80500044800 0x81050002002 0x11400044082)])]),(41,.s 0 0x2110400490a 0x1224d61c2100 0x414825e0a82 [(27,.s 0 0x20108004902 0x1004901c2102 0x205805e4080 [(36,.c 0 0x408104902 0x121080082102 0x21400126080)]),(43,.s 0 0x20402144002 0xa01d0002800 0x80582460882 [(36,.s 0 0x21000104802 0xa04c0002000 0x81482000882 [(17,.c 0 0xa04c0004000 0x21000020802 0x81482000802)])])]),(43,.s 0 0x88140404802 0x492142006 0x80582560880 [(36,.c 0 0x88442104000 0x81080002806 0x1402120882)])]
private def c24_7 : Cert := .s 0 0x81024510182 0x1821d400250c 0x4198a41048e [(23,.s 0 0x3014912102 0x300180800586 0x34391e012080 [(3,.c 0 0x311481210a 0x3008c0800582 0x303056112080),(30,.c 0 0x80044812102 0x41180800586 0xc1106112080),(43,.c 0 0x201110812086 0x80880800402 0x81012112084)]),(24,.s 0 0x3001a4100102 0x101501250a 0x341192012088 [(34,.c 1 0x100411100480 0x301110002408 0x201005002182),(43,.c 0 0x201030012082 0x80181000402 0x81192112080)]),(34,.s 0 0x40410050e 0x323154002102 0x26150040048c [(27,.s 0 0x408100502 0x221118002004 0x221500400582 [(44,.c 0 0x408100102 0x121100002106 0x21500500084)]),(43,.s 0 0x80400100402 0x281110402004 0x201540400482 [(41,.c 0 0x80400100402 0xa1150002000 0x21500400482)])]),(39,.c 0 0x9014012186 0x1c018440050a 0xc111251208c),(41,.s 0 0x21024510182 0x1221d4002508 0x4198a41048a [(43,.c 0 0x80160410002 0x21890002482 0xa1112512080)]),(45,.s 0 0x28210c400182 0x8389c01240c 0x101251218e [(42,.c 0 0x3014112102 0x200184000506 0x243110412000)])]
private def c24_8 : Cert := .s 0 0x2880628c4702 0x18311089230c 0x1510345040e [(12,.s 1 0x1017011412000 0x22112047004 0x34003c44106 [(3,.s 0 0x102802084410a 0x7110c12102 0x102d102451000 [(24,.c 0 0x1001110011102 0x2104610a 0x1001032054008),(40,.c 0 0x110081110a 0xa030846102 0x19022054008)]),(29,.s 1 0x2007003013004 0x80121406004 0x80102401102 [(18,.s 0 0x20022040006 0x82000013002 0xb6003452004 [(32,.c 0 0xa2100011000 0x20021042006 0x92022050002)]),(40,.c 0 0x80120014102 0x3000003102 0x91102011000)]),(39,.c 0 0x81100411102 0x88010046104 0x19002454002)]),(17,.s 0 0x209160824102 0x122012840506 0x35103460404 [(3,.s 0 0x1120c2410a 0x12a051840502 0x39103460400 [(38,.c 0 0x22002284410a 0x104010800502 0x224002060000),(45,.c 0 0x210184450a 0x203011420000 0x211002c40502)]),(43,.c 0 0x288062844402 0xa1110820004 0x35103440406)]),(41,.s 0 0x8102009430a 0x1a20520c2700 0x25002450402 [(32,.s 0 0x2002004070a 0x182150012102 0xa0102050400 [(19,.c 0 0x16001000a 0x20010082002 0x20112012008)])]),(49,.s 0 0x1000120c1030a 0x208050806506 0x1208142416000 [(24,.c 0 0x2200100016102 0x3100070a 0x2000032012208)])]
private def r24_0 : Cert := .s 0 0x20a529844102 0x10b09909340c 0x41430c7238e [(4,c24_1),(5,c24_4),(6,c24_5),(11,c24_6),(20,c24_7),(21,.s 0 0x1120a0410a 0x1024d2842506 0x15583640484 [(26,.s 0 0x40124a4400a 0x100cc4002402 0x54ca1c44488 [(2,.s 0 0x100104e02082 0x400a4044406 0x144860c46080 [(34,.c 0 0x504240406 0x140044006002 0x44400444484)])]),(27,.s 0 0x528a40102 0x100098006404 0x110430c46182 [(36,.c 0 0x428a04102 0x101080202404 0x11420802186)]),(35,.c 1 0x11800440480 0x93020640c 0x10030c0618e),(42,.s 0 0x520a44106 0x116051802502 0x54421444404 [(31,.s 0 0x40020a44102 0x1020d0800506 0x156071444000 [(36,.c 0 0x1060a04102 0x110081800506 0x51001200004)]),(36,.c 1 0x11001202004 0x100461006404 0x110400800502)]),(43,.s 0 0x80520a04002 0xd2842406 0x944a3444484 [(36,.c 0 0x80462804402 0x81080a02004 0x11403200482)])]),(25,c24_8),(26,.s 0 0x2852184400a 0x138085893404 0x50424472286 [(30,.s 0 0x20005048c400a 0x300c4002406 0x2070480ce0684 [(16,.s 0 0x14401400e 0x200848c0402 0x60100c5020c [(40,.c 0 0x1010481400a 0xc08c0402 0x50044050200)])]),(35,.s 1 0x1008004c1680 0x11010409740c 0x10004c12286 [(29,.s 0 0x2012400420e 0x110004493482 0x30900416084 [(18,.c 1 0x800443004 0x10012001228c 0x100104411082)]),(49,.c 0 0x10081228e 0x220804804402 0x220004417084)]),(38,.s 0 0x224004806002 0x1004a08c140e 0x26042406628c [(16,.s 0 0x2481020e 0x3200808c5402 0x224004054004 [(42,.s 0 0x24004810002 0x1200a08c5404 0x40024054006 [(45,.c 0 0x200004814006 0x400808c0402 0x44004050004)])])]),(45,.c 0 0x210105016006 0x4848c040a 0x50401c7228c),(48,.c 0 0x12404520e 0x2100084882402 0x2010021c4608c)]),(30,.s 0 0x20005808c410a 0x30040802506 0x20704804e0684 [(16,.s 0 0x8110089430a 0xb00c0880704 0x71080410406 [(18,.c 1 0x40080440204 0x801c001000c 0xc0100c1020a)]),(36,.s 0 0x8100088430a 0x904c0882704 0x51480020486 [(41,.c 0 0x8044000410a 0x21080082502 0xe1400022288)]),(43,.c 0 0x80500844402 0xb00c0802004 0x30480460486)]),(35,.s 0 0x201120c1410a 0x130010883586 0x3191041208c [(9,.s 0 0x1110812206 0x200820844402 0x211030456004 [(41,.s 0 0x20020044202 0x101010412402 0x21800456000 [(32,.c 0 0x20100012200 0x120030040402 0x820052002)]),(44,.c 0 0x1120810206 0x100800846002 0x11900454004)]),(18,.s 0 0x280120841002 0x8081081200c 0x1003045208e [(41,.s 0 0x2012004000a 0x120810012080 0x100030453082 [(43,.s 0 0x80120041002 0xa0810002080 0x20030442082 [(16,.c 0 0xa0100411000 0x20030040002 0x80820450002)])]),(44,.c 0 0x10012081000a 0x800842006 0x110900450080)]),(43,.s 0 0x280120807002 0x1810810406 0x91030416084 [(41,.c 0 0x80120414002 0x21010003482 0xa1910412080)])]),(38,.s 1 0x1404800e1680 0x1040b000740c 0x4003082638e [(16,.s 0 0x24010810102 0x1200a08c550c 0x4003005420e [(43,.c 0 0x280030814002 0xa0080841404 0x24010050006),(45,.c 0 0x200010894302 0x400808c070c 0x4401005000a)]),(43,.c 0 0x220080841406 0x80430826002 0xa44a0044484)]),(40,.s 0 0x20a528844102 0x11a098093400 0x50430872382 [(3,.s 0 0x20a520844102 0x10b090093408 0x1143085218a [(17,.c 0 0x2084a084450a 0x103110820102 0x11580060408)]),(36,.s 0 0x249020824302 0x180088893502 0xd1008032280 [(34,.s 0 0x10408004102 0x301000083502 0x251400022280 [(43,.c 0 0x280400005002 0x1000022402 0x91400026080)])]),(43,.s 0 0x280520844002 0x80090833400 0x10430072082 [(39,.c 1 0x8080061480 0x10190017400 0x10010032082)])]),(41,.s 0 0x8252804410a 0x1a3098083400 0x61430462382 [(16,.s 0 0x8303801400a 0x1a2188081500 0x61110410302 [(18,.s 0 0xa2108010208 0x1200a0041002 0xc2028450002 [(28,.c 0 0x8010801120a 0x20090040002 0xe0088450008)])])]),(43,.s 0 0x281110814082 0x80481842404 0x1490471482 [(29,.s 0 0x80120044002 0x81080013404 0x1021452086 [(17,.c 0 0x80120044002 0x81080020404 0x1021460002)]),(39,.c 0 0x81110014082 0x88080042404 0x9010471482)]),(49,.s 0 0x208529804102 0x2008099002404 0x20404a0c22382 [(3,.s 0 0x20803081610a 0x1000180821502 0x1000111432088 [(34,.c 0 0x50000550a 0x200010022102 0x200401401480)]),(12,.s 1 0x2000411412084 0x8198007004 0x181c01182 [(29,.c 0 0x1000120414102 0x81003186 0x1040109412084)]),(16,.c 0 0x208030814102 0x40180c00706 0x40119410200)])]
private def c24_9 : Cert := .s 1 0x1441a82230410 0x428aa180a680 0xea00f802090 [(30,.s 0 0x880140812280 0x14a1084a00600 0x1061046212090 [(15,.s 0 0x21140808080 0x2080480818400 0x20e1502010090 [(26,.c 1 0x20004c0010410 0x40180800480 0x40044808090)]),(17,.c 0 0x880582800400 0xa1004820000 0x214c6000410),(34,.s 0 0x880504200200 0x4a1004002480 0x821440002090 [(42,.c 0 0x820504200400 0x21044202000 0x41400000410)])]),(32,.s 0 0x108212c238200 0x4aa80d802480 0x1068103a32090 [(34,.c 0 0x28250c200010 0x4a200d02a400 0x60401000690),(45,.c 0 0x282100812280 0x480805828600 0x44200e03a090)]),(34,.s 0 0x882609008010 0x62300d002400 0x2e1404022290 [(21,.c 1 0x2040601000410 0x5201202480 0xc700c002090),(38,.c 0 0x84404008010 0x62000400a400 0x2e0400022290)]),(38,.c 1 0x444082010410 0x4000a0a2a680 0xc0026822090),(45,.s 0 0xa8120480a200 0x482881810680 0x24300f012090 [(17,.c 1 0x128a020410 0x282284000400 0x8200f800010)])]
private def r24_1 : Cert := .s 0 0x2a8581a81b00 0x242f01183a180 0x20c7c8a090290 [(10,c24_9),(26,.s 0 0x1804304a38a00 0x3080e088b280 0x1248864232090 [(24,.s 0 0x600124209810 0x210048508a000 0x25404a00a0290 [(16,.c 0 0xa00104019200 0x5400a0088210 0xc40025010010),(47,.c 0 0x9004a0280a10 0x200005283200 0x340484021090)]),(34,.c 0 0x924704281800 0x62004422a010 0x340440081290),(41,.s 0 0x924344012880 0x4208a40a8200 0x1400600ba290 [(12,.c 0 0x824324010080 0x420084003000 0x444b00012090)]),(46,.c 0 0x208160a10a00 0x500004881210 0x404104210890)]),(29,.s 0 0x2827301012180 0x5200a10a9100 0x244382a03a090 [(9,.c 1 0x2107882012010 0x11201a0002200 0x1020b03000010),(21,.c 1 0x44788a002010 0xc001a0202080 0x840a2b000190),(43,.s 0 0x884221018080 0x481180023000 0x5b03031090 [(41,.s 0 0xc8432002a000 0xa1080001080 0x42182202a090 [(16,.c 0 0x825120018000 0x4a0a80000010 0x85102011010)])])]),(30,.s 0 0x880582880b10 0x14a1000aaa300 0x10214c2200090 [(16,.c 0 0x880040898300 0x4a1180880300 0x61142010010),(42,.c 0 0x820580880900 0x21040a0a100 0x41480288010)]),(33,.s 0 0x2a1010a83b80 0x2180600890300 0x2161412012090 [(17,.c 0 0x1a0600800900 0x221010820100 0x381402000010)]),(44,.s 0 0x92c501810900 0x429081a2a300 0x141c0a238210 [(7,.s 0 0x2d101a00880 0x928481808000 0x805c08008090 [(46,.c 0 0x128501a00800 0x42d001800080 0x105408000090)])]),(47,.s 0 0x8a8481800910 0x2b0118b3180 0xc3c9a012090 [(9,.c 1 0x3812012010 0x800490002a00 0x8c83800210),(21,.s 0 0x880c80800110 0x83011a02100 0x41c92200090 [(27,.c 0 0x800400a00100 0x1090802180 0x801418000090)]),(45,.s 0 0xa02409800100 0x30990b2080 0x841c12832190 [(43,.c 1 0x1011032080 0x800c92002010 0x80c83800090)])])]
private def r24_2 : Cert := .s 0 0x38a648010000 0x1443208040040 0x15c5c00050000 [(47,.c 1 0x1043808040000 0xa0ac40010000 0x840408010040)]
private def r24_3 : Cert := .c 0 0x890000310000 0x3a10000c0000 0xa31800050000
private def r24_4 : Cert := .c 0 0xa20400010000 0x161000040000 0x851400050000
private def orbs_24 : List (Nat × Nat × Cert) := [(1,0xf,r24_0),(4,0x1b6c06db0,r24_1),(6,0x249009240,r24_2),(35,0xe8003a0000,r24_3),(42,0xff0000000000,r24_4)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_24 : checkModesOk l4_24 cands_24 modes_24 badCols_24 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_24 : checkVmCompatOk cands_24 0x3 0xc 0x3ffff0 0xffffc00000 0x30001c00074 0xc000e000388 0x300070001c01 0xc0038000e002 0x1440c82032080 0x21830140c0500 0x2815100544010 0x1228420a10820 0x3ffea493a924f compat_24 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_24 : checkCandsComplete l4_24 cands_24 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_24 : checkAutsOk l4_24 cands_24 auts_24 orbs_24 = true := by decide
private lemma nodup_24 : cands_24.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_24 : chkMode_24 1 (((1 <<< cands_24.length) - 1) - (((1 <<< cands_24.length) - 1) &&& foldOrbs orbs_24 0)) 0x140101223a081 0x2c047309ca800 0x208242e9c00a1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_24_0 : checkCertG chkMode_24 compat_24 0x2 0x33ffdffff7ffc 6 r24_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_24_1 : checkCertG chkMode_24 compat_24 0x10 0x3feffffabbf80 6 r24_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_24_2 : checkCertG chkMode_24 compat_24 0x40 0x3fcfe48050000 6 r24_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_24_3 : checkCertG chkMode_24 compat_24 0x800000000 0x2bb10003d0000 6 r24_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_24_4 : checkCertG chkMode_24 compat_24 0x40000000000 0x2b31400050000 6 r24_4 = true := by decide
private lemma orbs_ok_24 : checkOrbsG chkMode_24 compat_24 ((1 <<< cands_24.length) - 1) orbs_24 = true := by
  change checkOrbsG chkMode_24 compat_24 0x3ffffffffffff [(1,0xf,r24_0),(4,0x1b6c06db0,r24_1),(6,0x249009240,r24_2),(35,0xe8003a0000,r24_3),(42,0xff0000000000,r24_4)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0x3ffffffffffff - 0x2) &&& compat_24 1) = 0x33ffdffff7ffc by decide, orb_ok_24_0, Bool.true_and]
  rw [show (0x3ffffffffffff - (0x3ffffffffffff &&& 0xf)) = 0x3fffffffffff0 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffffff0 &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x3fffffffffff0 - 0x10) &&& compat_24 4) = 0x3feffffabbf80 by decide, orb_ok_24_1, Bool.true_and]
  rw [show (0x3fffffffffff0 - (0x3fffffffffff0 &&& 0x1b6c06db0)) = 0x3fffe493f9240 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffe493f9240 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0x3fffe493f9240 - 0x40) &&& compat_24 6) = 0x3fcfe48050000 by decide, orb_ok_24_2, Bool.true_and]
  rw [show (0x3fffe493f9240 - (0x3fffe493f9240 &&& 0x249009240)) = 0x3fffc003f0000 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffc003f0000 &&& (1 <<< 35)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 35) = 0x800000000 by decide, show ((0x3fffc003f0000 - 0x800000000) &&& compat_24 35) = 0x2bb10003d0000 by decide, orb_ok_24_3, Bool.true_and]
  rw [show (0x3fffc003f0000 - (0x3fffc003f0000 &&& 0xe8003a0000)) = 0x3ff1400050000 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ff1400050000 &&& (1 <<< 42)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 42) = 0x40000000000 by decide, show ((0x3ff1400050000 - 0x40000000000) &&& compat_24 42) = 0x2b31400050000 by decide, orb_ok_24_4, Bool.true_and]
  rw [show (0x3ff1400050000 - (0x3ff1400050000 &&& 0xff0000000000)) = 0x3001400050000 by decide]
  rfl
private lemma no_targets_24 : noTargetsOrbs orbs_24 = true := by decide
private lemma close_cls_24 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 24)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_24 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_24 vm_ok_24 comp_ok_24 auts_ok_24 nodup_24 root_col_24 orbs_ok_24 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_24 Pt]; decide)

-- Class 25 (ncands=50, norbs=6, nauts=8)
private def l4_25 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0xa44]
private def cands_25 : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x282,0x882,0x1082,0x1202,0x1802,0x414,0x1014,0x124,0x1024,0x184,0x484,0x1084,0x1104,0x1404,0x418,0x818,0x1018,0x128,0x228,0x1028,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0x980,0x1180,0x680,0x1280,0x1480,0x1880,0x1900,0x1600]
private def compat_25 (i : Nat) : Nat := (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x3fffffbfffffc else (if i < 2 then 0x317ff7ffdfefc else 0x3ff7fffdffb73)) else (if i < 4 then 0x3ff3fffbfe8d3 else (if i < 5 then 0x3fdfffefffd8f else 0x3fcfffdffb8c7))) else (if i < 9 then (if i < 7 then 0x3cfffeffffc2f else (if i < 8 then 0x37bffbffffa3b else 0x317ff7ffdf815)) else (if i < 10 then 0x1ddf7fffff887 else (if i < 11 then 0x27f5ffffff853 else 0x3ffbfffe6e7ff)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x3ff3fffb1a7f7 else (if i < 14 then 0x3feffff7b1fff else 0x3fcfffdf18fdf)) else (if i < 16 then 0x3f3fff7f85fff else (if i < 17 then 0x3afffdff477ff else 0x317ff7ff02efd))) else (if i < 21 then (if i < 19 then 0x2f6fdfff10fff else (if i < 20 then 0x1bfaffff0a7ff else 0x3ffabdf8ff7ff)) else (if i < 23 then (if i < 22 then 0x3ff5ebf8ffffb else 0x3ff05798feff7) else (if i < 24 then 0x3fefcf47fdfff else 0x3fdf3ec7fffef))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 0x3fcc5783fbfdf else (if i < 27 then 0x3ffc579bffffe else 0x3f3fc077f7fff)) else (if i < 29 then 0x3cff306ffffbf else (if i < 30 then 0x3afeb07eeffff else 0x37bde07dfff7f))) else (if i < 34 then (if i < 32 then 0x317c501bdfefd else (if i < 33 then 0x2fbdcb75fffff else 0x2f6c4713bffff)) else (if i < 35 then 0x1efe3ceefffff else (if i < 36 then 0x1ddc168bffdff else 0x1bf8159a7ffff)))) else (if i < 43 then (if i < 40 then (if i < 38 then 0x27f44399ffbff else (if i < 39 then 0x1bf2fffa7e7f7 else 0x27f1fff9febf3)) else (if i < 41 then 0x2f4fdfd7b9fdf else (if i < 42 then 0x1dcf7fcffbdcf else 0x273feb7ff7f7f))) else (if i < 46 then (if i < 44 then 0x212fd77f97efd else (if i < 45 then 0x18ffbcffeffbf else 0x105f76ffdfcbd)) else (if i < 48 then (if i < 47 then 0x107af5ff4fefd else 0x2135f3ffdfa7d) else (if i < 49 then 0x2725cfffbfbff else 0x18da3fff7fdff))))))
private def modes_25 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_25 : List (List Nat) := [[0xffffffffffff,0x33fcf19f4ba5f,0x3d7f563b96cb7,0x35d572c9daffd,0x3b6ad552ffed5,0x0,0x0],[0x3fffffffff,0xffc0fff3f9ff,0x33fcf19f4ba5f,0x3d7f563b96cb7,0x35d572c9daffd,0x3b6ad552ffed5,0x0]]
private def auts_25 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,5,6,7,9,8,11,10,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,2,1,3,5,4,6,7,11,10,9,8,12],[6,4,5,7,1,2,0,3,8,10,9,11,12],[6,5,4,7,1,2,0,3,10,8,11,9,12],[6,4,5,7,2,1,0,3,9,11,8,10,12],[6,5,4,7,2,1,0,3,11,9,10,8,12]]
private def chkMode_25 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x7fc 0xff800 0x3ffff00000 0xc00070180c 0x30003806030 0x4000001 0xfc00f80381c2 0x10d030884a000 0x2320c11000250 0x2505420190800 0x184a140200484 0x3ebfa864e572b badCols_25 m U b0 b1 b2
private def c25_0 : Cert := .s 0 0x808021312061 0x8cc1490a8800 0x453c8782841 [(2,.s 0 0x80308102a005 0x8443494a0840 0x4416818a825 [(16,.s 0 0x8020c0012025 0x18c22c1400040 0x10c5001102005 [(27,.c 0 0x1010025 0x1000040 0x8000005),(32,.c 0 0x1010025 0x101000040 0x100000005)]),(43,.s 0 0x61002025 0x80101080840 0x5100582845 [(37,.c 0 0x2001000025 0x2000000040 0x80001000005)]),(46,.s 0 0x40000100a005 0x40349400840 0x4014810a825 [(37,.c 0 0x2001000025 0x2000000040 0x400001000005)]),(48,.s 0 0x10a102a005 0x40494a0840 0x404818a825 [(49,.c 0 0x1000025 0x2000001000040 0x2000000000005)])]),(37,.c 0 0x4420010b0801 0x8600800a040 0x44021102861),(46,.c 0 0x48149000821 0x820170a040 0x44010830a801),(49,.s 0 0x808021312061 0x8c8149028800 0x403c8702841 [(48,.c 0 0x21130861 0x200004162a000 0x20000c8302841)])]
private def c25_1 : Cert := .s 0 0x40a100eb0841 0x208be8860a004 0x2001d2090a865 [(12,.s 0 0x21313061 0x2081e89009004 0x2401c00b0a045 [(30,.s 0 0x41811025 0x2001e0100b040 0x2081c0091a005 [(46,.c 0 0x400040803005 0xe41009040 0xc0190a025)]),(32,.s 0 0xc00181010001 0x1c0100b044 0x1d2011a025 [(43,.c 0 0x1c21002005 0x901011060 0x80500112025)]),(37,.s 0 0x42421018021 0x402000803044 0x4c040190a005 [(27,.c 0 0x402401010005 0x2000103040 0x409102025)]),(42,.s 0 0x40c21110021 0x400801203044 0x441680302005 [(23,.c 0 0x8a0210025 0x41c80101040 0x441400b00005)]),(47,.c 0 0x80002131a021 0x801c01001044 0x1e08b0a005)]),(18,.s 0 0xc0a081e10005 0x4e148640840 0x44169910825 [(34,.s 0 0xc0a480600005 0x4a148640860 0x44548800825 [(16,.s 0 0x80a4c0600005 0x8100650060 0x4508810025 [(42,.c 0 0x40400010021 0x40040 0x40400000001)])]),(35,.s 0 0xc00800810005 0x44948040840 0x44168910825 [(21,.c 0 0x840028010821 0x800800240040 0x444008a40841),(39,.c 0 0x440968010801 0x8800840040 0x48148900821)]),(36,.c 0 0x808041a10005 0x48108240860 0x41109810825)]),(24,c25_0),(30,.s 0 0x8040500861 0x2089c0042a004 0x2001e00902845 [(16,.s 0 0x8040810025 0x2009e00402040 0x2081c00912005 [(38,.c 0 0x440012025 0x4a40800040 0x84400802045)]),(19,.c 0 0x844000a025 0x8a00c80040 0x8040098a045),(38,.c 0 0xc4000a025 0x80a00020040 0x8440082a005),(46,.c 0 0x844000a025 0x8a00500840 0x40040090a845)]),(38,.s 0 0x802120210061 0x882c8002a004 0x4d08a0a045 [(33,.c 0 0x42023a025 0x840200220040 0x84440000a005),(42,.s 0 0x40420230021 0x880222044 0x44c80802005 [(37,.c 0 0x2420032005 0x42000000060 0x44420802025)])]),(42,.s 0 0x40a000ab2005 0x4a200700860 0x410a0902825 [(34,.s 0 0x40a4002b2005 0x4a200600860 0x40400802825 [(31,.s 0 0x8400212025 0x48000280840 0x40480082805 [(23,.c 0 0x40480000021 0x80000040 0x40400800001)])]),(35,.c 0 0x408000ab2005 0x48800200840 0x40820902825)]),(47,.s 0 0x800108890801 0x801e0040a044 0x1d2890a825 [(21,.s 0 0x800020212061 0x800808888800 0x1208a82841 [(34,.c 0 0x40029a001 0x800200a00840 0x80040880a821)])])]
private def c25_2 : Cert := .s 0 0xc481490b0020 0x2808a0500a044 0x20c094810a026 [(12,.s 0 0x8021c8811020 0x2802ac400a044 0x208090890b006 [(24,.s 0 0x8421c9001020 0x200020500b044 0x20c010810a026 [(16,.s 0 0x8020c1013020 0x204030d001040 0x28c21c8102002 [(2,.c 0 0x1010024 0x1001040 0x100004)]),(46,.s 0 0x40000100b004 0x4034d001040 0x4014810a024 [(37,.c 0 0x402001000000 0x1001040 0x400000100020)])]),(42,.c 0 0x402880812024 0x42a84001040 0x440000903006),(46,.c 0 0x40284400a004 0x2348801040 0xb0c90a024)]),(23,.s 0 0xc0a0408b0024 0x284a804008040 0x24c08009b8006 [(31,.c 0 0x8080890004 0x2040080008040 0x2048000908024)]),(31,.s 0 0x8081012024 0x2048101080040 0x2040180182004 [(15,.c 0 0x8081088004 0x2000180000040 0x2008101108024)]),(37,.s 0 0xc2009038002 0x400001022046 0x4c000810a024 [(19,.s 0 0x2000082006 0xc2001008040 0xc000110a026 [(27,.c 0 0x2001002006 0x9080042 0x8182024)])])]
private def c25_3 : Cert := .s 0 0x2801c2103a026 0x84434d4a1842 0x24c5dc808b804 [(0,c25_1),(18,.s 0 0xa421250024 0x4e14c600840 0x444549840806 [(20,.s 0 0x84a1cd000020 0xc08001850044 0x440148910026 [(35,.c 0 0xc08800810004 0x40948040060 0x48148910026)]),(31,.s 0 0x8481010024 0x40180040840 0x4c501800804 [(21,.c 0 0x80210820 0x40401240040 0x44481800800)]),(35,.s 0 0x44968000820 0x8800250044 0x44c108a10806 [(47,.c 0 0x800800210004 0x4100a40840 0x4928810824)]),(36,.c 0 0x808041a10006 0x40108240862 0x49109810824),(47,.s 0 0x800405610000 0x4100e40840 0x804529800820 [(2,.c 0 0x800421050024 0x800105400840 0x4508840804)])]),(20,c25_2),(21,.s 0 0x2c01c8022a002 0x44205281842 0x2045c2908b820 [(16,.s 0 0x1884212022 0x18c0401201042 0x18c5c8d802000 [(33,.c 0 0x800400212022 0x44001201042 0x844601002000)]),(23,.c 0 0x4020aa1862 0x18c0c04228002 0x1cc5480881840),(43,.c 0 0x4021281820 0x1c04202040 0x85c01083800)]),(23,.s 0 0x280bc20018024 0x84e044481840 0x2445c40889806 [(17,.s 0 0x200bc00020004 0x4a044400860 0x2045c40800824 [(29,.s 0 0x2820020024 0x1042804400840 0x1044000820804 [(39,.c 0 0x48800020800 0x8024000060 0x40820800820)])]),(31,.s 0 0x8480018024 0x1040080001840 0x104c400808804 [(19,.c 0 0x8480008024 0x40080080040 0x48400888004)]),(43,.s 0 0x6060891820 0x3c44400044 0x85c00881804 [(39,.c 0 0x8060890820 0x9c04000040 0x81c00890800)])]),(37,.s 0 0x2421038024 0x46008081840 0x4c44090a8806 [(13,.s 0 0x4024000b2006 0x46001001840 0x44429002826 [(43,.c 0 0x2420012024 0x6001081840 0x84401082804)])]),(39,.s 0 0x48169090820 0x9e0500a040 0x4c1dc808a802 [(17,.c 0 0x48141020800 0x9e05002040 0x41d68002820)])]
private def c25_4 : Cert := .s 0 0x84311130a1 0x8c1198e9800 0x5788d82881 [(21,.s 0 0x300430212021 0x284001ae9880 0x104699883881 [(35,.c 0 0x5008002b2001 0x84800849880 0x104028a038a1),(36,.c 0 0x1011811881 0x38001126b000 0x300008a12821),(46,.s 0 0x12008a1 0x41824b000 0x40040184a881 [(33,.s 0 0x110018a1 0x21120b000 0x40000020a881 [(34,.c 0 0x4002000a1 0x200200000 0x400400000081)])]),(49,.c 0 0x318108a1 0x200001126b000 0x2080288a0a881)]),(35,.s 0 0x8201120a1 0x809080e9800 0x404108983881 [(39,.s 0 0x4081088b0801 0x8880004a080 0x9289028a1 [(44,.c 0 0x908880881 0x18880006a000 0x108108902821)]),(44,.c 0 0x100800882081 0x84908069800 0x104108903821)]),(37,.s 0 0x202410112081 0x2840118e9800 0x44299838a1 [(44,.s 0 0x102001823001 0x840090a9880 0x1040009828a1 [(18,.c 0 0x11008a1 0x102001040000 0x106008900881)]),(46,.c 0 0x20010008a1 0x241814b000 0x40040194a881)]),(44,.s 0 0x109001883081 0x88109069820 0x104108d02821 [(31,.s 0 0x108181801001 0xc0010c9880 0x1041009808a1 [(13,.c 0 0x108001083081 0xc181001800 0x104100102821)]),(33,.s 0 0x108001083081 0x8201029800 0x100200102821 [(38,.c 0 0x10020a1 0x100201028000 0x104200002081)])]),(45,.s 0 0x84211130a1 0x20c109881800 0x5708d82881 [(15,.s 0 0x9401489081 0x208300c01800 0x721908821 [(38,.c 0 0x200401008081 0x204300800000 0x4521808021)]),(18,.c 0 0x8128c10821 0x208401440080 0x5509940881)]),(46,.s 0 0x8119001821 0x841154b080 0x400508942881 [(33,.c 0 0x80111018a1 0x861100b000 0x40040010a881)]),(49,.s 0 0x80311130a1 0x88119869800 0x388d02881 [(48,.c 0 0xa18308a1 0x200009802b000 0x2000001d0a881)])]
private def c25_5 : Cert := .s 1 0x1082b8c408000 0x1c2451a0a0 0x89499103080 [(0,c25_4),(1,.s 0 0x40212918a2 0x100c1464a002 0x1046198c3880 [(20,.s 0 0x8011183082 0x110ab15019000 0x1102308112022 [(18,.s 0 0x10a005010082 0x119840002 0x10a108910020 [(35,.c 0 0x1009000100a0 0x8808840000 0x108108910022)]),(23,.c 0 0x110a010091080 0x8814109020 0x1102000910022)]),(32,.s 0 0x91110918a0 0x108c3544b000 0x100520052822 [(38,.c 0 0x100435042082 0x901018022 0x104530052020)]),(36,.c 0 0x90110118a0 0x10801924b000 0x100000a52822),(37,.c 0 0x6001891882 0x10041104a002 0x1044388838a0),(39,.s 0 0x108411082082 0xa05818802 0x108638812820 [(18,.c 0 0x8250108a2 0x108411040002 0x108c0c800880)]),(49,.s 0 0x1000205010882 0x1164b002 0x100022861a820 [(23,.c 0 0x202118a2 0x1000014648002 0x1000010841880)])]),(11,.s 0 0xb815600880 0x278a100e68000 0x2700939800820 [(13,.s 0 0x1003b15000880 0x388891622000 0x110a328602820 [(34,.s 0 0xa10c6008a0 0x28a480622000 0x400508002820 [(33,.c 0 0x408200220880 0x208400202000 0x6000028a0)]),(46,.c 0 0xa115000880 0x408a11602000 0x402108202820)]),(31,.s 1 0x2000180048000 0x18488a0 0x81a00880 [(34,.c 0 0x8100a00880 0x8400248020 0x580800820)]),(33,.s 0 0x2000102208a0 0x208601228000 0x408431008820 [(44,.c 0 0x8001200880 0x108200228000 0x100201000820)]),(34,.c 0 0xa10c6008a0 0x28a400668000 0x400508848820)]),(17,.s 0 0x109415022080 0x2004b09c20000 0x210c538902020 [(21,.c 0 0x2101005222080 0xe31020020 0x2104438a02020),(37,.c 0 0x4311020a0 0x102011020000 0x106408902080)]),(18,.s 0 0x84311500a0 0x708995600000 0x704508b40080 [(36,.c 0 0x109101210080 0x208011840000 0x300108a10020),(37,.c 0 0x24210500a0 0x702018800000 0x704401940080)]),(19,.s 0 0x841118a080 0x308b95600000 0x30052830a020 [(23,.s 0 0x10a4302800a0 0x20a804e08000 0x380430900020 [(31,.c 0 0x84003880a0 0x108080200000 0x100400908020)]),(37,.c 0 0x41118a080 0x382011000000 0x10242810a020),(43,.c 0 0x108431082080 0x8915600020 0x180520302020)]),(21,.s 0 0x2001c1500b080 0x180299211020 0x2504c00a1a020 [(29,.c 0 0x2200021203020 0x80a05009080 0x2204a04a02080),(45,.c 0 0x2014002120a0 0x204005209000 0x5609803080)]),(23,.s 0 0x201cb41000a0 0x138a890018000 0x150e420910020 [(12,.s 0 0x2501014801080 0x282890019000 0x2502820918020 [(34,.c 0 0x24800110a0 0x282084008000 0x680400801080)]),(22,.c 0 0x20004204100a0 0x380010408000 0x2700410800080)]),(38,.s 0 0x481500a080 0x382b91010000 0x10632801a020 [(34,.c 1 0x108230c008000 0x40401a0a0 0x280488002080)])]
private def c25_6 : Cert := .s 0 0x4e060691820 0x18a410668005 0x544450881807 [(20,.s 0 0x2f020c0810024 0x8420d4049001 0x27c0004908007 [(17,.s 0 0x10a040820004 0x42854000001 0x148004900025 [(48,.c 0 0x100054800005 0x2000850020000 0x2100800900025)]),(19,.s 0 0x84a040188020 0xb0a894000005 0x140004908027 [(43,.c 0 0x108050880005 0x8a814000000 0x102804900025)]),(35,.s 0 0x908040810025 0x848800049000 0x1c0800918007 [(46,.c 0 0x40840108021 0x8800041004 0x448000908005)]),(39,.s 0 0x3080d0810020 0x2c0094048001 0x148004910003 [(46,.c 0 0x48040108021 0x8014040000 0x440004908001)])]),(26,.s 0 0xa440600b1820 0xb00414068004 0x5444508c1806 [(21,.s 0 0x300430271022 0x1ac0004228802 0x1dc4410841800 [(19,.c 0 0x300430280022 0xac0004208002 0x9c0430800020)]),(39,.s 0 0x108434010020 0xc80500e8800 0x540460880822 [(45,.c 1 0x404848000 0x40064098820 0x240040880800)]),(43,.c 0 0x100470011024 0x4054881800 0x184400880804),(48,.c 0 0x2300420030026 0x2000540a9802 0x2504450881804)]),(31,.s 0 0x108000251024 0x48480009001 0x144400a48005 [(11,.s 0 0x48080200820 0x108400248005 0x140400800825 [(48,.c 0 0xa00821 0x2100400208004 0x2100480800805)]),(19,.c 0 0x108000a80005 0x48400208020 0x140480800025),(49,.c 0 0x8000a10025 0x2048000249000 0x2040080808005)]),(35,.s 0 0x108020a10025 0x4c840289800 0x5c4040881807 [(17,.c 0 0x108000a20005 0x4c840200800 0x144060800825),(18,.s 0 0x840860000822 0x900000250007 0x544800a10805 [(39,.c 0 0x40860010821 0x108800040000 0x548040800803)]),(47,.c 0 0x900000211005 0x4800889800 0x104020a90825)]),(36,.s 0 0x49050001820 0x188010279005 0x140040a10827 [(45,.s 0 0x201000218024 0x240040241801 0x41040808805 [(39,.c 0 0x48040010821 0x208000848000 0x241040800801)]),(47,.c 0 0x100010211025 0x800010849800 0x901000a00805)]),(45,.s 0 0xa420618025 0x24a040681800 0x44440889805 [(18,.c 0 0x4a060610821 0x20a400640004 0x44440840805)]),(47,.s 0 0x800020891820 0x900410048005 0x104410c81805 [(21,.s 0 0x804000a81800 0x100410248001 0x104430881821 [(16,.c 0 0x400210021 0x800010241000 0x804400800001)])]),(49,.s 0 0xa060618025 0x10ca010641800 0x10c0000818807 [(17,.c 0 0xa070600025 0x104a000620800 0x1040010800805)])]
private def c25_7 : Cert := .s 0 0x908021212025 0x8c81490e9800 0x145148783805 [(31,.s 0 0x108081203005 0x204c1010c9000 0x2144100382025 [(11,.c 0 0x108001202025 0x1048101048800 0x1140180202805),(16,.s 0 0x48101011021 0x8081243004 0x44100342005 [(48,.c 0 0x1213025 0x2000081001000 0x2004000302005)])]),(33,.s 0 0xd080012b2005 0x84c241001800 0x144060303825 [(15,.s 0 0x8061209025 0xa08201101800 0xe04000308805 [(19,.c 0 0x808041288005 0xb08201000000 0x300020308025),(44,.s 0 0x108041201025 0x808001109800 0x900200300805 [(38,.c 0 0x1008021 0x100201000000 0x104000008001)])]),(45,.s 0 0x8021213025 0x24c041081800 0x44240282805 [(20,.c 0 0x48041091001 0x208201003004 0x240040102025)])]),(37,.s 0 0x302000032005 0x2c40090a9800 0x144021183825 [(18,.s 0 0x42001110801 0x700001040004 0x740028100825 [(38,.c 0 0x302000010005 0x244001040000 0x144029000025)]),(46,.c 0 0x2001003005 0x40009109820 0x440000102825)]),(45,.s 0 0x48169011821 0x20800124b004 0x4514874a805 [(19,.c 0 0x806120a025 0x248109080000 0x4010878a005)]),(46,.c 0 0x40800120a005 0x48149041820 0x4014870a825),(48,.s 0 0x61031821 0x210000922b004 0x2105040702805 [(19,.c 0 0x100041282005 0x9408000 0x100028302025)])]
private def c25_8 : Cert := .s 0 0x2f0b085202004 0x8cc1490e9800 0x2744168383824 [(0,c25_7),(1,.s 0 0x2102005212006 0x441490c9802 0x2144168383824 [(22,.c 0 0x2100021012026 0x401490c8802 0x2140148482804),(33,.s 0 0x108021212026 0x44041089802 0x14c240283804 [(20,.s 0 0x108001012026 0x40241081002 0x148040183004 [(15,.c 0 0x108241001024 0x8001089000 0x100200180006)])]),(36,.c 0 0x108001212026 0x40149049802 0x149148203804),(39,.c 0 0x4014d090802 0x10800104a002 0x148168182820)]),(16,.s 0 0x4a14d011020 0x2288201243004 0x2245148702024 [(31,.c 0 0x8001253024 0x2048181001000 0x2044100342004),(47,.c 0 0x800001252024 0x80030d401000 0x5108343004)]),(22,.c 0 0x2f00061002024 0x8c01090e8800 0x2740108482804),(33,.s 0 0xf08061202024 0x84c0010a9800 0x744200283804 [(20,.c 0 0xf08041082004 0x848001129020 0x74020010a024)])]
private def r25_0 : Cert := .s 0 0x10a430612025 0xce1486e9800 0x144558183807 [(6,c25_3),(7,c25_5),(23,c25_6),(24,c25_8),(26,.s 0 0x308414212006 0x2c41482e9802 0x14c578183824 [(46,.c 0 0x408410242004 0x4814c209800 0x40558143824),(47,.s 0 0x900410242004 0x410c289800 0x1045381c3824 [(16,.c 0 0x800404052004 0x800118201020 0x4500342024)]),(49,.s 0 0x8014212006 0xc0148269802 0x48178103824 [(48,.c 0 0x2000020233024 0x5c029800 0x2000058302806)])]),(31,.s 0 0x108400212025 0x4c1002c9800 0x144580083805 [(20,.s 0 0x108080003005 0x20481000c9000 0x2140100182025 [(16,.s 0 0x48100011021 0x8080043004 0x40100142005 [(48,.c 0 0x80012025 0x2000080001000 0x2000000102005)])]),(49,.c 0 0x800021a025 0x1048100241800 0x104018000a805)]),(33,.s 0 0xe440600b1802 0xb00610022007 0x144450183825 [(15,.s 0 0xe00400208007 0x204250281802 0x4470189825 [(39,.s 1 0x200088000 0x60108823 0x8210100803 [(34,.c 0 0x600040080803 0x208600008002 0x8440008821)]),(44,.s 0 0x900040200027 0x804000089802 0x104200281805 [(20,.c 0 0x800040088007 0x900200001002 0x100000109025)])]),(21,.s 0 0xf00410222003 0x244200281802 0x144430083821 [(16,.c 1 0x610001000 0x10213021 0xa00200202003)]),(39,.c 0 0x6400400b0803 0x308610002002 0x148470102821)]),(35,.s 0 0x100820212025 0xc49480e9800 0x144148383807 [(39,.s 0 0x4481480b0820 0x10882000a001 0x1c0168102823 [(18,.c 1 0x800140020 0x440968010801 0x40148100823)]),(46,.c 0 0x40080020a005 0x40948041800 0x4014830a825),(47,.s 0 0x804128091820 0x90080020a005 0x104108383805 [(18,.c 0 0x900800210005 0x4908040800 0x104128310825)])]),(36,.s 0 0xa40148030823 0xb08010263006 0x149148202805 [(15,.s 0 0x8150001823 0x308010209004 0x301100200807 [(47,.c 0 0x900010201005 0x110009820 0x101100200825)]),(43,.c 0 0x108010213025 0x88150001800 0x101140202805)]),(45,.s 0 0x4e168691820 0x20a40060a005 0x4454818b805 [(18,.c 0 0x4a168610821 0x20a400640004 0x44548140805)]),(46,.c 0 0x40a40060a005 0x4a158641800 0x4054810a825),(47,.s 0 0x900410602005 0x41086c9800 0x104538183825 [(16,.c 0 0x800100210021 0x800418043004 0x4500742005)]),(49,.s 0 0x200a02061a024 0x4a158641801 0x20c014810a807 [(17,.c 0 0x4a140620801 0x200a018602004 0x2040160102825)])]
private def c25_9 : Cert := .s 0 0x421140a80841 0x28ec1608404 0x18521908c45 [(25,.s 0 0x800402008405 0x4142080840 0x4560188805 [(21,.s 0 0x402208001 0x1800000200c40 0x1c00420008c01 [(19,.c 0 0x800402008401 0x2280040 0x420288001),(38,.c 0 0x800420200401 0x4000208040 0x4422008001)]),(39,.c 0 0x400142080801 0x8402008040 0x8560108801),(46,.c 0 0x400142000801 0x402008444 0x540108c05),(49,.c 0 0x800142000c01 0x2000002008044 0x2000160108805)]),(37,.s 0 0x22401008005 0x24001880840 0x14420988805 [(46,.c 0 0x22401008005 0x30001100840 0x410400908805)]),(38,.c 0 0x820441208405 0x24bc0a00040 0x14521808045),(47,.s 0 0x801101880841 0x820a01608004 0x30120b08845 [(34,.c 0 0x820400208005 0x20300680840 0x10500888805)]),(49,.s 0 0x80e1208005 0x1008200700c40 0x1010001908c05 [(32,.c 0 0x8021008405 0x8181400840 0x10100108845)])]
private def c25_10 : Cert := .s 0 0x82aca3000404 0x6094b040841 0x44c568800c05 [(16,.s 0 0x84a400700401 0x28803650044 0x64c0b910005 [(30,.c 0 0x20843810005 0x28c03040440 0xd400d10405),(31,.s 0 0x60180200001 0x28001a50444 0x4c101910405 [(34,.s 0 0x60480200001 0x28000250444 0x4c400810405 [(32,.c 0 0x180010001 0x480040040 0x500000001)])]),(32,.c 0 0x820903010401 0x28c03040044 0xd500510005),(36,.c 0 0x808001a10405 0x68008240040 0x61009810005)]),(20,.s 0 0xc609cb000001 0x28803840444 0x48148900405 [(37,.c 0 0x402001800005 0x62008040040 0x60009900005)]),(21,.s 0 0x4218a3200001 0x860803040840 0x844008a00801 [(10,.s 1 0x4408840440 0x4010a0240041 0x480ba00001 [(11,.s 0 0x20028a00c01 0x60c01240040 0x441c89800801 [(25,.c 0 0x200c01 0x240040 0x2000801)])]),(34,.c 0 0x6008a200801 0x820400240040 0xc44408800801)]),(22,.c 0 0x860149000c01 0x20421440044 0x440568840805),(36,.c 0 0x808009800405 0x68141040840 0x61148800805)]
private def c25_11 : Cert := .s 1 0x10906a8000400 0x4802882b2041 0x30823202041 [(11,.s 0 0x4218a3202041 0x18e0a0b000800 0x1850000a02841 [(10,.s 0 0x20a22441 0xe0a8b220800 0x461803802841 [(34,.s 0 0x460088220801 0x20600202440 0x5040a802c01 [(43,.c 0 0x200c01 0x400200040 0x80400000801)]),(40,.c 0 0x40829000c01 0x10881220040 0x451008200841)]),(17,.s 0 0x41028220801 0x2000e00222040 0x2050c0a802801 [(24,.c 0 0x41029020801 0x2000201222040 0x2050008202801),(41,.c 0 0x60000220801 0x21620202040 0x41428802801)]),(34,.c 0 0xc20480202001 0xe0208200840 0xd040a802801)]),(23,.s 1 0x2405c80820000 0xa0030441 0x424000a00041 [(19,.c 1 0xca0000400 0x880880041 0x20020a00041)]),(36,.s 1 0x91008000000 0x80008212441 0x810001222041 [(48,.c 0 0x20001232041 0x20009000000 0x1000202041)]),(47,.s 0 0x820c23002001 0x20a03290040 0x4428292001 [(40,.c 0 0x800421090001 0x810801200040 0x14428200041)])]
private def c25_12 : Cert := .s 0 0x4208430b0801 0x28a03c02444 0x98040902c05 [(34,.s 0 0x4200420b0801 0x28602402444 0xc440802c05 [(40,.s 0 0x4000400b0801 0x8440400444 0x18400000c05 [(38,.c 0 0x400030405 0x10040020040 0x14440000005)]),(43,.s 0 0x20440012405 0xa4040880840 0x4402c82845 [(39,.c 0 0x20042890801 0x28402002040 0x88400812801)])]),(36,.s 0 0x21041810801 0x28040002444 0x98001812c05 [(17,.s 0 0x20041820801 0x28040002444 0x9001802c05 [(40,.c 0 0x1041020801 0x8001020444 0x18040000c05)])]),(38,.s 0 0x20843012401 0xa0a03020044 0x84040822005 [(40,.s 0 0x41030401 0x10001020044 0x14040000005 [(35,.s 0 0x40020041 0x10800030004 0x14000010045 [(10,.c 0 0x40000441 0x10840000000 0x14000000041)])])]),(49,.s 0 0x43030801 0x8203c02444 0x98040902c05 [(48,.c 0 0x43030801 0x2000003c02044 0x2000040902805)])]
private def c25_13 : Cert := .s 0 0x428c230b2404 0xa0b8b800841 0xd520d02c45 [(15,c25_9),(18,c25_10),(21,c25_11),(30,c25_12),(37,.s 0 0x22001110841 0xb0421022004 0x14428902845 [(19,.s 0 0x22421002005 0x60009080040 0xd0428182005 [(23,.s 0 0x2420080005 0x62000100040 0x60420900005 [(43,.c 0 0x22420000005 0x20000880040 0x80420980005)])]),(42,.s 0 0x42001130801 0x10421022044 0x454420902805 [(41,.c 0 0x402420032005 0x62000100840 0x64420902805)]),(46,.c 0 0x22401002005 0x30009100840 0x410400902845)]),(40,.s 0 0xc081010b0841 0x8184a9000004 0x15520500845 [(10,.s 0 0x4409880b0801 0xc81400440 0x50529100c01 [(36,.c 0 0x40109030c01 0x10001020040 0x51108000801),(38,.c 1 0x104a8000400 0x188030041 0x10921000041)]),(35,.s 0 0xc481080b0801 0x808800000044 0x50928100805 [(38,.c 0 0x800800030005 0x44908000040 0x54128010005)]),(42,.s 0 0x4480011b0801 0x18401400044 0x514a0100805 [(38,.c 0 0x481030005 0x44080000040 0x54421000005)])]),(42,.s 0 0x4608031b0801 0x28e23402444 0x4c420902c05 [(31,.s 0 0x60401190001 0x28001802444 0x48480902405 [(11,.c 0 0x60081000801 0x28401002444 0x48400802c05),(38,.c 0 0x480012405 0x60081000040 0x64401802005)]),(36,.c 0 0x60001030801 0x28001802444 0x49000802c05)]),(47,.s 0 0x820c23002005 0x20b03c90840 0x5520992805 [(27,.s 0 0x20c03092005 0x820803500840 0x804408102805 [(36,.c 0 0x800001012005 0x820009000840 0x21008002805)])]),(49,.s 0 0x103830841 0x882ab002404 0x8120d02c45 [(48,.c 0 0x3832005 0x1000003500840 0x10000a8902805)])]
private def c25_14 : Cert := .s 0 0x30823312440 0xe494b0e8800 0x4551c8382840 [(1,.s 0 0x30023352440 0x6494f488800 0x54148bc2842 [(33,.c 0 0x64061290c00 0x2064020a040 0x4440118a802),(34,.s 0 0x40025a402 0x4414c680842 0x5454a8ca800 [(41,.c 0 0x64148290c00 0x2044464a040 0x445088ca802)]),(36,.s 0 0x1001218402 0x60148240842 0x70149818c00 [(13,.c 0 0x60149010c02 0x1202042 0x61148202800)])]),(22,.s 0 0x60169030c00 0x10401462040 0x470548842800 [(15,.c 0 0x420140880800 0x20441408440 0x10521808c00),(19,.s 0 0x60161080400 0x30401402040 0xd0548082000 [(23,.c 0 0x20460080400 0xe0000400040 0xc0420800400)]),(43,.c 0 0x20161810800 0x20401402440 0x80500812c00)]),(23,.s 0 0x24060a90c40 0xa0cc4368000 0x4854009e8840 [(42,.s 1 0x5c84140000 0x8a4890c40 0x5000ba0840 [(46,.c 0 0x20004300c00 0x60c00240040 0x440c00900c00)])]),(26,.s 0 0x30021352440 0x6414d088800 0x4d41483c2840 [(17,.s 0 0x10061222400 0x6010d020840 0x74148302800 [(34,.c 0 0x60140220c00 0x10404222040 0x74548002800)]),(34,.s 0 0x30440252400 0x6414c280840 0x4d45080c2800 [(15,.c 0 0x424140280800 0x20444208440 0x14500008c00)])]),(33,.c 0 0x4640412b0800 0x2064020a440 0x4442110ac00),(34,.s 0 0x4204402ba400 0x64148240840 0x5450a00ac00 [(31,.s 0 0x30400212400 0x641002c0840 0x54580082800 [(15,.c 0 0x24180280800 0x20400208440 0x14500088c00)]),(43,.c 0 0x24142290800 0x20440202440 0x84500082c00)])]
private def r25_1 : Cert := .s 0 0x8461ce0b0802 0x2801e8042a046 0x20d5d4818a804 [(0,c25_13),(10,c25_14),(18,.s 0 0xc0b087800006 0x868148040840 0x464149d00806 [(16,.s 0 0x80a087810006 0x8601c8040042 0x6d149d00004 [(21,.c 0 0x841487200002 0x20800250042 0x864c09810000),(34,.s 0 0x80a486010006 0x8601c0040042 0x6c548800004 [(22,.c 0 0x800400050006 0x860140400042 0x60548840004)]),(35,.c 0 0x808840810004 0x44908040040 0x4c108910006)]),(21,.c 0 0x4618a6200800 0x820401240042 0x844c0f800802),(29,.s 0 0x822823040004 0x64907400840 0x44120840806 [(39,.c 0 0x8107800802 0x68801040040 0x60920800802)]),(34,.s 0 0xa486400006 0x68148440840 0x464548800806 [(47,.c 0 0x800406040004 0x820100400840 0x24508840804)]),(35,.c 0 0xc08808800004 0x44940040840 0x4c148900806)]),(21,.s 1 0x2001cac008000 0x4102068b8840 0x102aaa00842 [(13,.s 1 0x2001eac000040 0x4002042b2042 0x200ab202002 [(11,.s 0 0xc60883220802 0x2001604202042 0x2061c2b002800 [(43,.c 0 0xa1007200800 0x20c00202040 0x80c21002800)]),(38,.s 0 0x24006212040 0x8a0e81220002 0x884429022042 [(42,.c 1 0xea4000040 0x204232042 0x200a3202002)])]),(24,.s 0 0x4010a12b0802 0x204420c228042 0x20d4009098800 [(47,.c 0 0x805021080840 0x810005218000 0x14208290840)]),(38,.s 0 0x8c04a0220002 0x20a06238042 0x8e4c0a818000 [(40,.c 0 0x840ca0038002 0x810084220042 0x54c08208000)]),(41,.s 0 0x4e04002b8000 0x820204a00842 0x8c14a0808802 [(27,.c 0 0xc200002b0802 0x21404200040 0x801408000802)])]),(23,.s 0 0xc03cc00b8004 0x18c20c4500840 0x10c5c00908804 [(1,.s 0 0x200bc20018004 0x4e044480840 0x2045c40888806 [(20,.c 0 0x2a840098004 0x104a004100040 0x1060800918006),(41,.s 0 0x2b020018004 0x4e044480840 0x64040898806 [(34,.c 0 0x2a444018004 0x64040480840 0x4c400888806)])]),(29,.s 0 0x84a020080800 0x282a804408044 0x2064800888804 [(17,.s 0 0x22820020004 0x1042804400840 0x1064020800804 [(39,.c 0 0x68800020800 0x8024000040 0x60820800800)]),(43,.c 0 0x2a824000004 0x24800c80840 0x8c020880804)]),(39,.s 1 0x81c04108000 0x4080048b8040 0x880c0900040 [(11,.c 1 0x481c00828000 0x800c4028840 0x408004800840)]),(41,.s 0 0xc620c01b0800 0x8824c4408044 0xe4400908804 [(36,.c 0 0x21040038004 0x8e0040000840 0x8c1000808804)])]),(24,.s 0 0x2c451e90a0002 0x808205438046 0x20dc148198004 [(11,.s 0 0xc411e9020802 0x80820542a046 0xd814800a804 [(37,.s 0 0xc2009020802 0x102a046 0xd002800a804 [(46,.s 0 0x42009000800 0x10001002044 0x450008002804 [(15,.c 0 0x402001008004 0x2000000840 0x10001008804)])]),(48,.c 0 0x240108102a006 0x45400842 0x200106800a804)]),(13,.s 0 0xc0b0a5012004 0x284c349480040 0x24c51e8182006 [(17,.c 0 0xb005022004 0x2044349420040 0x204c168102004)]),(37,.c 0 0x4820010b0006 0x46008008040 0xd4029108006)]),(29,.s 0 0x80a00602a006 0x8443004a0842 0x5c12008a804 [(35,.s 0 0x8041200a0842 0x80880002a006 0x9c100082844 [(42,.s 0 0x408000a0802 0x8000002046 0x58820002804 [(38,.c 0 0x800022006 0x44000000042 0x54820002004)])]),(41,.s 0 0x828020022004 0x64304480840 0xcc120082806 [(15,.c 0 0x82a020008004 0x80e304480840 0x24100088806),(37,.s 0 0x22020002004 0x64000080840 0xc4020082806 [(17,.c 0 0x2020022004 0x62000000840 0x64020002804)])]),(43,.c 0 0xa022082004 0x6106400840 0x8c120002804),(48,.c 0 0x200000602a006 0x40004a0842 0x200402008a804)]),(39,.s 0 0x408c820ba000 0x60bce000840 0xe854810a802 [(36,.s 0 0x900003a000 0x68148000840 0xe114800a802 [(40,.c 0 0x41148020802 0x8000038042 0x58148018800)]),(40,.s 0 0x4084800b8002 0x401cc000842 0x58548108800 [(35,.c 0 0x4180000b0840 0x48948008000 0x50148100842)])]),(41,.s 0 0xc621c80b0800 0x8036c440a044 0xe150810a806 [(38,.s 0 0x8621c4030002 0x80068002a046 0x6454800a004 [(43,.c 0 0x22444012004 0x24140000040 0x84500002004)])]),(46,.c 0 0x402c0200a004 0x42b4e400840 0x5054810a804)]
private def r25_2 : Cert := .s 0 0x9034b6022007 0x8c0348060a02 0x544578002a05 [(19,.s 0 0x84a148080200 0x90a6b4402005 0x15053a002205 [(1,.s 0 0x4a146480000 0x118438402204 0x150570082006 [(33,.c 0 0x108470082006 0x40000000202 0x148630002004)]),(43,.c 0 0x10a436402005 0x8140480200 0x180570082005)]),(22,.c 0 0xc40140420801 0x110438442204 0x1d0570042807),(39,.s 0 0x491de000a00 0x188430062001 0x540568002a03 [(33,.c 0 0x440040020803 0x108430002202 0x148670002801),(40,.s 0 0x109494020002 0x40148020a03 0x158570000801 [(46,.c 0 0x48154000801 0x18418000200 0x450540000801)])]),(40,.c 0 0x8431c4020803 0x910438020206 0x554570000805)]
private def r25_3 : Cert := .s 0 0x84014a020813 0x2b00410022006 0x25c0548002915 [(29,.c 0 0x800022022105 0x12c0102000810 0x1040120002817)]
private def r25_4 : Cert := .c 0 0x302400002007 0x2c0018000812 0x5c0420002815
private def r25_5 : Cert := .c 0 0xe4002005 0x1040158000810 0x1040120002817
private def orbs_25 : List (Nat × Nat × Cert) := [(5,0x5028,r25_0),(6,0x1b180c0,r25_1),(9,0x3c0000c0600,r25_2),(25,0x2420100,r25_3),(37,0xe83a00000000,r25_4),(49,0x3000000000000,r25_5)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_25 : checkModesOk l4_25 cands_25 modes_25 badCols_25 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_25 : checkVmCompatOk cands_25 0x3 0x7fc 0xff800 0x3ffff00000 0xc00070180c 0x30003806030 0x4000001 0xfc00f80381c2 0x10d030884a000 0x2320c11000250 0x2505420190800 0x184a140200484 0x3ebfa864e572b compat_25 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_25 : checkCandsComplete l4_25 cands_25 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_25 : checkAutsOk l4_25 cands_25 auts_25 orbs_25 = true := by decide
private lemma nodup_25 : cands_25.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_25 : chkMode_25 0 (((1 <<< cands_25.length) - 1) - (((1 <<< cands_25.length) - 1) &&& foldOrbs orbs_25 0)) 0xb0843022258e 0x240bcc620813 0x14d57810281d = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_0 : checkCertG chkMode_25 compat_25 0x20 0x3fcfffdffb8c7 6 r25_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_1 : checkCertG chkMode_25 compat_25 0x40 0x3cfffefffac07 6 r25_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_2 : checkCertG chkMode_25 compat_25 0x200 0x1ddf7fe4e2807 6 r25_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_3 : checkCertG chkMode_25 compat_25 0x2000000 0x3fc0578022917 6 r25_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_4 : checkCertG chkMode_25 compat_25 0x2000000000 0x27c0438002817 6 r25_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_25_5 : checkCertG chkMode_25 compat_25 0x2000000000000 0x10401fc002817 6 r25_5 = true := by decide
private lemma orbs_ok_25 : checkOrbsG chkMode_25 compat_25 ((1 <<< cands_25.length) - 1) orbs_25 = true := by
  change checkOrbsG chkMode_25 compat_25 0x3ffffffffffff [(5,0x5028,r25_0),(6,0x1b180c0,r25_1),(9,0x3c0000c0600,r25_2),(25,0x2420100,r25_3),(37,0xe83a00000000,r25_4),(49,0x3000000000000,r25_5)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffffff &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0x3ffffffffffff - 0x20) &&& compat_25 5) = 0x3fcfffdffb8c7 by decide, orb_ok_25_0, Bool.true_and]
  rw [show (0x3ffffffffffff - (0x3ffffffffffff &&& 0x5028)) = 0x3ffffffffafd7 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffafd7 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0x3ffffffffafd7 - 0x40) &&& compat_25 6) = 0x3cfffefffac07 by decide, orb_ok_25_1, Bool.true_and]
  rw [show (0x3ffffffffafd7 - (0x3ffffffffafd7 &&& 0x1b180c0)) = 0x3fffffe4e2f17 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffe4e2f17 &&& (1 <<< 9)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 9) = 0x200 by decide, show ((0x3fffffe4e2f17 - 0x200) &&& compat_25 9) = 0x1ddf7fe4e2807 by decide, orb_ok_25_2, Bool.true_and]
  rw [show (0x3fffffe4e2f17 - (0x3fffffe4e2f17 &&& 0x3c0000c0600)) = 0x3fc3ffe422917 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fc3ffe422917 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0x3fc3ffe422917 - 0x2000000) &&& compat_25 25) = 0x3fc0578022917 by decide, orb_ok_25_3, Bool.true_and]
  rw [show (0x3fc3ffe422917 - (0x3fc3ffe422917 &&& 0x2420100)) = 0x3fc3ffc002817 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fc3ffc002817 &&& (1 <<< 37)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 37) = 0x2000000000 by decide, show ((0x3fc3ffc002817 - 0x2000000000) &&& compat_25 37) = 0x27c0438002817 by decide, orb_ok_25_4, Bool.true_and]
  rw [show (0x3fc3ffc002817 - (0x3fc3ffc002817 &&& 0xe83a00000000)) = 0x31405fc002817 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x31405fc002817 &&& (1 <<< 49)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 49) = 0x2000000000000 by decide, show ((0x31405fc002817 - 0x2000000000000) &&& compat_25 49) = 0x10401fc002817 by decide, orb_ok_25_5, Bool.true_and]
  rw [show (0x31405fc002817 - (0x31405fc002817 &&& 0x3000000000000)) = 0x1405fc002817 by decide]
  rfl
private lemma no_targets_25 : noTargetsOrbs orbs_25 = true := by decide
private lemma close_cls_25 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 25)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_25 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_25 vm_ok_25 comp_ok_25 auts_ok_25 nodup_25 root_col_25 orbs_ok_25 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_25 Pt]; decide)

-- Class 26 (ncands=50, norbs=14, nauts=2)
private def l4_26 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0x984]
private def cands_26 : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x282,0x1082,0xa02,0x1202,0x1802,0x414,0x1014,0x224,0x1024,0x244,0x1044,0x604,0x1204,0x1404,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x288,0x488,0x1088,0x1108,0x608,0xa08,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0xa40,0x1240,0x1840,0x680,0x1280,0x1480,0x1600,0x1a00]
private def compat_26 (i : Nat) : Nat := (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x3e7ffeffefffc else (if i < 2 then 0x33fff7fffff7c else 0x3ff7fffdffaf3)) else (if i < 4 then 0x3ff3fffbfe953 else (if i < 5 then 0x3fdfffeffdc8f else 0x3fcfffdffb947))) else (if i < 9 then (if i < 7 then 0x39fffdffffc2f else (if i < 8 then 0x33fff7ffff915 else 0x1fbfbfffff8ab)) else (if i < 10 then 0xb5f7fffbf807 else (if i < 11 then 0x1ef5ffffff853 else 0x3ffbfffe5e7ff)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x3ff3fffb2a7f7 else (if i < 14 then 0x3fdfffef91fef else 0x3fcfffdf28fdf)) else (if i < 16 then 0x3f3fffbf85fff else (if i < 17 then 0x3e7ffeff22ffe else 0x2dffdfff157ff))) else (if i < 21 then (if i < 19 then 0xb5f7fff00dff else (if i < 20 then 0x27faffff0a7ff else 0x3ffadbf8ff7ff)) else (if i < 23 then (if i < 22 then 0x3ff5bf78ffffb else 0x3ff066d8feff7) else (if i < 24 then 0x3fefefc7fffff else 0x3fdf1d87fdfef))))) else (if i < 37 then (if i < 31 then (if i < 28 then (if i < 26 then 0x3fcc66c3fbfdf else (if i < 27 then 0x3f3f1c2ff7fff else 0x3ebdbe3dfffff)) else (if i < 29 then 0x3e7c661befffe else (if i < 30 then 0x39ff11affffbf else 0x35fed1fefffff))) else (if i < 34 then (if i < 32 then 0x33fc60dbfff7d else (if i < 33 then 0x3fec66d3fffff else 0x2dfe19aedffff)) else (if i < 35 then 0x1fbd1d2dffeff else (if i < 36 then 0xb5c048bbfdff else 0x27f842da7ffff)))) else (if i < 43 then (if i < 40 then (if i < 38 then 0x1ef42659ffbff else (if i < 39 then 0x27f2fffa7e7f7 else 0x1ef1fff9febf3)) else (if i < 41 then 0x3fcfefd7fbfdf else (if i < 42 then 0xb4f7fcfb9dcf else 0x1e3fbf3ff7eff))) else (if i < 46 then (if i < 44 then 0xa1f7ebfa7dfe else (if i < 45 then 0x1e35fe7fefbfe else 0x21ffd9ffdffbf)) else (if i < 48 then (if i < 47 then 0x15f75ffbfd3d else 0x21faf3ff7ff7d) else (if i < 49 then 0x15a5fff1fdff else 0xa153fffbf8ff))))))
private def modes_26 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_26 : List (List Nat) := [[0xffffffffffff,0x36fcf25f6bb5f,0x3b7f64bba6d37,0x1bd535c9b8ffd,0x2f5a5e8affdc6,0x0,0x0],[0x3fffffffff,0xffc0fff1f8ff,0x36fcf25f6bb5f,0x3b7f64bba6d37,0x1bd535c9b8ffd,0x2f5a5e8affdc6,0x0]]
private def auts_26 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,5,7,6,8,9,11,10,12]]
private def chkMode_26 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x7fc 0xff800 0x3ffff00000 0xc00070180c 0x30003806030 0x1c001c018001 0xe000e00000c2 0x10100800000 0x36e0e2506a350 0x1a052401a0800 0x214a408200504 0x3dbf9924d56ab badCols_26 m U b0 b1 b2
private def c26_0 : Cert := .s 0 0x80f0c0e83900 0x21a00c62a0a8 0x2142089a1921 [(14,.s 1 0x1304108189 0x20a00c62c088 0x60aaa0720001 [(11,.s 1 0x3b85008088 0x8880c981 0x8205e00909 [(29,.s 0 0xa108e04900 0x80a020608088 0x800100808981 [(36,.c 0 0x8a04981 0x802020c008 0x9020800901)]),(30,.s 0 0xa140e04900 0x40a00c608088 0x400109800901 [(35,.c 0 0x8a04981 0x804020c008 0x8840800901)])]),(23,.s 0 0xc048a8804100 0x60a8a4628088 0xa0e200f20101 [(30,.c 0 0xa048604101 0x40a800e28080 0x4044828189),(36,.c 0 0x400028804101 0x608024228088 0x209000a20101)]),(24,.s 1 0x2101028089 0x104810c188 0x9041700101 [(31,.c 0 0x8089004100 0x208001228009 0x204080320101),(38,.c 0 0x400048204101 0x602100228080 0x206141020101)]),(30,.s 1 0x104008189 0x100004c22c088 0x1002808620001 [(46,.c 0 0x400048204101 0x40a100628000 0xe044020109)])]),(18,.s 0 0x1a10ae009a0 0x20a260640001 0x214367800909 [(20,.s 0 0x808029100181 0x218123840000 0x210106900129 [(31,.s 0 0x18081800100 0x208009040028 0x210008900129 [(26,.c 0 0x8080100101 0x218000840000 0x210004900129)]),(37,.s 0 0x802000840100 0x2100240400a8 0xa10020900121 [(24,.c 0 0x802000100181 0x212000040020 0x210001100129)])]),(31,.s 0 0x4080a40900 0x21000c240028 0x214209800921 [(39,.c 0 0x8081800901 0x218009040000 0x21020c800921)]),(36,.c 1 0x1025000109 0x1002c8008a8 0x10001a40801),(47,.c 0 0x81a10ae00900 0xa024640028 0x10327800929)]),(24,.s 0 0x80d0c0501900 0x2180086290a8 0x214009320921 [(19,.s 1 0x101008189 0x100481880a8 0x1a041700021 [(31,.c 0 0x8009180101 0x218081208000 0x210000300129)]),(32,.s 0 0x808141001900 0x2080092290a8 0x200108320921 [(38,.c 0 0x4000482001a1 0x600100228000 0x204041020101),(46,.s 0 0x8141001920 0x408009209008 0x400108300901 [(17,.c 1 0x100101109 0x48221028 0x8009320001)])]),(37,.s 1 0x2000128089 0x100400089a8 0x10001101901 [(38,.c 0 0x402040000101 0x6100000280a0 0x214041020121)]),(46,.s 0 0x9041101901 0x418009221020 0x14008720929 [(15,.s 0 0x8041001921 0x408009609008 0x405008300901 [(40,.s 0 0x19041001900 0x408009609008 0x410008300901 [(38,.c 0 0x410000000100 0x404000008000 0x14001000101)])])])]),(25,.s 0 0x808008382901 0x20826420b088 0x200262101901 [(17,.c 1 0x26021008 0x80006c101189 0x400042300101),(38,.s 0 0x400042200100 0x40400c20a080 0x4248002101 [(29,.c 0 0x8202181 0x402020a000 0x4022000101),(45,.c 0 0x8202181 0x20000620a000 0x204002000101)]),(46,.c 0 0x40000a280900 0x40804420b008 0x824210a901)]),(29,.s 1 0x1020181109 0x101288290a8 0x1a100f2a001 [(11,.s 0 0x80a008e02981 0x1a12060a008 0x30100808921 [(36,.s 0 0x19020800900 0x2802820a088 0x30008a02901 [(5,.c 0 0x8008a02921 0x802020a000 0x1020800901)])]),(41,.s 1 0x1020181109 0x800128829088 0xa100f28001 [(38,.c 0 0x24008a00180 0x22120228000 0x6100828101)])]),(32,.s 1 0x304128009 0x400c0899a8 0xc200383901 [(30,.s 1 0x104008189 0x404c0898a8 0xc008283801 [(17,.c 1 0x104001109 0x4c0210a8 0x420008220081)]),(41,.c 1 0x304128009 0x80400c089988 0x24200381901)]),(35,.s 0 0x804840881900 0x2108082280a8 0x214008ba1921 [(13,.s 0 0x80c008a83980 0x218840202020 0x214040981921 [(3,.c 0 0x810008a82900 0x200840202008 0x210040900909)]),(39,.s 1 0x188181 0x8100480288a0 0x10808120821 [(23,.s 0 0x800808880901 0x208840008080 0x208040900921 [(17,.c 0 0x808040800120 0x8808020080 0x800008920181)])])]),(41,.s 0 0x8250c0a81900 0x22a004628088 0x20e200da1901 [(27,.s 0 0x820008880901 0x2282c0009088 0x20d240d01909 [(17,.s 0 0x8210c8000180 0x28000c21008 0x90c0920101 [(38,.c 0 0x240c0800100 0x20008020080 0x4008820101)])])]),(46,.s 0 0xe040e83920 0x40a00c60a008 0x404208981901 [(17,.s 0 0xb040501101 0x418008621020 0x1404c320129 [(23,.s 0 0x400040a00121 0x40200c221008 0x7008d20101 [(39,.c 0 0x401048000120 0x408004820000 0x9040920101)])]),(36,.s 0 0x410008a00920 0x40100420b008 0x1100080a901 [(39,.c 0 0x8008802921 0x41800400a000 0x11004808901)]),(40,.s 0 0x1a048682100 0x40a00460a808 0x410240100901 [(12,.c 0 0x2048203100 0x41000420a000 0x10244109101),(38,.c 0 0x12048202100 0x40400420a000 0x14244008101)])])]
private def c26_1 : Cert := .s 0 0xa031c0a22004 0x4242c203060 0x24070d820025 [(15,.s 0 0xe00461801024 0x25a9209040 0xe02208b00045 [(35,.c 0 0x800840808024 0x200808201040 0xa00008b08005),(36,.c 0 0x1408208024 0x600420a01040 0x601001808005)]),(20,.s 0 0xe00409801024 0x2da5023000 0xe02180922005 [(6,.s 0 0x2d88022024 0x842c00801040 0x840180922005 [(24,.c 0 0x802188020004 0x42080101060 0x40101120025),(26,.c 0 0x2180822024 0x802084003040 0x800104920005)]),(42,.s 1 0x4029a0120001 0x16008a0800024 0x1200001901005 [(13,.c 1 0x2920101001 0x1600020801024 0x1600080902005)])]),(35,.c 0 0x200008a22025 0x840040203040 0xa40840820005),(46,.s 0 0x4244c203020 0x402100a22004 0x4070d821005 [(36,.s 0 0x401008202024 0x400004a21000 0x1001822005 [(34,.c 0 0x822025 0x400400003000 0x1400821005),(42,.c 0 0x1222025 0x440001803000 0x41000a21005)])])]
private def c26_2 : Cert := .s 1 0x220121451 0x511e2809040 0x7010390a011 [(21,.s 1 0x221021451 0x511e2809040 0x70103a0a011 [(26,.c 0 0xc210c0222400 0x630106a01040 0x210102822451),(35,.s 0 0x210840220400 0x840800809040 0xa50000a28011 [(13,.c 1 0x800001041 0xa00040801440 0xa00000a02001)])]),(26,.c 0 0xc210c0022400 0x630106801040 0x210102922451),(27,.s 0 0xc008c810a400 0x6109a2821040 0x21014392a411 [(33,.c 1 0x200001451 0x81010a809040 0x1018280a011),(36,.s 0 0x421000828400 0x630028001040 0x210009828411 [(13,.s 0 0x610008000400 0x401020003040 0x211008002001 [(23,.c 0 0x8802400 0x1000003000 0x1000800401)])]),(41,.s 0 0xa20048000400 0x20120829040 0xa00108928001 [(31,.c 0 0x20080828400 0x220008001040 0x200008928401)])]),(34,.s 0 0x8014c000b400 0x610502821040 0xa1118292a011 [(41,.c 0 0x8014c0829400 0x200500001041 0x220000928401)]),(35,.s 0 0x840840008400 0x210800821040 0xa50000928011 [(13,.c 1 0x800101041 0xa00040801440 0xa00000902001)])]
private def c26_3 : Cert := .s 0 0x8311c2a2a004 0x4206252032c0 0x10727929015 [(5,c26_1),(10,c26_2),(27,.s 0 0x8210e9003010 0x4101238292c4 0x3030a92a015 [(35,.c 0 0x80084800a084 0x210800821040 0x21004092a015),(45,.c 0 0x3118380a004 0x220009003280 0x210108909015)]),(35,.s 0 0x840840808080 0x210800221044 0x250000b28095 [(13,.c 0 0xa00000a02085 0x50040303040 0x250840900005)]),(37,.s 0 0x802265003000 0x6120008222c4 0x210225921015 [(15,.s 0 0x812000808084 0x22060101250 0x30241908215 [(45,.c 0 0x32001808004 0x220001001280 0x210000909015),(46,.c 0 0x402001801004 0x10241009000 0x410240900015)]),(41,.s 0 0x222000820004 0x8600240010c0 0xa40204920085 [(30,.c 0 0x22000820005 0x600400010c0 0x40044821005)]),(42,.s 0 0x842040803000 0x6122000222c4 0x250200921015 [(24,.c 0 0x212001021004 0xc400410012c0 0xa50040120005),(29,.c 0 0x802000822085 0x52020003000 0x50000920215)])]),(42,.s 0 0x8511e3801000 0x4000212232c5 0x70102b22015 [(33,.s 0 0x870182a02080 0x20200203045 0x50302800215 [(46,.s 0 0x40002a03000 0x410200202004 0x50200801015 [(32,.c 1 0x200001011 0x100003004 0x400100202015)])]),(45,.s 0 0x61083803000 0x230001202284 0x250000b01015 [(32,.c 0 0x220001202085 0x60101003000 0x240100300215)])]),(45,.c 0 0x211583801004 0x40520b081 0x230100b02215)]
private def c26_4 : Cert := .s 0 0x20a268682005 0x45a102e0a2c0 0x270362908035 [(3,.s 0 0x2448382011 0x612da2a00040 0x210347902059 [(15,.s 0 0xce9280050 0x210d23808008 0x21030ab80051 [(37,.s 0 0x422000880040 0x630260008008 0x210260980051 [(24,.c 0 0x12040180000 0x602000008048 0x610041100041)]),(41,.c 0 0x200408a80041 0x7e0208008 0x220260900049),(46,.c 0 0x1050aa88000 0x400440300011 0x10343908019)]),(41,.s 0 0x604c8280000 0x220124a00048 0x240708980041 [(37,.c 0 0x60040880000 0x222024000048 0x242200980041)]),(42,.s 0 0x42040282008 0x6129a2a02040 0x250142900059 [(24,.s 0 0x450040380000 0x602100200048 0x252141100041 [(31,.c 0 0x210001280040 0x40081000008 0x250080300041)]),(33,.c 0 0x52182882000 0x402080202051 0x50302a00019)])]),(10,.s 0 0x6044d082400 0x6309a3802040 0x25050e980051 [(15,.s 1 0x380508411 0x21018ac88040 0x210c23900051 [(21,.s 0 0x420840280450 0x630982808000 0x210203a80051 [(29,.c 0 0x20000a88400 0x30122200000 0x10102808411)]),(30,.c 0 0x430842800440 0x420d08488000 0x1040b880051)]),(21,.s 0 0x60044282400 0x6309a2a02040 0x250107880051 [(33,.c 0 0x70102a02400 0x420080282050 0x50302880051)]),(22,.s 0 0x4044c482400 0x610020c02040 0x25040d880011 [(33,.c 1 0x200400451 0x400008c80040 0x420000802011),(41,.c 0 0x200040c00401 0x4042c480040 0x26040c880001)]),(33,.c 0 0x70102802400 0x420088082050 0x5030a880051)]),(24,.s 0 0x21a108680004 0x44a0407082e0 0x250141108025 [(31,.c 0 0x208088280004 0x50080108260 0x258001308025)]),(26,.s 0 0xa044682024 0x61a102e022c0 0x210106980015 [(31,.c 0 0x18004282004 0x208080a02041 0x230004900275),(41,.c 0 0x2a040680004 0x20a104e000c0 0x220140900045)]),(31,.s 0 0x228008a82004 0x7048020a020 0x258600900025 [(4,.c 0 0x208608280004 0x50480a08000 0x258200900015),(6,.s 0 0x28008a82040 0x7048020a020 0x58600900061 [(2,.s 0 0x1008888a004 0x40480002060 0x50600908025 [(41,.c 0 0x20080808004 0x60408080040 0x40608988005)])]),(9,.c 1 0x680108200 0x200088888005 0x208000b02205)]),(34,.s 1 0x4001802d1 0x101428082e4 0x18102d0a015 [(41,.s 0 0x20440080004 0x208500c08040 0x228040900045 [(7,.c 1 0x400188081 0x200140808084 0x208100d00005)])]),(35,.s 0 0x48008a8a080 0x218840202004 0x250040908095 [(5,.c 0 0x208008a82005 0x4804030a060 0x240840908025),(6,.c 0 0x8008a82005 0x5804030a040 0x50840908005)])]
private def c26_5 : Cert := .s 0 0x7044c046c20 0x6200008662c5 0x25040cc20815 [(15,.s 0 0xc00429800ac0 0x21066140c004 0x610240804a55 [(5,.c 0 0xe00461800024 0x429408840 0xe00208800845),(10,.s 0 0x210460804440 0x2042840c810 0x230209800851 [(46,.s 0 0x410040800c00 0x40040840c000 0x10409804811 [(33,.c 0 0x400008804c00 0x410200408000 0x10200800c11)]),(47,.c 1 0x201408411 0x800008c08840 0x421804851)]),(41,.c 0 0xa00668000085 0x420c08840 0x220240800845)]),(24,.s 0 0x200040424424 0x450008400ac0 0x250009020c05 [(18,.c 0 0xa000400404a4 0x50008440840 0xa50049000805),(47,.s 0 0x850008004820 0x424444 0x50001020c25 [(9,.s 0 0x810008404004 0x420a00 0x10001024805 [(42,.s 0 0x850000400800 0x404204 0x50001004805 [(17,.c 0 0x800001420000 0x40001000200 0x40000420001)])])])]),(29,.s 0 0x820028046ca0 0x30000c66004 0x10020820c35 [(9,.c 0 0x800028026005 0x50020804a00 0x50000c22805),(42,.s 0 0x8700000468a0 0x20020866005 0x50000c20835 [(10,.s 0 0x860000846400 0x30020446800 0x850020800811 [(17,.c 1 0x420411 0x840000c04000 0x840020800011)])])]),(33,.s 1 0x200400451 0x2c00008c00ac0 0x2420000846a11 [(2,.s 0 0x820208046085 0x70000c46840 0x50200800a35 [(46,.c 0 0x10208406024 0x440000c02800 0x50200800815)]),(5,.c 0 0x40008842820 0xc00000442040 0xc40200800801)]),(47,.s 0 0x820008866404 0x70404446860 0x50404820c35 [(9,.c 0 0x800008826005 0x50404006a00 0x50404c20805)])]
private def c26_6 : Cert := .s 0 0xa0800826448c 0x45004034c260 0x25804112842d [(11,.s 0 0x8510c8244820 0x810024c44c 0x58009008c2d [(7,.s 0 0x5a108200880 0x20a04024c004 0x250141004805 [(36,.c 0 0x209000244004 0x5000824c880 0x258009000805)]),(9,.s 0 0x5a108204800 0x80b0c0208204 0x8511c1008805 [(45,.s 0 0xb089000a00 0x21810120c004 0x210008204a05 [(42,.c 0 0x20b080204004 0x50100204a00 0x258101000805)])]),(37,.s 0 0x52000044820 0x40004004c04c 0x5004100882d [(45,.c 0 0x212000044004 0x4000004c828 0x250001000825),(47,.s 0 0x802000044840 0x5000004c028 0x52001000861 [(2,.c 0 0x80200004c004 0x50000044860 0x850001008825)])]),(45,.c 0 0x20908024440c 0x5010824c820 0x258009000c2d),(46,.s 0 0x51048204820 0x40800020c40c 0x58009008c2d [(32,.c 0 0x408048204424 0x440100208808 0x48141000c05)])]),(31,.s 0 0x20808802442c 0x50080108240 0x25800112840d [(18,.s 0 0xc081000428 0x210088240040 0x21c009300049 [(2,.s 0 0x210088000024 0x4080140040 0x214001100045 [(42,.c 0 0x200080040005 0x50000140060 0x254001100025)]),(42,.s 0 0x50080340020 0x208000240448 0x258001100429 [(38,.c 0 0x210080200460 0x44080040000 0x254001200041)])]),(21,.s 0 0x4408020c008 0x210000224260 0x254001028029 [(10,.c 1 0x1000081028001 0x210080008440 0x210001204041)]),(38,.s 0 0x4408800c020 0x210080020244 0x254001028005 [(10,.c 1 0x1020441 0x4400800c040 0x44081008001)])]),(32,.s 0 0x84004834c0a0 0x20810026444c 0x24804112842d [(9,.c 0 0x208041224005 0x84c109008000 0xa44008320205),(38,.s 0 0x44048244420 0x40010026c0c4 0x44109028005 [(45,.c 0 0x2001002044a4 0x4400824c000 0x244109000005)]),(46,.c 0 0x40800822442c 0x440140308000 0x4804112040d)]),(36,.s 0 0x51008244020 0x4080002686cc 0x5800902c42d [(45,.s 0 0x209000244404 0x5000824c0a8 0x258009000425 [(9,.c 0 0x218008204004 0x49000208200 0x251001008005)])]),(37,.s 0 0x5204014c020 0x6000000642cc 0x25004112802d [(38,.c 0 0x202000064005 0x45004004c2e0 0x254041028025),(47,.s 0 0x852000104020 0x200002824c 0x5000112c02d [(18,.s 0 0x802000040004 0x52000100060 0x50001140025 [(3,.c 0 0x12000140040 0x840000040008 0x850001100041)])])]),(38,.s 0 0x200008264025 0x4500400482c0 0x254041228005 [(10,.c 0 0x210048264400 0x44400024c040 0x254009028001)])]
private def c26_7 : Cert := .s 0 0x820028246881 0x28100a6e40c 0xd020920c1d [(5,.s 0 0x84b008202820 0xa120a2a004 0x40108928825 [(18,.s 1 0x3120100001 0x8028800024 0x8000b40005 [(11,.s 0 0x48128800820 0x809020040004 0x841100800805 [(21,.c 0 0x40100a40820 0x801020240000 0x841100800801),(37,.c 0 0x802000840004 0x40020040820 0x840000800825)])]),(38,.c 0 0x2108a2a024 0x46020202000 0x44100828005)]),(9,.s 0 0xa028206801 0x1a100a2a204 0x15120928805 [(42,.s 0 0x851120804800 0x8020226204 0x58100b22805 [(37,.s 0 0x846000802800 0x12020006204 0x54020904805 [(17,.c 0 0x12020824004 0x844020004200 0x854000920005)]),(38,.c 0 0x20226005 0x50120800200 0x54100a22005)]),(47,.c 0 0x81a028206004 0xa100a2a801 0x10020924a05)]),(37,.s 0 0x3200086e004 0x60020046888 0x50000928895 [(38,.c 1 0x2020020011 0x10020808084 0x3000084e015),(47,.s 0 0x82200004e004 0x70020846808 0x850000908815 [(17,.c 0 0x32000824004 0x860020004008 0x850000920015)])]),(40,.s 0 0x859028000800 0x802026a08c 0x50008362815 [(10,.c 0 0x10008262c00 0x84502024a000 0x855008128811),(38,.c 0 0x1000826a084 0x44020242000 0x54000028015)]),(42,.s 0 0x860100a46880 0x2802026640c 0x48100920c15 [(36,.c 0 0x29000a66404 0x60020246888 0x48000820c95),(38,.c 0 0x20100a66484 0x64020246000 0x44100820015)])]
private def c26_8 : Cert := .s 0 0x22824026642c 0x42010824aac0 0x608208120edd [(26,.s 0 0x20040346c31 0x6201002662c4 0x20410412081d [(39,.s 1 0x4001001202d1 0xc00044000ae0 0x20004146831 [(48,.c 0 0x80440068a0 0x8100002040 0x4100891)]),(47,.c 0 0x82000424640c 0x20100266841 0x4120e3d)]),(34,.s 0 0x8204400468a0 0x22810006e40c 0x208400120cbd [(6,.s 0 0x820440046820 0x2810006e44c 0x8400128c2d [(38,.c 0 0x2004006e424 0x24500046040 0x4400028005)]),(9,.s 0 0x800440006801 0x20810002e004 0x208400120a05 [(38,.c 0 0x54002e004 0x200400000201 0x20410002a005)]),(38,.s 0 0x24440046420 0x22010006e084 0x204500020015 [(46,.c 0 0x440026425 0x40050000c000 0x404000022015)]),(46,.c 0 0x844002642c 0x400500008800 0x408000122c1d)]),(38,.s 0 0x220240266425 0x42010824e2c0 0x6042080202d5 [(42,.c 0 0x220240266425 0x4601002462c0 0x244300020015)]),(42,.s 0 0x860140246800 0x6282002666cc 0x248300120c1d [(5,.s 0 0xc40040240820 0x408100262044 0x48200122825 [(45,.c 0 0x208100202024 0x48000242800 0x240100100805)])]),(47,.c 0 0x82820826640c 0x2010024e841 0x8200120e7d)]
private def c26_9 : Cert := .s 0 0x2a20824640c 0xc64000a4e2c0 0x84c20080841d [(5,.s 0 0xe008a02860 0xc0a08024a004 0xc04280800845 [(42,.s 0 0x84a080202820 0x40a000a42044 0x40200840825 [(38,.c 0 0x2080242024 0x446080802040 0x44200a40005)])]),(11,.s 0 0x870088246880 0x428000a4e64c 0x58208808c0d [(4,.s 0 0x850008a44880 0x828024c40c 0x58200800c1d [(37,.s 1 0x200008099 0x52000808888 0x50000844811 [(2,.s 0 0x812200004084 0x42000848800 0x50200804815 [(46,.c 0 0x2200000004 0x400000000800 0x200000815)])]),(46,.c 0 0x408208204404 0x450000a08808 0x58200800c15)]),(37,.s 0 0x72000846800 0xc2000004e2c4 0x850200808805 [(3,.c 1 0x2200008009 0xc00000808848 0x420200846841)])]),(31,.s 0 0x28080a4e40c 0x64008246240 0x4c20880840d [(4,.s 0 0x820824440c 0x44080a48000 0x4c20080041d [(40,.s 0 0x10200240404 0x44088248008 0x5420800001d [(39,.c 0 0x18208000000 0x48080048000 0x50280000011)])]),(40,.s 0 0x50088242000 0x800024a64c 0x5820800840d [(38,.s 0 0x1008020a404 0x44088002240 0x54208208005 [(18,.s 0 0x10088200440 0x44080040000 0x54208200041 [(2,.c 0 0x280000005 0x10000040000 0x14200000005)])])])]),(40,.s 0 0x81a208202084 0x44e00020a248 0x5420000801d [(10,.c 0 0x5000024a400 0xc04008242050 0x854208008011),(18,.s 0 0x81a208200084 0x4e000240008 0x5420000001d [(6,.c 1 0x4000040048 0x800208000045 0xe20020000d)])])]
private def c26_10 : Cert := .s 0 0x804048206840 0x8800a2e40c 0xc008928c4d [(5,.s 0 0xc008a02860 0x84884020a000 0x844040908841 [(2,.s 0 0x80084800a024 0x44800800840 0x84404090a805 [(17,.c 0 0x840820024 0x844808000040 0x844008920005)]),(17,.s 0 0x8040a20021 0x84c008200040 0x844808820001 [(20,.c 0 0x8808820020 0x840800000040 0x848000920001)])]),(40,.s 0 0x850848000800 0x880002a44c 0x5800812ac0d [(21,.s 1 0x800008009 0x10040008c48 0x10000202841 [(17,.c 1 0x20409 0x10040200048 0x10800200041)]),(38,.s 0 0x50848000400 0x800022045 0x54008022005 [(15,.c 0 0x10840008404 0x4808000040 0x14008008005)])]),(42,.s 1 0x800100041 0x4082444c 0x8000b2240d [(11,.s 0 0x40840804800 0x880000244c 0x48000802c0d [(21,.c 0 0x40a06c41 0x840000206008 0x840800800841),(47,.s 0 0x840800800800 0x880000244c 0x48000802c0d [(14,.c 0 0x40800004800 0x800800000040 0x840000000801)])])])]
private def c26_11 : Cert := .s 0 0x85004820e0a0 0x208800a2640c 0x25804092843d [(6,c26_10),(11,.s 0 0x850008a06880 0x884020e40c 0x58040808c1d [(5,.c 0 0xa08040a02005 0x4800820a820 0x240808800825),(45,.s 0 0x50008a06880 0x20880020640c 0x258000800c1d [(15,.s 0 0x10808804800 0x20880020808c 0x218000a00815 [(10,.c 0 0x10800800c00 0x20080820c000 0x210008a04811)])])]),(38,.s 0 0x200008a260a5 0x5084020e000 0x254040828015 [(10,.c 0 0x210048226400 0x44800a0e000 0x254008828011)])]
private def c26_12 : Cert := .s 0 0x4604400e028 0x6020008222c5 0x26400492801d [(11,.s 0 0x72000846800 0x22004404e08d 0x250040800a35 [(6,.s 0 0x32000846840 0x82004404e00c 0x810040800845 [(5,.c 0 0x80204084a004 0x42004002860 0x40004848825),(42,.s 0 0x72000846800 0x2004004604c 0x5004080080d [(47,.s 0 0x852000802800 0x22000046044 0x70000844805 [(3,.c 0 0x842000000800 0x2000000048 0x40000000841)])])]),(46,.c 0 0x402040806024 0x5200400a808 0x450000800815),(47,.c 0 0x82200084e004 0x70004046a28 0x850004808835)]),(18,.s 1 0x4140099 0x2100448000ac 0x212000900015 [(6,.s 1 0x4140009 0x10044800068 0x12000900041 [(2,.s 0 0x2040840024 0x846004000040 0x844004940005 [(40,.c 0 0x12040040004 0x844004040040 0x854044100005)])])]),(40,.c 0 0xa12040022004 0x44600400a2c8 0x25400412801d),(47,.s 0 0x842004006020 0x200082a24c 0x4000492c03d [(41,.c 0 0x2200082800c 0x860004000040 0x84000492800d)])]
private def r26_0 : Cert := .s 0 0x8290c0a6e40c 0x47040c246ae0 0x5840c928c3d [(8,c26_0),(12,c26_3),(19,c26_4),(22,c26_5),(24,c26_6),(25,.s 0 0x4440e242800 0x6082602426cc 0x24c66c100c1d [(15,.s 0 0x40040a200a40 0x20866020848c 0x608268100e55 [(38,.s 0 0x4402208000 0x6006602006c4 0x204260008415 [(27,.c 0 0x4a008484 0x600222000241 0x204260008415)]),(47,.s 0 0x808628200404 0x402208848 0x8222100c55 [(9,.c 0 0x80800a208004 0x8420200a00 0x622108805)])]),(17,.s 0 0x8042220404 0xc4c40c2002c0 0x84440e120015 [(3,.c 0 0x800442220000 0x44042c200048 0x4000e120019),(29,.c 1 0x2000020100611 0x2a020084 0x8002320015)]),(47,.s 0 0x84000a242800 0x822424264c 0x48226100c1d [(34,.c 0 0x80840000240c 0x402040a40 0x8002102c5d)])]),(29,c26_7),(32,c26_8),(33,c26_9),(35,c26_11),(37,c26_12),(38,.s 0 0x230040a66424 0x46440c2462c0 0x25440c820015 [(15,.s 0 0x430448204420 0x620080808085 0x214408a04015 [(6,.s 0 0x4448204460 0x10480a0c004 0x14008800045 [(41,.c 0 0x200c0a08404 0x24408200040 0x4408808405)]),(9,.s 0 0x44c0a0c000 0x210400204204 0x214000808005 [(27,.c 0 0x200088804005 0x100c0008200 0x214040808005)])]),(31,.s 0 0x220080a66005 0x7040c246260 0x25440c820035 [(10,.s 0 0x6440c246400 0x230080a46040 0x25440c800051 [(17,.s 0 0x20000a24401 0x7048c204000 0x5440c820011 [(6,.s 0 0x20080a24400 0x6440c204040 0x4440c820401 [(40,.c 0 0x80020401 0x10080000040 0x14000020001)])])])])]),(45,.s 0 0x229080a4640c 0x7040c24e8a0 0x25840c900c3d [(9,.s 0 0x209080a06004 0x5040c206a00 0x25840c900805 [(15,.s 0 0x201480a04005 0x1040820c800 0x210008900a05 [(39,.s 0 0x208008804001 0x18480008800 0x210400900a01 [(36,.s 0 0x209400804000 0x40800ca00 0x208008800a01 [(40,.c 0 0x19000008000 0x208000000200 0x210000008001)])])])])])]
private def c26_13 : Cert := .s 1 0x400ea5080108 0x4129ba808000 0x30307a0a008 [(4,.s 0 0x102448380010 0x452da2a08000 0x150346908018 [(28,.s 0 0x50440388000 0x600420a00008 0x650050908010 [(33,.c 0 0x450000a80000 0x400200208008 0x50210800010)]),(43,.s 0 0x21250aa80000 0x82660200008 0x210362900018 [(31,.s 0 0x200088880008 0x90480200000 0x210400b00018 [(33,.c 0 0x10008a80000 0x80080200010 0x10280800018)])]),(45,.s 0 0x31298a800000 0xc86288008 0x210500b80010 [(42,.c 0 0x42000a80008 0x212982200000 0x250002900018)])]),(6,.s 0 0x122018a82040 0x709c030a000 0x50245988048 [(25,.s 0 0xa38a000 0x1c0042000040 0x1c024430a008 [(34,.c 0 0x44008a008 0x180400100040 0x18004210a008)]),(34,.c 1 0x80510180040 0x100150808048 0x8008090a008),(43,.c 0 0x12008a82040 0x821c0302000 0x90241900048)]),(20,.s 0 0x502cb9080000 0x4509a6808108 0xf0503980100 [(13,.s 0 0x142498082100 0x2101a6802008 0x2d0502980100 [(35,.c 0 0x50008182100 0x300000802008 0x350800900100),(46,.c 1 0x404180108 0x15211e800008 0x50102902000)]),(45,.s 0 0x31299a800000 0x40c86088108 0x2f0500980100 [(24,.c 1 0x180088108 0x21c2198108000 0x20c0001100008)])]),(30,.s 1 0xc15080108 0x150956808000 0x52103a0a008 [(27,.c 0 0x3010b882100 0x4a084100a000 0x10142808108)]),(45,.s 1 0x585088108 0x21219a808000 0x230007a02008 [(35,.c 0 0x50008a82100 0x30000020a008 0x350800800100)])]
private def c26_14 : Cert := .s 0 0x120008346950 0x230080a6e000 0x210205920958 [(16,.s 0 0x230000a32000 0x20080302950 0x210205920958 [(27,.s 0 0x210088822000 0x80112950 0x210201920918 [(41,.c 0 0x88800900 0x200280030048 0x220200920908)]),(34,.c 0 0x10480012800 0x200080822048 0x230400920818),(42,.s 0 0x70000a12800 0x20080302050 0x50201900858 [(17,.c 0 0x20080a20008 0x70000310040 0x50001920018),(45,.c 0 0x70081802800 0x220001212008 0x250000b10810)])]),(34,.s 0 0x100480104850 0x29040086c000 0x310000920858 [(13,.c 0 0x10480002800 0x300000802048 0x390400900840),(41,.c 0 0x100480800840 0x200400028008 0x320000920840)]),(42,.s 0 0x70080346800 0x220000a66040 0x250201920808 [(4,.c 0 0x50080a44800 0x200200264008 0x250200920810)]),(43,.s 0 0x88106950 0x290080822000 0x210201920958 [(21,.c 0 0x10080a06940 0x280200226008 0x210201820958)])]
private def r26_1 : Cert := .s 0 0x122018306950 0x2b0102a7e000 0x210307920958 [(19,c26_13),(29,.s 0 0x122038206008 0xf0102a5e900 0x51122900918 [(17,.s 0 0x122018234000 0x70122a04108 0x5310a920110 [(43,.c 0 0x803008204110 0x12122a20008 0x891102920110),(47,.s 0 0x922018224000 0x70122a04108 0x152112920110 [(16,.c 0 0x85210aa00100 0x2020230008 0x70102920118)])]),(47,.s 0 0x87010aa46900 0xa002035e008 0xd0112918910 [(37,.s 0 0x852000802900 0x8202005a008 0xf0000958910 [(14,.c 0 0x42020804900 0x80002000c018 0x8c0000900910)]),(44,.c 0 0x830102a46900 0x12002024e008 0x110122900910)])]),(30,.s 0 0x122058216850 0x4f0902a46100 0x5211f800958 [(15,.c 0 0x11251aa04940 0x400c4020c008 0x30143808958),(17,.s 0 0x102458234000 0x490d02a04140 0x1211f820148 [(4,.s 0 0x110542a34000 0x4c0c0c204008 0x5011e820018 [(37,.c 0 0x2040834008 0x4d2004000000 0x50004820018)]),(41,.s 0 0x122048230000 0x60110a00140 0x4200c820108 [(34,.c 0 0x100440830008 0x510000040 0x20000820008)]),(42,.c 0 0x402840234000 0x450912800040 0x52003a20008)]),(34,.c 0 0x130142816840 0x4a0400046008 0x10512800858)]),(31,c26_14),(34,.s 1 0x1400108018 0x110112818848 0x31102946850 [(17,.s 0 0x811502824000 0x100410014058 0x1b0112930050 [(46,.c 0 0x110512834000 0x400400004008 0x411102920010)]),(43,.s 0 0x801500006010 0x10402804848 0x90102902850 [(45,.s 0 0x201002806008 0x90400006800 0x210400900818 [(32,.c 1 0x80400100008 0x100004818 0x80100102810)])])]),(35,.s 0 0x900008316050 0x50000a0e908 0x150800910950 [(17,.s 0 0x810008a24000 0x314158 0x10800930150 [(42,.c 1 0x800110050 0x800000830048 0xb24018),(44,.s 0 0x110000a24000 0x304158 0x10800920150 [(47,.s 0 0x900800820000 0x10800204048 0x110000b24050 [(8,.c 0 0x810000304100 0x100000a24008 0x110800920100)])])]),(45,.s 0 0x300808214000 0x50800808908 0x250000b14910 [(13,.c 0 0x150000a12900 0x200808202008 0x250008900908)])]),(36,.s 0 0x31000a06940 0x3a000827e000 0x31000d820948 [(4,.c 0 0x5c0000a54800 0x61000c268008 0x3d1008820810),(42,.c 1 0x1070048 0x51000810840 0x70001a06808),(46,.c 1 0x1005018108 0x110008838800 0x10005a26808)]),(42,.s 1 0x2301030048 0x50012110840 0x70201346808 [(4,.s 1 0x200120018 0x50112810808 0x50102b44810 [(37,.s 0 0x52000814800 0x602200060008 0x250200920818 [(47,.s 1 0x200120018 0x10000814808 0x12000900810 [(18,.c 0 0x852000800800 0x2200040008 0x50200900818)])])]),(23,.s 0 0xe22010a46000 0x60000356840 0xe40200900808 [(17,.c 1 0x2000120008 0x400010810048 0x420000b04040)])]),(46,.s 0 0x11211aa2e000 0x400000306910 0x10307928918 [(16,.c 0 0x2008312110 0x410102a22800 0x10307930918)]),(47,.s 0 0x820008346950 0xb0112a7e000 0x10307928958 [(37,.s 0 0x812000822800 0x8200015a150 0x10205920958 [(14,.s 0 0x802000104140 0x82004828800 0x201924948 [(4,.c 0 0x802000004810 0x8000482c008 0x2200920818)]),(41,.c 0 0x820000810140 0x22004028808 0x2200930940)]),(44,.s 0 0x920200266000 0x30106a4e948 0x110302920950 [(24,.c 0 0x810000344940 0x10010026c000 0x110001120948)])])]
private def c26_15 : Cert := .s 0 0x8069234080 0x98937800104 0x1510af20194 [(34,.s 0 0x10502824084 0x188450014000 0x11d142d20014 [(41,.c 0 0x128040830004 0x20510400080 0xd400920084)]),(37,.s 1 0x6004120090 0x10044814184 0x14021900114 [(41,.c 1 0x22004120080 0x44810184 0x20020900104)]),(41,.s 0 0x128040a30004 0x6011c600080 0x4d00c920084 [(8,.s 1 0x5114500100 0x10005c230080 0xc028720080 [(23,.s 0 0x20048210180 0x128024a20000 0x10d040d30100 [(28,.c 0 0xc060800100 0x8030220080 0x24000b20180)])]),(29,.s 0 0x20118220084 0x160020a10000 0x145110d20004 [(39,.c 0 0x8018820080 0x49120010000 0x61100920080)])]),(42,.s 0 0x18061234004 0x48931c00080 0x55000b20094 [(25,.c 0 0x8060230004 0x48022000080 0x44002320014)]),(44,.s 0 0x100042224080 0x10926804104 0x15100f20194 [(24,.c 0 0x110041004104 0x101620080 0x15000324184)])]
private def r26_2 : Cert := .s 0 0x20a268696004 0x5a106e0a980 0x255362910914 [(17,c26_15),(18,.s 0 0x15211aa40900 0x208264240084 0x25d362d00914 [(24,.s 1 0x7111400000 0x50018500980 0x54001340900 [(2,.s 0 0x210048040084 0x140110540800 0x354041100804 [(36,.c 0 0x210009000084 0x140001040800 0x351000000804),(37,.c 0 0x212040000084 0x42000140800 0x254041100804)]),(30,.c 0 0x15a118600900 0x8040640080 0x54141040900)]),(34,.s 0 0x108440400880 0x218102c40004 0x215502900894 [(28,.s 0 0x410800880 0x210440040004 0x214040900894 [(39,.s 0 0x208400800080 0x10400140800 0x218010900810 [(30,.c 0 0x8040800880 0x18400040000 0x10410800890)])])])]),(24,.s 0 0x15a119000900 0x20800121c084 0x255100714904 [(19,.s 0 0x5a048780100 0x20a110608084 0x250151100104 [(43,.s 0 0x18049080104 0x20a101400080 0x292140500104 [(21,.c 1 0x1080180 0x210140000080 0x210101200000)]),(44,.c 1 0x100108180 0x100041088084 0x1780004)]),(30,.s 0 0xa150614104 0x5a008608880 0x54119000904 [(43,.c 0 0x1a140604104 0x8a008600880 0x14109000984),(44,.c 0 0x10040204184 0x10010060c800 0x114041000904)]),(43,.s 0 0x18109000980 0x288001204004 0x215100704904 [(37,.c 0 0x212000004084 0x82000100900 0x214001104904)])]),(28,.s 0 0x4c010a82900 0x21826020e084 0x274260984914 [(34,.s 0 0x4410884800 0x20844000c084 0x22c040980814 [(13,.s 0 0xc440082800 0x218000802084 0x214410880804 [(20,.c 0 0x218000882004 0x8410002080 0x210400900084)]),(40,.c 0 0x218050000004 0x8400088880 0x214440180814)])]),(34,.s 0 0x120440016880 0x2b010280e004 0x215502d00894 [(19,.c 1 0x400188090 0x310142808084 0x218102d02014),(39,.s 0 0x8440016880 0x29810280a000 0x211502900890 [(41,.c 0 0x20440010880 0x228100808000 0x209400900880)])]),(35,.s 0 0x58008a02980 0x208840216004 0x254040914914 [(15,.s 0 0x100840880900 0x21080820c080 0x214008b84910 [(2,.c 0 0x210848084004 0x100800808880 0x314040900814),(39,.c 0 0x10808884900 0x208840008080 0x218040900910)]),(19,.s 1 0x800180110 0x210808800084 0x218000b02014 [(30,.s 0 0x108048282010 0x58000a02180 0x150840800110 [(2,.s 0 0x8882084 0x50840002000 0x50040880014 [(44,.c 0 0x10800880004 0x100840002080 0x110040802014)])])]),(44,.c 0 0x310040a06004 0x4000306990 0x214800900914)]),(41,.s 0 0x30a268610004 0x4c004e88980 0x264260990904 [(32,.s 0 0x4c008280980 0x208360218004 0x264260190904 [(26,.c 0 0x308140210004 0xc004280980 0x224100180904),(44,.s 0 0x320260200080 0x20100288104 0x304260180104 [(11,.c 0 0x320060200004 0x20100208980 0x200320000904)])]),(36,.s 0 0x60008a00980 0x228020218004 0x249020800904 [(26,.c 0 0x328000a10004 0x20004200980 0x209000800904),(44,.c 0 0x320020200004 0x20000a08980 0x201020800904)])]),(43,.s 0 0x21a268606084 0x8a000e82900 0x215260984914 [(25,.s 0 0xc008282990 0x288260202004 0x204262080914 [(20,.c 0 0x20800a002084 0x8020082110 0x280002180114)]),(32,.c 0 0x208268206084 0x4100286910 0x28c260180914)]),(44,.s 0 0x301260286000 0x10106a0e184 0x314362d00114 [(11,.c 0 0x310260206004 0x106a0e980 0x211322c00914)])]
private def c26_16 : Cert := .s 0 0x8654cc2c6800 0x20110e6e440 0x4460c9a8c00 [(24,.s 0 0x8000082e4c00 0x5015074c040 0x54041128c00 [(31,.s 1 0x4001020440 0x800083cc040 0x84081348000 [(11,.c 0 0x10008204c40 0xc008024c000 0x50089000840),(48,.c 0 0x10009204440 0x40081008000 0x50008304040)]),(36,.c 1 0x80001068400 0x81008048840 0x9204840),(43,.c 0 0x10048224c00 0x804101684040 0x8940091a0800)]),(25,.s 0 0x42262c00 0x84440c2c2040 0x8c440e1a0800 [(15,.c 0 0x404a080c40 0x800402208000 0x804608380840),(33,.c 0 0x2202c40 0x8c40082c2000 0x84420a080840)]),(35,.s 0 0x800008aa6c00 0x5004030e040 0x50840928c00 [(38,.c 0 0x10040a2e400 0x44008206040 0x54808828000)]),(40,.s 1 0x80210520440 0x8054dc480840 0x8440c3c2800 [(15,.s 0 0x810408380840 0x6c0608400 0x11250100c40 [(38,.c 0 0x104c8200400 0x4090008040 0x14608208000)]),(48,.c 0 0x10048202c40 0x40494602000 0x5040c100840)]),(43,.s 0 0x8010c0a26c00 0x4508686040 0x844089a0c00 [(33,.c 0 0x804008a86840 0x380606400 0x84200800c40)])]
private def r26_3 : Cert := .s 0 0xa212c0266400 0xf0916a46800 0x254302d20c10 [(6,c26_16),(15,.s 0 0x82080b880c00 0x230be340c000 0x215260904c10 [(21,.s 0 0xc21000a88400 0x630bf0204000 0x21426180c410 [(11,.s 0 0xc210c1a00c00 0x63032020c000 0x210a33804c00 [(4,.s 1 0x1b90008010 0x101c2808c00 0x10012a04810 [(29,.c 0 0x811002a04800 0x12020c400 0x10032800c10)])]),(25,.c 0 0xe00260280400 0x400002208000 0x204262000410)]),(28,.s 1 0x20200108410 0x4011888800 0x24421984810 [(30,.c 0 0x424041880c00 0x43040000c000 0x14411884810),(40,.s 1 0x210008410 0x10000188800 0x10431100810 [(38,.c 0 0x610220000400 0x404421008000 0x214611000010)])]),(34,.c 1 0x5580588010 0x101c0c08c00 0x35002904810),(46,.s 0 0x400248184400 0x410102c08800 0x14243900c10 [(36,.c 0 0x400009804c00 0x410000008000 0x11001800c10)])]),(19,.s 0 0x210142e02400 0x440cac682000 0x27050f880010 [(20,.s 0 0x6040d082400 0x6309a3802000 0x25050e980010 [(28,.c 1 0x400420180010 0x600030800400 0x220001902410),(43,.s 0 0x9082410 0x2101a3802000 0x29010a980010 [(34,.c 0 0x210182802400 0x80480082000 0x210502980010)])]),(28,.s 1 0x400630000010 0x440060880400 0x60010a82010 [(24,.c 0 0x610040200400 0x440010280000 0x250001080000)]),(33,.c 1 0x380400410 0x5018ac80000 0x50002a02010),(43,.s 0 0x4c8682400 0x290182c02000 0x21050ba80010 [(29,.c 0 0x1010ae82000 0x80020602400 0x10122800410)])]),(24,.s 1 0x4111420400 0x8511d8400800 0x54009244800 [(20,.c 1 0x80190160000 0x50198004400 0xd0009104000),(45,.s 0 0x210009204400 0xc0181040800 0x255188604800 [(28,.c 0 0x50000204c00 0x200010244000 0x254011000800)])]),(27,.s 0 0xa20268006400 0x4b0902866800 0x215362d20c10 [(31,.s 0 0x200088826400 0xb0080042800 0x234000920c10 [(33,.c 1 0x84200040410 0x80008844800 0x4080802810)])]),(29,.s 0 0x821020246c00 0xf0112a46000 0x54122d00c10 [(17,.s 0 0x831102a24000 0xa0030204400 0x14122d20410 [(42,.c 1 0x20520410 0x11132800000 0x30100f04010)])]),(34,.s 1 0x85410500010 0x90152820c00 0x35102d66810 [(31,.c 0 0x30480006800 0x2a0000866400 0x214400920c10)]),(46,.c 1 0x5214120410 0x50156804800 0x55102f02810)]
private def r26_4 : Cert := .s 0 0x10e018a00940 0x2183e060c004 0x234260904b74 [(24,.s 1 0x2005180508300 0x1021d840c860 0x10f019100840 [(2,.s 0 0x9030d9000840 0x21010140c004 0x312018104a64 [(38,.c 0 0x121c000c024 0x702098000240 0x314119008004),(46,.c 0 0x1014100c024 0x502019000800 0x113118508804)]),(21,.s 0 0x500010200b40 0x6101c020c020 0x214041004b60 [(36,.s 0 0x310001204020 0x1008b40 0x211000204b60 [(46,.c 0 0x410000204920 0x500001208000 0x111001000900)]),(47,.c 0 0x110010204940 0x80010120c000 0x810001000b60)]),(40,.s 0 0x11a019000900 0xc080c1008240 0x8150c0508900 [(45,.c 0 0x10a019000b00 0x218081408000 0x215000100b00)])]),(25,.s 0 0x80040a208004 0x708660200240 0x30c262108014 [(8,.c 0 0xc0000a200900 0x708260208000 0x30c262100900),(11,.s 0 0x900468000810 0x408420208244 0x10800a208814 [(33,.c 0 0x808002208004 0x508008200a50 0x900208008814),(45,.c 0 0x30800a200004 0x8400208800 0x200402000a14)])]),(34,.s 0 0x80d4c040c000 0x610500804244 0x23c100d08034 [(11,.s 0 0x9014d0004840 0x208500c0c004 0x328010800a74 [(40,.s 0 0x118410400800 0xc080c0408244 0x8114c0008814 [(45,.s 0 0x110410000800 0x208480408004 0x218000000a14 [(36,.s 0 0x101400000800 0x210400008004 0x310000000a14 [(39,.c 0 0x11400000800 0x208400008000 0x218000000800)])])]),(46,.s 0 0x500410804800 0x854040c004 0x408040800834 [(36,.c 0 0x840080c024 0x500400000800 0x109000808814)])]),(28,.s 0 0x80c44080c000 0x210410004044 0x23c000908234 [(46,.c 0 0x40804080c024 0x410410000000 0x1c400908014)]),(44,.s 0 0xf00440804004 0x558040c040 0xe25000900274 [(40,.c 0 0x8114c0008004 0x700400000240 0x314000508014)])]),(35,.s 0 0x90004820c004 0x10800a04940 0x810040908974 [(38,.s 0 0x110840800104 0x20080820c020 0x214008a04134 [(6,.c 0 0x110840808004 0x808204060 0x14008a0c024)]),(39,.s 0 0x80804800c020 0x18800800940 0x810040908950 [(45,.c 0 0x10808804920 0x208800008000 0x218000900910)]),(45,.c 0 0x310808204004 0x800808900 0x210000b04934)]),(36,.s 1 0x2401020000350 0x41002880c064 0x31000a08014 [(11,.s 0 0x520008a00b40 0x63002020c004 0x211020804b54 [(5,.s 0 0x500028200860 0x608000a08004 0x309020800844 [(8,.c 0 0x400008a00920 0x708020208000 0x309020800900)]),(39,.c 1 0x21000008310 0x1000880c840 0x430020800a50)])]),(46,.s 0 0x512018a00900 0x408340608004 0x18240900934 [(14,.s 0 0x502258204004 0x400100e08900 0x4240904914 [(39,.s 0 0x408248004000 0x400100808900 0x8250800910 [(20,.c 0 0x8008804100 0x408100108000 0x400010900110)])]),(38,.c 0 0x512018a00104 0x400340208020 0x14240800134)]),(47,.s 0 0x922018a04104 0x3012060c840 0x810020900b74 [(33,.s 0 0x830008a04104 0x12211060c850 0x112210800974 [(9,.s 0 0x81a208204004 0x10a100e08800 0x110200804a04 [(28,.c 0 0x818200204004 0x8000a08a00 0x10210804a04)]),(39,.s 0 0x828008804040 0x2011000c910 0x8210800970 [(40,.c 0 0x808018000950 0x18000008000 0x10210000950)])]),(39,.c 0 0x808028800b40 0x3812010c020 0x30010904b70)])]
private def r26_5 : Cert := .s 0 0x15044c402820 0x680000c62204 0x27040d820834 [(8,.s 1 0x205400100 0x110048420820 0x3020d066820 [(23,.s 0 0x920048046100 0x4a0000c46800 0xc80244800920 [(17,.s 0 0xc00060804120 0x500028420000 0x98000c820100 [(41,.c 0 0x900040c00100 0x2c420000 0x820008820100)]),(29,.c 0 0x800008c06120 0x180020442800 0x920020800900),(45,.c 0 0x120008806900 0x2a0000446000 0x200004c00920)]),(29,.s 0 0x920008046100 0x30020066820 0x810000420920 [(43,.c 0 0x810028004900 0x80020426000 0x10000422920)]),(43,.c 1 0x80201000100 0x90048024820 0x10209422800)]),(14,.s 0 0xa00669004004 0x580421820a00 0x300240c24814 [(26,.c 0 0xe00040c04004 0x100004420800 0xf00000820a14),(42,.s 0 0x40061804800 0x600221020204 0x240200c20814 [(47,.s 0 0x840020804800 0x220424004 0x40200820a14 [(24,.s 0 0x840001004000 0x1420004 0x840000020204 [(11,.c 0 0x800000404004 0x40000400a00 0x840001000804)])])])]),(29,.s 0 0x810008c22004 0x1c0020402800 0x1f0000820a34 [(18,.c 0 0x900008840004 0x50020040820 0x850000c00834)]),(33,.c 0 0x810208402004 0x5c0000c42a00 0x170200800834),(47,.s 0 0x85040c402820 0x80000c62204 0x70405820834 [(44,.s 0 0x900000c02004 0x10404442a20 0x830405800834 [(17,.c 0 0x110000c20004 0x800405400000 0x830401820234)])])]
private def r26_6 : Cert := .s 0 0x85b0c0300820 0x68a110260204 0x254111120824 [(8,.s 0 0x81d1004920 0x698009260000 0x215198320900 [(37,.c 1 0x86000160000 0x90040044920 0x14001100900),(44,.s 1 0x5181000100 0x1100c0020820 0x14001264820 [(20,.c 1 0x180160020 0x110180004100 0x10001104120)]),(47,.s 0 0x818009004100 0x88111060800 0x10110124920 [(21,.c 0 0x800110204900 0x90000264020 0x10111020920)])]),(14,.s 0 0xe08041204004 0x10a199020800 0xf82008320a04 [(36,.c 0 0x208009224004 0x5c8001000a00 0x341000220804),(38,.c 0 0x302118224004 0x4c00c0204200 0x2441c1020004),(42,.s 0 0x84a0c0304000 0x60a110220204 0x240111124004 [(11,.s 0 0x480c1004800 0xe08111200004 0xe40080200a04 [(37,.c 0 0xa02040004004 0x442000000a00 0xa40001000804)])])]),(27,.c 0 0xa191c1020004 0x48c009040a00 0x214108120824),(44,.s 0 0xd010c1240800 0x610100260004 0x310001120a24 [(38,.c 0 0x1001c0220004 0x610000240220 0x214181020024)])]
private def r26_7 : Cert := .s 0 0xa311c2a26004 0x424000346b10 0x214106920934 [(37,.s 0 0xa12040822004 0x406000142b10 0x214004920934 [(14,.s 0 0x202040824004 0x402000100b10 0x204004920914 [(47,.c 0 0x802000804104 0x2004020800 0x800000920b14)]),(41,.c 0 0xa02040820004 0x6004000900 0x224000920904)]),(39,.s 0 0xa290c0866000 0x30106046900 0x218102920b30 [(46,.c 0 0x410142804920 0x408004022000 0x19102922910)]),(44,.s 0 0x9210c0306810 0x630102a66204 0x314106920814 [(5,.s 0 0x104040342900 0x600180a62004 0x204104920924 [(36,.s 0 0x101000202104 0x400000a62800 0x1004820924 [(45,.s 0 0x301000a42000 0x4242900 0x300000800920 [(2,.c 0 0x201000802004 0x100000042800 0x300004800824)])]),(47,.c 0 0x800100a42104 0x100004262800 0x100100920924)]),(8,.s 0 0x8311c2a46900 0x320004266000 0x314102920900 [(46,.c 0 0x410142a04900 0x500004222000 0x115102922900)])])]
private def r26_8 : Cert := .s 0 0x8080c8006124 0x498902862a00 0x8151c2920914 [(33,.s 0 0x824088006810 0x4b0102846304 0x1430a800934 [(39,.s 0 0x1810a806920 0xc88080042210 0x810382800910 [(41,.c 0 0x808008800900 0x28180000000 0x20200800900)])]),(41,.s 0 0x820008000900 0x228180820004 0x20d000920904 [(30,.s 0 0x20048000104 0x20100820800 0x4040820904 [(39,.c 0 0x8040800900 0x8108020000 0x20008820900)])]),(45,.c 0 0x21810a806024 0x88880042b00 0x215182900914)]
private def r26_9 : Cert := .s 0 0x926010206110 0x4f0102a46a00 0x854302800930 [(2,.s 0 0x112290006004 0x4c0182842a00 0x70302804834 [(38,.s 1 0x404200040210 0x412192840204 0x34100806014 [(5,.c 0 0x582010842004 0x44180042000 0x4c4200800024)]),(47,.s 0 0x922010806004 0xf0102046a00 0x850302800824 [(4,.s 0 0x812202004004 0x1c2002840800 0x150210804814 [(32,.c 0 0x800200044004 0x1c0100044800 0x1c0200000814)])])]),(31,.s 0 0x128280206000 0xf0000a46b00 0x15c200800910 [(5,.c 0 0x4c080a02900 0x188000242000 0x144200800920)]),(39,.s 0 0x818200006020 0x4c8102842b00 0x50312804930 [(41,.c 0 0x848000800900 0x28110000000 0x60200800900)])]
private def r26_10 : Cert := .s 0 0x310000a26004 0x44800206900 0x254000920934 [(39,.c 0 0x850000806900 0x208800026000 0x258000920930),(47,.s 0 0x810000a26004 0x140800206800 0x150000920834 [(8,.c 0 0x810000a06900 0x100800226000 0x110000920920)])]
private def r26_11 : Cert := .s 0 0x166010a46100 0x630182266004 0x254102820334 [(43,.c 0 0x2182206124 0x292000a22000 0x214180820114)]
private def r26_12 : Cert := .s 0 0xa11182a26004 0x80000206900 0x210102920934 [(37,.s 0 0xa02000806004 0x90000006900 0xa10000900934 [(17,.c 0 0x802000804124 0x92000020000 0x810000920114)])]
private def r26_13 : Cert := .s 0 0x921080246104 0x30102a66800 0x811082920b34 [(45,.s 0 0x330002a46004 0x20180246b00 0x211002900b14 [(5,.s 0 0x300000a42004 0x180242900 0x200000900924 [(36,.s 0 0x301000a02000 0x242900 0x300000800920 [(2,.c 0 0x201000802004 0x100000042800 0x300000800824)])])])]
private def orbs_26 : List (Nat × Nat × Cert) := [(0,0x3,r26_0),(3,0x1008,r26_1),(7,0x10080,r26_2),(10,0x80400,r26_3),(15,0x8040,r26_4),(22,0x400000,r26_5),(24,0x1000000,r26_6),(26,0x24000000,r26_7),(27,0x48000000,r26_8),(33,0x600000000,r26_9),(35,0x800000000,r26_10),(38,0xc000000000,r26_11),(43,0x480000000000,r26_12),(44,0x900000000000,r26_13)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_26 : checkModesOk l4_26 cands_26 modes_26 badCols_26 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_26 : checkVmCompatOk cands_26 0x3 0x7fc 0xff800 0x3ffff00000 0xc00070180c 0x30003806030 0x1c001c018001 0xe000e00000c2 0x10100800000 0x36e0e2506a350 0x1a052401a0800 0x214a408200504 0x3dbf9924d56ab compat_26 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_26 : checkCandsComplete l4_26 cands_26 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_26 : checkAutsOk l4_26 cands_26 auts_26 orbs_26 = true := by decide
private lemma nodup_26 : cands_26.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_26 : chkMode_26 0 (((1 <<< cands_26.length) - 1) - (((1 <<< cands_26.length) - 1) &&& foldOrbs orbs_26 0)) 0x233192a66004 0x460420246942 0x250500920b36 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_0 : checkCertG chkMode_26 compat_26 0x1 0x3e7ffeffefffc 6 r26_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_1 : checkCertG chkMode_26 compat_26 0x8 0x3ff3fffbfe950 6 r26_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_2 : checkCertG chkMode_26 compat_26 0x80 0x33fff7fffe914 6 r26_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_3 : checkCertG chkMode_26 compat_26 0x400 0x1ef5ffffee850 6 r26_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_4 : checkCertG chkMode_26 compat_26 0x8000 0x3f3fffbf04b74 6 r26_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_5 : checkCertG chkMode_26 compat_26 0x400000 0x3ff066d866b34 6 r26_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_6 : checkCertG chkMode_26 compat_26 0x1000000 0x3fdf1d8364b24 6 r26_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_7 : checkCertG chkMode_26 compat_26 0x4000000 0x3f3f1c2b66b34 6 r26_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_8 : checkCertG chkMode_26 compat_26 0x8000000 0x3ebdbc2966b34 6 r26_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_9 : checkCertG chkMode_26 compat_26 0x200000000 0x2dfe192a46b34 6 r26_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_10 : checkCertG chkMode_26 compat_26 0x800000000 0xb5c000b26934 6 r26_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_11 : checkCertG chkMode_26 compat_26 0x4000000000 0x27f2192a66334 6 r26_11 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_12 : checkCertG chkMode_26 compat_26 0x80000000000 0xa13182b26934 6 r26_12 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_26_13 : checkCertG chkMode_26 compat_26 0x100000000000 0x1a31182b66b34 6 r26_13 = true := by decide
private lemma orbs_ok_26 : checkOrbsG chkMode_26 compat_26 ((1 <<< cands_26.length) - 1) orbs_26 = true := by
  change checkOrbsG chkMode_26 compat_26 0x3ffffffffffff [(0,0x3,r26_0),(3,0x1008,r26_1),(7,0x10080,r26_2),(10,0x80400,r26_3),(15,0x8040,r26_4),(22,0x400000,r26_5),(24,0x1000000,r26_6),(26,0x24000000,r26_7),(27,0x48000000,r26_8),(33,0x600000000,r26_9),(35,0x800000000,r26_10),(38,0xc000000000,r26_11),(43,0x480000000000,r26_12),(44,0x900000000000,r26_13)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x3ffffffffffff - 0x1) &&& compat_26 0) = 0x3e7ffeffefffc by decide, orb_ok_26_0, Bool.true_and]
  rw [show (0x3ffffffffffff - (0x3ffffffffffff &&& 0x3)) = 0x3fffffffffffc by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffffffc &&& (1 <<< 3)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 3) = 0x8 by decide, show ((0x3fffffffffffc - 0x8) &&& compat_26 3) = 0x3ff3fffbfe950 by decide, orb_ok_26_1, Bool.true_and]
  rw [show (0x3fffffffffffc - (0x3fffffffffffc &&& 0x1008)) = 0x3ffffffffeff4 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffeff4 &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x3ffffffffeff4 - 0x80) &&& compat_26 7) = 0x33fff7fffe914 by decide, orb_ok_26_2, Bool.true_and]
  rw [show (0x3ffffffffeff4 - (0x3ffffffffeff4 &&& 0x10080)) = 0x3fffffffeef74 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffeef74 &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x3fffffffeef74 - 0x400) &&& compat_26 10) = 0x1ef5ffffee850 by decide, orb_ok_26_3, Bool.true_and]
  rw [show (0x3fffffffeef74 - (0x3fffffffeef74 &&& 0x80400)) = 0x3fffffff6eb74 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffff6eb74 &&& (1 <<< 15)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 15) = 0x8000 by decide, show ((0x3fffffff6eb74 - 0x8000) &&& compat_26 15) = 0x3f3fffbf04b74 by decide, orb_ok_26_4, Bool.true_and]
  rw [show (0x3fffffff6eb74 - (0x3fffffff6eb74 &&& 0x8040)) = 0x3fffffff66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffff66b34 &&& (1 <<< 22)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 22) = 0x400000 by decide, show ((0x3fffffff66b34 - 0x400000) &&& compat_26 22) = 0x3ff066d866b34 by decide, orb_ok_26_5, Bool.true_and]
  rw [show (0x3fffffff66b34 - (0x3fffffff66b34 &&& 0x400000)) = 0x3ffffffb66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffb66b34 &&& (1 <<< 24)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 24) = 0x1000000 by decide, show ((0x3ffffffb66b34 - 0x1000000) &&& compat_26 24) = 0x3fdf1d8364b24 by decide, orb_ok_26_6, Bool.true_and]
  rw [show (0x3ffffffb66b34 - (0x3ffffffb66b34 &&& 0x1000000)) = 0x3fffffeb66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffeb66b34 &&& (1 <<< 26)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 26) = 0x4000000 by decide, show ((0x3fffffeb66b34 - 0x4000000) &&& compat_26 26) = 0x3f3f1c2b66b34 by decide, orb_ok_26_7, Bool.true_and]
  rw [show (0x3fffffeb66b34 - (0x3fffffeb66b34 &&& 0x24000000)) = 0x3ffffdab66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffdab66b34 &&& (1 <<< 27)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 27) = 0x8000000 by decide, show ((0x3ffffdab66b34 - 0x8000000) &&& compat_26 27) = 0x3ebdbc2966b34 by decide, orb_ok_26_8, Bool.true_and]
  rw [show (0x3ffffdab66b34 - (0x3ffffdab66b34 &&& 0x48000000)) = 0x3ffff92b66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffff92b66b34 &&& (1 <<< 33)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 33) = 0x200000000 by decide, show ((0x3ffff92b66b34 - 0x200000000) &&& compat_26 33) = 0x2dfe192a46b34 by decide, orb_ok_26_9, Bool.true_and]
  rw [show (0x3ffff92b66b34 - (0x3ffff92b66b34 &&& 0x600000000)) = 0x3fff992b66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fff992b66b34 &&& (1 <<< 35)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 35) = 0x800000000 by decide, show ((0x3fff992b66b34 - 0x800000000) &&& compat_26 35) = 0xb5c000b26934 by decide, orb_ok_26_10, Bool.true_and]
  rw [show (0x3fff992b66b34 - (0x3fff992b66b34 &&& 0x800000000)) = 0x3fff192b66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fff192b66b34 &&& (1 <<< 38)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 38) = 0x4000000000 by decide, show ((0x3fff192b66b34 - 0x4000000000) &&& compat_26 38) = 0x27f2192a66334 by decide, orb_ok_26_11, Bool.true_and]
  rw [show (0x3fff192b66b34 - (0x3fff192b66b34 &&& 0xc000000000)) = 0x3ff3192b66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ff3192b66b34 &&& (1 <<< 43)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 43) = 0x80000000000 by decide, show ((0x3ff3192b66b34 - 0x80000000000) &&& compat_26 43) = 0xa13182b26934 by decide, orb_ok_26_12, Bool.true_and]
  rw [show (0x3ff3192b66b34 - (0x3ff3192b66b34 &&& 0x480000000000)) = 0x3b73192b66b34 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3b73192b66b34 &&& (1 <<< 44)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 44) = 0x100000000000 by decide, show ((0x3b73192b66b34 - 0x100000000000) &&& compat_26 44) = 0x1a31182b66b34 by decide, orb_ok_26_13, Bool.true_and]
  rw [show (0x3b73192b66b34 - (0x3b73192b66b34 &&& 0x900000000000)) = 0x3273192b66b34 by decide]
  rfl
private lemma no_targets_26 : noTargetsOrbs orbs_26 = true := by decide
private lemma close_cls_26 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 26)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_26 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_26 vm_ok_26 comp_ok_26 auts_ok_26 nodup_26 root_col_26 orbs_ok_26 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_26 Pt]; decide)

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
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1) :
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
  have hW0' : (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1 := by
    rw [hW_map 0]; exact hW0
  have hmem := nk6_cid_mem_H1 hcid hL4_tgt hW0'
  simp only [nk6H1Cids, List.mem_cons, List.not_mem_nil, or_false] at hmem

  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_cls_21 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_22 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_23 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_24 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_25 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_26 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7

end E19NonK6_H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L _L3 _hsize hlin _hcov _hMcore _hlo hL3_le13 _hLlo _hLhi _hsupp hb4 hn4 hno3 _hWne2 hno7 hdisj hW0
  exact False.elim (E19NonK6_H1.solve_main hlin hL3_le13 hb4 hn4 hno3 hno7 hdisj hW0)
