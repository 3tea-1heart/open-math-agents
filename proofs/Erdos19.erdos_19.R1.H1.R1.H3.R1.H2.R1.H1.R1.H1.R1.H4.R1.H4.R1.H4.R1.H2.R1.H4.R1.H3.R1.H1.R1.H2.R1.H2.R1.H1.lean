import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
Proof of `H1` (`L_4 = K_6`, `n = 13`, `n_4 = 6`, `8 <= |L_3| <= 13`, `|W_0| != 2`, no 7-coloring).
Every pairwise-intersecting family of six 4-blocks on 13 vertices with `|W_0| <= 1` is isomorphic
to one of three canonical classes (#19, #20, #27). Classes #19 and #20 are completely refuted by
hitting-set 7-coloring certificates; class #27 reduces to a single 7-triangle family `T_*` closed
at `k = 8` via an explicit 7-edge matching on vertex 12 leaving zero 2-core.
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

-- ========== k6_bridge_part.lean ==========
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

lemma mapFam_hMcore (σ : Equiv.Perm (Fin 13)) {L : Finset Block13}
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ M ⊆ mapFam σ L, (∀ a ∈ (mapFam σ L).filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑((mapFam σ L).filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨M, hML, hL3M, hdeg, hno⟩ := hMcore
  refine ⟨mapFam σ M, Finset.image_subset_image hML, ?_, ?_, ?_⟩
  · intro a ha
    rw [mapFam_filter_card] at ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨x, hL3M x hx, rfl⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have heq : ((mapFam σ M).erase (mapBlk σ x)).filter (fun b => (mapBlk σ x ∩ b).Nonempty) =
        ((M.erase x).filter (fun b => (x ∩ b).Nonempty)).image (mapBlk σ) := by
      ext y; simp only [mem_filter, mem_erase, mapFam, mem_image]
      constructor
      · rintro ⟨⟨hne, ⟨z, hz, rfl⟩⟩, hi⟩
        exact ⟨z, ⟨⟨fun h => hne (h ▸ rfl), hz⟩, (mapBlk_inter_nonempty σ x z).mp hi⟩, rfl⟩
      · rintro ⟨z, ⟨⟨hne, hz⟩, hi⟩, rfl⟩
        exact ⟨⟨fun h => hne (mapBlk_inj σ h), ⟨z, hz, rfl⟩⟩, (mapBlk_inter_nonempty σ x z).mpr hi⟩
    rw [heq, Finset.card_image_of_injective _ (mapBlk_inj σ)]
    exact hdeg x hx
  · rintro ⟨k, c3, N, hc3, hNm, hNd, hdeg13, h2core⟩
    apply hno
    let N' : Fin k → Finset Block13 := fun c => (N c).image (mapBlk σ.symm)
    have hmap_inv : ∀ b, mapBlk σ.symm (mapBlk σ b) = b := by
      intro b; ext v; simp [mapBlk]
    have hmap_inv2 : ∀ b, mapBlk σ (mapBlk σ.symm b) = b := by
      intro b; ext v; simp [mapBlk]
    have hrem_eq : ∀ v : Fin 13,
        ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card =
        (((mapFam σ M).filter fun e => e.card = 2 ∧ σ v ∈ e) \ Finset.univ.biUnion N).card := by
      intro v
      have hset : (((mapFam σ M).filter fun e => e.card = 2 ∧ σ v ∈ e) \ Finset.univ.biUnion N) =
          ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').image (mapBlk σ) := by
        ext y; simp only [mem_sdiff, mem_filter, mem_biUnion, mem_univ, true_and, mapFam, mem_image, N']
        constructor
        · rintro ⟨⟨⟨x, hx, rfl⟩, hc, hv⟩, hnot⟩
          refine ⟨x, ⟨⟨hx, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hv⟩, ?_⟩, rfl⟩
          rintro ⟨c, z, hz, heq⟩
          apply hnot; refine ⟨c, ?_⟩
          have : z = mapBlk σ x := by rw [← heq, hmap_inv2]
          exact this ▸ hz
        · rintro ⟨x, ⟨⟨hx, hc, hv⟩, hnot⟩, rfl⟩
          refine ⟨⟨⟨x, hx, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hv⟩, ?_⟩
          rintro ⟨c, hcN⟩
          exact hnot ⟨c, mapBlk σ x, hcN, hmap_inv x⟩
      rw [hset, Finset.card_image_of_injective _ (mapBlk_inj σ)]
    refine ⟨k, fun A => c3 ⟨mapBlk σ A.1, by rw [mapFam_filter_card]; exact mem_image.mpr ⟨A.1, A.2, rfl⟩⟩, N', ?_, ?_, ?_, ?_, ?_⟩
    · intro A B hAB hne
      apply hc3
      · intro heq; exact hAB (Subtype.ext (mapBlk_inj σ (congrArg Subtype.val heq)))
      · exact (mapBlk_inter_nonempty σ A.1 B.1).mpr hne
    · intro c e1 he1 e2 he2 hne
      obtain ⟨y1, hy1, rfl⟩ := mem_image.mp he1
      obtain ⟨y2, hy2, rfl⟩ := mem_image.mp he2
      exact (mapBlk_disjoint σ.symm y1 y2).mpr (hNm c y1 hy1 y2 hy2 (fun h => hne (h ▸ rfl)))
    · intro A e he
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      have hd := hNd ⟨mapBlk σ A.1, by rw [mapFam_filter_card]; exact mem_image.mpr ⟨A.1, A.2, rfl⟩⟩ y hy
      have := (mapBlk_disjoint σ.symm (mapBlk σ A.1) y).mpr hd
      simpa [hmap_inv] using this
    · intro v; rw [hrem_eq v]; exact hdeg13 (σ v)
    · intro B hB hBne
      let B' : Finset (Fin 13) := B.map σ.toEmbedding
      have hB'sub : B' ⊆ Finset.univ.filter (fun v =>
          k + (((mapFam σ M).filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) := by
        intro w hw
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
        have hv' := (mem_filter.mp (hB hv)).2
        exact mem_filter.mpr ⟨mem_univ _, by simp only [Equiv.toEmbedding_apply]; rw [← hrem_eq v]; exact hv'⟩
      obtain ⟨y, hy, hyle⟩ := h2core B' hB'sub (Finset.map_nonempty.mpr hBne)
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      refine ⟨x, hx, ?_⟩
      have hset : ((((mapFam σ M).filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => σ x ∈ e ∧ e ⊆ B') =
          (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N').filter
          fun e => x ∈ e ∧ e ⊆ B).image (mapBlk σ) := by
        ext e; simp only [mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and, mapFam, mem_image, N']
        constructor
        · rintro ⟨⟨⟨⟨z, hz, rfl⟩, hc⟩, hnot⟩, hxmem, hsub⟩
          refine ⟨z, ⟨⟨⟨hz, by simpa [mapBlk_card] using hc⟩, ?_⟩, by simpa [mapBlk] using hxmem, ?_⟩, rfl⟩
          · rintro ⟨c, w, hw, heq⟩; apply hnot; exact ⟨c, (by rw [← heq, hmap_inv2] : w = mapBlk σ z) ▸ hw⟩
          · intro u hu; have := hsub (mem_map.mpr ⟨u, hu, rfl⟩); simpa [B'] using this
        · rintro ⟨z, ⟨⟨⟨hz, hc⟩, hnot⟩, hxmem, hsub⟩, rfl⟩
          refine ⟨⟨⟨⟨z, hz, rfl⟩, by simpa [mapBlk_card] using hc⟩, ?_⟩, by simpa [mapBlk] using hxmem, ?_⟩
          · rintro ⟨c, hcN⟩; exact hnot ⟨c, mapBlk σ z, hcN, hmap_inv z⟩
          · intro w hw; obtain ⟨u, hu, rfl⟩ := mem_map.mp hw; exact mem_map.mpr ⟨u, hsub hu, rfl⟩
      simp only [Equiv.toEmbedding_apply] at hyle; rw [hset, Finset.card_image_of_injective _ (mapBlk_inj σ)] at hyle
      exact hyle

-- ## 2. Exact `k = 8` closure of unique Class #27 `T_*` family

def canon19Masks : List Nat := [0x000f, 0x0071, 0x0381, 0x1c01, 0x0492, 0x0922]
def canon20Masks : List Nat := [0x000f, 0x0071, 0x0381, 0x0492, 0x0922, 0x1114]
def canon27Masks : List Nat := [0x000f, 0x0071, 0x0381, 0x0492, 0x0922, 0x0a14]

-- Exact 7 three-blocks of T_* in Class #27:
-- {0,10,11}=0xc01, {1,6,9}=0x242, {2,5,10}=0x424, {2,6,7}=0x0c4,
-- {3,4,8}=0x118, {3,5,7}=0x0a8, {3,6,10}=0x448
def tstar27Masks : List Nat := [0x0c01, 0x0242, 0x0424, 0x00c4, 0x0118, 0x00a8, 0x0448]

def l3star27Masks : List Nat := canon27Masks ++ tstar27Masks

-- Explicit 8-coloring of l3star27Masks (13 blocks -> Fin 8):
def col8Tstar (m : Nat) : Fin 8 :=
  if m == 0x000f then 0
  else if m == 0x0071 then 1
  else if m == 0x0381 || m == 0x0424 then 2
  else if m == 0x0492 then 3
  else if m == 0x0922 || m == 0x00c4 then 4
  else if m == 0x0a14 || m == 0x00a8 then 5
  else if m == 0x0c01 || m == 0x0242 || m == 0x0118 then 6
  else 7

-- Explicit 7 edges at vertex 12 for colors 0..6:
-- c=0: {12,4}, c=1: {12,1}, c=2: {12,3}, c=3: {12,0}, c=4: {12,9}, c=5: {12,6}, c=6: {12,2}, c=7: empty
def matchEdge27 (c : Fin 8) : Finset Block13 :=
  match c.1 with
  | 0 => {({(12 : Fin 13), (4 : Fin 13)} : Block13)}
  | 1 => {({(12 : Fin 13), (1 : Fin 13)} : Block13)}
  | 2 => {({(12 : Fin 13), (3 : Fin 13)} : Block13)}
  | 3 => {({(12 : Fin 13), (0 : Fin 13)} : Block13)}
  | 4 => {({(12 : Fin 13), (9 : Fin 13)} : Block13)}
  | 5 => {({(12 : Fin 13), (6 : Fin 13)} : Block13)}
  | 6 => {({(12 : Fin 13), (2 : Fin 13)} : Block13)}
  | _ => ∅

def matchEdge27Mask (c : Fin 8) : Nat :=
  match c.1 with
  | 0 => (1 <<< 12) ||| (1 <<< 4)
  | 1 => (1 <<< 12) ||| (1 <<< 1)
  | 2 => (1 <<< 12) ||| (1 <<< 3)
  | 3 => (1 <<< 12) ||| (1 <<< 0)
  | 4 => (1 <<< 12) ||| (1 <<< 9)
  | 5 => (1 <<< 12) ||| (1 <<< 6)
  | 6 => (1 <<< 12) ||| (1 <<< 2)
  | _ => 0

lemma matchEdge27_blkMask (c : Fin 8) (e : Block13) (he : e ∈ matchEdge27 c) :
    blkMask e = matchEdge27Mask c := by
  fin_cases c <;> simp [matchEdge27] at he <;> subst he <;>
    simp [blkMask, matchEdge27Mask]

lemma col8Tstar_proper :
    ∀ a ∈ l3star27Masks, ∀ b ∈ l3star27Masks, a ≠ b → (a &&& b) ≠ 0 → col8Tstar a ≠ col8Tstar b := by
  decide

lemma matchEdge27Mask_disj :
    ∀ a ∈ l3star27Masks, ∀ c : Fin 8, col8Tstar a = c → (a &&& matchEdge27Mask c) = 0 := by
  decide

lemma matchEdge27_disj (a : Nat) (ha : a ∈ l3star27Masks) (c : Fin 8) (hc : col8Tstar a = c)
    (e : Block13) (he : e ∈ matchEdge27 c) : (a &&& blkMask e) = 0 := by
  rw [matchEdge27_blkMask c e he]
  exact matchEdge27Mask_disj a ha c hc

lemma tstar27_deg2_le4 :
    ∀ v : Fin 13, v ≠ 12 →
      (Finset.univ.filter fun u : Fin 13 => u ≠ v ∧
        ∀ m ∈ l3star27Masks, !((m.testBit v.1) && (m.testBit u.1))).card ≤ 4 := by
  decide

lemma tstar27_v12_uncov_le5 :
    (Finset.univ.filter fun u : Fin 13 => u ≠ 12 ∧
      u ∉ ({(4 : Fin 13), 1, 3, 0, 9, 6, 2} : Finset (Fin 13))).card ≤ 5 := by
  decide

lemma close_cls27_Tstar {L : Finset Block13}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_eq : ∀ m, m ∈ l3star27Masks ↔ ∃ b ∈ L.filter (fun b => 3 ≤ b.card), blkMask b = m) :
    False := by
  obtain ⟨M, hML, _, _, hno⟩ := hMcore
  apply hno
  refine ⟨8, fun A => col8Tstar (blkMask A.1), matchEdge27, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hAB hne
    have hA : blkMask A.1 ∈ l3star27Masks := (hL3_eq _).mpr ⟨A.1, A.2, rfl⟩
    have hB : blkMask B.1 ∈ l3star27Masks := (hL3_eq _).mpr ⟨B.1, B.2, rfl⟩
    have hne_m : blkMask A.1 ≠ blkMask B.1 := fun h => hAB (Subtype.ext (blkMask_inj h))
    have hand : (blkMask A.1 &&& blkMask B.1) ≠ 0 := by
      intro h0; exact Finset.not_disjoint_iff_nonempty_inter.mpr hne ((blkMask_and_eq_zero_iff A.1 B.1).mp h0)
    exact col8Tstar_proper _ hA _ hB hne_m hand
  · intro c e1 he1 e2 he2 hne
    exfalso; apply hne
    fin_cases c <;> simp [matchEdge27] at he1 he2 <;> rw [he1, he2]
  · intro A e he
    have hA : blkMask A.1 ∈ l3star27Masks := (hL3_eq _).mpr ⟨A.1, A.2, rfl⟩
    exact (blkMask_and_eq_zero_iff A.1 e).mp (matchEdge27_disj _ hA _ rfl e he)
  · intro v
    -- Count remaining 2-edges at v by mapping each e = {v, u} to its other endpoint u!
    have hother : ∀ e ∈ M.filter (fun e => e.card = 2 ∧ v ∈ e), ∃ u : Fin 13, u ≠ v ∧ e = {v, u} := by
      intro e he
      obtain ⟨_, hc2, hv⟩ := mem_filter.mp he
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      rcases mem_insert.mp hv with rfl | hb
      · exact ⟨b, hab.symm, rfl⟩
      · have hbv : v = b := mem_singleton.mp hb
        subst hbv; exact ⟨a, hab, Finset.pair_comm a v⟩
    by_cases hv12 : v = 12
    · subst hv12
      have hsub : ((M.filter fun e => e.card = 2 ∧ (12 : Fin 13) ∈ e) \ Finset.univ.biUnion matchEdge27) ⊆
          (Finset.univ.filter fun u : Fin 13 => u ≠ 12 ∧
            u ∉ ({(4 : Fin 13), 1, 3, 0, 9, 6, 2} : Finset (Fin 13))).image (fun u => {(12 : Fin 13), u}) := by
        intro e he
        obtain ⟨heM, henot⟩ := mem_sdiff.mp he
        obtain ⟨u, hu12, rfl⟩ := hother e heM
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, hu12, ?_⟩, rfl⟩
        intro hu_in
        have hnotc : ∀ c : Fin 8, ({(12 : Fin 13), u} : Block13) ∉ matchEdge27 c :=
          fun c hc => henot (mem_biUnion.mpr ⟨c, mem_univ _, hc⟩)
        simp only [mem_insert, mem_singleton] at hu_in
        rcases hu_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hnotc 0 (by simp [matchEdge27])
        · exact hnotc 1 (by simp [matchEdge27])
        · exact hnotc 2 (by simp [matchEdge27])
        · exact hnotc 3 (by simp [matchEdge27])
        · exact hnotc 4 (by simp [matchEdge27])
        · exact hnotc 5 (by simp [matchEdge27])
        · exact hnotc 6 (by simp [matchEdge27])
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h5 := tstar27_v12_uncov_le5
      omega
    · have hsub : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion matchEdge27) ⊆
          (Finset.univ.filter fun u : Fin 13 => u ≠ v ∧
            ∀ m ∈ l3star27Masks, !((m.testBit v.1) && (m.testBit u.1))).image (fun u => {v, u}) := by
        intro e he
        obtain ⟨heM, _⟩ := mem_sdiff.mp he
        obtain ⟨u, huv, rfl⟩ := hother e heM
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv, ?_⟩, rfl⟩
        intro m hm
        obtain ⟨b, hb3, rfl⟩ := (hL3_eq m).mp hm
        have hbL := (mem_filter.mp hb3).1
        have heL : ({v, u} : Block13) ∈ L := hML (mem_filter.mp heM).1
        have hne_eb : ({v, u} : Block13) ≠ b := by
          intro heq; have hc := (mem_filter.mp hb3).2; rw [← heq] at hc
          have : ({v, u} : Block13).card = 2 := Finset.card_pair huv.symm; omega
        have hlin_eb := hlin _ heL _ hbL hne_eb
        rw [blkMask_testBit_fin, blkMask_testBit_fin]
        by_contra hboth
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hboth
        have hsub2 : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ b := by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨mem_insert_self _ _, hboth.1⟩
          · rw [mem_singleton.mp hx']; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hboth.2⟩
        have hc2 := Finset.card_le_card hsub2
        rw [Finset.card_pair huv.symm] at hc2
        omega
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h4 := tstar27_deg2_le4 v hv12
      omega
  · -- Zero 2-core: every v != 12 has rem(v) <= 4, so 8 + rem(v) <= 12 < 13, hence B subset {12}!
    intro B hB hBne
    obtain ⟨x, hxB⟩ := hBne
    refine ⟨x, hxB, ?_⟩
    have hBsub12 : B ⊆ {(12 : Fin 13)} := by
      intro v hvB
      by_contra hv12
      have hv12' : v ≠ 12 := fun h => hv12 (mem_singleton.mpr h)
      have hveq : 8 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion matchEdge27).card = 13 :=
        (mem_filter.mp (hB hvB)).2
      -- Same bound: card <= 4!
      have hother : ∀ e ∈ M.filter (fun e => e.card = 2 ∧ v ∈ e), ∃ u : Fin 13, u ≠ v ∧ e = {v, u} := by
        intro e he
        obtain ⟨_, hc2, hv⟩ := mem_filter.mp he
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
        rcases mem_insert.mp hv with rfl | hb
        · exact ⟨b, hab.symm, rfl⟩
        · have hbv : v = b := mem_singleton.mp hb; subst hbv; exact ⟨a, hab, Finset.pair_comm a v⟩
      have hsub : ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion matchEdge27) ⊆
          (Finset.univ.filter fun u : Fin 13 => u ≠ v ∧
            ∀ m ∈ l3star27Masks, !((m.testBit v.1) && (m.testBit u.1))).image (fun u => {v, u}) := by
        intro e he
        obtain ⟨heM, _⟩ := mem_sdiff.mp he
        obtain ⟨u, huv, rfl⟩ := hother e heM
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, huv, ?_⟩, rfl⟩
        intro m hm
        obtain ⟨b, hb3, rfl⟩ := (hL3_eq m).mp hm
        have hbL := (mem_filter.mp hb3).1
        have heL : ({v, u} : Block13) ∈ L := hML (mem_filter.mp heM).1
        have hne_eb : ({v, u} : Block13) ≠ b := by
          intro heq; have hc := (mem_filter.mp hb3).2; rw [← heq] at hc
          have : ({v, u} : Block13).card = 2 := Finset.card_pair huv.symm; omega
        have hlin_eb := hlin _ heL _ hbL hne_eb
        rw [blkMask_testBit_fin, blkMask_testBit_fin]
        by_contra hboth
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hboth
        have hsub2 : ({v, u} : Block13) ⊆ ({v, u} : Block13) ∩ b := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨mem_insert_self _ _, hboth.1⟩
          · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hboth.2⟩
        have hc2 := Finset.card_le_card hsub2
        rw [Finset.card_pair huv.symm] at hc2
        omega
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have h4 := tstar27_deg2_le4 v hv12'
      omega
    have hempty : (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion matchEdge27).filter
        fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨he1, _, heB⟩ := mem_filter.mp he
      have hc2 : e.card = 2 := (mem_filter.mp (mem_sdiff.mp he1).1).2
      have hle := Finset.card_le_card (heB.trans hBsub12)
      simp at hle; omega
    simp [hempty]

-- ## 3. Classification of `L_4 = K_6` into #19, #20, #27

def k6RemMasks : List Nat := [0x1c01,0x922,0x1122,0xa22,0x1222,0x942,0x1142,0xa42,0x1242,0x914,0x1114,0xa14,0x1214,0x8a4,0x10a4,0x524,0x624,0x8c4,0x10c4,0x544,0x644,0x918,0x1118,0xa18,0x1218,0x8a8,0x10a8,0x528,0x628,0x8c8,0x10c8,0x548,0x648]

def k6B4Table : List (Nat × Nat × List Nat) := [
  (0x1c01, 0, [0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x922, 1, [0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x1122, 1, [0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (0xa22, 1, [0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0x1222, 1, [0,1,2,3,4,5,6,7,9,8,10,12,11]),
  (0x942, 1, [0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (0x1142, 1, [0,1,2,3,4,6,5,7,8,9,10,12,11]),
  (0xa42, 1, [0,1,2,3,4,6,5,7,9,8,10,11,12]),
  (0x1242, 1, [0,1,2,3,4,6,5,7,9,8,10,12,11]),
  (0x914, 1, [0,4,5,6,1,2,3,7,8,9,10,11,12]),
  (0x1114, 1, [0,4,5,6,1,2,3,7,8,9,10,12,11]),
  (0xa14, 1, [0,4,5,6,1,2,3,7,9,8,10,11,12]),
  (0x1214, 1, [0,4,5,6,1,2,3,7,9,8,10,12,11]),
  (0x8a4, 1, [0,4,5,6,7,8,9,1,2,3,10,11,12]),
  (0x10a4, 1, [0,4,5,6,7,8,9,1,2,3,10,12,11]),
  (0x524, 2, [0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x624, 2, [0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0x8c4, 1, [0,4,5,6,7,9,8,1,2,3,10,11,12]),
  (0x10c4, 1, [0,4,5,6,7,9,8,1,2,3,10,12,11]),
  (0x544, 2, [0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (0x644, 2, [0,1,2,3,4,6,5,7,9,8,10,11,12]),
  (0x918, 1, [0,4,6,5,1,2,3,7,8,9,10,11,12]),
  (0x1118, 1, [0,4,6,5,1,2,3,7,8,9,10,12,11]),
  (0xa18, 1, [0,4,6,5,1,2,3,7,9,8,10,11,12]),
  (0x1218, 1, [0,4,6,5,1,2,3,7,9,8,10,12,11]),
  (0x8a8, 1, [0,4,6,5,7,8,9,1,2,3,10,11,12]),
  (0x10a8, 1, [0,4,6,5,7,8,9,1,2,3,10,12,11]),
  (0x528, 2, [0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (0x628, 2, [0,1,3,2,4,5,6,7,9,8,10,11,12]),
  (0x8c8, 1, [0,4,6,5,7,9,8,1,2,3,10,11,12]),
  (0x10c8, 1, [0,4,6,5,7,9,8,1,2,3,10,12,11]),
  (0x548, 2, [0,1,3,2,4,6,5,7,8,9,10,11,12]),
  (0x648, 2, [0,1,3,2,4,6,5,7,9,8,10,11,12])
]

def k6B5Table : List (Nat × Nat × Nat × List Nat) := [
  (0, 0x922, 0, [0,1,2,3,8,7,9,5,4,6,11,10,12]),
  (0, 0x1122, 0, [0,1,2,3,8,7,9,5,4,6,11,12,10]),
  (0, 0xa22, 0, [0,1,2,3,8,7,9,5,6,4,11,10,12]),
  (0, 0x1222, 0, [0,1,2,3,8,7,9,5,6,4,11,12,10]),
  (0, 0x942, 0, [0,1,2,3,8,9,7,5,4,6,11,10,12]),
  (0, 0x1142, 0, [0,1,2,3,8,9,7,5,4,6,11,12,10]),
  (0, 0xa42, 0, [0,1,2,3,8,9,7,5,6,4,11,10,12]),
  (0, 0x1242, 0, [0,1,2,3,8,9,7,5,6,4,11,12,10]),
  (0, 0x914, 0, [0,8,7,9,1,2,3,5,4,6,11,10,12]),
  (0, 0x1114, 0, [0,8,7,9,1,2,3,5,4,6,11,12,10]),
  (0, 0xa14, 0, [0,8,7,9,1,2,3,5,6,4,11,10,12]),
  (0, 0x1214, 0, [0,8,7,9,1,2,3,5,6,4,11,12,10]),
  (0, 0x8a4, 0, [0,8,7,9,5,4,6,1,2,3,11,10,12]),
  (0, 0x10a4, 0, [0,8,7,9,5,4,6,1,2,3,11,12,10]),
  (0, 0x524, 0, [0,8,7,9,5,4,6,11,10,12,1,2,3]),
  (0, 0x624, 0, [0,8,7,9,5,4,6,11,12,10,1,2,3]),
  (0, 0x8c4, 0, [0,8,7,9,5,6,4,1,2,3,11,10,12]),
  (0, 0x10c4, 0, [0,8,7,9,5,6,4,1,2,3,11,12,10]),
  (0, 0x544, 0, [0,8,7,9,5,6,4,11,10,12,1,2,3]),
  (0, 0x644, 0, [0,8,7,9,5,6,4,11,12,10,1,2,3]),
  (0, 0x918, 0, [0,8,9,7,1,2,3,5,4,6,11,10,12]),
  (0, 0x1118, 0, [0,8,9,7,1,2,3,5,4,6,11,12,10]),
  (0, 0xa18, 0, [0,8,9,7,1,2,3,5,6,4,11,10,12]),
  (0, 0x1218, 0, [0,8,9,7,1,2,3,5,6,4,11,12,10]),
  (0, 0x8a8, 0, [0,8,9,7,5,4,6,1,2,3,11,10,12]),
  (0, 0x10a8, 0, [0,8,9,7,5,4,6,1,2,3,11,12,10]),
  (0, 0x528, 0, [0,8,9,7,5,4,6,11,10,12,1,2,3]),
  (0, 0x628, 0, [0,8,9,7,5,4,6,11,12,10,1,2,3]),
  (0, 0x8c8, 0, [0,8,9,7,5,6,4,1,2,3,11,10,12]),
  (0, 0x10c8, 0, [0,8,9,7,5,6,4,1,2,3,11,12,10]),
  (0, 0x548, 0, [0,8,9,7,5,6,4,11,10,12,1,2,3]),
  (0, 0x648, 0, [0,8,9,7,5,6,4,11,12,10,1,2,3]),
  (1, 0x1c01, 0, [0,1,2,3,8,7,9,5,4,6,11,10,12]),
  (1, 0x1242, 0, [1,0,2,3,8,5,11,7,4,10,9,6,12]),
  (1, 0x1114, 1, [8,1,5,11,0,7,9,2,4,12,3,10,6]),
  (1, 0xa14, 2, [0,4,5,6,1,2,3,7,9,8,10,11,12]),
  (1, 0x10a4, 1, [8,1,5,11,7,0,9,4,2,12,10,3,6]),
  (1, 0x624, 2, [0,4,5,6,2,1,3,9,7,8,11,10,12]),
  (1, 0x8c4, 2, [0,4,5,6,7,9,8,1,2,3,10,11,12]),
  (1, 0x544, 2, [0,4,5,6,9,7,8,2,1,3,11,10,12]),
  (1, 0x1118, 1, [8,1,11,5,0,7,9,2,4,12,3,10,6]),
  (1, 0xa18, 2, [0,4,6,5,1,2,3,7,9,8,10,11,12]),
  (1, 0x10a8, 1, [8,1,11,5,7,0,9,4,2,12,10,3,6]),
  (1, 0x628, 2, [0,4,6,5,2,1,3,9,7,8,11,10,12]),
  (1, 0x8c8, 2, [0,4,6,5,7,9,8,1,2,3,10,11,12]),
  (1, 0x548, 2, [0,4,6,5,9,7,8,2,1,3,11,10,12]),
  (2, 0x1c01, 0, [0,8,7,9,5,4,6,11,10,12,1,2,3]),
  (2, 0xa22, 2, [0,4,5,6,2,1,3,9,8,7,11,10,12]),
  (2, 0x1222, 2, [0,4,5,6,2,1,3,9,8,7,11,12,10]),
  (2, 0x942, 2, [0,4,5,6,9,8,7,2,1,3,11,10,12]),
  (2, 0x1142, 2, [0,4,5,6,9,8,7,2,1,3,11,12,10]),
  (2, 0xa14, 2, [0,5,4,6,1,2,3,8,9,7,11,10,12]),
  (2, 0x1214, 2, [0,5,4,6,1,2,3,8,9,7,11,12,10]),
  (2, 0x8c4, 2, [0,5,4,6,8,9,7,1,2,3,11,10,12]),
  (2, 0x10c4, 2, [0,5,4,6,8,9,7,1,2,3,11,12,10]),
  (2, 0x918, 2, [1,8,11,5,0,2,3,7,4,10,9,6,12]),
  (2, 0x1118, 2, [1,8,11,5,0,2,3,7,4,10,9,12,6]),
  (2, 0x8a8, 2, [1,11,8,5,2,0,3,4,7,10,9,6,12]),
  (2, 0x10a8, 2, [1,11,8,5,2,0,3,4,7,10,9,12,6])
]

def permApplyMask (p : List Nat) (m : Nat) : Nat :=
  (List.range 13).foldl (fun acc v => if m.testBit v then acc ||| (1 <<< p.getD v 0) else acc) 0

def isPerm13 (p : List Nat) : Bool :=
  p.length == 13 && (List.range 13).all (fun v => p.contains v)

def k6OrbRep (oid : Nat) : Nat :=
  match oid with
  | 0 => 0x1c01
  | 1 => 0x0922
  | _ => 0x0524

def k6TargetMasks (code : Nat) : List Nat :=
  match code with
  | 0 => canon19Masks
  | 1 => canon20Masks
  | _ => canon27Masks

def checkK6B4Table : Bool :=
  k6B4Table.all fun (m, oid, p) =>
    isPerm13 p &&
    ([0x000f, 0x0071, 0x0381, 0x0492].all fun b => [0x000f, 0x0071, 0x0381, 0x0492].contains (permApplyMask p b)) &&
    permApplyMask p m == k6OrbRep oid

def checkK6B4Complete : Bool :=
  k6RemMasks.all fun m => k6B4Table.any fun (m', _, _) => m' == m

def checkK6B5Table : Bool :=
  k6B5Table.all fun (oid, m5, code, p) =>
    isPerm13 p &&
    ([0x000f, 0x0071, 0x0381, 0x0492, k6OrbRep oid, m5].all fun b =>
      (k6TargetMasks code).contains (permApplyMask p b))

def checkK6B5Complete : Bool :=
  ([0, 1, 2] : List Nat).all fun oid =>
    let b4 := k6OrbRep oid
    k6RemMasks.all fun m5 =>
      if m5 == b4 then true
      else
        let x := b4 &&& m5
        if x == 0 || (x &&& (x - 1)) != 0 then true
        else
          let u := 0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 ||| b4 ||| m5
          -- check |union| >= 12, i.e., miss = 0x1fff - u has <= 1 bit!
          let miss := 0x1fff - u
          if (miss &&& (miss - 1)) != 0 then true
          else k6B5Table.any fun (o', m5', _, _) => o' == oid && m5' == m5

lemma k6B4Table_ok : checkK6B4Table = true := by decide
lemma k6B4Complete_ok : checkK6B4Complete = true := by decide
lemma k6B5Table_ok : checkK6B5Table = true := by decide
lemma k6B5Complete_ok : checkK6B5Complete = true := by decide

end E19K6Bridge

-- ========== k6_logic_part.lean ==========

namespace E19K6Bridge

open Finset E19CertV2
open scoped Classical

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

-- ## 5. Classification of `L_4 = K_6` into `#19`, `#20`, `#27`

lemma exists_perm_of_parts {A B C D : Finset (Fin 13)} {v0 : Fin 13}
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
    have hne : ∀ {x y : Fin 13} {S T : Finset (Fin 13)}, Disjoint S T → x ∈ S → y ∈ T → x = y → False :=
      fun h hx hy heq => Finset.disjoint_left.mp h hx (heq ▸ hy)
    have hA : g 1 ∈ ({a1, a2, a3} : Finset (Fin 13)) ∧ g 2 ∈ ({a1, a2, a3} : Finset (Fin 13)) ∧ g 3 ∈ ({a1, a2, a3} : Finset (Fin 13)) := by simp [g]
    have hB : g 4 ∈ ({b1, b2, b3} : Finset (Fin 13)) ∧ g 5 ∈ ({b1, b2, b3} : Finset (Fin 13)) ∧ g 6 ∈ ({b1, b2, b3} : Finset (Fin 13)) := by simp [g]
    have hC : g 7 ∈ ({c1, c2, c3} : Finset (Fin 13)) ∧ g 8 ∈ ({c1, c2, c3} : Finset (Fin 13)) ∧ g 9 ∈ ({c1, c2, c3} : Finset (Fin 13)) := by simp [g]
    have hD : g 10 ∈ ({d1, d2, d3} : Finset (Fin 13)) ∧ g 11 ∈ ({d1, d2, d3} : Finset (Fin 13)) ∧ g 12 ∈ ({d1, d2, d3} : Finset (Fin 13)) := by simp [g]
    have hcls : ∀ k : Fin 13,
        (k = 0 ∧ g k = v0) ∨
        (k ∈ ({1, 2, 3} : Finset (Fin 13)) ∧ g k ∈ ({a1, a2, a3} : Finset (Fin 13))) ∨
        (k ∈ ({4, 5, 6} : Finset (Fin 13)) ∧ g k ∈ ({b1, b2, b3} : Finset (Fin 13))) ∨
        (k ∈ ({7, 8, 9} : Finset (Fin 13)) ∧ g k ∈ ({c1, c2, c3} : Finset (Fin 13))) ∨
        (k ∈ ({10, 11, 12} : Finset (Fin 13)) ∧ g k ∈ ({d1, d2, d3} : Finset (Fin 13))) := by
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
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; exact hσg 1
      · right; left; exact hσg 2
      · right; right; exact hσg 3
    · rintro (rfl | rfl | rfl)
      · exact ⟨a1, by simp, hσg 1⟩
      · exact ⟨a2, by simp, hσg 2⟩
      · exact ⟨a3, by simp, hσg 3⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; exact hσg 4
      · right; left; exact hσg 5
      · right; right; exact hσg 6
    · rintro (rfl | rfl | rfl)
      · exact ⟨b1, by simp, hσg 4⟩
      · exact ⟨b2, by simp, hσg 5⟩
      · exact ⟨b3, by simp, hσg 6⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; exact hσg 7
      · right; left; exact hσg 8
      · right; right; exact hσg 9
    · rintro (rfl | rfl | rfl)
      · exact ⟨c1, by simp, hσg 7⟩
      · exact ⟨c2, by simp, hσg 8⟩
      · exact ⟨c3, by simp, hσg 9⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · left; exact hσg 10
      · right; left; exact hσg 11
      · right; right; exact hσg 12
    · rintro (rfl | rfl | rfl)
      · exact ⟨d1, by simp, hσg 10⟩
      · exact ⟨d2, by simp, hσg 11⟩
      · exact ⟨d3, by simp, hσg 12⟩

lemma k6_exists_deg3 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hK6 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) :
    ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card := by
  let L4 := L.filter fun b => b.card = 4
  have hsum : ∑ v : Fin 13, (L4.filter fun b => v ∈ b).card.choose 2 = L4.card.choose 2 := by
    have h1 : ∀ v : Fin 13, (L4.filter fun b => v ∈ b).card.choose 2 =
        ((L4.powersetCard 2).filter fun p => ∀ b ∈ p, v ∈ b).card := by
      intro v
      rw [← Finset.card_powersetCard 2 (L4.filter fun b => v ∈ b)]
      congr 1; ext p; simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨hsub, hc⟩; exact ⟨⟨fun x hx => (hsub hx).1, hc⟩, fun x hx => (hsub hx).2⟩
      · rintro ⟨⟨hsub, hc⟩, hv⟩; exact ⟨fun x hx => ⟨hsub hx, hv x hx⟩, hc⟩
    simp_rw [h1]
    rw [← Finset.card_powersetCard 2 L4]
    -- Double count pairs (p, v) with p in L4.powersetCard 2 and ∀ b ∈ p, v ∈ b!
    have huniq : ∀ p ∈ L4.powersetCard 2, (Finset.univ.filter fun v : Fin 13 => ∀ b ∈ p, v ∈ b).card = 1 := by
      intro p hp
      obtain ⟨hsub, hc2⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      have ha := mem_filter.mp (hsub (mem_insert_self a {b}))
      have hb := mem_filter.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))
      have heq : (Finset.univ.filter fun v : Fin 13 => ∀ c ∈ ({a, b} : Finset Block13), v ∈ c) = a ∩ b := by
        ext v; simp
      rw [heq]
      have hle := hlin a ha.1 b hb.1 hab
      have hpos := Finset.card_pos.mpr (hK6 a ha.1 b hb.1 ha.2 hb.2)
      omega
    calc ∑ v : Fin 13, ((L4.powersetCard 2).filter fun p => ∀ b ∈ p, v ∈ b).card
        = ∑ v : Fin 13, ∑ p ∈ L4.powersetCard 2, if ∀ b ∈ p, v ∈ b then 1 else 0 := by
            simp only [Finset.card_filter]
      _ = ∑ p ∈ L4.powersetCard 2, ∑ v : Fin 13, if ∀ b ∈ p, v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ L4.powersetCard 2, (Finset.univ.filter fun v : Fin 13 => ∀ b ∈ p, v ∈ b).card := by
            simp only [Finset.card_filter]
      _ = ∑ p ∈ L4.powersetCard 2, 1 := Finset.sum_congr rfl huniq
      _ = (L4.powersetCard 2).card := by simp
  by_contra hall
  push Not at hall
  have hle13 : ∑ v : Fin 13, (L4.filter fun b => v ∈ b).card.choose 2 ≤ 13 := by
    calc ∑ v : Fin 13, (L4.filter fun b => v ∈ b).card.choose 2
        ≤ ∑ _v : Fin 13, 1 := by
          apply Finset.sum_le_sum; intro v _
          have hv : (L4.filter fun b => v ∈ b).card ≤ 2 := by
            have := hall v
            have heq : L4.filter (fun b => v ∈ b) = L.filter (fun b => b.card = 4 ∧ v ∈ b) := by
              ext b; simp [L4, and_assoc]
            rw [heq]; omega
          interval_cases (L4.filter fun b => v ∈ b).card <;> decide
      _ = 13 := by simp
  rw [hsum, hn4] at hle13
  have : (6 : Nat).choose 2 = 15 := by decide
  omega

def checkK6Rem4 : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b => if b <= a then true else
      (List.range 13).all fun c => if c <= b then true else
        (List.range 13).all fun d => if d <= c then true else
          let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
          let ok := ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).all fun b4 =>
            let x := m &&& b4
            x != 0 && (x &&& (x - 1)) == 0
          if ok then k6RemMasks.contains m else true

lemma checkK6Rem4_ok : checkK6Rem4 = true := by decide

lemma k6_rem_complete_blk (b : Block13) (hc4 : b.card = 4)
    (hinter : ∀ bm ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat),
      (blkMask b &&& bm) ≠ 0 ∧ ((blkMask b &&& bm) &&& ((blkMask b &&& bm) - 1)) = 0) :
    blkMask b ∈ k6RemMasks := by
  -- Sort the 4 elements of b via Finset.sort (· ≤ ·)!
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
          · simp only [hka, hkb, hkc, hkd, decide_false, Bool.or_false, decide_eq_false_iff_not]
            rintro ⟨hk, hmem⟩
            rcases (hmem_iff _).mp hmem with h | h | h | h
            · exact hka (congrArg Fin.val h).symm
            · exact hkb (congrArg Fin.val h).symm
            · exact hkc (congrArg Fin.val h).symm
            · exact hkd (congrArg Fin.val h).symm
  have hck := checkK6Rem4_ok
  unfold checkK6Rem4 at hck
  have h1 := List.all_eq_true.mp hck a.1 (List.mem_range.mpr a.2)
  have h2 := List.all_eq_true.mp h1 b'.1 (List.mem_range.mpr b'.2)
  rw [if_neg (by omega)] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (List.mem_range.mpr c.2)
  rw [if_neg (by omega)] at h3
  have h4 := List.all_eq_true.mp h3 d.1 (List.mem_range.mpr d.2)
  rw [if_neg (by omega), ← hmask] at h4
  have hok : ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).all (fun b4 =>
      (blkMask b &&& b4) != 0 && ((blkMask b &&& b4) &&& ((blkMask b &&& b4) - 1)) == 0) = true := by
    rw [List.all_eq_true]; intro bm hbm
    have ⟨hn0, hle1⟩ := hinter bm hbm
    simp [hn0, hle1]
  rw [if_pos hok, List.contains_iff_mem] at h4
  exact h4

lemma k6_classify {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1)
    (hK6 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) :
    ∃ σ : Equiv.Perm (Fin 13), ∃ code : Nat, code < 3 ∧
      ∀ m : Nat, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔
        m ∈ k6TargetMasks code := by
  -- Step 1: Pick v0 with d4(v0) >= 3, pick 3 blocks A0, A1, A2 through v0, map to {0123},{0456},{0789}!
  obtain ⟨v0, hv0⟩ := k6_exists_deg3 hlin hn4 hK6
  obtain ⟨S3, hS3sub, hS3c⟩ := Finset.exists_subset_card_eq hv0
  obtain ⟨A0, A1, A2, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hS3c
  have hA0 := mem_filter.mp (hS3sub (mem_insert_self A0 {A1, A2}))
  have hA1 := mem_filter.mp (hS3sub (mem_insert_of_mem (mem_insert_self A1 {A2})))
  have hA2 := mem_filter.mp (hS3sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self A2))))
  let R0 := A0.erase v0; let R1 := A1.erase v0; let R2 := A2.erase v0
  have hc0 : R0.card = 3 := by rw [Finset.card_erase_of_mem hA0.2.2, hA0.2.1]
  have hc1 : R1.card = 3 := by rw [Finset.card_erase_of_mem hA1.2.2, hA1.2.1]
  have hc2 : R2.card = 3 := by rw [Finset.card_erase_of_mem hA2.2.2, hA2.2.1]
  have hdisj_er : ∀ {X Y : Block13}, X ∈ L → Y ∈ L → X ≠ Y → v0 ∈ X → v0 ∈ Y → Disjoint (X.erase v0) (Y.erase v0) := by
    intro X Y hXL hYL hne hvX hvY
    rw [Finset.disjoint_left]; intro w hwX hwY
    have hle := hlin X hXL Y hYL hne
    have hsub : ({v0, w} : Block13) ⊆ X ∩ Y := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · exact mem_inter.mpr ⟨hvX, hvY⟩
      · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_erase.mp hwX).2, (mem_erase.mp hwY).2⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (mem_erase.mp hwX).1.symm] at h2; omega
  have hD01 := hdisj_er hA0.1 hA1.1 h01 hA0.2.2 hA1.2.2
  have hD02 := hdisj_er hA0.1 hA2.1 h02 hA0.2.2 hA2.2.2
  have hD12 := hdisj_er hA1.1 hA2.1 h12 hA1.2.2 hA2.2.2
  let R3 := Finset.univ \ (insert v0 (R0 ∪ R1 ∪ R2))
  have hv0_not : v0 ∉ R0 ∪ R1 ∪ R2 := by simp [R0, R1, R2]
  have hcU : (insert v0 (R0 ∪ R1 ∪ R2)).card = 10 := by
    rw [Finset.card_insert_of_notMem hv0_not, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
        Finset.card_union_of_disjoint hD01, hc0, hc1, hc2]
  have hc3 : R3.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcU]
  have hD03 : Disjoint R0 R3 := Finset.disjoint_left.mpr fun x hx h3 => (mem_sdiff.mp h3).2 (by simp [hx])
  have hD13 : Disjoint R1 R3 := Finset.disjoint_left.mpr fun x hx h3 => (mem_sdiff.mp h3).2 (by simp [hx])
  have hD23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun x hx h3 => (mem_sdiff.mp h3).2 (by simp [hx])
  obtain ⟨σ1, hσ1_0, hσ1_R0, hσ1_R1, hσ1_R2, hσ1_R3⟩ :=
    exists_perm_of_parts (notMem_erase v0 A0) (notMem_erase v0 A1) (notMem_erase v0 A2)
      (fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _))
      hD01 hD02 hD03 hD12 hD13 hD23 hc0 hc1 hc2 hc3
  let L1 := mapFam σ1 L
  let L14 := L1.filter fun b => b.card = 4
  have hL14_card : L14.card = 6 := by
    rw [show L14 = (L.filter fun b => b.card = 4).image (mapBlk σ1) from mapFam_filter_card σ1 L (· = 4),
        Finset.card_image_of_injective _ (mapBlk_inj σ1), hn4]
  have hB0_eq : mapBlk σ1 A0 = {0, 1, 2, 3} := by
    have : A0 = insert v0 R0 := (Finset.insert_erase hA0.2.2).symm
    rw [this]; unfold mapBlk; rw [Finset.map_insert, Equiv.toEmbedding_apply, hσ1_0]; exact congrArg (insert 0) hσ1_R0
  have hB1_eq : mapBlk σ1 A1 = {0, 4, 5, 6} := by
    have : A1 = insert v0 R1 := (Finset.insert_erase hA1.2.2).symm
    rw [this]; unfold mapBlk; rw [Finset.map_insert, Equiv.toEmbedding_apply, hσ1_0]; exact congrArg (insert 0) hσ1_R1
  have hB2_eq : mapBlk σ1 A2 = {0, 7, 8, 9} := by
    have : A2 = insert v0 R2 := (Finset.insert_erase hA2.2.2).symm
    rw [this]; unfold mapBlk; rw [Finset.map_insert, Equiv.toEmbedding_apply, hσ1_0]; exact congrArg (insert 0) hσ1_R2
  have hB0_in : ({0, 1, 2, 3} : Block13) ∈ L14 :=
    mem_filter.mpr ⟨mem_image.mpr ⟨A0, hA0.1, hB0_eq⟩, by decide⟩
  have hB1_in : ({0, 4, 5, 6} : Block13) ∈ L14 :=
    mem_filter.mpr ⟨mem_image.mpr ⟨A1, hA1.1, hB1_eq⟩, by decide⟩
  have hB2_in : ({0, 7, 8, 9} : Block13) ∈ L14 :=
    mem_filter.mpr ⟨mem_image.mpr ⟨A2, hA2.1, hB2_eq⟩, by decide⟩
  have hL1_lin : ∀ a ∈ L1, ∀ b ∈ L1, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL1_K6 : ∀ a ∈ L14, ∀ b ∈ L14, (a ∩ b).Nonempty := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact (mapBlk_inter_nonempty σ1 x y).mpr (hK6 x hx y hy
      (by simpa [mapBlk_card] using (mem_filter.mp ha).2)
      (by simpa [mapBlk_card] using (mem_filter.mp hb).2))
  -- Step 2: Pick a block B3 in L14 \ {B0, B1, B2} NOT containing 0!
  -- Any block != B0,B1,B2 containing 0 must equal {0,10,11,12}, so at most 1 of the 3 remaining blocks contains 0!
  have hB3_ex : ∃ B3 ∈ L14, (0 : Fin 13) ∉ B3 := by
    let rem3 := L14 \ {{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}}
    have hsub3 : ({{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}} : Finset Block13) ⊆ L14 := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hrem3_c : rem3.card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub3, hL14_card]; decide
    have hrem3_sub : ∀ b ∈ rem3, (0 : Fin 13) ∈ b → b = {0, 10, 11, 12} := by
      intro b hb h0b
      have hb14 := (mem_sdiff.mp hb).1
      have hbnot := (mem_sdiff.mp hb).2
      have hbL := (mem_filter.mp hb14).1
      have hbc4 := (mem_filter.mp hb14).2
      have hsub10 : b ⊆ {0, 10, 11, 12} := by
        intro v hv
        by_contra hnot
        have hv123 : v ∈ ({1, 2, 3} : Block13) ∨ v ∈ ({4, 5, 6} : Block13) ∨ v ∈ ({7, 8, 9} : Block13) := by
          clear hb h0b hb14 hbnot hbL hbc4 hv
          fin_cases v <;> first | exact absurd (by decide) hnot | decide
        have hbad : ∀ (X : Block13), X ∈ L14 → X ≠ b → (0 : Fin 13) ∈ X → v ∈ X → False := by
          intro X hX hXb h0X hvX
          have hle := hL1_lin X (mem_filter.mp hX).1 b hbL hXb
          have hsub2 : ({0, v} : Block13) ⊆ X ∩ b := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz'
            · exact mem_inter.mpr ⟨h0X, h0b⟩
            · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hvX, hv⟩
          have hv0ne : (0 : Fin 13) ≠ v := by intro h; subst h; exact hnot (by simp)
          have h2 := Finset.card_le_card hsub2; rw [Finset.card_pair hv0ne] at h2; omega
        rcases hv123 with h1 | h2 | h3
        · exact hbad {0, 1, 2, 3} hB0_in (fun h => hbnot (h ▸ mem_insert_self _ _)) (mem_insert_self _ _) (mem_insert_of_mem h1)
        · exact hbad {0, 4, 5, 6} hB1_in (fun h => hbnot (h ▸ mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_self _ _) (mem_insert_of_mem h2)
        · exact hbad {0, 7, 8, 9} hB2_in (fun h => hbnot (h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))) (mem_insert_self _ _) (mem_insert_of_mem h3)
      exact Finset.eq_of_subset_of_card_le hsub10 (by rw [hbc4]; decide)
    by_contra hall
    push Not at hall
    have hrem_le1 : rem3 ⊆ {{0, 10, 11, 12}} := fun b hb => mem_singleton.mpr (hrem3_sub b hb (hall b (mem_sdiff.mp hb).1))
    have := Finset.card_le_card hrem_le1; simp [hrem3_c] at this
  obtain ⟨B3, hB3_14, h0B3⟩ := hB3_ex
  have hB3_L := (mem_filter.mp hB3_14).1
  have hB3_c4 := (mem_filter.mp hB3_14).2
  -- B3 meets {1,2,3}, {4,5,6}, {7,8,9} each in 1 vertex, and hence {10,11,12} in 1 vertex!
  have hhit_t : ∀ (X : Block13), X ∈ L14 → (0 : Fin 13) ∈ X → ∃! v : Fin 13, v ∈ X.erase 0 ∧ v ∈ B3 := by
    intro X hX h0X
    have hneX : X ≠ B3 := fun h => h0B3 (h ▸ h0X)
    obtain ⟨v, hv⟩ := hL1_K6 X hX B3 hB3_14
    refine ⟨v, ⟨mem_erase.mpr ⟨fun h => h0B3 (h ▸ (mem_inter.mp hv).2), (mem_inter.mp hv).1⟩, (mem_inter.mp hv).2⟩, ?_⟩
    intro w ⟨hwX, hwB⟩
    have hle := hL1_lin X (mem_filter.mp hX).1 B3 hB3_L hneX
    exact Finset.card_le_one.mp hle w (mem_inter.mpr ⟨(mem_erase.mp hwX).2, hwB⟩) v hv
  have h123_er : ({0, 1, 2, 3} : Block13).erase 0 = {1, 2, 3} := by decide
  have h456_er : ({0, 4, 5, 6} : Block13).erase 0 = {4, 5, 6} := by decide
  have h789_er : ({0, 7, 8, 9} : Block13).erase 0 = {7, 8, 9} := by decide
  obtain ⟨x1, ⟨hx1_t, hx1_B⟩, hx1_u⟩ := hhit_t {0, 1, 2, 3} hB0_in (mem_insert_self _ _)
  obtain ⟨x4, ⟨hx4_t, hx4_B⟩, hx4_u⟩ := hhit_t {0, 4, 5, 6} hB1_in (mem_insert_self _ _)
  obtain ⟨x7, ⟨hx7_t, hx7_B⟩, hx7_u⟩ := hhit_t {0, 7, 8, 9} hB2_in (mem_insert_self _ _)
  have hx1_123 : x1 ∈ ({1, 2, 3} : Block13) := h123_er ▸ hx1_t
  have hx4_456 : x4 ∈ ({4, 5, 6} : Block13) := h456_er ▸ hx4_t
  have hx7_789 : x7 ∈ ({7, 8, 9} : Block13) := h789_er ▸ hx7_t
  have hx1_v : 1 ≤ x1.1 ∧ x1.1 ≤ 3 := by simp only [mem_insert, mem_singleton] at hx1_123; rcases hx1_123 with rfl | rfl | rfl <;> decide
  have hx4_v : 4 ≤ x4.1 ∧ x4.1 ≤ 6 := by simp only [mem_insert, mem_singleton] at hx4_456; rcases hx4_456 with rfl | rfl | rfl <;> decide
  have hx7_v : 7 ≤ x7.1 ∧ x7.1 ≤ 9 := by simp only [mem_insert, mem_singleton] at hx7_789; rcases hx7_789 with rfl | rfl | rfl <;> decide
  have h14 : x1 ≠ x4 := fun h => by subst h; omega
  have h17 : x1 ≠ x7 := fun h => by subst h; omega
  have h47 : x4 ≠ x7 := fun h => by subst h; omega
  have hsub3 : ({x1, x4, x7} : Block13) ⊆ B3 := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hcard_sdiff : (B3 \ {x1, x4, x7}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub3, hB3_c4, Finset.card_insert_of_notMem (by simp [h14, h17]),
        Finset.card_pair h47]
  obtain ⟨x10, hx10_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hx10_in : x10 ∈ B3 \ {x1, x4, x7} := hx10_eq ▸ mem_singleton_self x10
  have hx10_B : x10 ∈ B3 := (mem_sdiff.mp hx10_in).1
  have hx10_1012 : x10 ∈ ({10, 11, 12} : Block13) := by
    have hnot : x10 ≠ 0 ∧ x10 ∉ ({1, 2, 3} : Block13) ∧ x10 ∉ ({4, 5, 6} : Block13) ∧ x10 ∉ ({7, 8, 9} : Block13) := by
      refine ⟨fun h => h0B3 (h ▸ hx10_B), ?_, ?_, ?_⟩
      · intro h; have := hx1_u x10 ⟨h123_er.symm ▸ h, hx10_B⟩; exact (mem_sdiff.mp hx10_in).2 (by simp [this])
      · intro h; have := hx4_u x10 ⟨h456_er.symm ▸ h, hx10_B⟩; exact (mem_sdiff.mp hx10_in).2 (by simp [this])
      · intro h; have := hx7_u x10 ⟨h789_er.symm ▸ h, hx10_B⟩; exact (mem_sdiff.mp hx10_in).2 (by simp [this])
    obtain ⟨h0, h1, h4, h7⟩ := hnot
    clear hx10_in hx10_B hx10_eq hcard_sdiff hsub3 h14 h17 h47 hx1_v hx4_v hx7_v hx1_u hx4_u hx7_u hx1_t hx4_t hx7_t hx1_B hx4_B hx7_B hx1_123 hx4_456 hx7_789 hhit_t
    fin_cases x10 <;> first | exact absurd rfl h0 | exact absurd (by decide) h1 | exact absurd (by decide) h4 | exact absurd (by decide) h7 | decide
  -- Swap x1 <-> 1, x4 <-> 4, x7 <-> 7, x10 <-> 10 (each inside its own triple, fixing B0, B1, B2!)
  let σ2 : Equiv.Perm (Fin 13) :=
    Equiv.swap x1 1 * Equiv.swap x4 4 * Equiv.swap x7 7 * Equiv.swap x10 10
  have hx10_v : 10 ≤ x10.1 ∧ x10.1 ≤ 12 := by simp only [mem_insert, mem_singleton] at hx10_1012; rcases hx10_1012 with rfl | rfl | rfl <;> decide
  have hsw_fix : ∀ (u w z : Fin 13), z.1 ≠ u.1 → z.1 ≠ w.1 → Equiv.swap u w z = z := fun u w z h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  have hσ2_0 : σ2 0 = 0 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 0 (by omega) (by omega), hsw_fix x7 7 0 (by omega) (by omega),
        hsw_fix x4 4 0 (by omega) (by omega), hsw_fix x1 1 0 (by omega) (by omega)]
  have hσ2_t1 : ∀ v : Fin 13, 1 ≤ v.1 → v.1 ≤ 3 → 1 ≤ (σ2 v).1 ∧ (σ2 v).1 ≤ 3 := by
    intro v hv1 hv2; simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 v (by omega) (by omega), hsw_fix x7 7 v (by omega) (by omega),
        hsw_fix x4 4 v (by omega) (by omega)]
    by_cases h1 : v = x1
    · subst h1; rw [Equiv.swap_apply_left]; decide
    · by_cases h2 : v = 1
      · subst h2; rw [Equiv.swap_apply_right]; exact hx1_v
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨hv1, hv2⟩
  have hσ2_t4 : ∀ v : Fin 13, 4 ≤ v.1 → v.1 ≤ 6 → 4 ≤ (σ2 v).1 ∧ (σ2 v).1 ≤ 6 := by
    intro v hv1 hv2; simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 v (by omega) (by omega), hsw_fix x7 7 v (by omega) (by omega)]
    have h4 : 4 ≤ (Equiv.swap x4 4 v).1 ∧ (Equiv.swap x4 4 v).1 ≤ 6 := by
      by_cases h1 : v = x4
      · subst h1; rw [Equiv.swap_apply_left]; decide
      · by_cases h2 : v = 4
        · subst h2; rw [Equiv.swap_apply_right]; exact hx4_v
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨hv1, hv2⟩
    rw [hsw_fix x1 1 _ (by omega) (by omega)]; exact h4
  have hσ2_t7 : ∀ v : Fin 13, 7 ≤ v.1 → v.1 ≤ 9 → 7 ≤ (σ2 v).1 ∧ (σ2 v).1 ≤ 9 := by
    intro v hv1 hv2; simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 v (by omega) (by omega)]
    have h7 : 7 ≤ (Equiv.swap x7 7 v).1 ∧ (Equiv.swap x7 7 v).1 ≤ 9 := by
      by_cases h1 : v = x7
      · subst h1; rw [Equiv.swap_apply_left]; decide
      · by_cases h2 : v = 7
        · subst h2; rw [Equiv.swap_apply_right]; exact hx7_v
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact ⟨hv1, hv2⟩
    rw [hsw_fix x4 4 _ (by omega) (by omega), hsw_fix x1 1 _ (by omega) (by omega)]; exact h7
  have hσ2_B0 : mapBlk σ2 {0, 1, 2, 3} = {0, 1, 2, 3} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card])
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [Equiv.toEmbedding_apply]
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · left; exact hσ2_0
    · have := hσ2_t1 1 (by decide) (by decide); omega
    · have := hσ2_t1 2 (by decide) (by decide); omega
    · have := hσ2_t1 3 (by decide) (by decide); omega
  have hσ2_B1 : mapBlk σ2 {0, 4, 5, 6} = {0, 4, 5, 6} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card])
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [Equiv.toEmbedding_apply]
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · left; exact hσ2_0
    · have := hσ2_t4 4 (by decide) (by decide); omega
    · have := hσ2_t4 5 (by decide) (by decide); omega
    · have := hσ2_t4 6 (by decide) (by decide); omega
  have hσ2_B2 : mapBlk σ2 {0, 7, 8, 9} = {0, 7, 8, 9} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card])
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [Equiv.toEmbedding_apply]
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl | rfl
    · left; exact hσ2_0
    · have := hσ2_t7 7 (by decide) (by decide); omega
    · have := hσ2_t7 8 (by decide) (by decide); omega
    · have := hσ2_t7 9 (by decide) (by decide); omega
  have hB3_eq_set : B3 = {x1, x4, x7, x10} := by
    ext v; constructor
    · intro hv
      by_cases h3 : v ∈ ({x1, x4, x7} : Block13)
      · simp only [mem_insert, mem_singleton] at h3 ⊢; tauto
      · have : v ∈ B3 \ {x1, x4, x7} := mem_sdiff.mpr ⟨hv, h3⟩
        rw [hx10_eq, mem_singleton] at this; simp [this]
    · intro hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hσ2_x1 : σ2 x1 = 1 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 x1 (by omega) (by omega), hsw_fix x7 7 x1 (by omega) (by omega),
        hsw_fix x4 4 x1 (by omega) (by omega), Equiv.swap_apply_left]
  have hσ2_x4 : σ2 x4 = 4 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 x4 (by omega) (by omega), hsw_fix x7 7 x4 (by omega) (by omega),
        Equiv.swap_apply_left, hsw_fix x1 1 4 (by omega) (by omega)]
  have hσ2_x7 : σ2 x7 = 7 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x10 10 x7 (by omega) (by omega), Equiv.swap_apply_left,
        hsw_fix x4 4 7 (by omega) (by omega), hsw_fix x1 1 7 (by omega) (by omega)]
  have hσ2_x10 : σ2 x10 = 10 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_left, hsw_fix x7 7 10 (by omega) (by omega),
        hsw_fix x4 4 10 (by omega) (by omega), hsw_fix x1 1 10 (by omega) (by omega)]
  have hσ2_B3 : mapBlk σ2 B3 = {1, 4, 7, 10} := by
    rw [hB3_eq_set]
    ext w; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      · left; exact hσ2_x1
      · right; left; exact hσ2_x4
      · right; right; left; exact hσ2_x7
      · right; right; right; exact hσ2_x10
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨x1, Or.inl rfl, hσ2_x1⟩
      · exact ⟨x4, Or.inr (Or.inl rfl), hσ2_x4⟩
      · exact ⟨x7, Or.inr (Or.inr (Or.inl rfl)), hσ2_x7⟩
      · exact ⟨x10, Or.inr (Or.inr (Or.inr rfl)), hσ2_x10⟩
  -- Now L2 = mapFam (σ2 * σ1) L has B0={0123}, B1={0456}, B2={0789}, B3={1,4,7,10} in L24!
  let σ12 : Equiv.Perm (Fin 13) := σ2 * σ1
  let L2 := mapFam σ12 L
  let L24 := L2.filter fun b => b.card = 4
  have hL2_eq : L2 = mapFam σ2 L1 := by
    ext y; simp only [L2, L1, mapFam, mem_image]
    have hmul : ∀ x, mapBlk σ12 x = mapBlk σ2 (mapBlk σ1 x) := fun x => by
      ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, σ12, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨σ1 u, ⟨u, hu, rfl⟩, h⟩, fun ⟨w, ⟨u, hu, hw⟩, h⟩ => ⟨u, hu, hw ▸ h⟩⟩
    exact ⟨fun ⟨x, hx, h⟩ => ⟨mapBlk σ1 x, ⟨x, hx, rfl⟩, (hmul x).symm.trans h⟩,
           fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, (hmul x).trans h⟩⟩
  have hL24_eq : L24 = L14.image (mapBlk σ2) := by
    dsimp only [L24, L14]
    rw [hL2_eq, mapFam_filter_card σ2 L1 (· = 4)]
  have hL24_card : L24.card = 6 := by
    rw [hL24_eq, Finset.card_image_of_injective _ (mapBlk_inj σ2), hL14_card]
  have h2_0 : ({0, 1, 2, 3} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨{0, 1, 2, 3}, hB0_in, hσ2_B0⟩
  have h2_1 : ({0, 4, 5, 6} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨{0, 4, 5, 6}, hB1_in, hσ2_B1⟩
  have h2_2 : ({0, 7, 8, 9} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨{0, 7, 8, 9}, hB2_in, hσ2_B2⟩
  have h2_3 : ({1, 4, 7, 10} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨B3, hB3_14, hσ2_B3⟩
  have hL2_lin : ∀ a ∈ L2, ∀ b ∈ L2, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL2_K6 : ∀ a ∈ L24, ∀ b ∈ L24, (a ∩ b).Nonempty := by
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hb).1
    exact (mapBlk_inter_nonempty σ12 x y).mpr (hK6 x hx y hy
      (by simpa [mapBlk_card] using (mem_filter.mp ha).2)
      (by simpa [mapBlk_card] using (mem_filter.mp hb).2))
  -- Extract the 2 remaining blocks B4, B5 in L24 \ {B0, B1, B2, B3}!
  let base4 : Finset Block13 := {{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}, {1, 4, 7, 10}}
  have hbase4_sub : base4 ⊆ L24 := by
    intro x hx; simp only [base4, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hrem2_c : (L24 \ base4).card = 2 := by
    rw [Finset.card_sdiff_of_subset hbase4_sub, hL24_card]; decide
  obtain ⟨B4, B5, h45, hrem2_eq⟩ := Finset.card_eq_two.mp hrem2_c
  have hB4_in : B4 ∈ L24 \ base4 := hrem2_eq ▸ mem_insert_self B4 {B5}
  have hB5_in : B5 ∈ L24 \ base4 := hrem2_eq ▸ mem_insert_of_mem (mem_singleton_self B5)
  -- Every b in L24 \ base4 has blkMask b in k6RemMasks!
  have hmem_k6Rem : ∀ b ∈ L24 \ base4, blkMask b ∈ k6RemMasks := by
    intro b hb
    have hb24 := (mem_sdiff.mp hb).1
    have hbnot := (mem_sdiff.mp hb).2
    refine k6_rem_complete_blk b (mem_filter.mp hb24).2 ?_
    intro bm hbm
    have hX_ex : ∃ X ∈ base4, blkMask X = bm := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
      rcases hbm with rfl | rfl | rfl | rfl
      · exact ⟨{0, 1, 2, 3}, by simp [base4], by decide⟩
      · exact ⟨{0, 4, 5, 6}, by simp [base4], by decide⟩
      · exact ⟨{0, 7, 8, 9}, by simp [base4], by decide⟩
      · exact ⟨{1, 4, 7, 10}, by simp [base4], by decide⟩
    obtain ⟨X, hXbase, rfl⟩ := hX_ex
    have hX24 := hbase4_sub hXbase
    have hne : b ≠ X := fun h => hbnot (h ▸ hXbase)
    refine ⟨?_, (blkMask_inter_card_le_one_iff b X).mpr (hL2_lin b (mem_filter.mp hb24).1 X (mem_filter.mp hX24).1 hne)⟩
    intro h0; exact Finset.not_disjoint_iff_nonempty_inter.mpr (hL2_K6 b hb24 X hX24) ((blkMask_and_eq_zero_iff b X).mp h0)
  have hm4_rem := hmem_k6Rem B4 hB4_in
  have hm5_rem := hmem_k6Rem B5 hB5_in
  -- Apply k6B4Complete_ok to find (oid, p4) normalizing B4 -> k6OrbRep oid!
  have hB4_found : ∃ oid p4, (blkMask B4, oid, p4) ∈ k6B4Table := by
    have hcomp := k6B4Complete_ok
    unfold checkK6B4Complete at hcomp
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcomp
    obtain ⟨⟨m', oid, p4⟩, hmem, hm'eq⟩ := hcomp (blkMask B4) hm4_rem
    exact ⟨oid, p4, hm'eq ▸ hmem⟩
  obtain ⟨oid, p4, hp4_mem⟩ := hB4_found
  have hp4_ok := List.all_eq_true.mp k6B4Table_ok (blkMask B4, oid, p4) hp4_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq] at hp4_ok
  obtain ⟨⟨hp4_perm, hp4_fix4⟩, hp4_B4⟩ := hp4_ok
  let σ4 : Equiv.Perm (Fin 13) := permOfList p4 hp4_perm
  -- Transport L2 by σ4: base4 is fixed as a set, B4 maps to k6OrbRep oid, B5 maps to B5' in k6RemMasks!
  let B5' := mapBlk σ4 B5
  have hL24_eq6 : L24 = insert B4 (insert B5 base4) := by
    ext x; by_cases hx : x ∈ base4
    · simp [hx, hbase4_sub hx]
    · simp only [mem_insert, hx, or_false]
      constructor
      · intro hx24; have : x ∈ L24 \ base4 := mem_sdiff.mpr ⟨hx24, hx⟩; rw [hrem2_eq] at this; simpa using this
      · rintro (rfl | rfl); exact (mem_sdiff.mp hB4_in).1; exact (mem_sdiff.mp hB5_in).1
  have hm5'_rem : blkMask B5' ∈ k6RemMasks := by
    refine k6_rem_complete_blk B5' (by rw [mapBlk_card]; exact (mem_filter.mp (mem_sdiff.mp hB5_in).1).2) ?_
    intro bm hbm
    -- Since σ4 permutes base4, σ4⁻¹ bm is in base4!
    have hX_ex : ∃ X ∈ base4, permApplyMask p4 (blkMask X) = bm := by
      -- The 4 masks of base4 map injectively into base4, hence surjectively!
      have hcard_base : ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).Nodup := by decide
      have hinj_m : ∀ a b, permApplyMask p4 a = permApplyMask p4 b →
          a ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) →
          b ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) → a = b := by
        intro a b hab ha hb
        -- Both are blkMasks of blocks in base4!
        have getB : ∀ m ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat), ∃ X ∈ base4, blkMask X = m := by
          intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact ⟨{0, 1, 2, 3}, by simp [base4], by decide⟩
          · exact ⟨{0, 4, 5, 6}, by simp [base4], by decide⟩
          · exact ⟨{0, 7, 8, 9}, by simp [base4], by decide⟩
          · exact ⟨{1, 4, 7, 10}, by simp [base4], by decide⟩
        obtain ⟨Xa, _, rfl⟩ := getB a ha; obtain ⟨Xb, _, rfl⟩ := getB b hb
        rw [← blkMask_mapBlk_permOfList p4 hp4_perm, ← blkMask_mapBlk_permOfList p4 hp4_perm] at hab
        exact congrArg blkMask (mapBlk_inj σ4 (blkMask_inj hab))
      have hsub_img : (([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).toFinset.image (permApplyMask p4)) ⊆
          ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).toFinset := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact List.mem_toFinset.mpr (hp4_fix4 x (List.mem_toFinset.mp hx))
      have hcard_img : (([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).toFinset.image (permApplyMask p4)).card =
          ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).toFinset.card :=
        Finset.card_image_of_injOn (fun a ha b hb hab => hinj_m a b hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
      have heq_img := Finset.eq_of_subset_of_card_le hsub_img (le_of_eq hcard_img.symm)
      have hbm_in : bm ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat).toFinset.image (permApplyMask p4) :=
        heq_img.symm ▸ List.mem_toFinset.mpr hbm
      obtain ⟨x, hx, hpx⟩ := mem_image.mp hbm_in
      have hx' := List.mem_toFinset.mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact ⟨{0, 1, 2, 3}, by simp [base4], by simpa [show blkMask ({0, 1, 2, 3} : Block13) = 0x000f by decide] using hpx⟩
      · exact ⟨{0, 4, 5, 6}, by simp [base4], by simpa [show blkMask ({0, 4, 5, 6} : Block13) = 0x0071 by decide] using hpx⟩
      · exact ⟨{0, 7, 8, 9}, by simp [base4], by simpa [show blkMask ({0, 7, 8, 9} : Block13) = 0x0381 by decide] using hpx⟩
      · exact ⟨{1, 4, 7, 10}, by simp [base4], by simpa [show blkMask ({1, 4, 7, 10} : Block13) = 0x0492 by decide] using hpx⟩
    obtain ⟨X, hXbase, hXeq⟩ := hX_ex
    rw [← blkMask_mapBlk_permOfList p4 hp4_perm X] at hXeq
    subst hXeq
    have hX24 := hbase4_sub hXbase
    have hne : B5 ≠ X := fun h => (mem_sdiff.mp hB5_in).2 (h ▸ hXbase)
    refine ⟨?_, (blkMask_inter_card_le_one_iff B5' (mapBlk σ4 X)).mpr (by
      rw [mapBlk_inter, mapBlk_card]; exact hL2_lin B5 (mem_filter.mp (mem_sdiff.mp hB5_in).1).1 X (mem_filter.mp hX24).1 hne)⟩
    intro h0
    exact Finset.not_disjoint_iff_nonempty_inter.mpr ((mapBlk_inter_nonempty σ4 B5 X).mpr (hL2_K6 B5 (mem_sdiff.mp hB5_in).1 X hX24))
      ((blkMask_and_eq_zero_iff B5' (mapBlk σ4 X)).mp h0)
  -- Check that (oid, blkMask B5') is in k6B5Table!
  have hoid_in : oid ∈ ([0, 1, 2] : List Nat) := by
    have h012 : k6B4Table.all (fun (_, o, _) => ([0, 1, 2] : List Nat).contains o) = true := by decide
    simpa [List.contains_iff_mem] using List.all_eq_true.mp h012 _ hp4_mem
  have hB4'_eq : blkMask (mapBlk σ4 B4) = k6OrbRep oid := by
    rw [blkMask_mapBlk_permOfList]; exact hp4_B4
  have h5_ne_4 : blkMask B5' ≠ k6OrbRep oid := by
    rw [← hB4'_eq]; intro h; exact h45 (mapBlk_inj σ4 (blkMask_inj h)).symm
  have h5_inter_4 : (k6OrbRep oid &&& blkMask B5') ≠ 0 ∧
      ((k6OrbRep oid &&& blkMask B5') &&& ((k6OrbRep oid &&& blkMask B5') - 1)) = 0 := by
    rw [← hB4'_eq]
    refine ⟨?_, (blkMask_inter_card_le_one_iff (mapBlk σ4 B4) B5').mpr (by
      rw [mapBlk_inter, mapBlk_card]
      exact hL2_lin B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 B5 (mem_filter.mp (mem_sdiff.mp hB5_in).1).1 h45)⟩
    intro h0
    exact Finset.not_disjoint_iff_nonempty_inter.mpr
      ((mapBlk_inter_nonempty σ4 B4 B5).mpr (hL2_K6 B4 (mem_sdiff.mp hB4_in).1 B5 (mem_sdiff.mp hB5_in).1))
      ((blkMask_and_eq_zero_iff (mapBlk σ4 B4) B5').mp h0)
  -- Check |W0| <= 1 gives miss has <= 1 bit!
  have hmiss_le1 :
      let u := 0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 ||| k6OrbRep oid ||| blkMask B5'
      ((0x1fff - u) &&& ((0x1fff - u) - 1)) = 0 := by
    -- Every vertex v in Fin 13 not in u is in W0 of mapFam (σ4 * σ12) L!
    dsimp only
    rw [and_sub_one_eq_zero_iff]
    let u := 0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 ||| k6OrbRep oid ||| blkMask B5'
    have hu_lt : u < 2 ^ 13 := by
      have h0 : (0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492) < 2 ^ 13 := by decide
      have h1 : k6OrbRep oid < 2 ^ 13 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoid_in
        rcases hoid_in with rfl | rfl | rfl <;> decide
      have h2 : blkMask B5' < 2 ^ 13 := by
        have hall : ∀ m ∈ k6RemMasks, m < 2 ^ 13 := by decide
        exact hall _ hm5'_rem
      exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2
    have hu_le : u ≤ 0x1fff := by omega
    have hmiss_bit : ∀ k, (0x1fff - u).testBit k = (decide (k < 13) && !u.testBit k) := by
      intro k
      have hand_u : 0x1fff &&& u = u := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and]
        by_cases hj : j < 13
        · have : (0x1fff : Nat).testBit j = true := by
            have : ∀ j < 13, (0x1fff : Nat).testBit j = true := by decide
            exact this j hj
          simp [this]
        · have : u.testBit j = false := by
            have hlt : u < 2 ^ 13 := by omega
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this]
      rw [← hand_u, sub_and_testBit]
      have h1fff : (0x1fff : Nat).testBit k = decide (k < 13) := by
        by_cases hk : k < 13
        · have : ∀ j < 13, (0x1fff : Nat).testBit j = true := by decide
          simp [hk, this k hk]
        · have : (0x1fff : Nat) < 2 ^ k := lt_of_lt_of_le (by decide : 0x1fff < 2 ^ 13) (Nat.pow_le_pow_right (by norm_num) (by omega))
          simp [hk, Nat.testBit_lt_two_pow this]
      rw [h1fff, hand_u]
    -- Show any vertex with (0x1fff - u).testBit i = true has d4 = 0 in mapFam (σ4 * σ12) L!
    let σall := σ4 * σ12
    have hW0_all : (Finset.univ.filter fun v : Fin 13 => ((mapFam σall L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1 := by
      have heq : (Finset.univ.filter fun v : Fin 13 => ((mapFam σall L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) =
          (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).map σall.toEmbedding := by
        ext y; obtain ⟨x, rfl⟩ := σall.surjective y
        simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
        have hfc : ((mapFam σall L).filter fun b => b.card = 4 ∧ σall x ∈ b) =
            (L.filter fun b => b.card = 4 ∧ x ∈ b).image (mapBlk σall) := by
          ext z; simp only [mem_filter, mapFam, mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩; exact ⟨a, ⟨ha, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩
        rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σall)]
        constructor
        · intro h; exact ⟨x, h, rfl⟩
        · rintro ⟨z, hz, hzx⟩; exact (σall.injective hzx) ▸ hz
      rw [heq, Finset.card_map]; exact hW0
    intro i j hi hj
    rw [hmiss_bit] at hi hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi hj
    have hv_in_W0 : ∀ (k : Nat) (hk : k < 13), u.testBit k = false →
        (⟨k, hk⟩ : Fin 13) ∈ Finset.univ.filter (fun v : Fin 13 => ((mapFam σall L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) := by
      intro k hk huk
      refine mem_filter.mpr ⟨mem_univ _, Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))⟩
      intro b hb
      obtain ⟨hbL, hbc4, hvk⟩ := mem_filter.mp hb
      -- b is in L24.image (mapBlk σ4)!
      have hb_in_img : b ∈ L24.image (mapBlk σ4) := by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
        refine mem_image.mpr ⟨mapBlk σ12 a, mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, ?_⟩
        ext z; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, σall, Equiv.Perm.mul_apply]
        exact ⟨fun ⟨w, ⟨u, hu, hw⟩, h⟩ => ⟨u, hu, hw ▸ h⟩, fun ⟨u, hu, h⟩ => ⟨σ12 u, ⟨u, hu, rfl⟩, h⟩⟩
      rw [hL24_eq6] at hb_in_img
      simp only [Finset.image_insert, mem_insert] at hb_in_img
      have hbit_b : (blkMask b).testBit k = true := by rw [blkMask_testBit]; simp [hk, hvk]
      rcases hb_in_img with rfl | rfl | hbase
      · rw [hB4'_eq] at hbit_b; simp [u, Nat.testBit_or, hbit_b] at huk
      · simp [u, Nat.testBit_or, B5', hbit_b] at huk
      · obtain ⟨X, hXbase, rfl⟩ := mem_image.mp hbase
        have hXm : blkMask X ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) := by
          simp only [base4, mem_insert, mem_singleton] at hXbase
          rcases hXbase with rfl | rfl | rfl | rfl <;> decide
        have hbm : blkMask (mapBlk σ4 X) ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) := by
          rw [blkMask_mapBlk_permOfList]; exact hp4_fix4 _ hXm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
        have h2047 : ∀ j < 13, ((0x000f : Nat).testBit j = true ∨ (0x0071 : Nat).testBit j = true ∨
            (0x0381 : Nat).testBit j = true ∨ (0x0492 : Nat).testBit j = true) →
            (0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 : Nat).testBit j = true := by decide
        have hbase_t : (0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 : Nat).testBit k = true :=
          h2047 k hk (by rcases hbm with h | h | h | h <;> rw [h] at hbit_b <;> simp [hbit_b])
        simp [u, Nat.testBit_or] at huk
        have : (0x000f ||| 0x0071 ||| 0x0381 ||| 0x0492 : Nat).testBit k = false := huk.1.1
        rw [hbase_t] at this; exact absurd this (by decide)
    have heq_fin := Finset.card_le_one.mp hW0_all ⟨i, hi.1⟩ (hv_in_W0 i hi.1 hi.2) ⟨j, hj.1⟩ (hv_in_W0 j hj.1 hj.2)
    exact congrArg Fin.val heq_fin
  -- Now k6B5Complete_ok gives (code, p5)!
  have hB5_found : ∃ code p5, (oid, blkMask B5', code, p5) ∈ k6B5Table := by
    have hcomp := k6B5Complete_ok
    unfold checkK6B5Complete at hcomp
    simp only [List.all_eq_true] at hcomp
    have h1 := hcomp oid hoid_in (blkMask B5') hm5'_rem
    rw [if_neg (by simp [h5_ne_4])] at h1
    rw [if_neg (by simp [h5_inter_4.1, h5_inter_4.2])] at h1
    rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact hmiss_le1)] at h1
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨o', m5', code, p5⟩, hmem, ho', hm5'⟩ := h1
    exact ⟨code, p5, ho' ▸ hm5' ▸ hmem⟩
  obtain ⟨code, p5, hp5_mem⟩ := hB5_found
  have hp5_ok := List.all_eq_true.mp k6B5Table_ok (oid, blkMask B5', code, p5) hp5_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp5_ok
  obtain ⟨hp5_perm, hp5_maps⟩ := hp5_ok
  have hcode_lt3 : code < 3 := by
    have hlt3 : k6B5Table.all (fun (_, _, c, _) => c < 3) = true := by decide
    simpa using List.all_eq_true.mp hlt3 _ hp5_mem
  let σ5 : Equiv.Perm (Fin 13) := permOfList p5 hp5_perm
  let σfin : Equiv.Perm (Fin 13) := σ5 * σ4 * σ12
  refine ⟨σfin, code, hcode_lt3, fun m => ?_⟩
  -- Every block b of (mapFam σfin L).filter (card = 4) has blkMask b in k6TargetMasks code,
  -- and both sets have size 6, so they are equal!
  have hLfin4 : ((mapFam σfin L).filter fun b => b.card = 4).card = 6 := by
    rw [mapFam_filter_card σfin L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σfin), hn4]
  have hsub_tgt : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask) ⊆ (k6TargetMasks code).toFinset := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
    have ha24 : mapBlk σ12 a ∈ L24 := mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩
    have hmap_eq : mapBlk σfin a = mapBlk σ5 (mapBlk σ4 (mapBlk σ12 a)) := by
      ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, σfin, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨σ4 (σ12 u), ⟨σ12 u, ⟨u, hu, rfl⟩, rfl⟩, h⟩,
             fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ => ⟨u, hu, h⟩⟩
    rw [hmap_eq, blkMask_mapBlk_permOfList]
    apply List.mem_toFinset.mpr
    apply hp5_maps
    rw [hL24_eq6] at ha24
    simp only [mem_insert] at ha24
    rcases ha24 with h | h | hbase
    · rw [h, hB4'_eq]; simp
    · rw [h]; simp [B5']
    · have hXm : blkMask (mapBlk σ12 a) ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) := by
        simp only [base4, mem_insert, mem_singleton] at hbase
        rcases hbase with h | h | h | h <;> rw [h] <;> decide
      have hbm : blkMask (mapBlk σ4 (mapBlk σ12 a)) ∈ ([0x000f, 0x0071, 0x0381, 0x0492] : List Nat) := by
        rw [blkMask_mapBlk_permOfList]; exact hp4_fix4 _ hXm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm ⊢
      rcases hbm with h | h | h | h <;> simp [h]
  have hcard_tgt : (k6TargetMasks code).toFinset.card = 6 := by
    have : code = 0 ∨ code = 1 ∨ code = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcard_img : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask).card = 6 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h), hLfin4]
  have heq_sets := Finset.eq_of_subset_of_card_le hsub_tgt (by omega)
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact List.mem_toFinset.mp (heq_sets ▸ mem_image.mpr ⟨b, hb, rfl⟩)
  · intro hm
    have hm' : m ∈ ((mapFam σfin L).filter fun b => b.card = 4).image blkMask :=
      heq_sets.symm ▸ List.mem_toFinset.mpr hm
    exact mem_image.mp hm'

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

namespace E19K6Data
open Finset E19CertV2 E19K6Bridge E19RootBridge
open scoped Classical

-- ---------- Class 19 (ncands=58, norbs=4, nauts=24) ----------
private def l4_19 : List Nat := [0xf,0x71,0x381,0x1c01,0x492,0x922]
private def cands_19 : List Nat := [0x242,0x1042,0x1202,0x114,0x214,0x814,0x1014,0xa4,0x224,0x424,0x1024,0xc4,0x144,0x244,0x444,0x844,0x1044,0x884,0x1084,0x504,0x1104,0x604,0xa04,0x1204,0x118,0x218,0x818,0x1018,0xa8,0x228,0x428,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x1108,0x608,0xa08,0x1208,0x1110,0xa10,0x1210,0x10a0,0x620,0x1220,0x8c0,0x10c0,0x540,0x1140,0x640,0xa40,0x1240]
private def compat_19 (i : Nat) : Nat := (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7ffffbffffdff8 else (if i < 2 then 0x1afffdffffefff8 else 0x1fb6fffff7ffff8)) else (if i < 5 then (if i < 4 then 0x3ffdffffee7ef87 else 0x3ff3ffffd1fde87) else (if i < 6 then 0x3ffbffffbbd7f87 else 0x3ff5ffff76afb87))) else (if i < 10 then (if i < 8 then 0x3feffffeff9f07f else (if i < 9 then 0x3f9ffffdf1fd86f else 0x3fdffffbfd7b87f)) else (if i < 12 then (if i < 11 then 0x3faffff7f6af83f else 0x3e7fffefff8077f) else (if i < 13 then 0x39ffffdffe607f7 else 0x7ffffbff1e06ee)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0x35ffff7ffd605ff else (if i < 16 then 0x2f7ffefffbc07df else 0x1afffdfff6a03bd)) else (if i < 19 then (if i < 18 then 0x3f7ffbfffb9775f else 0x3eeff7fff68f33f) else (if i < 20 then 0x3dffeffffc7adf7 else 0x3bfddffff62ebb7))) else (if i < 25 then (if i < 23 then (if i < 22 then 0x37dfbffff179cef else 0x2ffb7ffff1d5ecf) else (if i < 24 then 0x1fb6fffff0adaab else 0x3ffdcfdf0fffff7)) else (if i < 27 then (if i < 26 then 0x3ff23fbd0ffffef else 0x3ffb7aff0ffffdf) else (if i < 28 then 0x3ff4d5f70ffffbf else 0x3feff3e0fffff7f))))) else (if i < 43 then (if i < 36 then (if i < 32 then (if i < 30 then 0x3f9e3fb0dfffeff else (if i < 31 then 0x3fdfaf70ffffdff else 0x3faed5f07fffbff)) else (if i < 34 then (if i < 33 then 0x3e7ff00effff7ff else 0x39ffcc0feffefff) else (if i < 35 then 0x7fe3c0ddffdffe else 0x35ffac0bfffbfff))) else (if i < 39 then (if i < 37 then 0x2f7f780fbff7fff else (if i < 38 then 0x1afed4077fefffd else 0x3f7f72eebfdffff)) else (if i < 41 then (if i < 40 then 0x3eeed1e67fbffff else 0x3dff8f5bef7ffff) else (if i < 42 then 0x3bfcc5d76efffff else 0x37de2f39ddfffff)))) else (if i < 50 then (if i < 46 then (if i < 44 then 0x2ffa3abd9bfffff else (if i < 45 then 0x1fb615b557ffffb else 0x3bf5dfff6efffb7)) else (if i < 48 then (if i < 47 then 0x2ff37fff9bfffcf else 0x1fb0ffff57fffab) else (if i < 49 then 0x3eaff7f6ffbfb7f else 0x379fbff9fdffcff))) else (if i < 54 then (if i < 52 then (if i < 51 then 0x1f86fff5f7ffafb else 0x2e7ffaefffd77ff) else (if i < 53 then 0x1a6ff5efffaf7fd else 0x31ffef5fff7afff)) else (if i < 56 then (if i < 55 then 0x18fddddffeeeffd else 0x5dfbf3ffdf9ffe) else (if i < 57 then 0x77b7ebffbf5ffe else 0x2b6fdbff7edff8))))))
private def modes_19 : List (List Nat) := [[0,1,2,3,4,5]]
private def badCols_19 : List (List Nat) := [[0x1fffffffffff,0x3ffe03fff01fffb,0x3ffffc733fe399d,0x3fffff8ccffc666,0xbbe5c95f2e4aff,0x16f6b52f55a97af,0x0]]
private def auts_19 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,8,7,9,11,10,12],[0,1,3,2,5,4,6,8,7,9,11,10,12],[0,1,2,3,4,5,6,10,11,12,7,8,9],[0,1,3,2,4,5,6,10,11,12,7,8,9],[0,1,2,3,5,4,6,11,10,12,8,7,9],[0,1,3,2,5,4,6,11,10,12,8,7,9],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,3,2,7,8,9,4,5,6,10,11,12],[0,1,2,3,8,7,9,5,4,6,11,10,12],[0,1,3,2,8,7,9,5,4,6,11,10,12],[0,1,2,3,7,8,9,10,11,12,4,5,6],[0,1,3,2,7,8,9,10,11,12,4,5,6],[0,1,2,3,8,7,9,11,10,12,5,4,6],[0,1,3,2,8,7,9,11,10,12,5,4,6],[0,1,2,3,10,11,12,4,5,6,7,8,9],[0,1,3,2,10,11,12,4,5,6,7,8,9],[0,1,2,3,11,10,12,5,4,6,8,7,9],[0,1,3,2,11,10,12,5,4,6,8,7,9],[0,1,2,3,10,11,12,7,8,9,4,5,6],[0,1,3,2,10,11,12,7,8,9,4,5,6],[0,1,2,3,11,10,12,8,7,9,5,4,6],[0,1,3,2,11,10,12,8,7,9,5,4,6]]
private def chkMode_19 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x7 0xfffff8 0x1fffff000000 0xe0000f000078 0x70000f0000780 0x3f8003f0001f803 0x1900c110060880 0x60230201181008 0x386dc0422e02115 0xa2050840284200 0x108485004428020 0x255b2a088950446 badCols_19 m U b0 b1 b2
private def c19_0 : Cert := .s 0 0x80050c10061044 0x101008094001003 0x18106ac80040141 [(30,.s 0 0x900100021044 0x81000044041003 0x81822104040141 [(34,.s 0 0x400061044 0x8a00044001002 0x8a20440040140 [(39,.c 0 0x8400000140 0x44020106 0x440021044)]),(39,.s 0 0x80008000020104 0x100000044000143 0x180008040001041 [(57,.c 0 0x8000020100 0x8200044000140 0x8208040001040)]),(52,.s 0 0x80100000021044 0x100200044001001 0x180220040000141 [(47,.c 0 0x10020000020001 0x800044001001 0x10800040001100)]),(57,.c 0 0x200020100020100 0x1000144040140 0x201000004041000)]),(32,.s 0 0x80050100060144 0x100220104000103 0x180360080041041 [(48,.s 0 0x940100021040 0x200010004001007 0x200830100000145 [(45,.s 0 0x50100020104 0x1000104000103 0x1140000001001 [(57,.c 0 0x200000100000100 0x1000104000100 0x201000000001000)])])]),(44,.s 0 0x80010800060140 0x1000014000103 0x81100810001041 [(52,.c 0 0x10010010020001 0x814000141 0x10100004001100)]),(52,.s 0 0x80050c00020140 0x800014001104 0x180820c90001044 [(0,.c 0 0x10070010020001 0x814000141 0x10040084001100),(45,.c 0 0x50c10021004 0x10000014001100 0x10040c80000100)]),(57,.c 0 0x70800060140 0x1008094001100 0x201048890041040)]
private def c19_1 : Cert := .s 0 0x80050c01060045 0x14080d1001023 0x8146ac90041140 [(25,.s 0 0x10010012061004 0x8205950001160 0x18227182040100 [(0,.s 0 0x30012060001 0x8205950000161 0x8205182041100 [(37,.c 0 0x4012061000 0x1010050001061 0x1012002040101),(39,.c 0 0x10002020001 0x8840001061 0x9002001100)]),(1,.s 0 0x10902061040 0x8205042001122 0x8225980000140 [(28,.c 0 0x80030802061040 0x12001022 0x80001810040140),(39,.c 0 0x80010802021040 0x8042001022 0x80009800000140)]),(39,.c 0 0x80018002021004 0x200000842001060 0x280009000000100),(57,.s 0 0x30102060100 0x10009d0001160 0x201000092041000 [(36,.s 0 0x30002060100 0x200001050000160 0x2000000d2041020 [(48,.c 0 0x200030002021000 0x1000042001060 0x201001000000100)]),(38,.c 0 0x200010002041000 0x204842001160 0x200224080000100)])]),(26,c19_0),(27,.s 0 0x800c4c10041000 0x200010058021027 0x280051c40060127 [(32,.c 0 0x80050108060100 0x200000140000127 0x280080008001005),(51,.s 0 0x80050c00040100 0x200000058000127 0x280080c50041027 [(46,.s 0 0x80050810041004 0x8000058001102 0x288040c08040100 [(0,.c 0 0x50018040001 0x1400850001001 0x1400008001100)]),(48,.s 0 0x50c00000005 0x8000448000123 0x80c0808001100 [(57,.c 0 0x50008000100 0x1080840001120 0x201080008001000)])]),(56,.c 0 0x44810061004 0x10010058001022 0x10050840040122)]),(32,.s 0 0x80050100060144 0x220141000123 0x80360081041041 [(43,.s 0 0x80030100060140 0x2000001c1000127 0x280080001041047 [(48,.s 0 0x810100020144 0x220141000123 0xaa0001001041 [(57,.c 0 0x200030001020100 0x200141000160 0x200280100001000)])]),(47,.c 0 0x850101060001 0xc1001023 0x820180001100),(57,.c 0 0x200050100060100 0x220141000160 0x200220081001000)]),(36,.s 0 0x80168010041040 0x2000100d1021027 0x280051001060147 [(45,.s 0 0x10050010060005 0x14080d0001023 0x11449080041100 [(44,.c 0 0x80010010060001 0x201050000123 0x80301000001100),(57,.c 0 0x200050010061000 0x14080d0001020 0x201409000000100)]),(47,.s 0 0x10070001060100 0x81009011000121 0x91048090041021 [(1,.c 0 0x80070001060100 0x10080d1001122 0x81049090041000),(30,.c 0 0x80028001060001 0x800041001021 0x80809000041100)])]),(38,.s 0 0x80044c01040144 0x300012041000123 0x380150cc0041041 [(41,.s 0 0x80060800040140 0x804040001126 0x380844c00041044 [(0,.c 0 0x840000040001 0x4840001061 0x824000001100)]),(45,.s 0 0x80044c00040104 0x100202040000123 0x180340cc0041001 [(40,.s 0 0x200004400000104 0x11412000040122 0x211510480041000 [(0,.c 0 0x10000040001 0x206080000121 0x304000001100)]),(57,.c 0 0x44800040100 0x14000c0001120 0x201440800041000)]),(47,.s 0 0x10044001040100 0x812841000122 0x108508c0041000 [(0,.c 0 0x850801040001 0x40c1001021 0x806800001100),(34,.c 0 0x4401040100 0x11010041000122 0x11010480041000)])]),(43,.s 0 0x80080810041040 0x2000100d1021027 0x280032801020147 [(39,.c 0 0x80008801000140 0x200010041020127 0x280090800021045),(48,.s 0 0x200880000001000 0x10841021067 0x200832001020107 [(45,.s 0 0x12800020104 0x81000040000123 0x81082800001001 [(57,.c 0 0x200010000020100 0x1000840000120 0x201080000001000)]),(51,.s 0 0x880800001040 0x8010041001026 0x8832801000144 [(0,.c 0 0x30001000001 0x1080841001061 0x1082000001100),(57,.c 0 0x200030001000100 0x8000841000160 0x208080000001000)])]),(52,.s 0 0x810801020144 0x802000d1000121 0x80a80810001041 [(41,.s 0 0x820000020100 0x850000165 0x880010001005 [(55,.c 0 0x80000010021004 0x10080050001060 0x900a0000000100)])])]),(44,.s 0 0x80010801060140 0x100200051000123 0x180300810001041 [(51,.c 0 0x80010810040041 0x8200051000123 0x88300801001140)]),(52,.s 0 0x80050c10021044 0x1002000d1001021 0x180260c01000141 [(47,.s 0 0x10070001020100 0x180000851000121 0x190040090001001 [(34,.c 0 0x30401020100 0x8000d1000120 0x800410001000)])]),(56,.s 0 0x50801060144 0x100a011001122 0x101068890041040 [(30,.s 0 0x800001020144 0x1008041001122 0x182a000001040 [(18,.c 0 0x1040104 0x800041001122 0x822000041000)])]),(57,.c 0 0x200050001060100 0x1408851001160 0x201428090001000)]
private def c19_2 : Cert := .s 0 0x80050308020100 0x4b5008012d 0x8008401809000d [(34,.s 0 0x10008020104 0x8004040090108 0x8004408080008 [(5,.s 0 0x4408080004 0x8010440000120 0x8010008010100 [(28,.c 0 0x10410080004 0x20000018000120 0x20000408010100)]),(28,.c 0 0x1040802000c 0x20400410090008 0x20400018080100)]),(36,.c 0 0x5001009000d 0x80000058020029 0x80041008030100),(51,.s 0 0x8001001808000d 0x21400850010029 0xa1400a08000120 [(42,.c 0 0x4001009000d 0x8000018000029 0x8040208010100),(43,.s 0 0x80010208080104 0x1000250010129 0x81080018000029 [(35,.c 0 0x1808000d 0x8000810000129 0x8080008010100),(53,.c 0 0x1800000d 0x8000050000129 0x8080008010100)])]),(56,.s 0 0x50308020100 0x4b5008012c 0x401809000c [(53,.c 0 0x4411003000c 0x100000158000028 0x100040008010100)])]
private def c19_3 : Cert := .s 0 0x50203030104 0x1008ad1080129 0x1010c9492090009 [(26,.s 0 0x80050f00020104 0x101008314090109 0x181168c90080009 [(30,.s 0 0x10850008000d 0x8a00444030009 0x8a28340020100 [(56,.s 0 0x108300080104 0xa00344030100 0x100a28040020000 [(3,.s 0 0x90010002000c 0x100000144010008 0x100820240000100 [(39,.c 0 0x8000000008 0x44010008 0x40000100)])])]),(53,.s 0 0x14041002000d 0x8200114010109 0x108260580000100 [(39,.c 0 0x4040002000d 0x20008404010109 0x120048000000100),(48,.s 0 0x940500020009 0x108200404010009 0x108a20100000100 [(2,.c 0 0x4050002000c 0x21000504010008 0x21060000000100)])])]),(27,c19_2),(32,.s 0 0x150102020104 0x1802001c1000129 0x1803c0003010009 [(19,.s 0 0x900102080104 0x802201c1020121 0x80aa0003030001 [(42,.s 0 0x40100080104 0x220181020121 0x260001030001 [(47,.c 0 0x60001030001 0x800181080021 0x840100090100)])]),(41,.s 0 0x40102020104 0x81000140010129 0x181060002000029 [(43,.c 0 0x80010002000d 0x80040010029 0x8a0100010100)]),(47,.c 0 0x850101020009 0x200000c1000129 0x20880100010100)]),(38,.s 0 0x44203090104 0x180200e41000129 0x180360482010009 [(40,.s 0 0x910002000104 0x80204080000129 0x80b04002010009 [(34,.c 0 0x440001000c 0x1410480000028 0x1410000010100)]),(47,.c 0 0x44201090100 0x81000e41000129 0x181060480010009)]),(41,.s 0 0x60002030100 0x85008012d 0x1000c141209000d [(47,.s 0 0x60000030100 0x1000850080129 0x1010c1410090009 [(53,.s 0 0x60000020100 0x1000050010129 0x1010c1410000029 [(51,.c 0 0xc0400010009 0x21000450000029 0x21020010010100)]),(55,.s 0 0x80020000020100 0x1000050090108 0x81081010080008 [(5,.c 0 0x80010090000 0x8801050000020 0x8821000010100)])]),(51,.s 0 0x80040c1008000d 0x21480052010009 0xa14e0c02000100 [(5,.c 0 0x40412080005 0x8020850000121 0x80e0402010100)]),(55,.s 0 0x20002030100 0x5008012c 0x8101209000c [(46,.c 0 0x8000001002000c 0x1050090008 0x80021000080100)])]),(44,.s 0 0x100201030100 0x80200a51000129 0x180201010010009 [(19,.s 0 0x100201090100 0x80200a41020121 0x80201000030001 [(28,.s 0 0x100010090001 0x8200811020021 0x8201201030100 [(55,.s 0 0x80100010080000 0x8200011030000 0x88201201020100 [(5,.c 0 0x100010090000 0x10000020 0x10100)])]),(51,.c 0 0x80100801080001 0x1400041010021 0x81400a00000120)]),(40,.c 0 0x80100010020009 0x1410010010029 0x81411000000120),(51,.c 0 0x80100801000009 0x21400051010029 0xa1400a10000120)]),(46,.c 0 0x80050c0102000d 0x214080d1090009 0xa1449e90080100),(53,.s 0 0x40003020104 0x10080d1010129 0x1010c9492000029 [(45,.s 0 0x40402020005 0x210084d0010021 0x21049092000120 [(43,.c 0 0x8010020005 0x82000d0000121 0x8288000010100)]),(51,.s 0 0x4040300000d 0x210080d1010029 0x21048492000120 [(43,.s 0 0x80001000009 0x210080d1010029 0x21008090000120 [(2,.c 0 0x801000000c 0x80000d1000128 0x8088001010100)])])]),(55,.s 0 0x10203020104 0x810082d1010128 0x81089092000028 [(19,.s 0 0x203080104 0x810082d1010120 0x81089092000020 [(17,.c 0 0x800203020104 0x10082d1090100 0x1889092080000)])])]
private def c19_4 : Cert := .s 0 0x950300024900 0x2000003c4008107 0x300900404104807 [(28,.s 0 0x910010024805 0x80040c14100003 0x80942e00104900 [(15,.s 0 0x80040c10100001 0x810014008007 0x80812e00008104 [(44,.c 0 0x80000810100001 0x20010214000103 0xa0110a00008100),(53,.c 0 0x210040400100001 0x414008007 0x210002010008104)]),(53,.s 0 0x10140000020904 0x100000014100103 0x310042410100801 [(51,.c 0 0x200100410000005 0x8040014100003 0x208042400100100)]),(56,.s 0 0x940010104800 0x10814020006 0x912a00024904 [(52,.c 0 0x10140010020004 0x10a14004100 0x110050a00100100)]),(57,.c 0 0x40810100000 0x8010014024800 0x8010a00020900)]),(35,.s 0 0x800800100100 0x8100004020906 0x108900880028804 [(0,.s 0 0x800800100001 0x8100084028801 0x8900880028900 [(39,.s 0 0x800100001 0x8004008001 0x8800008100 [(11,.c 0 0x8000000801 0x804100001 0x800100900),(17,.c 0 0x8000020001 0x804100001 0x8800100100)])]),(39,.c 0 0x808800000100 0x8000004028906 0x8800800128804),(57,.c 0 0x800100100 0x8000084028900 0x208000880028800)]),(37,.s 0 0x40000100001 0x881004402c805 0x8812040028904 [(56,.c 0 0x52000020100 0x800044004904 0x100802040100804)]),(39,.s 0 0x48200104100 0x8810244028906 0x30881844002c804 [(0,.c 0 0x48000100001 0x801004402c801 0x8018240028900)]),(51,.s 0 0x910400004005 0x8040444100003 0x8940240104100 [(31,.s 0 0x280040600100100 0x10204004107 0x280010480000007 [(53,.s 0 0x200040400100100 0x20000004000106 0x220000480000004 [(0,.c 0 0x100001 0x20000084000001 0x20000080000100)])]),(57,.c 0 0x200050200000100 0x8000244004100 0x208000040100000)]),(52,.s 0 0x10050200020104 0x180000604104101 0x190140480108001 [(30,.s 0 0x10100200020104 0x80024400c100 0x110800440108000 [(0,.c 0 0x10100200020100 0x244104101 0x10000040108001)])])]
private def c19_5 : Cert := .s 0 0x98400b100900 0x200000811000127 0x30090009a008807 [(17,.s 0 0x900801020104 0x200000099000103 0x300880810100003 [(25,.s 0 0x10000002020104 0x1008890000101 0x11008092100001 [(1,.s 0 0x802020000 0x8002000102 0x8800100100 [(28,.c 0 0x12020000 0x810000102 0x802100100),(31,.c 0 0x2020100 0x800100102 0x882100000)])]),(39,.c 0 0x8801000100 0x200000001020107 0x300080800120005)]),(39,.s 0 0x808003000900 0x200000801000127 0x200880002100807 [(15,.s 0 0x8801000100 0x200000001008107 0x200080800100007 [(25,.s 0 0x2100100 0x8800000101 0x8002008001 [(1,.c 0 0x8002000100 0x800100102 0x802108000),(2,.c 0 0x2000104 0x8800008100 0x8002108000)])]),(46,.s 0 0x8001000900 0x200000801000107 0x200000000100807 [(51,.s 0 0x200008001000100 0x8000801000104 0x208000000100004 [(0,.c 0 0x8000100001 0x8000800000001 0x8008000000100),(1,.c 0 0x8800000100 0x8000000000102 0x8000800100000)])])]),(51,.s 0 0x8000b100100 0x200000811000127 0x20010009a000007 [(46,.s 0 0x200000010100001 0x8000819000101 0x208100089000100 [(1,.c 0 0x810100000 0x8000019000102 0x8100889000100),(2,.c 0 0x801000104 0x1400099000100 0x1400810100000)]),(48,.s 0 0x880801100001 0x810000b000023 0x890080a000100 [(2,.c 0 0xb000104 0x8000801000120 0x808000a100000),(57,.c 0 0x8000b100100 0x8000801000120 0x20800000a000000)])])]
private def c19_6 : Cert := .s 0 0x9c001a104001 0x8010051000027 0x891020b004104 [(31,.s 0 0x800c0402104000 0x200010483000027 0x280010201004107 [(46,.s 0 0x280040400100001 0x8010481004005 0x288010201000104 [(1,.c 0 0x80050201004100 0x8000281000102 0x88000480104000)]),(53,.s 0 0xc0403100100 0x20000001000126 0x20000482000004 [(0,.c 0 0xc0003100001 0x20000081000021 0x20000002000100),(57,.c 0 0xc0003100100 0x20000081000120 0x220000002000000)])]),(34,.c 0 0x10009004104 0x21400051000122 0x21400418104000),(55,.s 0 0x11020b000104 0x81000251000122 0x8118001a100000 [(46,.s 0 0x80100209000104 0x1400251000102 0x81400018100000 [(40,.c 0 0x80100018000004 0x8010010000102 0x88010008100100)])]),(57,.s 0 0xc020b104100 0x21400251000120 0x22140001a004000 [(40,.c 0 0x8001a104000 0x8010010000120 0x20801000a004100)])]
private def c19_7 : Cert := .s 0 0x95020b024900 0x2000042d1008127 0x30098541a104807 [(26,c19_4),(32,.s 0 0x9c010a104100 0x101c1028127 0x30091000b024007 [(55,.s 0 0x900101020104 0x4100c9008122 0xc90140100022 [(25,.c 0 0x10102020104 0x140100122 0x82108000)])]),(35,c19_5),(37,.s 0 0x884012104801 0x8010051028025 0x8812003024904 [(42,.s 0 0x840001024900 0x6011000125 0x100804010104805 [(15,.c 0 0x44001100001 0x800011008005 0x842010000104),(51,.c 0 0x840010104001 0x8002011000025 0x8800001004104)]),(55,.s 0 0x884003100900 0x8012041028124 0x8810042028804 [(28,.s 0 0x880012100800 0x8012011028024 0x8810003028904 [(46,.c 0 0x80010001020804 0x400011108800 0x80402010100100)]),(46,.c 0 0x80004001020104 0x8012041008900 0x88010040108800)]),(56,.s 0 0x804003104900 0x20010041020124 0x20812002024804 [(28,.c 0 0x10003024904 0x2011000120 0x100000012104800)])]),(39,.s 0 0x80018201024104 0x8040243008922 0x1880c940210c800 [(0,.s 0 0xc8001104001 0x8000043028821 0x8009202024900 [(40,.s 0 0x18000024001 0x480002108021 0x489002104100 [(11,.c 0 0x8002000801 0x10000000121 0x91002100900)])]),(57,.s 0 0x48203000900 0x20001024102c120 0x2000d1042120820 [(51,.s 0 0xc8201104100 0x20400243000120 0x220408002004000 [(40,.c 0 0x18000004100 0x480002100120 0x200488002104000)])])]),(51,c19_6),(52,.s 0 0x91020b024104 0xa00042d1008120 0x1a098541a104000 [(0,.s 0 0x100c4012100001 0x100d802c021 0x10051242020120 [(24,.s 0 0x9c0001104001 0x200040c1028021 0x20905000024100 [(28,.c 0 0x140010024001 0x10000011008121 0x10081001104100)]),(44,.c 0 0x104010104001 0x20010050028021 0x20111200024100)]),(42,.c 0 0x10044201020104 0x29900c120 0x110041010100020)]),(55,.s 0 0x91020b020904 0x4002d1008122 0xd8101a100822 [(38,.c 0 0x81020b000904 0x80004241100122 0x8090408a108800)])]
private def c19_8 : Cert := .s 0 0x148d100c0048 0x8a0015402880a 0x8a60e40068940 [(14,.s 0 0x158500064008 0x8a0054400004a 0x8b28240004140 [(28,.c 0 0x50410060048 0x90001400400a 0x920600004140),(31,.c 0 0x850500060048 0x58400400a 0x800280004140)]),(31,.s 0 0x80050f00060140 0x30408010a 0x180000c80088048 [(11,.c 0 0x50200080900 0x80200e0400014a 0x180240c80000848),(53,.c 0 0x40500060048 0x2000050400010a 0x120000080008140)]),(40,.s 0 0x80010500060140 0x10100811400010a 0x181108410008048 [(11,.s 0 0x910000000900 0x100801400010a 0x1908410000808 [(6,.c 0 0x108410000040 0x10014000802 0x10400000940)])]),(53,.s 0 0x168510040048 0x8a0015402880a 0x8a40440068940 [(56,.s 0 0x940100060900 0x20015400014a 0x100b20050000848 [(39,.c 0 0x48000020800 0x10020004400084a 0x100208040000148)])])]
private def c19_9 : Cert := .s 0 0x80050d00060844 0x100000184084809 0x1c0040e800c0149 [(15,.s 0 0x80050f000c0144 0x200304000109 0x80240c80048049 [(47,.c 0 0x850d00040009 0x10000484088009 0x50800b04080100),(53,.s 0 0x10040100040104 0x200504000149 0x10240480048049 [(57,.c 0 0x200040100040008 0x20000104000148 0x220000084008100)])]),(52,.s 0 0x10050200020104 0x80200604004149 0x190240480000049 [(19,.s 0 0x800a00080144 0x80200604020101 0x180a00c80020041 [(42,.c 0 0x10040200020104 0x204080141 0x110040084080001)]),(35,.c 0 0x80080002004d 0x10000084000009 0x10800804000140)]),(53,.s 0 0x40100060904 0x200504000149 0x100240480040849 [(51,.c 0 0x4040004004d 0x20000484000109 0x220040004040140),(57,.s 0 0x200040100060100 0x200104000148 0x200200080000048 [(11,.s 0 0x40000000900 0x200000004000108 0x200000080000808 [(6,.c 0 0x840 0x20000084000800 0x20000080000140),(45,.c 0 0x200000000000100 0x200004000900 0x200200080000800)])])]),(57,.s 0 0x50b00060140 0x200000304084108 0x200000880080048 [(11,.c 0 0x50200080900 0x200a04000148 0x240880000848)])]
private def c19_10 : Cert := .s 0 0x100180100c0005 0x824005402c801 0x1824a240068900 [(34,.s 0 0x100180000c0104 0x820004402c900 0x18208440068800 [(28,.s 0 0x10010000060900 0x20000014084104 0x30000410080804 [(15,.c 0 0x100100000c0104 0x200014008100 0x10200410048000)])]),(35,.s 0 0x100800060104 0x1008014080101 0x10088100c8001 [(11,.s 0 0x100800080804 0x1008014000801 0x1008810000101 [(57,.c 0 0x8010080800 0x200814000100 0x200200800000900)]),(52,.c 0 0x100810020005 0x10000014088001 0x10000804080100),(57,.s 0 0x88000c0100 0x1000014008100 0x201000810048000 [(17,.c 0 0x800020100 0x1008014080100 0x201008810080000)])]),(44,.s 0 0x100102000c0900 0x100200254004101 0x110300050048801 [(17,.s 0 0x10010200020100 0x100200254004101 0x110300050000001 [(19,.c 0 0x10100010020001 0x1000054080001 0x11000204080100)]),(51,.c 0 0x110010084001 0xa1000054040001 0xa1100204044100)]),(56,.s 0 0x100180100c0004 0x240054024800 0x1024a240060900 [(53,.s 0 0x10040000060904 0x100200054000100 0x110242050040800 [(39,.c 0 0x8000020104 0x240044000900 0x100248040000800)])]),(57,.s 0 0x182000c0100 0x824024402c900 0x208248040068800 [(28,.s 0 0x200050200060100 0x20000214084100 0x220000010088000 [(11,.c 0 0x200010010080000 0x240014000800 0x200240200000900)])])]
private def c19_11 : Cert := .s 0 0x488100c0048 0x801005402c808 0x8070a40068940 [(48,.s 0 0x200010000080008 0x804004402c808 0x208060240028900 [(6,.s 0 0x70a00020140 0x800024400c900 0x208040840008840 [(19,.s 0 0x40a00080140 0x8020204028900 0x208060800028840 [(30,.c 0 0x80140 0x44000100 0x200000040000040)])]),(35,.s 0 0x800080100 0x8020004028900 0x208020800028800 [(3,.s 0 0x20800020008 0x1000004008008 0x1000800008100 [(11,.c 0 0x808 0x1000804000008 0x1000800000900),(51,.c 0 0x200000000000008 0x1000804000008 0x201000800000100)])])]),(53,.s 0 0x200008010040008 0x8040054028808 0x208060040028900 [(6,.s 0 0x68000000140 0x8000044028900 0x208040040028840 [(28,.s 0 0x40010020040 0x8020014000100 0x208020000000140 [(11,.c 0 0x840 0x200000014000800 0x200000010000140),(15,.c 0 0x140 0x200000014000100 0x200000010008040)])])])]
private def c19_12 : Cert := .s 0 0x148c100c0049 0x881005402c80d 0x48872e40068944 [(1,c19_8),(31,c19_9),(32,.s 0 0x950100064008 0x20000014408800d 0x240920004084105 [(6,.s 0 0x140100080144 0x200010144024101 0x300070040028041 [(54,.c 0 0x100100080045 0x5004402c001 0x40050140028140)]),(45,.s 0 0x501000c0104 0x200144024101 0x340040068001 [(56,.c 0 0x50100060104 0x21000144084100 0x211400040c4000),(57,.c 0 0x50100064100 0x21000144088100 0x221000004084000)]),(56,.c 0 0x950100064008 0x2000014408000c 0x60920004084104)]),(45,c19_10),(52,.s 0 0x80140c1008004d 0x81005402c009 0x80870e40028140 [(53,.c 0 0x14041002000d 0x10000054000149 0x110060404008100),(56,.s 0 0x1014001002000c 0x810854004048 0x10870a40000140 [(19,.s 0 0x140a00080144 0x800244020100 0x100860840020040 [(28,.c 0 0x140a00020144 0x800214080100 0x100860810080040)])])]),(56,.s 0 0x1488100c0048 0x81005402480c 0x40872a40060944 [(53,.s 0 0x140000060844 0x101008014000808 0x10106a010040148 [(30,.s 0 0x90000002080c 0x100000044040048 0x100822040040940 [(39,.c 0 0x8000020804 0x100000044000848 0x100008040000148)])])]),(57,c19_11)]
private def c19_13 : Cert := .s 0 0x801c01000c0048 0x2000101c802c02f 0x2c0070040060167 [(24,.s 0 0x840101060041 0x214800c108c021 0x61c80100084140 [(1,.c 0 0x840101060140 0x20480041084122 0x20d8018008c040),(2,.s 0 0x800401000c0144 0x10001c100c120 0x1810c0001044040 [(17,.s 0 0x101020104 0x204000c1084140 0x60480180084000 [(42,.c 0 0x101080144 0x40040081024100 0x140040100020040)])]),(44,.s 0 0x100101080041 0xa0000041068021 0xe0000100060140 [(14,.c 0 0x100001064001 0x141000061 0x40100100004100)])]),(25,.s 0 0x10102064100 0x20000014008016f 0x30002008208c00f [(45,.s 0 0x10102060104 0x21000140084122 0x210000820cc000 [(0,.c 0 0x10100060001 0x210000c208c021 0x21000102084100),(57,.c 0 0x10102064100 0x210001c0088120 0x221000002084000)]),(54,.s 0 0x101020c0104 0x1c000c169 0x40000042040069 [(17,.c 0 0x1010002004d 0xc2084009 0x40000102084140)])]),(45,.s 0 0x50100060104 0x21480140084122 0x215c00800cc000 [(0,.s 0 0x50100060001 0x214800c008c021 0x21480100084100 [(44,.s 0 0x110000064001 0x200140008021 0x300100004100 [(19,.c 0 0x1001000c0100 0x200140028121 0x200000060001)])]),(57,.c 0 0x50100064100 0x214801c0088120 0x221480000084000)]),(47,.s 0 0x8c0100040008 0x101c002c02b 0x40830040020123 [(19,.c 0 0x840100060001 0x800c0088023 0x408a0100080102),(53,.s 0 0xc0100040100 0x100014000012b 0x101020080008009 [(17,.c 0 0x8c0100000009 0x200000c002000b 0x20820180020100)])]),(56,.c 0 0x5010006004c 0x201001c808402a 0x601600880c4140)]
private def c19_14 : Cert := .s 0 0x4401060140 0x21408051084122 0x214284900cc040 [(3,.s 0 0x810408064808 0x800444000010a 0x882408800c900 [(28,.s 0 0x10408064808 0x2040041000000a 0x20420018004900 [(15,.c 0 0x10408040008 0x41000800a 0x20018008100)]),(39,.c 0 0x8400004808 0x801044002800a 0x801000002c900)]),(11,.s 0 0xc401080840 0x214000d1000822 0x21420490000140 [(27,.c 0 0x4018080800 0x10050000122 0x10408000900),(40,.s 0 0x10400000840 0x1408090000822 0x1408490000140 [(38,.s 0 0x4400000140 0x810000000922 0x810480000840 [(45,.c 0 0x4000000900 0x10000000102 0x10400000800)])])]),(27,.s 0 0x10008064100 0x4050080122 0x4418084000 [(15,.c 0 0x10008040100 0x4050088102 0x4418080002),(51,.c 0 0x10008044100 0x21400050080122 0x21400418084000)]),(40,.s 0 0x10400060140 0x1408010004122 0x140849000c040 [(38,.c 0 0x10400040140 0xa04000004122 0xa0448000c040)])]
private def c19_15 : Cert := .s 0 0x10401060844 0x214080d108c820 0x614284100c4140 [(1,c19_14),(3,.s 0 0xc410040008 0x88100d802c80c 0x48830440060904 [(52,.c 0 0x441002000c 0x100100d800c008 0x10030440000100)]),(27,.s 0 0x10408064800 0x20004450088024 0x60004018084904 [(51,.s 0 0x104000c0104 0x21400018004120 0x61400410040020 [(30,.c 0 0x408084004 0x21400440040020 0x61400008044100)])]),(38,.s 0 0x44010c0144 0xa000c100c920 0x40a20400044840 [(40,.c 0 0x10400040844 0xa0408000c820 0x40a04400044140),(53,.s 0 0x10004001040904 0x2004c1000160 0x10220400048840 [(47,.c 0 0x4401040800 0x110000c1008820 0x11020400040100)])]),(52,.s 0 0x830001020140 0x200000d108c124 0x20800410084044 [(45,.c 0 0x10010000020104 0x204000d008c120 0x30400410084000)])]
private def c19_16 : Cert := .s 0 0x95000b064809 0x214080d1080069 0x21d0909a084900 [(1,.s 0 0x95000b064808 0x214080d108002a 0x21d0909a084900 [(6,.s 0 0x160003020840 0x4080d3084802 0x449090084140 [(40,.s 0 0x80010002020840 0x8092004802 0x80009090004140 [(44,.c 0 0x80010010020040 0x100010004802 0x80101000004940)])]),(41,.c 0 0x60012060808 0xc0005008402a 0xc410020c4900)]),(2,.s 0 0x10050003060904 0x214080d1084160 0x314490920c4800 [(3,.s 0 0x1005001206080c 0x800280d8004008 0x9006900a044900 [(48,.c 0 0x8001000a024804 0x41042000808 0xc0060048004108)]),(27,.s 0 0x10050000060904 0x40400058004120 0x50441050040820 [(19,.s 0 0x100400000c0904 0x40400058000120 0x50441050040820 [(17,.c 0 0x80000018080004 0x40040050020000 0xc0041008020100)])]),(41,.c 0 0x80060002060800 0x20000052084864 0xa00410100c4104),(54,.c 0 0x80050003060804 0x10080d3084860 0x810490900c4100)]),(41,.s 0 0x10060012060809 0x21400050084069 0x314410020c4900 [(55,.c 0 0x10020012060808 0xc00050080068 0x10c010020c0900)]),(52,.s 0 0x95000b024009 0x200000d1080069 0x2090109a084100 [(45,.s 0 0x10140012020001 0x204000d0084021 0x30401002084100 [(40,.c 0 0x110012024001 0x10400090000021 0x10501002004100)]),(55,.s 0 0x91000b020100 0x800000d1000168 0x8090109a000008 [(19,.c 0 0x8010000b020040 0x8000d3080020 0x80801018080140)])]),(54,.s 0 0x95000b064900 0x10080d1080169 0x190909a084809 [(55,.s 0 0x91000b060900 0x810080d1000168 0x8190909a000808 [(19,.s 0 0x90800b080900 0x4010d1000160 0x40c000da000820 [(17,.s 0 0x8010800b020000 0x10000d3080040 0x81009098080100 [(47,.c 0 0x80000000020100 0x801000080100 0x80800000080000)]),(18,.c 0 0x90001a080000 0x800000d1040020 0x8080100b040100)])])]),(57,.s 0 0x5000b064900 0x214080d1080160 0x2140909a084800 [(3,.c 0 0x5001a064808 0x214080d0000008 0x2140900a004900),(45,.c 0 0x200050002060800 0x214080d2084820 0x221409010084100)])]
private def c19_17 : Cert := .s 0 0x500030c0904 0x80204051008169 0x80246012040849 [(14,.s 0 0x850003064100 0x405100016d 0x80601200400d [(43,.s 0 0x12001060100 0x5100412d 0x8205000002d [(6,.c 0 0x80010004001 0x8010051020045 0x8012001024104),(48,.c 0 0x1000102400d 0x1080041000029 0x1082000004100)]),(46,.s 0 0x4400106004d 0x8010041004009 0x8052040040140 [(28,.c 0 0x5000106004d 0x400011004009 0x442010040140),(45,.s 0 0x44000060005 0x1410000004001 0x1452000040100 [(30,.c 0 0x4000060005 0x8200040004001 0x8202040040100)])]),(48,.c 0 0x80400302400d 0x1050041000069 0x1852002004100)]),(17,.s 0 0x5000302000d 0x21400051080049 0x21442012080100 [(43,.s 0 0x810001020144 0x202051000109 0xa80050000049 [(19,.s 0 0x2001020104 0x1000051080141 0x1082010080001 [(47,.c 0 0x880010080001 0x51020001 0x802001020100)])]),(47,.c 0 0x850001020009 0x100000051080009 0x100802010080100)]),(43,.s 0 0x800100c0049 0x881205000882d 0x8810040048944 [(24,.s 0 0x800010c0041 0x8802041008825 0x8800040048944 [(28,.c 0 0x800800100c0001 0x8000011008865 0x88002001048904)]),(45,.s 0 0x800100c0001 0x8012050008825 0x8010040048904 [(48,.s 0 0x12000080104 0x81000040008121 0x81082000000001 [(11,.c 0 0x10000080805 0x21080040000021 0x21082000000900),(53,.c 0 0x5 0x21080040008021 0x21082000000100)]),(53,.c 0 0x10040805 0x20080050008021 0x20082000040900)])]),(47,.s 0 0x440010c0900 0x181000051008129 0x181042010040809 [(40,.c 0 0x4010040809 0x8810010008029 0x8812000040900),(51,.c 0 0x800400010c0009 0x21000051000029 0xa1042010040100)]),(51,.s 0 0x800500100c000d 0x21400052000069 0xa1442002040100 [(24,.c 0 0x800400010c0005 0x21400051000061 0xa1442010040100)]),(56,.s 0 0x440030c0904 0x202051000168 0x100240052040848 [(40,.c 0 0x401204080c 0x1010010000068 0x1012002040900)])]
private def c19_18 : Cert := .s 0 0x8001800002400d 0x804004200880b 0xc804820200c900 [(35,.s 0 0x88000000009 0x880080002880d 0x48808000028904 [(1,.s 0 0x808800000008 0x800000202880a 0x8800802028900 [(43,.s 0 0x8800000008 0x8000000080a 0x80800000900 [(15,.c 0 0x80800000008 0x800000800a 0x8800008100),(17,.c 0 0x88000000008 0x80002000a 0x8800020100)])]),(25,.c 0 0x800002000d 0x8000802008809 0x48008002008900),(57,.s 0 0x200008000000008 0x8000800028808 0x208000000028900 [(43,.c 0 0x88000000008 0x8000800028808 0x8008000028900)])]),(43,.s 0 0x80088000004009 0x881004002880f 0x8881820002c904 [(57,.s 0 0x88000004008 0x8010040028808 0x8018200024900 [(53,.s 0 0x88000000008 0x200000040028008 0x200008000020100 [(11,.c 0 0x8000000808 0x20080000000008 0x20080000000900),(51,.c 0 0x200080000000008 0x20008000000008 0x220008000000100)])])]),(56,.s 0 0x808002004808 0x2001004002000e 0x60810202024904 [(42,.s 0 0x48000024008 0x80000000080e 0x40808200004904 [(53,.c 0 0x4000002080c 0x10000800000000a 0x100048000000900)])]),(57,.s 0 0x48002000808 0x20001004002c008 0x200050242020900 [(51,.s 0 0x200050000000008 0x20408040004008 0x220408200004100 [(25,.c 0 0x8002004008 0x20010240000108 0x220010202004100)])])]
private def c19_19 : Cert := .s 0 0x80048a01080140 0x200010241008107 0x2c00d0800000047 [(25,.s 0 0x8202080100 0x200010a40000147 0x200010002008007 [(53,.s 0 0x8002000100 0x200000040000147 0x200000002008007 [(45,.s 0 0x8002000100 0x20000040008104 0x220000002000004 [(0,.c 0 0x8002000001 0x20000000008001 0x20000002000100),(1,.c 0 0x8002000100 0x20000000000102 0x20000002008000)])]),(54,.c 0 0x10002080005 0x8840008041 0x40008002008100)]),(45,.s 0 0x48a00080100 0x200010240008107 0x2000d0800000007 [(46,.s 0 0x50a00080104 0x20408240000102 0x20448800008000 [(0,.c 0 0x48800080001 0x20410040008001 0x20450a00000100),(57,.c 0 0x18200080100 0x240a40008100 0x200248800000000)]),(53,.s 0 0xc8000000100 0x20000040008104 0x220008000000004 [(0,.c 0 0xc8000000001 0x20000040008001 0x20008000000100),(1,.c 0 0xc8000000100 0x20000040000102 0x20008000008000)])])]
private def c19_20 : Cert := .s 0 0x808203084900 0x200010a41020167 0x240890002024807 [(3,c19_18),(15,c19_19),(42,.s 0 0x40001020844 0x20408001084822 0x60448200084140 [(0,.c 0 0x40001024801 0x20408001080061 0x60408200084900),(47,.c 0 0x840201024900 0x20008201080122 0x60808000084800),(57,.c 0 0x40201024900 0x20408201080160 0x220408000084800)]),(46,.s 0 0x80018001084005 0x8200841020841 0x88208200024900 [(1,.c 0 0x80010801020840 0x20408041084802 0xa0408a00084140),(57,.c 0 0x10201024900 0x20408a41080140 0x220408000084800)]),(53,.s 0 0x8003000900 0x200000041020167 0x300080002020807 [(45,.s 0 0x200000002020804 0x20008042000922 0x220088000000100 [(0,.c 0 0x2020801 0x20008040000121 0x20088002000900)]),(51,.s 0 0x200008001000001 0x20080043000061 0x220080002000100 [(1,.c 0 0x8003000040 0x20080043000022 0x20080000000140),(2,.c 0 0x8003000004 0x20080043000060 0x20088000000100)])]),(55,.c 0 0x80018003020804 0x80043080862 0xc0088200080102)]
private def c19_21 : Cert := .s 0 0x880209044900 0x200000a5108016f 0x20082009808c80f [(17,.s 0 0x830209024100 0x200000a5108014f 0x24088001808400f [(31,.s 0 0x81080102004d 0x1008008108400b 0x50880a00080142 [(53,.s 0 0x210000001020104 0x200081000149 0x210280000000049 [(1,.c 0 0x80001000048 0x2000008102000a 0x20000080020140)]),(57,.c 0 0x80801080048 0x200010081024008 0x200010a00020140)]),(45,.s 0 0x210010010020005 0x21080050084003 0x231080200084100 [(35,.s 0 0x210000000020104 0x1000810080101 0x211080010080001 [(1,.c 0 0x800020100 0x1000010080102 0x1080810080000)])]),(52,.s 0 0x8001001802400d 0x10080850080049 0x900a0208084100 [(24,.s 0 0x80000001024104 0x20800851080140 0xa0880010084000 [(0,.s 0 0x880010084001 0x851020041 0x800001024100 [(53,.c 0 0x10000001020001 0x80001000001 0x10080000000100)])])])]),(40,.s 0 0x10010000040904 0x8100009800c129 0xd1080010040829 [(1,.s 0 0x10008044900 0x8100009000012a 0x81080098004808 [(6,.s 0 0x80010000000140 0x100009000c102 0x8108009000c040 [(11,.c 0 0x80010000800 0x10010000142 0x10080000902)]),(15,.s 0 0x880018040008 0x1001000010a 0x810088008100 [(45,.c 0 0x10000040100 0x1000090008102 0x1080090008000)])]),(6,.s 0 0x80010000000144 0x100009000c101 0xc1080010000041 [(11,.c 0 0x10000000904 0x81000090000141 0x81080090000801),(57,.c 0 0x200080010000000 0x801009000c040 0x208010000000140)]),(57,.s 0 0x200010000040100 0x100009800c128 0x201080010000028 [(11,.s 0 0x10008000900 0x200090000128 0x280018000808 [(48,.c 0 0x10008000900 0x1080000000128 0x201080008000808)])])]),(45,.s 0 0x80080800044800 0x2000000d0088827 0x280000a10084107 [(48,.s 0 0xa00084104 0x8200240008922 0x828080000c800 [(0,.c 0 0x80000084801 0x21000840008021 0x21000a00004900),(57,.c 0 0x80200084900 0x21000a40008120 0x221000800004800)]),(52,.c 0 0x10080010080001 0x200008d000c025 0x30000a00004104),(53,.s 0 0x80000040900 0x20000050000126 0x20000090008804 [(0,.c 0 0x80010040801 0x200000d0008021 0x20000000000900),(57,.c 0 0x200080010040000 0x82000d0008820 0x208200000000900)])]),(51,.s 0 0x80080a010c0140 0x2000002d900412f 0x2c002085004006f [(48,.s 0 0x8000000908004d 0x2108004100402b 0xe10a0208004140 [(35,.s 0 0x80080108004d 0x802000900012b 0x488a0808000140 [(57,.c 0 0x200080001080008 0x8000809000068 0x208020008000100)]),(57,.s 0 0x80209084100 0x8020241000160 0x208020008004000 [(3,.c 0 0x200080000000008 0x8000048004008 0x208020240000100)])]),(53,.s 0 0x200080010040009 0x800005900012b 0x208020089000100 [(2,.c 0 0x1004004c 0x80200d9000128 0x80a0009040140),(6,.s 0 0x200080001000001 0x200000d1000041 0x220020090000100 [(1,.c 0 0x80001000140 0x20000051000102 0x20020090000040)])])]),(52,.s 0 0x80080009080049 0x208000d100c02d 0xa0820218004144 [(35,.c 0 0x80081008004d 0x20099008129 0x8a0809000140)]),(54,.s 0 0x880009044900 0xd108812d 0x4080001808480d [(6,.c 0 0x80810080041 0xd100c805 0x40000801004944),(35,.s 0 0x880009040900 0x81108012d 0x80009808880d [(48,.c 0 0x80000908080d 0x801008129 0x40880808000900)])])]
private def c19_22 : Cert := .s 0 0x10044202060904 0x21400250084122 0x315400920cc800 [(0,.s 0 0x100502020c0900 0x204a50000121 0x10344092048801 [(14,.c 0 0x150012064001 0x82040d0000021 0x8304202004100),(17,.s 0 0x10140012020001 0x214008d0080001 0x31400282080100 [(40,.c 0 0x110012020001 0x11400090000001 0x11500002000100)]),(51,.c 0 0x1400120c0001 0x214108d0000021 0x21450a02040100)]),(35,.s 0 0x10004002060904 0x400810080122 0x105000920c8802 [(48,.s 0 0x4002080904 0x8200800028120 0x208300002028800 [(1,.s 0 0x100802080800 0x8204002020822 0x8204800020100 [(15,.c 0 0x4002080100 0x1400800000102 0x1500802008000)])]),(57,.s 0 0x4002060900 0x400890080120 0x2004000920c0800 [(15,.c 0 0x40120c0000 0x200890008100 0x200200802040100)])]),(40,.s 0 0x10010002060904 0x80204010004122 0x9030409204c800 [(51,.s 0 0x10002040104 0x1400090004122 0x201500092044000 [(55,.s 0 0x80010002040004 0x1400092000022 0x81400090040100 [(44,.c 0 0x80100010040000 0x1410010000022 0x81410000040100)])]),(57,.c 0 0x10002064900 0x204090008120 0x200204012004800)]),(55,.s 0 0x10004202060904 0x1400250080122 0x115000920c8800 [(51,.c 0 0x801000020c0004 0x14000d2000022 0x81400290040100)]),(57,.c 0 0x44202060900 0x214002d008c120 0x2214400120c4800)]
private def c19_23 : Cert := .s 0 0x800508010c004d 0x214000d100402b 0xe1460a90044140 [(25,.s 0 0x100120c000d 0xa10008d0004069 0xe1020282044100 [(1,.s 0 0x80030810040048 0x2100005208402a 0xa1000a020c4140 [(31,.s 0 0x108020c0040 0x800008200002a 0x8000a80040148 [(14,.c 0 0x10202044100 0x20000016a 0x82004048)])]),(57,.s 0 0x200010010040008 0x21000852084068 0x221020202084100 [(31,.c 0 0x10202044100 0x8000a80080168 0x208000082084008)])]),(27,.s 0 0x8001001808400d 0x2140085004002b 0xe1400a08044100 [(42,.s 0 0x400100c000d 0x21400018004029 0x61440200040120 [(1,.c 0 0x40018044008 0x800001008002a 0x8000208084100),(57,.s 0 0x402000c0100 0x21400218004120 0x221440010040020 [(3,.c 0 0x200040010040008 0x8000018004008 0x208000200000100)])]),(57,.s 0 0x10208044100 0x21400a50080120 0x221400018084000 [(3,.s 0 0x200010010040008 0x8000058004008 0x208000240000100 [(35,.c 0 0x200000010040008 0x8000818000008 0x208000008000100)])])]),(44,.s 0 0x801008010c0049 0x2140005100402b 0xe1400a10044140 [(40,.s 0 0x80010010044009 0x810001000002b 0xc8100000004100 [(6,.c 0 0x80100010004001 0x8010010000043 0xc8010000004140)])]),(57,.c 0 0x200050001040008 0x214008d1084068 0x221420290084100)]
private def r19_0 : Cert := .s 0 0x95020b064900 0x200004a5108016f 0x30092409a08c80f [(12,c19_1),(16,c19_3),(20,c19_7),(26,c19_12),(32,c19_13),(34,c19_15),(36,c19_16),(37,c19_17),(39,c19_20),(43,c19_21),(45,c19_22),(51,c19_23),(52,.s 0 0x95020b024100 0x4a5108016d 0x10092409a08c00d [(53,.s 0 0x10044003020104 0x59000169 0x1100600d2008029 [(44,.c 0 0x10100001020009 0x20004051008069 0x30004010000140)]),(55,.s 0 0x81020b080104 0x800042d1008168 0x8092401a000048 [(17,.s 0 0x81020b020104 0x80000251000148 0x8092009a000008 [(19,.c 0 0x8010000b020044 0x8000d3080000 0x80820218080140)])])]),(54,.s 0 0x95000b064900 0x485108016d 0x10090409a08c80d [(48,.s 0 0x90400b02480d 0x410841080069 0x40d1000a084900 [(15,.s 0 0x8004480108004d 0x90004b008009 0xc094080a000140 [(40,.c 0 0x91000200000d 0x80004008008049 0xc0904002000140)]),(42,.c 0 0x80400908480d 0x40001020069 0x40840008024900)]),(55,.s 0 0x8000401808004c 0x100d1068828 0xc0010009060940 [(25,.c 0 0x80010002060844 0x40d2088828 0x800040100c0148),(44,.s 0 0x100010c0900 0x80004051008168 0x80104010040848 [(17,.c 0 0x110001020008 0x400051080048 0x40500010080100)])])]),(55,.s 0 0x81020b060900 0x425108016e 0x92409a08880e [(46,.s 0 0x80010009060840 0x40d108880e 0x8002421808014e [(44,.s 0 0x80100001060840 0x405108880a 0x800042100c014a [(40,.c 0 0x10000060900 0x8000401000014a 0x80104010008848)])])])]
private def r19_1 : Cert := .s 0 0x80004401082085 0xa2000450200a3 0x2ca202440032000 [(23,.s 0 0x80004401800081 0x114000450800a3 0xd1402404080000 [(17,.s 0 0x2401020001 0x11400045080003 0x11402404880000 [(28,.s 0 0x2410080001 0x82200015020003 0x82202401820000 [(56,.c 0 0x10002001020000 0x100000015080002 0x110002010880000)]),(55,.c 0 0x1820000 0x11400045080002 0x51402004880000),(56,.c 0 0x10002001080000 0x42200045020002 0x52202040820000)]),(28,.s 0 0x80000401800001 0x100400015080023 0x1c0402410080000 [(52,.c 0 0x10880001 0x82200015000021 0x182200401800000)]),(56,.c 0 0x10006001080080 0x422000450000a2 0x52202040800000)]),(28,.s 0 0x80100410082005 0xa200015022023 0x28a202401030000 [(47,.s 0 0x80000401022001 0x800015082023 0xc0802410090000 [(56,.c 0 0x800001020000 0x100000015080022 0x100802010090000)]),(50,.s 0 0x10002010092001 0x80200015022023 0x190202401030000 [(46,.c 0 0x80000410082001 0x8202011032003 0x8c200401020000),(54,.c 0 0x80000401022001 0x100000015082021 0x1c0000410080000)]),(56,.c 0 0x10100001020004 0x100000015080022 0x110002010090000)]),(44,.s 0 0x80100001082081 0xa2040410200a3 0xca204000032000 [(26,.s 0 0x100000082081 0xa200044030083 0x4a200040022000 [(52,.c 0 0x10100000020081 0x44080081 0x110000004082000)]),(52,.c 0 0x104001020081 0x104000410800a1 0x110500000082000)]),(47,.s 0 0x4401082081 0x88000450200a3 0x48802440032000 [(49,.s 0 0x804001080081 0x1010004050020a3 0x141802400012000 [(17,.c 0 0x800001022001 0x101000005092003 0x101802400080000)]),(52,.c 0 0x80004001020081 0x100000450800a1 0x190000404082000)]),(50,.s 0 0x80004401022081 0x104000450800a3 0xd0402404092000 [(45,.s 0 0x10006400090081 0x82004440200a3 0x1c202040030000 [(13,.s 0 0x10006000082000 0x4000440020a2 0x14402004000080 [(17,.c 0 0x10002000022000 0x400044082002 0x14402004080000)]),(55,.s 0 0x10006000030080 0x4000440800a2 0x14402004090000 [(51,.s 0 0x80000000080080 0x4000440100a2 0x84400040010000 [(37,.s 0 0x80000000080080 0x4020400000a0 0x84400040000000 [(26,.c 0 0x2000080000 0x80000004000000 0x84002000000000)])])])]),(56,.c 0 0x10004001020080 0x40000450800a2 0x54002004090000)]),(56,.c 0 0x10006001030084 0x10000450800a2 0x111002004090000)]
private def r19_2 : Cert := .s 0 0x10100400802005 0x21402400012003 0x235400000000000 [(55,.c 0 0x80100000800004 0x11402000010002 0x95400000000000),(56,.c 0 0x10100000800004 0x25002000010002 0x135000000000000)]
private def r19_3 : Cert := .c 0 0x10000400002001 0x180002400012003 0x1d0000000000000
private def orbs_19 : List (Nat × Nat × Cert) := [(8, 0xe9baa74dd50, r19_0), (19, 0x140550a02a8, r19_1), (45, 0x2b600000000000, r19_2), (47, 0x1d4800000000000, r19_3)]

set_option maxHeartbeats 2000000 in
private lemma modes_ok_19 : checkModesOk l4_19 cands_19 modes_19 badCols_19 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_19 : checkVmCompatOk cands_19 0x0 0x7 0xfffff8 0x1fffff000000 0xe0000f000078 0x70000f0000780 0x3f8003f0001f803 0x1900c110060880 0x60230201181008 0x386dc0422e02115 0xa2050840284200 0x108485004428020 0x255b2a088950446 compat_19 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_19 : checkCandsComplete l4_19 cands_19 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma auts_ok_19 : checkAutsOk l4_19 cands_19 auts_19 orbs_19 = true := by decide
private lemma nodup_19 : cands_19.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_19 : chkMode_19 0 (((1 <<< cands_19.length) - 1) - (((1 <<< cands_19.length) - 1) &&& foldOrbs orbs_19 0)) 0x106401020085 0x550002fb 0x200102450812078 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_19_0 : checkCertG chkMode_19 compat_19 0x100 0x3f9ffffdf1fd86f 6 r19_0 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_19_1 : checkCertG chkMode_19 compat_19 0x80000 0x3dff064558320a7 6 r19_1 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_19_2 : checkCertG chkMode_19 compat_19 0x200000000000 0x3bf502400812007 6 r19_2 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_19_3 : checkCertG chkMode_19 compat_19 0x800000000000 0x1d0002400012003 6 r19_3 = true := by decide
private lemma orbs_ok_19 : checkOrbsG chkMode_19 compat_19 ((1 <<< cands_19.length) - 1) orbs_19 = true := by
  change checkOrbsG chkMode_19 compat_19 0x3ffffffffffffff [(8, 0xe9baa74dd50, r19_0), (19, 0x140550a02a8, r19_1), (45, 0x2b600000000000, r19_2), (47, 0x1d4800000000000, r19_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffffffff &&& (1 <<< 8)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 8) = 0x100 by decide, show ((0x3ffffffffffffff - 0x100) &&& compat_19 8) = 0x3f9ffffdf1fd86f by decide, orb_ok_19_0, Bool.true_and]
  rw [show (0x3ffffffffffffff - (0x3ffffffffffffff &&& 0xe9baa74dd50)) = 0x3fff164558b22af by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fff164558b22af &&& (1 <<< 19)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 19) = 0x80000 by decide, show ((0x3fff164558b22af - 0x80000) &&& compat_19 19) = 0x3dff064558320a7 by decide, orb_ok_19_1, Bool.true_and]
  rw [show (0x3fff164558b22af - (0x3fff164558b22af &&& 0x140550a02a8)) = 0x3fff02400812007 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fff02400812007 &&& (1 <<< 45)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 45) = 0x200000000000 by decide, show ((0x3fff02400812007 - 0x200000000000) &&& compat_19 45) = 0x3bf502400812007 by decide, orb_ok_19_2, Bool.true_and]
  rw [show (0x3fff02400812007 - (0x3fff02400812007 &&& 0x2b600000000000)) = 0x3d4902400812007 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3d4902400812007 &&& (1 <<< 47)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 47) = 0x800000000000 by decide, show ((0x3d4902400812007 - 0x800000000000) &&& compat_19 47) = 0x1d0002400012003 by decide, orb_ok_19_3, Bool.true_and]
  rw [show (0x3d4902400812007 - (0x3d4902400812007 &&& 0x1d4800000000000)) = 0x200102400812007 by decide]
  rfl
private lemma no_targets_19 : noTargetsOrbs orbs_19 = true := by decide

-- ---------- Class 20 (ncands=57, norbs=5, nauts=24) ----------
private def l4_20 : List Nat := [0xf,0x71,0x381,0x492,0x922,0x1114]
private def cands_20 : List Nat := [0xc01,0x1401,0x1801,0x242,0x1042,0x1202,0xa4,0x224,0x424,0xc4,0x244,0x444,0x844,0x884,0x604,0xa04,0xc04,0x218,0x818,0xa8,0x228,0x428,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0xa10,0x10a0,0x620,0x1220,0x1420,0x8c0,0x10c0,0x540,0x640,0xa40,0x1240,0xc40,0x1440,0x1840,0x1880,0xe00,0x1600,0x1a00,0x1c00]
private def compat_20 (i : Nat) : Nat := (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0xddfff7fffefff8 else (if i < 2 then 0xbbfbeffffffff8 else 0x67ffdffffffff8)) else (if i < 5 then (if i < 4 then 0x1fe3ffffdfffbc7 else 0x1f2efffefffffc7) else (if i < 6 then 0x13efdfbffffffc7 else 0x1ffff7ffff7dc3f))) else (if i < 10 then (if i < 8 then 0x1fffcffffef3a3f else (if i < 9 then 0x1fffaffffdeb63f else 0x1ffe7ffff7fc1bf)) else (if i < 12 then (if i < 11 then 0x1fe3ffffdff2177 else 0x1f99ffffbfea0ff) else (if i < 13 then 0x1f577fff7fe41ff else 0x1eff7ffdffe4dbf)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0x19fbefefffe327f else (if i < 16 then 0x15f7fbdfffe0b7f else 0xddfff7fffe06fe)) else (if i < 19 then (if i < 18 then 0x1ffffb8fde9ffff else 0x1ffff95d7f9ffff) else (if i < 20 then 0x1ffff7f9f07ffbf else 0x1fffcf8fd85ff7f))) else (if i < 24 then (if i < 22 then 0x1fffae67b87feff else (if i < 23 then 0x1fff94baf87ffff else 0x1ffe7ff8077fdff)) else (if i < 26 then (if i < 25 then 0x1ffdfff607fffff else 0x1fe3ff8e06dfbf7) else (if i < 27 then 0x1f99fe6605ff7ff else 0x1f577d5c07befff))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then 0x1f2efcba03fffef else (if i < 30 then 0x1eff7d59773dfff else 0x1efef4b8f37ffff)) else (if i < 33 then (if i < 32 then 0x1ffdfe67adfffff else 0x19fbee079cdbfff) else (if i < 34 then 0x15f7f90d5e97fff else 0x13efdc8adadffdf))) else (if i < 38 then (if i < 36 then 0xddffc453dafffe else (if i < 37 then 0xbbfbc22b9ffffd else 0x67ffc187bbfffb)) else (if i < 40 then (if i < 39 then 0x15f7fbdfff97fff else 0x1efe97fbfb7ffbf) else (if i < 41 then 0x19fb8feffcfbe7f else 0x13ef87bffafff5f)))) else (if i < 49 then (if i < 45 then (if i < 43 then 0xbbf86fff9ffefd else (if i < 44 then 0x1e567ffd77fcdff else 0x1e2e77faf7ffdef)) else (if i < 47 then (if i < 46 then 0x1f99fff7afff7ff else 0x1981efef9ffb3f7) else (if i < 48 then 0x15437bdf5ff6bf7 else 0x1322dfbedfffbc7))) else (if i < 53 then (if i < 51 then (if i < 50 then 0xd117f7f3fee7fe else 0xb08befebfff7ed) else (if i < 52 then 0x6067dfe7ffefeb else 0x67e75f9fffdffb)) else (if i < 55 then (if i < 54 then 0x1d3eb4fffe3ffe else 0x1ab8eaffffbfdd) else (if i < 56 then 0x67d99ffff7fdb else 0x1fbc7fffefff8))))))
private def modes_20 : List (List Nat) := [[0,1,2,3,4,5]]
private def badCols_20 : List (List Nat) := [[0x3fffffffff,0xfffc01ffe1fdf,0xf1fbc7e39ae6ef,0x1767dd9e4af6b7b,0x1baafeaa97db1fd,0x1dd36f4d147fff6,0x0]]
private def auts_20 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,8,7,9,5,4,6,11,10,12],[1,0,2,3,4,7,10,5,8,11,6,9,12],[1,0,2,3,8,5,11,7,4,10,9,6,12],[0,4,5,6,1,2,3,7,8,9,10,12,11],[0,4,5,6,8,7,9,2,1,3,12,10,11],[4,0,5,6,1,7,10,2,8,12,3,9,11],[4,0,5,6,8,2,12,7,1,10,9,3,11],[0,8,7,9,1,2,3,5,4,6,11,12,10],[0,8,7,9,4,5,6,2,1,3,12,11,10],[8,0,7,9,1,5,11,2,4,12,3,6,10],[8,0,7,9,4,2,12,5,1,11,6,3,10],[1,4,7,10,0,2,3,5,8,11,6,12,9],[4,1,7,10,0,5,6,2,8,12,3,11,9],[1,4,7,10,8,5,11,2,0,3,12,6,9],[4,1,7,10,8,2,12,5,0,6,11,3,9],[1,8,5,11,0,2,3,7,4,10,9,12,6],[8,1,5,11,0,7,9,2,4,12,3,10,6],[1,8,5,11,4,7,10,2,0,3,12,9,6],[8,1,5,11,4,2,12,7,0,9,10,3,6],[4,8,2,12,0,5,6,7,1,10,9,11,3],[8,4,2,12,0,7,9,5,1,11,6,10,3],[4,8,2,12,1,7,10,5,0,6,11,9,3],[8,4,2,12,1,5,11,7,0,9,10,6,3]]
private def chkMode_20 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x7 0x38 0x1ffc0 0x3ffffe0000 0x4000060000 0x780007801c0 0xff8001f801e18 0x10188060882240 0x200081000000 0xe1c3470212c4a8 0x166651984214903 0x1ba886a2805b005 0x1dd16b450400036 badCols_20 m U b0 b1 b2
private def c20_0 : Cert := .s 0 0x21d80501009 0x14072400545184 0x5001280080418f [(6,.s 0 0x90020480501009 0x104227e00561040 0x4204200864049 [(1,.s 0 0x30030500d05000 0x22c80541048 0x2001008082004a [(33,.c 0 0x10000200004008 0x200280401040 0x20008080004a)]),(2,.s 0 0x198010000c 0x4204200561044 0x4204200864048 [(34,.c 0 0x20010c80001000 0x4040004104c 0x2001000080404c),(53,.c 0 0x20001080900004 0x4000054104c 0x24000000860048)]),(32,.c 0 0x10020100401009 0x80226000441040 0x80204000800049),(42,.s 0 0x30002400905001 0x40c80141048 0x20000880820049 [(33,.c 0 0x10000200004009 0x200280001040 0x200080800049)])]),(17,.s 0 0x1e0002800000009 0x53000c05184 0x401080082418f [(31,.s 0 0x90020080401009 0x100032000c05184 0x401000082418f [(42,.c 0 0x9000208000008d 0x20002000805084 0x20000000824009),(54,.c 0 0x208000008d 0x2000421184 0x40000000820109)]),(52,.c 0 0x60020800004089 0x71000c01180 0x401080082010b)]),(33,.s 0 0x10000280000009 0x51200c05184 0x4401000080418f [(56,.s 0 0x100000200000008 0x10200401180 0x10000804188 [(31,.s 0 0x280000008 0x28200401100 0x28000c05008 [(7,.c 0 0x80000088 0x200001080 0x200800008),(40,.c 0 0x280000008 0x100000200001000 0x100000000800008)])])]),(45,.s 0 0x1e0020c00501009 0x10072400545184 0x1001280080408f [(32,.c 0 0x190022000401009 0x60000c41186 0x10080008f),(36,.s 0 0xa0020000101009 0x10031000101184 0x1001000080418d [(18,.c 0 0xa0020000101009 0x30000945184 0x1100080408d)])]),(55,.s 0 0x80000880501009 0x4011000545180 0x1080084418b [(32,.s 0 0x80000100000009 0x80000000441180 0x84018b [(50,.c 0 0x80000000401009 0x4000000c41180 0x100800189)])]),(56,.c 0 0x20580501008 0x100030400541180 0x10000844188)]
private def c20_1 : Cert := .s 0 0x20020b20181008 0x1000600001411c7 0x1000000300840cf [(17,.s 0 0x1e0020020081008 0x60000021147 0x300a404f [(7,.s 0 0x830080009 0x10240090001084 0x102000800a008f [(39,.s 0 0x40000830000089 0x80200090001084 0x8020088002000f [(56,.c 0 0x100000010000088 0x10001080 0x20008)])]),(31,.s 0 0x900200a0080008 0x100060000021047 0x1000000300a404f [(8,.c 0 0x1000002008000d 0x28090001104 0x280800a100b),(39,.s 0 0x80000090000009 0x40010030005000 0x4001002002400b [(2,.c 0 0x8000000c 0x10001004 0x10020008),(56,.c 0 0x80001008 0x100000010001000 0x10020008)])]),(35,.s 0 0x10000800005008 0x80200010081144 0x802008000a004e [(39,.c 0 0xc000080000400c 0x80010010001104 0x1080002100a)]),(40,.c 0 0x180010030000000 0x1008104d 0x100200a004f)]),(31,.s 0 0x900200a0181008 0x1000600001411c7 0x1000000300840cf [(33,.s 0 0x10000280080009 0x1000002000010c6 0x1000000100840cf [(8,.c 0 0x20008000d 0x28090001104 0x4002808008100b),(39,.s 0 0x8000008d 0x8200001084 0x8210004009 [(1,.c 0 0x280000008 0x210001000 0x1000000a),(56,.c 0 0x280000008 0x100000200001000 0x100000010000008)])]),(40,.c 0 0x900100a0001000 0x1000000000c104f 0x10001003008004f),(54,.s 0 0x100000a0181008 0x101011c5 0x400000200800cd [(18,.c 0 0x40000000181009 0x801411c4 0x900800cd)])]),(38,.s 0 0x10020920105008 0x100060000181147 0x10000083008004f [(7,.c 0 0x10000830000089 0x100040010081086 0x14000090008000f),(40,.c 0 0x10010020001000 0x10000080008104f 0x1001008004f),(54,.c 0 0x82018000d 0x4010101144 0x40004010080149)]),(40,.c 0 0x80010220001000 0x1000008000c104f 0x10001003008004f),(54,.s 0 0x4000002018008d 0x2001411c4 0x2100c0149 [(35,.c 0 0x80018008c 0x101011c4 0x40000010080148)]),(55,.s 0 0x820181009 0x101411c2 0x1000c40cb [(39,.c 0 0x80000800101009 0x30141182 0x92004408b),(42,.c 0 0x820181009 0x400101410c0 0x1100840c9)])]
private def c20_2 : Cert := .s 0 0x20200481009 0x1040610854010c4 0x1000c50840cd [(1,.s 0 0x240084008 0x2002854010c0 0x2000850800ca [(8,.s 0 0x20200481008 0x220085401100 0x20008508000a [(30,.s 0 0x240000008 0x280001100 0x8000100a [(24,.c 0 0x201000008 0x41001100 0x4000100a),(26,.c 0 0x40001008 0x204001100 0x20000010a)])]),(39,.s 0 0x280000008 0x10201005080 0x1000100408a [(26,.c 0 0x200001008 0x10004005080 0x1000000408a)]),(41,.s 0 0x10000240084008 0x285001040 0x8508004a [(44,.s 0 0x200084008 0x220285001000 0x22008508000a [(6,.c 0 0x20200000008 0x20000001040 0x4a)])])]),(8,.s 0 0x20200481009 0x10220085401104 0x103000c508000d [(36,.c 0 0x20108000d 0x10001001001104 0x10100000080109),(39,.s 0 0x200001009 0x85001104 0x4400008500000d [(56,.c 0 0x200001008 0x208081001100 0x208085000008)])]),(40,.s 0 0x200481009 0x104201085401044 0x2000c508004d [(39,.s 0 0x200001009 0x104011001001004 0x1000500000d [(31,.c 0 0x20000000d 0x104008080001004 0x8080001009)])]),(54,.c 0 0x240080009 0x2002854010c4 0x402000850800cd)]
private def c20_3 : Cert := .s 0 0x10020c40505008 0x604015011c6 0x41008010200ce [(19,.s 0 0x80020c00080008 0x90070401005184 0x100100010a418e [(45,.s 0 0x20c00080008 0x10170400005180 0x101100000a418a [(2,.s 0 0x80008008c 0x144000021184 0x401044000a0108 [(14,.c 0 0x80008000c 0x1004 0x84008),(40,.c 0 0x80008000c 0x200000001004 0x200000080008)]),(54,.c 0 0x10000800000088 0x40000000081180 0x401008000a1008)]),(54,.c 0 0x1000080100008c 0x40000001081184 0x400008000a1008)]),(39,.c 0 0xc0000c0010008c 0x10001105184 0x401080102410a),(40,.c 0 0x80000c4100000c 0x80204001401044 0x420480002004a),(54,.s 0 0x4000080010008c 0x40015011c4 0x104801020148 [(30,.s 0 0x84010008c 0x2040011010c4 0x204801020048 [(8,.c 0 0x84100000c 0x1121104 0x40000800121008)])])]
private def c20_4 : Cert := .s 0 0x10022460585009 0x2604855411c4 0x42000850a00cf [(21,.s 0 0x1000206100408d 0x40042012610c6 0x410421086004b [(34,.s 0 0x42100008c 0x40040012410c6 0x410402084404a [(0,.c 0 0x10000420205008 0x40004010410c1 0x100001a000c9),(53,.c 0 0x10000420201008 0x42004010410c4 0x200001a000ce),(56,.c 0 0x421000088 0x20c0012410c0 0x30c020844048)]),(53,.s 0 0x2000006100008c 0x40000012610c6 0x410003086004a [(37,.c 0 0x22001000088 0x42200012210c0 0x420000082004a),(52,.c 0 0x30000011800080 0x112410c8 0x2400000086004a)]),(54,.c 0 0x1000206100008d 0x20c2012610c4 0x30c210860049),(55,.s 0 0x71004089 0x40000112610c2 0x410000086004b [(39,.c 0 0x31804081 0x8011241088 0x400800086000b)]),(56,.c 0 0x20061004088 0x22c2012610c0 0x30c210860048)]),(23,c20_0),(28,c20_1),(32,.s 0 0x190022020481008 0x600014411c7 0x1001210800cf [(30,.s 0 0x20040001009 0x1000600010411c6 0x1000001010000cf [(50,.c 0 0x20040001009 0x40200010411c4 0x1010001cd)]),(39,.s 0 0x8000010100000d 0x80002021041184 0x400202004018b [(56,.c 0 0x100000021000088 0x1041180 0x120001008)])]),(33,c20_2),(35,c20_3),(36,.s 0 0x10020020185009 0x80220001141144 0x8020100108004d [(7,.c 0 0x1000002108008d 0x209001041084 0x3080000e0009),(17,.s 0 0x9000002108400d 0x80001001001144 0x1000000a0149 [(40,.c 0 0x8000002108000d 0x80209001001044 0x2080000a0049),(53,.c 0 0x30000021080004 0x100100114c 0x201000000a0148)]),(40,.c 0 0x8000002108000d 0x8020d001041044 0x20c0000c0049)]),(40,.s 0 0x2460481009 0x20c485441040 0x420c0850a004b [(2,.s 0 0x46108000c 0x20c001461044 0x420c0240e0048 [(31,.s 0 0xa008000c 0x4004000461044 0x40044600e0048 [(39,.c 0 0xa000000c 0x4010000041004 0x10420021008)])]),(55,.s 0 0x60481009 0x84200085441040 0x802000850a004b [(39,.s 0 0x80000081000009 0x10021041000 0x401002006000b [(26,.c 0 0x80000000001009 0x10024041000 0x1002006000b)])]),(56,.s 0 0x100000420481008 0x20c485441040 0x20c0a50a0048 [(30,.s 0 0x40001008 0x100204085001040 0x204085020048 [(18,.c 0 0x100000000001008 0x200085041040 0x2000c5000048)])])]),(54,.s 0 0x10002060581009 0x2000855411c4 0x402000850800cd [(17,.s 0 0x40000020481009 0x20854011c4 0x1000850a00cd [(30,.c 0 0x40001009 0x2000850011c4 0x2000850200cd)])]),(55,.s 0 0x60585009 0x80240085541140 0x842000850a004b [(7,.s 0 0x61080089 0x80240085401080 0x842000840a000b [(18,.s 0 0x80000081080089 0x4040001441082 0x41000400c000b [(26,.c 0 0x80000040080009 0x80040000441082 0x40c008b)])])]),(56,.s 0 0x20460585008 0x22c485541140 0x30c0850a0048 [(7,.s 0 0x100000420481008 0x200485441080 0x2000a50a0088 [(30,.s 0 0x41000088 0x204001061080 0x204004060008 [(31,.c 0 0x80000088 0x4000061080 0x4040060008)])])])]
private def c20_5 : Cert := .s 0 0x10412160505000 0x200095501160 0x610187800062 [(7,.s 0 0x4009950000a0 0x202231641080 0x602326060002 [(19,.s 0 0x10400195000080 0x28110c10a0 0x4000060a1022 [(33,.c 0 0x400211080080 0x2000950010a0 0x600084080022),(45,.s 0 0x200028100800a0 0x106010041080 0x201040020e0002 [(32,.c 0 0x800a0 0x100001080 0x100080002)])]),(23,.c 0 0x20002b800000a0 0x6000661080 0x20004300860002),(30,.s 0 0x20400145000080 0x8812410a0 0x400186221022 [(33,.c 0 0x2810000a0 0x45201080 0x240001002)]),(52,.c 0 0x20000a910000a0 0x4011661082 0x20004306060002)]),(17,.s 0 0x20012071804000 0x895601060 0x20010884820062 [(8,.s 0 0x400820481020 0x10202095401100 0x106000850a0002 [(23,.c 0 0x20000880c01020 0x2000401100 0x20000000820002),(30,.c 0 0x20000844001000 0x81001120 0x885020022)]),(19,.s 0 0x20402010084000 0x202095001020 0x6000850a0022 [(35,.c 0 0x811080020 0x110011005000 0x1100000a4002)]),(44,.c 0 0x402020405000 0x200885601060 0x600081020062)]),(18,.s 0 0x20010180501020 0x3541142 0x20110153804042 [(19,.s 0 0x20400100085000 0x200085041120 0x600087080022 [(28,.c 0 0x20010180001020 0xc1102 0x20010110084002)]),(21,.c 0 0x20400053004000 0x200013241060 0x600000840062),(26,.c 0 0x20010040505000 0x4541160 0x10004000062)]),(19,.s 0 0x20400b00081000 0x202095001120 0x600087080022 [(14,.s 0 0x10002a13004000 0x200013081020 0x200a00080022 [(26,.c 0 0x10002200084000 0x204001020 0x4080022),(31,.c 0 0x10002202084000 0x292001020 0x80081022)]),(38,.s 0 0x400880081020 0x206015001100 0x604007080002 [(32,.c 0 0x10000100081000 0x202011001120 0x200001080022)])]),(21,.s 0 0x10402262004000 0x200203201060 0x600001800062 [(28,.c 0 0x20000230000020 0x4010201042 0x20004200004042)]),(33,.s 0 0x240405000 0x200095401160 0x200285800062 [(39,.c 0 0x284000020 0x10211005100 0x10015804102),(44,.s 0 0x400284000020 0x201401140 0x400005000142 [(14,.c 0 0x201004000 0x200085401060 0x200284000062),(45,.c 0 0x200401020 0x200000401140 0x200200000042)])]),(35,.s 0 0x400800501020 0x20c011501140 0x60c003800042 [(14,.c 0 0x10000840105000 0x200011501060 0x200803800062),(30,.c 0 0x410040101000 0x801101160 0x410003000162)])]
private def c20_6 : Cert := .s 0 0x10002860105001 0x104241081101060 0x200895800061 [(2,.s 0 0x821100024 0x4641001041044 0x4600050944040 [(8,.s 0 0x400820101020 0x200081141104 0x4601095000004 [(23,.c 0 0x20000880900024 0x1000141104 0x24401000801000),(30,.c 0 0x20000880101020 0x5141104 0x20400045000004)]),(26,.c 0 0x24100024 0x40000141044 0x44044040),(31,.c 0 0x4000a0100024 0x4040000141044 0x4400070844040)]),(8,.s 0 0x20000820901021 0x1020a085141100 0x302090d5800001 [(46,.s 0 0x4008a0101020 0x100002001941101 0x100401071800001 [(52,.c 0 0x880901021 0x4001141100 0x5011800001)]),(56,.c 0 0x24101020 0x20c081141100 0x30c0d5800000)]),(18,.c 0 0x120001000101001 0x4040085141060 0x201000d5804061),(46,.c 0 0x104000a0101000 0x100003801101061 0x500071800061)]
private def c20_7 : Cert := .s 0 0x200020200800a5 0x462004611c4 0x200042040e0141 [(14,.s 0 0x20481021 0xc204461040 0x10c2400e4041 [(2,.s 0 0x24000024 0x40200461044 0x244064040 [(19,.s 0 0x80024 0x40000045004 0x40c4000 [(17,.c 0 0x4000024 0x85004 0x40a4000),(33,.c 0 0x200000024 0x85004 0x204084000)])]),(37,.c 0 0x2000084001 0x4001060 0x1000040a0061),(52,.s 0 0x481021 0x4204461040 0x42000e4041 [(42,.s 0 0x81021 0x44204061000 0x442000e4001 [(6,.c 0 0x4000020 0x40000001040 0x4004040)])])]),(30,.s 0 0x40000a4 0x442000611c4 0x4244060140 [(0,.s 0 0x1021 0x4204061140 0x4240060141 [(7,.s 0 0xa1 0x4021080 0x40021001 [(18,.c 0 0xa1 0x40041080 0x44001001),(33,.c 0 0x200000021 0x240001080 0x44000081)])]),(56,.s 0 0x10000001020 0x4204061140 0x14240060140 [(7,.c 0 0x40000a0 0x4200061080 0x4244060000)])]),(39,.s 0 0x10020001020 0x100002000041185 0x100010004000085 [(17,.s 0 0x20001021 0x12004001184 0x12000020185 [(56,.c 0 0x100200000a0 0x8000021180 0x18004021000)]),(33,.s 0 0x200000021 0x10200001184 0x10004000185 [(56,.c 0 0x200001020 0x100010000001180 0x10204000180)])]),(56,.s 0 0x20481020 0x100004200461140 0x42040e0140 [(7,.c 0 0x200800a0 0x104200461080 0x1042040e0000)])]
private def c20_8 : Cert := .s 0 0x200008810800a5 0x452016611c4 0x201042508e4141 [(1,c20_5),(20,c20_6),(25,.s 0 0x20000882080025 0x10053062605184 0x34112060084181 [(6,.s 0 0x20000882000025 0x4245002641044 0x24204040044041 [(29,.c 0 0x100a2000024 0x120041002601045 0x120110020004041),(37,.c 0 0x2082000021 0x4246000201040 0x4204002004041),(56,.c 0 0x10082000020 0x204002641040 0x314040044040)]),(18,.s 0 0x20000082080025 0x151002645184 0x241100000c4181 [(30,.s 0 0x20000082000025 0x50002241184 0x20010040044181 [(56,.s 0 0x10082000020 0x200002241080 0x210040044080 [(8,.c 0 0x2001020 0x41100 0x42000000)])]),(56,.c 0 0x80681020 0x100110000445180 0x1100022c4180)]),(56,.s 0 0xa0481020 0x100110040405180 0x110062084180 [(21,.c 0 0x220000a0 0x100000000201080 0x100100042004000)])]),(26,c20_7),(29,.s 0 0x4100b10000a0 0x1000410116210c5 0x100510120024045 [(8,.s 0 0x20400120401020 0x100000011401105 0x124500101020005 [(31,.c 0 0x4000a0401020 0x100000010401105 0x104400020020005),(36,.c 0 0x20000021000025 0x5001001104 0x20104000020101)]),(50,.s 0 0x100a10000a4 0x80016210c5 0x18120024041 [(53,.c 0 0x210000a4 0x816010c4 0x4000080020040)]),(53,.c 0 0xa10000a4 0x200410116010c4 0x20100030020040)]),(32,.s 0 0x110002001880085 0x400014411e4 0x1001008c0161 [(28,.s 0 0x100800a1 0x440100411c0 0x41000c0141 [(2,.c 0 0x100080084 0x400000411e4 0x100c0160),(56,.c 0 0x100000010080080 0x100411e0 0x1000c0160)]),(30,.c 0 0x100001020 0x1000400010411c5 0x1000001410000c5),(39,.c 0 0x100001020 0x100002001841185 0x104000101800085)]),(37,.s 0 0x200020808800a1 0x460012011c0 0x241040018a0141 [(14,.c 0 0x2001884001 0x200081201060 0x43000808a0061),(40,.c 0 0x2080880021 0x20e001001040 0x420c0018a0041)]),(40,.s 0 0x881880025 0x20d201461044 0x420c2108e0041 [(30,.s 0 0x881000025 0x4204201061044 0x4204240060041 [(56,.c 0 0x10081000020 0x204201061040 0x214240060040)]),(56,.s 0 0x10091800020 0x20c211461040 0x31c200860040 [(19,.s 0 0x80081020 0x100204200061000 0x2042100e0000 [(24,.s 0 0x1080020 0x10001041000 0x1100000e0000 [(33,.c 0 0x200080020 0x100000201001000 0x100000001080000),(38,.c 0 0x1080020 0x100010001001000 0x10000081000)])])])]),(50,.s 0 0x200008810800a5 0x40042016610c4 0x240042408e4041 [(8,.s 0 0x20000881880025 0x4201441104 0x240042008e0101 [(30,.c 0 0x20000881000025 0x201061104 0x20000240060101)])]),(56,.s 0 0x4000910800a0 0x20c2116610c0 0x70c2408e4040 [(8,.s 0 0x400080481020 0x20c210461100 0x70c2408e0000 [(24,.s 0 0x1080020 0x104201461100 0x5042400e0100 [(39,.s 0 0x200001020 0x100000001041100 0x100000201020000 [(38,.c 0 0x1020 0x100000001001100 0x100000001000000)])])])])]
private def c20_9 : Cert := .s 0 0xb0002061884005 0x800418816010d4 0x200008808a00d3 [(8,.s 0 0x10022060c81001 0x220085401114 0x2000858a0007 [(35,.s 0 0xc0020000c81000 0x20801401114 0x18a0106 [(30,.c 0 0x80000841000004 0xc0020001001114 0x40020800021002)]),(36,.c 0 0xb0000021880005 0x80001001021114 0x204000008a0111),(39,.s 0 0x2020801001 0x80200085001114 0x80200085820007 [(54,.s 0 0x40000020801001 0x85001114 0x85820005 [(37,.c 0 0x2000001000 0x40000000001110 0x40000000020000)]),(56,.c 0 0x100000020801000 0x85001110 0xa5820000)]),(46,.s 0 0x22060c81001 0x80020081401114 0x800000818a0007 [(56,.c 0 0x4200a1080000 0x20001421110 0x4000608a0110)])]),(26,.s 0 0x30002060485001 0x44010d4 0x200000040a00c7 [(39,.s 0 0x2024004084 0xa000001094 0x8004021002 [(0,.s 0 0x2020004081 0xa000021090 0x8004021001 [(40,.c 0 0x1001 0x8004001010 0x8004020001)]),(40,.c 0 0x180002004000004 0x10020001014 0x10024020012)]),(55,.s 0 0x60485001 0x80000004401050 0x800000040a0043 [(7,.c 0 0x64000080 0x40000481091 0x40a0013)]),(56,.s 0 0x64405000 0x100000000481050 0x1000000040a0040 [(7,.c 0 0x64000080 0x481090 0x44a1000)])]),(40,.s 0 0x800118a1800004 0x80000001481055 0x100208a0053 [(30,.s 0 0x40001001 0x80200881001054 0x80200081020047 [(56,.c 0 0x10040001000 0x200081001050 0x210081020040)]),(37,.c 0 0x2000881001 0x208081001050 0x2080818a0043),(56,.c 0 0x100000020c81000 0x208081401050 0x2080a18a0040)]),(46,.s 0 0x80022061880001 0x800618816010d0 0x8808a00d3 [(2,.c 0 0x4018a1080084 0x16210d4 0x4000608a0050),(56,.s 0 0x100020020c81000 0x200816010d0 0xa18a00c0 [(30,.c 0 0x420040001000 0x200812010d0 0x4000810200c0)])]),(54,.s 0 0x10002060c81001 0x2008816010d4 0x2000818a00c5 [(39,.s 0 0x2821800085 0x40000001201094 0x40000000821001 [(31,.c 0 0x2020800085 0x8080001094 0x8080821001)])]),(56,.s 0 0x20060c85000 0x2200816010d0 0x2000818a00c0 [(39,.s 0 0x100000020801000 0x1205090 0x21824080 [(31,.c 0 0x20804080 0x8080001090 0x8080821000)])])]
private def c20_10 : Cert := .s 0 0x20023040c81001 0x90220095401104 0xb02000858a0007 [(29,.s 0 0x1e0400021000004 0x1101011401104 0x5500030020102 [(0,.s 0 0x40020020401001 0x80020095401100 0x84100085020001 [(36,.c 0 0x80020021000001 0x81021001001100 0x1100000020101),(48,.c 0 0x20401001 0x208085401100 0x208085020001)]),(26,.s 0 0x40020024401000 0x100020000421106 0x101000004020006 [(55,.c 0 0x24401000 0x80000000401100 0x80000004020002)]),(31,.c 0 0x800200a0401000 0x100020010421106 0x145400020020006)]),(35,.s 0 0xc0020800401000 0x20011c01106 0x4100801820006 [(19,.s 0 0x420800081000 0x90220011001104 0x906000010a0006 [(54,.c 0 0x801080004 0x40000011001104 0x401000000a1000)]),(30,.c 0 0x20840001000 0x80220001001104 0x80200801020006),(48,.c 0 0x801800004 0x1000001401104 0x1000000820102)]),(39,.s 0 0x140001000801001 0x80202095001104 0x84200085820007 [(48,.s 0 0x120003000801001 0x208085001100 0x20208085820003 [(2,.s 0 0x20001081800004 0x1021104 0x21000000821000 [(26,.c 0 0x4000004 0x8000001104 0x8004021000)])])]),(44,.s 0 0x120021000481001 0x80222085401104 0xa03000850a0005 [(1,.c 0 0x80420080481000 0x222005401100 0x6000050a0002)]),(56,.s 0 0x100020000c81000 0x220095401100 0x2000858a0000 [(30,.s 0 0x420044001000 0x220081001100 0x600085020000 [(48,.s 0 0x44001000 0x100000001001100 0x100000005020000 [(31,.c 0 0x40001000 0x1000080001100 0x1000080020000),(45,.c 0 0x100000000001000 0x200040001100 0x200040020000)])])])]
private def c20_11 : Cert := .s 0 0x400801080084 0x2480014210c4 0x7080508a4040 [(1,.s 0 0x80020801080000 0x80130051c05080 0x1100508a4082 [(6,.s 0 0x80030041804000 0x81020801401040 0x1010800820042 [(28,.c 0 0x10410010004000 0x810001040 0x410800020042),(44,.c 0 0x80020801004000 0x80620001401040 0x600800020042)]),(48,.s 0 0x1000800880000 0x1010001405080 0x100018a4082 [(30,.c 0 0x10041004080 0x1000801001080 0x1010800020002)])]),(40,.s 0 0x80010801800004 0x81000001481044 0x51100008a0040 [(28,.c 0 0x80000800080004 0x80208000021044 0x2080100a0040),(30,.c 0 0x80010041000004 0x81000801001044 0x1010800020040)]),(50,.c 0 0x10000041884084 0x88014010c4 0x40088008a0040),(52,.s 0 0x40000011884080 0x10408114010c0 0x10008008a0040 [(41,.c 0 0x20801080000 0x20001021040 0x108a4040)])]
private def c20_12 : Cert := .s 0 0x11002070884001 0x12410956010c4 0x42000858a00c7 [(4,c20_9),(8,c20_10),(35,c20_11),(39,.s 0 0x1a0012020800084 0x20b085201084 0x2180a5820002 [(0,.s 0 0x2031804081 0x209095201080 0x4208084820001 [(40,.s 0 0x81002020800001 0x81209085001000 0x4208085820001 [(28,.c 0 0x80000090000001 0x10030001000 0x10020020001)]),(46,.c 0 0x2031800081 0x80001091201080 0x80000080820001)]),(14,.s 0 0x1002030804000 0x81001095201004 0x84000085820006 [(56,.c 0 0x1000034804000 0x1208091201000 0x208085820000)]),(28,.c 0 0x1e0010020000084 0x90201084 0x100a0221002)]),(40,.s 0 0x1002070880001 0x81201095401044 0x842000858a0047 [(56,.s 0 0x101000030880000 0x1200095401040 0x2000a58a0040 [(30,.c 0 0x1010040000000 0x1200085001040 0x210085020040)])]),(41,.s 0 0x30002071884001 0x100001011221046 0x1244000048a0047 [(31,.s 0 0x100200a0881000 0x100022010001047 0x1041000208a0047 [(14,.c 0 0x100200a0081000 0x100022010021047 0x1000000608a4047),(30,.c 0 0x20020040001001 0x100020080001044 0x80020047)]),(44,.c 0 0x20022020085001 0x100021005201046 0x1201000010a0047)]),(44,.s 0 0x80002021084005 0x802410856010c4 0x3000840a00c1 [(1,.c 0 0x402021084080 0x802000856010c0 0x806000840a0042),(56,.c 0 0x400021084080 0x2000856010c0 0x7000840a0040)]),(46,.s 0 0x800000a1080084 0x1000410016210c7 0x1000000708a0043 [(37,.c 0 0x81880081 0x4020012010c0 0x4020008a0043)])]
private def c20_13 : Cert := .s 0 0x90002680080001 0x153600045190 0x5101060c4191 [(24,.s 0 0x10022001084081 0x165201041190 0x1047000c0111 [(40,.c 0 0x80002601080001 0x5001041010 0x50040000c0011),(55,.c 0 0x80000001080081 0x41001041190 0x441100085001)]),(28,.s 0 0x10000090080081 0x44210041180 0x404043000c4101 [(40,.c 0 0x80000080081001 0x204200041000 0x204210080001)]),(41,.s 0 0x10022000084001 0x125200041110 0x1043060c0111 [(31,.c 0 0x10002202084001 0x20282041110 0x420080081001)]),(48,.s 0 0x11000180080001 0x1053000045180 0x120040c4181 [(33,.s 0 0x1000200080001 0x11201084001080 0x10200084084081 [(8,.c 0 0x10000080081001 0x200200001100 0x201204080001)])]),(54,.s 0 0x10002080080081 0x106200041190 0x1042060c0111 [(45,.c 0 0x40002000080081 0x106200041190 0x1042020c0111)])]
private def c20_14 : Cert := .s 0 0x80422600081000 0x10220085041190 0x10600087080082 [(14,.s 0 0x10022400085000 0x80224c85041010 0x80204087080002 [(28,.c 0 0x20880081000 0x24200041002 0x4210084002),(33,.s 0 0x10000200084000 0x220285001000 0x220085080002 [(4,.s 0 0x20200081000 0x20001005010 0x1084002 [(26,.c 0 0x204001000 0x85010 0x4084002),(31,.c 0 0x280001000 0x85010 0x200084002)])])]),(28,.s 0 0x30420180081000 0x30810041180 0x20410010080182 [(33,.c 0 0x20200081000 0x220090001180 0x200080080082)]),(32,.c 0 0x10022101000080 0x200010c1192 0x1100100081002),(35,.s 0 0x420c00081000 0x10030401001190 0x10410003080082 [(44,.s 0 0x420c00081000 0x80224401001100 0x80604003080002 [(7,.c 0 0x400401080080 0x100801001080 0x500802080002)]),(48,.c 0 0x1000800080000 0x11010001001180 0x10010001080182)]),(38,.s 0 0x10422400081000 0x220485001190 0x600087080082 [(40,.s 0 0x2400081000 0x204485001010 0x204087080002 [(48,.c 0 0x1002000080000 0x1204085001000 0x204085080002)]),(48,.c 0 0x10000085000080 0x2001081182 0x1000004081002)]),(48,.s 0 0x20000200081000 0x10202085041180 0x10200085080082 [(40,.s 0 0x1002200080000 0x1200085001000 0x200085080002 [(18,.s 0 0x10000080081000 0x10001041000 0x10001080002 [(26,.c 0 0x4001000 0x10000000c1000 0x1000004080002),(45,.c 0 0x10000001000 0x10000000c1000 0x1010000080002)])])])]
private def c20_15 : Cert := .s 0 0x420f00081000 0x10220485041194 0x15700095080084 [(0,c20_13),(1,c20_14),(14,.s 0 0x80022600081000 0x10220885041014 0x10300095084004 [(25,.s 0 0x21880081000 0x114020002041014 0x110100002084004 [(37,.c 0 0x2002084000 0x44082001010 0x4104080080010),(42,.c 0 0x10000082080004 0x40802041014 0x140000085000)]),(36,.c 0 0x10000001084004 0x5201041014 0x11042000c0010),(48,.s 0 0x1002a00080000 0x11040085001004 0x10000085084004 [(18,.c 0 0x10000000085000 0x200085041004 0x1200085080004),(56,.c 0 0x200084000 0x204285001000 0x1204085080000)]),(56,.c 0 0x20600081000 0x224085041010 0x304095084000)]),(25,.s 0 0xb0020080081000 0x100133800041190 0x201100020c0190 [(2,.s 0 0x20001882080004 0x150002041194 0x601100000c0190 [(41,.c 0 0x20001882080004 0x20002041114 0x20120000081000)]),(42,.c 0 0x20002880080080 0x146000041090 0x201040020c0010),(54,.s 0 0x40000000081000 0x102880041190 0x100882080090 [(52,.c 0 0x10000880000080 0x400000000c1190 0x40000802081000)])]),(36,.s 0 0x30000001080084 0x105201041194 0x215042000c0110 [(40,.s 0 0x80001001080004 0x80204201041004 0x12042000c0000 [(4,.c 0 0x200081000 0x10010001041014 0x10011001080004)])]),(37,.s 0 0x60420100081000 0x222085001180 0x1700085080080 [(4,.s 0 0x20022000081000 0x220085001190 0x60600185080080 [(40,.c 0 0x2000081000 0x204081001010 0x204085080000)]),(40,.c 0 0x2001080000 0x204085001000 0x5204084080000)]),(38,.s 0 0x100420c00081000 0x10220495001194 0x10700185080084 [(40,.s 0 0x100000c00081000 0x4204495001010 0x1204085080000 [(2,.s 0 0x881080004 0x110001001014 0x1110410080010 [(26,.c 0 0x10400000004 0x1000000081014 0x1010004080010)])]),(48,.s 0 0x101000800080000 0x11040001001184 0x10000105080184 [(31,.c 0 0x110000000080084 0x80001184 0x1000080081000)]),(54,.c 0 0x10000885000084 0x40000011081194 0x40100804081000)]),(40,.s 0 0xe00081000 0x84200485041014 0x81200095080004 [(56,.s 0 0x100000400081000 0x200485041010 0x1200095080000 [(33,.s 0 0x100000200080000 0x200285001000 0x1200095080000 [(4,.s 0 0x200081000 0x100000001001010 0x100000005080000 [(31,.c 0 0x280001000 0x100000000081010 0x100000200080000),(45,.c 0 0x100000000081000 0x200200001010 0x200200080000)])])])]),(42,.s 0 0x20400981080084 0x140201041094 0x215006100c0010 [(26,.c 0 0xa0000600080084 0x1040000041094 0x210000040c0010)])]
private def c20_16 : Cert := .s 0 0x22620201000 0x1040204010410d7 0x100100051a040c7 [(25,.s 0 0x10022062005001 0x2200002410d0 0x442000020400c3 [(2,.s 0 0x60000022004004 0x40000022410d4 0x241000400400d0 [(41,.c 0 0x20000062004004 0x4002241054 0x24104000040050)]),(55,.s 0 0x80000060004001 0x840000002410d0 0x40000020400d3 [(44,.c 0 0x80000020004001 0x802000002410c0 0x2000020400c3)]),(56,.s 0 0x100000022000000 0x4002241050 0x104060044050 [(7,.c 0 0x100000000201000 0x200060041090 0x200062200080)])]),(38,.s 0 0x10022460805000 0x1000204012010d7 0x1454000018000c7 [(28,.c 0 0x10020020205000 0x1000200100010c7 0x1404000002000c7),(44,.s 0 0x100422420000000 0x204012010c7 0x5000210040c7 [(54,.c 0 0x2021000085 0x2000012010c4 0x40200000000041)])]),(48,.s 0 0x30002061004085 0x2082012410c4 0x20208200840043 [(56,.c 0 0x61804080 0x2082012410c0 0x1208200840040)]),(53,.s 0 0x10022460801000 0x2204012010d4 0x42000018000c6 [(18,.c 0 0x20020440201000 0x40204010410d6 0x100011a000c6),(28,.c 0 0x30000020000084 0x102010c4 0x20000010000042)]),(54,.s 0 0x40000021000085 0x2012410d4 0x100250840051 [(37,.c 0 0x2000001001 0x2000012010d0 0x402000018000c1)]),(55,.s 0 0x80000061804001 0x800000012410c2 0x41000108400c3 [(4,.c 0 0x80000061004001 0x800000012410d0 0x8400d3)])]
private def c20_17 : Cert := .s 0 0xb0430580501000 0x100020c00541057 0x160410100804047 [(33,.s 0 0x10010200804000 0x100041200401047 0x145410000800047 [(4,.s 0 0x21280401000 0x100020000401057 0x140000200804047 [(40,.s 0 0x200c01001 0x200080401054 0x201080800047 [(56,.c 0 0x100000200001000 0x1050 0x200800040)]),(42,.c 0 0x80000005 0x40200001054 0x200804051)]),(31,.s 0 0x10410280000000 0x100040200401047 0x100410000804047 [(50,.c 0 0x10000080000005 0x4000200401044 0x4000200804041)])]),(36,.s 0 0x30000000904005 0x5000141054 0x21404000840051 [(40,.s 0 0x10010000000004 0x1001000001055 0x1010000800051 [(18,.c 0 0x1000801001 0x80200000041054 0x81200000800045)])]),(37,.s 0 0x20432100104000 0x1060000101051 0x61410100800053 [(31,.s 0 0x20022000104001 0x64080101050 0x20004080800053 [(40,.c 0 0x1002000800001 0x1004080001050 0x4004080800053)])]),(42,.c 0 0x30000500905001 0x80200c80141054 0xa1600080800045),(48,.s 0 0x30010180d01000 0x100000800541047 0x121010000800047 [(14,.s 0 0x1000880100001 0x1004000441042 0x4000944043 [(2,.c 0 0x880100004 0x1000000541044 0x1000000844040),(56,.c 0 0x1000080100000 0x1204000441040 0x204000944040)])])]
private def c20_18 : Cert := .s 0 0xb0020f80501000 0x100020400d41197 0x165400b00800087 [(6,c20_17),(14,.s 0 0x10022400d05001 0x80220c80541014 0x84201080800007 [(33,.s 0 0x10000200804001 0x1041280401010 0x5000080800013 [(2,.c 0 0x1280000004 0x5040000401014 0x5000200804010),(56,.c 0 0x100000200401000 0x1000080401010 0x1000280804000)]),(48,.s 0 0x10002800104005 0x24d000541004 0x20c800840003 [(31,.s 0 0x10002080100005 0x4e000441004 0xc000944001 [(1,.c 0 0x10002000505000 0x1000080541000 0x1000080800002),(56,.c 0 0xd05000 0xc080541000 0x100c080800000)]),(56,.c 0 0xd05000 0x100000000541000 0x101000000800000)]),(56,.c 0 0x20480501000 0x100020400541010 0x100000000804000)]),(36,.s 0 0xb0000000900085 0x11000141194 0x21410000840111 [(33,.s 0 0x200800085 0x11000001194 0x1010000800111 [(41,.c 0 0x200800005 0x20000001114 0x21000801001)]),(41,.c 0 0x30000000800005 0x5000041114 0x20404000840111)]),(37,.s 0 0x20020180900081 0x72000101180 0x65412000800101 [(1,.s 0 0x20032100101000 0x22c080101110 0x2021c180800002 [(7,.c 0 0x20402180000080 0x1002000001090 0x21400000800012)]),(4,.s 0 0x20022000901001 0x220080101190 0x60600180800081 [(40,.c 0 0x80001001 0x12000001010 0x12000800001)])]),(40,.s 0 0x90010480401000 0x5000c00441011 0x1010800800003 [(2,.c 0 0x10880800004 0x4000200441014 0x5010600840010),(33,.s 0 0x10280000000 0x1000200401011 0x1010000800013 [(50,.c 0 0x280800001 0x10200401000 0x4010000800001),(56,.c 0 0x10080c01000 0x208200401010 0x1218200800000)]),(56,.c 0 0x10480c01000 0x100000400441010 0x101010000800000)]),(42,.s 0 0x20000980900085 0x44200141094 0x21004600840011 [(55,.c 0 0x980900081 0x40000141090 0x440000801001)])]
private def c20_19 : Cert := .s 0 0x10022062405001 0x2200804411d4 0x442010820000c7 [(35,.s 0 0xc0000802000004 0x10150042405184 0x14110840004182 [(4,.s 0 0x10030040405000 0x208004011d4 0x100020001c6 [(39,.c 0 0xc0000800000084 0x10000005194 0x10802004112),(42,.c 0 0x10000840004084 0x400000010d4 0x802000050),(54,.c 0 0x10000842000004 0x24011d4 0x400008000001d0)]),(6,.s 0 0x842004004 0x80244002401044 0xc4204800000042 [(41,.c 0 0x10020840004000 0x220000001044 0x200802000046)]),(41,.c 0 0x10000842004004 0x104002001104 0x4104800000102)]),(40,.s 0 0x13060401000 0x420c080441050 0x21c0a2000042 [(0,.s 0 0x2062401001 0x84204080441050 0x80205082000041 [(39,.c 0 0x80000082001001 0x4012020041010 0x13022000001)]),(2,.c 0 0x110a2000004 0x4000002441054 0x4110060040050),(44,.c 0 0x100013020401000 0x80200080441040 0x802100a2000042)]),(42,.s 0 0x30002062004005 0x400820010d4 0x201000800000d1 [(18,.c 0 0x20000082000005 0x400020410d4 0x201000400440d1)]),(55,.s 0 0x80000062004001 0x800010004411d0 0x40000020401d3 [(31,.s 0 0x80000082000001 0x22445190 0x4000020044193 [(6,.c 0 0x60405001 0x80000080441050 0x80000082000043),(30,.c 0 0x42004081 0x80041190 0x4000082001003)]),(45,.s 0 0x80000060004001 0x800010004411d0 0x20401d3 [(44,.c 0 0x22405001 0x10004411c2 0x1010020000c3)])]),(56,.s 0 0x100000022000000 0x24411d0 0x1000600441d0 [(31,.s 0 0x20082000080 0x240004411d0 0x104042044150 [(29,.s 0 0x200a0401000 0x100020002401150 0x100000022004040 [(7,.c 0 0xa0401000 0x100000000401090 0x100000022000080)]),(39,.c 0 0x100000002000080 0x80041190 0x82005000)]),(41,.c 0 0x20062005000 0x100020000041150 0x100100002000040)])]
private def c20_20 : Cert := .s 0 0x10022464505000 0x1000204005411d7 0x1011000040000c7 [(33,.s 0 0x10000244004000 0x1000002004010c7 0x1011000040000c7 [(4,.s 0 0x10000240405000 0x1000000004011d7 0x1000002040000c7 [(39,.s 0 0x40000200005000 0x100000000001197 0x100000204000087 [(40,.c 0 0x10200001000 0x100000000001017 0x100010004000007)])]),(8,.s 0 0x20204401000 0x100020000401107 0x141000004000007 [(30,.c 0 0x240001000 0x100000000001107 0x100000204000007)]),(39,.s 0 0x41000200004000 0x101000000001087 0x100000204000087 [(40,.c 0 0x1010200000000 0x101000000001007 0x100010004000007)])]),(40,.s 0 0x91012460000000 0x181000400401047 0x100010004000047 [(4,.s 0 0x10012460401000 0x100000400441057 0x100010004000047 [(55,.s 0 0x10060401000 0x441053 0x10004000043 [(39,.c 0 0x80000000001001 0x10024041010 0x10020040013)])]),(18,.s 0 0x10010440401000 0x100000400441047 0x100010004000047 [(39,.s 0 0x180010400001000 0x400041007 0x10004000007 [(48,.s 0 0x100010000001000 0x1000000041001 0x1010004000001 [(1,.c 0 0x10000001000 0x8004041000 0x18004000002),(2,.c 0 0x10000000004 0x1000000041004 0x1010004040000)])]),(55,.c 0 0x40401001 0x80000004441040 0x80000004000043)])]),(53,.s 0 0x10002064100084 0x10400005411d4 0x1000004040152 [(34,.s 0 0x10000424000000 0x404000411d0 0x40401d2 [(2,.c 0 0x420000084 0x400000411d4 0x24040150)]),(41,.c 0 0x10022064001000 0x20000041154 0x4000046)]),(54,.c 0 0x10002060501001 0x45411d4 0x400000040000c5),(55,.s 0 0x80000060104001 0x800400004411d0 0x41401d1 [(1,.s 0 0x80000064004000 0x800000004411d0 0x40401d2 [(20,.c 0 0x64105000 0x80000000141150 0x80000004000042)])])]
private def c20_21 : Cert := .s 0 0x10410280000000 0x1000402004010c7 0x1005100500040c7 [(4,.s 0 0x10000280401000 0x1000000004011d7 0x1004002400040c7 [(39,.s 0 0x280001000 0x100000000001197 0x140000200004087 [(40,.s 0 0x280001000 0x10000001014 0x10200000006 [(0,.c 0 0x80001001 0x8200001010 0x8200000001),(56,.c 0 0x10080001000 0x8200001010 0x18200000000)])])]),(8,.s 0 0x10020280401000 0x100020010401107 0x100100240000007 [(39,.c 0 0x280001000 0x100000010001107 0x145000200000007)]),(39,.s 0 0x10280000000 0x100000200001087 0x105010010000087 [(14,.s 0 0x1000290000000 0x101000010001007 0x100000200004007 [(50,.c 0 0x80000005 0x4000200001004 0x4000200004001)]),(54,.c 0 0x80000085 0x8200001084 0x8210000001)]),(50,.c 0 0x10000080000085 0x40002004010c4 0x4000240004041)]
private def c20_22 : Cert := .s 0 0x100100a0501000 0x1000400005411c7 0x1010100200000c7 [(14,.s 0 0x100000a0501000 0x100040000541047 0x100000060004047 [(38,.s 0 0x11000060104001 0x1000080401044 0x80100047 [(56,.c 0 0x60104000 0xc080501040 0x100c080000040)]),(39,.s 0 0x10000a0000000 0x101000000101007 0x100000020104007 [(18,.s 0 0x80101001 0x145004 0x1000000004005 [(1,.c 0 0x5000 0x1000080041000 0x1000080000002),(56,.c 0 0x80001000 0x8000045000 0x1008000004000)])])]),(30,.s 0 0x20010080101000 0x1000400001411c7 0x1200100400000c7 [(38,.s 0 0x1010080100000 0x1010000000010c7 0x1000100401000c7 [(8,.s 0 0x80101001 0x4000101102 0x4040000003 [(2,.c 0 0x40000004 0x80001104 0x1000080001000),(56,.c 0 0x80001000 0x4040001100 0x1004040000000)])])])]
private def c20_23 : Cert := .s 0 0x904304a0501000 0x1000204005411d7 0x1005100700040c7 [(33,c20_21),(37,.s 0 0x432000104080 0x10600801010d0 0x45410080000052 [(0,.s 0 0x22000105001 0x600801011d0 0x454000800000d1 [(40,.c 0 0x2000001001 0x400c080001050 0x100c080000041)]),(8,.c 0 0x422000101000 0x1020080101110 0x45400080000002)]),(48,c20_22),(50,.s 0 0x900304a0501000 0x40204005410c5 0x100600040c5 [(8,.c 0 0x10020460501001 0x80020480541104 0x84000080000005)]),(53,.s 0 0x100204a0501000 0x204005411d6 0x700000c6 [(42,.c 0 0x100000a0100084 0x400001410d4 0x470040050)]),(54,.s 0 0x100000a0501000 0x5411d5 0x400000200000c5 [(28,.s 0 0x100000a0101000 0x101011c5 0x400000200000c5 [(18,.c 0 0x40000000101001 0x801411c4 0x900000c5)]),(30,.c 0 0x80100085 0x40001411d4 0x4040040151)])]
private def r20_0 : Cert := .s 0 0x30022f60505000 0x1000204015411d7 0x125100b110000c7 [(3,c20_4),(5,c20_8),(17,c20_12),(19,c20_15),(21,c20_16),(23,c20_18),(25,c20_19),(26,c20_20),(31,c20_23),(36,.s 0 0xb0410021004004 0x80005201041154 0x21514200040150 [(0,.s 0 0x80020021104001 0x80025201041150 0x1104200140151 [(7,.s 0 0x90000001000081 0x1221041090 0x1400220040011 [(44,.c 0 0x221000081 0x401001041080 0x500000040001)]),(40,.s 0 0x80000021000001 0x8020d201041040 0x120c200040041 [(4,.s 0 0x220001001 0x20c001041050 0x20d001000041 [(55,.c 0 0x10020001000 0x8001041051 0x19001000041)])])]),(7,.c 0 0xa0000221000084 0x5001041094 0x1104020040010),(20,.s 0 0x80000021104004 0x80005001041154 0x1104000140150 [(53,.s 0 0x20000020100004 0x1000141154 0x1100020040150 [(24,.c 0 0x10000021100004 0x1001041154 0x1000000140150)])])]),(39,.s 0 0x20002f20105000 0x100000401141197 0x165400b01000087 [(28,.s 0 0x1e0000a20101000 0x10101187 0x400b20004087 [(18,.c 0 0x1e0010100101000 0x141187 0x10110004087),(40,.c 0 0x80010a20000004 0x180000000001007 0x100010010000003)]),(40,.c 0 0x80012620001000 0x100000801041017 0x105010021000007),(55,.c 0 0x80000901100001 0x80000021045190 0x4000020144193)]),(40,.s 0 0x10012460401000 0x100000c01441057 0x105110011000047 [(33,.s 0 0x10240000000 0x100000201401047 0x105110011000047 [(4,.c 0 0x10200401000 0x100000001401057 0x100010041000047)])]),(42,.s 0 0x30002f60105000 0x404011410c5 0x21100b110000c5 [(4,.s 0 0x30002460105001 0x200c011410d4 0x206001010000c5 [(33,.c 0 0x41004085 0x402010010d4 0x200000051),(55,.c 0 0x61104081 0x408010410d0 0x400900140051)]),(46,.s 0 0x90402420101000 0xc011410c5 0x5000710000c5 [(33,.c 0 0x41000085 0x402010010c4 0x100210000041)])]),(46,.s 0 0x190022e20501000 0x204015411d7 0x400a610000c7 [(28,.s 0 0x110020a20101000 0x200101011c7 0x400a200000c7 [(18,.c 0 0x180020000101001 0x200001411c6 0x100000c7)])]),(54,.s 0 0x40000021100085 0x42014411d4 0x104250140151 [(35,.c 0 0x10000840501000 0x2000115011d4 0x402008010000c4),(37,.c 0 0x2000101001 0x2000011011d0 0x402000010000c1)])]
private def c20_24 : Cert := .s 0 0x40001511088009 0x118002019168104 0x1181000009a020d [(1,.s 0 0xb1088008 0x18102119160100 0x181001209a020a [(26,.c 0 0x20420188008 0x2a404140100 0x80240a020a),(34,.s 0 0x421088008 0x18100089048100 0x181000a088020a [(35,.c 0 0x401088008 0x8100801008100 0x10080088020a)]),(35,.c 0 0x801088008 0x18100011128100 0x101000009a020a)]),(26,.s 0 0x40020420180009 0x2a404148100 0x1080040a8209 [(2,.c 0 0x4000042018000c 0x4148104 0x1000240a8208)]),(29,.s 0 0x40001521008008 0x108000011128305 0x10410002012020d [(31,.s 0 0xa010800c 0xa028010100105 0x2028420020209 [(44,.c 0 0xa010800c 0x2020400100105 0x2120420020009)])]),(31,.s 0 0x800008018800d 0x148002008940304 0x1441000008a0209 [(28,.c 0 0x90088009 0x110000010160104 0x1500000001a020d),(34,.s 0 0x40008000d 0x8088048104 0x108080888209 [(52,.c 0 0x480088009 0x10000408040100 0x10000000880209)]),(52,.c 0 0x20080188009 0x10020008160100 0x500000008a0209)]),(35,.s 0 0x40000411088008 0x18000811028104 0x181000008a030c [(20,.c 0 0x80010800c 0x10208011100104 0x50208801800208),(50,.c 0 0x801888000 0x1400000100810c 0x100004008a030c)]),(50,.s 0 0x10000101088009 0x2009848304 0x40000008a020d [(20,.c 0 0x10800d 0x1000a009140104 0x10008001800209),(34,.c 0 0x40108000d 0x4000009048104 0x4000000888209)])]
private def c20_25 : Cert := .s 0 0x10000191308000 0x1000028190c804f 0x1000004003a084f [(23,.s 0 0x800188030800c 0x8002400160845 0x40000c00a2004b [(32,.c 0 0x10000100008009 0x108002000048844 0x10800000080004f),(52,.s 0 0x21c80308008 0x20400160841 0x40000800a2004b [(42,.c 0 0x480908001 0x40c00140048 0x800820849)]),(56,.c 0 0x480308008 0x100000400160840 0x100000000a20048)]),(29,.s 0 0x11b1008008 0x108000011208047 0x10000042002084f [(20,.s 0 0x80010a010800c 0x8008001100845 0x108031000049 [(1,.c 0 0x80000a0108008 0x8000011100840 0x3100004a)]),(39,.s 0 0x40000031008009 0x108001191208004 0x800058022080d [(1,.c 0 0x531008008 0x8000091208800 0x80000a022000a)]),(44,.s 0 0x214a0008008 0x20401000847 0x10012102004f [(21,.s 0 0x21208008 0x100000001008847 0x10010000022004f [(34,.c 0 0x20208008 0x8800 0x400200008)])])]),(36,.s 0 0x21000188009 0x20009140044 0x10a084d [(39,.c 0 0x800100010800d 0x8000009140804 0x9020009)]),(44,.s 0 0x889208008 0x1000020090c0847 0x1001009002a004f [(20,.c 0 0x88010800d 0x2009140846 0x10080900004b),(34,.c 0 0x88120800c 0x1000400090c0047 0x100000c0028084b)]),(51,.s 0 0x8000080188009 0x48000801140042 0x400004010a084b [(21,.c 0 0x1008009 0x48000001240042 0x4000040006084b),(32,.c 0 0x1088009 0x8000101040840 0x800010008004b)]),(54,.s 0 0x99288008 0x2019060845 0x400000002a004d [(20,.c 0 0x88010800d 0x40002009140844 0x40000819000049),(35,.c 0 0x80100800c 0x40000011080044 0x400008000a0848)])]
private def c20_26 : Cert := .s 0 0x40001511308000 0x1000028190c804f 0x1001000003a024f [(8,c20_24),(11,c20_25),(23,.s 0 0x3c80008009 0x1c042500340004 0x58000900b0000f [(6,.s 0 0x8003180308004 0x10c04280004004d 0x140000900b0004b [(17,.s 0 0x800388020800c 0x10e042000020045 0x42000800a2004b [(41,.s 0 0x21880208008 0x10e020000020045 0x800a2004f [(37,.c 0 0x8008 0x2000020040 0x820048)])]),(34,.s 0 0x800088020800c 0xe040400040045 0x2000c00a0004b [(56,.c 0 0x480208008 0x100000400040040 0x100000000a00048)]),(52,.s 0 0x10000180308000 0x4040800048049 0x40000800b0004b [(36,.c 0 0x21000108009 0x2020000140040 0x2000000800049)])]),(17,.s 0 0x800388000800d 0x118042000220004 0x15000080082000b [(50,.c 0 0x208000800d 0x22800a00004 0x4020000820009)]),(56,.c 0 0x480308008 0x100000400940000 0x100000100a00008)]),(26,.s 0 0x20420188008 0x100060400160247 0x1000000240a024f [(37,.s 0 0x2000088009 0x40002004000042 0x401000000a024b [(20,.s 0 0x108009 0x40002000100242 0x4000000400024b [(42,.c 0 0x108009 0x2004100040 0x102000000249)])]),(39,.s 0 0x800000010800d 0x48000024140006 0x4000042006020b [(56,.c 0 0x420108008 0x8404140000 0x8024020208)]),(54,.s 0 0x18800d 0x4160044 0x400000000e0249 [(29,.c 0 0x40000020108001 0x400804c 0x12024d)])]),(29,.s 0 0x40000031308000 0x10404101100804f 0x10010032024f [(31,.s 0 0xa010800c 0x10e000400120245 0x100430020249 [(1,.c 0 0x204a0108008 0xa020410100040 0x200002002024a),(54,.c 0 0x42000020108001 0x800009000804c 0x200008012024d)]),(34,.s 0 0x421008008 0x108000001208247 0x10410002000024f [(42,.s 0 0x420008008 0x40401000045 0x10002100024d [(51,.c 0 0x21008009 0x8200001008040 0x200400000249)])]),(51,.s 0 0x8001020108008 0x8040001300043 0x12102024b [(54,.c 0 0x40000021108001 0x8000001208048 0x120249)])]),(31,.s 0 0x20480188009 0x10e060408160040 0x14e0000000a024b [(2,.s 0 0x8018800c 0x40408160244 0x41004100a0248 [(54,.c 0 0x8018800c 0x40000018140044 0x401000000e0248)]),(28,.c 0 0x112000010188001 0x8090048048 0x20080801a024b),(37,.s 0 0x20080188009 0x202a000100040 0x21080000a0249 [(1,.c 0 0x20080188008 0x2022000100040 0x20000000a024a)])]),(42,.s 0 0x10002811008009 0x80400190c8044 0x81009000a024d [(20,.s 0 0x1800280010000d 0x8040019148004 0x100811008209 [(6,.s 0 0x2000001108005 0x4280904004c 0x2102810100049 [(51,.c 0 0x8000000108009 0x8200801140040 0x200001000049)])]),(34,.c 0 0x80100800d 0x22400090c0044 0x2200c00080249)]),(50,.s 0 0x20809208008 0x40200090c0045 0xd002a024d [(20,.s 0 0x80010800d 0x4000009140044 0x809000249 [(37,.c 0 0x108009 0xa001100040 0x8001000249)]),(37,.c 0 0x2001088009 0x4000001208040 0x40001000a0249)]),(51,.c 0 0x40001501188001 0x8000801248048 0x8001e024b),(52,.s 0 0x10000111088009 0x40001819248042 0x400004080e024b [(20,.c 0 0x2001011108001 0x819040048 0x4200000010024b)])]
private def c20_27 : Cert := .s 0 0x2021c80108001 0x20500160154 0x42000900820047 [(11,.s 0 0x1980308004 0x2000160855 0x40000900a20053 [(34,.s 0 0x10000080808001 0x100000800048056 0x100000400800847 [(21,.s 0 0x808005 0x240056 0x400840843 [(56,.c 0 0x400808000 0x400200010 0x800800)])]),(52,.s 0 0x21080908001 0x40020800340052 0x40000000860843 [(32,.c 0 0x10000100008001 0x48850 0x800053),(42,.c 0 0x80908001 0x40800140050 0x800820851)]),(56,.s 0 0x20080908000 0x28000340050 0x8000860840 [(32,.c 0 0x20000808000 0x28100040050 0x8100800840)])]),(21,.s 0 0x20400208000 0x102020400060051 0x142000000a20043 [(2,.c 0 0x808004 0x40400000240054 0x40400400860040),(37,.c 0 0x2000808001 0x40402000200050 0x40400000820043)]),(37,.s 0 0x2000180108001 0x602000008150 0x42602000900043 [(17,.c 0 0x2080808001 0x260a000000150 0x2608000820043)]),(42,.s 0 0x80908005 0x2600800140054 0x2600500820041 [(52,.c 0 0x2000c80108001 0x40500160050 0x2000900820051)]),(56,.c 0 0x20480908000 0x100020400140150 0x100000100820040)]
private def c20_28 : Cert := .s 0 0x21d84308000 0x100020403140157 0x100000907220a47 [(19,.s 0 0x102003801088001 0x10600005048914 0x126005040a0a05 [(1,.s 0 0x1002018f000000 0x220090c8910 0x60a8212 [(34,.c 0 0x200088d008000 0x90c0112 0x2000c04080a02),(35,.c 0 0x801088000 0x20001008b10 0x200020a0a02)]),(25,.s 0 0x102003802080005 0x200082048114 0x2200080088a01 [(52,.s 0 0x2001082088001 0x40060002040110 0x42060000080a01 [(35,.c 0 0x10000802000000 0x200002088110 0x200800088a00)])]),(27,.c 0 0x21088088001 0x10620008000914 0x106005000a0a05),(31,.c 0 0x2020480088001 0x10422400040114 0x124020000a0a05)]),(23,c20_27),(27,.s 0 0x21188108000 0x100020008200157 0x100000500120a47 [(42,.c 0 0x80108005 0x40108100054 0x500020a51),(54,.c 0 0x80108005 0x40000008300154 0x40000008020a41)]),(29,.s 0 0x4014a2108000 0x100000403300157 0x100400021020a47 [(26,.s 0 0x420108000 0x100000400120357 0x100000024020247 [(54,.c 0 0x40000020108001 0x4008154 0x4120245)]),(32,.s 0 0x121008000 0x100000001008157 0x100000100000a47 [(42,.s 0 0x2000021008001 0x200001008054 0x2200100000245 [(11,.c 0 0x21008001 0x101008054 0x100000845)])]),(42,.s 0 0x2000083108005 0x600023000014 0x2600420120a01 [(6,.s 0 0xa3008004 0x40003000055 0x420020851 [(20,.c 0 0x2000021108001 0x200081008054 0x2600080100845)])]),(54,.c 0 0x40000023108001 0x81208154 0x82120a45)]),(37,.s 0 0x183308000 0x2003020951 0x40000100320253 [(26,.c 0 0x2000108001 0xa004000150 0x8004120243),(42,.c 0 0x2003108001 0x40181008050 0x182120a51),(46,.c 0 0x81108001 0x402001200150 0x402000120243)]),(42,.s 0 0x2000083108005 0x40903040054 0x2000d00120a51 [(26,.c 0 0x10000000108001 0x4048054 0x404120245)]),(49,.c 0 0x10000181308000 0x3068156 0x40001402320246),(54,.s 0 0x886308004 0x2160955 0x40000804220251 [(24,.s 0 0x1108005 0x801260914 0x40000000160b01 [(6,.c 0 0x1108005 0x40000801240054 0x40000000160841)])])]
private def c20_29 : Cert := .s 0 0xa003880008005 0x48062000a00124 0x46020800820023 [(6,.s 0 0x880808021 0x100041000228046 0x145400000820047 [(11,.s 0 0x1021880208000 0x1022000020845 0x40000800a20047 [(5,.s 0 0x880808021 0x41000208046 0x820847 [(37,.c 0 0x808020 0x2000008840 0x820040)]),(42,.c 0 0x2080808005 0x1042800000044 0x1000800820841)]),(37,.s 0 0x2080808001 0x41042000200060 0x45000000820063 [(46,.c 0 0x80808021 0x402000208040 0x402000820043)]),(51,.s 0 0x8001080808001 0x8200800200060 0x200000820063 [(46,.s 0 0x21080808001 0x8020800200060 0x800820063 [(42,.c 0 0x808000 0x8400000000040 0x400000820040)])]),(52,.s 0 0x1021080808001 0x3060800200060 0x6000800820063 [(54,.c 0 0x2000080008001 0x800220040 0x42000000820041)])]),(11,.s 0 0x880808021 0x118043000208004 0x118002000820805 [(1,.c 0 0x880208020 0x1800a000028800 0x10008000a20802),(39,.s 0 0x8003080808005 0x49002800200024 0x41000000820821 [(56,.c 0 0x80808020 0x101000000208000 0x1000000a20800)])]),(48,.s 0 0x1001080808001 0x111042000200104 0x110002000820007 [(35,.c 0 0x808004 0x1040800000104 0x1000800820002)]),(56,.c 0 0x400080008020 0x100000000a08100 0x100400000820000)]
private def c20_30 : Cert := .s 0 0x8001980308004 0x9002400140965 0x41000d00a00063 [(17,c20_29),(41,.s 0 0x21980208000 0x100022000040945 0x100000900a00047 [(51,.c 0 0x1980808001 0x8000000248142 0x400000840843),(52,.s 0 0x21980208000 0x2020000040941 0x2000900a00043 [(50,.c 0 0x10000980008001 0x4000000248140 0x4000800840041)])]),(42,.s 0 0x8000080908005 0x9040800140064 0x1000c00800861 [(32,.s 0 0x9000000808001 0xb202000040860 0x2200100800061 [(2,.s 0 0x100008004 0x3000000040864 0x1000100840060 [(45,.c 0 0x100008004 0x1040000040064 0x1000100800060)]),(52,.c 0 0x10000100808001 0x2200000048860 0x3200000800061)]),(37,.c 0 0x80908001 0x2202000100860 0x3600000800061),(49,.c 0 0x2000080108004 0x1040400140064 0x3000400800060)]),(49,.s 0 0x3180308004 0x3002000040164 0x41000100b40162 [(34,.c 0 0x80208004 0x2000400040144 0x2000400a00042)]),(50,.s 0 0x80908005 0x2c00140164 0x4000400800161 [(21,.c 0 0x2000208004 0x4002400040065 0x400a00061),(32,.c 0 0x2000808005 0x4002000040164 0x100800161)]),(56,.s 0 0x100000100308000 0x1000080048960 0x1000180b00060 [(34,.c 0 0x480208000 0x100000400040940 0x100000000a00040)])]
private def c20_31 : Cert := .s 0 0x40000820208020 0x100002002048847 0x104100802200047 [(31,.s 0 0xa2008004 0x2002002040865 0x46000020000063 [(41,.s 0 0x80000a0008004 0x108002002040847 0x104100022000043 [(52,.c 0 0x2020080008001 0x4020000040840 0x2000002000043)]),(42,.s 0 0xa2008004 0x2040002040065 0x2000020000861 [(37,.c 0 0x82008021 0x2002000008840 0x2100002000041)]),(56,.c 0 0x22008020 0x80048840 0x100082000040)]),(36,.s 0 0x1022008004 0x2040865 0x100020000061 [(51,.c 0 0x22008021 0x8000000048840 0x8001002000041),(52,.c 0 0x2021000008001 0x20000040860 0x2000002000061)]),(42,.s 0 0x2000820008021 0x242000048044 0x2202002000045 [(11,.c 0 0x822008021 0x42000048044 0x2002000845)]),(51,.c 0 0x822008021 0x48000000248042 0x40000002040843),(52,.s 0 0x20800208000 0x6020000040861 0x2000802200063 [(54,.c 0 0x2000002008001 0x40000802240040 0x42000000040841)])]
private def c20_32 : Cert := .s 0 0x822080025 0x102082248904 0x40101080288203 [(6,c20_31),(42,.s 0 0x2000882008005 0x2400220c0824 0x2200820080a21 [(37,.c 0 0x80088021 0x42002008800 0x140002080201)]),(50,.s 0 0xa2088004 0x22802040325 0x4020820080221 [(21,.s 0 0x2002008005 0x22000240224 0x4020002040221 [(29,.c 0 0x22000025 0x4000002208004 0x4000000008201)])]),(51,.s 0 0x1082088001 0x8000022240920 0x400000200c0a23 [(35,.c 0 0x802008020 0x8000000088900 0x48000002080202)]),(52,.c 0 0x1082288000 0x2020802040921 0x42020800280223),(56,.c 0 0x82288000 0x100000022040920 0x1000202c0b20)]
private def c20_33 : Cert := .s 0 0x3020420100021 0x9128490008100 0x2108080128203 [(2,.s 0 0x4000a0108004 0x7000400100964 0x1500420020360 [(28,.s 0 0x4000a0108004 0x2000010100164 0x2400020020a60 [(54,.c 0 0xa0108004 0x40000010100144 0x40000020020a40)]),(54,.c 0 0xa0108004 0x40000000100944 0x40100020020240)]),(6,.s 0 0x4000b0008020 0x106000010028843 0x101500020020043 [(20,.s 0 0x30108021 0xb000090008840 0x9000080100043 [(44,.s 0 0x4000a0108000 0x2000000100861 0x500020000061 [(1,.c 0 0xa0108000 0x100040 0x20000042)]),(46,.c 0 0x30108021 0x108040090008040 0x8000080100043)]),(34,.s 0 0x4a0008000 0x100040400000043 0x400020000843 [(49,.c 0 0x4a0008000 0x2040400000040 0x2000020000042)]),(51,.c 0 0x84000a0008000 0x8000000000861 0x400020020063)]),(11,.s 0 0x9000090108001 0x149060030000020 0x40020420120821 [(1,.c 0 0x1020480108000 0x9020430000820 0x20120822)]),(46,.s 0 0x4000a0008020 0x108000010128303 0x100500020120203 [(34,.c 0 0x4004a0008000 0x8108400000101 0x508020000203)])]
private def c20_34 : Cert := .s 0 0x2000090188021 0x100002018068346 0x1064000001a0a47 [(29,c20_33),(34,.s 0 0xa400080088004 0x108040008040147 0x102400400080a43 [(50,.c 0 0x80088005 0x4000008040144 0x4000400080241)]),(44,.s 0 0x2400080088020 0x100002008048147 0x1025000000a0047 [(11,.s 0 0x88008020 0x1000020000c8847 0x1001000080a0047 [(20,.s 0 0x80108005 0x2008140864 0x100008000061 [(1,.c 0 0x80108020 0x2008048840 0x8100042)])]),(20,.s 0 0x2000080108021 0x442008048144 0x42402000100047 [(56,.c 0 0x80108020 0x100000008048140 0x100400000100040)])]),(48,.s 0 0x3000080188001 0x101040008040146 0x1020000001a0a47 [(37,.c 0 0x2000080188001 0x1002000100940 0x30000000a0243)]),(51,.s 0 0x8400080188000 0x8000000140961 0x4000000a0263 [(54,.c 0 0x8000080188001 0x48000000140940 0x400000000a0241)]),(52,.s 0 0x2000090188021 0x44040018048142 0x460000001a0a43 [(41,.c 0 0x2020088088001 0x4020018040940 0x60000100a0243)]),(54,.c 0 0x80188005 0x40002018140144 0x400000000e0a41)]
private def c20_35 : Cert := .s 0 0x10002131008000 0x1000400190c8147 0x105100100080047 [(5,.s 0 0x2000039008020 0x1000020110c8947 0x102100108080247 [(42,.s 0 0x2000031088021 0x8042019048044 0xa102100080245 [(11,.s 0 0x131008020 0x400190c8045 0x100080845 [(37,.c 0 0x1088021 0x2001008840 0x100100080041)])]),(50,.c 0 0x21088021 0x2109048344 0x4000100080245),(51,.c 0 0x21088021 0x8000101048940 0x8000100080243)]),(9,.s 0 0x110002001088001 0xc040039048102 0x40401200c0203 [(2,.c 0 0x21088004 0x5040019040104 0x5000130080200),(48,.s 0 0x3000000088001 0x101042009040102 0x102040101080203 [(29,.c 0 0x101008001 0x101040021008100 0x1000020000303)])]),(11,.s 0 0x10000139008000 0x1000020110c8847 0x101100028080047 [(51,.c 0 0x21088001 0x8000101048840 0x8000100080043)]),(51,.c 0 0x21088001 0x8040101048140 0x8000100080043)]
private def c20_36 : Cert := .s 0 0x10000825208000 0x1000400090c8147 0x100000c04280a47 [(44,.s 0 0x2400825008000 0x1000400090c8147 0x102400404080847 [(21,.s 0 0x400208000 0x100000401040847 0x100100001200047 [(27,.s 0 0x400008008000 0x100000008200047 0x100400400000847 [(45,.c 0 0x408008000 0x100000400200047 0x100100008000047)]),(29,.s 0 0x420008000 0x100000401200047 0x100100021000047 [(11,.c 0 0x21008001 0x100000001208046 0x100000400000847)])]),(45,.c 0 0xc20008000 0x1000404080c0147 0x100100820080047)]),(50,.s 0 0x1288004 0x409040345 0x4000400280241 [(29,.c 0 0x21008004 0x8001200145 0x8420000241),(35,.c 0 0x801008004 0x4000001080144 0x4000c00080240)]),(51,.s 0 0x8000804208000 0x8040001040143 0xc05200a43 [(19,.s 0 0x401088001 0x640005048900 0x600004080a03 [(35,.c 0 0x400801088000 0x8200401008900 0x600400080a02)]),(29,.s 0 0x8000020008000 0x8040001200143 0x421000a43 [(26,.c 0 0x24008000 0x8000400008141 0x404000243)])])]
private def c20_37 : Cert := .s 0 0x4000082d008020 0x1000020010c8947 0x10010080c0a0047 [(20,.s 0 0x2000821108021 0x602005048944 0x42600004100047 [(27,.s 0 0x108005 0x40000008100964 0x40100008000061 [(1,.c 0 0x108020 0x8008942 0x100008100042),(56,.c 0 0x100000000108000 0x8008960 0x100008100060)]),(56,.c 0 0x21108020 0x600005048940 0x700004100040)]),(21,.s 0 0x20009208000 0x100022009040847 0x100100000220047 [(5,.s 0 0x21208020 0x100002001048847 0x100100000220047 [(27,.s 0 0x8008020 0x100000000228047 0x100400008020847 [(45,.c 0 0x8008020 0x100000000208047 0x100100008020047)])]),(29,.s 0 0x40400021008000 0x100000001208047 0x100500000020047 [(11,.c 0 0x21208000 0x100000001008847 0x100100000220047)]),(54,.s 0 0x1208004 0x40002009040844 0x40100008220040 [(0,.s 0 0x40000001008001 0x202001248040 0x202000060841 [(27,.s 0 0x8008001 0x200008220040 0x40200000020041 [(11,.c 0 0x8008001 0x40000008200000 0x40000000000801)])])])]),(46,.c 0 0x400821088020 0x100002009048147 0x1005000000a0047)]
private def r20_1 : Cert := .s 0 0x831388020 0x100002019068347 0x1044000043a0a47 [(3,c20_26),(4,c20_28),(23,c20_30),(25,c20_32),(31,c20_34),(32,c20_35),(34,c20_36),(36,.s 0 0x8401020188004 0x8000009140165 0x4000210a0a61 [(44,.s 0 0x401020188004 0x9140165 0x5000210a0061 [(11,.s 0 0x1020188004 0x1140865 0x1000210a0061 [(27,.c 0 0x1000188005 0x8100864 0x1000080a0061)])]),(48,.s 0 0x3001000188001 0x1000009040144 0x20000011a0a45 [(29,.s 0 0x1021008004 0x1120b05 0x1000020120201 [(6,.c 0 0x21108001 0x2200001028844 0x201000120045)])]),(52,.c 0 0x2021000188001 0x20009140960 0x20000090a0261)]),(42,.s 0 0x2000831188021 0x64001d048044 0x26000041a0a45 [(37,.s 0 0x3000000188001 0x1202005000860 0x23000051a0261 [(46,.c 0 0x1188021 0x402001008040 0x5000001a0241)]),(52,.s 0 0x2000011188001 0x1040819040060 0x30008001a0a61 [(26,.c 0 0x1000000188001 0x1040004040060 0x41a0261)])]),(44,c20_37),(48,.s 0 0x10002021388000 0x100000001068b47 0x1010000003a0247 [(26,.s 0 0x1000020088000 0x101002000160307 0x1000000241a0207 [(6,.c 0 0x10002020108001 0x100000000068046 0x100000004120047)]),(27,.c 0 0x1000000388000 0x101000008000147 0x1000000003a0a47),(35,.c 0 0x1188004 0x1000801000944 0x10008001a0242)]),(51,.s 0 0x40000021188021 0x8000001268342 0x4000041e0a43 [(35,.s 0 0x8400000188000 0x8000801100160 0x4000010a0362 [(11,.c 0 0x801188020 0x8000001028840 0x480000001a0042),(54,.c 0 0x801188000 0x48000001008140 0x400000001a0240)])]),(52,.s 0 0x2000811188021 0x40000019248142 0x420000081e0a43 [(26,.c 0 0x10000000188001 0x4048160 0x41a0263),(41,.s 0 0x10000011288000 0x19068343 0x44000002a0a43 [(35,.c 0 0x10000811008000 0x4400011088940 0x44008000a0242)]),(50,.c 0 0x10000001188001 0x809248160 0x8081e0261)]),(54,.s 0 0x40000031388000 0x2019068345 0x43a0a45 [(35,.c 0 0x811188000 0x11028944 0x400000001a0244)])]
private def r20_2 : Cert := .s 0 0x22000082082025 0x80028020401d4 0x620038000c02c3 [(50,.s 0 0x82082025 0x40020020401c4 0x20000803c1 [(35,.s 0 0x802080024 0x40000020001c4 0x803c0 [(13,.s 0 0x2082024 0x802000184 0x4000000080180 [(55,.s 0 0x80000000082000 0x80000800000180 0x2080180 [(39,.c 0 0x800002080 0x8002000180 0x4008802000000)])]),(55,.s 0 0x802080000 0x40000020001c0 0x803c0 [(39,.c 0 0x80000002000080 0x8800000180 0x8802000200)])]),(55,.s 0 0x82082001 0x40000020401c0 0x803c1 [(39,.c 0 0x80000082000081 0x4000000042180 0x4000002002201)])]),(55,.s 0 0x80000080080081 0x10000423d0 0x1002082243 [(35,.s 0 0x2082000 0x8020001d0 0x803c2 [(39,.c 0 0x2002080 0x8800000190 0x8802000202)])]),(56,.c 0 0x800820a0 0x1000000020401d0 0x100000002080240)]
private def r20_3 : Cert := .s 0 0x480024000820ad 0x80022040601d4 0x2000e035b [(48,.s 0 0x2000082085 0x10020040401c4 0x10000000e0343 [(33,.s 0 0x1000200080001 0x10000040001c4 0x803c7 [(13,.s 0 0x200082001 0x100000200000186 0x100000004080087 [(39,.c 0 0x1000200002000 0x101000000000187 0x100000204000087)]),(56,.s 0 0x1000200080000 0x10000040001c0 0x803c0 [(39,.c 0 0x100000004000080 0x8200000180 0x8204000200)])]),(56,.s 0 0x101000000080000 0x10000040401c0 0xe03c0 [(13,.s 0 0x4002080 0xc0000c0180 0x100c004080000 [(17,.s 0 0x1000000082000 0x1000004000180 0xa0180 [(39,.c 0 0x4002080 0x100000000020180 0x101000004020000)])])])]),(56,.s 0 0x4000820a8 0x1000000000603d0 0x1000000040a0248 [(33,.s 0 0x200082028 0x2040001d0 0x803d8 [(39,.s 0 0x100000200000080 0x23b0 0x204002220 [(3,.s 0 0x100000200000008 0x204000180 0x388 [(13,.c 0 0x2088 0x8200000180 0x8204000008)])])])])]
private def r20_4 : Cert := .s 0 0x60001500082085 0x880001fc 0x200000800a027b [(46,.c 0 0x4000880820a0 0x80201d7 0x4014000a0247)]
private def orbs_20 : List (Nat × Nat × Cert) := [(12, 0x90040405000, r20_0), (15, 0x10160020b18c00, r20_1), (25, 0x84000802000000, r20_2), (26, 0x101000204000000, r20_3), (27, 0x6ac03518000000, r20_4)]

set_option maxHeartbeats 2000000 in
private lemma modes_ok_20 : checkModesOk l4_20 cands_20 modes_20 badCols_20 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_20 : checkVmCompatOk cands_20 0x7 0x38 0x1ffc0 0x3ffffe0000 0x4000060000 0x780007801c0 0xff8001f801e18 0x10188060882240 0x200081000000 0xe1c3470212c4a8 0x166651984214903 0x1ba886a2805b005 0x1dd16b450400036 compat_20 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_20 : checkCandsComplete l4_20 cands_20 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma auts_ok_20 : checkAutsOk l4_20 cands_20 auts_20 orbs_20 = true := by decide
private lemma nodup_20 : cands_20.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_20 : chkMode_20 0 (((1 <<< cands_20.length) - 1) - (((1 <<< cands_20.length) - 1) &&& foldOrbs orbs_20 0)) 0x810820ad 0x80042012603d6 0x4042400e4e4b = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_20_0 : checkCertG chkMode_20 compat_20 0x1000 0x1f577fff7fe41ff 6 r20_0 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_20_1 : checkCertG chkMode_20 compat_20 0x8000 0x15f76bdbfbe0b7f 6 r20_1 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_20_2 : checkCertG chkMode_20 compat_20 0x2000000 0x1ee20f8800c23f7 6 r20_2 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_20_3 : checkCertG chkMode_20 compat_20 0x4000000 0x16980e6000e23ff 6 r20_3 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_20_4 : checkCertG chkMode_20 compat_20 0x8000000 0x6060d5800a23ff 6 r20_4 = true := by decide
private lemma orbs_ok_20 : checkOrbsG chkMode_20 compat_20 ((1 <<< cands_20.length) - 1) orbs_20 = true := by
  change checkOrbsG chkMode_20 compat_20 0x1ffffffffffffff [(12, 0x90040405000, r20_0), (15, 0x10160020b18c00, r20_1), (25, 0x84000802000000, r20_2), (26, 0x101000204000000, r20_3), (27, 0x6ac03518000000, r20_4)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffffffffff &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0x1ffffffffffffff - 0x1000) &&& compat_20 12) = 0x1f577fff7fe41ff by decide, orb_ok_20_0, Bool.true_and]
  rw [show (0x1ffffffffffffff - (0x1ffffffffffffff &&& 0x90040405000)) = 0x1fff6ffbfbfafff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fff6ffbfbfafff &&& (1 <<< 15)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 15) = 0x8000 by decide, show ((0x1fff6ffbfbfafff - 0x8000) &&& compat_20 15) = 0x15f76bdbfbe0b7f by decide, orb_ok_20_1, Bool.true_and]
  rw [show (0x1fff6ffbfbfafff - (0x1fff6ffbfbfafff &&& 0x10160020b18c00)) = 0x1efe0ff9f0e23ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1efe0ff9f0e23ff &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0x1efe0ff9f0e23ff - 0x2000000) &&& compat_20 25) = 0x1ee20f8800c23f7 by decide, orb_ok_20_2, Bool.true_and]
  rw [show (0x1efe0ff9f0e23ff - (0x1efe0ff9f0e23ff &&& 0x84000802000000)) = 0x16be0f79d0e23ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x16be0f79d0e23ff &&& (1 <<< 26)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 26) = 0x4000000 by decide, show ((0x16be0f79d0e23ff - 0x4000000) &&& compat_20 26) = 0x16980e6000e23ff by decide, orb_ok_20_3, Bool.true_and]
  rw [show (0x16be0f79d0e23ff - (0x16be0f79d0e23ff &&& 0x101000204000000)) = 0x6ae0f5990e23ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x6ae0f5990e23ff &&& (1 <<< 27)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 27) = 0x8000000 by decide, show ((0x6ae0f5990e23ff - 0x8000000) &&& compat_20 27) = 0x6060d5800a23ff by decide, orb_ok_20_4, Bool.true_and]
  rw [show (0x6ae0f5990e23ff - (0x6ae0f5990e23ff &&& 0x6ac03518000000)) = 0x20c0810e23ff by decide]
  rfl
private lemma no_targets_20 : noTargetsOrbs orbs_20 = true := by decide

-- ---------- Class 27 (ncands=56, norbs=9, nauts=6) ----------
private def l4_27 : List Nat := [0xf,0x71,0x381,0x492,0x922,0xa14]
private def cands_27 : List Nat := [0xc01,0x1401,0x1801,0x242,0x1042,0x1202,0xa4,0x424,0x1024,0xc4,0x144,0x444,0x1044,0x1084,0x504,0x1104,0x1404,0x118,0x1018,0xa8,0x228,0x428,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x1108,0x608,0x1208,0xc08,0x1408,0x1808,0x1110,0x10a0,0x620,0x1220,0x1420,0x8c0,0x10c0,0x540,0x1140,0x640,0x1240,0xc40,0x1440,0x1840,0x1880,0x1500,0x1600,0x1c00]
private def compat_27 (i : Nat) : Nat := (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7dfff7fffffff8 else (if i < 2 then 0x1bfbeffffefff8 else 0x67ffdffffffff8)) else (if i < 5 then (if i < 4 then 0xfe7ffffdffffc7 else 0xf2afffefffefc7) else (if i < 6 then 0xbefdfbffffffc7 else 0xffff7ffff7dc3f))) else (if i < 10 then (if i < 8 then 0xfffaffffdeb63f else (if i < 9 then 0xfff97fffbe4e3f else 0xffe7ffff7fc1bf)) else (if i < 12 then (if i < 11 then 0xff9ffffeff21ff else 0xf95ffffbfea17f) else (if i < 13 then 0xf2afffeffe40ef else 0xefef7fbffe4cbf)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0xdfdfff7ffe337f else (if i < 16 then 0xdfbfbefffe0aff else 0x1bfbeffffe067d)) else (if i < 19 then (if i < 18 then 0xffffbe7ef9ffff else 0xffff8aafb9ffff) else (if i < 20 then 0xffff7f9f07ffbf else 0xfffcf9fd87ffff))) else (if i < 24 then (if i < 22 then 0xfffae57b87ff7f else (if i < 23 then 0xfff94aaf83feff else 0xffe7ff8077fdff)) else (if i < 26 then (if i < 25 then 0xff9ffe607dfbff else 0xfe7ff9e06ffff7) else (if i < 27 then 0xf95fe5605ff7ff else 0xf5f7d7c07fffff))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then 0xf2afcaa03befef else (if i < 30 then 0xeff7d79777ffff else 0xefef4a8f33dfff)) else (if i < 33 then (if i < 32 then 0xdfdfe47addbfff else 0xdfbf8a2eb97fff) else (if i < 34 then 0xbf7ee179cfffff else 0xbefdc8adabffdf))) else (if i < 38 then (if i < 36 then 0x7dffc553dffffe else (if i < 37 then 0x1bfbc02b9afffd else 0x67ffc287bbfffb)) else (if i < 40 then (if i < 39 then 0xdfbfbefff97fff else 0xefe97fbfb7debf) else (if i < 41 then 0xbf78fdffcfff7f else 0xbef87bffaffedf)))) else (if i < 49 then (if i < 45 then (if i < 43 then 0x1bf86fff9efe7d else (if i < 44 then 0xe5e7ffd77ffdff else 0xe2a77faf7fcdef)) else (if i < 47 then (if i < 46 then 0xd91fff7affb3ff else 0xd28fbeeeff6bef) else (if i < 48 then 0xb85efdf9fff7f7 else 0xb22dfbedffefc7))) else (if i < 52 then (if i < 50 then 0x7157f7f3fff7fe else (if i < 51 then 0x100befebfee7ed else 0x60a7dfe7ffefeb)) else (if i < 54 then (if i < 53 then 0x67e75f9fffdffb else 0x1b9bae7ffe3ffd) else (if i < 55 then 0x1a78e9fffeffdd else 0x1fbc7fffefff8))))))
private def modes_27 : List (List Nat) := [[0,1,2,3,4,5]]
private def badCols_27 : List (List Nat) := [[0x3fffffffff,0xfffc01ffe1fdf,0x71fbc7e39ae66f,0xf6bddae4af6afb,0xba6fe9a97ac5fd,0xdb8b6e2a17ffed,0x0]]
private def auts_27 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[1,0,2,3,4,7,10,5,8,11,6,9,12],[0,4,5,6,1,2,3,7,9,8,10,11,12],[4,0,5,6,1,7,10,2,9,11,3,8,12],[1,4,7,10,0,2,3,5,11,8,6,9,12],[4,1,7,10,0,5,6,2,11,9,3,8,12]]
private def chkMode_27 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x7 0x38 0x1ffc0 0x3ffffe0000 0x4000060000 0x780007801c0 0xff8001f801e18 0x10188060882240 0x2060418102c400 0x41830602100028 0xe6a51a84214883 0x9a082828000005 0xfd56f55045b136 badCols_27 m U b0 b1 b2
private def c27_0 : Cert := .s 0 0x1020a0e7108000 0x20000025688d0 0x2080858202d2 [(19,.s 0 0x1000028a088002 0x1080b028090 0x104010e0a82 [(26,.c 0 0x20400088010 0x22400060282 0x40a0212),(37,.s 0 0x203088010 0xa2083020880 0xa00800a0212 [(40,.s 0 0x2002088010 0x2000083028800 0x810a0212 [(45,.c 0 0x202000088000 0x2000000010 0x200000080002)])]),(45,.c 0 0xa0a088002 0x1009000a020090 0x100904000e0202),(47,.c 0 0x20809088002 0xa0089020090 0x804800e0202)]),(21,.s 0 0x1020a06b008000 0x80000a268050 0xa08001860242 [(11,.c 0 0x1000206b808002 0x800a228050 0x8401860842),(34,.s 0 0x208421008000 0x2800400220050 0x2a08001820242 [(27,.c 0 0x8008002 0x8220050 0x400020242)])]),(27,.s 0 0x102082c8408000 0x8000080680d0 0xa08040460242 [(11,.s 0 0x28248008000 0x20088460850 0x80c0020052 [(20,.c 0 0x108002 0x88120050 0xc0060852),(34,.c 0 0x488008010 0x8008028840 0x8080020052)]),(20,.c 0 0xc0108010 0x81680c0 0x80060252),(34,.c 0 0x208488008000 0x80280d0 0x208080020242)]),(33,.s 0 0x10208201008000 0x20004688d0 0x2080018202d2 [(29,.c 0 0x21408002 0x4608d0 0x201020252),(30,.c 0 0x200241008000 0x10208d0 0x200040020252)]),(34,.s 0 0x208ca5008000 0x28004000200d0 0x2a08085820242 [(11,.c 0 0xca0008010 0x8401020840 0x8081820052)]),(35,.s 0 0x228801508000 0x200005602d0 0x208003860242 [(11,.s 0 0x20800108010 0x28001560840 0x8003820052 [(30,.c 0 0x802108010 0x3120842 0x41020052)]),(30,.c 0 0x200803108000 0x21202d2 0xa00041020242),(47,.c 0 0x28801508000 0x8200005600d0 0x808001860242)]),(47,.s 0 0x1000a0e1108000 0x8000001680d0 0x808081860242 [(22,.c 0 0xa1408000 0x8000004200d0 0x800081820242)])]
private def c27_1 : Cert := .s 0 0x10022460784410 0x20c0c522740 0x2aa2252 [(7,.s 0 0x10002460d80402 0x80400520690 0x8802068a2202 [(27,.c 0 0x20440582410 0x20408520482 0x2000a0212),(35,.c 0 0x20c40582400 0xa0400520690 0x800428a0202)]),(11,.s 0 0x1000206a880102 0x880a222150 0x84008a2842 [(20,.s 0 0x2060900002 0x8800122150 0x8000822942 [(27,.c 0 0x40102002 0x8120150 0x20852)]),(22,.c 0 0x82a800002 0xa420850 0x200822052),(33,.s 0 0x28248082100 0x22008020950 0x80408a0052 [(29,.c 0 0x20000102 0x20950 0x200022052)])]),(33,.s 0 0x22060c84402 0x2020008420550 0x2008a2252 [(43,.s 0 0x20a240482400 0x2000420550 0x2080400a0142 [(14,.c 0 0x2040484102 0x8000420150 0x82000a2042)])]),(40,.s 0 0x2460484410 0x2000c0c422740 0x28a2252 [(39,.c 0 0x2420004410 0x90c0c020600 0x90002820212),(45,.s 0 0x20244a480100 0x80a022150 0x200000ca2242 [(29,.c 0 0x200422400000 0x402022150 0x200000422342)])]),(43,.s 0 0x20a444504400 0x800800722550 0xa08006022142 [(19,.c 0 0x2400084410 0x80804020502 0x8800020a2012)])]
private def c27_2 : Cert := .s 0 0x100020e0604410 0x94100440e80 0x94182200212 [(6,.s 0 0x2220e0404400 0x2024900640450 0x2204182040042 [(11,.c 0 0x100021e0200010 0x4900440840 0x4882200052)]),(8,.s 0 0x182280110 0x12202062044d00 0x10202060284612 [(35,.c 0 0x142080102 0x10200802004510 0x102000000c4e02)]),(13,.s 0 0x980682010 0x222120444c80 0x220022284412 [(49,.s 0 0x20080282410 0x2022020444480 0x2022284092 [(32,.c 0 0x20084402 0x2000100200490 0x2000102082002)])]),(19,.s 0 0x10000080084410 0x96100040e80 0x94102080212 [(35,.s 0 0x10200002084000 0x4902040890 0x2041000c0a82 [(10,.c 0 0x20100080410 0x24800040480 0x4802080012)])]),(35,.s 0 0x10208042404000 0x4902040890 0x20c100440a82 [(10,.c 0 0x20940400400 0xb4000440490 0x94142040002)])]
private def c27_3 : Cert := .s 0 0x102282c8482100 0x20408244d90 0x2084404c4e02 [(6,.s 0 0x204c0304410 0x24008540c40 0x4088200052 [(32,.s 0 0x20100104400 0x20008300450 0x108000042 [(11,.c 0 0x20100300010 0x20008100842 0x208200052),(33,.c 0 0x10000100004400 0x208000450 0x300000052),(40,.s 0 0x108004000 0x200008000050 0x200100000042 [(10,.c 0 0x100000410 0x8000440 0x52)])]),(33,.s 0 0x20048004010 0x24208440840 0x4200000052 [(10,.c 0 0x10020200400410 0x20008400442 0x40040052)]),(45,.c 0 0x10220440500000 0x20408700052 0x200008040042)]),(20,.s 0 0xc0102410 0x4108140d80 0x4180040a12 [(14,.s 0 0x40104010 0x4108140100 0x4100040212 [(13,.c 0 0x108002000 0x8144010 0x100104012)])]),(32,.c 0 0x20308002100 0x228008284d90 0x208100084e02)]
private def c27_4 : Cert := .s 0 0x10000120884002 0x2a081042021d0 0x2a08004882b42 [(10,.s 0 0x20100980402 0x20288003005d0 0x2808a04882142 [(29,.s 0 0x20120100400 0x202043025d0 0x304002142 [(40,.c 0 0x120000400 0x2008004002550 0x2008104002142)])]),(20,.s 0 0x10000120104000 0x8041021d0 0x904802342 [(11,.s 0 0x100100010 0x8800102940 0x8800802152 [(29,.s 0 0x120100000 0x100850 0x100000052 [(8,.c 0 0x20100010 0x100100900 0x100000812),(13,.c 0 0x20100002 0x100100810 0x100002802)])]),(43,.s 0 0x100104000 0xa08804102150 0xa08104002142 [(7,.c 0 0x900102000 0xa08004100090 0xa08104000002)])]),(33,.s 0 0x10208120084000 0x3000021d0 0x208200882342 [(11,.c 0 0x10000120080010 0x8300002940 0x8200882152)]),(35,.s 0 0x10200100084000 0x808900002150 0xa08000882342 [(7,.c 0 0x208900082000 0x10800100000090 0x10a08000880202),(11,.c 0 0x20100080110 0x28800002940 0x8800882052)])]
private def c27_5 : Cert := .s 0 0x10022460784410 0x2a28404542dc0 0x2a08004a82352 [(15,c27_0),(17,c27_1),(24,.s 0 0x10022461504002 0x28284007021d0 0x2808001042b42 [(19,.s 0 0x10020201082010 0x2022c01044980 0x24000c4a92 [(47,.c 0 0x10020001082110 0xa2c01044180 0x804000c4292)]),(33,.c 0 0x10022061404102 0x282004021d0 0x8201042a42),(35,.s 0 0x10028441502000 0x20c00544890 0x8001044a82 [(6,.c 0 0x10020441104002 0x20c00540850 0x800801000052),(8,.c 0 0x10000441104002 0x800c00100110 0x800001040b02),(47,.c 0 0x10028441502000 0xa0c00544090 0x88001044282)])]),(25,c27_2),(27,c27_3),(31,.s 0 0x100224e0500410 0x2828400542dc0 0x2808080802352 [(19,.c 0 0x10002480082410 0x2806400040d80 0x28040000c0a12)]),(32,c27_4),(33,.s 0 0x10022060484410 0x28200442dc0 0x8200882352 [(45,.s 0 0x10228240482100 0x220004401d0 0x20a0408c0242 [(29,.c 0 0x20400102 0x40004401d0 0x4200042242)])]),(35,.s 0 0x10020440d84402 0xa28c00502550 0xa080008c2b42 [(7,.c 0 0x20c40582400 0xa4400540490 0x840408c0202)])]
private def c27_6 : Cert := .s 0 0x400820188022 0x40a00b54a940 0x805b882142 [(17,.s 0 0x400820988022 0x40a000528940 0x82028a2142 [(21,.s 0 0x40002a208120 0xa00a02a940 0x408000a22042 [(28,.s 0 0x30000022 0x8010222140 0x8000022942 [(15,.c 0 0x10008020 0x228002 0x10020802)]),(30,.c 0 0x40000a208120 0xa028942 0x400040220042)]),(27,.s 0 0x1000824808a100 0x8428960 0x80400a0062 [(20,.c 0 0x400000108022 0x40000812a140 0x40022842)]),(28,.s 0 0x820188022 0x800012a940 0x80100a2142 [(33,.s 0 0x20088122 0x8010028900 0x82000a2802 [(6,.c 0 0x10000022 0x10020840 0x200020042)])]),(30,.s 0 0x400802108020 0x2128142 0x400040020842 [(33,.c 0 0x400200008002 0x400000020160 0x40020862)])]),(21,.s 0 0x400120208020 0x40a10904a940 0x800ba02142 [(28,.s 0 0x30008120 0x84000208900 0x84010200002 [(6,.s 0 0x20208020 0x10008840 0x10200042 [(52,.c 0 0x10200020 0x10000840 0x200042)]),(13,.c 0 0x30000022 0x10200800 0x202002)]),(30,.c 0 0xb008122 0x840000a208140 0x400041000842),(38,.s 0 0x8100028200020 0x800a009002940 0x108003a02142 [(52,.c 0 0xb200120 0x400b000940 0x4000a00042)])]),(31,.s 0 0x400080988022 0x40a00a54a940 0x805a882142 [(29,.s 0 0x100030108020 0x808054a940 0x108092002142 [(51,.s 0 0x80080a0100020 0x8000000542940 0x8082002142 [(15,.c 0 0xa0008020 0x8800 0x80000002)])]),(38,.s 0 0x8000080180022 0x800a00a502940 0x10805a882142 [(52,.s 0 0x9a000120 0x400a480940 0x4010880042 [(20,.c 0 0x80100020 0x10000000100800 0x10000000000002)])])]),(32,.s 0 0x920880022 0x8108000940 0x820a882142 [(20,.c 0 0x920100020 0x8008102940 0x8108802142)]),(33,.s 0 0x400020888022 0x40a009448940 0x8209882142 [(28,.s 0 0x20088122 0x10008010008900 0x10008200082802 [(6,.c 0 0x30008020 0x4200008840 0x4210000042)]),(30,.c 0 0x9008122 0x8400208008940 0x8400241000042),(38,.s 0 0x8000028880022 0x800a009400940 0x108201882142 [(52,.c 0 0x9080120 0x4209400940 0x4200880042)])]),(38,.s 0 0x8000820180022 0x800a00b502940 0x10805b882142 [(52,.s 0 0x81b000120 0x400b480940 0x4010880042 [(20,.s 0 0x801900022 0x4008100140 0x4001800842 [(28,.c 0 0x10100020 0x10000000100800 0x10000010000002)])])])]
private def c27_7 : Cert := .s 0 0x20802b00c120 0x280410a269140 0x2a0c101860242 [(10,.s 0 0x2170000420 0x280a000222540 0x2808152822142 [(18,.s 0 0x20200420 0x2808000042540 0x808002a02142 [(27,.c 0 0x100000200420 0x8042540 0x100008202142)]),(27,.s 0 0x100000200420 0x4108020540 0x104100220042 [(13,.s 0 0x100000420 0x8200402 0x108002002 [(17,.c 0 0x200420 0x8022400 0x222002)]),(30,.c 0 0x40200400 0x8020560 0x220062)]),(38,.s 0 0x102070000420 0x880a000202540 0x908052802142 [(52,.s 0 0x200420 0x2004000000540 0x4002a00042 [(28,.c 0 0x200420 0x10000010000400 0x10000000200002)])])]),(13,.c 0 0x2039804022 0xa086118260000 0x2884103862002),(28,.s 0 0x3000c120 0x2004000228140 0x2004010020242 [(43,.s 0 0x208010004020 0x800010220140 0xa08000020142 [(15,.s 0 0x10008020 0x808000228040 0x808010020042 [(45,.c 0 0x200000008020 0x10208000 0x200010000002)])])]),(30,.c 0 0x60000b00c120 0x800000a229342 0xe00041020242),(37,.s 0 0x50000020d120 0x6000029340 0x504002a20242 [(24,.s 0 0x108001004120 0x802001201140 0x90a000000242 [(15,.s 0 0x8001008020 0x802000208040 0x80a001000242 [(44,.c 0 0x1008020 0x2000208000 0x2001000002)])]),(43,.s 0 0x602000004020 0x80a000221140 0xe08002020142 [(15,.s 0 0x2208020 0x80a002028040 0x808000220042 [(45,.c 0 0x208020 0x202000008000 0x200000200002)])])]),(46,.c 0 0x40002a204120 0x280800a060140 0xc08000a20242)]
private def c27_8 : Cert := .s 0 0x400821809422 0x24040004294c0 0x8042078220c2 [(9,.s 0 0x2000af00c020 0x1a00000a428080 0x18200085020282 [(33,.s 0 0x2900c022 0x1a000008428080 0x18000201020282 [(38,.c 0 0x21404022 0x18200008400080 0x10200201000202)]),(35,.s 0 0x600803008020 0x18000002428080 0x18600001020282 [(14,.s 0 0x400001404020 0x804802400000 0xc04003000202 [(17,.c 0 0x404020 0x800420000 0x20202)])]),(47,.c 0 0x40002040c020 0x18400089028080 0x10000081420202)]),(14,.s 0 0x400021805022 0x2404808401040 0x804a0f802042 [(17,.s 0 0x400020405020 0x240080c021042 0x800202422042 [(23,.c 0 0x10000000c04002 0x2000800421060 0x2800200822062)])]),(27,.s 0 0x600080409420 0xc040080294c0 0xa04000420042 [(13,.c 0 0x80400422 0x14008420480 0x814200022002),(33,.s 0 0x400000409420 0x4000080294c2 0x100200420042 [(38,.c 0 0x200000401420 0x42080014c0 0x204200400042)])]),(31,.s 0 0x400080809422 0x24040004094c0 0x8040028020c2 [(29,.s 0 0x5000a0009420 0xa4000004094c0 0x81000820000c2 [(13,.c 0 0x80400422 0x8410020400480 0x410022002002)])]),(45,.s 0 0x200820009020 0x40004290c0 0x2040028200c2 [(13,.c 0 0x820c00022 0x8094000420080 0x94202822002),(33,.s 0 0x20809022 0x40004290c0 0x1042008200c2 [(43,.c 0 0x200200409000 0x210e0 0x200000420062),(51,.s 0 0x20808022 0x80000004280c0 0x80002008200c2 [(38,.c 0 0x400022 0x8200000400000 0x200200000002)])])])]
private def c27_9 : Cert := .s 0 0x208820188420 0x280001012a5c0 0x2a080000a2342 [(14,.s 0 0x30084022 0x2804810020140 0x8042000a2242 [(20,.s 0 0x30104020 0x808800122140 0x808010022242 [(52,.c 0 0x10104020 0x2004800120140 0x4010020242)]),(39,.c 0 0x30004022 0x2808810020000 0x808200020202)]),(31,.s 0 0x80a0108420 0x28040101884c0 0x280c080080242 [(8,.c 0 0x90100420 0x2804020180500 0x804030080202),(13,.c 0 0x80180422 0x10030100480 0x810020082002)]),(33,.s 0 0x20088422 0x2084010028480 0x20842000a2202 [(6,.s 0 0x20008422 0x2004010028440 0x2004200020042 [(43,.c 0 0x200200008400 0x10020460 0x200000020062)]),(8,.s 0 0x30080022 0x2084010020100 0x842000a0202 [(10,.s 0 0x20080422 0x10020500 0x2000a0102 [(52,.c 0 0x422 0x10000500 0x210000002)])])]),(52,.s 0 0x200800188420 0x20040101284c0 0x22040000a0242 [(8,.c 0 0x800180422 0x2014000120700 0x140100a0202)])]
private def c27_10 : Cert := .s 0 0x40000098d422 0x240a0001295c0 0x28082068a2142 [(9,.s 0 0x40000018c022 0x416000128280 0x142060a0202 [(8,.s 0 0x602000084020 0x2002206100100 0x600202180202 [(17,.s 0 0x2000084022 0x2012004020300 0x8102020a0202 [(20,.c 0 0x100020 0x2000120100 0x20302)])])]),(44,.s 0 0x18c422 0x20020001285c0 0x28002060a0142 [(38,.s 0 0x2184022 0x22020061001c0 0x2300204080142 [(10,.s 0 0x180422 0x20020041005c0 0x2100204080142 [(25,.c 0 0x100000000420 0x2000000400 0x100002000002)])]),(45,.s 0 0x200002188020 0x20021281c0 0x2000000a0142 [(33,.c 0 0x88122 0x20000281c0 0x1002000a0042)])]),(45,.s 0 0x208000189020 0x200012b1c0 0x2080028a2142 [(33,.c 0 0x20820008b100 0x20000211e0 0x2080008a0062)])]
private def c27_11 : Cert := .s 0 0x40002098d422 0x4041081697c0 0x8043068e2242 [(11,c27_6),(21,c27_7),(22,c27_8),(24,.s 0 0x2110d022 0x6a001492c0 0x804a41002242 [(8,.s 0 0x21084022 0x2004a01100300 0x8042401c0202 [(37,.c 0 0x1084122 0x2082001100100 0x2180200180202)]),(19,.s 0 0x1084022 0x2006801048080 0x2004a0008b202 [(47,.s 0 0x801080022 0x806001048080 0x80400008b202 [(14,.c 0 0x1084022 0x806801040000 0x8040000c3202)])]),(39,.s 0 0x8000021105020 0x8096200149080 0x94201008202 [(35,.c 0 0x8801109020 0x808000014d080 0x8088001004202)]),(49,.c 0 0x1000206110d002 0x20000001490e0 0x2100201002262)]),(28,c27_9),(30,.s 0 0x6000c010d420 0x240080c129742 0xa00242020242 [(7,.c 0 0x6008c0109420 0x8400008129682 0xa00246020202),(51,.s 0 0x2000c010c420 0x804a06108540 0xa04242000242 [(17,.c 0 0x20004010c420 0x804128742 0xa00242020242)])]),(31,.s 0 0x400080989422 0xc0a00a10b5c0 0x8080028c2342 [(29,.s 0 0x5080a0109420 0x240000014b5c0 0x2108082002142 [(9,.c 0 0x80a2108020 0x2804002148180 0x280c080040202),(51,.s 0 0x80a0108420 0x8040001485c0 0x80c082040042 [(13,.c 0 0x20100422 0x8000080140480 0x8000082002002)])]),(38,.s 0 0x80981422 0xa80a0081035c0 0x2908000882342 [(25,.s 0 0x82080122 0x18012002000580 0x10110000083602 [(6,.c 0 0x2080000420 0x2006000001440 0x2004002000042),(39,.c 0 0x8082000020 0x8012002001480 0x18000001602)]),(52,.c 0 0x80181420 0x20040081015c0 0x2004000880242)]),(49,.s 0 0x400080189420 0x240a00014b5c0 0x2008002882142 [(9,.c 0 0x400082188020 0x200a002148180 0x2408000080302)])]),(35,.s 0 0x608800189420 0xc041001695c0 0xa0c1028e0042 [(9,.s 0 0x40000218c020 0x14902168180 0x4141000e0282 [(51,.s 0 0x208802188020 0x804102168180 0xa0c1000e0202 [(14,.c 0 0x8002184020 0x804902160100 0x80c1000e0202)])]),(13,.s 0 0x984422 0x84900160480 0x8841028e2082 [(45,.c 0 0x8000800980022 0x8094100160080 0x941028a2002)]),(14,.c 0 0x408000184020 0xc04900161140 0x80c1028e0042)]),(37,c27_10),(39,.c 0 0x40002090d422 0x8494108169680 0x94306860202),(45,.s 0 0x200020189020 0x41081693c0 0x2041028e0242 [(13,.c 0 0x22980022 0x809410a160080 0x943008e2002),(33,.s 0 0x20889122 0x80041080691c0 0x1043008e0242 [(43,.s 0 0x200000089120 0x691c2 0x2002000a0042 [(32,.c 0 0x100080022 0x2001000001c0 0x200200081042)])])]),(49,.s 0 0x40002098d422 0x24041001695c0 0x43028e20c2 [(9,.s 0 0x40002218c020 0x2004102168180 0x4041000e0282 [(33,.c 0 0x40012008c022 0x2404100068180 0x20042000e0202)])])]
private def c27_12 : Cert := .s 0 0x228e85508000 0x826518560088 0xa0c18506020a [(19,.s 0 0x11400281000002 0x9c06018088088 0x8044010c820a [(17,.s 0 0x1400e02088000 0x1980241a020088 0x10c000000a020a [(26,.s 0 0x402400088000 0x10002404020088 0x104000000a028a [(51,.c 0 0x80002 0x20280 0x40a0202)])]),(25,.s 0 0x10000082088002 0x8406802008080 0x4048000c0202 [(32,.c 0 0x102080000 0xa020802000080 0x2020800080202)]),(26,.s 0 0x10022404000000 0x244000c8088 0x400408820a [(32,.c 0 0x1020104000000 0x1020000080088 0x408020a)]),(32,.c 0 0x1020a00080000 0xb020108000088 0x10008028a),(35,.c 0 0x1620c01008000 0x18244100c0088 0xe0400108020a)]),(25,.s 0 0x8608860408000 0x8422080060280 0x2280c2420202 [(32,.c 0 0x922000000 0x18000002000080 0x10000100000202),(52,.s 0 0x10200082408000 0x2020802048080 0x2220800400202 [(17,.c 0 0x400802008000 0x10000002420080 0x10400000020282)])]),(29,.s 0 0x2284a5508000 0x824510560088 0xa0c18506020a [(33,.c 0 0x9400021008002 0x9404110460088 0x430102028a),(49,.s 0 0x400521508000 0x1000490560088 0x140018102020a [(38,.c 0 0x284a1500000 0x1020410500088 0x100808100020a)])]),(30,.s 0 0x220a40108000 0x9020088120088 0x12000c002020a [(24,.s 0 0x20a01108000 0x8020040100088 0x4100020a [(48,.c 0 0x41108002 0x1000800108080 0x1000a01000202)]),(26,.c 0 0x400044108000 0x8404000128088 0x400402020a),(46,.c 0 0x400ac0100000 0xc00008120088 0x80004002020a)]),(49,.s 0 0x420701508000 0x1002a490560088 0x1040818102020a [(48,.s 0 0x10008281108000 0x2006100168080 0x200c101020202 [(22,.c 0 0x1000200408000 0x11000081020080 0x10000081420202)])]),(52,.s 0 0x20e85508000 0x24518560088 0x418506020a [(46,.c 0 0x420e80500000 0x2040c560088 0x40000006028a),(48,.s 0 0x10200285500000 0x4808548080 0x20480d008202 [(17,.c 0 0xa04508000 0x1000008520080 0x1000004020202),(32,.c 0 0xb00100000 0x1020000c100080 0x10200104000202)])])]
private def c27_13 : Cert := .s 0 0x1208e97008000 0x1b80247a000008 0x10a0a0e500020a [(17,.s 0 0x228c60588000 0x382040c520008 0x1a080400a020a [(21,.s 0 0x1000206a008002 0x980000a228008 0x180040002020a [(28,.c 0 0x30008000 0x10800010220008 0x1080000002020a)]),(25,.c 0 0x208862088000 0x2022002420000 0x22280400a0202),(28,.s 0 0x20820188002 0x10020010120008 0x100002000a020a [(40,.c 0 0x208830088000 0x2000010020008 0x2080000a020a)]),(33,.c 0 0x1020a060488000 0xa00000802800a 0x2082004a020a),(37,.c 0 0x20a000188000 0x3800004128008 0x1a080000a020a)]),(18,.s 0 0x208a87108000 0x38000221c0008 0x1a080a508020a [(21,.c 0 0x1000002b008002 0x980000a208008 0x180000104020a),(27,.s 0 0x228288008000 0x10200080c0008 0x120808008020a [(20,.c 0 0x108002 0x1000088100008 0x100008004020a)]),(41,.s 0 0x220a85008000 0x28200210c0008 0xa000a408020a [(25,.c 0 0x822088000 0x18000082040000 0x18000080080202)])]),(19,.s 0 0x1220e85008000 0x9022418080008 0x20008508020a [(25,.c 0 0x10200082088000 0xa002802008000 0xa200000080202),(49,.s 0 0x211088002 0x12000091000008 0x1000048008020a [(37,.c 0 0x2281008000 0x3002000080008 0x100008108020a),(48,.c 0 0x201088000 0x3000081000000 0x1000080080202)])]),(20,.c 0 0x100020e5108000 0x9000818108008 0x100088500020a),(21,.s 0 0x1000206b008002 0x980000a208008 0x180040100020a [(28,.c 0 0x30008000 0x10800010200008 0x1080000000020a)]),(22,.c 0 0x200a8f008000 0x380002b400008 0x1a000a400020a)]
private def c27_14 : Cert := .s 0 0x11002472684000 0x3804d1e060108 0x8041006e020a [(7,c27_12),(15,c27_13),(20,.s 0 0x1060a0e1104000 0x2c0490c160108 0xa0c18106020a [(28,.s 0 0x10000030104000 0x8880120108 0x809002020a [(45,.c 0 0x830100000 0x4000120108 0x401002020a)])]),(24,.s 0 0x22061084102 0x2024801640108 0x4e0028020a [(39,.s 0 0x9002021004002 0x9004800240008 0x4e0120020a [(40,.c 0 0x100a421004000 0x3004c00040008 0xc00104020a)]),(47,.c 0 0x10022461404002 0x8020c00680100 0x80000012c0202),(48,.c 0 0x10002061084102 0x3000801640100 0x1000a00280202)]),(31,.s 0 0x1100a4f2000000 0x380441a080108 0x80c08008020a [(18,.s 0 0x1000808a080100 0x380002a040108 0x180802008020a [(41,.s 0 0x1040008a080000 0x80002a040008 0xc0002008020a [(51,.c 0 0x82080002 0x8800022000008 0x8000200c020a)])]),(22,.c 0 0x11000082400000 0xb80002a000008 0x80002040020a),(41,.s 0 0x10400082000000 0x880603a080008 0xc0402008020a [(30,.c 0 0x200c0000000 0xa82000a000008 0x80008200020a)])]),(33,.s 0 0x19402070084002 0x9404118060108 0x43000e020a [(22,.c 0 0x11200020404000 0xb00000802000a 0x20020042020a)]),(39,.s 0 0x120a432004000 0x3804d1e060008 0xa0c10006020a [(21,.c 0 0x1402422204000 0x900451a060008 0x40410026020a)]),(41,.s 0 0x10402072284000 0x80491e060008 0xc041002e020a [(51,.s 0 0x8000060084000 0x8804904260008 0x8041000e020a [(25,.c 0 0x8000060084000 0x8004900260200 0x41020e0202)])]),(45,.s 0 0x9002070680000 0x9014918060300 0x141026e0202 [(3,.s 0 0x202548480100 0x4808260108 0x2040004e020a [(28,.c 0 0x10200030080000 0x810220108 0x2000000a030a),(29,.s 0 0x200520400000 0x8000500620108 0x20000002030a [(18,.c 0 0x200020000100 0x240108 0x20000020020a)])]),(34,.c 0 0x828080102 0x8014008220100 0x144000a0202)])]
private def c27_15 : Cert := .s 0 0x40255b200000 0x801b062948 0x408000a2214a [(15,.s 0 0x1000206b808002 0x800800a228048 0x840186084a [(28,.s 0 0x30208000 0x8010020848 0x800022004a [(52,.c 0 0x20000208000 0x2000002084a 0x1022004a)]),(44,.c 0 0x10002b208000 0x200b06084a 0x10040022004a),(48,.s 0 0x10002068208000 0x8009068840 0x8001a20042 [(43,.s 0 0x1000000208000 0x100a001060840 0x8001220042 [(30,.c 0 0x40208000 0x1000000008800 0x1000000200002)])])]),(29,.s 0 0x433000002 0x8412222148 0x800106294a [(32,.s 0 0x120000002 0x8008102202148 0x800200294a [(44,.c 0 0x100022200100 0x102000948 0x10010020004a)]),(38,.s 0 0x1020421000002 0x9028402202148 0x800300294a [(28,.s 0 0x30200000 0x8010002948 0x800020214a [(41,.c 0 0x20020200000 0x20010000800 0x10200002)]),(44,.c 0 0x120021200100 0x2000100094a 0x10040220004a)]),(41,.s 0 0x20021200000 0x20001062848 0x222204a [(28,.c 0 0x30200000 0x10022848 0x22204a)])]),(38,.s 0 0x10022049800102 0x802800b202148 0x840280284a [(28,.s 0 0x10000010202000 0x8010000948 0x800020014a [(41,.c 0 0x10000010202000 0x4010000848 0x400020004a)]),(44,.c 0 0x122409200100 0x20009000948 0x10000220004a),(48,.c 0 0x11000040202000 0x100a009000940 0x8009a00142)]),(41,.s 0 0x420049202000 0x22109060848 0x400102a2004a [(28,.c 0 0x10000010202000 0x10020848 0x22004a)]),(48,.s 0 0x1002140200000 0x1008001062940 0x8001a22142 [(27,.s 0 0x10000048202100 0x108060940 0x100220042 [(39,.c 0 0x108000002 0x1000008220000 0x1000000060802)])])]
private def c27_16 : Cert := .s 0 0x8000021108002 0x8008080562948 0x100849302214a [(32,.s 0 0x20120100000 0x28000102948 0x810200214a [(33,.s 0 0x20020000102 0x20100000948 0x30000204a [(39,.c 0 0x120000002 0x8100000808 0x820000000a)]),(48,.s 0 0x120100000 0x8000102940 0x8100002142 [(40,.c 0 0x1000120000000 0x1008000002940 0x8100002142)])]),(33,.s 0 0x9400031008002 0x9404010460848 0x10420102204a [(8,.c 0 0x9000031000002 0x9000010060908 0x10020102010a)]),(41,.s 0 0x20031008000 0x20081062848 0x9202204a [(38,.s 0 0x120031000000 0x20081002848 0x10009200204a [(51,.s 0 0x20021000002 0x8020081002048 0x8000284a [(25,.c 0 0x20020000000 0x8020000000800 0x8000002000002)])])]),(44,.c 0 0x423108002 0x482560948 0x10008102014a)]
private def c27_17 : Cert := .s 0 0x420f1110a000 0x2a480560948 0x40819382014a [(19,.s 0 0x20a0908a102 0x22189060908 0x10005920a000a [(38,.c 0 0x20a89082102 0x26009000908 0x100441208000a),(46,.c 0 0x420a88082100 0x2200806090a 0x4004020a000a)]),(21,c27_15),(27,.s 0 0x101082c800a100 0x846894a 0x110844002004a [(20,.s 0 0x1000008010a002 0x4108128148 0x414006084a [(39,.s 0 0x400180108002 0x1400008128008 0x100000006080a [(38,.s 0 0x80100002 0x8008100008 0x800000080a [(48,.c 0 0x8000100000 0x4008100800 0xc000000802)])])]),(32,.s 0 0x20308002100 0x1020008000948 0x100010000004a [(39,.s 0 0x8108000000 0x1000008000808 0x100800000000a [(33,.c 0 0x308000000 0x1000008000808 0x100010000000a)])]),(41,.s 0 0x1050028800a000 0x4008068848 0x50400002004a [(30,.c 0 0x20208008002 0x20088020848 0xc002004a)])]),(29,c27_16),(30,.s 0 0x8400a01108002 0x9400080120148 0x10000c102084a [(25,.s 0 0x8400840008000 0x8400080020940 0xc2020142 [(38,.c 0 0x20880000102 0x24002000940 0x4042000042)]),(38,.s 0 0x8000a81100002 0x9000000100148 0x100004100084a [(41,.c 0 0x20ac1000000 0x24001000848 0x404000004a)])]),(38,.s 0 0x18000281902002 0x800a800500948 0x1008c1380014a [(41,.c 0 0x20a91002000 0x26001000848 0x401280004a),(44,.c 0 0xe83100002 0x2402500948 0x10000100014a)]),(48,.s 0 0xa8190a002 0xa000568940 0x1008001820142 [(32,.c 0 0x100900002 0x8a00102940 0x1008a00802142)])]
private def c27_18 : Cert := .s 0 0x22a4e5504000 0x24d007610c8 0x20c1878600ca [(19,.s 0 0x22409084002 0x24909061088 0x8043060e008a [(31,.s 0 0x10000080081002 0x80600a001088 0x8044020c000a [(40,.c 0 0x10000080081002 0x2002008041008 0x24020c000a)]),(45,.s 0 0x220608080000 0x24908061088 0x2041020e008a [(37,.c 0 0x200200081000 0x6000021088 0x2040020a000a)]),(49,.s 0 0x10002101084002 0x4101061088 0x46020e008a [(40,.c 0 0x2403084002 0x2004103060008 0x41000a100a)])]),(27,.s 0 0x2284c8004000 0x241082610c8 0x20c1800600ca [(20,.c 0 0x80105002 0x41081210c8 0x414006004a),(22,.c 0 0x10200080405000 0x80210ca 0x20020042004a),(33,.c 0 0x10000040005002 0x41080610c8 0x430006004a)]),(33,.s 0 0x10002061c04002 0x41004610c8 0x43018600ca [(43,.s 0 0x20a301400000 0x61004610c8 0x20c0010600ca [(14,.s 0 0x22041004002 0x28000460048 0x820102104a [(32,.c 0 0x100004002 0x8100001048 0x820000004a)]),(30,.c 0 0x220241000000 0x200010210c8 0x2000400200ca)])]),(47,.s 0 0x224e1504000 0x24d007610c0 0x41818600c2 [(43,.s 0 0xa4c1504000 0x804900761040 0x80c181060042 [(7,.c 0 0x2a5c1500000 0xa0800561080 0x88081060082)])]),(49,.s 0 0x100024e1504000 0x45007610c8 0x41838600ca [(40,.s 0 0x10002061805002 0x2008080461048 0x848382004a [(32,.c 0 0x120005000 0x2008000001048 0x810280004a)])])]
private def c27_19 : Cert := .s 0 0x228ca5508000 0x224105600ca 0x1a0808702004a [(19,.s 0 0x20a09088002 0x1022099060088 0x18000860a000a [(34,.s 0 0x80088002 0xa19080c028080 0x81904000a0082 [(3,.s 0 0x200400088000 0x200080c028088 0x2000000a008a [(24,.c 0 0x801088002 0x2000001000088 0x40008008a),(31,.c 0 0x80088002 0x2000008008088 0x40008008a)]),(24,.c 0 0x801088002 0x2800001000080 0x2800400080002)]),(45,.c 0 0x220a08088000 0x1022018060088 0x12000020a000a),(49,.s 0 0x203088002 0x10002093060088 0x111000800a000a [(40,.s 0 0x2010088000 0x3002090060008 0x10000820a000a [(24,.c 0 0x1088002 0x2002001040008 0x100200008000a)])])]),(21,.s 0 0x1000206b808002 0x980000a228048 0x180041186004a [(43,.s 0 0x20a443008000 0x800002268048 0xa0800106004a [(28,.c 0 0x208010008000 0x800010220048 0xa0800002004a),(48,.s 0 0x20a041008000 0x1000000228040 0x1208001020042 [(18,.c 0 0x1000001008002 0x1208000200040 0x208001040042)])]),(44,.c 0 0x120029208000 0x2200906004a 0x10040222004a)]),(23,.s 0 0x228e80508000 0x18224005600c8 0x1a0808082004a [(49,.s 0 0x28680108000 0x30204005600c8 0x10080808200ca [(37,.s 0 0x280108000 0x10020001200c8 0x100008082004a [(40,.c 0 0xa080008000 0x3002000020048 0x100808082004a)])])]),(27,.s 0 0x228680508000 0x8204085600c8 0xa0808006004a [(30,.c 0 0x220240108000 0x10200881200c8 0x12000c002004a),(48,.s 0 0x208208408000 0x10000880600c0 0x1208080420042 [(20,.c 0 0x108002 0x10000881200c0 0x1000080060042)])]),(30,.s 0 0xa83108002 0xb0000021280c8 0x18000410200ca [(26,.c 0 0x40108002 0x90000001280c8 0x100000402004a),(45,.c 0 0x200a42108000 0x90000021200c8 0x120004002004a)]),(33,.s 0 0x10002021008002 0x10000104680c8 0x11002010200ca [(43,.c 0 0x208201408000 0x10020104600c8 0x120800102004a),(51,.c 0 0x21408002 0x80000004600c8 0x20106004a)]),(49,.s 0 0x284a1108000 0x30204005600c8 0x10080830200ca [(28,.s 0 0x100000a0108000 0x101280c8 0x8002004a [(40,.c 0 0x80b0008000 0x2000010020048 0x808002004a)]),(37,.s 0 0xa083108000 0x30000021280c8 0x10080810200ca [(41,.c 0 0x100083008000 0x20030200c8 0x10008002004a)])])]
private def c27_20 : Cert := .s 0 0x10122460200400 0x8828418022548 0x908002a2214a [(18,.s 0 0x10020020200400 0x2828000042548 0x808002a0214a [(27,.s 0 0x10120000202400 0x2000800054a 0x10000024004a [(39,.c 0 0x402 0x1000008200408 0x100000024000a)]),(43,.s 0 0x202400 0x808000040548 0x80800220014a [(48,.s 0 0x2402 0x240440 0x1000000040042 [(8,.c 0 0x402 0x1000000200500 0x1000000240002),(39,.c 0 0x8000000400 0x1000000240400 0x1008000200002)])])]),(32,.s 0 0x20100200400 0x2828008002548 0x808002a0214a [(29,.s 0 0x20120000400 0x2828000202540 0x2808102002142 [(3,.s 0 0x120000400 0x800000020044a 0x10010000204a [(8,.c 0 0x20200400 0x100000508 0x10020000a)])]),(48,.c 0 0x100800402 0x2008008202540 0x3008008802142)]),(48,.s 0 0x10002060800402 0x8000222540 0x1008000822142 [(27,.s 0 0x10000040202400 0x4008020540 0x4000220042 [(39,.s 0 0x200400 0x1000008020400 0x1000000220002 [(38,.c 0 0x8000000400 0x1000008200400 0x1008000200002)])])])]
private def c27_21 : Cert := .s 0 0x10022069804102 0x8024109260148 0x100451286004a [(10,c27_20),(13,.s 0 0x1402031804002 0x9404110260008 0x80410386200a [(27,.s 0 0x1420400202000 0x1024508060008 0x40410026000a [(14,.c 0 0x20408004002 0x24108260008 0x80410006200a)]),(34,.c 0 0x600421004000 0x8800400222008 0xe0000182200a),(45,.s 0 0x1200010002000 0x9004110260008 0x20410286000a [(29,.c 0 0x1000032000002 0x9004112260008 0x410006200a),(37,.c 0 0x1222000000000 0x1020000222008 0x20000282200a)])]),(43,.s 0 0x160a451004000 0x1c04110260048 0xa0c10306004a [(8,.s 0 0x1602453004000 0x1800012220108 0xe0000102010a [(18,.s 0 0x400003204100 0x1800003040108 0x1c0000020000a [(45,.c 0 0x200002000100 0x1000002240108 0x120000020000a)]),(32,.s 0 0x200100004000 0x1000100200108 0x120000220000a [(47,.c 0 0x4102 0x100200100 0x800100000002)])])]),(44,.s 0 0x10202b004100 0x80410b260148 0x90410006004a [(34,.s 0 0x100409004100 0x4009220148 0x10400002004a [(29,.s 0 0x100420204000 0x4400020148 0x10400022004a [(24,.c 0 0x100021004100 0x120014a 0x10040000004a)])])]),(46,.c 0 0x10402462204000 0x80040a060148 0xc00000a6004a)]
private def c27_22 : Cert := .s 0 0x10020020184402 0x280901205c8 0x8082800a214a [(35,.s 0 0x228800182400 0x8240101204c8 0xa0c0000a004a [(8,.s 0 0x10200010084000 0x800810020108 0xa000000a000a [(10,.c 0 0x800180402 0x10800000120508 0x108000100a000a),(20,.s 0 0x10000010104000 0x800800120108 0x80001002000a [(45,.c 0 0x10200000100000 0x80012010a 0x20001002000a)])]),(14,.c 0 0x10020000184002 0x828800122048 0x8080100a204a)]),(40,.s 0 0x10000020084402 0x2008080022548 0x80900a204a [(45,.c 0 0x10208020080100 0x10022148 0x2080000a204a)]),(45,.s 0 0x10228200182000 0x200101201c8 0x2080000a014a [(29,.s 0 0x20100002 0x40101200c8 0x420002204a [(8,.s 0 0x30100000 0x4000120108 0x401002000a [(33,.c 0 0x30000002 0x4010020108 0x420002000a)])])])]
private def c27_23 : Cert := .s 0 0x10022460d80402 0xa028488502548 0x180808288214a [(7,.s 0 0x101284c0502400 0x9822428580488 0x190806288000a [(18,.s 0 0x10508080102400 0x1c000201c0488 0x190802288000a [(27,.c 0 0x10020080182402 0x28008100488 0x8080000c000a),(51,.c 0 0x28080182400 0x820020140488 0x80802288000a)]),(46,.s 0 0x10400480582000 0x80a448500088 0xc0804288000a [(29,.c 0 0x420420500000 0x20480502088 0x40008200200a)])]),(18,.s 0 0x10020020980402 0x2028080142548 0x180808288214a [(27,.s 0 0x10020080182402 0x1020008100548 0x18000000c004a [(39,.s 0 0x8088000000 0x410008140400 0x418000100402 [(3,.c 0 0x80100402 0x8008100408 0x800004000a)])]),(43,.c 0 0x400080182402 0x408000140548 0x180800208014a)]),(43,.s 0 0x402440180402 0x408080502548 0x180808208204a [(41,.c 0 0x4000c0082400 0xc06000000448 0x80404208004a)]),(44,.c 0 0x1224a0500400 0x2020408580548 0x10008208004a)]
private def c27_24 : Cert := .s 0 0x8402020904002 0x849490c160080 0x94702860082 [(3,.s 0 0x20a420104400 0x2004d0c160488 0x20c10086008a [(33,.s 0 0x402020804402 0x8404108060488 0x430086000a [(43,.s 0 0x60a000004400 0x40000006048a 0x20820002000a [(32,.s 0 0x208200000400 0x100000488 0x20810000000a [(14,.c 0 0x100004002 0x8100000008 0x820000000a)])])]),(46,.s 0 0x40a400104000 0x240080c160088 0x800086008a [(29,.c 0 0x8424104000 0x2000400160088 0x800402008a)])]),(10,.s 0 0xac24100400 0xa094508160480 0x9c106860082 [(33,.s 0 0x8200000400 0x2086108060480 0x208c100860002 [(29,.s 0 0x20000402 0x8004100060480 0x4300060002 [(48,.s 0 0x20000402 0x1000000060480 0x1000200020082 [(32,.c 0 0x120000400 0x8200000400 0x8300000002),(38,.c 0 0x8020000400 0x4200000400 0xc200000002)])])])]),(48,.s 0 0x20a020104000 0x209490c160080 0x29c100860082 [(33,.c 0 0x1002020804002 0x1084108060080 0x84300860002)])]
private def c27_25 : Cert := .s 0 0x222460580000 0x24d085601c8 0x2041428e00ca [(13,.s 0 0x220e00582000 0x26508560088 0x2041028e000a [(29,.s 0 0x420500002 0x8004500560088 0x430206200a [(40,.s 0 0x9200020000000 0x900000046000a 0x20000202200a [(32,.c 0 0x200100002000 0x1000120000008 0x120002200000a),(34,.c 0 0x200420000000 0x8000400022008 0x20000002200a)]),(48,.s 0 0x1000020000002 0x1004100460080 0x4300022082 [(20,.s 0 0x20100002 0x1000000160080 0x1000000022002 [(32,.c 0 0x120100000 0x200000102000 0x200100002002),(38,.c 0 0x20100002 0x200000102000 0x1200000002002)])])]),(48,.c 0 0x200a00582000 0x96108560080 0x2941008e0002)]),(33,.s 0 0x1220240480000 0x10241080601c8 0x204140ce004a [(29,.c 0 0x9000020000002 0x90041004601c8 0x1043000600ca),(37,.s 0 0x220200080100 0x260000201c8 0x2040008a004a [(48,.c 0 0x200200080100 0x10020000201c0 0x12000008a0042)])]),(48,.s 0 0x10202060580000 0x94908560180 0x2941008e0082 [(6,.s 0 0x1202060400000 0x1004908060040 0x204100c60042 [(20,.s 0 0x10202060100000 0x4908160040 0x204100860042 [(43,.s 0 0x202840100000 0x1000000160040 0x1200040020042 [(32,.c 0 0x200100100000 0x1000000100040 0x1200000000042)])])])])]
private def r27_0 : Cert := .s 0 0x22460d84402 0x2024d0c5605c8 0x8043028e20ca [(4,c27_5),(5,c27_11),(9,c27_14),(11,c27_17),(12,c27_18),(15,c27_19),(21,c27_21),(24,.s 0 0x22461504002 0x2024c005401c8 0x8042010420ca [(19,.s 0 0x22401084002 0x2024801040188 0x8042000c208a [(48,.c 0 0x10000201082002 0x2002801044180 0x10020000c4082)]),(39,.s 0 0x8002021104002 0x8094800140080 0x1094401040082 [(3,.s 0 0x8008601100000 0xa002020144088 0xa02100408a [(35,.c 0 0x8008401104000 0x8000800140088 0x880100000a)]),(33,.c 0 0x9002021004002 0x9008000040080 0x8201000002)]),(48,.s 0 0x10002061504002 0x2094800540180 0x94201042082 [(6,.c 0 0x10002061104002 0x3000800540040 0x1000a01000042)])]),(28,c27_22),(31,c27_23),(39,c27_24),(45,c27_25),(46,.s 0 0x10022460d84002 0x2020c0c5601c8 0x8002028e20ca [(43,.s 0 0x402440184002 0x4008041601c8 0x8002020e20ca [(22,.s 0 0x400000004002 0x4000004200c8 0x8002060220ca [(35,.s 0 0x400000404000 0x800800422048 0xc0000202204a [(7,.c 0 0x400800402000 0x800000420088 0xc0000202000a)])])])]),(48,.s 0 0x10002060d84402 0x209490c560580 0x943008e2082 [(6,.s 0 0x2060d04402 0x200490c560440 0x1004100860042 [(33,.s 0 0x10002060c04402 0x2004108460440 0x2004300860042 [(43,.s 0 0x2040004402 0x1000000460440 0x1000200020042 [(32,.s 0 0x300000400 0x1000000000440 0x1000100000042 [(14,.c 0 0x100004002 0x1000100000040 0x1000200000042)])])])])])]
private def c27_26 : Cert := .s 0 0x408860188020 0x441000728804 0x82420a2804 [(8,.s 0 0x20400022380004 0x80a120924 0x4010502a0820 [(23,.s 0 0x20000800900024 0x120904 0x20001200820800 [(21,.c 0 0x200024 0x20904 0xa20800)]),(33,.c 0 0x400070080020 0x400018020904 0x1002400a0804)]),(23,.s 0 0x8a0010a004 0x41000720824 0x8000820820 [(53,.c 0 0x20000800900024 0x8000720804 0x20008200822800)]),(27,.s 0 0x20008040588004 0x40008120824 0x92404a0820 [(13,.c 0 0x20001000780004 0x40008120824 0x2006a2820),(21,.c 0 0x20400000208004 0x8020024 0x400040220820)]),(28,.s 0 0x8820188004 0x10120824 0x82000a2820 [(21,.s 0 0x30000024 0x8000222004 0x8010022800 [(15,.c 0 0x10008004 0x220024 0x10020820)]),(40,.s 0 0x20000820080024 0x8000022804 0x200080100a2000 [(15,.c 0 0x8004 0x20824 0x10020020)])]),(53,.c 0 0x20008062580004 0x802320824 0x82404a2820)]
private def c27_27 : Cert := .s 0 0x8a8310a004 0x4002a180924 0x1080f1880820 [(6,.s 0 0x20041822108004 0x83520864 0x201410d1820060 [(21,.s 0 0x40002a208020 0xb028844 0x500051a20044 [(32,.s 0 0x122000024 0xa200044 0x108000840 [(23,.c 0 0x200024 0x100000844 0x100a00040)])]),(27,.s 0 0x1300508004 0x40088120064 0x11c0420860 [(38,.c 0 0x1000c0100024 0x4008500844 0x105248000040),(53,.s 0 0x40100024 0x20000008500844 0x20000248000040 [(17,.c 0 0x24 0x8020044 0x20840)])]),(32,.c 0 0x922100024 0x202100844 0x100300800040),(33,.s 0 0x400070808020 0x400001428844 0x100251820044 [(38,.c 0 0x40021000024 0x201400844 0x140250800040)]),(46,.c 0 0x401860100020 0x400080520844 0x10c2820044)]),(17,c27_26),(21,.s 0 0x400023200024 0x800b002904 0x508058a02100 [(15,.c 0 0x23200024 0x8000b008804 0x80058a08000),(32,.s 0 0x122000024 0x800a202104 0x8108002900 [(23,.s 0 0x100000024 0xa00104 0x100800900 [(13,.c 0 0x800024 0x100200804 0x100802800)])])]),(22,.c 0 0x20000883800024 0x8002b408804 0x2018022880a000),(32,.s 0 0x922100024 0x4800a180904 0x8300082800 [(23,.c 0 0x900100024 0x8200102904 0x8300802100)]),(36,.s 0 0x8023100024 0x8000a908904 0x89009808100 [(13,.s 0 0x400022180024 0xb102804 0x401009082000 [(23,.c 0 0x900024 0x1000100804 0x1000802000)]),(19,.c 0 0x1003000024 0x40400b088104 0x405000088800),(44,.c 0 0x1023000024 0x400b108104 0x5000108800)]),(46,.c 0 0x88c2180024 0xc002a900904 0xc8268882100),(53,.s 0 0x20000822180024 0x800b102904 0x20008059882100 [(33,.c 0 0x71800024 0x8009080904 0x108250882800)])]
private def c27_28 : Cert := .s 0 0x171004424 0x2808001223544 0x2808152832140 [(9,.s 0 0x400023204024 0x410b030304 0x404150220200 [(15,.c 0 0x802b008020 0xa228204 0x8051020204),(50,.s 0 0x8063004024 0x400b200104 0xc040200200 [(17,.c 0 0x62204004 0xa020324 0x4000000220220),(32,.c 0 0x22204024 0x10a000304 0x4000100200200)]),(53,.c 0 0x20000023200004 0xb020324 0x50220220)]),(15,.s 0 0x20802b008020 0x80000a228044 0xb08051820044 [(50,.s 0 0x8063008004 0x3220064 0x4008040020060 [(23,.c 0 0x4000000008004 0x220064 0x4000000820060),(27,.c 0 0x4000008008020 0x8228044 0x4000040020044)])]),(27,.s 0 0x204424 0x804108030544 0x904100223040 [(30,.s 0 0x204424 0x4008030544 0x804040220040 [(12,.c 0 0x200008004020 0x8221044 0xa00040020044)]),(39,.s 0 0x400000204424 0x4108030404 0x4404100221000 [(53,.c 0 0x200424 0x808008020404 0x808000221000)])]),(38,.s 0 0x100071004424 0xa08001203544 0xb08052812140 [(50,.c 0 0x4000021004424 0x8003202544 0x4008042802140)]),(43,.s 0 0x151004424 0x80001231504 0x880152032100 [(6,.s 0 0x151004424 0x4800001221444 0x4800152030040 [(45,.c 0 0x200150000020 0x110221044 0x200042030044),(46,.c 0 0x400002204024 0x2030044 0xc00040220040)]),(39,.s 0 0x20400101004424 0x80001231404 0x20480112030000 [(50,.c 0 0x4000001004424 0x80101220404 0x4080102020000)])]),(44,.c 0 0x100021204424 0x2000101030544 0x2900102220040)]
private def c27_29 : Cert := .s 0 0x20001b8010a404 0x400005205e4 0x200011808300e0 [(12,.s 0 0x20040080904024 0x49001210c4 0x200453008200c0 [(22,.s 0 0x20000880800024 0x20000004200c4 0x200002008210c0 [(14,.c 0 0xc04020 0x2000800420044 0x200821044),(45,.c 0 0x200a00400004 0x210e4 0x200000c200e0)]),(40,.s 0 0x20001180004024 0x2008800021044 0x22009100820040 [(45,.c 0 0x209100000004 0x800021064 0x208000820060)])]),(14,.s 0 0x1100504024 0x2808800122144 0x809100c22040 [(33,.s 0 0x40000804024 0x2004100420144 0x44300822040 [(39,.s 0 0x804024 0x4004100020004 0x4300820000 [(46,.c 0 0x804024 0x400000000004 0x400200800000)])]),(42,.c 0 0x40000904024 0x2000900120044 0x840100822040),(50,.s 0 0x100504024 0x4008800102144 0x8900c02140 [(17,.s 0 0x8000504024 0x10800122104 0x18000c22000 [(6,.c 0 0x4024 0x20044 0x820040)])])]),(38,.s 0 0x208a80502404 0x20400001105e4 0x2208000c00060 [(36,.c 0 0x1000100424 0x22080001025c4 0x2209000802040),(50,.s 0 0x8880500424 0x4000000900584 0x8200c02180 [(6,.c 0 0x4000880100424 0x200500444 0x4000200800040)])]),(40,.s 0 0x24200880000424 0x2009000422544 0x26208000832140 [(15,.s 0 0x208800408004 0x6000080020064 0x208080c20060 [(36,.c 0 0x208000008004 0x2001000020064 0x2208000820060)]),(32,.c 0 0x900000424 0x6208000012544 0x2208100802140)]),(46,.s 0 0x400a80102004 0x410005200e4 0x4000008300e0 [(8,.c 0 0x880900024 0x2800000120104 0x801200820000)]),(50,.s 0 0x880900424 0x1005205c4 0x3008220c0 [(15,.c 0 0x8a00508004 0x801200e4 0x8080c20060),(39,.c 0 0x880900424 0x4000100120484 0x300820080)])]
private def c27_30 : Cert := .s 0 0x2000806059c004 0x20008011001e4 0x1082414832e0 [(36,.s 0 0x1021004024 0x28080010801c4 0x2909000083240 [(15,.s 0 0x8021100024 0x2800000188084 0x2809001088200 [(6,.c 0 0x21108004 0x2001000100064 0x2800001000060)]),(20,.s 0 0x8021104024 0x81000100184 0x188001003380 [(6,.c 0 0x21104024 0x2804000101044 0x2805001000040)])]),(42,.s 0 0x861080024 0xc000110c004 0x18024018f200 [(6,.c 0 0x4002110c020 0x800a00109044 0x940241000044)]),(47,.s 0 0x8861480024 0x2008000111c184 0x2018804058f200 [(6,.s 0 0x2000002051c004 0x801101064 0x100041400060 [(43,.c 0 0x51c004 0x801101064 0x800041400060)])]),(50,.s 0 0x8061484024 0x94801108104 0x9c24058a200 [(6,.s 0 0x61404024 0x4000801000044 0xa40400040 [(15,.c 0 0x860508004 0x4000001100064 0x241400060),(20,.c 0 0x21104024 0x4000800100044 0x4000041000040)]),(7,.c 0 0x8861480024 0x84001108084 0x8c24058a200)])]
private def c27_31 : Cert := .s 0 0x2020802019c404 0x901206e4 0xa082800a2260 [(8,.s 0 0x20200020184424 0x2080880120704 0x202800900a0200 [(33,.c 0 0x20200020084424 0x10020504 0x202002000a0300)]),(35,.s 0 0x2020800019c404 0x8101006e4 0xa08800082260 [(17,.s 0 0x20200800180424 0x8080101204c4 0x20a080000a2240 [(14,.s 0 0x8000184024 0x800800122044 0x8080100a2040 [(9,.c 0 0x10004024 0x800020004 0x10020200)]),(15,.c 0 0x208800188004 0x101202e4 0xa080000a0260),(16,.s 0 0x208800180424 0x800000130444 0xa080100a0040 [(9,.c 0 0x810000024 0x30004 0x10020200)])]),(42,.s 0 0x200800180424 0x804010100444 0xa04000082240 [(14,.c 0 0x10104024 0x804800180044 0x804010082240),(15,.c 0 0x200800188004 0x10100264 0xa00000080260)])]),(42,.s 0 0x200020184424 0x2804010120444 0x2a042000a2240 [(15,.s 0 0x200020188004 0x90120264 0xa002800a0260 [(49,.s 0 0xa0100024 0x2000010188004 0x2000280088200 [(6,.c 0 0x8004 0x2000010000064 0x2000000000060),(17,.c 0 0x8004 0x2000010020024 0x2000000020020)])]),(31,.c 0 0xa0100424 0x2804010180444 0x2804080082240)]),(49,.s 0 0x200080a011c404 0x20000101204e4 0x2008280022260 [(19,.s 0 0x20000080084424 0x10010020484 0x200102000a2200 [(15,.c 0 0x80088020 0x10010028084 0x102000a0204),(16,.s 0 0x80080424 0x10000030604 0x100100a0200 [(33,.c 0 0x80024 0x10010004 0x210080000)])])])]
private def c27_32 : Cert := .s 0 0x208020184424 0x28401081105c4 0x2a08300083240 [(25,.s 0 0x4200022084024 0x20009020001c4 0x43001000832c0 [(10,.s 0 0x920000424 0x60400000905c4 0x6000102082040 [(39,.c 0 0x4000820000424 0x90100010484 0x4090102000000)]),(16,.c 0 0x208822080024 0x2000102010044 0x2208100080240),(39,.c 0 0x4000022004024 0x90902001084 0x4090100000280)]),(26,.s 0 0x8020184424 0x1041005c4 0x1081000832c0 [(16,.c 0 0x8020180424 0x100110644 0x8104080240)]),(35,.s 0 0x900100424 0xa480001905c4 0xa08100083240 [(14,.s 0 0x100104024 0x4800800181144 0x4900100082240 [(39,.c 0 0x4000000104024 0x90900101004 0x4090100000200)]),(50,.s 0 0x8800180424 0x90100100584 0x98100082200 [(6,.c 0 0x900100424 0x4000000100444 0x100000040)])]),(50,.s 0 0x8020184424 0x90108100584 0x98300082200 [(6,.c 0 0x120104424 0x4000008100444 0x4000300000040)])]
private def c27_33 : Cert := .s 0 0x608840589420 0x4400001397c4 0xa080424a2244 [(14,.s 0 0x8042584024 0xd0802121304 0x8d80404a2200 [(6,.s 0 0x40002504024 0x4800802121044 0x4940040420040 [(46,.c 0 0x400040504020 0x400800120044 0x800042420044)]),(38,.c 0 0x4040002104024 0x808842581104 0x4948040482200)]),(44,.s 0 0x20200800180424 0x440005205c4 0x20a040020a00c0 [(15,.c 0 0x200802588004 0x400021200e4 0xa000004a0060),(16,.c 0 0x200800580424 0x4000130444 0xa040024a0040)]),(50,.s 0 0x8840580424 0x94000120784 0x9c0424a2200 [(6,.c 0 0x840508404 0x4000000120464 0x42420060),(15,.c 0 0x8842588004 0x21202a4 0x40080404a0220)]),(53,.s 0 0x8840580424 0x10000121784 0x8180424a3200 [(6,.c 0 0x20000040500404 0x800121464 0x800042420060)])]
private def c27_34 : Cert := .s 0 0x600022184024 0x280800a1221c4 0x2e090000a2240 [(10,.s 0 0x1020100424 0x20040081205c4 0x2805002022040 [(19,.s 0 0x1000000424 0x2004008080584 0x2805002082000 [(17,.c 0 0x1000080404 0x20000080205a4 0x28000020a2020)]),(39,.c 0 0x1020100424 0x2008008120484 0x2809002020000)]),(12,.s 0 0x1022104024 0x280800a1200c4 0x2809000021040 [(19,.s 0 0x200002084024 0x1000a021084 0x2110000a1000 [(47,.c 0 0x85020 0x800008021084 0x8010000a0004)]),(45,.s 0 0x208022100024 0x21210c4 0x2090000200c0 [(27,.c 0 0x209000100004 0x81200e4 0x208000021060)])]),(15,.s 0 0x208022188004 0x200000a1200e4 0x22090000a0260 [(47,.c 0 0x8020188020 0x8000081280c4 0x8090000a0244)]),(38,.c 0 0x1022104024 0x2a0800a1801c4 0x2b09000082240)]
private def c27_35 : Cert := .s 0 0x400002018c404 0x881207e4 0x40002820a2260 [(22,.s 0 0x20404424 0x40000080204c4 0x4000202422040 [(9,.s 0 0x82404024 0x1402a008084 0x14220408200 [(17,.c 0 0x2240c020 0x1000a028084 0x10200420204)]),(15,.s 0 0x22408004 0x8a0200e4 0x4000080420060 [(33,.c 0 0x4000028008020 0x84280c4 0x40002000200c4)]),(31,.c 0 0x4000020400420 0x884004c4 0x4000082002044)]),(30,.s 0 0xc0104424 0x94008120784 0x94242020200 [(6,.s 0 0xc0104424 0x4000008120444 0x4000242020040 [(15,.c 0 0x4000202108004 0x8a120064 0x40000c0020060)]),(15,.c 0 0x4000202108004 0x8a1202a4 0x40000c0020220)]),(39,.s 0 0x80a0104424 0x94008120684 0x9c282020200 [(15,.s 0 0x80a2108004 0xa1202a4 0x4008080020220 [(33,.c 0 0x4000020008004 0x800080200a4 0x4080200020220)])])]
private def c27_36 : Cert := .s 0 0x60806058d420 0x4400881397c4 0xa082c64a2244 [(11,c27_27),(21,c27_28),(23,c27_29),(24,c27_30),(28,c27_31),(32,c27_32),(35,c27_33),(36,c27_34),(44,.s 0 0x2020002059c404 0x20400081205e4 0x2a002064a0060 [(31,.s 0 0x82580024 0x5002a118584 0x110020488400 [(6,.c 0 0x1000a0118404 0x2040008500464 0x210008a000060)]),(38,.c 0 0x200020584424 0x20440081105c4 0x2a04206480040)]),(49,.s 0 0x40806058d420 0x4400801397c4 0x82c24a2244 [(40,.s 0 0x2000806009c404 0x2000080420764 0x80c20a2260 [(12,.c 0 0x20008062084004 0x2000082420064 0x80c00a1060)]),(53,.s 0 0x20000060580404 0x1215e4 0x2424a20e0 [(9,.c 0 0x8062580024 0x2000002120184 0x20082404a0200)])]),(50,c27_35),(53,.s 0 0x8060580424 0x10008121784 0x8182464a3200 [(6,.s 0 0x20000060500404 0x121464 0x800246420060 [(27,.c 0 0x20000040500404 0x8120464 0x240421060)])])]
private def c27_37 : Cert := .s 0 0x400921108004 0x808012294c 0x5081d1822148 [(27,.s 0 0x20001100108004 0x4808812214c 0x200090c0022848 [(38,.s 0 0x40109080100004 0x104000810014c 0x11080c0000848 [(13,.c 0 0x1080102004 0x4400810000c 0x5000000808)]),(54,.c 0 0x500100108004 0x808812214c 0x5080c0022848)]),(36,.s 0 0x21908004 0x800012294c 0x9001822148 [(38,.s 0 0x1001900004 0x800010294c 0x1108001802148 [(29,.s 0 0x1020100004 0x8001102944 0x1109001002140 [(3,.c 0 0x20100004 0x10080c 0x1000000008)])]),(43,.s 0 0x401001100004 0x800012294c 0x1408001022148 [(15,.c 0 0x8001108004 0x100000012084c 0x1009001020048)])]),(38,.s 0 0x40040021900004 0x888010294c 0x1148891802148 [(30,.c 0 0x40000081100004 0x104080010014c 0x10008c1000848)]),(48,.s 0 0x860908004 0x8081122944 0x10080c1822140 [(32,.s 0 0x100900004 0x8800102944 0x1008800802140 [(29,.c 0 0x120100004 0x48000102144 0x8100002840)])])]
private def c27_38 : Cert := .s 0 0x20000020288004 0x808002294c 0x80902a2148 [(33,.s 0 0x20000030008004 0x800002094c 0x8210022148 [(19,.s 0 0x2000020008a004 0x400002080c 0x200040100a0008 [(8,.c 0 0x200080004 0x2090c 0x100a0108)]),(38,.s 0 0x48200002004 0x2000090c 0x48030000108 [(6,.c 0 0x30000004 0x400000084c 0x4210000048),(41,.c 0 0x200002004 0x402000080c 0x4030000008)])]),(35,.s 0 0x2000080008a004 0x800002094c 0x200080100a0148 [(38,.s 0 0x40008000080004 0x80000294c 0x8810082148 [(41,.c 0 0x800082004 0x400000084c 0x4010080048),(42,.c 0 0x800082004 0x400000084c 0x4010080048)])]),(38,.s 0 0x40000020280004 0x808000294c 0x8090282148 [(41,.s 0 0x80202004 0x400008084c 0x4010280048 [(29,.s 0 0xa0200004 0x400000084c 0x4090200048 [(13,.c 0 0x30000004 0x20000000804 0x20010002000)])]),(42,.s 0 0x40020000004 0x8000284c 0x40090002048 [(19,.c 0 0x80082004 0x4000000080c 0x40010080008)])])]
private def c27_39 : Cert := .s 0 0x20000a0b88a100 0x108b62014c 0x200004c08a084c [(20,c27_37),(28,c27_38),(29,.s 0 0x20100023208004 0x808342294c 0x40109680222148 [(32,.s 0 0x122000004 0x800200094c 0x108300002148 [(21,.s 0 0x40000122000004 0x800220214c 0x8100002948 [(41,.c 0 0x22200004 0x10200084c 0x100100202048)]),(48,.c 0 0x120000004 0x8200002944 0x1008300002140)]),(41,.s 0 0x200010a3208004 0x400302084c 0x105280222048 [(46,.c 0 0x400022200004 0x8202284c 0x401280222048)]),(42,.c 0 0x1040423008000 0x100048202084c 0x14028102204c),(48,.s 0 0x200010a1208004 0x8001422944 0x1009080222140 [(33,.s 0 0x20008021008004 0x4001420844 0xc200022040 [(8,.c 0 0x20000021000004 0x4001020904 0x4200020800)])])]),(32,.s 0 0xb0a002100 0xa08094c 0x10010088004c [(21,.s 0 0x100102200004 0x800a00214c 0x108000202848 [(23,.c 0 0x100200004 0x800000294c 0x8000a02148),(48,.c 0 0x100200004 0x8008002944 0x1008008202140)]),(39,.s 0 0xb02000004 0x9000a800804 0x41090108800000 [(3,.s 0 0x100800004 0x880000080c 0x8a00800008 [(27,.c 0 0x300000004 0x800800000c 0x8100000808)])]),(48,.s 0 0x100880004 0xa00002944 0x1000a00882140 [(27,.c 0 0x300002004 0x1000008080144 0x1000100080840)])]),(38,.s 0 0x100a8b802100 0x4100b68014c 0x10044088084c [(39,.s 0 0x40009683000004 0x100080320080c 0x1008880a00008 [(27,.c 0 0x40009680000004 0x100000820000c 0x1008080200808)]),(41,.s 0 0x21a89280000 0x2000b00084c 0x10004228204c [(23,.c 0 0x1a80202004 0x400000084c 0x5000a00048)]),(48,.s 0 0x1a81602004 0x1040009080144 0x1001040680840 [(23,.s 0 0x41a80800004 0x402944 0x1040000802140 [(21,.s 0 0x202004 0x800904 0x1000000a00100 [(6,.c 0 0x200004 0x1000000000844 0x1000000a00040)])])]),(54,.s 0 0x40000003280004 0x88340294c 0x1008c0a82148 [(27,.c 0 0x1000c8202100 0x848094c 0x4010008028004c)])]),(39,.s 0 0x20000a03808004 0x908322000c 0x20008480820808 [(27,.s 0 0x20001080208004 0x8008020804 0x41009480220800 [(3,.s 0 0x60009088008000 0x822800c 0x848002080c [(33,.c 0 0x8200008004 0x802000c 0x8000020808)]),(33,.c 0 0x8200008004 0x1000008020004 0x1008000020800)]),(46,.s 0 0x401a82200004 0x800202080c 0x408000a20008 [(34,.s 0 0x400400200004 0x808002080c 0x408080a20008 [(35,.s 0 0x800800004 0x800002080c 0x8400820008 [(43,.c 0 0x8400000004 0x400800000804 0x408800000000)])])]),(48,.s 0 0x20001a81800004 0x90001208804 0x21090000a08000 [(17,.c 0 0x20000a00808004 0x9000220804 0x21008000820800)])]),(44,.s 0 0x20000a0b088100 0x8b42094c 0x201000800a004c [(21,.c 0 0x20100003208004 0xb02014c 0x100400220848),(34,.c 0 0x20000801088004 0x4008902014c 0x200004800a0848),(36,.s 0 0x3088004 0x302094c 0x10000a0148 [(27,.c 0 0x20008088100 0x2000802094c 0x10000a004c),(41,.s 0 0x1003008004 0x302084c 0x101000020048 [(19,.s 0 0x1003080004 0x300880c 0x100000088008 [(17,.c 0 0x1000080004 0x20804 0x1000000a0000)])])])]),(46,.s 0 0x400a8a282100 0xa42094c 0x400040aa004c [(34,.s 0 0x400400280004 0x88802214c 0x4000802a2848 [(23,.c 0 0x880802004 0x4000022014c 0x400820948)]),(36,.s 0 0x401002080004 0x202294c 0x4000008a2148 [(27,.c 0 0x401000080004 0x802214c 0x4000000a2848)])]),(48,.s 0 0x20000a0188a004 0x1001081620044 0x210000c08a0840 [(8,.s 0 0x20001a81880004 0x90009020104 0x200900408a0800 [(21,.c 0 0x49800100 0x9220904 0x1000000820804)]),(27,.s 0 0x20068a004 0x1000088020044 0x10000c06a0840 [(36,.s 0 0x100000a004 0x1000008020044 0x1001000020840 [(19,.c 0 0x100000008a000 0x1000008020804 0x10000a0804)]),(40,.c 0 0x2000004808a000 0x88428844 0x210000800a0044)])])]
private def c27_40 : Cert := .s 0 0x202080a111c004 0x200490c12018c 0x20d181020288 [(28,.s 0 0x202000a011c004 0x4801012018c 0x40248080020308 [(35,.s 0 0x2000001011c004 0x480012018c 0x40004010020288 [(42,.s 0 0x200800108004 0x80401012000c 0xa04000020208 [(14,.c 0 0x10104004 0x800100004 0x10000200)])])]),(30,.s 0 0x6000c510c000 0x44000813818c 0x4020008502020c [(35,.s 0 0x600041104004 0x4480011818c 0x604801008208 [(17,.s 0 0x2060004011c000 0x40080012018c 0x20004002028c [(42,.c 0 0x40100004 0x800120004 0x20200)]),(53,.c 0 0x20000001100004 0x84010018c 0x41000288)]),(48,.s 0 0x2020008511c004 0x44008120384 0x2040c5020200 [(49,.s 0 0x200000c1004004 0x2044001118184 0x22004080108200 [(17,.c 0 0x40100004 0x2000000120004 0x20200)])]),(50,.s 0 0xc1104004 0x400810818c 0x4081008208 [(17,.c 0 0x4010c004 0x812018c 0x40020208)]),(53,.s 0 0x45100004 0x80000812018c 0x800005020208 [(49,.c 0 0x41100004 0x200000012018c 0x1020288)])]),(42,.s 0 0x4002110c004 0x280490c12000c 0x844101020208 [(31,.c 0 0x400020108004 0x104008810000c 0x1400080000208),(45,.c 0 0x200820108004 0x4410812000c 0x204100020208)]),(46,.c 0 0x4000a0114000 0x40080c12018c 0x4000108002028c)]
private def c27_41 : Cert := .s 0 0x20000035904404 0x4008812248c 0x45800095822008 [(32,.s 0 0x4200100100404 0x300082c10448c 0x5a00020006088 [(23,.c 0 0x900102404 0x104000010448c 0x41000100804008)]),(35,.s 0 0x11902404 0x4080012048c 0x45840011820088 [(14,.s 0 0x40001904004 0x80012200c 0x45840001822008 [(28,.c 0 0x10104004 0x480012000c 0x804010022008),(46,.c 0 0x400000104004 0x80080012200c 0xc00000822008)]),(45,.s 0 0x200000102004 0x480012008c 0x204010820088 [(48,.c 0 0x200800102004 0x1040000120084 0x1200000820000)]),(46,.c 0 0x400800102004 0x80000012008c 0xc00000820008)]),(36,.s 0 0x600021104404 0x100100012048c 0x1e00001022088 [(23,.s 0 0x600000102404 0x100100012048c 0x1600000820088 [(14,.s 0 0x400000104004 0x100012200c 0x400000822008 [(48,.c 0 0x904004 0x1000100004 0x802000)])]),(27,.s 0 0x1000104404 0x812248c 0x1801000022008 [(45,.c 0 0x201000100004 0x100000812008c 0x1200000022008)])]),(45,.s 0 0x40200020100004 0x4000812208c 0x1200010022008 [(23,.c 0 0x200000102004 0x104000012008c 0x41200000820008)]),(46,.s 0 0x400020104004 0x4008812208c 0x40400080822008 [(26,.c 0 0x400020104004 0x12008c 0x400004022008),(47,.c 0 0x20904004 0xc0088120084 0x880080822000)])]
private def c27_42 : Cert := .s 0 0x6080e110d400 0x240080c1295cc 0x53080910200cc [(9,c27_40),(13,c27_41),(16,.s 0 0x2080e1100404 0x280490c12044c 0xa0c181830048 [(28,.c 0 0x2088a0100404 0x80001012044c 0xa08080030048),(43,.s 0 0x2081c1100404 0x180080412044c 0x1a08081030048 [(46,.c 0 0x400000110004 0x888412004c 0xc080c0020048)])]),(23,.s 0 0x20441180909400 0x4008001295cc 0x450400008200cc [(14,.s 0 0x4041000104004 0x490012114c 0x44045100820048 [(46,.c 0 0x41000104004 0x280880012014c 0x40849000820048),(48,.s 0 0x41000104004 0x2004900120144 0x45100820040 [(39,.c 0 0x8000104004 0x2005900120004 0x200c100820000)])]),(38,.c 0 0x41880900404 0x40001015cc 0x450440008000c8)]),(32,.s 0 0x208020104404 0x200090c1005cc 0x53081000010c8 [(47,.s 0 0x120104404 0x808808100544 0x908100001040 [(7,.c 0 0x920100404 0x80008100484 0x180100001000)])]),(36,.s 0 0x60802110d400 0xc000081215cc 0xa0900102004c [(44,.s 0 0x102010c404 0x40081205cc 0x1050000200c8 [(24,.c 0 0x2110c004 0x10001001cc 0x101001000048)]),(48,.c 0 0x20802110c404 0x10000081205c4 0x1209001020040)]),(42,.s 0 0x6000e510d400 0xc4000812944c 0x1b0009502004c [(35,.s 0 0x60000110c404 0x80480012144c 0xf04051020048 [(48,.s 0 0x200840108404 0x40001120444 0x1200041020040 [(14,.c 0 0x40041104004 0x800120044 0x1040001020040)])])]),(47,.s 0 0x5080a010d400 0x4008091295c4 0x9080c10200c4 [(28,.s 0 0x8a0108404 0x80101205c4 0x808080020140 [(14,.c 0 0x8020104004 0x800800120144 0x808010020040)])]),(54,.s 0 0x406080a1109400 0x40080c1295cc 0x3080d10200cc [(14,.s 0 0x8061104004 0x200480c12014c 0x10c011021048 [(46,.c 0 0x400060104004 0x880c12014c 0x40408000020048)])])]
private def c27_43 : Cert := .s 0 0x60100060810404 0x80800022254c 0x1908452822148 [(27,.s 0 0x100540200404 0x80800803254c 0x44908000222048 [(38,.s 0 0x100440200404 0x400801054c 0x45904000200048 [(13,.c 0 0x4000400000404 0x400820040c 0x4804000202008)]),(53,.c 0 0x20100000200404 0x80800802254c 0x908440222048)]),(32,.s 0 0x40000120010404 0x80800220254c 0x908102802148 [(48,.s 0 0x120010404 0x2008000202544 0x2008100802140 [(43,.c 0 0x100200404 0x8000012544 0x1008000202040)]),(50,.s 0 0x120000404 0x800220254c 0x4008102002148 [(23,.c 0 0x4000100000404 0x20254c 0x4000000802148)])]),(41,.s 0 0x20100070810404 0x400022044c 0x904052822048 [(50,.s 0 0x4000060000404 0x400022044c 0x4004002022048 [(23,.c 0 0x4000000002404 0x400022044c 0x4004000820048)])]),(50,.s 0 0x4000060000404 0x800022254c 0x4008402022148 [(23,.c 0 0x4000400000404 0x800022254c 0x4008000822148)])]
private def c27_44 : Cert := .s 0 0x400440204004 0x80410803014c 0xd04100223248 [(15,.c 0 0x228048008000 0x82000822004c 0x40a0844002024c),(48,.s 0 0x40204004 0x4108030344 0x1004100220240 [(13,.s 0 0x202004 0x4108020004 0x1004100220000 [(14,.c 0 0x204004 0x4108020004 0x4100222000)]),(53,.c 0 0x21000000200000 0x1000008020344 0x40220244)]),(50,.s 0 0x440204004 0x410802014c 0x4100222248 [(39,.s 0 0x400204004 0x410802000c 0x4004100220008 [(9,.s 0 0x400204004 0x4108020204 0x4004100220200 [(3,.c 0 0x200004 0x800800000c 0x8000200208)])]),(41,.s 0 0x40204004 0x410802004c 0x4004100220048 [(9,.s 0 0x40204004 0x4108020204 0x4004100220200 [(3,.c 0 0x4000000000004 0x820000c 0x4000000200208)]),(13,.s 0 0x202004 0x410802000c 0x4004100220008 [(14,.c 0 0x204004 0x4000008000004 0x4000000202000)])])]),(53,.c 0 0x20020048002100 0x82000822114c 0x2080040002024c),(54,.s 0 0x500040204004 0x410802014c 0x40504100220248 [(12,.s 0 0x40204004 0x410802004c 0x4100221048 [(39,.s 0 0x40000000200004 0x410802000c 0x4100221008 [(14,.c 0 0x204004 0x40000008000004 0x40000000201000)]),(45,.c 0 0x200148000000 0x822104c 0x4020000002004c)]),(13,.s 0 0x400000204004 0x410802000c 0x404100222008 [(45,.c 0 0x202004 0x410802000c 0x40004100220008)])])]
private def c27_45 : Cert := .s 0 0x122014004 0x2208002203144 0x2308100802340 [(3,.s 0 0x120014004 0x20314c 0x40000100802348 [(43,.s 0 0x208100000004 0x20314c 0x4208000012148 [(14,.c 0 0x100004004 0x800020314c 0x4008100002148)]),(44,.c 0 0x100020214004 0x10000014c 0x40100100200048),(50,.s 0 0x120004004 0x800020214c 0x8100802348 [(41,.s 0 0x4000020004004 0x10020004c 0x4000100002248 [(23,.c 0 0x100200004 0x400000000000c 0xa00008)])])]),(41,.s 0 0x122014004 0xa00002203044 0xb00100802240 [(50,.s 0 0x122004004 0x2202244 0x4000100002240 [(23,.s 0 0x4000000004004 0x100200044 0x4000100800040 [(13,.c 0 0x100002004 0x4000000200004 0x4000100800000)])])]),(43,.c 0 0x102014004 0x208002203144 0x5a08100002140)]
private def c27_46 : Cert := .s 0 0x100073814004 0x80800320314c 0x41908450802148 [(9,.s 0 0x4000073004004 0x400321010c 0x44004410200208 [(47,.c 0 0x71014004 0x28001200104 0x28450000300),(48,.c 0 0x208061014004 0x1000001200104 0x1208040200200)]),(41,.s 0 0x4200023014004 0x80400320104c 0x4b04050800048 [(13,.s 0 0x23804004 0x400401320000c 0x804000a02008 [(45,.c 0 0x200002002004 0x402220000c 0x204030800008)])]),(45,.s 0 0x40100062810004 0x208002203144 0x1308450802140 [(3,.s 0 0x40208020010004 0x20314c 0x308050802148 [(34,.s 0 0x208400000004 0x2021110c 0x308020810108 [(6,.c 0 0x200400000004 0x20004c 0x200000000048),(13,.c 0 0x200400000004 0x20000c 0x200000002008)])])]),(50,.s 0 0x4000063004004 0x800320214c 0x4008400002148 [(23,.c 0 0x4000400004004 0x800020214c 0x4008000802148)])]
private def c27_47 : Cert := .s 0 0x2000007381c004 0x80800322314c 0x40808450822348 [(10,c27_43),(27,c27_44),(32,c27_45),(38,c27_46),(41,.s 0 0x2460002301c004 0x80000322304c 0x4f00000822248 [(28,.c 0 0x2020003001c000 0x80001022004c 0xa0000002224c),(30,.s 0 0x2460000301c004 0x322104c 0x4e00040020048 [(9,.s 0 0x2440000301c004 0x3220204 0x4c00040020200 [(3,.s 0 0x24400041004004 0x123000c 0x24400000030208 [(15,.c 0 0x40008004 0x20000c 0x40000208)])])])]),(43,.s 0 0x460000301c004 0x80800322314c 0x4e08450022148 [(48,.c 0 0x20804101c004 0x1222144 0x1208040022140)]),(45,.s 0 0x100072818004 0x222314c 0x40100450822348 [(48,.c 0 0x208060018004 0x222144 0x208040822340)]),(49,.s 0 0x2000007381c004 0x2008003223144 0x42008450822340 [(3,.s 0 0x2010007181c004 0x122314c 0x40100450822348 [(46,.s 0 0x400460204000 0x40003014c 0x40400000a2024c [(13,.s 0 0x20204004 0x200000002200c 0x40000000a22008 [(34,.c 0 0x400200004 0x200000000000c 0x202008)])])])])]
private def c27_48 : Cert := .s 0 0x2020002141c404 0x200480d0204cc 0x3042004232c8 [(23,.s 0 0x24600a8000b400 0x24000004294cc 0x642000008300cc [(14,.s 0 0x804004 0x47800000420044 0x45800200823040 [(3,.s 0 0x404004 0x200080002204c 0x40000000c22048 [(12,.s 0 0x804004 0x200400042004c 0x4200821048 [(35,.c 0 0x404004 0x80000100c 0xc00008)]),(33,.c 0 0x804004 0x200400042004c 0x4200822048),(50,.s 0 0x4000000004004 0x80040204c 0x4000800802048 [(17,.c 0 0x4004 0x42000c 0x820008)])]),(35,.s 0 0x404004 0x5800800021044 0x45800000c20040 [(13,.s 0 0x404004 0x810800022004 0x40810000c22000 [(38,.c 0 0x804004 0x800400004 0x800802000)])])]),(48,.c 0 0x20200a8000a404 0x30000004204c4 0x212000808300c0)]),(25,.s 0 0x2460002201c004 0x20040024200c4 0x47040000232c0 [(10,.s 0 0x1008a0000404 0x20040004204c4 0x1040820320c0 [(50,.c 0 0x4000820400400 0x804204c4 0x4000082022044),(53,.c 0 0x20000820000404 0x20000004204c4 0x200000020220c0)]),(31,.s 0 0xa2018004 0x24040024000c4 0x5040800032c0 [(50,.c 0 0x22408004 0x820022c4 0x4000080402240)]),(35,.s 0 0x2020000241c004 0x48020210c4 0x3040004222c0 [(46,.s 0 0x400802002004 0x24200c4 0x4000000202c0 [(14,.c 0 0x400000404000 0x800420244 0x400002022244),(16,.c 0 0x400802000004 0x2420244 0x400000030240)]),(50,.s 0 0x400080200a004 0x24200c4 0x40000000202c0 [(14,.c 0 0x2404004 0x4000802020044 0x4000000422240)])])]),(31,.s 0 0x404000a0019400 0x24000004094cc 0x1000800022cc [(27,.s 0 0x450000041a400 0x884004cc 0x4450008000024c [(12,.c 0 0x80400004 0x40080000cc 0x4000401048),(48,.c 0 0x41a404 0x10000880004c4 0x1000080400240)]),(47,.s 0 0xa0018404 0x4000004004c4 0x5000800032c0 [(43,.c 0 0x40000041b400 0x4000800014c4 0x800080400044)]),(48,.c 0 0xa0018404 0x30000004004c4 0x10000800022c0),(50,.c 0 0x4000020408400 0x804004cc 0x400008000224c)]),(46,.s 0 0x400020414000 0x200080c4200cc 0x4002000222cc [(47,.s 0 0x20414004 0x8080200c4 0x8000004220c0 [(9,.c 0 0x400020414000 0x808420084 0x400000020284),(43,.c 0 0x400000414000 0x8004200c4 0xc000000220c4)])]),(47,.s 0 0x821408404 0x8000090304c4 0x900000423240 [(14,.c 0 0x21404004 0x800809020044 0x900000423240)]),(48,.c 0 0x2020002141c404 0x300080d0204c4 0x12002004222c0),(50,.s 0 0x400002100c404 0x14204cc 0x40002000222c8 [(27,.c 0 0x400000040c400 0x84204cc 0x400020002224c),(35,.s 0 0x400080100a404 0x14204cc 0x40000000202c8 [(14,.s 0 0x1404004 0x80102204c 0x4000000422048 [(9,.s 0 0x4000001004004 0x80140000c 0x4000000400208 [(17,.c 0 0x404004 0x800020004 0x420200)])])])])]
private def c27_49 : Cert := .s 0 0x20060e80802400 0x602040002048c 0x6184000082008c [(14,.s 0 0x1420f00002000 0x506140000400c 0x4040010080400c [(17,.s 0 0x1400400804000 0x340080002000c 0x80020082200c [(36,.s 0 0x1400000804000 0x140100002000c 0x80000082200c [(40,.c 0 0x804004 0x1000020004 0x822000)]),(50,.s 0 0x4000400004004 0x80002200c 0x4000000822008 [(33,.c 0 0x804004 0x20004 0x200822000)])]),(40,.c 0 0x1001d00002000 0x700040000400c 0x110080400c)]),(32,.s 0 0x40a00802404 0x400010000048c 0x41840100800088 [(40,.s 0 0x900002404 0x700000000040c 0x1000100800008 [(45,.s 0 0x200800002004 0x10000000c 0x200100800008 [(48,.c 0 0x100800004 0x200000002004 0x1200000802000)])])]),(36,.s 0 0x802404 0x500002048c 0x1804000820088 [(40,.s 0 0x1000002404 0x300000002040c 0x1001000820008 [(45,.c 0 0x200000002004 0x100100002000c 0x1200000820008)]),(46,.c 0 0x401000000004 0x80000002208c 0xc00000822008)]),(45,.c 0 0x1220e00002000 0x106040002008c 0x4020000082000c)]
private def c27_50 : Cert := .s 0 0x40400804004 0x280880002014c 0x40849200820048 [(32,.s 0 0x40000804004 0x90000014c 0x45840100800048 [(33,.s 0 0x100804000 0x40300000144 0x5000200800044 [(3,.s 0 0x804004 0x404010000004c 0x300800048 [(8,.c 0 0x804004 0x10000010c 0x300800008)])]),(40,.s 0 0x100004004 0x600880000014c 0x8900800148 [(48,.s 0 0x100004004 0x3000800000144 0x1000100800040 [(39,.c 0 0x100004004 0x10000800004 0x1010100800000)])])]),(41,.s 0 0x4400000004004 0x80580002004c 0x4c04000820048 [(33,.c 0 0x20000804000 0x602000002004c 0x20082004c)]),(48,.s 0 0x40000804004 0x2009800020144 0x3048000820140 [(33,.s 0 0x40000804004 0x2004000020144 0x44200820040 [(39,.s 0 0x804004 0x1000000020004 0x1000200820000 [(38,.c 0 0x8000004004 0x4000800004 0xc200800000)])])]),(50,.s 0 0x4000400004004 0x880002014c 0x4008000820048 [(33,.c 0 0x804004 0x400800002014c 0x8200820148)])]
private def c27_51 : Cert := .s 0 0x20001a80800404 0x8441000305cc 0x61804500820048 [(12,.s 0 0x20040080804004 0x49000210cc 0x400457008200c8 [(40,.s 0 0x208480004004 0x2000190000104c 0x20209180800048 [(17,.s 0 0x20000400804004 0x200880002004c 0x20008000821048 [(36,.s 0 0x1000004004 0x800002104c 0x9000820048 [(45,.c 0 0x201000000004 0x21004 0x200000820000),(49,.c 0 0x1000000004 0x2000000021004 0x2000000820000)]),(45,.c 0 0x208400000004 0x80002104c 0x208000820048)]),(49,.s 0 0x20001500800004 0x200808000004c 0x20008080801048 [(14,.s 0 0x400804004 0x200110000004c 0x1100801048 [(39,.c 0 0x8000004004 0x2000000001004 0x2008000800000)])])]),(47,.s 0 0x20001580004004 0x804800021044 0x20805180820040 [(7,.c 0 0x20029580000000 0x20c00021084 0x8000820084)])]),(13,c27_49),(14,c27_50),(15,.s 0 0x1020e00808000 0x10604800200cc 0x4400108082004c [(40,.s 0 0x800808004 0x600808002004c 0x1008480820048 [(36,.s 0 0x208000008004 0x100100002004c 0x1208000820048 [(49,.s 0 0x1000008004 0x200800002004c 0x9000820048 [(48,.c 0 0x808004 0x2001000000004 0x3000000800000)])]),(45,.c 0 0x1208c00008000 0x100040002004c 0x20800082004c)])]),(40,.s 0 0x24201500000404 0x300088002054c 0x25200080830048 [(39,.s 0 0x24201500000404 0x200888002040c 0x24208080830008 [(48,.c 0 0x20209180000404 0x3000800020404 0x1208000830000)])]),(46,.c 0 0x401e80000000 0x8404000301cc 0x40c0000082004c),(50,.s 0 0x4000600000404 0x49000205cc 0x40041008200c8 [(31,.s 0 0x480000404 0x40040000004cc 0x40808000c8 [(8,.c 0 0x480000404 0x400000050c 0x4080800008)])])]
private def c27_52 : Cert := .s 0 0x20009180080404 0x20048020005c4 0x10c0420820c0 [(16,.s 0 0x1080e0000404 0x2004900020444 0x10c182030040 [(19,.s 0 0x100180000404 0x2004800080404 0x104002090000 [(17,.c 0 0x800080404 0x2100000020404 0x1000020b0000)])]),(17,.s 0 0x24000060080404 0x2009800020544 0x260080020a2140 [(7,.s 0 0x64000020080404 0x181800020484 0x41800020a2080 [(30,.c 0 0x840000404 0x20a0000020484 0x20a0042020000)]),(44,.s 0 0x20100020000404 0x2001800020544 0x2100002020140 [(19,.c 0 0x20001800080404 0x2100000020504 0x201000020a0000)])]),(29,.s 0 0x201080a0000404 0x20041000005c4 0x10c1820020c0 [(36,.s 0 0x1020000404 0x20040020005c4 0x1050020020c0 [(39,.c 0 0x1020000404 0x2008000000484 0x2009002000000)]),(50,.s 0 0x80a0000404 0x40041000004c4 0xc1820020c0 [(8,.c 0 0x1a0000404 0x4000000000504 0x4000182000000)])]),(50,.s 0 0x4000180080404 0x48020005c4 0x40040420820c0 [(39,.c 0 0x4000880000404 0x94100000484 0x4094102000000)])]
private def c27_53 : Cert := .s 0 0x2020806209c004 0x20049020201c4 0x30c1400a32c0 [(10,c27_52),(31,.s 0 0x80c2082004 0x454022018184 0x51c060089200 [(6,.s 0 0xa2018004 0x6004002001044 0x21040c0000040 [(46,.c 0 0xa2010004 0x2400002000044 0x4000c0000040)]),(50,.s 0 0x8062088004 0x20082000384 0x40280c0080200 [(13,.c 0 0x4000022080004 0x20082000084 0x4020080082000)]),(54,.c 0 0x1080c2002004 0x400022089184 0x405080a0089200)]),(36,.s 0 0x40002208c004 0x95002020084 0x5940000a3280 [(6,.c 0 0x60002200c004 0x2005002020044 0x2704000021040),(8,.c 0 0x600022084004 0x2100002020104 0x7010000a0200)]),(46,.s 0 0x408060084000 0x2400800020344 0x80020b2244 [(7,.c 0 0x400822080004 0x40080002020284 0x404800400a2200)]),(50,.s 0 0x400002208c004 0x49020201c4 0x40041000a22c0 [(30,.s 0 0x400000200c004 0x4802020344 0x4004040020240 [(7,.c 0 0x4000802008004 0x20002020284 0x4020040020200)]),(39,.c 0 0x400002200c004 0x94902020084 0x4094100020280)])]
private def c27_54 : Cert := .s 0 0x20000820080404 0x80900225cc 0x208082800a2148 [(16,.s 0 0x80a0010404 0x280480002044c 0x80c090020048 [(19,.s 0 0xa80080404 0x80401002040c 0x8040000b0008 [(49,.s 0 0x280080404 0x401002040c 0x40000b0008 [(40,.c 0 0x90404 0x2000000000404 0x10080000)])]),(33,.c 0 0x8020010404 0x401002044c 0xc200020048)]),(38,.s 0 0x8a80082404 0x200402000058c 0xc030080088 [(6,.s 0 0xa0000404 0x280480000044c 0x804090000048 [(33,.c 0 0x40020000404 0x401000044c 0x44200000048)]),(47,.c 0 0x8880082404 0xe0020000584 0xa8030080000)]),(49,.s 0 0x60000020080404 0x900225cc 0x2800a2148 [(40,.c 0 0x20008020080404 0x200008002254c 0x80900a2048),(42,.s 0 0x30000404 0x4008002044c 0x290022048 [(19,.c 0 0x280082404 0x4001002040c 0x400000a0008)])])]
private def c27_55 : Cert := .s 0 0x2020803009c000 0x20008100201cc 0x2082000a22cc [(10,c27_54),(31,.s 0 0x80a0018004 0x8040100800cc 0x80c080082248 [(8,.c 0 0x90000004 0x280002008010c 0x40800030080208),(49,.s 0 0x80a0018004 0x20040100800c4 0x200c080082240 [(3,.s 0 0x90002004 0x4402009808c 0x40004030088208 [(6,.c 0 0xa0018004 0x200400000004c 0x4090000048),(40,.c 0 0x8030098000 0x200009000000c 0x808008220c)])])]),(38,.s 0 0x208020094004 0x48100000cc 0x20ca00082248 [(8,.c 0 0x200030084000 0x280081000010c 0x40a0020008020c),(47,.c 0 0x8020094004 0x48100002c4 0x80c800082240),(49,.s 0 0x8020014004 0x20040100800c4 0x200c200082240 [(3,.s 0 0x40020014004 0x40100800cc 0x44200082248 [(40,.c 0 0x30014004 0x200800008004c 0x8010082248),(54,.c 0 0x8020084004 0x100020cc 0x40008000082248)])])]),(47,.s 0 0x2000002009c004 0x8080100201c4 0x8080000a2340 [(35,.s 0 0x2000080008a004 0x8080100201c4 0x208080000a0340 [(14,.c 0 0x8010084000 0x800810020144 0x8080000a2244),(16,.c 0 0x8010090000 0x800810020044 0x8080000a0244)])])]
private def c27_56 : Cert := .s 0 0x4000c0009400 0x4400080195cc 0x4580008000004c [(9,.s 0 0x4400040000004 0x104008801018c 0x45400080000208 [(15,.s 0 0x1020040008000 0x106008800008c 0x400000c000020c [(40,.s 0 0x40008004 0x300008800000c 0x10000c0000208 [(50,.c 0 0x40008004 0x4000080000004 0xc0000200)])]),(40,.s 0 0x40010004 0x300008800010c 0x10000c0000208 [(50,.c 0 0x4000040000004 0x8800010c 0x4000080000208)]),(41,.c 0 0x4420040000000 0x2008801008c 0x440008000020c)]),(41,.s 0 0x4400080000404 0x40080104cc 0x4c04040000048 [(12,.c 0 0xc0000004 0x8040080000cc 0x804080001048),(15,.c 0 0x4000000008004 0x880000cc 0x48000c0000048)]),(49,.s 0 0xc0000404 0x450000019584 0x41410040009000 [(3,.s 0 0xc0000404 0x20040000005cc 0x40400110c8 [(15,.c 0 0x80008004 0x20000000000cc 0xc00000c8),(46,.c 0 0x400080010000 0x24000000001cc 0xc00000cc)]),(6,.s 0 0xc0000404 0x2044000010444 0x3004080001040 [(15,.c 0 0x80008004 0x3000000000044 0x10000c0000040),(46,.c 0 0x80010004 0x2400000000044 0x4000c0000040)])])]
private def c27_57 : Cert := .s 0 0x2020004101c404 0x200480d0205cc 0x2042400212c8 [(31,c27_56),(46,.s 0 0x400040004004 0x200080c0201cc 0x4002000202c8 [(16,.c 0 0x400040010000 0x2c0080c02004c 0x80024002024c),(47,.s 0 0x400040004004 0x808020344 0xc00000020240 [(7,.c 0 0x400800000004 0x8020284 0xc00040020200)])]),(47,.s 0 0x2000004101c404 0x804809020544 0x804040021240 [(7,.c 0 0x20841008400 0x820009020484 0x800040021204)]),(48,.s 0 0x2020004101c404 0x300080d0205c4 0x12002400202c0 [(42,.s 0 0x20004100c404 0x204480d000444 0x2204a44000240 [(17,.c 0 0x20004000c404 0x300080c020444 0x1200240020240),(43,.c 0 0x20004100c404 0x1040801000444 0x1200a44000040)])]),(50,.s 0 0x4000041004404 0x48090205cc 0x40042000202c8 [(15,.c 0 0xa49008000 0x40000090200cc 0x400202cc)])]
private def c27_58 : Cert := .s 0 0x284a0018400 0x8604080805cc 0x90808008324c [(40,.s 0 0x4400420098400 0x200048800054c 0x450008008324c [(39,.s 0 0x4400020018404 0x200808800040c 0x4408480000208 [(12,.c 0 0x8480000004 0x200002800000c 0x80a0001008),(48,.c 0 0x80a0018404 0x3000008000404 0x1008080000200)]),(48,.c 0 0x20098404 0x3000088000544 0x1000080082240)]),(46,.s 0 0x404080a0010000 0xc400080801cc 0x80848008024c [(13,.c 0 0x400080082004 0x84002800008c 0x40c00420080008)]),(48,.c 0 0x8020098404 0x10400880005c4 0x1008080082240),(50,.s 0 0x4000080082404 0x402800858c 0x4004420088208 [(6,.c 0 0x204a0008400 0x2040800044c 0x400008000004c),(39,.c 0 0x4000020008404 0x808800048c 0x4008480000208)]),(54,.c 0 0x40008020089400 0x880095cc 0x10808008224c)]
private def c27_59 : Cert := .s 0 0x2460002109c404 0x280880d02254c 0x4e084000a2248 [(7,.s 0 0x24600821088404 0x80800902248c 0x24e084000a2208 [(12,.s 0 0x208401080004 0x200080d02008c 0x2080000a1088 [(29,.c 0 0x20208025000004 0x102108c 0x208404020088),(47,.c 0 0x20000401080004 0x84809020084 0x200840000a1080)]),(26,.s 0 0x20008020088404 0x400402048c 0xc4000a0288 [(13,.c 0 0x400420080400 0x40002048c 0x4000040a200c),(46,.c 0 0x408020080000 0x40000402008c 0x84000a028c)]),(44,.s 0 0x20200821088404 0x80400902048c 0x20a044000a0008 [(49,.c 0 0x20000021088404 0x200400102048c 0x44000a0088)])]),(12,.s 0 0x20048021005000 0x280080c02104c 0x84840102004c [(19,.c 0 0x20200401084004 0x280480d02000c 0x20a040000a1008),(45,.c 0 0x208820001000 0x4000802104c 0x20840002004c)]),(38,.s 0 0x48421014400 0x2800c0c08054c 0x94800108224c [(45,.c 0 0x208c20080000 0x4040801014c 0x30800008224c),(50,.c 0 0x4000021084404 0x880900254c 0x4008400082248)]),(42,.s 0 0x60002108c404 0x280080d02244c 0xe004000a2248 [(44,.s 0 0x200401084404 0x280080d02044c 0xb000000a0048 [(15,.s 0 0x200821088004 0x84000902004c 0xa004000a0048 [(26,.c 0 0x420088000 0x40402004c 0x1000000a004c),(49,.s 0 0x40021008004 0x200000102004c 0x40400020048 [(19,.c 0 0x88004 0x2040000000004 0x2000400080000)])]),(29,.c 0 0x200421004400 0x280040402044c 0xb0000102004c)])])]
private def c27_60 : Cert := .s 0 0x60002108c404 0x8080090225cc 0xe090000a2248 [(12,.s 0 0x208021084004 0x40010210cc 0x20d0000a00c8 [(27,.c 0 0x228008084000 0x200080210cc 0x2090000a00cc),(47,.s 0 0x8021084004 0x804001021044 0x80d0000a0040 [(7,.s 0 0x9001080004 0xa0021000084 0xa8020081000 [(17,.c 0 0x8020081000 0x800000021084 0x8090000a0004)])]),(49,.s 0 0x21084004 0x40010210cc 0x50000a00c8 [(40,.s 0 0x1021004004 0x200800102004c 0x9000021048 [(19,.s 0 0x1001080004 0x200000100400c 0x85008 [(17,.c 0 0x1000080004 0x2000000020004 0xa1000)])])])]),(38,.s 0 0x209001080404 0x300002900458c 0x1308020086288 [(6,.s 0 0x1021004404 0x280400900044c 0x1905000000048 [(45,.c 0 0x220028000000 0x2100800004c 0x130000000004c)]),(41,.s 0 0x1021004404 0x80400908048c 0x905000082208 [(45,.c 0 0x201000080004 0x402800008c 0x304020082208)]),(47,.c 0 0x8021084404 0x81009000584 0x189000082200)]),(44,.s 0 0x20002108c404 0x20000090205cc 0x2010000a00c8 [(41,.s 0 0x102100c404 0x8000090204cc 0x901000020048 [(19,.s 0 0x1001080404 0x80000902048c 0x9000000a0008 [(14,.c 0 0x20001084000 0x282000902000c 0x8010000a000c),(15,.c 0 0x20009088000 0x2100902008c 0x1000000a008c)])]),(47,.c 0 0x2108c404 0x8000090205c4 0x8010000a0040)]),(48,.s 0 0x20802108c404 0x30000090205c4 0x12090000a02c0 [(13,.s 0 0x200001082404 0x3000029004484 0x1201020084080 [(17,.s 0 0x200000082404 0x2090008020484 0x2910000a0080 [(14,.s 0 0x20084004 0x2010008022004 0x110000a2000 [(43,.c 0 0x4004 0x1001000020004 0x1000000022000)]),(29,.c 0 0x1020000404 0x10000022484 0x1011000022000)])])]),(49,.s 0 0x40002108c404 0x200800102254c 0x4090000a2248 [(7,.c 0 0x400021088404 0x102248c 0x4010000a2208)])]
private def c27_61 : Cert := .s 0 0x2020802101c404 0x200490d02048c 0x20c300021288 [(40,.s 0 0x2020802101c404 0x208090d020604 0x5288100021200 [(3,.s 0 0x2460002101c404 0x200880d02040c 0x4608000021208 [(32,.s 0 0x208100000404 0x200082c01440c 0x208020015208 [(50,.s 0 0x4000100000404 0x880800440c 0x4008000004208 [(29,.c 0 0x120000004 0x400800000000c 0x8100000008)])])])]),(43,.s 0 0x2020800501c404 0x84901021484 0x40a8c304020080 [(3,.s 0 0x20800501c404 0x490102148c 0x20c304020088 [(46,.c 0 0x408000014000 0x40080402008c 0x820002008c),(50,.s 0 0x8a01008404 0x400010102048c 0x8100020088 [(14,.s 0 0x101004004 0x400880100000c 0x8b00000008 [(17,.c 0 0x8000004004 0x400000002000c 0x8000020008)])])])]),(46,.c 0 0x400020014004 0x80c02008c 0x40400200020288)]
private def r27_1 : Cert := .s 0 0x2460002109c404 0x200490d0205cc 0x47043000a32c8 [(5,c27_36),(11,c27_39),(20,c27_42),(21,c27_47),(22,c27_48),(23,c27_51),(25,c27_53),(28,c27_55),(30,c27_57),(31,c27_58),(34,c27_59),(36,c27_60),(39,c27_61),(47,.s 0 0x2040002109c404 0x804909020544 0xd041000a3240 [(7,.c 0 0x20400821088404 0x804109020484 0x20d041000a3200)]),(48,.s 0 0x2020002109c404 0x300080d0205c4 0x12002000a22c0 [(32,.s 0 0x200100080404 0x300082c004584 0x1200220086280 [(6,.s 0 0x120014404 0x2000a0c000444 0x1000300000040 [(45,.c 0 0x200120010000 0xb08000044 0x1200200000044)]),(16,.c 0 0x200020090404 0x209090c000404 0x290300080200)]),(42,.s 0 0x20002108c404 0x300080d020444 0x12002000a2240 [(38,.s 0 0x200021084404 0x40a09002644 0x1200a00082240 [(26,.c 0 0x40020004404 0x1000004080444 0x1040000082240)])])])]
private def c27_62 : Cert := .s 0 0x1022a4e5500000 0x20508520089 0x208385021009 [(19,.s 0 0x30200280081000 0x2108021089 0x20a001060a0009 [(24,.s 0 0x60021601080000 0x22001000089 0x20000000081009 [(47,.c 0 0x20003400081000 0x20001001081 0x20820001080001)]),(34,.s 0 0x20200400081000 0x8021089 0x20a000040a0009 [(31,.c 0 0x480001000 0x8081089 0x800080080009)]),(36,.s 0 0x201000081000 0x20008021081 0xa200020a0001 [(3,.c 0 0x10200000081000 0x8021089 0x2010000a0009)])]),(23,.s 0 0x60021600d00000 0x22100520089 0x20000100821009 [(31,.c 0 0x10020480d00000 0x2a400500089 0x8000801009)]),(25,.s 0 0x1022a0e0400000 0x20000421081 0x208082021001 [(32,.c 0 0x10208120000000 0x102000081 0x208002001001),(36,.c 0 0x10208022000000 0x2021081 0x209000021001)]),(36,.s 0 0x10208021101000 0x8121089 0x209001020009 [(47,.c 0 0x10001020101000 0x8009121081 0x809001020001)]),(47,.s 0 0x1002a4e1500000 0x20408521081 0x808081021001 [(32,.c 0 0x10000120101000 0x8008101081 0x808100000001)])]
private def c27_63 : Cert := .s 0 0x60208060581000 0x90003800121088 0x10a082464a0088 [(0,c27_62),(23,.s 0 0xa0023d80500000 0x10020400521088 0x70001180820088 [(33,.c 0 0x30000300c00000 0x80002100420088 0xa0000000821008)]),(24,.s 0 0xe0009401500000 0x10002c60501088 0x1080a261000088 [(19,.s 0 0x60001601080000 0x10002801001088 0x30802000080088 [(55,.c 0 0x601001000 0x80000000081088 0x80800001080008)])]),(27,.c 0 0x202295c0580000 0x90020408520088 0x902082400a1008),(31,.s 0 0x100080c0581000 0x82002020101088 0x80a062480088 [(34,.c 0 0x90008080001000 0x800020081088 0x8084a0080008)]),(32,.c 0 0x10208020181000 0x82000900101088 0xa08306080088),(34,.s 0 0xa0208400080000 0x10000c00021088 0x10a080040a0088 [(29,.c 0 0x20000024001000 0x80000000021088 0x80000404020008)])]
private def c27_64 : Cert := .s 0 0x20028421508000 0x9a022440500088 0x1010a241002288 [(0,.s 0 0x20028421508000 0x8022440502089 0x9241002209 [(19,.s 0 0x2402020108a000 0x1022001000089 0x65001400080209 [(47,.s 0 0x20020001088000 0x8122001002081 0x101400082201 [(43,.c 0 0x20003400088000 0x1008081 0x20800001082001)])]),(43,.s 0 0x2860150a000 0x22440500089 0x5808041000009 [(36,.c 0 0x9001108000 0x1000000108089 0x1808001002009)]),(44,.s 0 0x60020421500000 0x22400508089 0x800201008009 [(36,.s 0 0x120021008000 0x20001100081 0x101000100001 [(3,.c 0 0x20021108000 0x20000100089 0x1001000009)])]),(52,.s 0 0x20020401508000 0x1020400500089 0x41001201000209 [(50,.c 0 0x10020601500000 0x20400508089 0x1008209)])]),(19,.s 0 0x20020a0108a000 0x86022001000088 0x60003400080288 [(47,.c 0 0xa0023801080000 0x82000100a080 0x2080040008a200),(48,.c 0 0x21000a0008a000 0x91002001000080 0xb0001001080200)]),(35,.s 0 0x28c0150a000 0x18820440500088 0x15908041000008 [(9,.s 0 0x28c01508000 0x18820440500088 0x10808041000208 [(48,.c 0 0x841408000 0x20000001100280 0x21000040500200)])]),(36,.s 0 0x1000800110a000 0x9800020108088 0x1809021000208 [(44,.c 0 0x20021108000 0x21000100088 0x101001000008)]),(43,.c 0 0x2860150a000 0x80022440500088 0x5808041000088)]
private def c27_65 : Cert := .s 0 0x24620020488400 0x2a002402481 0x44609002082201 [(17,.s 0 0x60608060488400 0x422000028681 0x2280424a2201 [(36,.s 0 0x10600022088000 0x810800202a081 0x7090000a2201 [(10,.s 0 0x29000080400 0x20000020481 0x80020a2001 [(29,.c 0 0x1020000400 0x20481 0x1002020001)])]),(50,.s 0 0x1000a060488400 0x20000028681 0x280024a2201 [(43,.s 0 0x400000048a400 0xa000420481 0x40080020a0001 [(30,.c 0 0x42000000 0x2020081 0x4000000020001)])])]),(30,.c 0 0x24600082008000 0x8000042008481 0x4600040000601),(31,.s 0 0x1440008208a000 0x2a002408481 0x44428000480601 [(29,.c 0 0x400280a0400400 0x20002408481 0x808200a201)]),(32,.s 0 0x44200120080000 0x20100000681 0x4220002082601 [(39,.s 0 0x40000122000000 0x8000002000681 0x4000100000601 [(43,.c 0 0x4200100000400 0x8000000481 0x4208002000001)])])]
private def c27_66 : Cert := .s 0 0x206091c0488400 0x9a500800028480 0x183080424a2080 [(0,c27_65),(9,.s 0 0x60608160488000 0x422180028280 0x2280c24a0200 [(35,.s 0 0x24400900488000 0x48020100420280 0x644200020a0200 [(30,.c 0 0x842008000 0x8020002020080 0x40020040020200)]),(36,.c 0 0x400022088000 0x18000002020080 0x104010000a0200),(52,.c 0 0x24400182088000 0x10000002428080 0x544000000a0280)]),(29,.s 0 0x604011a0008400 0x8e500000028480 0x101182022080 [(22,.c 0 0x60600020408400 0x500080028480 0x300082422000)]),(37,.c 0 0x64400000088400 0x582080028480 0x41800820a2000),(50,.s 0 0x402080048a400 0xa0180420480 0x40801820a0000 [(30,.c 0 0x20840008400 0xa0080020480 0x800c2020000)])]
private def c27_67 : Cert := .s 0 0x20028424508000 0x80022400520089 0xc0008004020209 [(19,.s 0 0x91022404000000 0x9020400088089 0x40000004088209 [(17,.s 0 0x60400400088000 0x422000028281 0x200200040a0201 [(3,.s 0 0x28402000088000 0x18002004020088 0x104004000a0288 [(0,.u 0x40a0289),(55,.c 0 0x80000 0x4020088 0xa0288)]),(48,.c 0 0x21000000088000 0x1002000020281 0x40a0201)]),(32,.c 0 0x1020104000000 0x1020000080089 0x40000004080209)]),(30,.s 0 0x400044108000 0x88400000128089 0x80000004020209 [(53,.c 0 0x20044100000 0x9020000120089 0x1000004020209)]),(32,.s 0 0x10008024100000 0x8000100100089 0x8104000209 [(55,.c 0 0x28104100000 0x1020020100088 0x1008024000208)]),(52,.s 0 0x20020404508000 0x1020400520089 0x41000004020209 [(46,.c 0 0x10020404500000 0x20400520089 0x40000004020209)])]
private def c27_68 : Cert := .s 0 0x60028460580400 0x80022400520489 0x800080440a2009 [(9,c27_67),(15,.s 0 0x28424508000 0x80022400520089 0xc1008004020009 [(19,.s 0 0x1020400088000 0x81022400020089 0x800000040a0009 [(54,.c 0 0x40000000088000 0x2000028089 0x40a0009)]),(30,.c 0 0x80000040108000 0x9000000128089 0x1000044020009)]),(32,.s 0 0x40020120100400 0x80020000180489 0x80000104082009 [(39,.s 0 0x8104100400 0x88000000100489 0x81008004000009 [(29,.c 0 0x40008024100400 0x100100489 0x1008104000009)]),(48,.c 0 0x1000120000000 0x81000000180481 0x80000104182401)]),(46,.s 0 0x1040a060580000 0x80400000120089 0x800080044a2009 [(34,.s 0 0x408400080000 0x80400000020089 0x800080040a2009 [(29,.c 0 0x8420000000 0x80000400020089 0x80008004022009)])]),(48,.s 0 0x9000a040580400 0x1000000520481 0x10080440a2001 [(29,.c 0 0x20008020500400 0x80000000520481 0x80008004022001)])]
private def r27_2 : Cert := .s 0 0x24620c20588400 0x2a418522489 0x646092000a2209 [(12,c27_63),(23,.s 0 0x20021f8050a400 0x9022400520489 0x61001180820009 [(46,.s 0 0x421e80500000 0x1082a400522088 0x50c08000822008 [(0,.c 0 0x421680500000 0x22400522089 0x40400000822009)]),(49,.c 0 0x3000028090a400 0x3100528488 0x61000500820088),(50,.s 0 0x4020e0050a400 0x22500520489 0x4000100820009 [(31,.c 0 0x14000480502400 0x2400508489 0x4000000808009)]),(55,.c 0 0x2078050a400 0x81020400520488 0x1000180820088)]),(24,c27_64),(25,c27_66),(26,c27_68),(30,.s 0 0x24600a80108400 0x9400008128489 0x25a00040020009 [(9,.s 0 0x24600a80108000 0x88400008128281 0xa4a00040020201 [(3,.s 0 0x400ac0108000 0x88400008128089 0xc0000040020209 [(50,.s 0 0x20a40108000 0x20008120089 0x40020209 [(31,.c 0 0x4000080108000 0x48108089 0x4000040000209)]),(53,.s 0 0x20000040100000 0x8000008120089 0x20000200020209 [(35,.c 0 0x20840100000 0x8020000120088 0x40020208)])]),(49,.c 0 0x20400040108000 0x1400080120080 0x410002c0020200)]),(49,.c 0 0x20400040108400 0x1400080120488 0x410002c0020008),(55,.c 0 0x6002c0108400 0x80400008128488 0x81a00040020008)]),(31,.s 0 0x14520480502400 0x8022418588489 0x44500000088209 [(29,.s 0 0x12848050a400 0x1820430500488 0x419080a0000208 [(0,.s 0 0x284a0508400 0x8020410500489 0x108080002209 [(46,.s 0 0x400284a0500000 0x20400502089 0x8080002209 [(47,.c 0 0x204a0500000 0x420400500081 0x400080002201)])]),(46,.c 0 0x420480502000 0x80020420500088 0x40400020000288)]),(43,.s 0 0x40808058a400 0x80402010108489 0x85808000480009 [(34,.s 0 0x408480008400 0x80400000088489 0x80808080082009 [(50,.c 0 0x400008008a400 0x8000008489 0x4008400080009)])]),(48,.c 0 0x1000808058a400 0x82002008108481 0x82008000480201),(55,.c 0 0x80028480500400 0x820418588488 0x80808008a208)]),(32,.s 0 0x228100180400 0x9a020020100488 0x10308220082288 [(0,.s 0 0x40020120100400 0x8028008180489 0x108300082209 [(43,.c 0 0x208200182400 0x100100489 0x5a08100080009),(48,.c 0 0x10208020180400 0x108100481 0x208300082201),(52,.c 0 0x4020100180400 0x20008100489 0x44000200080209)]),(27,.c 0 0x228100180400 0x90020008100488 0x90308200082208),(35,.s 0 0x228800182400 0x20100100488 0x45a08100080008 [(9,.c 0 0x4020100180000 0x9020800100088 0x45000800080208)]),(43,.c 0 0x208200182400 0x84000100100488 0x1a08100080088)]),(47,.s 0 0x20420c20588400 0x8122418522681 0x205010000a2201 [(43,.s 0 0x8040b800588400 0x420010128481 0x8280004a2001 [(34,.s 0 0x80400c00080400 0x8400020481 0xc080000a2001 [(15,.c 0 0x8c00088000 0x80000400020081 0x808080000a0001)])]),(55,.c 0 0x420420588400 0x80020418520480 0x805000000a2200)]),(48,.s 0 0xa0209000588400 0x12080808128480 0x102882004a2280 [(0,.s 0 0x1020a020588400 0x1000008128481 0x12092004a0201 [(13,.s 0 0x200200582400 0x1002008520481 0x12010000a0001 [(29,.c 0 0x1020500400 0x1000000520481 0x1001200022001)])]),(29,.c 0 0x20000020508400 0x81001000520480 0x1000200022280),(37,.c 0 0x20208000188400 0x1002000120480 0x12082000a2200)]),(49,.s 0 0x60400020188400 0x10403010528488 0x101002000a2288 [(34,.c 0 0x20400420088400 0x10000400020488 0x105000000a2208)]),(55,.s 0 0x208420588400 0x80000418520488 0x803082000a2208 [(46,.s 0 0x408020580000 0x80400008120088 0x800082004a2208 [(34,.s 0 0x408020080000 0x400008022088 0x84000a2208 [(43,.c 0 0x408400080000 0x80400000020088 0x800080000a2008)])])])]
private def c27_69 : Cert := .s 0 0x80088a1108000 0x9002000520849 0x11080d1820049 [(21,.s 0 0x10003b208000 0x8800a01b020049 0x108440220849 [(23,.c 0 0x1020400208000 0x102a400020849 0x40008000a20049),(48,.s 0 0x2068208000 0x8009028841 0x1008001220041 [(55,.s 0 0x68208000 0x8009028840 0x1008001220040 [(43,.c 0 0x1008001008000 0x81000000220040 0x80008041020840)])]),(52,.c 0 0x1000001b008000 0xa228049 0x411020849)]),(25,.s 0 0x1088a2008000 0x80002002420841 0x801090c0020041 [(51,.s 0 0x80018a0008000 0x8008000420841 0x9082020041 [(30,.c 0 0x882008000 0x8000002020041 0xc0020841)]),(52,.c 0 0x10000082408000 0x1802028041 0x420841)]),(27,.s 0 0x10108288008000 0x81001008028049 0x1108440020849 [(20,.c 0 0xc0001080108000 0x1040008128049 0x10000c0020849),(22,.c 0 0x288008000 0x80000008420849 0xc1000080020049)]),(33,.s 0 0x1068201008000 0x81022000420849 0x80048051820049 [(29,.c 0 0x9000031008000 0x89000010420849 0x80100201020049)]),(34,.s 0 0x8ca1008000 0x80040400020049 0x8081020849 [(23,.c 0 0x880808000 0x80048000028049 0x8400820849)]),(36,.s 0 0x20021908000 0x28000120849 0x9001820049 [(48,.s 0 0x8021108000 0x1000000120841 0x1009001020041 [(23,.c 0 0x9000108000 0x1000000128841 0x1008000820041)])]),(52,.s 0 0x10000091908000 0x1000800128049 0x1000011820849 [(22,.c 0 0x881008000 0x1000001420849 0x41000080820049)]),(55,.s 0 0x80e1108000 0x80000000528848 0x81108091020048 [(23,.c 0 0x80008080108000 0x1000000528848 0x1008080820048)])]
private def c27_70 : Cert := .s 0 0x60400031900000 0x8040b800122149 0x8051822949 [(27,.s 0 0xb0401180100000 0x448008122149 0x200091c0022849 [(44,.c 0 0x101180100000 0x8120149 0x100000020849)]),(31,.s 0 0x1840a0e0100000 0x8400000102949 0x108090802149 [(48,.s 0 0x100000c0902000 0xa000100941 0x1008040800141 [(29,.c 0 0x80a0100000 0x102941 0x1008080002141),(55,.c 0 0x80000040900000 0x8080102940 0x10080c0802140)]),(55,.c 0 0x400070900000 0x80408080102148 0x8090802948)]),(32,.s 0 0x40100900000 0x8800102949 0x41048800802149 [(29,.c 0 0x8000120100000 0x8008000102949 0x1108100002149),(55,.s 0 0x100900000 0x8000102948 0x1108000802148 [(43,.c 0 0x80000100100000 0x8000102948 0x1008100002148)])]),(42,.s 0 0x442821900000 0x1400000120849 0x1040041822049 [(28,.c 0 0x40820100000 0x122849 0x40010022049)]),(48,.s 0 0x30002060900000 0x80009801122141 0x20008001822941 [(43,.c 0 0x8000b840100000 0x1122941 0x1008041022141)])]
private def c27_71 : Cert := .s 0 0x2050003b200000 0x8800a01b022149 0x508440222949 [(23,.c 0 0x21420500200000 0x102a400022949 0x40408000a22149),(32,.s 0 0x40020128000100 0x2800a202149 0x8102002849 [(48,.s 0 0x108200100 0x8008002941 0x1008000202041 [(29,.c 0 0x120200000 0x8100002941 0x1008000202141),(43,.c 0 0x80000100200000 0x8100002941 0x1008000202141)]),(55,.s 0 0x120028200100 0x20108000948 0x100102202048 [(39,.s 0 0x80000100200000 0x80128000800 0x8002a200000 [(3,.s 0 0x80000100200000 0x120000808 0x20200008 [(27,.c 0 0x108200000 0x80000008000808 0x80000000200008),(43,.c 0 0x80000100200000 0x8100000808 0x8000200008)])]),(43,.c 0 0x102200100 0x80000002000948 0x80000000202048)])]),(48,.s 0 0x10002068200000 0x8009022941 0x1008001222141 [(55,.s 0 0x69200100 0x8009022940 0x1008000222040 [(43,.c 0 0x81000000200000 0x1008001020940 0x8041222140)])]),(52,.c 0 0x60420009200100 0x20009020949 0x400412220049)]
private def c27_72 : Cert := .s 0 0x60108800100 0x1020808000949 0x1040a02802049 [(39,.s 0 0x1008102000000 0x81000802000809 0xc0008800800009 [(27,.s 0 0x8108000000 0x1000008000809 0x1008200000009 [(55,.s 0 0x8108000000 0x1000008000808 0x1008200000008 [(40,.c 0 0x8108000000 0x80000008000808 0x81008000000008)])]),(33,.s 0 0x8300000000 0x1000100000809 0x1008000800009 [(55,.s 0 0x8300000000 0x1000100000808 0x1008000800008 [(43,.c 0 0x8300000000 0x80000100000808 0x81008000000008)])])]),(54,.c 0 0x90a002100 0xa000949 0x40000100800049),(55,.s 0 0x80020108000100 0x102000a000948 0x1000302002048 [(23,.s 0 0x1000300002000 0x81000000000848 0x80000100800048 [(8,.s 0 0x1000100800000 0x1010200000100 0x10200800800 [(3,.c 0 0x300000100 0x80000000000908 0x80000100800008)])])])]
private def r27_3 : Cert := .s 0 0x20041a9b800000 0xa01b422949 0x61048400822149 [(15,c27_69),(20,c27_70),(21,c27_71),(29,.s 0 0x610005b3000000 0x81049412022149 0x8181022949 [(22,.c 0 0x610000a3000000 0x81000002420849 0x80000281022049),(33,.s 0 0x1420131000000 0x1028000020949 0x508311022149 [(51,.c 0 0x20068021000100 0x20101020949 0x48300022049)]),(41,.s 0 0x200211a1000000 0x80020001020849 0x80001182022049 [(28,.c 0 0x200000b0000000 0x80000010020849 0x80000080022049)])]),(30,.c 0 0x20400a8b000100 0x8900000b020149 0x21400040020849),(32,c27_72),(41,.s 0 0x20421a89000000 0x22009022849 0x20400012822049 [(55,.c 0 0x40029b002000 0x8000001b020848 0x80500000820048)]),(46,.s 0 0x401a8a000100 0xa00a422949 0x40408000822049 [(34,.s 0 0x440880802000 0x408000020949 0x48400820149 [(27,.c 0 0x10048088002100 0x80000008020949 0x80048400020049),(55,.c 0 0x80400400000000 0x8480022948 0x408080822148)]),(42,.s 0 0x1040028a002000 0x200a020849 0x400000820049 [(35,.c 0 0x440800002000 0x400000020848 0x40002820048)]),(55,.s 0 0x40028a002100 0x8000000a420948 0x80400000820048 [(39,.s 0 0x408280000000 0x80400000020808 0x80008002820008 [(27,.c 0 0x8288000000 0x80000008020808 0x80008000020008)])])]),(55,.s 0 0x828b002100 0x8000000b420948 0x81008410020048 [(23,.c 0 0x81000400800000 0x1008480420948 0x8280822148)])]
private def r27_4 : Cert := .s 0 0x1020a0e1105000 0x200090c121049 0xa08383020049 [(22,.s 0 0x2020002b404000 0x8000080b021049 0xc0a00200420049 [(26,.c 0 0x20000024404000 0x80000000421049 0xc0000004020049),(31,.s 0 0x10000080401000 0x82000008001049 0x80800002400049 [(29,.c 0 0xa0001000 0x82000000401049 0x80000082000049)]),(49,.c 0 0x30000023004000 0x2000003420048 0x20000200021048)]),(34,.s 0 0x102080a1005000 0x8200080c021049 0x80208481020049 [(47,.s 0 0x20040029004000 0x80000809021041 0x80040400020041 [(31,.s 0 0x480000000 0x80040408000041 0x80000000001041 [(29,.c 0 0x84a0000000 0x400001041 0x808080000041),(43,.c 0 0x8480000000 0x80000400001041 0x80808000000041)]),(43,.c 0 0x8401004000 0x80000801021041 0x80808000020041)]),(53,.c 0 0x20008021001000 0x200080c021049 0x8401020049)]),(36,.s 0 0x10208021105000 0x1000121049 0xa08003020049 [(27,.s 0 0x10208000105000 0x8121049 0x209000020049 [(47,.c 0 0x10001000105000 0x8121041 0x801000020041)]),(49,.s 0 0x10000023104000 0x2121048 0x1001020048 [(40,.c 0 0x1023004000 0x2008003020048 0x9000021048)])]),(53,.s 0 0x30002060101000 0x200880c121049 0x20808202020049 [(24,.s 0 0x1002a061100000 0x20800101049 0x808201000049 [(40,.c 0 0x20002061000000 0x2008801000049 0x20008000001049),(49,.c 0 0x10002061100000 0x20000000101048 0x20000201000048)])]),(55,.s 0 0x2080e1105000 0x80000100121048 0xa08387020048 [(27,.s 0 0x1c0105000 0x80000008121048 0x80800380020048 [(40,.c 0 0x2081c0004000 0x80000108020048 0x80208080021048)])])]
private def r27_5 : Cert := .s 0 0x228ca5108000 0x80022418120049 0xc5a08085020049 [(25,.s 0 0x1020a0a2008000 0x8e000002028041 0x209080020041 [(35,.c 0 0x228800008000 0x44020000020040 0x40208002020040)]),(33,.s 0 0x1020a029008000 0xd000018028049 0x1208201020049 [(55,.c 0 0x208039008000 0x81000019020048 0x1208200020048)]),(36,.s 0 0x228021108000 0x3020008120049 0x1209001020049 [(47,.c 0 0x21020108000 0x28009120041 0x809001020041)]),(49,.c 0 0x1000a0a1108000 0x2000000128048 0x1008491020048)]
private def r27_6 : Cert := .s 0 0x202000a0104400 0x82008800122549 0x208090022149 [(33,.s 0 0x20000030004400 0x80008000020549 0x8210022149 [(45,.c 0 0x208020000100 0x80000010020149 0x80208200022049)]),(47,.s 0 0x30104400 0x80008800120541 0x808010022141 [(31,.s 0 0x90102400 0x80008000100541 0x808010000141 [(29,.c 0 0x80a0100400 0x10100541 0x808090002041)])])]
private def r27_7 : Cert := .s 0 0x60a081104400 0x3400004120549 0x1a08283022049 [(53,.s 0 0xa001100400 0x3000004120549 0x1808203022049 [(40,.c 0 0x20002001000400 0x2008005022549 0x21008002022049)])]
private def c27_73 : Cert := .s 0 0x120104400 0x200880c102541 0x1008100002041 [(33,.s 0 0x208120004000 0x82000108000501 0x80208200002401 [(6,.s 0 0x200120004000 0x82000108000041 0x80200200000041 [(10,.s 0 0x120000400 0x82000008000441 0x80000300000041 [(43,.c 0 0x300000400 0x80000000000441 0x1000100000041)]),(43,.c 0 0x200100004000 0x81000100000041 0x1200200000041)]),(43,.s 0 0x208300002000 0x80000100000501 0x81208000000401 [(14,.c 0 0x1000100004000 0x81008000000101 0x8300002101)])]),(45,.s 0 0x1208100000000 0x81000808100101 0x80208000102001 [(6,.s 0 0x1200100000000 0x81000808000041 0x80200000000041 [(20,.s 0 0x200100100000 0x80000808100041 0x81200000000041 [(29,.c 0 0x120100000 0x80000000100041 0x1000100000041)]),(29,.c 0 0x200120000000 0x80000100000041 0x1200000000041)]),(29,.s 0 0x208120000000 0x80000100100101 0x81208000100001 [(13,.c 0 0x200120000000 0x80000100102001 0x1200000102001)])]),(55,.c 0 0x120104400 0x8000800c102540 0x100810c002140)]
private def r27_8 : Cert := .s 0 0x2080a1104400 0x300080c120541 0x1208281022041 [(32,c27_73),(55,.s 0 0x2080a5104400 0x80000000122540 0x1208085022140 [(27,.s 0 0x80208080100400 0x1000008120540 0x1208280022040 [(14,.s 0 0x8000104000 0x1000008120140 0x1008200022040 [(40,.c 0 0x1008000004000 0x81000008020140 0x80008000022040)])]),(33,.s 0 0x208021004400 0x80080001020500 0x288200022100 [(6,.c 0 0x200021004400 0x81000001020440 0x1200200020040)])])]
private def orbs_27 : List (Nat × Nat × Cert) := [(1, 0x40012, r27_0), (2, 0x4000000024, r27_1), (7, 0x80280, r27_2), (11, 0xa00800, r27_3), (12, 0x140040411000, r27_4), (15, 0x10020000008000, r27_5), (28, 0x4001010000000, r27_6), (37, 0x68402400000000, r27_7), (48, 0x81000100000000, r27_8)]

set_option maxHeartbeats 2000000 in
private lemma modes_ok_27 : checkModesOk l4_27 cands_27 modes_27 badCols_27 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_27 : checkVmCompatOk cands_27 0x7 0x38 0x1ffc0 0x3ffffe0000 0x4000060000 0x780007801c0 0xff8001f801e18 0x10188060882240 0x2060418102c400 0x41830602100028 0xe6a51a84214883 0x9a082828000005 0xfd56f55045b136 compat_27 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_27 : checkCandsComplete l4_27 cands_27 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma auts_ok_27 : checkAutsOk l4_27 cands_27 auts_27 orbs_27 = true := by decide
private lemma nodup_27 : cands_27.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_27 : chkMode_27 0 (((1 <<< cands_27.length) - 1) - (((1 <<< cands_27.length) - 1) &&& foldOrbs orbs_27 0)) 0x2084a1504420 0x2004d0c560549 0xa0c383062049 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_0 : checkCertG chkMode_27 compat_27 0x2 0x1bfbeffffefff8 6 r27_0 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_1 : checkCertG chkMode_27 compat_27 0x4 0x67ffdffffbffe8 6 r27_1 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_2 : checkCertG chkMode_27 compat_27 0x80 0xfffabfffdab609 6 r27_2 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_3 : checkCertG chkMode_27 compat_27 0x800 0xf95fbffbf2a149 6 r27_3 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_4 : checkCertG chkMode_27 compat_27 0x1000 0xf2afbfef524049 6 r27_4 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_5 : checkCertG chkMode_27 compat_27 0x8000 0xdfabbebf120049 6 r27_5 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_6 : checkCertG chkMode_27 compat_27 0x10000000 0xe2a98aa0126549 6 r27_6 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_7 : checkCertG chkMode_27 compat_27 0x2000000000 0x63e98287126549 6 r27_7 = true := by decide
set_option maxHeartbeats 4000000 in
private lemma orb_ok_27_8 : checkCertG chkMode_27 compat_27 0x1000000000000 0x82298bad126541 6 r27_8 = true := by decide
private lemma orbs_ok_27 : checkOrbsG chkMode_27 compat_27 ((1 <<< cands_27.length) - 1) orbs_27 = true := by
  change checkOrbsG chkMode_27 compat_27 0xffffffffffffff [(1, 0x40012, r27_0), (2, 0x4000000024, r27_1), (7, 0x80280, r27_2), (11, 0xa00800, r27_3), (12, 0x140040411000, r27_4), (15, 0x10020000008000, r27_5), (28, 0x4001010000000, r27_6), (37, 0x68402400000000, r27_7), (48, 0x81000100000000, r27_8)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffffffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0xffffffffffffff - 0x2) &&& compat_27 1) = 0x1bfbeffffefff8 by decide, orb_ok_27_0, Bool.true_and]
  rw [show (0xffffffffffffff - (0xffffffffffffff &&& 0x40012)) = 0xfffffffffbffed by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffffbffed &&& (1 <<< 2)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 2) = 0x4 by decide, show ((0xfffffffffbffed - 0x4) &&& compat_27 2) = 0x67ffdffffbffe8 by decide, orb_ok_27_1, Bool.true_and]
  rw [show (0xfffffffffbffed - (0xfffffffffbffed &&& 0x4000000024)) = 0xffffbffffbffc9 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffbffffbffc9 &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0xffffbffffbffc9 - 0x80) &&& compat_27 7) = 0xfffabfffdab609 by decide, orb_ok_27_2, Bool.true_and]
  rw [show (0xffffbffffbffc9 - (0xffffbffffbffc9 &&& 0x80280)) = 0xffffbffff3fd49 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffbffff3fd49 &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0xffffbffff3fd49 - 0x800) &&& compat_27 11) = 0xf95fbffbf2a149 by decide, orb_ok_27_3, Bool.true_and]
  rw [show (0xffffbffff3fd49 - (0xffffbffff3fd49 &&& 0xa00800)) = 0xffffbfff53f549 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffbfff53f549 &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0xffffbfff53f549 - 0x1000) &&& compat_27 12) = 0xf2afbfef524049 by decide, orb_ok_27_4, Bool.true_and]
  rw [show (0xffffbfff53f549 - (0xffffbfff53f549 &&& 0x140040411000)) = 0xffebbfbf12e549 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffebbfbf12e549 &&& (1 <<< 15)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 15) = 0x8000 by decide, show ((0xffebbfbf12e549 - 0x8000) &&& compat_27 15) = 0xdfabbebf120049 by decide, orb_ok_27_5, Bool.true_and]
  rw [show (0xffebbfbf12e549 - (0xffebbfbf12e549 &&& 0x10020000008000)) = 0xefe9bfbf126549 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xefe9bfbf126549 &&& (1 <<< 28)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 28) = 0x10000000 by decide, show ((0xefe9bfbf126549 - 0x10000000) &&& compat_27 28) = 0xe2a98aa0126549 by decide, orb_ok_27_6, Bool.true_and]
  rw [show (0xefe9bfbf126549 - (0xefe9bfbf126549 &&& 0x4001010000000)) = 0xebe9afaf126549 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xebe9afaf126549 &&& (1 <<< 37)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 37) = 0x2000000000 by decide, show ((0xebe9afaf126549 - 0x2000000000) &&& compat_27 37) = 0x63e98287126549 by decide, orb_ok_27_7, Bool.true_and]
  rw [show (0xebe9afaf126549 - (0xebe9afaf126549 &&& 0x68402400000000)) = 0x83a98baf126549 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x83a98baf126549 &&& (1 <<< 48)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 48) = 0x1000000000000 by decide, show ((0x83a98baf126549 - 0x1000000000000) &&& compat_27 48) = 0x82298bad126541 by decide, orb_ok_27_8, Bool.true_and]
  rw [show (0x83a98baf126549 - (0x83a98baf126549 &&& 0x81000100000000)) = 0x2a98aaf126549 by decide]
  rfl
private lemma only_target_27 : onlyTargetOrbs 0x40a0289 orbs_27 = true := by decide
private lemma tstar27_fwd : (List.range cands_27.length).all (fun i => if (0x40a0289 : Nat).testBit i then tstar27Masks.contains (cands_27.getD i 0) else true) = true := by decide
private lemma tstar27_bwd : tstar27Masks.all (fun m => (List.range cands_27.length).any (fun i => (0x40a0289 : Nat).testBit i && (cands_27.getD i 0 == m))) = true := by decide

private lemma solve_k6_main {L : Finset Block13}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hWne2 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≠ 2)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hK6 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty) :
    False := by
  have hW0_le1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1 := by
    have hle2 := w0_le_two_of_n4_eq_6 hlin hn4
    have heq : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) =
        (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) := by
      ext v; simp
    rw [heq]; omega
  obtain ⟨σ, code, hcode3, hL4_tgt⟩ := k6_classify hlin hn4 hW0_le1 hK6
  let L' := mapFam σ L
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; rw [mapBlk_card]; exact hsize x hx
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
  have hL'_Mcore := mapFam_hMcore σ hMcore
  have hcases : code = 0 ∨ code = 1 ∨ code = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- Class 19
    have hL4_19 : ∀ m, (∃ b ∈ L'.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_19 := hL4_tgt
    obtain ⟨_, _, _, Pt, hPt, _⟩ :=
      solve_class_of_orbs modes_ok_19 vm_ok_19 comp_ok_19 auts_ok_19 nodup_19 root_col_19 orbs_ok_19
        hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_19 hL'_no7
    exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_19 Pt]; decide)
  · -- Class 20
    have hL4_20 : ∀ m, (∃ b ∈ L'.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_20 := hL4_tgt
    obtain ⟨_, _, _, Pt, hPt, _⟩ :=
      solve_class_of_orbs modes_ok_20 vm_ok_20 comp_ok_20 auts_ok_20 nodup_20 root_col_20 orbs_ok_20
        hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_20 hL'_no7
    exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_20 Pt]; decide)
  · -- Class 27 -> unique Pt = 0x40a0289 -> close_cls27_Tstar!
    have hL4_27 : ∀ m, (∃ b ∈ L'.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_27 := hL4_tgt
    obtain ⟨g, hg_in, hgp, Pt, hPt, hPt_bits⟩ :=
      solve_class_of_orbs modes_ok_27 vm_ok_27 comp_ok_27 auts_ok_27 nodup_27 root_col_27 orbs_ok_27
        hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_27 hL'_no7
    have hPt_eq : Pt = 0x40a0289 := onlyTargetOrbs_imp only_target_27 hPt
    subst hPt_eq
    let τ := permOfList g hgp
    let L'' := mapFam τ L'
    have hL''_size : ∀ a ∈ L'', 2 ≤ a.card := by
      intro a ha; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; rw [mapBlk_card]; exact hL'_size x hx
    have hL''_lin : ∀ a ∈ L'', ∀ b ∈ L'', a ≠ b → (a ∩ b).card ≤ 1 := by
      intro a ha b hb hne
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      rw [mapBlk_inter, mapBlk_card]; exact hL'_lin x hx y hy (fun h => hne (h ▸ rfl))
    have hL''_b4 : ∀ b ∈ L'', b.card ≤ 4 := by
      intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [mapBlk_card]; exact hL'_b4 x hx
    have hL''_Mcore := mapFam_hMcore τ hL'_Mcore
    have hL''4_eq : ∀ m, (∃ b ∈ L''.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ canon27Masks := by
      have hauts_perm := ((Bool.and_eq_true _ _).mp auts_ok_27).1
      have hg_spec := List.all_eq_true.mp hauts_perm g hg_in
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hg_spec
      have hgl4 := hg_spec.1.2
      intro m
      have hsub4 : ((L''.filter fun b => b.card = 4).image blkMask) ⊆ l4_27.toFinset := by
        intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        obtain ⟨hbL'', hbc4⟩ := mem_filter.mp hb
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL''
        rw [blkMask_mapBlk_permOfList]
        exact List.mem_toFinset.mpr (hgl4 _ ((hL4_27 _).mp ⟨a, mem_filter.mpr ⟨ha, by simpa [mapBlk_card] using hbc4⟩, rfl⟩))
      have hcard_img : ((L''.filter fun b => b.card = 4).image blkMask).card = 6 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h)]
        dsimp only [L'']
        rw [mapFam_filter_card τ L' (· = 4), Finset.card_image_of_injective _ (mapBlk_inj τ), hL'_n4]
      have hl4_c : l4_27.toFinset.card ≤ 6 := by decide
      have heq := Finset.eq_of_subset_of_card_le hsub4 (by omega)
      have hl4_eq : l4_27 = canon27Masks := by decide
      rw [← hl4_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩; exact List.mem_toFinset.mp (heq ▸ mem_image.mpr ⟨b, hb, rfl⟩)
      · intro hm; exact mem_image.mp (heq.symm ▸ List.mem_toFinset.mpr hm)
    have hL''3_eq : ∀ m, m ∈ l3star27Masks ↔ ∃ b ∈ L''.filter (fun b => 3 ≤ b.card), blkMask b = m := by
      intro m
      simp only [l3star27Masks, List.mem_append]
      constructor
      · rintro (hm4 | hm3)
        · obtain ⟨b, hb, rfl⟩ := (hL''4_eq m).mpr hm4
          exact ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb).1, by have := (mem_filter.mp hb).2; omega⟩, rfl⟩
        · have hbwd := List.all_eq_true.mp tstar27_bwd m hm3
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hbwd
          obtain ⟨i, hil, hbit, him⟩ := hbwd
          have hdec := (hPt_bits i hil).symm.trans hbit
          obtain ⟨b, hb3, hbm⟩ := of_decide_eq_true hdec
          exact ⟨b, mem_filter.mpr ⟨(mem_filter.mp hb3).1, by have := (mem_filter.mp hb3).2; omega⟩, hbm.trans him⟩
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨hbL'', hb34⟩ := mem_filter.mp hb
        have hb4_le := hL''_b4 b hbL''
        rcases (by omega : b.card = 3 ∨ b.card = 4) with h3 | h4
        · right
          have hL''4_l4 : ∀ x, (∃ a ∈ L''.filter (fun a => a.card = 4), blkMask a = x) ↔ x ∈ l4_27 := by
            intro x; rw [hL''4_eq x]; rfl
          obtain ⟨i, hil, hic⟩ := cands_mem_of_complete comp_ok_27 hL''_lin hL''4_l4 hbL'' h3
          have hbit : (0x40a0289 : Nat).testBit i = true := by
            rw [hPt_bits i hil]; exact decide_eq_true ⟨b, mem_filter.mpr ⟨hbL'', h3⟩, hic.symm⟩
          have hfwd := List.all_eq_true.mp tstar27_fwd i (List.mem_range.mpr hil)
          rw [if_pos hbit, List.contains_iff_mem, hic] at hfwd
          exact hfwd
        · left
          exact (hL''4_eq (blkMask b)).mp ⟨b, mem_filter.mpr ⟨hbL'', h4⟩, rfl⟩
    exact close_cls27_Tstar hL''_size hL''_lin hL''_b4 hL''_Mcore hL''3_eq

end E19K6Data

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro L _L3 hsize hlin hcov hMcore _hL3_ge8 hL3_le13 _hL_ge33 _hL_le44 _hsupp hb4 hn4 _hno3 hWne2 hno7 hK6
  exact False.elim (E19K6Data.solve_k6_main hsize hlin hMcore hL3_le13 hb4 hn4 hWne2 hno7 hK6)

