import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H4.R1.H3`
(isomorphism classes `['16']`) via finite orbit-reduced 7-coloring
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
lemma n45_classify {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) :
    ∃ (σ : Equiv.Perm (Fin 13)) (cid : Nat), cid < 17 ∧
      ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid := by
  by_cases hdisj : ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b
  · exact n45_classify_disj hlin hn4 hno3 hdisj
  · have hK5 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty := by
      intro a ha b hb ca cb
      by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact hdisj ⟨a, ha, b, hb, ca, cb, Finset.disjoint_iff_inter_eq_empty.mpr hne⟩
    by_cases hd3 : ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card
    · exact n45_classify_star hlin hn4 hK5 hd3
    · push Not at hd3
      obtain ⟨σ, hσ⟩ := n45_classify_k5_deg2 hlin hn4 hK5 (fun v => Nat.lt_succ_iff.mp (hd3 v))
      exact ⟨σ, 16, by decide, hσ⟩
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
lemma n45_h1_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 0)
    (hd : maskDisjOrd (n45TargetMasks cid) = 4) :
    cid = 1 ∨ cid = 2 ∨ cid = 3 ∨ cid = 4 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) == 4) ||
    ([1, 2, 3, 4] : List Nat).contains c) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  simp only [hw, hd, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at h
  exact h
lemma n45_h2_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 0)
    (hd : maskDisjOrd (n45TargetMasks cid) ≠ 4) :
    cid = 0 ∨ cid = 5 ∨ cid = 6 ∨ cid = 7 ∨ cid = 8 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) != 4) ||
    ([0, 5, 6, 7, 8] : List Nat).contains c) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  have hne : (maskDisjOrd (n45TargetMasks cid) != 4) = true := bne_iff_ne.mpr hd
  simp only [hw, hne, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at h
  exact h
lemma n45_h3_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 1)
    (hd : maskDisjOrd (n45TargetMasks cid) = 2)
    (ha : maskHasAll2 (n45TargetMasks cid) = true) :
    cid = 9 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) == 2 && maskHasAll2 (n45TargetMasks c)) ||
    c == 9) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  simp only [hw, hd, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h
lemma n45_h4_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 1)
    (hd : maskDisjOrd (n45TargetMasks cid) ≠ 0)
    (hnot : ¬ (maskDisjOrd (n45TargetMasks cid) = 2 ∧ maskHasAll2 (n45TargetMasks cid) = true)) :
    cid = 10 ∨ cid = 11 ∨ cid = 12 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) != 0 &&
      !(maskDisjOrd (n45TargetMasks c) == 2 && maskHasAll2 (n45TargetMasks c))) ||
    ([10, 11, 12] : List Nat).contains c) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  have hne : (maskDisjOrd (n45TargetMasks cid) != 0) = true := bne_iff_ne.mpr hd
  have hnb : (!(maskDisjOrd (n45TargetMasks cid) == 2 && maskHasAll2 (n45TargetMasks cid))) = true := by
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases h2 : maskDisjOrd (n45TargetMasks cid) = 2
    · right; cases ha : maskHasAll2 (n45TargetMasks cid); rfl; exact absurd ⟨h2, ha⟩ hnot
    · left; exact beq_false_of_ne h2
  simp only [hw, hne, hnb, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at h
  exact h
lemma n45_h5_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 1)
    (hd : maskDisjOrd (n45TargetMasks cid) = 0) :
    cid = 13 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) == 0) ||
    c == 13) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  simp only [hw, hd, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h
lemma n45_h6_cids (cid : Nat) (hcid : cid < 17)
    (hw : maskW0Count (n45TargetMasks cid) = 2)
    (hd : maskDisjOrd (n45TargetMasks cid) = 0) :
    cid = 15 := by
  have hall : (List.range 17).all (fun c =>
    !(maskW0Count (n45TargetMasks c) == 2 && maskDisjOrd (n45TargetMasks c) == 0) ||
    c == 15) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  simp only [hw, hd, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  exact h
lemma n45_h7_cids (cid : Nat) (hcid : cid < 17)
    (hw : 2 ≤ maskW0Count (n45TargetMasks cid))
    (hnot : ¬ (maskW0Count (n45TargetMasks cid) = 2 ∧ maskDisjOrd (n45TargetMasks cid) = 0)) :
    cid = 14 ∨ cid = 16 := by
  have hall : (List.range 17).all (fun c =>
    !(decide (2 ≤ maskW0Count (n45TargetMasks c)) &&
      !(maskW0Count (n45TargetMasks c) == 2 && maskDisjOrd (n45TargetMasks c) == 0)) ||
    ([14, 16] : List Nat).contains c) = true := by decide
  have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
  have hge : decide (2 ≤ maskW0Count (n45TargetMasks cid)) = true := decide_eq_true hw
  have hnb : (!(maskW0Count (n45TargetMasks cid) == 2 && maskDisjOrd (n45TargetMasks cid) == 0)) = true := by
    rw [Bool.not_eq_true', Bool.and_eq_false_iff]
    by_cases h2 : maskW0Count (n45TargetMasks cid) = 2
    · right; by_cases h0 : maskDisjOrd (n45TargetMasks cid) = 0
      · exact absurd ⟨h2, h0⟩ hnot
      · exact beq_false_of_ne h0
    · left; exact beq_false_of_ne h2
  simp only [hge, hnb, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem,
      List.mem_cons, List.not_mem_nil, or_false] at h
  exact h
lemma disj_of_D4_ne_zero {L : Finset Block13}
    (hd : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card ≠ 0) :
    ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b := by
  obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨hmem, hdisj⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hmem
  exact ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hdisj⟩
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

private def l4_16 : List Nat := [0xf,0x71,0x192,0x2a4,0x348]
private def cands_16 : List Nat := [0x481,0x881,0x1081,0x501,0x901,0x1101,0x601,0xa01,0x1201,0xc01,0x1401,0x1801,0x422,0x822,0x1022,0x442,0x842,0x1042,0x602,0xa02,0x1202,0xc02,0x1402,0x1802,0x414,0x814,0x1014,0x444,0x844,0x1044,0x504,0x904,0x1104,0xc04,0x1404,0x1804,0x418,0x818,0x1018,0x428,0x828,0x1028,0x488,0x888,0x1088,0xc08,0x1408,0x1808,0x610,0xa10,0x1210,0xc10,0x1410,0x1810,0x520,0x920,0x1120,0xc20,0x1420,0x1820,0x4c0,0x8c0,0x10c0,0xc40,0x1440,0x1840,0xc80,0x1480,0x1880,0xd00,0x1500,0x1900,0xe00,0x1600,0x1a00,0x1c00]
private def compat_16 (i : Nat) : Nat := (if i < 38 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xff3effffbfffffff9b0 else 0xfebdffff7fffffff568) else (if i < 3 then 0xfe7bfffeffffffff2d8 else 0xf9fffbfffffbffff986)) else (if i < 6 then (if i < 5 then 0xf5fff7fffff7ffff545 else 0xf3ffefffffefffff2c3) else (if i < 7 then 0xcfffffefffffffbf836 else (if i < 8 then 0xafffffdfffffff7f42d else 0x9fffffbffffffeff21b)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x6db7df7dffdffdff124 else 0x5b6fbefbffbffbff092) else (if i < 12 then 0x36df7df7ff7ff7ff049 else (if i < 13 then 0xffff9bfff7fff9b0fff else 0xffff57ffeffff568fff))) else (if i < 16 then (if i < 15 then 0xffff2fffdffff2d8fff else 0xffe6ffffffff7986fff) else (if i < 17 then 0xffd5fffffffef545fff else (if i < 18 then 0xffcbfffffffdf2c3fff else 0xcfffffeffffff836fbf))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0xafffffdffffff42df7f else 0x9fffffbffffff21beff) else (if i < 22 then 0x6db7df7dffdff124dff else 0x5b6fbefbffbff092bff)) else (if i < 25 then (if i < 24 then 0x36df7df7ff7ff0497ff else 0xfffffe6ffe9b0ffffff) else (if i < 26 then 0xfffffd5ffd568ffffff else (if i < 27 then 0xfffffcbffb2d8ffffff else 0xffe6ffffff986ff7fff)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0xffd5ffffff545feffff else 0xffcbffffff2c3fdffff) else (if i < 31 then 0xf9fffbffff836fffff7 else (if i < 32 then 0xf5fff7ffff42dffffef else 0xf3ffefffff21bffffdf))) else (if i < 35 then (if i < 34 then 0x6db7df7dff124dffdff else 0x5b6fbefbff092bffbff) else (if i < 36 then 0x36df7df7ff0497ff7ff else (if i < 37 then 0xfffffe69b0ffeffffff else 0xfffffd5568ffdffffff)))))) else (if i < 57 then (if i < 47 then (if i < 42 then (if i < 40 then (if i < 39 then 0xfffffcb2d8ffbffffff else 0xffff9bf986fffffefff) else (if i < 41 then 0xffff57f545fffffdfff else 0xffff2ff2c3fffffbfff)) else (if i < 44 then (if i < 43 then 0xff3efff836ffffffffe else 0xfebdfff42dffffffffd) else (if i < 45 then 0xfe7bfff21bffffffffb else (if i < 46 then 0x6db7df7124dffdffdff else 0x5b6fbef092bffbffbff)))) else (if i < 52 then (if i < 49 then (if i < 48 then 0x36df7df0497ff7ff7ff else 0xcffffe0ffeffefbffbf) else (if i < 50 then 0xaffffd0ffdffdf7ff7f else (if i < 51 then 0x9ffffc8ffbffbeffeff else 0x6db7dc4dfcdfcdffdff))) else (if i < 54 then (if i < 53 then 0x5b6fbc2bfabfabffbff else 0x36df7c17f97f97ff7ff) else (if i < 55 then 0xf9ff83fff7fbfffeff7 else (if i < 56 then 0xf5ff43ffeff7fffdfef else 0xf3ff23ffdfeffffbfdf))))) else (if i < 66 then (if i < 61 then (if i < 59 then (if i < 58 then 0x6db7137de7dffdfcdff else 0x5b6f0afbd7bffbfabff) else (if i < 60 then 0x36df05f7cf7ff7f97ff else 0xff20ffffbfff7ff7ffe)) else (if i < 63 then (if i < 62 then 0xfe90ffff7ffeffefffd else 0xfe48fffefffdffdfffb) else (if i < 64 then 0x6d84df7dffde7de7dff else (if i < 65 then 0x5b42befbffbd7bd7bff else 0x36c17df7ff7cf7cf7ff)))) else (if i < 71 then (if i < 68 then (if i < 67 then 0x6c34df7d3fdffdffdfc else 0x5a2abefabfbffbffbfa) else (if i < 69 then 0x36197df67f7ff7ff7f9 else (if i < 70 then 0x61b7d37dffd3fdffde7 else 0x516faafbffabfbffbd7))) else (if i < 73 then (if i < 72 then 0x30df65f7ff67f7ff7cf else 0xdb7df4dffdffd3fd3f) else (if i < 74 then 0xb6fbeabffbffabfabf else (if i < 75 then 0x6df7d97ff7ff67f67f else 0x71c71ff1ff1ff1ff)))))))
private def modes_16 : List (List Nat) := [[0,1,2,3,4]]
private def badCols_16 : List (List Nat) := [[0xffffffffffff,0x3ffff03f03f03ffff,0xfc71ff1c71c7fff03f,0x71c7fc71f8fff1c71c7,0x7e3f1c7fff1f81f81f8,0x0,0x0]]
private def auts_16 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,1,2,3,4,5,6,7,8,9,11,12,10],[0,1,2,3,4,5,6,7,8,9,12,10,11],[0,1,3,2,4,6,5,8,7,9,10,11,12],[0,1,3,2,4,6,5,8,7,9,10,12,11],[0,2,1,3,5,4,6,7,9,8,10,11,12],[0,2,1,3,5,4,6,7,9,8,11,12,10],[0,2,1,3,5,4,6,7,9,8,12,10,11],[0,2,3,1,5,6,4,9,7,8,10,11,12],[0,2,3,1,5,6,4,9,7,8,11,10,12],[0,2,3,1,5,6,4,9,7,8,11,12,10],[0,3,1,2,6,4,5,8,9,7,10,11,12],[0,3,1,2,6,4,5,8,9,7,11,10,12],[0,3,1,2,6,4,5,8,9,7,12,10,11],[1,0,2,3,4,7,8,5,6,9,10,11,12],[1,0,2,3,4,7,8,5,6,9,11,12,10],[1,0,2,3,4,7,8,5,6,9,12,10,11],[1,2,0,3,7,4,8,5,9,6,10,11,12],[1,2,0,3,7,4,8,5,9,6,11,10,12],[1,2,0,3,7,4,8,5,9,6,11,12,10],[1,2,3,0,7,8,4,9,5,6,10,11,12],[1,2,3,0,7,8,4,9,5,6,11,10,12],[1,2,3,0,7,8,4,9,5,6,11,12,10],[2,0,1,3,5,7,9,4,6,8,10,11,12],[2,0,1,3,5,7,9,4,6,8,11,10,12],[2,0,1,3,5,7,9,4,6,8,12,10,11],[2,1,0,3,7,5,9,4,8,6,10,11,12],[2,1,0,3,7,5,9,4,8,6,10,12,11],[2,1,0,3,7,5,9,4,8,6,11,10,12],[2,1,0,3,7,5,9,4,8,6,11,12,10],[2,1,0,3,7,5,9,4,8,6,12,10,11],[2,1,3,0,7,9,5,8,4,6,10,11,12],[2,1,3,0,7,9,5,8,4,6,10,12,11],[2,1,3,0,7,9,5,8,4,6,11,10,12],[2,1,3,0,7,9,5,8,4,6,11,12,10],[2,3,1,0,9,7,5,8,6,4,10,11,12],[2,3,1,0,9,7,5,8,6,4,11,10,12],[2,3,1,0,9,7,5,8,6,4,11,12,10],[3,0,1,2,6,8,9,4,5,7,10,11,12],[3,0,1,2,6,8,9,4,5,7,11,10,12],[3,0,1,2,6,8,9,4,5,7,12,10,11],[3,1,0,2,8,6,9,4,7,5,10,11,12],[3,1,0,2,8,6,9,4,7,5,10,12,11],[3,1,0,2,8,6,9,4,7,5,11,10,12],[3,1,0,2,8,6,9,4,7,5,12,10,11],[3,1,2,0,8,9,6,7,4,5,10,11,12],[3,1,2,0,8,9,6,7,4,5,10,12,11],[3,2,0,1,9,6,8,5,7,4,10,11,12],[3,2,0,1,9,6,8,5,7,4,11,10,12],[3,2,0,1,9,6,8,5,7,4,12,10,11],[0,4,5,6,1,2,3,7,8,9,10,11,12],[0,4,5,6,1,2,3,7,8,9,10,12,11],[0,4,5,6,1,2,3,7,8,9,11,12,10],[0,4,5,6,1,2,3,7,8,9,12,10,11],[0,4,6,5,1,3,2,8,7,9,10,11,12],[0,4,6,5,1,3,2,8,7,9,10,12,11],[0,5,4,6,2,1,3,7,9,8,10,11,12],[0,5,4,6,2,1,3,7,9,8,11,12,10],[0,5,4,6,2,1,3,7,9,8,12,10,11],[0,5,6,4,2,3,1,9,7,8,10,11,12],[0,5,6,4,2,3,1,9,7,8,11,10,12],[0,5,6,4,2,3,1,9,7,8,11,12,10],[0,6,4,5,3,1,2,8,9,7,10,11,12],[0,6,4,5,3,1,2,8,9,7,11,10,12],[0,6,4,5,3,1,2,8,9,7,12,10,11],[4,0,5,6,1,7,8,2,3,9,11,10,12],[4,0,5,6,1,7,8,2,3,9,12,10,11],[5,0,4,6,2,7,9,1,3,8,10,11,12],[5,0,4,6,2,7,9,1,3,8,11,10,12],[5,0,4,6,2,7,9,1,3,8,11,12,10],[5,0,4,6,2,7,9,1,3,8,12,10,11],[5,0,6,4,2,9,7,3,1,8,10,11,12],[5,0,6,4,2,9,7,3,1,8,11,10,12],[5,0,6,4,2,9,7,3,1,8,11,12,10],[5,6,0,4,9,2,7,3,8,1,10,11,12],[5,6,0,4,9,2,7,3,8,1,11,10,12],[5,6,0,4,9,2,7,3,8,1,11,12,10],[6,0,4,5,3,8,9,1,2,7,11,10,12],[6,0,4,5,3,8,9,1,2,7,12,10,11],[1,4,7,8,0,2,3,5,6,9,11,10,12],[1,4,7,8,0,2,3,5,6,9,11,12,10],[1,7,4,8,2,0,3,5,9,6,10,11,12],[1,7,4,8,2,0,3,5,9,6,11,10,12],[1,7,4,8,2,0,3,5,9,6,11,12,10],[1,7,4,8,2,0,3,5,9,6,12,10,11],[1,7,8,4,2,3,0,9,5,6,11,10,12],[1,7,8,4,2,3,0,9,5,6,11,12,10],[1,8,4,7,3,0,2,6,9,5,10,11,12],[1,8,4,7,3,0,2,6,9,5,11,10,12],[1,8,4,7,3,0,2,6,9,5,12,10,11],[4,1,7,8,0,5,6,2,3,9,10,11,12],[4,1,7,8,0,5,6,2,3,9,10,12,11],[4,1,8,7,0,6,5,3,2,9,10,11,12],[4,1,8,7,0,6,5,3,2,9,10,12,11],[7,1,4,8,2,5,9,0,3,6,10,11,12],[7,1,4,8,2,5,9,0,3,6,10,12,11],[2,9,5,7,3,0,1,6,8,4,10,11,12],[2,9,5,7,3,0,1,6,8,4,11,10,12],[2,9,5,7,3,0,1,6,8,4,12,10,11],[9,7,2,5,8,3,6,1,4,0,10,11,12],[9,7,2,5,8,3,6,1,4,0,10,12,11],[9,7,5,2,8,6,3,4,1,0,10,11,12],[9,7,5,2,8,6,3,4,1,0,10,12,11],[9,8,3,6,7,2,5,1,4,0,10,11,12],[9,8,3,6,7,2,5,1,4,0,10,12,11],[9,8,6,3,7,5,2,4,1,0,10,11,12],[9,8,6,3,7,5,2,4,1,0,10,12,11]]
private def chkMode_16 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0xfff 0xfff000 0xfff000000 0xfff000000000 0x3f007007000000 0xfc0038000007000 0x3f000000038038000 0x1c70001c0000000007 0xe001c00001c0000038 0x70000070000001c01c0 0xb6d9659649649649649 0xdb6aaaaa92a92a92a92 0xedb4d34d24d24d24d24 badCols_16 m U b0 b1 b2
private def c16_0 : Cert := .ds 0 [(38,.s 0 0x2204000084001040080 0x21200001c030001120 0x60000080118011a1 [(15,.ds 0x51d3b38c7f [(32,.c 0 0x200000094001008100 0x200040200c110008080 0x2098101800181),(61,.dc 0x24f8a9461f0460ec2e)]),(32,.dc 0x92d02)]),(29,.ds 0x3b82c [(8,.s 0 0x202000580001000100 0x41a020049000 0x2000082001849101 [(41,.dc 0x8b1ef53d2e31c921f866)]),(12,.ds 0x8a9ee6596253d474b0eb1983b [(46,.dc 0x8a5ef71d916397257d430f82f),(73,.dc 0x8a5ef71d8e5995a50c3e)]),(49,.c 0 0x2202000480001000020 0x200000138020048000 0x20001a0001848021),(56,.c 0 0x100182001048080 0x200200041a020008000 0x2002100400001800081),(61,.c 0 0x20000001220010480a0 0x240041a020008020 0x2400528001800081)]),(12,.s 0 0x210002102100001080 0x100004b2011000120 0x20901018011a1 [(56,.ds 0x92df6 [(50,.ds 0x1963983b [(62,.dc 0x1f7)])]),(62,.ds 0x1f6 [(32,.c 0 0x2200000092100000001 0x200004420010001180 0x4012111801101)])]),(56,.ds 0x22f7d9975995a4b0c611c3e [(40,.ds 0x24f8a9ef50ce7 [(46,.ds 0x174 [(15,.dc 0x7f),(18,.dc 0x97)]),(18,.dc 0x22c80d625183b)]),(61,.dc 0x2297b9c66458f5dd6710c3b)]),(49,.s 0 0x202000580001000120 0x200400038110048000 0x2000090101848121 [(73,.dc 0x7d9e963d5a5182f)]),(32,.c 0 0x14000182101048080 0x201240043a010008100 0x6400528011800081),(61,.dc 0x9262f5892c3183b)]
private def c16_1 : Cert := .s 0 0x3018000292000048120 0x1c400528011008090 0x40003920018001b1 [(57,.ds 0x1ee5dd4f4dd2c408fa3acc6 [(70,.ds 0x8d07f [(49,.dc 0x8c5cf5894b4d0ef1f024),(62,.dc 0x8c95a52d343fc971f03e)]),(73,.ds 0x7c5c6 [(32,.dc 0x93def72d665694e4d0e70f826),(49,.dc 0x18f4d024)]),(56,.ds 0x81dc6589343bc43 [(46,.ds 0x172 [(49,.dc 0x1cf7057311824),(18,.ds 0x97 [(7,.dc 0x3b)])]),(49,.dc 0x63c24)]),(62,.dc 0x1f672d5a3fce710c3e0b026),(49,.dc 0x20173d735894b4d1073bc24)]),(69,c16_0),(70,.ds 0x134 [(61,.ds 0x6f9965ad4f50d2c3f8eb [(49,.ds 0x18e3e8ee19843 [(55,.ds 0x1bf [(41,.dc 0x14b)])]),(12,.ds 0x66 [(55,.dc 0x90e327b9b9)])]),(31,.ds 0xfa [(72,.c 0 0x400004086080009100 0x13e021000000 0x4120081809101),(50,.c 0 0x404000182080049000 0x23a021008080 0x4000120081841081),(12,.c 0 0x4000001a6080000001 0x404002212020001180 0x40020240a1801081),(29,.dc 0x53ceb)]),(50,.s 0 0x4080003a0001000090 0x800020a030049000 0x122001849091 [(40,.dc 0x90a347e5f75894731c921f866),(72,.c 0 0x1400004082000009000 0x40000012a031000010 0x41a0001809011),(62,.dc 0x7d94b)]),(55,.ds 0x1bf [(7,.c 0 0x408000286000049000 0x8000328031000080 0x126001849081),(12,.ds 0x5a866 [(29,.ds 0xeb [(41,.dc 0x8c9b953cbc)])]),(29,.dc 0x91dff6f96b5895a53d2c3acc6)]),(12,.ds 0x5a866 [(40,.dc 0x1433ace6),(29,.dc 0x53ceb)]),(29,.dc 0x53ceb)]),(12,.ds 0x66 [(45,.ds 0x80dee6fd6a4d1023ace60ec24 [(31,.ds 0x7c5965b14f3e82c [(38,.dc 0x20171d6b0fc2e),(56,.dc 0x1f7)]),(56,.ds 0x196 [(73,.dc 0x925f67a5c76396638c3e)]),(41,.c 0 0x14002200120001090 0x12000020011000130 0x60020000218011a1),(73,.dc 0x2497d9ef6e58e598e30f82f)]),(40,.ds 0x24180dee5c9434d0fa3ace6 [(32,.c 0 0x1010004404110000011 0x2014002510000001190 0x4006104011801081),(50,.dc 0x6582c)]),(38,.ds 0x1ee4d0eb [(31,.dc 0x24180cfa),(32,.c 0 0x1004002004100001090 0xa000084011000110 0x6002080001801081),(64,.dc 0x2017bdc76395f10c3e0bc24),(49,.dc 0x1bf)]),(29,.ds 0x2437b9965c94f3e8eb0ec2c [(55,.dc 0x2497bd916396257d4b3b847),(37,.dc 0x7e52c)]),(31,.s 0 0x1001220810000a0 0x2012004482000001120 0x21040a0001801181 [(63,.c 0 0x2000004482080001120 0xc0001220010000a0 0x4004180001801181)]),(32,.ds 0x92502 [(49,.dc 0x805fb7d9ef639745995a11c24),(61,.dc 0x6fc3b)]),(49,.dc 0x7b9bf),(50,.s 0 0x2004182010001020 0x40804220010000b0 0x6084000011801011 [(64,.c 0 0x1010000102000001090 0x121000a2011000020 0x21000800018010b1)]),(61,.dc 0x6fc3b)]),(31,.ds 0xfa [(72,.ds 0x24381dd15c9624d12c3bcc6 [(39,.dc 0x805f17b9c665d3f3ac47),(50,.ds 0x71947 [(58,.dc 0x1f67bdd757d463ac2c)])]),(38,.dc 0x80dee7456f51d3f4d0eb3183b),(50,.dc 0x1ee7196f589474bcef3183b),(61,.dc 0x1d163d775ad4f50d2c3acc6),(29,.c 0 0x20080005200810080a0 0x800029a020048120 0x1a2021840081)]),(32,.ds 0x102 [(73,.s 0 0x3a6101008090 0x200a000016010008000 0xa000120011800091 [(39,.dc 0x7e5f67a5be63d3f38c3f),(49,.dc 0x6f94f)]),(38,.s 0 0x84101048190 0x100a44020c010008010 0x2440008011800181 [(40,.c 0 0x1000000014101048010 0x1c002004010008190 0x14002010001800081),(55,.dc 0x906047f1d36f96a4ed3725c3b)]),(61,.c 0 0x1010080102101048010 0x1040263a000008180 0x482520001800091),(49,.dc 0x1bf)]),(38,.ds 0x134 [(64,.ds 0x2077b98f5ad4331824 [(28,.ds 0x146 [(45,.dc 0x2036f9895a93739c970ec2c)])]),(61,.dc 0x7b9d763d6b50ceb31824),(29,.c 0 0x2000080094001048110 0x100800020c0200080b0 0x1008080210001800121),(49,.dc 0x1bf)]),(29,.ds 0x3b82c [(8,.ds 0x1ef58847 [(49,.c 0 0x80190020048011 0xa000628000008110 0x2080438021800001),(4,.ds 0x24 [(63,.dc 0x1f96d947)])]),(49,.c 0 0x2008080080001048030 0x8002738020008020 0x82520001800011),(50,.ds 0x7b9c65bd6251d2f3bcc60ec24 [(63,.dc 0x7e5c76fdb7569464b8ee31406)]),(61,.dc 0x6fc3b)]),(61,.ds 0x6fc3b [(49,.c 0 0x2000120001048030 0x2010080618000008130 0x2012080420001800001),(50,.c 0 0x1012100102001048020 0x1040063a000008090 0x25004200018000b1)]),(49,.dc 0x1bf),(50,.ds 0 [(56,.c 0 0x14000102001048090 0x1000469a010008000 0x4004390001800091)])]
private def c16_2 : Cert := .s 0 0x40000000a1a00400ba 0x3648000006010000768 0x124800000c021800292 [(2,.s 0 0x201000008a000848000 0x12100840060a00082d0 0x20008400c081800014 [(70,.ds 0x23264497 [(28,.dc 0x8d212398bd1fc16),(49,.dc 0x1be63d3f4d8fe2f0961f826)]),(3,.ds 0x1fc1c [(64,.c 0 0x4008008618004000c 0x1200400e010000088 0x2084008091840004),(49,.dc 0x1c66393b418e32f07e),(28,.c 0 0x1041000004000808088 0x10008a110840008 0x1100086101048084),(32,.c 0 0x1000084004100848008 0x200000008a000800088 0x2000084086001008004)]),(32,.ds 0x102 [(73,.ds 0x92ce3 [(9,.c 0 0x1002006100808200 0x200008c010000200 0x3002082101008004),(7,.c 0 0x2008000086010008004 0x4300000e100008080 0x4b000000111800004),(49,.dc 0x92a2e6f98f4ed3641cbc1fc26)]),(49,.dc 0x8b2076393438cbd1fc4c09016),(28,.c 0 0x240000086100048014 0x120000400c0100002d0 0x400a011848004)]),(49,.dc 0x8b2076393438cbd1fc4c09016),(28,.dc 0xe62f416)]),(61,.s 0 0x1490002002100040428 0x20008010e0800001b8 0x690082104081800410 [(6,.c 0 0x490102102180008030 0x1200000c020008050 0x402102006101800060),(9,.c 0 0x400102106180048020 0x200400e020008300 0x402106008101800120),(56,.s 0 0x2202004104080040118 0x29000000e020000498 0x2092004002001800500 [(15,.dc 0x24f8ba1a7bd2c1f0470981e)]),(29,.c 0 0x1200080106080048438 0x200200400a0200005a8 0x2002084104081848110),(15,.ds 0x7c [(3,.dc 0x21f4d01e)])]),(44,.ds 0x162 [(32,.ds 0x24265d06 [(4,.c 0 0x3010000002100048550 0x10002108010008010 0x2000002102001800540),(15,.s 0 0x1040000102100008248 0x200000000a010008582 0x1080018002ca [(49,.dc 0x845be63d072e87e130330700d)]),(55,.ds 0 [(49,.dc 0x18e2f00d)])]),(15,.ds 0x22a71c7c [(3,.c 0 0x2102000808088 0x200008400a0b0000108 0x2000086100081008182),(70,.c 0 0x80102001808010 0x100000400a0b00083c0 0x40084108091000112),(55,.dc 0x926428558e31cbf1340d)]),(55,.ds 0x90997 [(49,.ds 0x18e [(1,.dc 0x7e5bf59cba25c0d)])]),(56,.ds 0 [(64,.ds 0x24181197 [(3,.dc 0x21163c1f)]),(50,.c 0 0x20000010208004041a 0x100000400a0300006c8 0x4008011840012)]),(50,.c 0 0x164000400a00000043a 0x4000001020b00406e8 0x4108091840012)]),(43,.ds 0x15a [(31,.s 0 0x2400100080080048428 0x14000040080200007e8 0x104088001848100 [(63,.ds 0x869ff7053b4dcee10c36 [(62,.dc 0x1c6)]),(38,.ds 0x8d9342487c1583f0b81e [(56,.dc 0x2424ecff1f8571303b0dc1c)])]),(15,.ds 0x8c87c [(3,.c 0 0x3000102004100008088 0x408c030000108 0x106080101808180),(50,.ds 0x22e71d964ed073ac4e0fc37 [(10,.dc 0x2297d9914f8ee0f824)]),(56,.c 0 0x228400200c020000290 0x200000084010008750 0x4002088021808080),(55,.dc 0x18e)]),(50,.c 0 0x495080080100040438 0x14001000080300006e8 0x10951800000018002d0),(55,.dc 0x18e),(56,.dc 0x22c71d34)]),(50,.ds 0x197 [(72,.c 0 0x400084002080808438 0x140010000a130000428 0x1000184000181008012),(56,.s 0 0x9000000008000869a 0x10000a030040648 0x101000020018480d2 [(69,.c 0 0x200100002000048402 0x400a0300004c0 0x104008011848002),(62,.dc 0x1f7705964b09213c3f)]),(15,.ds 0x7c [(3,.c 0 0x2100808088 0x8408000a0b0000008 0x84080000181008082),(70,.c 0 0x4080002001808010 0x400a0b00082c0 0x44084008091000012)])]),(55,.ds 0 [(15,.ds 0x8c87c [(3,.dc 0x2428498f4d01f),(49,.dc 0x6380f)]),(49,.ds 0x18e [(1,.dc 0x24a7edbf6250615037)])]),(56,.ds 0x71d34 [(69,.dc 0x22a25c7c),(15,.ds 0x7c [(3,.c 0 0x2080000004080808088 0x400200a030800108 0x4002006021008082)])]),(15,.ds 0x7c [(3,.c 0 0x1040000006100808008 0x20000000080b0800188 0x2000000006091008102),(70,.c 0 0x4000006001808010 0x100000000e0b00083c0 0x44000008091000112)])]
private def c16_3 : Cert := .s 0 0x420442c4110800000 0x1008000032000800724 0x2044016011000526 [(46,.s 0 0x42004480180040012 0x10090004000200083f0 0x4b004080001808122 [(2,.ds 0x17 [(28,.dc 0x849e16d991569474bce625c16),(60,.dc 0x645464b9073fcba25815),(37,.dc 0x7f92f),(40,.dc 0x7f947)]),(28,.s 0 0x1004000400000800290 0x492110048170 0x10040000921010482a2 [(66,.c 0 0x44000012100048030 0x4000100081f0 0x4000412011840000),(60,.c 0 0x492100840030 0x10000404000100003d0 0x40092111040122)]),(37,.dc 0x85de965d764b07c0b026),(40,.ds 0x147 [(63,.c 0 0x80004001a00000a2 0xc000010000040170 0x4000000121840092)])]),(73,.s 0 0x80001640800082b2 0x2008000292130008020 0x2b6121800292 [(66,.s 0 0x2040000002190008020 0x1360200080b0 0x2000000124091800090 [(2,.ds 0x51d344bc3b09017 [(41,.c 0 0x20180808090 0x2000042002030800000 0x42022021008094)])]),(60,.ds 0x1e6 [(1,.c 0 0x2001002002100800020 0x3340b0800000 0x1002126191000022),(9,.c 0 0x2001000092100800020 0x1240b0800200 0x1000136191000024),(2,.dc 0x928eb2f015)]),(2,.s 0 0x80002d2120808000 0x2008000024010008290 0x2b6121000294 [(31,.c 0 0x8042046080008004 0x80002b4020008280 0x42292021800004),(61,.dc 0x24f7bd4b4d04b0ec24)]),(49,.ds 0 [(61,.dc 0x7b94313c24)])]),(44,.s 0 0x2044100090048130 0x10000002121200082f0 0x2044212131800100 [(66,.c 0 0x40000012100008570 0x100001000b00480b0 0x112091840540),(10,.s 0 0x1000112180048400 0x1008000202020000492 0x1000010121808092 [(28,.c 0 0x1001000100000848090 0x212110800400 0x1000212101008092),(61,.dc 0x18e5bd474b9071f0560ec24)]),(1,.ds 0x7f00e [(8,.c 0 0x10000003001a0840000 0x19000012010808100 0x1011000212121008002),(28,.dc 0x908e3)]),(49,.dc 0x7fd433ac4f)]),(7,.ds 0x7f16f57d073bcba1f03b0b015 [(66,.s 0 0x40000012100800424 0x100000240a0848080 0x36081048424 [(62,.c 0 0x26190048020 0x40400120000084a0 0x4040024011800080),(28,.c 0 0x10000012100848420 0x10044024010000480 0x44016111048024)]),(10,.c 0 0x40402c6120008080 0x36090048400 0x40400200b1840080),(31,.ds 0x5b15e53d373fceb25c7f [(37,.c 0 0x8000060080848020 0x9d0000020200080a0 0x85000022081040004),(40,.c 0 0x8000044080848020 0x9d0000100200080a0 0x85000014081040004)]),(18,.dc 0x5b097)]),(6,.s 0 0xa044044000808022 0x80002b2130008060 0x2044296121000006 [(66,.c 0 0x4042002180008034 0x10000034030008070 0x4042026011800044),(31,.ds 0x5b15e53d434dcff3ac7f [(37,.c 0 0x95000042080808020 0xa000022020008060 0x9f000020081000006)]),(4,.c 0 0x940002d2100008014 0x1b000024030008050 0x8f000036001800004)]),(4,.s 0 0x2044044010808110 0x1008000296120048010 0x2044092131040104 [(66,.c 0 0x40000024100848010 0x14000012030800500 0x14000036021048014),(10,.s 0 0x40422c6120008010 0x34010048410 0x4042032021840000 [(72,.c 0 0x10000e6100008410 0x2044012030000400 0x3044024011808010)]),(41,.ds 0x14b [(45,.c 0 0x220100848010 0x2044000030800100 0x2044020001048114)])]),(15,.ds 0x7f [(10,.s 0 0x2d21a0008000 0x42000024010008402 0x420002b6121800002 [(72,.ds 0x7b9b6659434d12c408ef39c0e [(41,.dc 0x2477dde96c59152ce31f854)]),(62,.c 0 0x400002e4180808000 0x4000012010800400 0x4000036081008002)]),(29,.c 0 0x800000d2080808120 0x1042000224020800200 0x420000b6001008126),(31,.c 0 0xc20040c6080008002 0x1000000236000008324 0x42004290001800126)]),(18,.ds 0x97 [(10,.c 0 0x2e4190840000 0x4042012020800400 0x40420260b1040002),(8,.ds 0x3bc46 [(31,.ds 0x578fa [(66,.c 0 0x140000120a0840000 0x40000024000800100 0x54000036021000000),(45,.dc 0x5ad4f4dceb),(38,.dc 0x7f15750d343acbf2484c)]),(38,.dc 0x13441ce32f44c10c0e)]),(29,.c 0 0x800000d2080840020 0x4b000224020800200 0x4b0000b6001040026),(31,.ds 0x15f3e815 [(66,.c 0 0x26080840020 0x50004012000000020 0x40004024081040004),(45,.dc 0x1ef6dd975ad4e3f8ba2582c)])]),(29,.c 0 0x800000d2080800520 0x104b000224020800200 0x4b0000b6001000526),(31,.ds 0x15f3e815 [(66,.c 0 0x40000026000800020 0x14000012080000520 0x54000024081000004),(45,.dc 0x7bdb765d6c538fe2e85310c2c)])]
private def c16_4 : Cert := .s 0 0x200080184180840018 0x3400600600030800608 0x2600480504091000416 [(5,.s 0 0x20000007a6090040020 0x10006002020200012e0 0x600524091801000 [(40,.s 0 0x5040800002a2 0x2000000010030041060 0x4031841282 [(72,.c 0 0x504090800020 0x1000000010021000020 0x400514091001002),(69,.dc 0x22a74d7351ce319837),(58,.c 0 0x104090840020 0x10040100200002e0 0x1004114091040002)]),(69,.c 0 0x200000082020041022 0x20004005260100000e0 0x1a40218410c2),(55,.ds 0xf [(49,.ds 0x18f [(1,.dc 0x24b74d733bce32e8960d80d)])]),(1,.dc 0x755cb5c96b31cbf258650d80d)]),(6,.s 0 0x1084504080800010 0x2b2130800040 0x1084296121000016 [(57,.c 0 0x400100486100800010 0x2005240b0000050 0x4001001a2191000046),(69,.c 0 0x200000192120800040 0x404424010801000 0x4096121001046),(12,.ds 0x67 [(40,.c 0 0x504090801010 0x400100414120000050 0x400100100191001006),(45,.dc 0x5a96753d023f8eb31c65)])]),(7,.s 0 0x2400000504090041408 0x4002b2120000488 0x3961b1841000 [(57,.s 0 0x2401100082100040408 0x4000005260b0000488 0x1100524191800000 [(2,.ds 0x12e2f015 [(70,.dc 0x8c897)])]),(69,.ds 0x22c4d016 [(10,.dc 0x22a659624d897),(50,.dc 0x22a65973588bc25c15)]),(2,.ds 0x4d016 [(50,.ds 0 [(56,.dc 0x1965ccbc24815)])]),(50,.dc 0x8d1965cd6256892)]),(8,.s 0 0x1200000724090000218 0x20009012004131a 0x5a41b1841002 [(58,.s 0 0x1201080104080040218 0x200000296130000308 0x10802921a1800010 [(1,.ds 0x1362f00d [(69,.dc 0x8a897)])]),(70,.ds 0x8c96b [(37,.c 0 0x400000122080840010 0x1400200002030001300 0x120091041112),(72,.ds 0x8d027 [(43,.dc 0x38c26)]),(49,.ds 0 [(55,.c 0 0x400080080001800100 0x324030840200 0x80124011041102)])]),(37,.ds 0x12f [(1,.c 0 0x1200000002120841008 0x200520090800108 0x5221b1041002)]),(49,.ds 0 [(55,.c 0 0x80080101840108 0x724030800208 0x80524011001102)])]),(40,.ds 0x90943 [(9,.s 0 0x2400000504090041204 0x100014120000200 0x100100191841004 [(58,.dc 0x75d02)]),(56,.c 0 0x1200004104080801018 0x2000000410030840408 0x40140a1041016),(12,.ds 0x66 [(69,.c 0 0x200000104001800000 0x2200000414130000400 0x110121001006)])]),(41,.ds 0x14e [(55,.s 0 0x401000282100800408 0x1400000022030041608 0x1000000031841006 [(49,.ds 0x18f [(18,.dc 0x2367856b53ceb398bc24856),(28,.dc 0x24f8dde16f989318bc19457)])]),(37,.ds 0x12f [(12,.ds 0x92a3241c67 [(10,.dc 0x908ef38c53),(28,.dc 0x24f8de2c52d2e418ba19824)]),(28,.c 0 0x3400000002100040618 0x1000020010800218 0x2401000002001800406)]),(12,.ds 0x8c867 [(10,.dc 0x9096a57cef38c53),(73,.c 0 0x2200000000081800218 0x2000002a0130000218 0x280121801006)])]),(56,.s 0 0x1200200380020840208 0x2000004404090801418 0x12002042040a1001216 [(37,.ds 0x4bcfa [(4,.dc 0x24279dc971d9119826),(50,.ds 0x658ef [(72,.dc 0x908fe)])])]),(37,.s 0 0x401084002080800418 0x2400400402130041408 0x10840001a1041016 [(9,.dc 0x785b9645623e8c62f8921944f),(44,.c 0 0x4000000021a004101a 0x3600600102010000408 0x1200200100021841012)]),(12,.ds 0x66 [(69,.c 0 0x200000184001800000 0x2200000404130000400 0x180121001006),(55,.dc 0x2326fce6)])]
private def c16_5 : Cert := .s 0 0x2480000484100049238 0x5000240100003d8 0x5000a0111849020 [(10,.ds 0x91d8f3e8ee38c7c14c3f [(55,.c 0 0x8000084110048400 0x100c002024020009080 0x4002000031801400),(62,.c 0 0x10001020a4100048090 0x4000004090009410 0x1004102020081801080)]),(64,.s 0 0x10080084180040018 0x10000000240100013ec 0x10080000091801134 [(56,.ds 0x9062c80d973fcbe1303609015 [(57,.c 0 0x4084080840018 0x1000000118001c8 0x304004081000094)]),(49,.c 0 0x20020008410004133c 0x200080024090000258 0x280000081801124)]),(31,.s 0 0x2080000424080840048 0x1008200080000809328 0xa4081049164 [(7,.s 0 0x248400000408000000c 0x4004a40000490a8 0x84000080081849024 [(56,.dc 0x21a71d723ac66),(29,.ds 0x21a3bc7e [(5,.dc 0x4d82c)])]),(50,.s 0 0x80000080080849028 0x1004400420020800248 0x1004000080021049264 [(70,.c 0 0x404000080001800000 0x10000000200a0848240 0x4000020081049004),(56,.dc 0x90dc65c86712c33)]),(62,.s 0 0x2000000484080049120 0x100c200404000000248 0x4000080001809368 [(41,.dc 0x906347fdf173d4b12c330b01c)]),(29,.ds 0xeb [(63,.c 0 0x208800040408000012c 0xa4020041048 0x8000080021841124)])]),(55,.ds 0x24f8de1f639775690224816 [(72,.ds 0x2433ac46 [(41,.c 0 0x400004080000809128 0x1400000020130000028 0x1000004080121009104),(62,.dc 0x91e327ddd35cce3)]),(63,.s 0 0x488402484100040000 0x80000040200011e4 0x480402400001801124 [(3,.ds 0x92a197fdd35cd4b418ee1981c [(50,.c 0 0x84080400001800008 0x4000a0120840088 0x4080080121041004)]),(41,.s 0 0x2408000080000040124 0x4000020201200010e0 0x8002000121801104 [(50,.c 0 0x400000080120841020 0x4840800200000000e0 0x84080080121041004)]),(62,.c 0 0x8004084100041020 0x24084024000000001e0 0x400406404001801080)]),(62,.ds 0 [(50,.dc 0x6594b12c2c),(41,.dc 0x92e3438c4f0f82c)]),(29,.s 0 0x480402484000040008 0x40200093ec 0x480402400001809124 [(41,.c 0 0x2480000080000809128 0x800200208402c8 0x80080021049124)]),(41,.dc 0x926348659752c4b11c2c)]),(2,.s 0 0x14001000a01008002c8 0x2000400404010849018 0x10001000240010492d4 [(49,.s 0 0x2400000480100849008 0x208200004030800248 0x208200084101049204 [(41,.c 0 0x240000008000004921c 0x2020130000258 0x2000121849004),(4,.c 0 0x2000000484001840010 0x8000404130008050 0x8200000101809004)]),(29,.ds 0x24a52cee [(56,.c 0 0x2000000404000849018 0x10001000800208002c8 0x100084001049014)])]),(29,.ds 0x24363ceb [(8,.ds 0x46 [(18,.dc 0x8c62c7edd172dc1625373b843)])]),(62,.ds 0 [(63,.ds 0x1ff [(58,.dc 0x1fe7ddd16595a4d9022482c),(50,.dc 0x7e5f657d4b41c2c)]),(50,.c 0 0x400004080000049038 0x4005004201100002e8 0x1040001018092d0),(49,.dc 0x63ce3)]),(50,.dc 0x243),(49,.dc 0x63ce3)]
private def c16_6 : Cert := .ds 0x1661f866 [(58,.s 0 0x3121a0040038 0x24000000100001f8 0x2400212131800000 [(9,.c 0 0x2102180048220 0x84010030000300 0x86012101808120),(1,.s 0 0x200000312080800128 0x1000400000130840048 0x1000000212121040162 [(63,.dc 0x755bf63947418eb31c9211c33),(55,.c 0 0x1000084100000848108 0x202130800068 0x84202101008122),(15,.c 0 0x1200004100080808108 0x212130800068 0x4212181008122)]),(49,.c 0 0x240080300180048018 0x20a000010030000178 0xa080100091848120),(55,.c 0 0x1040080302100048028 0xa0040020300001e8 0xa084100011848100),(50,.ds 0x243 [(15,.ds 0x7c [(3,.c 0 0x1040004212100008008 0x1020b0000088 0x4110091808000)])]),(15,.c 0 0x1240000212100008138 0x2000001000b00000d8 0x112091808120)]),(64,.s 0 0x10000112080040038 0x1000001100003fa 0x10100012101800282 [(45,.ds 0x2017b9965ace619837 [(1,.c 0 0x100300180840028 0x6000010801148 0x106200101001022),(55,.dc 0x1bf5a967408970ec33)]),(55,.s 0 0x4102010041128 0x10420000021000002ea 0x42004000111801102 [(49,.c 0 0x2000000100841028 0x80100011000168 0x42080100101041202)]),(49,.s 0 0x24210010018000021a 0x10010041378 0x42100000111841022 [(57,.dc 0x1cb0dc2c)]),(61,.ds 0x7bc4c0ec2f [(12,.c 0 0x200000102080001138 0x10101000101000002f8 0x10001000021018013c0),(50,.dc 0x243)]),(12,.ds 0x22a70467 [(9,.dc 0x2017199750d2c418ff39c4e),(50,.ds 0 [(72,.dc 0x80d9659d434b10239c660980e),(56,.dc 0x19750d2c39c3e0980e)])]),(50,.ds 0 [(72,.dc 0x80dc16596750d2c408e70980e)])]),(55,.ds 0x91d9163907 [(18,.s 0 0x40000010212004008a 0x40a000202010000728 0x20000001318005a2 [(66,.c 0 0x440000102110040428 0x4000800020200005a8 0x80100031840000),(49,.ds 0x18e [(1,.c 0 0x400000200120800428 0x408080100010040528 0x80300121040002)])]),(61,.c 0 0x1400002302100009428 0x24020040020200007e8 0x2002006100001809100),(29,.dc 0x24990ceb1504b11c3b)]),(18,.s 0 0x1000a084029a 0x400102002110800528 0x4001020021210002b2 [(45,.c 0 0x4001001001800400ba 0x2000200030000538 0x402100000111800582),(61,.c 0 0x200000112080040538 0x600302000120000298 0x4001020121018005a0),(40,.ds 0x143 [(28,.s 0 0x600000110100040038 0x20010000001000079a 0x4001000101018002a2 [(66,.dc 0x18f)])])]),(31,.ds 0x92a477e591639433e8ef2f454 [(1,.ds 0x92e317fd96625673f8ba14c46 [(45,.dc 0x1623e8bd10c0e),(29,.ds 0x3ac54 [(73,.dc 0x24f7e5cb639624b8fa2f02e)])]),(56,.dc 0x90e1165d473ac4b11c3b)]),(32,.s 0 0x1200000312100000608 0x20000000000100097da 0x212101809092 [(49,.c 0 0x200002100000809218 0x2200200210110000758 0x202310101009002),(61,.c 0 0x102100009098 0x1200200212000000748 0x1200200300001809290)]),(61,.s 0 0x6000001020000094b8 0x3402204202020000728 0x2002004000001809190 [(6,.dc 0x19650c37),(40,.dc 0x2428c5e96598e51c570ec24)]),(40,.ds 0x143 [(28,.ds 0x2428c62a8498e51cbd1fc24 [(9,.dc 0x1966256750ce631cba1f04d),(1,.dc 0x189588bc1f82e)]),(29,.c 0 0x6000001000200002ba 0x2400006010000009568 0x6000021809292)]),(29,.ds 0xef [(63,.dc 0x8ddf971d9163d624bcee2f02f),(50,.c 0 0x400000100000809438 0x14001002020200006e8 0x100302001009012)])]
private def c16_7 : Cert := .s 0 0x2690400404180040418 0x12000000140200083fc 0x2490400410001808524 [(1,.s 0 0x1208000044000800028 0x2000000010180049568 0x1208000004181049002 [(46,.s 0 0x400180849008 0x8100010010800168 0x8100000191049022 [(29,.dc 0x22f705973e8eb11c2e),(49,.dc 0x8b0fa2f40e),(50,.ds 0 [(72,.dc 0x1c665cff19c2e),(62,.dc 0x1f97ddc651cfa38cc71942e)])]),(29,.ds 0x4dcee [(50,.s 0 0x400000040080849428 0x600004010020000468 0x200004000081049002 [(58,.dc 0x90e2975d91518ff),(67,.dc 0x868ff2f02e)]),(56,.c 0 0x28000004408004900a 0x2200002014020000548 0x2000021849002),(63,.dc 0x7f01e)]),(50,.ds 0x91e047f1c7658fe3987c1982f [(3,.ds 0x86a037e5d76450639cbc2587e [(62,.dc 0x905f774dc165947408fa38c97),(72,.dc 0x9061f81dd37059651d023e8e3)]),(69,.ds 0x229 [(58,.c 0 0x40100848020 0x4000010011008060 0x4400050001800002),(67,.dc 0x869c66454738cc62f07f1942e)]),(62,.c 0 0x400004040180009422 0x404400010010040460 0x4004010001849042)]),(56,.ds 0x906047f1f64dce71f01e [(67,.c 0 0x1200000004080849008 0x8100010010800148 0x8100004091049002)]),(28,.s 0 0x2690000054000800408 0x200000004110049168 0x2490000010101049422 [(58,.dc 0x91df7418961f82e)]),(62,.ds 0x234 [(58,.ds 0x9062c759343f82f [(63,.dc 0x1f7745063fc2e)])])]),(62,.s 0 0x248004004180040238 0x2400400410010000578 0x2648404404011800600 [(7,.s 0 0x404000050180000428 0x4004004040000494a8 0x4000014001849000 [(73,.dc 0x92e2c7dd3438c7e0fc2e),(56,.ds 0x65c96 [(69,.c 0 0x4000444000009080 0x100014010048400 0x4100000011841080),(28,.ds 0xe7 [(15,.dc 0x7c)])]),(28,.dc 0x7dd474d8e31f86614c3e)]),(56,.c 0 0x200006444080009218 0x2204000014010040758 0x4006010001849000),(15,.ds 0x5487c [(3,.dc 0x2123fc1e)]),(12,.ds 0x849523f866 [(9,.dc 0x92e345c9073984f),(69,.dc 0x92e2963d5739853),(63,.c 0 0x400002444180000038 0x2004000014000001558 0x404002000101801020)]),(42,.ds 0x152 [(18,.dc 0x2317ddd151ce325c53)])]),(56,.ds 0x9298e [(28,.s 0 0x8000045400004821c 0x30001020040100007d8 0x1000102010001848084 [(64,.ds 0x2418b212819c16249719c17 [(7,.c 0 0x100044010840008 0x10000014001000088 0x100010011041004),(50,.dc 0x21180d9750ce62e8960d815)]),(12,.c 0 0x280002440000800298 0x2200004014010001758 0x80006444011001084)]),(50,.s 0 0x1080100440080040648 0x10000010020009698 0x10001000000018490d0 [(2,.dc 0x22c25c3e09017),(61,.ds 0 [(69,.dc 0x811ef71cee25c7c198530f833)])]),(42,.s 0 0x200000044080849218 0x32000020100200007c8 0x10000020040a1049094 [(64,.ds 0x207 [(72,.dc 0x2417b9343fcc619424)])]),(12,.ds 0x8697219857 [(64,.dc 0x90a2a81d8f50cfe130430fc16)])]),(28,.s 0 0x54100848238 0x24904024040100007d8 0x4904024101010480a4 [(50,.ds 0 [(72,.s 0 0x1490000010100800408 0x400400010809038 0x490000010001009434 [(42,.c 0 0x1000000000100809038 0x4050010800408 0x4040011009034)]),(12,.dc 0x8b21250d02398bd19816)]),(12,.c 0 0x124000000411000123c 0x2000024540000007d8 0x24400118010a4)]),(49,.s 0 0x20000200418004923c 0x2690400414000000758 0x2490402400001809424 [(42,.ds 0x92d8f54896 [(29,.s 0 0x2202000044080000758 0x20000001402004923c 0x2002000000001849564 [(63,.c 0 0x8000040020800038 0x2008000014080041560 0x40a104101c)])]),(29,.dc 0x9298f3ac46)]),(12,.s 0 0x20000005400180013c 0x36900004040200006d8 0x2490000410001001524 [(32,.c 0 0x28000044400000131c 0x32100000141000006d8 0x10000000001018011c4),(31,.dc 0x21a5c9473e8c52f466)]),(42,.ds 0x152 [(18,.ds 0x97 [(8,.dc 0xef13043)])])]
private def c16_8 : Cert := .s 0 0x40084240100808108 0x34024004000308006c8 0x2402484400011008506 [(63,.s 0 0x2488002406000000424 0x80000041200411c2 0x2002121841426 [(58,.ds 0x1fe74d524b0ba118370700d [(49,.dc 0x7ddd16fd89418430cc15),(62,.dc 0x1f97ddd56fd0631c9610c33)]),(3,.ds 0x925f65481e [(2,.dc 0x17352d023b817),(41,.c 0 0x200000000212004108a 0x8084062000000108 0x84040121801182)]),(41,.s 0 0x408004042000800520 0x4000000221200414e0 0x8004000121041106 [(73,.dc 0x1f763d06),(49,.dc 0x1fb6fd063b8c72586511c36)]),(62,.ds 0 [(50,.c 0 0x400000042100840460 0x4040804020010004a0 0x4080000101041042),(42,.c 0 0x8000046000841020 0x24080020001000005e0 0x400002006101041082)]),(42,.c 0 0x400080046000840020 0x24000020021200015e0 0x82004121041086)]),(5,.ds 0x925b95b14f4d92c2e8961982c [(66,.c 0 0x40000026010048060 0x144024020200090a0 0x40020240318410c0),(62,.s 0 0x10040006420000002e0 0x400226010049022 0x10040000040018492c2 [(49,.c 0 0x2240000809220 0x2000400624010040240 0x2024001049062)]),(49,.s 0 0x402660000008020 0x2000004020049262 0x2402024001841002 [(28,.c 0 0x2240000809220 0x400624010040240 0x2004001049062)]),(50,.ds 0 [(18,.dc 0x87e077b991538e6)])]),(18,.ds 0x4d896 [(8,.ds 0x43 [(9,.s 0 0x80444100040200 0x4000006030000300 0x4080442021800000 [(41,.dc 0x2347c5ef53d2c3ace712c46),(61,.dc 0x87e066fd8e5dd574b8ee)]),(29,.c 0 0x4200066600000000a 0x80006020040108 0x42080020021840002),(37,.c 0 0x442000002100040108 0x400400462010800008 0x42000040001800102),(41,.dc 0x2317d94f)]),(37,.s 0 0x402400422110040408 0x400000042020800688 0x2400460011800006 [(66,.dc 0x2077ddd36fd7352cef2f416),(50,.ds 0x65ce72f40e [(2,.c 0 0x402000062010840008 0x410400402120000288 0x2000020131040204)])]),(41,.ds 0x52cee [(50,.ds 0x2317d997 [(10,.dc 0x7ddee6e5913bce625c56)])]),(50,.c 0 0x402400400110840408 0x40004240020800288 0x442404640011000406)]),(38,.ds 0x136 [(8,.ds 0x19c47 [(70,.c 0 0x2000044010809100 0x1004080204021008200 0x46080000011001102),(58,.dc 0x905ee759bf4d0e32f47f1300e)]),(12,.ds 0x1b94d0c62f865 [(49,.s 0 0x4080044001800208 0x2040000204130000648 0x44080200121001006 [(61,.c 0 0x2000244100801008 0x2000080000020800648 0x2002080004001001404)])])]),(12,.ds 0x939975d86715847 [(70,.ds 0x8c5f652cee [(37,.c 0 0x402004042010801100 0x14400000220200002c0 0x42004020011001106)]),(37,.ds 0x93dee6e54e4bcc619457 [(46,.s 0 0x8000200180010c 0x10040004020300002c8 0x10040800000210013c6 [(32,.ds 0x107 [(62,.dc 0x1f1)])]),(28,.dc 0x6594b398c519846),(50,.c 0 0x42120801408 0x10940800220000006c8 0x94080000121001006)]),(41,.ds 0x14b [(29,.s 0 0xc000006000180008a 0x1002000200020800748 0x20000200010015c6 [(49,.dc 0x93a196f96a53cc7158460cc0d)])])]),(41,.ds 0x14b [(29,.s 0 0x4c200006200000040a 0x14000800020200087cc 0x2080020001808106 [(73,.dc 0x85def6e58e5acba1f83e0540d),(45,.c 0 0x480002020000808088 0x2000200020800548 0x20020200010085c6)]),(37,.dc 0x2346e5974b0bd150470580e)]),(37,.s 0 0x1440000042120800608 0x24024004020100005c8 0x3042400400131000206 [(50,.s 0 0x50000042100808048 0x1490400402030008680 0x48040040001180044e [(62,.dc 0x8d1962f47e150330700e),(61,.dc 0x23481dbe2f47e1503307016)]),(15,.c 0 0x40000042100808108 0x34024004000308006c8 0x2402400402011008506)])]
private def c16_9 : Cert := .s 0 0x1648200202180040228 0x24000000220100085fa 0x1248200220001808292 [(2,.s 0 0x2410000042000800018 0x10000000201800492d8 0x2410000002181049004 [(45,.ds 0x92a31805975b9063b8bc24827 [(28,.c 0 0x200100849018 0x4100020200108000c8 0x410002000001049094),(61,.s 0 0x200180849018 0x4100020200008000c8 0x410002000081049014 [(29,.dc 0x8c5966394f3fceb25c27)])]),(28,.ds 0x4bce6 [(49,.c 0 0x240000060100048218 0x2200000000011800258 0x200020001849004),(64,.dc 0x8101e)]),(49,.ds 0x18e [(73,.c 0 0x20000204018000901c 0x24a200020020000218 0x4a002020001809004),(61,.c 0 0x200000040180848018 0x202000020021000258 0x2200020181049004),(29,.dc 0x2343b827)]),(29,.s 0 0x1648000062000800208 0x4000000020a00490d8 0x1248000020081049214 [(57,.dc 0x93def3f8961f826)]),(61,.ds 0x22c [(57,.ds 0x7b92c41827 [(73,.c 0 0x60180808098 0x200002000800008 0x22001008094),(64,.dc 0x7bd073f826)])])]),(61,.s 0 0x490002242000000438 0x10000000201800492f8 0x490002002181849400 [(69,.ds 0x22a3bc7c [(8,.dc 0x22986a047bd4f418ee19843),(42,.c 0 0x2000062000848060 0x20100020021200094a0 0x20020201210410c0)]),(8,.c 0 0x42180009118 0x1002200220020040218 0x2000022001849100),(57,.ds 0x1cf3e8ef [(18,.dc 0x80def7254f408eb),(15,.dc 0x21a1f01e)]),(29,.ds 0x23463d4e4bcfe3ac9615026 [(67,.dc 0x90a197bd966254f4b0971f866)])]),(29,.s 0 0x248204242000800528 0x10000000220a00486f8 0x248204220081048112 [(49,.ds 0 [(73,.ds 0x24a72d6b538fa2f0671382f [(42,.c 0 0x2000000000080809038 0x2060020800208 0x2040021009032)]),(12,.c 0 0x4800000400a000143a 0x648000220000000768 0x248000200021801112)]),(12,.c 0 0x24800000020a000143a 0x4000042620000007e8 0x4240021801112)]),(42,.ds 0x152 [(18,.ds 0x65897 [(7,.dc 0xe71503b)]),(12,.ds 0x1961984f [(69,.c 0 0x10002042100801420 0x20100040200100005c0 0x2000006002111001122),(72,.dc 0x2470980e),(63,.dc 0x7e5f66458e)]),(50,.c 0 0x41000004218000843a 0x4080040220100006e8 0x18004000011808012)]),(50,.s 0 0x40000400218004943a 0x16482002220000006e8 0x1248204200001809212 [(28,.dc 0x9099738c3e)]),(12,.ds 0x90a2a8496a418fe1984f [(63,.dc 0x7fd023e83e0980e)])]
private def c16_10 : Cert := .ds 0 [(18,.s 0 0x248204206180040108 0x4400406010000698 0x24c204200001800390 [(5,.c 0 0x246090840020 0x2486046020000002a0 0x248204004091040202),(1,.ds 0x8bdff7c5cf65d6f558be11c0d [(70,.dc 0x8d1fb72d6b4dcff39c43),(56,.c 0 0x208204246000800108 0x4000406090040408 0x20c204200081040102)]),(42,.c 0 0x4000046180040218 0x400502004010000798 0x404502002001840080)]),(12,.ds 0x4d866 [(46,.ds 0x5c8fa318bc1940e [(5,.c 0 0x400090800020 0x10040020020000012e0 0x4002402091001002),(32,.c 0 0x100000040010000029a 0x4002002010001358 0x4002402001801082),(56,.ds 0x7d80d [(37,.c 0 0x204000002000800258 0x200004400090001398 0x4004002091001142)]),(37,.c 0 0x4000002000800258 0x4400090001398 0x4004002091001142)]),(32,.dc 0x8496a4d1022f40e),(31,.ds 0x1c7658fe [(7,.dc 0x2117e5f77056a2f43f)]),(56,.dc 0x7d93431865)]),(31,.s 0 0x48204242080000628 0x24004004020000005ea 0x2448604600001800202 [(38,.s 0 0x4000000440800084aa 0x2404200200000000768 0x4200204001808282 [(58,.s 0 0x4000044080008248 0x10480002040000081a0 0x104c000200001800268 [(1,.c 0 0x44080808028 0x100c000200000000168 0x1004000004081008042)]),(49,.s 0 0x4000044080008248 0x2048200204000008520 0x4c200200001800368 [(1,.ds 0x1fc7dcbe10c0d [(5,.dc 0x1f14d8fe2e82c)])])]),(56,.c 0 0x10044208000808a 0x2048204202000000748 0x48304200001808282),(15,.ds 0x7c [(10,.dc 0x14c3f),(3,.c 0 0x40002242000808008 0x2000404400080800188 0x2000006002081008102)])]),(32,.ds 0x74d734d106130470d824 [(37,.s 0 0x4040044210000049a 0x3204200002010000748 0x1204600400001800292 [(15,.dc 0x906297c5c965c7c14c1f)]),(15,.c 0 0x4000424410000821a 0x20004024040100007d8 0x406400001808082)]),(56,.ds 0x1c64d07e [(4,.dc 0x1744b824),(46,.c 0 0x102402000808008 0x10040000000108003c8 0x1004102002001008282)]),(38,.ds 0x4d87e [(58,.dc 0x8b2125a9342f47f1302f0900e)]),(15,.ds 0x7c [(3,.dc 0x1d37258e5cd571f847),(70,.dc 0x7e)])]
private def c16_11 : Cert := .ds 0x879523140d [(0,c16_1),(39,c16_2),(54,c16_3),(60,c16_4),(43,c16_5),(44,c16_6),(40,c16_7),(55,c16_8),(41,c16_9),(61,.s 0 0x46180049038 0x3002200200020000778 0x2002000006001849540 [(46,.ds 0x8b1720b816 [(7,.dc 0x725c741c3b),(32,.dc 0x2428a5c9639772484c10c33),(56,.dc 0x1c725c46)]),(69,.ds 0x22c4d03b0b816 [(50,.s 0 0x290400042000800400 0x2000000001200490e0 0x90400002101049424 [(56,.c 0 0x10000042000849400 0x121000020210004c0 0x82100000001049004)]),(56,.dc 0x86a03)]),(7,.s 0 0x2004246100001428 0x100000020a00484ac 0x2004004081849004 [(56,.ds 0x1e973d975bcfe2e8961f815 [(67,.dc 0x21f72d965ad343e8bd2483f),(73,.dc 0x93dcb5ad343fc3e)]),(57,.ds 0x2347a5ce645072e815 [(67,.dc 0x87dcb408fa2f4921f83e)])]),(50,.dc 0x71d964b1073f8ba25c5409815),(56,.ds 0x21a4d016 [(64,.dc 0x1c725c46)]),(2,.dc 0x4d016)]),(62,c16_10),(12,.ds 0x3b866 [(46,.s 0 0x40008180009a 0x102002110800168 0x1020021010010b6 [(9,.c 0 0x4002090801120 0x402120000220 0x40001b1001304),(29,.ds 0x90ceb [(8,.c 0 0x200002002020801018 0x200000400080000118 0x24020a1001002)]),(50,.c 0 0x100002100800078 0x44000900010b8 0x104002191001046)]),(67,.ds 0x219 [(72,.c 0 0x100006100800038 0x10000040040b0001118 0x104002191001122),(32,.dc 0x4d1022f40e),(31,.c 0 0x8100206000800028 0x40060a00013c8 0x8104200081001122),(56,.dc 0x869342f40e),(38,.dc 0x1363ace612c470ec24)]),(64,.ds 0x80536 [(72,.dc 0x24771d9641cfe),(31,.dc 0x71d963f83b),(32,.c 0 0x25000024410000029a 0x20000000601000135c 0x10000002001801086),(56,.ds 0x71934318650900e [(37,.c 0 0x210000042000800018 0x2000040000100013d8 0x10004002011001106)])]),(32,.c 0 0x4246000800218 0x20000022021100015c0 0x600410100129e),(31,.ds 0x4d8fe [(7,.dc 0x925c7644eb1503b),(29,.ds 0x658ef [(63,.dc 0x7e58f)])]),(38,.c 0 0x1248000244000800238 0x22000020040300017d8 0x10480022000210010a6)]),(15,.ds 0x7c [(70,.ds 0x91e31659343f8ef3983b [(4,.dc 0x8d9916392e38c24)]),(3,.s 0 0x102642100808008 0x20000040000b0800188 0x2000106002191008106 [(67,.dc 0x24372d6b4d12c2e83e),(58,.dc 0x90e126253740846),(38,.c 0 0x44180808088 0x2040200200030800108 0x40200204021008086)]),(32,.ds 0x91d914d107 [(69,.dc 0x8a58e)]),(31,.ds 0x93a47645343f8ef1583b [(5,.c 0 0x40200246000808020 0x30804004060a00082c0 0x20c0600600081000022),(56,.c 0 0x40204246000808100 0x20800004060a00086c0 0x20c0204600081000506)]),(38,.ds 0x4d0ef [(5,.c 0 0x1240200244000800220 0x22000300080e0 0x1240202004001008282)]),(29,.ds 0xef [(50,.c 0 0x100242000808030 0x10804004000200086f0 0x80500602001000406)])]),(18,.s 0 0x4061800400ba 0x820020201000072c 0x404011800596 [(69,.ds 0x22c4bceb38c2f [(50,.c 0 0x80400442010800420 0x101000021200404a0 0x80500400111040006),(56,.c 0 0x290002444000800080 0x200000006030040500 0x90002402021040086),(42,.c 0 0x200000044010800520 0x200000006120040080 0x2111040526)]),(66,.ds 0x21680d963ac3b [(46,.s 0 0x102402180040030 0x400030000198 0x102002031800028 [(2,.c 0 0x400180840098 0x102002030800008 0x102402001000094)]),(4,.c 0 0x10000002120840010 0x50004004010000510 0x40004006121040004)]),(42,.ds 0x559343b82f [(1,.ds 0x1974dce6150430b00f [(56,.c 0 0x8204042000800508 0x100000060b0040408 0x8204004091040102)]),(56,.ds 0x1f9725c66392f3ace313024 [(64,.ds 0x203 [(28,.dc 0x819c75492e39cba25c430ec15)])]),(50,.c 0 0x4019004003c 0x4104000020200006b8 0x410400002011840404)]),(56,.ds 0x81934 [(67,.dc 0x869c73b89713843),(50,.ds 0x7e5973ac54 [(2,.c 0 0x60009004021c 0x10100002020000298 0x100002091840004)]),(29,.dc 0x7fd363ac54)]),(50,.dc 0x8d21f819f9759c93ac54),(29,.dc 0x1ff3ac54)]),(31,.ds 0xfe [(7,.ds 0x938eb1503b [(38,.c 0 0x4000000440008004a8 0x24906002000a0000428 0x2090400004081000084)]),(38,.c 0 0x48200244000800128 0x30900000040a0000648 0x20d8200200081000526),(29,.c 0 0x48204242000800528 0x30800004020a0000668 0x20c8204600081000106)]),(32,.ds 0x91d914d107 [(69,.dc 0x8a58e)]),(38,.ds 0x137 [(45,.c 0 0x100204000800038 0x20000000040300005d8 0x2000100200011000526),(29,.c 0 0x248200044000800138 0x32800000040200006d8 0x20c8200000001000526)]),(29,.dc 0x24e90e31744eb1504b11c3b)]
private def c16_12 : Cert := .s 0 0x2000000004084801092 0x1002b2108800020 0x403082861040012b2 [(39,.s 0 0x400a00a002800024 0x2000881060880000b0 0x24408210c086000216 [(43,.s 0 0x220000008c100000230 0x20400a00400a000294 0x400a008102800024 [(31,.c 0 0x2000000004084800280 0x100088008800020 0x10008400c0002a4),(26,.c 0 0x2000000080004800290 0x102008008800020 0x10a00000c0002b4)]),(32,.s 0 0x20200000c100800012 0x20400200600a000094 0x4600a00a102000206 [(44,.ds 0x167 [(37,.dc 0x22f4b027)])]),(56,.ds 0x8b1c767d8f4d12f3f824 [(44,.dc 0x8a9c66798e5893f4b8fa2fc4c)])]),(25,.ds 0x85dc93346513815 [(44,.ds 0x166 [(1,.c 0 0x100200102800020 0x2002c0110008800000 0x2003c0100002001022),(61,.dc 0x92def5b0de2e84c)]),(61,.c 0 0x200200214100800230 0x2202000024008000290 0x2002200210102001024)]),(44,.ds 0x1c967d663540d [(49,.ds 0x18e [(4,.c 0 0x40000200104800010 0x2000002110008000010 0x4020230010c001000),(61,.c 0 0x102300088000220 0x2002000210104001200 0x210200010c801020)]),(61,.ds 0x1cd [(69,.c 0 0x2200000112000000020 0x10c0010a0 0x2000000012104801000),(55,.c 0 0x8202108800020 0x883020000002a0 0x8010000c801000)])]),(2,.s 0 0x242008280104800200 0x2200088230088000210 0x2042280080184001014 [(37,.ds 0x7a52c1383b [(69,.dc 0x9262e71d07)]),(7,.ds 0x3b [(40,.c 0 0x2000000004084801080 0x42100010108800000 0x42108004104001084),(38,.c 0 0x2200080084080800000 0x40008200108800080 0x240288204180001004)]),(38,.ds 0x849b66656a56934408be [(61,.s 0 0x2200080004080800210 0x20010a014108000210 0x200038a000180001004 [(45,.dc 0x24f7bdc16256a4d9022f026)])])]),(49,.ds 0 [(69,.dc 0x8b9ef1940d),(55,.dc 0x859ee63d6c568bd19c4c),(61,.dc 0x1ee73dc12f44f0b024)]),(61,.s 0 0x2200088200080800210 0x2000082321080002a0 0x2000280012184001030 [(38,.c 0 0x2000008204080001290 0x2108210108000220 0x21000041008010b0)])]
private def c16_13 : Cert := .ds 0x4f937 [(52,.s 0 0x1000012108002040034 0x42110080108000192 0x42102088102800026 [(9,.ds 0x3e84f [(37,.c 0 0x4080100180040204 0x10000a008000320 0x4180102008800024),(43,.dc 0x6958f569023f8df2f04b1182f),(61,.c 0 0x80100188040204 0x102008002000320 0x18210000a800024)]),(6,.ds 0x3e837 [(1,.c 0 0x204000102082800040 0x2008108800020 0x401200a102000062),(66,.dc 0x849f7705674ed2e408ff378cf),(37,.dc 0x13b4b8de)]),(31,.dc 0x241695894ed2e3e8de2f00d),(37,.c 0 0x1000000002108840024 0x204080108000800190 0x204090102008000036)]),(6,.ds 0x6fd9659cff35837 [(66,.ds 0x211 [(32,.c 0 0x40080104108800010 0x400000a002800040 0x408010600a000054),(49,.dc 0x231855f63f8df3543309016),(62,.dc 0x1f76f93f4d8de35433)]),(69,.s 0 0x200100086008800020 0x20200000c104000042 0x8210008a10e000026 [(44,.dc 0x22a588db354ce2f0360bc0d),(62,.ds 0 [(50,.c 0 0x4000008002800020 0x100082108000060 0x410008a102000042)])]),(32,.s 0 0x84184008800010 0x2000008100800042 0x208c00c10a000016 [(37,.dc 0x869e94ed2f0dc0d)]),(43,.ds 0x15f3f8d7 [(55,.dc 0x1be65d3b4d8df35836),(38,.c 0 0x100084008800030 0x400000c080000050 0x410808808a000024),(62,.dc 0x71cd5)]),(61,.ds 0x1ee [(4,.dc 0xdf0cc27)]),(62,.dc 0x1f665cfe37cd53383309c0d)]),(32,.s 0 0x120000000c100840210 0x242004084008000392 0xc2004088002800406 [(37,.s 0 0x100000000a100040406 0x84080102008000590 0x84080108000800016 [(9,.dc 0x21e7d9be5993f2fc4d),(66,.dc 0x187),(69,.dc 0x21a7b9875890625c17)]),(44,.ds 0x7b9bf6719159d062e89709c0e [(72,.dc 0x1e9408df338bc14c0d),(66,.dc 0x21163987)]),(55,.ds 0 [(49,.c 0 0x80002080100840404 0x8000c008800100 0xc0082004008000606),(51,.dc 0x19c56937)])]),(43,.s 0 0x600084084080040430 0x4000000080088005a0 0x20008400c084800210 [(2,.ds 0x33415 [(9,.c 0 0x81004080840204 0x408c008000200 0x8508008e040004),(26,.dc 0x2328b09609016)]),(25,.s 0 0x120000000c000840210 0x6001000840080003b0 0x480100088002800420 [(62,.ds 0 [(50,.c 0 0x84080008840010 0x4001000080028000a0 0x40018400000a000630)])]),(67,.s 0 0x20000408c004040210 0x120010b0040080003a0 0x100010f008004800030 [(31,.c 0 0x80100080080840020 0x400c008800180 0x10408400c040220)]),(62,.ds 0 [(56,.dc 0x8bdf665d3e4dcd72f44c)])]),(44,.s 0 0x600002102082040630 0x20200400800c000392 0x40200600a006800422 [(48,.c 0 0x40000000a006800420 0x6000801020880005b0 0x240080108086000212),(55,.c 0 0x1002004108004840002 0x40000200200a8005a0 0x44200e00a006000622)]),(31,.ds 0x7d8fe0ec0f [(61,.ds 0x1ef65897 [(9,.s 0 0xc080840200 0x400102006008000320 0x48010200a000800024 [(26,.dc 0x87dc1638d52f04d0b816)])]),(18,.ds 0x21525c16 [(9,.ds 0x4d [(50,.dc 0x8ca1a71d914bcbd1302f),(67,.dc 0x21971d3b4d8df35496)]),(50,.dc 0x21f845f7658fa2f49205c0e)])]),(55,.ds 0x1ee6fd9625c3b [(9,.s 0 0x486000008000800000 0x200a840124 0x600000a006040224 [(49,.c 0 0x4080004000840204 0x200000c008000320 0x6080008004040124),(38,.dc 0x7c5ef4dcce0b816)]),(66,.dc 0x855974ed2e37cd5338960b816)]),(61,.ds 0x1ee0ec27 [(18,.ds 0x65897 [(9,.dc 0x8c5344bcd61302f),(69,.dc 0x8a5c76458f4ed364bcdf35896)])]),(62,.ds 0x2428aa127d8ce2f43b09c0f [(18,.ds 0x21163892 [(69,.c 0 0x4004004840002 0x10200a0088001a0 0x10600600e000422)])]),(18,.s 0 0x102002008840020 0x400c004800392 0x8010600600e000636 [(70,.c 0 0x400000002002840004 0x40000400c008000190 0x4000400600e040216)])]
private def c16_14 : Cert := .s 0 0x1042044280104800002 0x524088800190 0x820545a4084000412 [(9,.s 0 0x84000180182840004 0x2010434008800000 0x86010504086000204 [(37,.s 0 0x40002180840020 0x84000102008000124 0x84040100004800204 [(46,.dc 0x1ef6dd734b8de2f0460b816),(41,.c 0 0x2188840124 0x44020004800200 0x8005400200c000124)]),(48,.ds 0x1e96d94f3fc43 [(67,.dc 0x869b16195e519063e8cd13c2e),(5,.c 0 0x590088800020 0x40024000800200 0x4009400e000020)]),(5,.c 0 0x2010484000840020 0x8401053408a000000 0x86000180086040220),(8,.c 0 0x524082800200 0x200009410c040300 0x820105a0186040000)]),(6,.s 0 0x80004504088800012 0x2b2100800060 0xc28610a000036 [(52,.ds 0x85def691464b8bd0b8240580f [(45,.c 0 0x200188000032 0x4042320002000064 0x404210000a800016),(25,.dc 0x7d96650cdb338ba0d82f0540d)]),(66,.s 0 0x40000002108800024 0x534080800050 0x50608e000034 [(62,.dc 0x855f75d134418db33cba0dc24)]),(26,.c 0 0x2008282004800060 0x80008732088000030 0x82000580084000056),(61,.c 0 0x8706080800030 0x2008232108000060 0x82000504182000054)]),(2,.ds 0x69d4b33415 [(37,.c 0 0x10402008800014 0x1000011420180040090 0x4000100218c040004),(40,.ds 0x241675434d8fa2483f [(66,.c 0 0x10404082840014 0x11414108000090 0x40001010186040004)]),(18,.dc 0x6c59d6455a41896)]),(37,.s 0 0x1000040002100840420 0x5220880005b0 0x40040520084800012 [(67,.c 0 0x80001022080040032 0x100000000210c0001a0 0x1000001020104840012),(62,.ds 0 [(52,.dc 0x21269497),(50,.dc 0x2416dd965cd4b3e8de2fc26)])]),(25,.ds 0x1433343f [(52,.s 0 0x1000010000100840092 0x400002b0008800120 0x400102800020001b2 [(44,.dc 0x16241c43)]),(5,.ds 0x15f52d474d8970ec2f [(44,.dc 0x855e96456f588ce2480d),(46,.dc 0x2157d9e96457337cce2480d)]),(18,.c 0 0x400006a4100800092 0x4000110008840100 0x84000524002040492)]),(5,.s 0 0xc200c680084000022 0x483340080000a0 0x42044184004800082 [(52,.c 0 0x40000380080840020 0x1000002030008800080 0x10400122800000000a2),(18,.dc 0x1b15895f51d3625c3b)]),(40,.ds 0x24150cfa2483f [(66,.c 0 0x4050504180040090 0x10414008800510 0x4404010000c800080)]),(18,.ds 0x97 [(46,.c 0 0x40400180840010 0x2004480008000190 0x42044080004800002)])]
private def c16_15 : Cert := .s 0 0x480002402008800024 0x14034004800052 0x41600600e001036 [(45,.s 0 0x80084104088800010 0x100220100800060 0x184204108001036 [(26,.c 0 0x2000200004800060 0x84080320088000030 0x86080100084001056),(62,.s 0 0x100200008800022 0x94224080000070 0x59400408a001012 [(70,.dc 0x1f63f8df3380d),(32,.c 0 0x4002204102000010 0x24008800050 0x440200000a801002)]),(25,.ds 0xcd [(1,.ds 0xe [(55,.ds 0x755b9 [(70,.dc 0x232)])])]),(49,.s 0 0x102200108800020 0x80124080800050 0x182104088001036 [(61,.ds 0 [(67,.c 0 0x80080204088000010 0x2000220100001060 0x2080004108801030)])])]),(44,.s 0 0x200004100088800012 0x10a012002800060 0x30e00200e001032 [(55,.s 0 0xa102008800020 0x42008002104000062 0x4240210010e001002 [(70,.c 0 0x40000a002002800000 0x400080100008000040 0x8a102006001042)]),(32,.ds 0x107 [(66,.c 0 0x412102002001010 0x10010108000050 0x402002102801040),(25,.dc 0x73ccd)]),(66,.ds 0x215 [(12,.c 0 0x400112002000800030 0x10110088000050 0x400102102086001060)])]),(43,.ds 0x1bf56902 [(46,.ds 0x1773fcd5 [(56,.ds 0x1c6 [(50,.dc 0x174578ba09015),(2,.c 0 0x200000080004800050 0x20000040008a000010 0x200480086001044)]),(50,.c 0 0x480100801030 0x4000400088000050 0x4008080182001064)]),(56,.s 0 0x14084008800010 0x84010004082000054 0x8420408008e001004 [(69,.c 0 0x200014004004800000 0x200100080008000040 0x114084006001044)]),(67,.ds 0x8be19671893fcd52f82c [(57,.dc 0x1ce6593636cd633cbd0dc24)]),(31,.ds 0xff [(26,.dc 0x75cd5)])]),(55,.s 0 0x40084004108800000 0xa022002800064 0x8e00600e001026 [(46,.ds 0x172 [(66,.dc 0x7ddbf645895cd2e334370b816),(32,.c 0 0x400a402002800000 0x2000400108000040 0x600a002102001046)]),(61,.c 0 0x2008002104800060 0x9c026008000020 0x2094004106001044),(62,.ds 0x1f7 [(5,.c 0 0x400a002002801020 0x8802600c000060 0x4492004006001042)])]),(56,.ds 0x1c63e815 [(61,.ds 0x1ef [(4,.c 0 0x2014404004801010 0x11041600a000050 0x230c002006001044)]),(62,.c 0 0x4010404082800050 0x11a416008000010 0x410a002086001042)]),(32,.ds 0x21d7d9a5408df33866 [(46,.c 0 0x400a402002800010 0x2000410108000050 0x600a002102001046),(61,.ds 0x7bda46453441cde334ba19c24 [(51,.dc 0x865d1675964d815)])]),(31,.ds 0x7bcfa [(70,.c 0 0x442004006084000002 0x400000032008800040 0x4220400400c801006),(62,.ds 0 [(66,.ds 0x217 [(52,.dc 0x849894b0ff2f82c)])])]),(61,.ds 0x1ef [(4,.c 0 0x2014404004801010 0x1043600a000050 0x220c002006001044)]),(62,.ds 0 [(66,.ds 0x8d2126252c2f82c [(46,.c 0 0x4000012000800070 0x2400008000030 0x4002412006001040)])])]
private def c16_16 : Cert := .s 0 0x1240208202000800620 0x811020880405b0 0x1240289300086041210 [(49,.ds 0x50c0d [(32,.ds 0x69106 [(69,.dc 0x22f7b896),(61,.c 0 0x2000000100841210 0x280310008000310 0x2490100108041400)]),(52,.ds 0x1a4 [(5,.c 0 0x200002100088800020 0x2200210000841000 0x42002000008041222),(61,.c 0 0x200080100080840210 0x200302210008000310 0x182100088041000)]),(61,.dc 0x22c7b9cd5b0561302e)]),(32,.ds 0x75506 [(69,.dc 0x8a981589474b907338bc1580d),(1,.c 0 0x102002840400 0x1000208212108000500 0x1000608300102041002),(40,.c 0 0x1000000100108840090 0x40008010000800700 0x4040810000a001290)]),(1,.s 0 0x400000102082840420 0x1200208210008800100 0x1600208202006001422 [(58,.dc 0x1d5678d7),(56,.c 0 0x102082841400 0x200204212008000500 0x200214300086041102)]),(50,.ds 0x8d1d5 [(40,.s 0 0x200004100080840210 0x402000010008800420 0x602404000002001630 [(7,.ds 0x8da2f85de967d91518560ec2e [(56,.dc 0x8b2116719659cff2e89719c55)])]),(56,.s 0 0x4102080041410 0x1240208202008000680 0x124020c200080801210 [(25,.c 0 0x200100000008800090 0x1200200300000041210 0x10010000a041480)])]),(56,.ds 0 [(52,.s 0 0x10100080840090 0x1240200210008800300 0x1240210200002001290 [(37,.dc 0x22a845a44b8bd258660ec24)]),(40,.c 0 0x100088840090 0x1240008010000800700 0x124000800000e001290)]),(40,.ds 0x143 [(7,.c 0 0x1110080840020 0x402410000008800480 0x402411010006001420)])]
private def c16_17 : Cert := .s 0 0x20000a202182040624 0x24200c20000c000382 0x42006002006800426 [(57,.s 0 0x400214400184040400 0x48401240200a000584 0x84206002006800004 [(5,.c 0 0x80002402082800020 0x6000000008840080 0x6012002006040022),(4,.ds 0x8c424 [(10,.dc 0x7c5cb71cdf334bc15426)]),(1,.s 0 0x480002002182840400 0x4400008800100 0x48001600200e000502 [(56,.c 0 0x84000400082840000 0x102002008800500 0x411200208e040002)])]),(46,.s 0 0x10a002182840020 0x410008800192 0x4010a4020060002b2 [(69,.ds 0 [(2,.c 0 0x200000010104840000 0x200102402008000080 0x10201210e040004),(61,.dc 0x7bdc75d92c41ccd2e8970f82c),(62,.dc 0x1975cd4737c470ec0d)]),(2,.ds 0x16 [(56,.ds 0x1c1 [(50,.c 0 0x400080800290 0x100012008840000 0x108002002040294)])]),(62,.ds 0 [(50,.s 0 0x4000400180040290 0x10841200a000020 0x41080020028002b0 [(1,.dc 0x41cfe338ba2580d)])])]),(4,.s 0 0x2010000104840010 0x4018212008000110 0x86008202106040404 [(50,.ds 0x1d571817 [(70,.dc 0x85df67a59d65d464b815)]),(66,.dc 0x2177d92e41cd7)]),(56,.ds 0x21e845a7 [(62,.ds 0x1f6 [(10,.c 0 0x4008202082840000 0x10a212008000480 0x410200008e040082),(40,.dc 0x85599625473f8ba2580d)]),(40,.ds 0x143 [(7,.c 0 0x14010084840000 0x2100000008800080 0x82114010006000404)])]),(40,.ds 0x143 [(7,.s 0 0x4010184840000 0x240008000008800080 0x2c000c010006000404 [(5,.dc 0x8a6167b9d569d9965d4735c2e),(62,.dc 0x2368a5d56999965cd7)]),(62,.dc 0x2368bdd569599624bc13c0d)]),(62,.dc 0x8da2f755a5665895bcbc13c0d)]
private def c16_18 : Cert := .ds 0x50cdb35c54 [(73,c16_12),(39,c16_13),(54,c16_14),(6,c16_15),(43,.s 0 0x400110480100840420 0x600094404088000590 0x200784084180041030 [(9,.ds 0x1863544d [(58,.s 0 0x84102040324 0x85004088000200 0x85000082800124 [(26,.dc 0x7dcde354bc25c4b),(62,.dc 0x74db96398157cfa37c47)]),(41,.ds 0x52c47 [(2,.dc 0x8c5a761cd63346613015),(25,.c 0 0x400000080108800120 0x4000020000841200 0x8400000000a041120),(12,.dc 0x23269d8756902378bc12c46)]),(2,.s 0 0x4084004840200 0x400102000108800000 0x400106004106001204 [(31,.c 0 0x10404080841004 0x400110484008000000 0x400100080084041204),(46,.dc 0x1c15dd02)]),(25,.c 0 0x480100484100000220 0x400000400a041300 0x4100080102841020),(12,.ds 0x67 [(55,.dc 0x232869a7605722f066)])]),(67,.ds 0x875c1358cd1982c [(57,.c 0 0x80000024088800090 0x300080100840120 0x1000a410e0400b0),(41,.dc 0x14b11c24)]),(26,.ds 0xd5 [(58,.c 0 0x200080000084840010 0x4000800088001a0 0x20008008000c000134),(2,.dc 0x7054b35815),(41,.dc 0x22c6f95f52cfe15c470bc26)]),(2,.s 0 0x200084084180840010 0x400410420008800080 0x600494404082001014 [(57,.dc 0x1cd698cf)]),(41,.ds 0x14b [(8,.c 0 0x140001b0a0100000010 0x1000008a041110 0x100000b020082841000),(25,.dc 0x1c9618cd)]),(25,.dc 0x1c9618cd)]),(44,c16_16),(38,.s 0 0x1240208200180840200 0x14008801192 0x12c0208204002001696 [(5,.ds 0x7542e [(9,.c 0 0x80002004082001220 0x4081014008040200 0x4083000002841020),(69,.dc 0x22a7b896),(55,.c 0 0x1042008204000041022 0x8040a00000a0000a0 0x82402004002841002),(61,.dc 0x9061a7bd99518971943b)]),(55,.ds 0x8c9ef25c3b [(49,.c 0 0x42000204100041602 0x4080000008000704 0x6080004000841006),(58,.c 0 0x1040000204100800202 0x4081000008840184 0x4089004002040206)]),(48,.s 0 0x600100004100800292 0x28000001408a000714 0x480700000182001486 [(66,.c 0 0x40000004108800090 0x4001010080800500 0x400100408a001094),(45,.c 0 0x204100801012 0x4001000088800180 0x84001004082001416)]),(61,.ds 0 [(49,.c 0 0x280002004180040610 0x200200214008800310 0x80002000008801404)]),(62,.ds 0x1f6 [(66,.dc 0x2123f896)])]),(55,.s 0 0x48040a402002800420 0x104000820210c0003a0 0x14c0402600106001606 [(18,.s 0 0x8202100840124 0x48040242000a800480 0x4c040a602006000726 [(61,.ds 0x1ef [(67,.c 0 0x8c202008800120 0x20082221000402a0 0x208400010e040100),(49,.ds 0x18e [(8,.dc 0x2317a5d16fd765ad4e37c43),(45,.c 0 0x2000200104840020 0x90220008000020 0x2090000104040404)]),(25,.c 0 0x600100840020 0x84620008000380 0x8400010a040524)]),(62,.ds 0 [(52,.dc 0x7d98e5bcce11c2f),(50,.dc 0x216671965b12c2f44e0b00e)])]),(61,.ds 0x7b8cd [(49,.ds 0x7bd6a52d02354bc19c4d11c2f [(2,.c 0 0x2000200104800200 0x90620008000200 0x2090400104001004)]),(67,.dc 0x8754b19846),(41,.c 0 0x1400000202104800620 0x4020000220080015a0 0x1002008200106001304)]),(62,.s 0 0x404012402002801400 0x14400186001080005a0 0x104400a202106001222 [(58,.c 0 0x104000a202102800020 0x400000c800380 0x40e002006000222),(41,.ds 0x14b [(8,.s 0 0x1440008020100800200 0x200200a801100 0x104001a022006001202 [(45,.dc 0x8dda76396a33865)])])]),(41,.ds 0x14b [(8,.dc 0x2428499f5a94f4b902354bc)])]),(41,.ds 0x14b [(8,.s 0 0x1240008020180840200 0x8400200200a800100 0x12c420a022006001200 [(45,.dc 0x6196a3f8960980d),(4,.ds 0x2428498625826 [(51,.dc 0x232865f17bcd72f49719c24)]),(1,.s 0 0x484012002002800000 0x400011020088040100 0x84003022086041002 [(32,.dc 0x90a2f73da16054b408bc24847)]),(70,.dc 0x8ddf1)]),(31,.ds 0x21e3f8650ec0d [(18,.ds 0x1a525816 [(67,.c 0 0x208200080840020 0x80002022008800080 0x8020a202004000222),(61,.c 0 0x204200084840200 0xa0220088000a0 0x20e202004000624)]),(61,.s 0 0x1080208200080800200 0x4000020220088004a0 0x140020a202000001624 [(26,.ds 0xd5 [(2,.c 0 0xa202088000004 0x1000009222000800280 0x20300000c801004)])])]),(32,.ds 0x1ee418961983b [(52,.ds 0x69024 [(37,.dc 0x91de94b80d)]),(4,.c 0 0x1044000200100841010 0x8000202200a800400 0x8420a002002041414)]),(18,.ds 0x2583b [(52,.s 0 0x240200200000040230 0x400202200a0000b4 0x244202202002800204 [(1,.c 0 0x2002002840020 0x220008800000 0x12202002000022)]),(61,.ds 0x1ee [(4,.c 0 0x8202004840010 0x48000a22200a000400 0x480202000006040414)])]),(61,.c 0 0x1200208200000800234 0x680002022008000690 0x148020a202006001424),(12,.ds 0x65 [(67,.dc 0x91e1e67d914b8d53383b0900d)])]),(12,.ds 0x65 [(67,.s 0 0x20010a202100800220 0x280008210008000390 0x801020021060010b0 [(72,.dc 0x909023fcce2f00d),(31,.dc 0x879c165d2c3fc671343e0b00d),(1,.dc 0x33c0d)]),(32,.ds 0x107 [(69,.c 0 0x200000400100001482 0x400241200a000504 0x4002002102801086),(50,.s 0 0x1040008202100800600 0x412008000492 0x1040008600102001296 [(62,.s 0 0x40004200100800212 0x12008800480 0x4012002001612 [(46,.c 0 0x4008402002800010 0x1000000410108000290 0x1004008002102001282)])]),(61,.c 0 0x212100800210 0x2010400008000790 0x2010612102001404)]),(31,.ds 0x3f80d [(7,.s 0 0x404011400080800404 0x4000106120080004a0 0x4001212084001024 [(51,.dc 0x1ef65d72518fa35cbd19c2c),(56,.dc 0x65d875b9464b8ff)]),(61,.c 0 0x400010412088000524 0x402014600004001600 0x200401200c801124),(62,.c 0 0x400110602000800420 0x400014410088001500 0x40104202084001322)]),(62,.ds 0 [(56,.s 0 0x124010a202002800000 0x4000010008800390 0x410a002006001292 [(10,.c 0 0x240004200004801012 0x4000012008800080 0x4004012006001412),(46,.c 0 0x204000002002801210 0x200004410008000390 0x4400401200e001102)])]),(61,.ds 0x1ee [(7,.c 0 0x200008212008800024 0x600108600000000480 0x40010001200e0010a4),(4,.dc 0x2377bda7659775b0d619855)])]),(18,c16_17),(31,.ds 0x21e3f80d [(7,.ds 0x6743b [(40,.ds 0x147 [(62,.c 0 0x400004010008800420 0x4044014000800004a0 0x401501008c000000),(66,.c 0 0x410080800424 0x400500000008800080 0x440500010004000424)]),(62,.dc 0x74dc6691995cd2e3e8de2f42e)]),(61,.ds 0x19d [(72,.dc 0x21d7b9d7659773fcd6),(49,.c 0 0x82010400084800000 0x200210008800320 0x201001000c000524)]),(62,.ds 0 [(56,.c 0 0x102402088800000 0x1004208210000800500 0x104430a20200c000202)])]),(32,.s 0 0x12c000a202102000604 0x200418610008000392 0x80412402002800496 [(57,.c 0 0x2011400100800012 0x4012402008000190 0x86003002102000406),(62,.ds 0 [(50,.c 0 0x40004200100800212 0x400412008800080 0x401200a000612)])]),(62,.ds 0 [(56,.s 0 0x1240010600004000692 0x401a41200a000500 0x400a002006800292 [(57,.c 0 0x112402002800400 0x15400008000590 0x107002006000012),(50,.c 0 0x200004200008800212 0x204000612000000280 0x400401200a000412)])]),(61,.ds 0x1ee [(7,.c 0 0x600204202004800420 0x4804104120080004a0 0x28061c600006000084),(4,.ds 0x27 [(45,.dc 0x2365b055),(57,.c 0 0x14002004800010 0x48000240200a000500 0x480216400006000414)])])]
private def c16_19 : Cert := .s 0 0x1248208382200040220 0x20000000120040095b2 0x1248208200204809292 [(46,.s 0 0x200000400280800092 0x8000002010849124 0x402004020040492b6 [(55,.ds 0x6f95a42c0d [(61,.c 0 0x80002000808124 0x20004020040490a0 0x2080000204041304),(7,.c 0 0x8008002210800024 0x8482000049080 0x48000080214049024)]),(61,.ds 0x7b83b [(4,.c 0 0x2004849010 0x2200412000000100 0x2000400204049014),(40,.dc 0x1ef5cd461f8460b816)]),(43,.s 0 0x208108080000848220 0x208008400290000384 0x300080294049124 [(4,.dc 0x1ff66424)]),(40,.ds 0x147 [(12,.s 0 0x4000400080800290 0x10210800124 0x40000002140013b6 [(49,.ds 0x8aa127fd76428fe [(9,.dc 0x1f171d723e8d610c15),(62,.dc 0x1f171c43)]),(56,.c 0 0x200000000290800314 0x204000410000000290 0x4000010294001106)]),(62,.ds 0 [(56,.s 0 0x204000400280800010 0x2410000008190 0x204002000284008282 [(28,.c 0 0x200100000010840210 0x200000410000008390 0x40100010014048102),(18,.dc 0x22a5dd0a3e8bc25826)])])]),(62,.ds 0 [(56,.ds 0x1c7 [(12,.c 0 0x204002002000800210 0x200000400290000390 0x4002002294001102)])])]),(2,.s 0 0x1200000200280849004 0x24104000b2000800080 0x2450200092084049204 [(63,.s 0 0x2000000000084840090 0x80000b2000800000 0x92004001094 [(55,.c 0 0x400000082004841000 0x408402022000000080 0x4020a0004041084)]),(55,.s 0 0x440402282000800000 0x1000000020004849280 0x40040a002204049004 [(61,.c 0 0x88202004848000 0x101000a222200000280 0x10082000004049084),(28,.ds 0xe6 [(37,.c 0 0x410080002004848000 0x2410400022010000280 0x80020004049284),(49,.c 0 0x2000080080004848000 0x40000220010800200 0x40080200004009204)])]),(4,.ds 0x905d75b12c42ce3358ba09815 [(66,.dc 0x23185a047452f25c7c19424),(40,.dc 0x811ef5187c19424),(61,.dc 0x92e438c6017bdd171d9c53d0d)]),(61,.ds 0 [(51,.dc 0x8c5d1674fa35815),(49,.c 0 0x202000200004841200 0x2210000230080008200 0x2200020284049004)]),(28,.ds 0xe3 [(7,.ds 0x9263184a01674d625c7f0f815 [(56,.ds 0x1c7 [(40,.c 0 0x200000010004848000 0x2210000000010000080 0x10000010004049084)])])])]),(55,.s 0 0x2402408202010800420 0x10080083a2200049020 0x2442400180014049602 [(7,.ds 0x3b [(63,.dc 0x7f12e),(33,.c 0 0x2000182204049020 0x24004000220000084a0 0x2402000080004841400)]),(8,.ds 0x43 [(72,.dc 0x91d5e53ce31f065),(49,.ds 0x638e3 [(61,.dc 0x8c5d16fd895ad4e1944c),(41,.dc 0x8c98f5ad5a538e62f096)]),(41,.c 0 0x400000082004849002 0x40a000222210000100 0x420080a0014049202)]),(49,.ds 0x18f578e3 [(18,.dc 0x8c5f67bdd16f9895995f25857)])]),(61,.ds 0xfa [(64,.ds 0x203 [(49,.dc 0x8aa017bdcb7196b5390a25c24),(41,.c 0 0x10000202280000130 0x12000020004041290 0x2000202004841120),(8,.c 0 0x210000102280000210 0x2200210004041310 0x12000002004841000)]),(67,.ds 0x21a [(49,.c 0 0x200100020280008230 0x2200210004049130 0x2100020004841200),(18,.c 0 0x2000080022840002b0 0x2308232000040120 0x2100020004840290),(41,.c 0 0x800000220800082b0 0x2000202204009120 0x2000020004801290)]),(41,.ds 0x5b14e [(57,.dc 0x925cb63854),(49,.c 0 0x2200000200280008530 0x2000020004049230 0x2002000000084841500)]),(49,.dc 0x22a7bd0a358971f024)]),(41,.ds 0x16c538e3 [(57,.dc 0x92a3472cfe39854),(31,.c 0 0x2400000082084049422 0x14480082220000007a0 0x48008280004809102),(62,.ds 0 [(70,.c 0 0x440000222200000292 0x408000082014049100 0xa0004849292)])]),(56,.ds 0x204 [(67,.s 0 0x280000000280800090 0x200292000849100 0x80000082004049292 [(49,.c 0 0x200000090000848210 0x288200200290000310 0x80000090094049002),(28,.s 0 0x200000292000848200 0x280000200010000390 0x80000092004049092 [(57,.dc 0x1cd4b00e)])]),(31,.s 0 0x14000100080849000 0x3018200292000008700 0x2044000192084041502 [(7,.c 0 0x2014000102080041480 0x10200292004008400 0x4000180004809080)]),(62,.ds 0x1f6 [(63,.dc 0x7e58e),(66,.c 0 0x4000012000848010 0x2000002000010008590 0x4002012004041080),(28,.ds 0xe3 [(40,.dc 0x2418b1995184c)])]),(28,.ds 0xe3 [(40,.c 0 0x10102000000808090 0x2010000110010049510 0x102100014041282)])]),(31,.ds 0xfa [(43,.ds 0x1fc7d95f [(7,.c 0 0x2408408080000800420 0x80080000800480a0 0x2400600080084049400)]),(62,.ds 0x234 [(58,.c 0 0x8008212000808120 0x100c0082000800402a0 0x44000012084048102)])]),(62,.ds 0x234 [(58,.c 0 0x200400200000800290 0x208000292210048320 0x404000920040480b2),(28,.ds 0xe3 [(40,.c 0 0x4000020000008080b0 0x2000000010010049530 0x440002000014041282)])]),(28,.ds 0xe3 [(40,.c 0 0x4904020000008080b0 0x2000000110010049530 0x490402100014041282)])]
private def c16_20 : Cert := .ds 0x13b [(20,.s 0 0x88140118032 0x8010402801a060 0x8010c00a102016 [(56,.ds 0x1f658934338a71b4270580f [(75,.ds 0x25d [(13,.c 0 0x8000000084048108012 0x8004000108022000040 0x400010400a00a056)])]),(75,.ds 0 [(61,.dc 0x7b824),(62,.ds 0x1f7 [(27,.s 0 0x8000000084008100012 0xc100010070 0x8810a110022 [(13,.dc 0x33c6d)]),(38,.c 0 0x8414001a070 0x8000000008002108030 0xc002112042)]),(60,.dc 0x96db9418ee288870dc24)])]),(27,.s 0 0x184002024050 0xc108090030 0x81020b4066 [(13,.ds 0x7dd964d8de33c8f1b4330b00e [(32,.ds 0x25c40826 [(44,.dc 0x19159d3e37ccd2386f)]),(75,.ds 0x97026 [(5,.ds 0x7c42f [(17,.dc 0x964db3388e0d82c)])])]),(61,.s 0 0x8000080104108080010 0x8000000008000000064 0x8010c00a004034 [(56,.dc 0x6596223c15),(17,.c 0 0x80000000081000a0030 0x80104008020050 0x8010c10a080024)]),(62,.ds 0x971964d902378cd1d4330980e [(56,.ds 0x25a7195e4d024 [(50,.ds 0x197 [(19,.dc 0x9a)])])]),(50,.ds 0x7188c [(75,.ds 0x25a [(43,.dc 0x578de33433),(44,.ds 0x59875 [(56,.dc 0x25c70596588de33433)])])]),(75,.ds 0 [(56,.dc 0x71d5f4f8df3349a210330980e),(55,.s 0 0x801041080b0000 0x8002030064 0x8010c00a004026 [(43,.c 0 0x801000b4060 0x8000c008010020 0x8008400a024044)])])]),(55,.s 0 0x80104140098060 0x8802003c022 0x80184002024046 [(50,.ds 0x1f6 [(75,.ds 0x968f7 [(32,.c 0 0x40001080020b8004 0x8002000080100038040 0x6000088102004046),(19,.s 0 0x1080420a8024 0x2004080020028042 0x8002004088002000026 [(14,.dc 0x9719133475)])])]),(75,.ds 0x975b94f934338330b816 [(61,.ds 0x7b962418cf [(2,.dc 0x965bf4ed02334760d815)]),(44,.dc 0x259799bf59d3b230750dc0d)])]),(50,.ds 0 [(62,.s 0 0x4088140018032 0x400000000009a060 0x4004008002086012 [(75,.ds 0 [(56,.ds 0x968f7 [(43,.dc 0x25c)])])]),(75,.ds 0x25d [(1,.ds 0x9a2100e [(13,.ds 0x969c1659673d80d [(32,.dc 0x9719140836),(5,.dc 0x2c)]),(5,.dc 0x2382c)]),(2,.dc 0x40816)])]),(38,.ds 0x134 [(17,.ds 0x7048f [(75,.ds 0x25a57d3e3dccd0cc0f [(13,.dc 0x96d5a4fd36408f233c360b00d)])]),(75,.ds 0x25a [(43,.dc 0x96df77053e408ef334751bc16),(30,.dc 0x1363d82c)])]),(75,.ds 0x25d [(1,.dc 0x965f679d664089a210750d82f),(2,.dc 0x40816)])]
private def c16_21 : Cert := .s 0 0x1c11400ba030 0x10003002a02c050 0x100061102097066 [(39,c16_20),(54,.ds 0 [(60,.s 0 0x10000a1002124010 0x111200b2070 0x1000020102096026 [(38,.s 0 0x40084100120012 0x14020092074 0x400800021b6026 [(75,.ds 0x25a [(32,.ds 0x107 [(2,.dc 0x15)])])]),(44,.ds 0x588a6 [(75,.ds 0x25d [(1,.c 0 0x8000000101100092020 0x8000040010022120040 0x400011021b6022)])]),(75,.ds 0x25a [(20,.ds 0x9714b49d063bccd1b82e09c0f [(16,.c 0 0x40081102110020 0x1000031020010070 0x1040020002100016)]),(43,.c 0 0x811000b2034 0x1000021022024050 0x8001000020002096024)])]),(38,.ds 0x1342888f [(75,.ds 0x25a [(43,.s 0 0x800000008400012c010 0x412009a070 0x801021b6024 [(27,.ds 0xde [(17,.dc 0x8f)])]),(20,.c 0 0x44008118032 0x800000001012001a060 0x1412a002056)])]),(20,.ds 0x59ca2 [(75,.ds 0x25c [(4,.c 0 0x80000001e0008108010 0x8000000011120012040 0x12110a01a014),(15,.dc 0x1521fc33)])]),(50,.ds 0 [(62,.c 0 0x8000004080008008032 0x71100092070 0x40c110a09e002),(75,.ds 0x25a [(43,.dc 0x15f52d073bccd1d416),(44,.dc 0x59c75)])]),(75,.ds 0x25a [(43,.dc 0x15f52d073bccd1d416),(44,.dc 0x59c75)])]),(55,.s 0 0x1084005148098020 0xc1020134060 0x10840c400a12d004 [(44,.ds 0x785915980f [(75,.ds 0x1e665962 [(32,.c 0 0x20001011000b8002 0x1084000008138040 0x308400110a105002),(61,.dc 0x96d9159cee37ca22387f1d436)])]),(41,.ds 0x785bf5794b49cf63bca61f00e [(75,.ds 0x25a [(32,.s 0 0x10800411080b8000 0x20040a1000130042 0x308408000a109006 [(62,.dc 0x7d92637c7c)]),(19,.ds 0x9e [(1,.s 0 0x40000010420a0060 0x8001000021008008020 0x500002000a029042 [(29,.dc 0x9714e3ac33),(42,.dc 0x152)]),(43,.dc 0x971f76e5913c89a1f82e),(50,.ds 0x191 [(62,.dc 0x1f6)])])])]),(1,.ds 0x1523dc0f [(75,.ds 0 [(62,.c 0 0x8000004004048118002 0x45100098060 0x404114a185022)])]),(75,.ds 0 [(62,.c 0 0x80000000c1140190020 0x8000004004008008040 0x404510a09d020),(61,.ds 0x1ef548f7 [(17,.dc 0x1974dcdb23836)])])]),(38,.ds 0x4d0a2 [(17,.ds 0x7048f [(75,.ds 0x1e771d574d9023788c0cc2f [(61,.c 0 0x50100020070 0x8000000004048082030 0x1404a0a3044)])]),(75,.ds 0x971c64dcdf3347f1d43309c0f [(13,.ds 0 [(56,.dc 0x1c755d36378cf1f86d0980e)]),(2,.c 0 0x100004404019c010 0x2100094128018040 0x31000c0102005054)])]),(20,.ds 0xa2 [(44,.ds 0x70567 [(75,.ds 0x25c [(15,.dc 0x25b519243b87f0d82c),(4,.dc 0x2597bde771d664910733436)])]),(75,.s 0 0x80000000a0048108012 0x8000100051120010060 0x10006110a019036 [(13,.ds 0x6f [(56,.ds 0x1c1 [(62,.dc 0x2597ddc6549243dc24)])])])]),(50,.ds 0 [(62,.s 0 0x8000004080148008012 0x8000000071000092060 0x404100a09f032 [(56,.ds 0x1c7 [(13,.ds 0x719975592437cce1fc6d09c0f [(75,.ds 0 [(36,.dc 0x25a7dd91)])])])]),(75,.ds 0x25a [(43,.s 0 0x8001004080148008010 0x8000000021000092064 0x100400100a09f034 [(17,.c 0 0x81142020070 0x8001100021008080030 0x110002000a0a3044),(29,.ds 0xeb [(41,.c 0 0xa0040018070 0x800000000102008a030 0x21022093044)])]),(44,.s 0 0x41010480b8012 0x3100011120030060 0x310400010a00d032 [(13,.ds 0x6f [(56,.c 0 0x8000000101048022010 0x100001022028050 0x10010004a00a002),(61,.dc 0x975e964567408df3388e0b024)])]),(30,.s 0 0x800000000004009a034 0x31020028072 0x10620b7006 [(56,.dc 0x19655ceb27c8c21c6f0540e),(42,.c 0 0x800200002004002c012 0x500200ba070 0x2000060042097026)])])]),(75,.ds 0 [(62,.ds 0x1f752c75 [(56,.ds 0x1c6 [(13,.dc 0x152490f7378cd1f86f0cc0e)])]),(61,.c 0 0x210012004002c050 0x511280aa030 0x2100061102087064),(60,.dc 0x1e749033)])]
private def d16_0_ch0 : List (Nat × Nat × Cert) := [(24,0x41041000009,c16_11)]
private def d16_0_ch1 : List (Nat × Nat × Cert) := [(27,0x1041008008000040,c16_18),(26,0x186186000036,c16_19),(29,0x6186030030000180,.s 0 0x2480002400020801080 0x84030200808300 0x496010020009580 [(45,.ds 0x7b9c6645895ad4e3ac9619c3f [(55,.ds 0x1b9 [(49,.ds 0x18f [(8,.dc 0x2317a5d16f9a153cee19443)])])]),(18,.s 0 0x400090410000840400 0x400512420020000480 0x4078a030200040280 [(69,.dc 0x22a7bdd1659892f4971183b),(67,.dc 0x1ff7bd96624bc2484b1183b),(8,.dc 0x1fb7bdcb665893b843)]),(56,.ds 0x1cb [(69,.c 0 0x80102400000808080 0x200000010020800500 0x200102000020009080),(61,.ds 0x243 [(51,.dc 0x67453)])]),(61,.s 0 0x1600018420200800600 0x400094410020008580 0x120068c030200009300 [(67,.c 0 0x120000a020200008280 0x220c010020001300 0x2006020000809180),(49,.ds 0x6384b [(69,.dc 0x22f50c7e),(33,.dc 0x8c5d16f9a163d4f5190b3b843)])])]),(12,0x49000,.dc 0x87865)]
private def d16_0 : D1Cert := .o 0 0x4104104024408000ba 0x2648204202210000768 0x2d8614600602000297 (d16_0_ch0 ++ d16_0_ch1)
private def d16_1 : D1Cert := .o 0 0x51c109a034 0xb6038028050 0x930210b7066 [(25,0x6180186186036000,c16_21),(39,0x8008000000,.c 0 0x1006000048188030 0x8030000070 0x1006008009008006),(42,0x1040041041009000,.c 0 0x70041188030 0x8000000000030008070 0x8000000030041001006),(20,0x6000000180036,.dc 0x638a2),(75,0x8000000000000000000,.dc 0)]
private def orbs_16 : List (Nat × Nat × D1Cert) := [(23,0x7ff8e38e00e00e00e00,d16_0),(6,0x71c71ff1ff1ff1ff,d16_1)]
set_option maxHeartbeats 8000000 in
private lemma modes_16_ok : checkModesOk5 l4_16 cands_16 modes_16 badCols_16 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_16_ok : checkVmCompatOk cands_16 0xfff 0xfff000 0xfff000000 0xfff000000000 0x3f007007000000 0xfc0038000007000 0x3f000000038038000 0x1c70001c0000000007 0xe001c00001c0000038 0x70000070000001c01c0 0xb6d9659649649649649 0xdb6aaaaa92a92a92a92 0xedb4d34d24d24d24d24 compat_16 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_16_ok : checkCandsComplete l4_16 cands_16 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_16_ok : checkAutsOk5 l4_16 cands_16 auts_16 orbs_16 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_16_nodup : cands_16.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_16_ok : chkMode_16 0 (0xfffffffffffffffffff - (0xfffffffffffffffffff &&& foldOrbsD1 orbs_16 0)) 0x24104104005006d043a 0xc668a04a00a00110e28 0x22d8614600600502217 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb16_0_ch0_ok : checkD1OrbsG chkMode_16 compat_16 0 0x4104104024408000ba 0x2648204202210000768 0x2d8614600602000297 (1 <<< 23) 0x36df7df7ff7ff0497ff d16_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb16_0_ch1_ok : checkD1OrbsG chkMode_16 compat_16 0 0x4104104024408000ba 0x2648204202210000768 0x2d8614600602000297 (1 <<< 23) 0x36df7df7be7be0497f6 d16_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb16_0_ok : checkD1Cert chkMode_16 compat_16 0 0x24104104005006d043a 0xc668a04a00a00110e28 0x22d8614600600502217 (1 <<< 23) 0x36df7df7ff7ff0497ff d16_0 = true := by
  unfold d16_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb16_0_ch0_ok ?_
  rw [show peelOrbsC 0x36df7df7ff7ff0497ff d16_0_ch0 = 0x36df7df7be7be0497f6 by decide]
  exact orb16_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb16_1_ok : checkD1Cert chkMode_16 compat_16 0 0x24104104005006d043a 0xc668a04a00a00110e28 0x22d8614600600502217 (1 <<< 6) 0x80071c61ff1ff1bf036 d16_1 = true := by decide
private lemma orbs_16_ok : checkOrbsG5 chkMode_16 compat_16 0 0x24104104005006d043a 0xc668a04a00a00110e28 0x22d8614600600502217 0xfffffffffffffffffff orbs_16 = true := by
  unfold orbs_16
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfffffffffffffffffff - (1 <<< 23)) &&& compat_16 23 = 0x36df7df7ff7ff0497ff by decide]; exact orb16_0_ok
  rw [show 0xfffffffffffffffffff - (0xfffffffffffffffffff &&& 0x7ff8e38e00e00e00e00) = 0x80071c71ff1ff1ff1ff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x80071c71ff1ff1ff1ff - (1 <<< 6)) &&& compat_16 6 = 0x80071c61ff1ff1bf036 by decide]; exact orb16_1_ok
  rw [show 0x80071c71ff1ff1ff1ff - (0x80071c71ff1ff1ff1ff &&& 0x71c71ff1ff1ff1ff) = 0x8000000000000000000 by decide]
  rfl
private lemma solve_cls_16 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_16)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_16_ok vm_16_ok comp_16_ok auts_16_ok cands_16_nodup
    root_16_ok orbs_16_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw3
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify hlin hn4 hno3
  have hw_eq := w0_card_eq_of_masks hcid hL4_eq
  have hge3 : decide (3 ≤ maskW0Count (n45TargetMasks cid)) = true := decide_eq_true (by rw [← hw_eq]; exact hw3)
  have hcase : cid = 16 := by
    have hall : (List.range 17).all (fun c =>
      !decide (3 ≤ maskW0Count (n45TargetMasks c)) || c == 16) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hge3, Bool.not_true, Bool.false_or, beq_iff_eq] at h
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
  exact False.elim (solve_cls_16 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
