import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H2.R1.H1`
(isomorphism classes `['8']`) via finite orbit-reduced 7-coloring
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

private def l4_8 : List Nat := [0xf,0x71,0x381,0x1c01,0x492]
private def cands_8 : List Nat := [0x122,0x222,0x822,0x1022,0x142,0x242,0x842,0x1042,0x902,0x1102,0xa02,0x1202,0x114,0x214,0x814,0x1014,0xa4,0x124,0x224,0x424,0x824,0x1024,0xc4,0x144,0x244,0x444,0x844,0x1044,0x884,0x1084,0x504,0x904,0x1104,0x604,0xa04,0x1204,0x118,0x218,0x818,0x1018,0xa8,0x128,0x228,0x428,0x828,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x908,0x1108,0x608,0xa08,0x1208,0x910,0x1110,0xa10,0x1210,0x8a0,0x10a0,0x520,0x920,0x1120,0x620,0xa20,0x1220,0x8c0,0x10c0,0x540,0x940,0x1140,0x640,0xa40,0x1240]
private def compat_8 (i : Nat) : Nat := (if i < 40 then (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 0xffe3fffffdfffffdfce0 else 0xff1ffffffbfffffbf3d0) else (if i < 3 then 0xffb6ffffefffffeffab0 else (if i < 4 then 0xff6dffffdfffffdff570 else 0xe3ffffff7fffff7ffc0e))) else (if i < 7 then (if i < 6 then 0x1ffffffefffffefff30d else 0xb6fffffbfffffbfffa0b) else (if i < 8 then 0x6dfffff7fffff7fff507 else (if i < 9 then 0xf7f7ef7fffff7ffff8aa else 0xefefdefffffefffff466)))) else (if i < 15 then (if i < 12 then (if i < 11 then 0xbfbfbbfffffbfffff299 else 0x7f7f77fffff7fffff155) else (if i < 13 then 0xffffcfffffee3f7d0fff else (if i < 14 then 0xffff3fffffd1fefb0fff else 0xffffafffffbb6bef0fff))) else (if i < 17 then (if i < 16 then 0xffff5fffff76d7df0fff else 0xfffcfffffeffcf80ffff) else (if i < 18 then 0xffe3fffffdfe3f40effe else (if i < 19 then 0xff1ffffffbf1fec0dffd else 0xffdbfffff7fdbdc0ffff))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 0xffb6ffffeffb6bc0bffb else 0xff6dffffdff6d7c07ff7) else (if i < 23 then 0xfcffffffbfffc03effff else (if i < 24 then 0xe3ffffff7ffe303defef else 0x1ffffffefff1f03bdfdf))) else (if i < 27 then (if i < 26 then 0xdbfffffdfffdb037ffff else 0xb6fffffbfffb602fbfbf) else (if i < 28 then 0x6dfffff7fff6d01f7f7f else (if i < 29 then 0xfefeffeffffb4baebfff else 0xfdfdffdffff6c79e7fff)))) else (if i < 35 then (if i < 32 then (if i < 31 then 0xfbfbffbffffc3d75efff else 0xf7f7ef7ffffa2b6daeff) else (if i < 33 then 0xefefdefffff6175d6dff else (if i < 34 then 0xdfdffdfffff1bcf3dfff else 0xbfbfbbfffff16aeb9bff))) else (if i < 37 then (if i < 36 then 0x7f7f77fffff0d6db57ff else 0xffffce3f7d0fffffefff) else (if i < 38 then 0xffff31fefb0fffffdfff else (if i < 39 then 0xffffab6bef0fffffbfff else 0xffff56d7df0fffff7fff)))))) else (if i < 60 then (if i < 50 then (if i < 45 then (if i < 42 then (if i < 41 then 0xfffcffcf80fffffeffff else 0xffe3fe3f40effffdfffe) else (if i < 43 then 0xff1ff1fec0dffffbfffd else (if i < 44 then 0xffdbfdbdc0fffff7ffff else 0xffb6fb6bc0bfffeffffb))) else (if i < 47 then (if i < 46 then 0xff6df6d7c07fffdffff7 else 0xfcffffc03effffbfffff) else (if i < 48 then 0xe3fffe303defff7fffef else (if i < 49 then 0x1ffff1f03bdffeffffdf else 0xdbfffdb037fffdffffff)))) else (if i < 55 then (if i < 52 then (if i < 51 then 0xb6fffb602fbffbffffbf else 0x6dfff6d01f7ff7ffff7f) else (if i < 53 then 0xfefefb4baebfefffffff else (if i < 54 then 0xfdfdf6c79e7fdfffffff else 0xfbfbfc3d75efbfffffff))) else (if i < 57 then (if i < 56 then 0xf7f7ea2b6daf7ffffeff else 0xefefd6175d6efffffdff) else (if i < 58 then 0xdfdff1bcf3ddffffffff else (if i < 59 then 0xbfbfb16aeb9bfffffbff else 0x7f7f70d6db57fffff7ff))))) else (if i < 70 then (if i < 65 then (if i < 62 then (if i < 61 then 0xf7f78f7fffaf7fffaeff else 0xefef4effff6effff6dff) else (if i < 63 then 0xbfbf2bffff9bffff9bff else (if i < 64 then 0x7f7f17ffff57ffff57ff else 0xfeb4ffefeeffefeefffb))) else (if i < 67 then (if i < 66 then 0xfd6cffdfdeffdfdefff7 else 0xfbc3ffbff5ffbff5fffe) else (if i < 68 then 0xf7a2ef7fedff7fedfefa else (if i < 69 then 0xef61deffddfeffddfdf6 else 0xdf1bfdfff3fdfff3fffd)))) else (if i < 75 then (if i < 72 then (if i < 71 then 0xbf16bbffebfbffebfbf9 else 0x7f0d77ffdbf7ffdbf7f5) else (if i < 73 then 0xb4feffebbfffebbfffbf else (if i < 74 then 0x6cfdffd7bfffd7bfff7f else 0xc3fbffbd7fffbd7fffef))) else (if i < 77 then (if i < 76 then 0xa2f7ef7b7fff7b7ffeaf else 0x61efdef77ffef77ffd6f) else (if i < 78 then 0x1bdffdfcfffdfcffffdf else (if i < 79 then 0x16bfbbfafffbfafffb9f else 0xd7f77f6fff7f6fff75f)))))))
private def modes_8 : List (List Nat) := [[0,1,2,3,4]]
private def badCols_8 : List (List Nat) := [[0xfffffffffffffff,0xfffff00ffff00ffff0ff,0xfffffff1c73ff1c73f33,0xfffffffe38cffe38cfcc,0x2727f27249f27249ffff,0x0,0x0]]
private def auts_8 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,1,2,3,4,5,6,7,9,8,10,11,12],[0,1,2,3,4,6,5,7,8,9,10,11,12],[0,1,2,3,4,6,5,7,9,8,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,12,11],[0,1,3,2,4,5,6,7,9,8,10,11,12],[0,1,3,2,4,6,5,7,8,9,10,11,12],[0,1,3,2,4,6,5,7,9,8,10,11,12],[0,1,2,3,4,5,6,10,11,12,7,9,8],[0,1,2,3,4,5,6,10,12,11,7,8,9],[0,1,2,3,4,6,5,10,11,12,7,9,8],[0,1,2,3,4,6,5,10,12,11,7,8,9],[0,1,3,2,4,5,6,10,11,12,7,9,8],[0,1,3,2,4,5,6,10,12,11,7,8,9],[0,1,3,2,4,6,5,10,11,12,7,9,8],[0,1,3,2,4,6,5,10,12,11,7,8,9],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,2,3,7,8,9,4,5,6,10,12,11],[0,1,2,3,7,9,8,4,6,5,10,11,12],[0,1,2,3,7,9,8,4,6,5,10,12,11],[0,1,3,2,7,9,8,4,6,5,10,11,12],[0,1,3,2,7,9,8,4,6,5,10,12,11],[0,1,2,3,7,8,9,10,11,12,4,5,6],[0,1,2,3,7,8,9,10,12,11,4,5,6],[0,1,2,3,7,9,8,10,11,12,4,5,6],[0,1,2,3,7,9,8,10,12,11,4,5,6],[0,1,3,2,7,8,9,10,11,12,4,5,6],[0,1,3,2,7,8,9,10,12,11,4,5,6],[0,1,3,2,7,9,8,10,11,12,4,5,6],[0,1,3,2,7,9,8,10,12,11,4,5,6],[0,1,2,3,10,11,12,4,5,6,7,8,9],[0,1,2,3,10,11,12,4,5,6,7,9,8],[0,1,2,3,10,11,12,4,6,5,7,8,9],[0,1,2,3,10,11,12,4,6,5,7,9,8],[0,1,3,2,10,11,12,4,5,6,7,8,9],[0,1,3,2,10,11,12,4,5,6,7,9,8],[0,1,3,2,10,11,12,4,6,5,7,8,9],[0,1,3,2,10,11,12,4,6,5,7,9,8],[0,4,5,6,1,2,3,7,8,9,10,11,12],[0,4,6,5,1,3,2,7,8,9,10,11,12],[0,4,6,5,1,3,2,7,8,9,10,12,11],[0,4,5,6,1,2,3,10,11,12,7,9,8],[0,4,5,6,1,2,3,10,12,11,7,8,9],[0,4,5,6,1,3,2,10,11,12,7,8,9],[0,4,6,5,1,2,3,10,11,12,7,8,9],[0,4,5,6,7,8,9,1,2,3,10,11,12],[0,4,6,5,7,8,9,1,3,2,10,11,12],[0,4,6,5,7,8,9,1,3,2,10,12,11],[0,4,6,5,7,9,8,1,2,3,10,11,12],[0,4,5,6,7,8,9,10,11,12,1,2,3],[0,4,5,6,7,8,9,10,12,11,1,2,3],[0,4,5,6,7,9,8,10,11,12,1,2,3],[0,4,5,6,7,9,8,10,12,11,1,2,3],[0,4,6,5,7,8,9,10,11,12,1,2,3],[0,4,6,5,7,8,9,10,12,11,1,2,3],[0,4,6,5,7,9,8,10,11,12,1,2,3],[0,4,6,5,7,9,8,10,12,11,1,2,3],[0,4,5,6,10,11,12,1,2,3,7,8,9],[0,4,5,6,10,11,12,1,2,3,7,9,8],[0,4,6,5,10,11,12,1,2,3,7,8,9],[0,4,6,5,10,11,12,1,2,3,7,9,8],[0,4,5,6,10,11,12,7,8,9,1,2,3],[0,4,5,6,10,11,12,7,9,8,1,2,3],[0,4,6,5,10,11,12,7,8,9,1,2,3],[0,4,6,5,10,11,12,7,9,8,1,2,3],[0,7,8,9,1,2,3,4,5,6,10,11,12],[0,7,8,9,1,3,2,4,6,5,10,11,12],[0,7,9,8,1,3,2,4,5,6,10,11,12],[0,7,9,8,1,3,2,4,5,6,10,12,11],[0,7,8,9,1,2,3,10,11,12,4,5,6],[0,7,8,9,1,2,3,10,12,11,4,5,6],[0,7,8,9,1,3,2,10,11,12,4,5,6],[0,7,8,9,1,3,2,10,12,11,4,5,6],[0,7,9,8,4,5,6,1,3,2,10,11,12],[0,7,9,8,4,5,6,1,3,2,10,12,11],[0,7,8,9,4,5,6,10,11,12,1,2,3],[0,7,8,9,4,5,6,10,12,11,1,2,3],[0,7,8,9,4,6,5,10,11,12,1,2,3],[0,7,8,9,4,6,5,10,12,11,1,2,3],[0,10,11,12,1,2,3,4,5,6,7,8,9],[0,10,11,12,1,2,3,4,5,6,7,9,8],[0,10,11,12,1,2,3,4,6,5,7,8,9],[0,10,11,12,1,2,3,4,6,5,7,9,8],[0,10,11,12,1,3,2,4,5,6,7,8,9],[0,10,11,12,1,3,2,4,5,6,7,9,8],[0,10,11,12,1,3,2,4,6,5,7,8,9],[0,10,11,12,1,3,2,4,6,5,7,9,8],[0,10,11,12,1,2,3,7,8,9,4,5,6],[0,10,11,12,1,2,3,7,9,8,4,5,6],[0,10,11,12,1,3,2,7,8,9,4,5,6],[0,10,11,12,1,3,2,7,9,8,4,5,6],[0,10,11,12,4,5,6,1,2,3,7,8,9],[0,10,11,12,4,5,6,1,2,3,7,9,8],[0,10,11,12,4,6,5,1,2,3,7,8,9],[0,10,11,12,4,6,5,1,2,3,7,9,8],[0,10,11,12,4,5,6,7,8,9,1,2,3],[0,10,11,12,4,5,6,7,9,8,1,2,3],[0,10,11,12,4,6,5,7,8,9,1,2,3],[0,10,11,12,4,6,5,7,9,8,1,2,3]]
private def chkMode_8 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x0 0xfff 0xffffff000 0xffffff000000000 0xf00000f00000f000 0xff00003f00003f000f 0xff00000fc0000fc000f0 0x3030030410030410000 0x1c1c31c08211c0821311 0xe0e0ce01042e01042c22 0x24240242080242080000 0x49495494104494104544 0x9292a928208928208a88 badCols_8 m U b0 b1 b2
private def c8_0 : Cert := .ds 0x89d9d2987b [(53,.ds 0x6d9aa1783e [(66,.c 0 0x20005001000e88 0x10002001011118004 0x8010000044010110a88),(19,.s 0 0x4060001011080c00 0x10000200500100820d 0x8104020044000080609 [(7,.c 0 0x20005001080481 0x10042000011008005 0x8010042045010080080)]),(62,.dc 0x976216dd5549c8c13804)]),(66,.s 0 0x20100405001000408 0x10012400010008a84 0x8030010045011000a88 [(51,.ds 0x67ca72105a [(52,.dc 0x85a0968924310871f8561281b),(9,.c 0 0x4000005011010200 0x40008001001108404 0x8044000044000018400)]),(20,.c 0 0x40110401001008400 0x2005001100a88 0x8040012440000108a00),(16,.dc 0x5dd24310861784e0f81f)]),(46,.s 0 0x100040404041020e09 0x4010001b8084 0x8100000045001190289 [(56,.ds 0x1c7 [(28,.c 0 0x1000040510a0881 0x40000100840d 0x80000004440400a8c80),(7,.c 0 0x40004040400b0481 0x8000000440000128005 0x8004100044001098080),(62,.c 0 0x1000000011b0801 0x400040004100800d 0x80040004400401b0808)]),(28,.ds 0xe7 [(19,.c 0 0x40001011000a89 0x404001088405 0x800004044100000848c)]),(62,.dc 0x7d976490c423c5f)]),(7,.dc 0x97621709553dcc427c8f0f804),(19,.ds 0x24e714e227856 [(64,.ds 0x25d805f771d554d8c414804 [(3,.c 0 0x10042001001008400 0x108005001080008 0x801014a040000088000),(51,.dc 0x6793749007)]),(62,.c 0 0x100050001011000a09 0x10a001001088004 0x8100118040000080209)]),(73,.dc 0x9755523004),(62,.s 0 0x10000011030a0d 0x10142001000138000 0x801014004100110000d [(30,.dc 0x67d243c8e713813),(51,.c 0 0x10050001011010a01 0x800000004000100800d 0x8010048041000138000)])]
private def c8_1 : Cert := .ds 0xea1cc16 [(66,.dc 0x25d554c617c3f),(30,.ds 0x25d885fe555243d8c417c3f [(56,.dc 0x7e4f731804),(61,.c 0 0x4000004021004489 0x1a400041100805 0x8004010444040004888),(0,.c 0 0x1040d041000801 0x400a400020104481 0x800400204d021000400),(46,.c 0 0x5061000c88 0x104000409001104204 0x8104000444040004a88)]),(11,.s 0 0x4012000021000801 0x10148009001180004 0x8014142041020000005 [(17,.c 0 0x12140409021020004 0x1a404000024800 0x801211004d001000804),(38,.dc 0x1b267d764ccea29c6617804),(12,.dc 0x1f15d0c719016),(14,.c 0 0x10140009021000005 0x1a400001084801 0x8010110449000080804),(46,.c 0 0x10140409001000805 0x4000400020180001 0x8014100049021000004)]),(7,.s 0 0x12140009021100405 0x80104040010a4081 0x801a1104490001a0004 [(12,.ds 0x26c67 [(49,.s 0 0x4002040020001401 0x1010004c000181084 0x114102008021100005 [(52,.dc 0x1a2)]),(63,.c 0 0x140400020001405 0x100010404001181080 0x8100010044021000005)]),(49,.ds 0x18f [(19,.ds 0x9b [(14,.dc 0x76),(52,.dc 0x1a6)]),(52,.s 0 0x4012040020000001 0x2000049000104484 0x106102009021000405 [(17,.dc 0x8f)])])]),(62,.s 0 0x12140000021021200 0xa4080001a100d 0x801210244000100020d [(36,.c 0 0x104002401021000209 0x180010011a0004 0x81040124400000a0209),(52,.dc 0x899ef71da662d3f27c1e04c06)]),(19,.ds 0x9b [(46,.c 0 0x100040440020005609 0x1210004d000081004 0x11210040100100420d),(49,.ds 0x1c56393b [(36,.c 0 0x10001021000605 0x100002000001084009 0x810000204102000440c),(14,.ds 0x97a27805fe7a58b4f8c52781b [(2,.dc 0x17)])]),(14,.ds 0x97a27805fe7a5c53149e [(2,.c 0 0x100140001021004200 0x18009001080004 0x8100110040000084200),(36,.c 0 0x10001021000601 0x100008000001084009 0x8100000041020004408)])]),(46,.c 0 0x100040404020025609 0x100409001121004 0x810010004d001004209)]
private def c8_2 : Cert := .ds 0 [(14,.s 0 0x48050401041020c01 0x210a001001084200 0x4a1104401000a0201 [(39,.dc 0x63d774ec9e1dc3e04c04),(7,.ds 0x7fdc263cf62783b05c07 [(61,.dc 0x4)]),(2,.c 0 0x20140001101004200 0x4001a4010410a0804 0x80600504400400a4800)]),(66,.ds 0x859f6715a25d93f49ce21584a [(61,.dc 0x975f17bd77555363105e15c3e),(63,.c 0 0x110400110001680 0x2000a405001101004 0x8020010045011000280),(7,.dc 0x975f1709a65d155408e61483e)]),(62,.s 0 0x150400151021001 0x8008001180a85 0x80000104401400a1a80 [(61,.dc 0x7b98b3dc8f),(36,.c 0 0x10001011000a81 0x400a4000411a0005 0x40004411400a0080),(49,.dc 0x1a7638f726c8f12816)]),(63,.s 0 0x20010045011001200 0xa4400401a1404 0x201084051410a0400 [(54,.c 0 0x18400011021601 0x8040004001180085 0x8048440100121404),(0,.ds 0x63c9b0ec07 [(30,.ds 0xf2 [(28,.dc 0xe7),(10,.dc 0x52)]),(10,.ds 0x52 [(52,.dc 0x1a7),(28,.dc 0xe7)])]),(7,.ds 0x3b [(2,.c 0 0x1104040500a1080 0x20002401001021004 0x20010045141080080),(49,.c 0 0x8102001111100400 0x100050410a1080 0x8012040050121000)])]),(19,.ds 0xe227856 [(7,.s 0 0x2140009011000401 0x2404001081085 0x2002449100001404 [(52,.dc 0x7bda662d3f49c9f198520f813)]),(46,.c 0 0x2000400111001e05 0x14000d001080001 0x2140441100001404)]),(46,.s 0 0x40440050020e81 0x200040c100021005 0x2100040111001284 [(36,.c 0 0x1011000e05 0x400141120081 0x441140020404),(20,.dc 0x1ee5d957418c42946613c3f)]),(7,.ds 0x3b [(2,.c 0 0x150005050021080 0x2002009001001004 0x201004c141020080),(49,.c 0 0x12000141021401 0x210000d011100081 0x2102049010121400)])]
private def c8_3 : Cert := .ds 0x2067b9b24f8e619052 [(15,c8_0),(29,c8_1),(53,.ds 0x1aa [(19,.s 0 0x22000011004e09 0x12000005001081085 0x12002041110005a0c [(68,.c 0 0x60001011001c04 0x104002005001084080 0x8104022040000005404),(62,.ds 0x25d [(32,.dc 0x6d98f49907),(54,.c 0 0x20000011001a05 0x4040000001080089 0x800406004000000108c)]),(54,.c 0 0x20000101001605 0x40004011084889 0x8000060040010005c8c)]),(66,.s 0 0x20001011104e80 0x1200200510120100c 0x8012002040110105a84 [(16,.dc 0x21873)]),(11,.ds 0x81def6b92739cc621c7305806 [(38,.dc 0x18f4cca7),(62,.ds 0x7d8c52ac8e19c17 [(32,.c 0 0x10060001011010801 0x8000002000001100005 0x8010040041110010800),(16,.dc 0x19013),(28,.c 0 0x60000050021805 0x2002001001220001 0x8002020041041001004)])]),(14,.s 0 0x2020040141000601 0x10042000001014089 0x112042040100230200 [(2,.dc 0x7bdb655126414c613c16),(36,.dc 0x8198b55d264148613c3f)]),(62,.ds 0x1f66d83e [(61,.dc 0x975f77a555310af2988f06c04),(64,.c 0 0x20000141021201 0x10042001001200089 0x8010060041040021080),(28,.ds 0x7ddb76b8f7388c61283f06c06 [(36,.dc 0x7d957490c4)]),(36,.ds 0x49c4e [(0,.dc 0x25f7c555498c42ac04)])]),(54,.c 0 0x60040001001405 0x12000044010111288 0x112020000111330205),(7,.ds 0x3e [(61,.dc 0x25d805e955d3639cc423804)])]),(65,c8_2),(19,.s 0 0x104102401101004209 0x200000800d001081404 0xa10400a44000000540d [(7,.ds 0x6c9073883b [(39,.s 0 0x10010048011001004 0x4002440000085081 0x114002408101004005 [(10,.ds 0x6c852 [(28,.dc 0xe7),(52,.dc 0x1a7)]),(54,.ds 0x1b2 [(52,.dc 0x1a7)])]),(52,.ds 0x1a2 [(56,.dc 0x1f171c771985605804),(54,.c 0 0x2040000101001405 0x8010000001084081 0x800a010040100081404)])]),(11,.ds 0x1a23885a [(56,.dc 0x926077c5c719804),(32,.dc 0x25993a076dd9e63d05),(54,.dc 0x93a2181db76795431c64)]),(52,.ds 0x1a2 [(56,.dc 0x939f169d8b27c661481b04c04),(54,.ds 0x6d804 [(68,.c 0 0x2000040000001005400 0x8018008001080004 0xa008010040000085000)])]),(28,.ds 0x1b23884e [(32,.c 0 0x4040d011000001 0x200400a40000008040d 0x200400804d101080400)]),(54,.ds 0x6c84e [(32,.c 0 0x10048008001000005 0x2004000404001084409 0x2014008448100080404)])]),(14,.ds 0x73 [(7,.ds 0x85c3b [(2,.ds 0x16 [(16,.c 0 0x2110409141000004 0x8042400000014080 0x800a142049001010004),(46,.dc 0x5dcc6),(49,.dc 0x859ef71da24fd27408760f813)]),(46,.dc 0x976278457755507310af23c04),(49,.c 0 0x12110009141010001 0x100002000001224481 0x8112102049000230400)]),(66,.s 0 0x12110009001010a00 0x200000a40100001440c 0xa012108448001000404 [(32,.dc 0x25985d2641416),(21,.c 0 0x2000010440000000e04 0x1210a049001004000 0xa012100409001200404)]),(46,.c 0 0x100040400040034e01 0x1210000900123000c 0x112100449101004205),(2,.ds 0x16 [(16,.s 0 0x2000040041040014800 0x10201a001100010204 0x2102110040101004200 [(39,.c 0 0x52000100014a00 0x2000000048040010004 0x2100042040041004800)]),(73,.dc 0x24e7bdc76d9a24fd273d84a)]),(73,.ds 0x976267fd55490c623c841381b [(32,.dc 0x9664f7e5b7689263108615c04),(21,.ds 0x24e805f97a5563104f [(56,.dc 0x708f617c04),(39,.c 0 0x52000001200e01 0x10000008041004001 0x8010042048040200400)]),(39,.dc 0x89cc72308613c04),(64,.c 0 0x2000040001040020c01 0x100102000001024209 0xa100100041001000200)])]),(66,.ds 0x97555408c62ac5f0fc16 [(51,.c 0 0x2010001111001e04 0x10008005001310008 0x8012008040100111404),(28,.ds 0xe7 [(38,.c 0 0x2002440110001e04 0x2040000044000200088 0x2042102400101001484),(73,.c 0 0x2100049011001a00 0x204400204000000140c 0x2046100009101200400)]),(16,.ds 0x84 [(12,.c 0 0x12440000001e04 0x800800004c000011088 0x8008102408001010404),(46,.dc 0x1774cc3b),(73,.c 0 0x110005101000e08 0xa002009001010004 0x800a012044000010a08)]),(73,.ds 0 [(63,.dc 0x1fe7092431ca6)])]),(73,.s 0 0x100010004141021609 0x12102009010131004 0x811211004d011010209 [(21,.ds 0x1b22ac5a [(63,.dc 0x93e01709243dce215c17),(2,.dc 0x550ad)]),(11,.ds 0x6c85a [(32,.dc 0x63d3b4910738884)]),(54,.ds 0x7fdb2 [(32,.c 0 0x18040008011110401 0x1000410100000d 0x801801004c110110000)]),(63,.ds 0x1ff [(56,.dc 0x24f805f9708f73888419c57),(36,.ds 0x124 [(17,.dc 0x93a017e5a2388c4238561281b)])])]),(7,.ds 0x3b [(2,.s 0 0x150001051021080 0x102002409101000004 0x8102012440140021080 [(21,.c 0 0x2140409011001004 0x12404040201080 0x800201004d041000084),(38,.c 0 0x2142400110031004 0x44040030080 0x102002440141001004),(16,.c 0 0x110409141001004 0xc042400000011080 0x800c142049001010004)]),(62,.s 0 0x12110409141021000 0x42400000331080 0x8012142049001310000 [(28,.ds 0x6c95741cf7388ad19c04 [(49,.c 0 0x141021081 0x2102009011200001 0x8002100049010021080)]),(0,.ds 0x4 [(12,.ds 0x1c26c9a65dd3b310a31983e [(16,.dc 0)])])]),(49,.s 0 0x2040140331400 0x1200004d010001080 0x112102009011330000 [(52,.c 0 0x10040041001081 0x2102009001310401 0x102100049140031480),(0,.ds 0xa721c06 [(21,.dc 0x9760171ce631cad)])]),(46,.s 0 0x40c141021401 0x40401000331080 0x800004004d001310001 [(56,.dc 0x709764ccf6388c42386615804),(68,.dc 0x899b24fce7),(28,.dc 0xe72ac3f)])]),(46,.ds 0x55d073dcc52988c19c4e06c04 [(21,.c 0 0x40400050001e01 0x1210040d001201004 0x8012100049011000205),(36,.dc 0x97627555023c8c71784f),(39,.c 0 0x100000400141021609 0x10040408010131804 0x8110040040011010a09),(38,.c 0 0x100040404041021e01 0x1210040001013100c 0x112100044111110201),(62,.c 0 0x40400141021801 0x1210000001111020d 0x8012100440110131200)]),(62,.s 0 0x12110009011110a01 0x204014100100d 0x8012100049140311000 [(17,.dc 0x965f76dd9d63d543188d),(54,.s 0 0x100050000011010a09 0x2008048100111004 0x8102010040101201209 [(64,.c 0 0x10000000101001a01 0x4048008001200009 0x8014040040100201008)]),(51,.ds 0x19b [(3,.dc 0x2597dd9f551023c8e631464)])])]
private def c8_4 : Cert := .s 0 0x4008000d081010101 0x100001640104001d808 0x104001444c041001809 [(60,.s 0 0x10000040040040010c00 0x1002408000018048 0x10001002440001000008 [(50,.c 0 0x8060000041010c01 0x40004008001008009 0x10048040048000018800),(52,.c 0 0x50000041010c41 0x48002008001008009 0x10048040048000018440),(53,.c 0 0x60000041010c01 0x1048002000001008049 0x11048040040000018c40),(0,.dc 0x995e6554c421804)]),(67,.ds 0x879b26b852 [(38,.c 0 0x1000020440040009440 0x8042404000010808 0x1088042040001019840),(63,.c 0 0x70041040011440 0x1008006440000005008 0x1088044401001010440),(6,.c 0 0x32401041005808 0x4040009001018040 0x10004042440000015808)]),(54,.s 0 0x50004001010c09 0x2040808001d040 0x10000030444081005009 [(50,.dc 0x1ae64d3e1181f),(8,.dc 0x919764fd3331c7e1cc6611c1b),(72,.c 0 0x1008020048080009001 0x40044000015c08 0x1008040008001018c01)]),(10,.ds 0x1aa3f452 [(55,.c 0 0x22400041005409 0x80008001018001 0x10000082440000015008),(63,.c 0 0x324000c1005001 0x4005001010409 0x10000002441080015400)]),(63,.s 0 0x10000200410c0011140 0x8006405000014009 0x1008086440041001041 [(52,.dc 0x21769d8b),(66,.c 0 0x24400080011140 0x82405001005008 0x10000084045001010040)]),(6,.c 0 0x324000c1005809 0x8000d001018041 0x10000082445080015808),(53,.c 0 0x10000240000c1001909 0x8200500101c001 0x11000084045040011808)]
private def c8_5 : Cert := .s 0 0x210120000c1005809 0x40021388141 0xa10020400a002d148 [(66,.dc 0x995554ed242bc57),(36,.ds 0x124 [(0,.c 0 0x20010001061200c41 0x1000000200000118c001 0x100200000410a0380440),(10,.s 0 0x100010212a0400 0x200020010c100c008 0x100200100400c02a0008 [(20,.dc 0x28c7e)]),(63,.s 0 0x100010c12a0000 0x20002001021104140 0x100200100400202a0140 [(3,.c 0 0x8010001041080140 0x2041021004008 0x880000400a01a0140)])]),(54,.s 0 0x50000021208c41 0x80000080011a4009 0x100080400480203a8440 [(31,.c 0 0x20040000021200409 0x8010008001088841 0x28010040080280808),(8,.s 0 0x80100400200a1900 0x2004004000100d008 0x280500000013a0808 [(39,.ds 0x13b [(14,.dc 0x31477)])]),(67,.ds 0x9861d83d544ecc526c7719c1f [(63,.dc 0x1fe6dcef2bc9e1cc6415c1b)]),(12,.dc 0x20e7e53b28c9b19c1f)]),(63,.s 0 0x21010040041001100 0x20400002a5448 0x100210000000013a0540 [(31,.c 0 0x8000000021080441 0x10000012000001200009 0x10008010040080080040),(0,.c 0 0x1010040041005001 0x20002000021280441 0x10021002040020105400),(29,.c 0 0x80000400600a1540 0x12040001005008 0x100080100000411a0040)]),(10,.s 0 0x100000212a0401 0x200020000c100d009 0x100200100400c02a1008 [(20,.dc 0x20963d3b3d8a71981e),(39,.ds 0x13b [(14,.dc 0x1a24f8f63bcaf1581b),(49,.c 0 0x10040041001409 0x21002048020281000 0xa10120000a1220009)])]),(39,.ds 0x13b [(21,.dc 0x62d564fcfd)])]
private def c8_6 : Cert := .ds 0x1bd6a98f4cc9b1f852 [(39,.s 0 0x10000040040021004401 0x6408001081849 0x10080086440080005808 [(8,.c 0 0x1000004440020001908 0x24042048000085000 0x1024046400001004808),(72,.ds 0x247 [(49,.s 0 0x25002000021004409 0x80080008081080801 0x100a5082040080004808 [(12,.dc 0x66)])]),(64,.s 0 0x46400021001c09 0x5000008001084041 0x5006440080005808 [(55,.dc 0x1ba1581f)])]),(46,.ds 0x6c9744dcee3146416846 [(31,.c 0 0x400000a1008c41 0xc000404001080009 0x1000c040440020088440),(0,.s 0 0x250c0004021004001 0x400001081c41 0x10025000444000005c00 [(15,.dc 0x1fc5a)]),(63,.c 0 0xc0400020081540 0x21000404001005008 0x10021000040001080540)]),(63,.s 0 0x810c20000a1000101 0x20024004001081441 0x100a1022040080001540 [(14,.c 0 0x1000024000021080541 0x200c2000001004009 0x110200c4040000080040),(3,.c 0 0x10220400a0001508 0x1008044044000080040 0x10890c2000081001048)]),(11,.ds 0x5f [(62,.ds 0x2077c5b7 [(65,.dc 0x9961f825ba6c996554ff16847)]),(65,.s 0 0x100000c0004001004801 0x1000004040001089041 0x1108000004408000d000 [(8,.c 0 0x4044000081900 0x2004204000100d000 0x10020044004001080800),(49,.dc 0x2658660e639554ccfa19837)]),(54,.c 0 0x10200000a1005901 0x1000044004001088041 0x1100104004008000d840)]),(54,.ds 0x1b7 [(60,.dc 0x996096c9af6595527c1b)])]
private def c8_7 : Cert := .s 0 0x1000080040061001141 0x2500600400120c009 0x10a50000440c0125048 [(2,.s 0 0x440050312b0000 0x100240908100d804 0x100010064440802b5800 [(52,.ds 0x83da23c85a [(29,.c 0 0x420010a1005800 0x480100090410a0004 0x100480120400c00a5800),(54,.ds 0x1b6 [(17,.dc 0x20e7fde123c76),(19,.dc 0x825ff785b269cfe27c761985f)])]),(55,.ds 0x7d9ba [(28,.s 0 0x40020048011001800 0x80024400400a9004 0x480a04080412a0000 [(65,.dc 0x83dfe63d764ecf63149e2385e)]),(30,.s 0 0x10000000440040004800 0x24002408020218004 0x10024082040021214000 [(53,.dc 0x2657d9bf6b98b554c4)]),(53,.dc 0x7ddae62caf27c8f21c761985a),(65,.c 0 0x8240000100d000 0x10480000080010a0804 0x110480024400000ad800)]),(30,.ds 0x839aa3c8ee [(28,.c 0 0x20408050000804 0x21006405001208000 0x1002102004d041000004),(72,.dc 0x1f6)]),(53,.ds 0x1aa [(28,.dc 0x1af62cc71905a),(54,.ds 0x6dcfa [(12,.dc 0x986477fd5431464),(60,.dc 0x2477fde1),(72,.dc 0x1f6)]),(72,.dc 0x1f6)]),(65,.ds 0x216 [(63,.c 0 0x40401091021004 0x210064040000a5000 0x10021042041001004004),(72,.c 0 0x21042001081005800 0x4400000d0010a8004 0x100650020440800a5000)]),(72,.dc 0x1f6)]),(16,c8_4),(28,.s 0 0xc0060401011020801 0x400d001288540 0x100c0020448000028541 [(55,.s 0 0x200480500a1c40 0x48002440000209009 0x480a04080410a8441 [(65,.ds 0x20e6393b3dc9f23c7b17c33 [(0,.dc 0x18f3d89b1fc5a)])]),(60,.dc 0x1ff62cf62785606c04),(12,.ds 0x8460f6bd8e19c46 [(3,.c 0 0x40060048010081440 0x88006444000001108 0xc8022408001080540),(39,.dc 0x21f8397431c66158470cc04)]),(30,.dc 0x1fe6bd8e3dc7e1181b),(3,.dc 0x87d8f5dd3e278560d81b),(49,.dc 0x2177f9af6388f1f846),(65,.dc 0x1fe)]),(52,c8_5),(36,.s 0 0x41061008d40 0x440264010012a0008 0xc40204400a01a8140 [(0,.s 0 0x20001021380401 0x100800640004100c801 0x10080044410c0380800 [(65,.dc 0x994fa3c8a31fc5a15836),(62,.c 0 0x40020010e1000801 0x24401001388040 0x10004022440020180001),(6,.dc 0x995f96bcfa3c8ee29c9f16836)]),(65,.c 0 0x10400040010410a0540 0x8800240108110c800 0x110c80064400c01a0840),(14,.c 0 0x20001021280540 0x1048006401041024808 0x110480044400402a0d40),(72,.dc 0x2467fdf16a8f73a88d17c42),(63,.dc 0x7fdaa)]),(19,c8_6),(66,.s 0 0x10224000a1005d00 0x2008400c001208048 0x10021086444080205808 [(20,.ds 0xa3 [(6,.dc 0x79d5431ca51901e),(15,.dc 0x919e764d8b550c72941e),(72,.ds 0 [(62,.c 0 0xa0048001001900 0x24002040020001008 0x10024020008021100100)])]),(72,.ds 0 [(62,.c 0 0x1040080048080009800 0x20022040020201108 0x1060020008021008100)]),(64,.ds 0x206 [(60,.c 0 0x40020008021008440 0x1006400001200808 0x10041000448000008c40),(14,.c 0 0xa0008021000540 0x40006400001204808 0x10040020448000004d40),(31,.s 0 0x48020008081008040 0x6404001200c08 0x48002448000008c40 [(29,.ds 0x1ff7dcee16856 [(39,.dc 0x13b)]),(62,.dc 0x7ddaf62c5a)]),(46,.c 0 0x80400020009d40 0x1000040c001201008 0x10010000048021008540)])]),(46,.s 0 0x25040404040221c08 0x44002012d140 0xa5080044021208148 [(31,.c 0 0x404000a1000c09 0x2400000c001208041 0x10024000444080200808),(0,.ds 0xee19c04 [(63,.s 0 0x10c0400021005001 0x20000000041300441 0x10021000440040005440 [(38,.dc 0x13329867)]),(39,.ds 0x13b [(14,.dc 0x1dc33)])]),(63,.dc 0x265865be554c62bc57),(39,.ds 0x13b [(14,.ds 0x76 [(21,.dc 0x99a195dd56310ad15c33)])])]),(10,.ds 0x6a852 [(55,.ds 0x1bf2b473 [(39,.c 0 0x20080000021005009 0x2008041320401 0x10020000048040025408),(63,.dc 0x99e41839ba6b9571581b)]),(39,.ds 0x1b263d3b [(21,.c 0 0x10420000c1005401 0x1000004008001200001 0x11001006040080205000),(50,.dc 0x799973dc76)]),(54,.ds 0x1b2 [(53,.dc 0x24781dff799b74cc7f1d81b),(63,.dc 0x99e41839e655d331d81b)]),(63,.ds 0x266905574d8ff3dc7619c1b [(60,.dc 0x1563c8ef),(65,.dc 0x2678398e4ccfd3c866)])]),(53,.ds 0x1aa [(55,.s 0 0x1000020040041009041 0x8002000001124809 0x1008080040000329840 [(64,.c 0 0x82000001005809 0x4020000041228041 0x10004022040040025808)]),(54,.ds 0x1b74cc7e [(60,.dc 0x996416c9af31c8c1681b),(63,.dc 0x99619659553e8af29c8e1cc1b),(11,.c 0 0x60040001001901 0x1000400404400020d040 0x10084020004081124101)]),(63,.dc 0x26586596554fa2bca323873),(11,.ds 0x5f [(62,.dc 0x81df1)])]),(54,.ds 0x1b2 [(8,.s 0 0x20040040021001108 0x1000400004c000105000 0x10024044004001224008 [(15,.c 0 0x1010040040000008800 0x20004044001000108 0x1030000000001128100),(11,.ds 0x98646819f14fcc71cc5e [(65,.c 0 0x40000001104900 0x100000400c001021000 0x11000044040000125800)])]),(63,.ds 0x266905331d8670dc1b [(60,.dc 0xcc1f)]),(39,.ds 0x13b [(21,.dc 0x91e077c5e64fc7616833),(50,.ds 0x1953f8a3 [(67,.dc 0x7c5975513e3bcc51cc641681b),(11,.dc 0xef1d85a)]),(11,.dc 0x99e09819f17855717833)]),(11,.ds 0x5a [(29,.ds 0xef [(14,.dc 0x65c73)])])]),(39,.ds 0x63d3b [(21,.s 0 0x800000400c1001901 0x5002048000005040 0x85086000001204101 [(72,.dc 0x24687df16fd8b4f8c71cc47)]),(50,.s 0 0x250000400c0005808 0x80000048001101101 0xa5004000001024109 [(29,.ds 0xee [(14,.c 0 0x8041020901 0x4000020024009 0x10000004048021000100),(3,.c 0 0x10000048060001100 0x1004040001001008 0x910000080c1120000)])]),(11,.ds 0x5a [(8,.c 0 0x61021900 0x1010002008001104000 0x11010000048040021800),(29,.ds 0xef [(14,.c 0 0x82000021004801 0x1000000008041020041 0x11000002040040024800)])])]),(63,.ds 0x26586596554ff28c8e [(38,.dc 0x21f825ff63d564cca523c1b)]),(11,.ds 0x5a [(8,.ds 0x26782596554a32385e [(15,.dc 0x26183e067c593550c72948d)]),(29,.dc 0x26586596554fa3bca323873)])]
private def c8_8 : Cert := .ds 0x6f4f73b8e227c8616813 [(52,.ds 0x959b66883f [(31,.c 0 0x2010800001010814 0x402004a800020290090 0x40220420400a1200004),(14,.ds 0x76 [(16,.dc 0x95e4e6dd9b62d7c558f22103e),(21,.c 0 0x2040050000041004880 0x400000a040001000014 0x6040040840000204090),(29,.c 0 0x400500000610a0880 0x400000a800001004014 0x40400108400400a4890)])]),(54,.ds 0x6c936 [(7,.ds 0x1f6554ff3a8c42788e1dc3e [(21,.c 0 0x40040091000004 0x4020444000004080 0x4064400001200004),(65,.c 0 0x40000091020004 0x10020044040000a4080 0x1002044440001080004),(50,.c 0 0x60040031000004 0x2004040000094080 0x20240000810b0004)]),(14,.ds 0x77 [(17,.dc 0x24e91db66a99b65cea1d85f),(19,.c 0 0x60040020004810 0x100200c440000080014 0x1002044400001084800)]),(31,.c 0 0x2000028440080000814 0x24044044020290010 0x2024068400021010004)]),(74,.ds 0x95936 [(50,.s 0 0x2000000040091004880 0x4024020000021000004 0x60240240400a0224080 [(16,.c 0 0x2000020040080000804 0x2004040000014080 0x2002024000001010004),(19,.c 0 0x40000200000b1000804 0x2004000001084080 0x4002024040020080004)]),(14,.ds 0x77 [(7,.s 0 0x20040020034080 0x10020004000000b0004 0x1002080440001084080 [(21,.dc 0x95de9310ad)]),(17,.c 0 0x4000020400020024800 0x1002008440000020004 0x5002080040001004800),(19,.dc 0x24991e097bdaa66cea1d85e)]),(7,.s 0 0x204400b0020080 0x4024000404000230004 0x4024080044091210080 [(19,.dc 0x6b976551333e8ef3889b0ec16)])]),(38,.ds 0x62d36 [(7,.s 0 0x400008040700b0080 0x20022800001010004 0x600200440c10a0080 [(21,.dc 0x2176a974559373e8f2398ad),(46,.c 0 0x2000000031030004 0x400004040400b0080 0x420004400c1000004)]),(47,.ds 0x93a1683d7f3d8ef2bc9e23887 [(53,.c 0 0x200040c10b0800 0x1002000040011000004 0x10020008440102b0800)])]),(7,.ds 0x3f [(46,.ds 0x1ba558fe3a8e6310ad1d83e [(16,.dc 0x1bd3e8f231484),(65,.c 0 0x2000440090000004 0x400000400400a4080 0x420804000410a0004)]),(14,.ds 0x1aa3c877 [(17,.c 0 0x20040021004080 0x20082800001000004 0x20084840000024080),(19,.c 0 0x20040021004080 0x1002002000001080004 0x1002084840000084080)]),(53,.c 0 0x200000c10b0080 0x1002002040011000004 0x10020848400102b0080)]),(14,.ds 0x3c877 [(17,.c 0 0x2020040021000014 0x100000a440000024810 0x1002084c00001020804),(19,.c 0 0x20c40020004810 0x100200e040000080014 0x1002084c00001084800)])]
private def c8_9 : Cert := .s 0 0x20086840080200118 0x20440284400001a0091 0x20e402ec00001220009 [(2,c8_8),(16,.ds 0x133218731781b [(6,.ds 0x959bd6d8f21dc33 [(38,.s 0 0x200440c1000009 0x4000042840000010840 0x408004a804001010809 [(46,.c 0 0x2040000041010841 0x80000404081000009 0x82000440080010040),(66,.dc 0x1ee5f5564ccc40d81b),(73,.dc 0x865ee55533310861683606c04)]),(52,.c 0 0x4000052800041010801 0x2000040001004049 0x408204a840080010040),(3,.c 0 0x2040840040010040 0x200002ac00080014008 0x20820a8440081000040)]),(52,.ds 0x2566d9a23c856 [(8,.ds 0x1f616847 [(66,.dc 0x249845f17bd9e5f15721046)]),(31,.ds 0x1f63fc5a [(0,.dc 0x1f766d553f4c417804),(66,.dc 0x926117bda7678fa)])]),(54,.ds 0x6d856 [(50,.c 0 0x2044000000010c11 0x80020000001004199 0x82024040081010100)]),(74,.ds 0x95856 [(50,.c 0 0x2004000001010c01 0x2080020000081004189 0x2082024040080010100)]),(30,.ds 0x3dc57 [(0,.dc 0x19e554c416804)]),(10,.ds 0x56 [(50,.c 0 0x20000001010411 0x2004000001004089 0x2004040080010010)])]),(28,.ds 0x1bd6c8e216833 [(8,.ds 0x1333dc9f1181b [(47,.c 0 0x20440000440500a0800 0x20020040001000188 0x20640208040412a0100),(50,.s 0 0x2020040011000100 0x4040040000041000888 0x4042044040050220800 [(19,.dc 0x26c1f)]),(74,.c 0 0x2000028400011080900 0x2000044001000088 0x20020284400002a0100)]),(74,.ds 0x95936 [(50,.ds 0x7d9ae64d57310ab234560fc04 [(3,.dc 0x95e4e2781b)]),(10,.c 0 0x20000284000000a0481 0x2000444010220009 0x2082088040011080080)]),(30,.ds 0x3dc57 [(0,.s 0 0x28400051000c01 0x20000440010000c1 0x20acc40040200440 [(49,.c 0 0xa0004041000c81 0x2002000011200041 0x2082044010000880)]),(38,.ds 0x133 [(6,.ds 0xd81b [(47,.dc 0x5fd554d8f631033),(49,.dc 0x63d554d8f631033)])])]),(10,.ds 0x4cc57 [(0,.ds 0x825ee6557d558e6310ad14804 [(49,.dc 0x2496a98f)])]),(38,.ds 0x133 [(6,.ds 0x87d9d5f536318ab [(49,.s 0 0x2040020044000020001 0x2040010280848 0x20c0002004011020809 [(65,.dc 0x20e)])])])]),(52,.ds 0x2566d9a23c85a [(8,.ds 0x7d89f1cc47 [(17,.dc 0x19d55cef3108d1d81b),(66,.c 0 0x20012000021200900 0x2000040001004088 0x2200a840020300100),(29,.c 0 0x10000061000988 0x400404a800001184000 0x4004052840040004888)]),(31,.s 0 0x2010040001000801 0x40240428000212804c1 0x402604a8400a0200400 [(3,.c 0 0x4000042840020000418 0x2010040001080050 0x400205a800081000008),(4,.c 0 0x40050040020080c10 0x2002040001200010 0x42018000081080800)]),(10,.ds 0x3b856 [(3,.ds 0x9f1cc1b [(20,.c 0 0x2010040021000410 0x4040042040040000018 0x4042058800041100000)]),(14,.ds 0x73 [(19,.c 0 0x4020042800020004411 0x2018000001080091 0x4022052840001004000)])]),(6,.ds 0xab1d833 [(20,.c 0 0x2010040041000841 0x4020042000021000009 0x402204a840020100040),(29,.ds 0xee [(3,.ds 0x1dc1f [(66,.dc 0x216),(17,.dc 0x5588c0d81b),(51,.dc 0x19d558c40d81b)]),(14,.ds 0x77 [(17,.dc 0x1a7558ea23076)])])]),(29,.ds 0xee [(3,.dc 0x7d9a766d8b3dcea27c73),(14,.ds 0x73 [(19,.dc 0x19b55cef1d804)])]),(14,.ds 0x73 [(19,.dc 0x926097bd9b55c7617804)])]),(6,.ds 0x959bd6d8f22ac7616833 [(20,.ds 0xa6 [(65,.c 0 0x2040440040000841 0x4000a404001100001 0x42080844001000040),(29,.s 0 0x40000c0004061000809 0x2000040001000041 0x4002008844040100808 [(49,.c 0 0x80040021000841 0x44002004041000009 0x44000044060100040),(46,.c 0 0x40040061000841 0x2000404001100009 0x2080440020100040)]),(3,.s 0 0x2020440040000040 0xc0404001000008 0x20c8840001100040 [(49,.dc 0x62d37),(73,.dc 0x95e176e9b23dcc4)]),(38,.ds 0x1aa4dc5e [(46,.dc 0x95e166c97455d36318a516804),(51,.dc 0x2166c99d55d36310a516804)])]),(29,.ds 0xee [(14,.s 0 0xc2c00021004809 0x4000000040041080041 0x408000ac40040024808 [(66,.c 0 0x80c40020000840 0x4000ac00000004008 0x40008040021000040)]),(38,.s 0 0x40040044021000001 0x2c40000080848 0xc000ac04081020809 [(30,.dc 0x67d564ccf23b8c41683606c04),(74,.dc 0x7bd564ccee3109f1683606c04)]),(3,.s 0 0xc0040061000040 0x400ac00001080008 0x84008c400c00a0040 [(66,.dc 0x85d7c5d0fa3b8c5),(74,.dc 0x1ee)])]),(38,.ds 0x87db25f174555363f4c6 [(49,.s 0 0x20400200440c0020001 0x2040000280848 0x20c0002004001020809 [(65,.dc 0x83c5a)]),(74,.c 0 0x2000000001080841 0x2080028404081220009 0x20820284400800a0040)])]),(30,.ds 0x3dcea1cc57 [(0,.s 0 0x2000000040041004c81 0x24002004021300001 0x202400c844020004080 [(46,.c 0 0x24000404060200c01 0x440000104081 0x24080044021200000),(53,.c 0 0x10022000041100c01 0x1002000044001004081 0x1012086840000300800),(55,.dc 0x1bd66cad)]),(38,.ds 0x83d9e5d9333c8ef2985a11c1b [(21,.dc 0x21f67c52)]),(11,.ds 0x3b85a [(8,.c 0 0x1000020440060000900 0x1200a040001104000 0x1012004c00041200800)])]),(29,.ds 0x6f4ea17852 [(31,.s 0 0x40040040021000411 0x6c44000080898 0x4000ec00081000809 [(74,.c 0 0x4000400081080c01 0x4000000044021000089 0x400400c440020080400),(62,.ds 0x7d99b64d8b554c42783e09804 [(66,.c 0 0xec40080000810 0x44000040020000098 0x4400ec00021000000)])]),(54,.s 0 0x40040021000511 0x4404001084889 0x8000c4400001a0910 [(62,.s 0 0x4040440020000019 0xc0400001a0890 0x840004000011a0889 [(8,.dc 0x6dd9e554c42788e1081b)])]),(74,.ds 0x2564d876 [(50,.dc 0x21f7d993554c429c5f0fc04)]),(14,.dc 0x8599b63d7f5d88e1dc5f07c06),(38,.dc 0x21666d8f5fd362385f07c06)]),(54,.s 0 0x40040001004c91 0x20040244040012a0009 0x20840284400801a4090 [(8,.s 0 0x10060040001000100 0x1002004444000084088 0x10120444000013a0000 [(51,.c 0 0x4048040000080800 0x20000044001004108 0x240080000013a0100),(11,.c 0 0x20400001120900 0x2024044004001284000 0x2024040440000124800)]),(65,.dc 0x91df17bd9723473)]),(74,.s 0 0x4024000404000220c09 0x20000084400801a4081 0x60a4080044081204088 [(8,.ds 0x6a842 [(50,.c 0 0x4000020040000004908 0x12000040001180080 0x4012004000001224808),(11,.s 0 0x204400001a0900 0x4024008044000204000 0x40240004040013a0800 [(73,.dc 0x95a4f55536310ab28c9b23c76)])]),(50,.s 0 0x4024020000001004c01 0x20000040000013a0089 0x60240200400801a4080 [(67,.c 0 0x2000000040000080c80 0x4024024040000204008 0x60a4020000001084080)]),(53,.ds 0x1aa [(11,.c 0 0x800a0000081120801 0x4004000004001284001 0x4084020040000124000)])]),(10,.ds 0x9f1cc57 [(0,.s 0 0x2000020040081004481 0xa404001380001 0x200008ec40080104080 [(65,.dc 0x83dbf679976397f5d9552983b)]),(38,.ds 0x133 [(20,.c 0 0x2002440000000410 0x20020044001000098 0x2202ac00001100000)])]),(14,.ds 0x73 [(19,.ds 0x9f16847 [(0,.dc 0x83d9b5d9553109b1dc04)]),(11,.c 0 0x20c0020440000020811 0x2000a040001004110 0x20e00a4c00001220101)]),(38,.ds 0x133 [(20,.ds 0xa61781b [(65,.ds 0x85a0f6758f5f4c62945a11c06 [(46,.dc 0x2117b976554c729804)])]),(11,.ds 0x5a [(8,.ds 0x46 [(47,.c 0 0x10400200400000a0900 0x12000044001200000 0x10520008000010a0800)])])]),(11,.ds 0x5a [(8,.c 0 0x10400204400000a0900 0x12002040001300000 0x105200cc000010a0800)])]
private def c8_10 : Cert := .ds 0x2066a8ea3987319042 [(46,.ds 0x20f5d9273d89e1783b [(16,.ds 0x715574cd2441cc52107f1981b [(39,.dc 0x89db25dd544f8f22186416846),(54,.dc 0x1b25dd561f86716846)]),(15,.s 0 0x4400001a0900 0x44040040040008080 0x1441404000411a0880 [(3,.c 0 0x140041011008100 0x44000405041080008 0x440004400401a8100),(36,.dc 0x21681df149cf639ca7),(28,.c 0 0x40040011008900 0x400004040410a0080 0x140100440040028100),(38,.c 0 0x40040041008900 0x1400004040010a0080 0x140100440000128100)]),(28,.s 0 0x40401010020988 0x4441402a1000 0x100140041151001888 [(39,.c 0 0x40040440050081800 0x48001001188 0x1400004081412a0100),(65,.c 0 0x20040400041021900 0x1004050100a1080 0x20100041111000100)]),(39,.s 0 0x4000440160021100 0x40048000185888 0x104040400141024888 [(21,.c 0 0x40048041001900 0x44000440000005080 0x44000408001200100),(66,.c 0 0x40000408021001100 0x10000400000105888 0x50000048101100800)]),(54,.dc 0x2076dd332981b),(56,.dc 0x85a0981dfe71d332941b),(64,.dc 0x2074cc1b)]),(65,.s 0 0x4100100d100 0x804a801011180880 0x804684011002d800 [(30,.s 0 0x10005041000980 0x10e80101110c000 0x118844050104880 [(39,.ds 0x2466557d55d3b28c3f [(49,.dc 0x1a263d554f8e21cc5a11c3b)]),(63,.c 0 0x10041051004080 0x20006005001000100 0x2010a840010104180),(72,.c 0 0x41041008900 0x24002005001004080 0x2410a840000108100)]),(38,.ds 0x24667533418a7 [(56,.ds 0x1c53148c [(66,.c 0 0x8002040010009900 0x20000044000101080 0x28102004001008100)]),(66,.dc 0x9060f7e57d388a516847)]),(39,.c 0 0x10048011001900 0x4024042840000185080 0x4024046808101024100),(56,.c 0 0x8012040010009900 0x10400040400001a5080 0x10481060000010a8100),(66,.dc 0x91a0f7e5a25f5063887316847),(52,.ds 0x699552387f1dc5e [(63,.c 0 0x4020042801001004100 0x180011011a1080 0x4020052840100025000)]),(72,.ds 0x246 [(14,.dc 0x95a476d98e5f95523c5e)])]),(39,.ds 0x2566393b26c5e [(30,.s 0 0x1000014800060010908 0x848010114080 0x1100014040051004888 [(21,.c 0 0x2004010040050000880 0x2048001004100 0x2004004808041200180),(64,.dc 0x8199763d7f5513e1cc5f0ec1b),(49,.ds 0x1a762d544f87317c1f [(16,.c 0 0x10008041010900 0x104002000000014088 0x104002048001004100)])]),(72,.s 0 0x40021005180 0x4000042808001180808 0x4000042840100225888 [(16,.c 0 0x48001001900 0x4004042840000015088 0x4004042808101010100),(62,.c 0 0x4004042800021200108 0x80011a1880 0x4004042840100221888)]),(14,.ds 0x2071d81e [(16,.c 0 0x10048001000900 0x4000042840000014088 0x4100046808101010100),(7,.ds 0x9443e [(47,.c 0 0x10000808021000100 0x108000002a4080 0x100100481012a0000),(49,.c 0 0x400100481000a0000 0x2040020204180 0x1400020080212a0100)])]),(7,.s 0 0x10000048001001100 0x4000042840030191080 0x4010046808131230000 [(52,.dc 0x68955408af23046)])]),(15,.s 0 0x300440400a0980 0x10146841010118000 0x1101508050511b0880 [(51,.ds 0x19f [(54,.s 0 0x1010040040010000900 0x100010044001008008 0x1110058004011120808 [(16,.c 0 0x10040001008900 0x4040004001010008 0x4048040000018100),(19,.c 0 0x1010050000011008800 0x8004001080108 0x1010048040000088100)]),(72,.s 0 0x1000000041041000100 0x4000000005001008808 0x5000008044040120808 [(19,.dc 0x2518959f4cc9f1f85a11c1b),(16,.dc 0x905f73c8871f85a1181b)]),(3,.s 0 0x10040010038100 0x10000005001030008 0x10008041001108100 [(19,.dc 0x805f74dd243109f),(30,.dc 0x67d243c8e7314a7)]),(36,.c 0 0x10041010018900 0x440080010401b0000 0x144000040041028100)]),(72,.ds 0 [(74,.c 0 0x1000020041001008100 0x50011b0888 0x11001000400001b8800),(3,.ds 0x7d81e [(17,.dc 0x1f7715b65f9374988f),(19,.c 0 0x42801001008100 0x4120005001080008 0x4162840000088000)]),(62,.dc 0x1f67145f)]),(74,.ds 0 [(3,.ds 0x95a0655533490c427c8f1f81b [(28,.dc 0x9464f709af38846),(56,.dc 0x1c5550c5)]),(73,.ds 0x24e7145f [(52,.dc 0x25792557490a326c841fc5e)])]),(3,.ds 0x1e [(17,.dc 0x1553188c),(19,.s 0 0x10142801011008000 0x2000024005001080108 0x2010022840000088100 [(52,.dc 0x925a762d7d55846)])])]),(30,.s 0 0x1018030001061000900 0x4045011204088 0x1018118840050104880 [(16,.s 0 0x3000020841040010100 0xe805000014888 0x3100100044041004888 [(52,.dc 0x69c73)]),(73,.ds 0 [(68,.c 0 0x2000010041041000900 0x18002005011104000 0x2018006840010100100),(49,.ds 0x18b [(38,.dc 0x638f7398a6)])]),(49,.ds 0x18b [(38,.c 0 0x22040060200100 0x8000044010100888 0x108102000031300900)])]),(73,.ds 0 [(19,.s 0 0x41001005100 0x4018046805011080800 0x4118142840110005800 [(52,.c 0 0x2000010040100081100 0x42841000005808 0x2100140801001080900),(3,.ds 0x1f [(63,.c 0 0x4000042801011004108 0x2000004045001081000 0x6000142840110005008),(64,.dc 0x95a4f805f66d98e5f95719c1e)])]),(74,.ds 0x25681dfe71d3349ca61781b [(52,.ds 0x1a6 [(20,.dc 0x1c528c1f),(16,.dc 0x1c555d2441cc521067)])]),(63,.ds 0x1fe [(36,.dc 0x22765d55490c42bca623c1b),(56,.dc 0x1c565d8e4ccc52bca623c1b)]),(11,.dc 0x1c565d07314af23c5e)]),(72,.ds 0x7d927 [(19,.s 0 0x20045021001100 0x400004a840000085888 0x4100142805101004808 [(62,.c 0 0x4000062801021000908 0x1000008041001081080 0x5100142840100001808)]),(74,.ds 0x9583b [(56,.c 0 0x1000000040020001900 0x44000335088 0x1000100000001330800),(11,.c 0 0x20001021021900 0x4004008005001314000 0x4004000044100231800)]),(7,.c 0 0x104022040120221100 0x140845000115080 0x104142801101330000),(11,.dc 0x2217ddc549907314af23c5e)]),(19,.ds 0x26c3b [(49,.s 0 0x22001021005908 0x18010005011080080 0x18012040110005808 [(56,.c 0 0x10040010081900 0x4002044020005088 0x4102000021080100)]),(14,.ds 0x80476 [(11,.c 0 0x4010030001021000900 0x14c801001084000 0x4010150840100004800),(36,.dc 0x22767996555243109e1cc1b)]),(11,.dc 0x1c564c5e)]),(7,.ds 0x3b [(49,.dc 0x71507314af23c3e)]),(11,.dc 0x1c565d07314af23c5e)]
private def c8_11 : Cert := .s 0 0x100050800021000619 0x104800ec000401a0814 0x11480144400410a0a09 [(6,.ds 0x1744fc37 [(56,.s 0 0x1002440020000808 0x40010040001080041 0x41112400001100809 [(17,.c 0 0x10440020020840 0x4018002400000020008 0x4018100040021000040),(30,.c 0 0x10040061000841 0x1002400001000009 0x1102440020100040)]),(74,.c 0 0x100010400001020a09 0x10004480200a0041 0x101008040021100008),(11,.s 0 0x52800061000801 0x1000048001080041 0x104a840020120000 [(46,.dc 0x89e17799b25dd56),(64,.dc 0x819b2678ef)]),(64,.ds 0x206 [(0,.c 0 0x42800061000001 0x1008408001080041 0x100ac40020000000),(68,.c 0 0x42840060000000 0x1008448000080040 0x10100ac00021000000),(3,.dc 0x805e6)])]),(7,.s 0 0x4018042840020000404 0x11400144400001a0081 0x5158116c00001020005 [(30,.ds 0x4f8f6 [(47,.c 0 0x1000040021000481 0x1018010008041100005 0x1019010840040000080),(49,.c 0 0x1010040041000081 0x2008021100405 0x101102040020000480)]),(39,.ds 0x13e [(47,.c 0 0x1140010040020020401 0x10000048001180084 0x1150010808001020005),(49,.ds 0x91a25859a263cef2385705c06 [(64,.dc 0)])])]),(56,.ds 0x1f9799c569d8e5d9543145e [(0,.c 0 0x1008014400061080c01 0x1002040001100001 0x1009114440040080800)]),(74,.s 0 0x4018000048020100404 0x100001c440000080a08 0x5118014408001100a0c [(0,.dc 0x13b17807),(17,.c 0 0x1000014400020020e08 0x1008048000020004 0x1001014440001000a08)]),(64,.ds 0x2258198e5513b3149b17807 [(47,.ds 0x7f97e31c8d13c1f [(66,.c 0 0x40000008001000e00 0x1000040021000008 0x41000848020000400),(30,.c 0 0x100000000041000e09 0x1000048021000001 0x101000840020000208)]),(30,.c 0 0x100006400040000e19 0x1008048020000011 0x101006440021000208),(3,.dc 0x19e62d3e27c1b)]),(39,.ds 0x13b [(49,.dc 0x69d8e550c5)])]
private def c8_12 : Cert := .ds 0x20639852 [(29,c8_11),(46,.s 0 0x21040400041020c09 0x100004000103b02d1 0x31000040111110298 [(68,.c 0 0x10040040050110c90 0x1000448000088044 0x111000400011190090),(2,.ds 0x13b1ec13 [(21,.dc 0x79dc55dd56398c42bc4e0f826),(19,.c 0 0x4008040048010008814 0x440100080290 0x4008100408101008204),(56,.dc 0x83de771556398c50f826)]),(56,.ds 0x1c2 [(11,.c 0 0x4010100000011110011 0x400004000412a8841 0x40500004400501b0810),(30,.ds 0x826017fdc5558c51ec3e [(3,.dc 0x81de11f8360981b)]),(15,.ds 0x7b [(19,.dc 0x826015dce21fc570ec24)])]),(15,.ds 0x7b [(19,.ds 0x8049f [(28,.dc 0x95e0978557398c526c7f1383b)])]),(39,.ds 0x13b [(21,.dc 0x20679d77398c42bc4e0f826)])]),(53,.ds 0x959fe6a98e2987b17833 [(66,.s 0 0x1048024000001008440 0x10002000011110a8c 0x1058004040110118ac0 [(21,.ds 0x5f5572b427 [(11,.c 0 0x10002840010000810 0x1020040001000054 0x11026800001200000),(64,.c 0 0x10022040000000610 0x10000400010000d0 0x11006800001200200)]),(4,.dc 0x906117fde6655543187b0901e),(47,.c 0 0x10020800010110e80 0x100080000100804c 0x11000040111110a88)]),(19,.ds 0x26c3b [(2,.dc 0x1e76bce21f85a12816),(72,.ds 0x95e467fdb763d7f3147f1381e [(0,.c 0 0x4008042800001008c01 0x1020000001080081 0x4009062840100008000),(32,.dc 0x2417e5e66b9022785f15c1b)]),(15,.ds 0x7e [(11,.dc 0x885e76bd93554e216804),(28,.s 0 0x60040010080450 0x6040000008298 0x1000200000010806c8 [(47,.dc 0x17f),(0,.dc 0x7),(74,.dc 0x257)])])]),(7,.dc 0x2017e5e755cc40fc04),(72,.ds 0x24762d573102606c04 [(11,.dc 0x9062179db26bd5531cae2305a),(54,.ds 0x9195431ca31f82407c07 [(16,.c 0 0x100020000001010619 0x1008040000000018014 0x1108040040101000209)]),(15,.ds 0 [(3,.dc 0x24179d7c558c7294841f824)])])]),(7,.s 0 0x1048014040140020401 0x4010042840000188084 0x5158156800001028005 [(21,.ds 0xaf [(64,.c 0 0x1040040041000481 0x4048006008001200001 0x4049100848000000080),(28,.c 0 0x140040011000481 0x4048002008041000005 0x4048004848050200080),(2,.s 0 0x1010040041000080 0x1000140008001000004 0x1001144840000200080 [(49,.dc 0x62d3f)]),(39,.c 0 0x1010040041000081 0x4000042008001000401 0x4001046840000200480)]),(16,.ds 0x21c7e [(39,.c 0 0x4000052000141010401 0x1000048001000085 0x4001046840000010480),(2,.c 0 0x1040840040010080 0x1000016800100018004 0x1101114040101000080)]),(28,.ds 0x4f8e6 [(17,.c 0 0x140040011000480 0x4008002808001008004 0x4008006840010020080),(50,.ds 0x1b265d07 [(74,.dc 0x959c265557408e73107e05804),(2,.c 0 0x40140040050080080 0x21000048001008004 0x161004000141080080)])]),(39,.ds 0x13e [(50,.c 0 0x1040000041080481 0x140004008001120005 0x1410040401000a0080),(52,.dc 0x68857)])]),(66,.s 0 0x1048100048100008450 0x1001204000100021c 0x105801c808001008240 [(21,.s 0 0x1048010048010000a50 0xe840000200414 0x104810a808001000444 [(64,.dc 0x85e066397e4fc33)]),(20,.ds 0x28c1f [(11,.c 0 0x10a840100100010 0x1040014048000008850 0x104001e800001100800)]),(16,.s 0 0x2001010840100010210 0xe808000018454 0x2001100048001008444 [(11,.c 0 0x16840100010810 0x1008048000008054 0x110e800001010800),(3,.c 0 0x1048010048100008050 0x10e840000010418 0x1048108808001018440)]),(28,.s 0 0x40000048011000a10 0x604010000845c 0x40108808101008444 [(63,.c 0 0x48100000101000440 0x204001100021c 0x4800c840010000250)]),(11,.c 0 0x1010a840100000010 0x1040014048000008854 0x105001e800001000800)]),(72,.ds 0x919b24f89e [(47,.ds 0x2277f97d4ed022948e1ec5e [(16,.dc 0x2475f955414c416804)]),(16,.s 0 0x40040140010e10 0x100800200800001801d 0x1108100048101008201 [(74,.ds 0x9599b4ed021f85f13c1f [(0,.c 0 0x1008000001010c01 0x1000100008001008001 0x1001108040100010000),(63,.dc 0x905f979dc267d54218561281b)]),(51,.c 0 0x1048000040010c11 0x10000000000100821d 0x101008040101010208)]),(74,.s 0 0x4008100008101008405 0x1000008040001180201 0x5108000048000228204 [(3,.dc 0x1ff675564fca527c1b),(11,.c 0 0x10000000000012a0801 0x4000008048001108005 0x51001000401002a8000)]),(15,.dc 0x89d9d2947b),(63,.dc 0x1fe708f6)]),(19,.s 0 0x400014280001100020d 0x800c008001088051 0x400804284810000805c [(68,.c 0 0x10048010008c54 0x401804e840000080010 0x4118042808001008444),(64,.s 0 0x4018142840100000c10 0x48001080259 0x401804e800001000a09 [(15,.c 0 0x40001000e19 0x4010046040000088050 0x401014a800001008209)]),(11,.ds 0x6885a [(56,.dc 0x2577159662d572787b0d813)]),(10,.s 0 0x150040001000619 0x400800a848000088010 0x4008016800101008209 [(28,.ds 0xe7 [(15,.dc 0x1b764d553885712804)])]),(52,.c 0 0x1004010100021d 0x4008042048000088050 0x400814a80000100800d)]),(6,.s 0 0x100110040101000209 0x4018042840010218840 0x411805a800011130809 [(30,.ds 0x1c53c84e [(39,.dc 0x4ecad)]),(39,.dc 0x4ecad)]),(74,.ds 0x2567f9c24ec5e [(15,.dc 0x89d9d2987b)]),(39,.dc 0x6393b),(15,.dc 0x89d9d2987b),(63,.ds 0x1fe [(56,.ds 0x1c2 [(30,.c 0 0x18010000051110011 0x10600000120040d 0x18100040010110414)])])]
private def c8_13 : Cert := .ds 0x6c89e19052 [(46,.s 0 0x104040440000001e09 0x48000391054 0x104180400001390219 [(64,.ds 0x1373bc9b [(7,.c 0 0x40440020001481 0x401800040c000280001 0x4018180048001001080),(66,.ds 0x2161584a [(3,.dc 0x13f4ccea0dc1b)])]),(65,.ds 0x87a167f9f113c3f [(38,.ds 0x137 [(20,.ds 0xa3 [(6,.dc 0x5dd36318a5)]),(28,.ds 0xe2 [(10,.dc 0x56)])]),(28,.ds 0xe2 [(10,.c 0 0x20140400000001401 0x448010080291 0xa0080040011001290)])]),(7,.ds 0x95e217fd3f4ccea39cae2783b [(0,.dc 0x945f97c574558ab26c660f804),(2,.c 0 0x40044030091080 0x100000448000201004 0x100180404001290080)]),(28,.ds 0x4dce2 [(10,.dc 0x227875c25dd333989b0981f),(74,.dc 0x227879f726c4a07c16)]),(29,.s 0 0x40440020001c50 0x10400040c00010120d 0x104180044021000259 [(74,.ds 0 [(67,.c 0 0x100408000081e40 0x444020001008 0x80100048021080440),(19,.c 0 0x104000044020001609 0x8000448000081844 0x10c180404001080a09)]),(19,.ds 0x9b [(2,.dc 0x2217fdf16dd3312817)])]),(38,.ds 0x137 [(20,.dc 0x89577559331984f0d82406c04),(74,.dc 0x8961d708ab26c5f13c16)]),(74,.ds 0 [(67,.c 0 0x100048000091e40 0x440000201008 0x80100408001090440)])]),(53,.s 0 0x100040044011001a09 0x200400001814c4 0x1000a480400120064d [(4,.s 0 0x2204000000141c 0x18044044010390810 0x980c200001111180c [(72,.dc 0x7d98f4d8ae278861902606c13)]),(64,.dc 0x2076ddaa63c5f14833),(16,.s 0 0x20044000011e80 0x114000604000000100d 0x11c0084004001010a81 [(6,.c 0 0x4020044000001209 0x4008042840000011840 0x400c0c2804001010a09),(47,.c 0 0x20040000001a05 0x4000844000011488 0x184020800001010405),(54,.c 0 0x80020040001001a05 0x4040044000011488 0x184064000001010405)]),(74,.ds 0 [(67,.c 0 0x20040010081e40 0x1000004044000201088 0x1080024000001280440),(72,.ds 0x919aa4dcc52ac5f1484f0fc1f [(2,.dc 0xae27c13)])]),(72,.ds 0x87c52 [(62,.c 0 0x20040000001a05 0x4042840000381088 0x840e280000120000d),(49,.c 0 0x8022040000001405 0x44000381a88 0x88082000001180a85)]),(49,.ds 0x18b27c13 [(7,.c 0 0x80020040001001405 0x8002044010181080 0x88082000011300005),(62,.dc 0x8861d638c52aca726c4a0cc16)]),(62,.dc 0x8861f29c33)]),(64,.s 0 0x40044020001e88 0x1000e840000281040 0x1018a804001000a88 [(4,.s 0 0xc2040020001c10 0x204400c044000280018 0x214410a000001081c00 [(39,.dc 0x62d3e3bc9e1905a15c26)]),(68,.ds 0x895be [(39,.c 0 0x40040c2840020001c00 0x100000480010810c0 0x4114006808021000400),(73,.dc 0x9385a)]),(0,.ds 0x4f806 [(7,.c 0 0x140040001001481 0x400400200c021280001 0x4004086840020201080),(11,.dc 0x95dba6757d3185f),(73,.c 0 0x140040001001441 0x401800200c001080001 0x4018086840000201040)]),(39,.ds 0x20665d3b2bc1f [(73,.c 0 0x40000048000081e40 0x4010046840000201008 0x40500c0808001080440)]),(73,.dc 0x95dff)]),(65,.s 0 0x8146840000001c00 0x80480001810d4 0x880868000010808d0 [(0,.s 0 0x900400010018c1 0x4024046804001080401 0x402414a8400001014c0 [(39,.dc 0x1bd6553b388a3),(28,.ds 0xe2 [(55,.dc 0x6f59b)])]),(9,.ds 0x20e7e5b7688e226c5712817 [(38,.dc 0x95a0f6d99d4dcc7294560cc16),(72,.dc 0x959f6)]),(38,.s 0 0x4020000044010001810 0x1480400001814c4 0x40a0140004001000454 [(47,.dc 0x83d7e4dcc7294560cc16),(49,.dc 0x85a0f7098b278671783e09013)]),(52,.c 0 0x100400000818d0 0x402404a848000101404 0x40241428000010804d0),(66,.s 0 0x40010001c90 0x104800e000000101044 0x10481840400110000d0 [(47,.dc 0x9061183df97dd7f5513b29833),(39,.ds 0x13b [(49,.dc 0x9061183df763d5429833)])]),(72,.s 0 0x40240c2840000001800 0x108048000181484 0x40a414a808001000404 [(4,.c 0 0x8040048000081c10 0x100010a040000101004 0x1088180008001080010)]),(28,.ds 0xe2 [(10,.dc 0x839f95f15739c9b19824)])]),(7,.s 0 0x4008142040010111400 0x8000004c001081085 0x4088086808011310005 [(52,.c 0 0x8010048000001005 0x4004042840020391480 0x400c142808021210405),(29,.ds 0xea [(56,.dc 0x251919f97159663cc529c06),(72,.dc 0x95e46875b763d7f4f8c529c06)]),(72,.ds 0 [(62,.dc 0x7d8a3)])]),(72,.s 0 0x104040044000001e09 0xa840000391014 0x104180804001390219 [(67,.ds 0x95e1d7ddc26393b4dcef26c5e [(47,.dc 0x13e4d8ab27886168571281b)]),(74,.ds 0x95d3b3bca3 [(19,.dc 0x26c17)]),(39,.ds 0x6393b [(29,.ds 0xea [(11,.c 0 0x1000080040000001811 0x42808020180015 0x1000042840021001004)])]),(29,.ds 0xea [(11,.dc 0x22117c26)])]),(73,.s 0 0xd4044000281c00 0x400800284001011101c 0x4108194804011390010 [(0,.c 0 0x150044001001401 0x4008002048010191840 0x4008096804011310801),(9,.c 0 0x10048010001644 0x4008046844000391000 0x40880c2808001110444),(6,.c 0 0x190048000091840 0x4008042844010301008 0x4188142808011190040),(39,.ds 0x8753f [(47,.dc 0x1a25f856)]),(62,.dc 0x21d708e22bc5e)]),(28,.ds 0x875ba64d3e39cc51583609c16 [(47,.c 0 0x104000044010001a09 0x848000281444 0x104000804001280609),(3,.dc 0x709bd67d8f4cc520981b),(38,.s 0 0x8000a040010001a01 0x140044000281444 0x18014a000001000445 [(4,.dc 0x865c56c99f63c26)]),(21,.ds 0xab [(51,.dc 0x67833)]),(19,.ds 0x9b [(49,.c 0 0x2040010001e01 0xc000048000081054 0xc182000011080211)])]),(29,.s 0 0x1c00c0040021001001 0x16044000081a0c 0x1c011c804001180a01 [(4,.s 0 0xd4044020000818 0xa048000181414 0x18009e004001001c0c [(56,.c 0 0x4000044020080410 0x1604000010181c 0x4114004001081808)]),(6,.c 0 0x100090044001001a09 0x4004042048020081040 0x410414a804021100209),(10,.c 0 0x100014044020001609 0x400004a848000181000 0x41001d6804001000209),(39,.c 0 0x10040001001a0d 0x4004042048020181000 0x40040c680002100000d)]),(6,.c 0 0x100090044001001a09 0x4004042048000291040 0x410414a804001310209),(4,.ds 0x1bf4f826 [(56,.dc 0x875c265cc52b8a617c1b),(62,.dc 0x8861d6e997314af)]),(39,.c 0 0x10040001001a0d 0x4004042048000391400 0x40040c680000121040d),(74,.ds 0 [(67,.dc 0x8759d64cab)]),(62,.c 0 0xd4040000001a09 0x400a840000391004 0x4114800001290209)]
private def c8_14 : Cert := .ds 0x21183dc24cc9b0ec16 [(30,.ds 0x875bd65d8f5dcf6314af1fc56 [(36,.c 0 0x20001051000481 0x88006400001208005 0x88000441010000084),(68,.dc 0x885ff),(65,.ds 0x825ff [(0,.dc 0x7157d5593b3c8e6310520f804)]),(0,.c 0 0x20440050000481 0x640c001208001 0x18084c011000080)]),(49,.ds 0x63c57 [(15,.s 0 0x102001011008404 0xc00200050010a0081 0xc0022040000028405 [(55,.c 0 0x400200000010a0481 0x2040011008005 0x400800400100a0080)]),(36,.ds 0x1aa63957490e731052 [(65,.dc 0x865f763d55498e23188c15c04)]),(55,.ds 0x89dbd [(17,.dc 0x1aa5593b398c5230520f813),(32,.c 0 0xa0000001080481 0x48002008011000005 0x48080048110080080)])]),(46,.ds 0x7f97631c7e [(39,.ds 0x25788574554c62bc8c15c04 [(55,.c 0 0x80040011000081 0x44000408001080405 0x1440004401102a0480)]),(10,.s 0 0x4000140440010020401 0x200804050010a0081 0x4120080045111200000 [(15,.c 0 0x20040401010020401 0x40000004440000a8081 0x40201c0041001008400)])]),(15,.s 0 0x4000140840010008404 0x400200440000a0081 0x40c00e0800001028405 [(36,.ds 0x946258599649c5705c06 [(17,.c 0 0x20041011000480 0x1001008004 0x4040010020080),(53,.c 0 0x80020001001008405 0x4000000041011080080 0x4080004040010008005)]),(50,.dc 0x95e1e6c9ae654c62347f15c06)]),(10,.ds 0x57 [(55,.dc 0x6a9564ece6310520f804)])]
private def c8_15 : Cert := .s 0 0xc0020048011000a11 0x1ca841000000014 0x1c01e4809101220001 [(3,.s 0 0x1c0c05011000000 0x26c080400a0448 0xa004d1410a0440 [(51,.s 0 0x480010510a0400 0x45001008058 0x800880400400a8450 [(32,.c 0 0x40041110000418 0x80044001080050 0x800c8005011000008)]),(15,.s 0 0x140041011008050 0x20040204050410a0408 0x20040a4c400400a8450 [(74,.dc 0x87593),(49,.c 0 0x180045011000018 0x40022040040088450 0xc00a00050410a0448)]),(4,.ds 0x93e177dd775513e23424 [(55,.c 0 0x20400204401400a0410 0x2048010000018 0x20400a04080110a0000)]),(67,.ds 0x7f9f66397e5d933490c4 [(74,.c 0 0x100009011080440 0x2080024404001000008 0x2080120449100080440)]),(73,.c 0 0x401c00090410a0440 0x4008006805011000008 0x40480028481500a0440)]),(7,c8_14),(30,.s 0 0x40011000a51 0x200002e400041208405 0x20001a8c40040000454 [(39,.c 0 0x40051000e11 0x180002408001000045 0x180086c40010200210),(68,.ds 0x124 [(38,.ds 0x4cc7e [(49,.c 0 0x20044040000c10 0x8002040010008054 0x108002004011000800),(63,.dc 0x8999d551363183309013)]),(63,.s 0 0x2000020401051000404 0x800e001001000050 0x2008020440040000454 [(47,.dc 0x5fc33),(55,.dc 0x89df96f59e63d543143309013)])]),(36,.s 0 0x2000028440050000e14 0x20006041000208050 0x20a0028401041200444 [(0,.c 0 0x20000001011000c41 0x200002e400041208001 0x2020028441040000440)]),(38,.ds 0x4cc7e [(49,.dc 0x9261e7f98e550c50dc2405806),(65,.c 0 0x20000404041000c01 0x440010008255 0x20108844011000210)]),(67,.c 0 0x2004028440050000e10 0x20006840000208050 0x202412ac00041000400),(65,.ds 0 [(63,.ds 0x7fd9b [(10,.dc 0x7f97e5d9573c8e73145213c24)])])]),(46,.s 0 0x1c0000440010020a11 0x20040049000208454 0x1e01c0401001220401 [(32,.ds 0x21d845334189b0dc16 [(0,.c 0 0x200c0405001000c01 0x408010080041 0x20080045111000000)]),(38,.dc 0x225825fe4ccab26c7f0dc17),(19,.ds 0x896097f9c76fc9b1f816 [(10,.ds 0 [(55,.dc 0x89dbd)])])]),(38,.s 0 0x20c0028040010020a11 0x44100288454 0x21c0128000101028445 [(47,.s 0 0x8000800011008a05 0x2020020004001280401 0x2028020840100008404 [(17,.dc 0x9260923c37),(6,.ds 0x37 [(73,.dc 0x92627)])]),(54,.ds 0x1b2 [(9,.dc 0x9261d7f9b66bd9f23c7e0d816),(63,.ds 0 [(65,.c 0 0x480000100a0411 0x20000004001000055 0x200080441010a0400)])]),(49,.ds 0x18f [(6,.s 0 0x401000441000a0a00 0x8002040010208041 0x1c80020040110a0801 [(53,.dc 0x89e19845f96a955414c413c04)]),(63,.ds 0 [(65,.c 0 0x1000000100a0611 0x20002004001000015 0x200000441010a0400)])]),(63,.ds 0 [(65,.c 0 0x1080000110a0601 0x4020000004001000055 0x40200080441000a0410)])]),(6,.s 0 0x200c0841010200a00 0x20040280480000a8040 0x21241e88010012a0000 [(32,.c 0 0xc00e8009001000801 0x4008002801011080040 0x40c802a848110000001),(0,.ds 0x7 [(49,.c 0 0x1a0001001280001 0x8002008011008841 0x8082041010280800),(19,.c 0 0x2000168001011000001 0x8080809001088840 0x20080a8840000080801)]),(49,.ds 0x2266f58e [(36,.c 0 0x8002001011008a00 0x20c00200010012a0040 0x20c8022040000028000)]),(74,.ds 0 [(67,.dc 0x8760f7c5c66b99e4f9272ac9e)])]),(65,.ds 0x87e177fdc66f9b64fd261fc07 [(47,.c 0 0x40000000110a0e01 0x20000808001008005 0x240008401000a0400),(10,.ds 0x709b264d56490e63105213826 [(55,.c 0 0x80080100a0611 0x20082000001008011 0x200880481010a0400),(19,.c 0 0x88142001001008401 0x8049011080210 0x88006040110008211)]),(19,.dc 0x63d3b26c17)]),(73,.ds 0x7b [(74,.s 0 0x4008000008010028a05 0x1840010012a0001 0x4008180049101008004 [(68,.c 0 0x2000000041010080c00 0x100000048001008004 0x2100084001001080400),(67,.c 0 0x2000000041010080e00 0x80004048001208000 0x2080100009101080400),(10,.c 0 0x2000180001011000201 0x40080012a8401 0x20000800491000a0400)]),(63,.ds 0x7fdc2 [(36,.c 0 0x2000000001001080401 0x2040011000215 0x21000040411102a0210),(19,.c 0 0x81c4800001080401 0x2040011000215 0x108084840110080210),(10,.c 0 0x100040110020611 0x80c6800000220001 0x1080c0840011000210)]),(10,.ds 0x57 [(55,.c 0 0x100002000110220611 0x48000088011 0x100082040101228400),(19,.dc 0x89a19709b264d7c5553f27c4e)]),(19,.ds 0x9f [(54,.dc 0x6c84f)])]),(19,.ds 0x9f [(54,.c 0 0x4068000011080c01 0x48001008215 0x10402c040100080610),(15,.s 0 0x180841010080a10 0x2e040000008015 0x1801a8801001080005 [(10,.c 0 0x122001011000601 0x400000c041001088010 0x4000082840010008211)]),(10,.ds 0x57 [(55,.c 0 0x20040010000611 0x10000a008100080011 0x100082040111000200)])]),(10,.ds 0x57 [(55,.c 0 0x80040011000211 0x2a008001208401 0x100028048110020610),(15,.c 0 0x100120040001000611 0x46841010008010 0x180048801011020201)]),(15,.ds 0x7b [(51,.dc 0x8999d)])]
private def c8_16 : Cert := .s 0 0x1000d0044021000211 0x6c4000008081c 0x18001cc040811a0a01 [(56,.s 0 0x400210004d1 0x10000164000410a080d 0x10001144400401a08d0 [(67,.s 0 0x80002440020000410 0x140440400808d8 0x80116404041000808 [(72,.c 0 0x44060080c90 0x1000102040000004018 0x1080100004041080880),(14,.dc 0x2568657727c761781e)]),(64,.ds 0x85c73 [(62,.dc 0x7dd935d0fa3c8ee3148c1683f),(38,.ds 0x859ff63d544ccff3d8c527824 [(0,.dc 0x7e5563c8ee3109b1683b)]),(31,.c 0 0x6400020000c19 0x101000000010800d1 0x10106440081000808)]),(31,.ds 0xfe [(6,.dc 0x5d1373e8ee3145a),(4,.c 0 0x1048114400001080c00 0x400200402100001c 0x104c0144440a0080810),(38,.c 0 0x4000100000021000405 0x2404001080889 0x40000024400a0000c0c)]),(14,.ds 0x73 [(2,.dc 0x7fc76)]),(38,.ds 0x133 [(2,.dc 0x551363d8c52788e17824),(49,.dc 0x906174dcee1683f)])]),(7,.s 0 0x10080d4c010600a0000 0x80000809001104085 0x10880144480c10a0005 [(38,.c 0 0x4018042800021100405 0x10000004040410a0081 0x5018042c400c0120004),(49,.s 0 0x80002001021000405 0x10080000090411a4080 0x10880020480c00a0005 [(64,.dc 0x22685df97d9ba23857),(55,.dc 0x1ba15804),(52,.dc 0x1fe69d8b4f83f)]),(64,.ds 0x89a167e4f73109f15c06 [(47,.dc 0x8861181dfe5fd3e3d89e14804),(62,.c 0 0x100c0409020020001 0x44400c00a0081 0x1100000490c1000080)]),(74,.ds 0x89a1d7e5bd5512714806 [(19,.ds 0x9b [(14,.ds 0x95e21865fe6e9553109e15c04 [(36,.dc 0x124)])])]),(10,.ds 0x52 [(55,.dc 0x6fd744f804)])]),(30,.s 0 0x80048060000454 0x1e044000104219 0x18001400c04100064d [(47,.s 0 0x1000000040061000440 0x10400000c00100420d 0x1104000844040104249 [(11,.c 0 0x4010044060000801 0x848000104044 0x184000804021104001),(52,.ds 0x7c5a75f1554f8c728c7315816 [(67,.dc 0x1f76897f3bcc41281b)])]),(46,.ds 0x7dd77 [(38,.c 0 0x100000404041000e09 0x440020000055 0x100000044021100218),(11,.c 0 0x10000409040000805 0x440020104051 0x90080049021000054),(36,.c 0 0x104000401041004609 0x41021000054 0x104000440020104219)]),(64,.ds 0 [(11,.s 0 0x40061000851 0x1000a009001004001 0x10084049020000050 [(38,.dc 0x19d63d33)]),(62,.c 0 0x104002001041000209 0x8049021000050 0x104086040020000259),(36,.c 0 0x100002001041004609 0x4041021000050 0x10000a040020004219)]),(72,.c 0 0x104002040040004e19 0x804d020100014 0x184082005021004209),(11,.c 0 0x14044060000811 0xa049000104054 0x8008400d021000045),(36,.c 0 0x14040040000219 0xa041020104454 0x18001400102100064d)]),(36,.s 0 0x10000041021000414 0x100006440000084259 0x19000a40108112420d [(72,.ds 0x1f7 [(11,.c 0 0x1000000001021080801 0x400000a040001104015 0x50800000410800a4810),(74,.ds 0x256559243107606c13 [(19,.ds 0x1f [(2,.dc 0x17)])])]),(52,.s 0 0x100010040021000219 0xa041000004454 0x18001000108112064d [(11,.c 0 0x12001021000805 0x4000000041001084050 0x408000a0400a0124015),(19,.ds 0x9f [(2,.dc 0x895a7559243f8c41d84f09c13)])]),(11,.ds 0x5f [(0,.dc 0x19f554ff310a717804),(68,.ds 0x221 [(74,.ds 0x257 [(46,.dc 0x17455cee3145a)])])])]),(6,.ds 0x63d3b26c770cc1e [(64,.ds 0 [(66,.ds 0x8581f [(62,.dc 0x21181d9f63976554c41781e),(9,.c 0 0xc40020000240 0x4000ac0c001004000 0x4008004c0a1000040)]),(62,.ds 0x1f7 [(11,.c 0 0xca4000a1020001 0x4010000808001080841 0x401000ac40080020800)])])]),(39,.s 0 0x1140054040020020411 0x2c48000184818 0x11c0096c00001024809 [(2,.s 0 0xc0c40020004210 0x1000014c080000a0804 0x11000140400010a4a10 [(49,.c 0 0x80048021000014 0x1000012040000084a10 0x10000100080810a0a04),(31,.dc 0x5dcfe13c24)]),(9,.ds 0x7dc4f [(47,.c 0 0x4010800021000600 0x10400000080011a4000 0x10440008480a00a0400),(31,.c 0 0x4004042000021000600 0x40014408001080000 0x40440564400a0000400)]),(31,.ds 0xff [(47,.c 0 0x800021000c09 0x1010010008001080001 0x1010010840080000808),(62,.c 0 0x1000050400021080801 0x4010006008001000019 0x5010010448080080810)]),(62,.ds 0 [(64,.dc 0x1f66e997)])]),(64,.s 0 0x144040044020020411 0xe440000084a18 0x144082404001024a09 [(47,.c 0 0x80008000200a0c01 0x10000004001024209 0x18000840081080a00),(31,.ds 0xff [(9,.c 0 0x4004042000021000600 0x4000c404001080000 0x404404a4400a0000400)])]),(72,.ds 0x247 [(47,.ds 0x906217fd563107614804 [(62,.dc 0x91d7e55c9e1784f),(38,.dc 0x15431806)]),(14,.dc 0x7fdbd66cc523c761481e),(10,.c 0 0x1100040040020000619 0xa0440801a0010 0x118008a000081120209)]),(10,.ds 0x1cc52 [(55,.dc 0x19b554a323c5707804)]),(14,.ds 0x73 [(2,.c 0 0xc0c40020004210 0x801ec000000a0804 0x1080140400010a4a10)])]
private def c8_17 : Cert := .s 0 0x100050800041010e19 0xc080003b0054 0x1000104401813a0209 [(50,.s 0 0x40081004a91 0x2044040008041180401 0x2144044040140224690 [(3,.s 0 0x400080411b0400 0x4004004000001004018 0x40040000481801b4010 [(64,.dc 0x85a077c5964fc73)]),(67,.dc 0x2579260f3c887),(16,.dc 0x95e49844f221c13),(2,.ds 0x13 [(19,.dc 0x24e7c5b23f89f13c27)])]),(64,.s 0 0x40c2400001004a09 0x20000000480c10800c1 0x21040024401c0224288 [(66,.s 0 0x2040000040000004c90 0x4002c48000200058 0x2044082c00001204088 [(9,.c 0 0x2440080004400 0x10000048001000240 0x10082c00081204200),(31,.c 0 0xc00000000cd0 0x10002c08001200008 0x100000480810000d0),(32,.dc 0x1f64085f)]),(47,.ds 0x5f84a [(10,.dc 0x2265f5023c8c6230771484e)]),(4,.s 0 0x20000400400c0004810 0x1040024081002a0410 0x2104082440181224400 [(3,.c 0 0xc0008001080010 0x2004002400041024408 0x20040004481c00a0410)]),(10,.ds 0x52 [(55,.ds 0x2266f502 [(17,.c 0 0x4010000048000000200 0x2440000024488 0x4010082408001020400)])])]),(55,.s 0 0x400403b0c10 0x10400244800000425d 0x1040824000013b4209 [(7,.s 0 0x10400800080410a0001 0x104002400001304481 0x11440024481402a0400 [(16,.c 0 0x4004002400140010401 0x448000004085 0x4004082040001014480),(2,.s 0 0x80040001004080 0x1040000408041080004 0x11400004401402a4080 [(49,.dc 0x22162d3f)])]),(32,.ds 0x4085e [(65,.ds 0 [(66,.dc 0x91a167c4a7),(72,.dc 0x918a3)]),(74,.ds 0x256 [(19,.c 0 0x4004080000001004009 0x408001080c45 0x4004000440100084c08)])]),(65,.c 0 0x440000024e11 0x10400024080401a0045 0x1040080048041084250),(74,.ds 0 [(72,.ds 0x918a3 [(16,.dc 0x256905ba5553e3105606c04)]),(73,.ds 0x24e [(21,.dc 0xaf1d85712806),(16,.dc 0x95a496e9553105e15804)])])]),(7,.s 0 0x80040008041030405 0x4002c000001b4080 0x84002c48181004005 [(21,.c 0 0x104400c0004081 0x4004042c08000200405 0x4084042840081204480),(74,.ds 0x24789df169d02 [(14,.ds 0x73 [(19,.dc 0x8961d5593b3109f1d83e04c04)])]),(65,.ds 0x83d74 [(52,.c 0 0x100000410a0481 0x24042808001104005 0x240528401c00a4080)]),(52,.dc 0x7c5a762d7c27c8f1cc3f)]),(65,.s 0 0x10400104401c0020011 0x42848000000c54 0x10c0052c00001020c01 [(20,.ds 0xa3 [(9,.c 0 0x12400041100200 0x4024040808001000440 0x4024042c40000100600),(6,.dc 0x95e176898e5f955310a617804)]),(19,.ds 0x26c4e [(2,.c 0 0x4004042840180004010 0x1000010448000080a14 0x5004052c00001084a00),(14,.dc 0x1dc52)]),(9,.ds 0x3d84a [(31,.dc 0x91e177d9a26397e554fd31056),(14,.c 0 0x4020052840000004200 0x40000448040020444 0x40e0042c00041024400)]),(14,.dc 0x1dc52)]),(72,.ds 0x8861f7d98e31ca326c7605c07 [(17,.c 0 0x40000024e10 0x400404280800002000c 0x4004042840001004218),(21,.dc 0x95e1d7dd8f5fd563102604c04),(74,.ds 0x256 [(9,.dc 0x875f7558c427c8713c13)])]),(74,.ds 0 [(67,.c 0 0x4010400001004a08 0x4000000008001290440 0x4004000448100014608),(14,.ds 0x24f23077 [(21,.dc 0x257925a75d8c41d804),(19,.dc 0x1a23107615c04)]),(73,.dc 0x95d3f2ac9b23017)]),(49,.ds 0x1f6638c421c76 [(4,.dc 0x895f768954408fe314a317857),(52,.c 0 0x100000412b0c41 0x10400200800110420d 0x1040020401802b4648)]),(14,.ds 0x77 [(17,.dc 0x5fd7423027),(21,.dc 0x69d7d558c42b47609804),(19,.ds 0x9b [(2,.dc 0x2276d9a213c16)])]),(62,.ds 0 [(67,.dc 0x1f669d7631cae26c4f)])]
private def c8_18 : Cert := .s 0 0x104000400040014e19 0x1c0001001390010 0x1041c0441181004209 [(17,.s 0 0x20040405001020c08 0x44000002c2d4 0x20180045001004298 [(64,.ds 0 [(62,.c 0 0x440000028a50 0x10040401000020088 0x101c0041001008050)])]),(2,.s 0 0x4401c0004290 0x80405000298004 0x100180045001294290 [(54,.s 0 0x120040404001000800 0x400000098294 0x120000044181090290 [(21,.dc 0x177310af1d84e0f826),(14,.c 0 0x40000001010a14 0x8000400000094090 0x8040440101080004)]),(11,.dc 0x2165d95417824),(65,.c 0 0x4180005001004290 0x48000401041088004 0x4c0004441c0084290)]),(7,.s 0 0x1404401c0000401 0x20080405000390081 0x1a00800451c1210000 [(14,.s 0 0x1c0000440140000401 0x200c0041000214080 0x1e01c0401001210001 [(19,.c 0 0x201c0401100000401 0x4000000440000084081 0x41200c0041001004000)]),(15,.ds 0x7e [(30,.c 0 0x10100401040110401 0x444000008081 0x90180041001118000),(31,.c 0 0x140005001090481 0x144000400001008001 0x144000445080090080),(64,.c 0 0x1c0005001080481 0x144000400001008001 0x144080445000080080)]),(64,.c 0 0x144140401001000401 0x451c1080080 0x1440804401c0200001)]),(64,.ds 0x33 [(66,.s 0 0x10100401001000c00 0x40400020c058 0x10100041181208050 [(9,.c 0 0x4080005081004200 0x40000401001208440 0x44000444000004600),(55,.c 0 0x80040001008850 0x44000400001004408 0x44000440100208450)]),(38,.c 0 0x100140004001000619 0x8000400040288851 0x1080004441c1080a08),(15,.ds 0x7b [(19,.s 0 0x1c0001001080c01 0x104000400001008249 0x104180441080080208 [(4,.c 0 0x101c0001001008010 0x401001080c08 0x10000440080088c10)])])]),(65,.s 0 0x1c0401041000c01 0x4024000404000184011 0x40241c0045181004010 [(9,.s 0 0x44000000c200 0x20040401000180440 0xa00c004100100c440 [(30,.dc 0x176551373c8a61ec5213833),(31,.c 0 0x4040005001080600 0x48000401001008040 0x4c000444080080200),(38,.c 0 0x40044001000600 0x48000440000088040 0xc8000404001180200)]),(15,.ds 0x1ec33 [(19,.dc 0x251876097c5bd55d331fc37),(20,.dc 0x251839f1715b255d3629437)]),(6,.ds 0x33 [(20,.dc 0x251839f171db24d8a7)])]),(38,.ds 0x89e1e859b24cc7e13c1f [(20,.c 0 0x40040041008c51 0x100000404101000209 0x100100440100108250),(56,.c 0 0x4000c0090c41 0x4000000444000208019 0x4000100040001098450),(6,.c 0 0x100040004041010a09 0x88000400000298040 0x188000444181008209)]),(15,.ds 0x875f16f5543e8c521c7b15c33 [(19,.ds 0x9f [(54,.c 0 0x40000001008c51 0x4000400001080209 0x4000440080088250)]),(20,.dc 0x29c52)]),(6,.ds 0x715bd551023e8c529c8717c33 [(74,.dc 0x95e217fdc26e955491053f4c4)]),(74,.dc 0x95dc26e9243108717c57)]
private def c8_19 : Cert := .ds 0x2787b [(54,.ds 0x6dd361cc4e0f817 [(0,.c 0 0x8044000001008c01 0x4020004001084081 0xc02404018000c000),(62,.ds 0x1f6 [(11,.c 0 0x4060000001080810 0x1100004000001008004 0x1104024040180080010),(72,.dc 0x247885553f4c409813)]),(10,.s 0 0x1018060000001008400 0x4044001084290 0x101804004018000c290 [(3,.dc 0x805f91fc1e)]),(72,.ds 0 [(67,.c 0 0x1008040000001008a00 0x20004001084098 0x1008060040100088010)])]),(14,.ds 0x91e1d55d07314731483b06c04 [(2,.s 0 0x20001001004290 0x8086801001080804 0x8084840100084a90 [(74,.dc 0x2566b8731684a0ec16)]),(50,.c 0 0x100004001001000e09 0x4000020001001084090 0x4100024040100004219),(49,.dc 0x3e)]),(7,.s 0 0x80a4801001008400 0x180002005001080081 0x188086840180008001 [(2,.c 0 0x4008022001081008004 0x1000000045101080080 0x5008086840100008004),(62,.ds 0x2466f5955f556418fa [(64,.c 0 0xa0001001080081 0x4010006800001008001 0x4010080841180080080)]),(74,.dc 0x91a267fdbf1fc06)]),(62,.ds 0 [(67,.c 0 0x1000000841100008a00 0x26801000080018 0x1080020040101088010),(64,.c 0 0x100080801081000a09 0x4026801000088010 0x104020040101080219),(72,.ds 0x246 [(47,.c 0 0x4020000001080a01 0x80000100800d 0x4020840180088000),(55,.dc 0x24789dba6b9553105a09804)])]),(74,.s 0 0x80020001001008405 0x1000004005001080a08 0x1080000040180008a0d [(55,.dc 0x89dfe6f89e1ec5e04c04),(68,.dc 0x227659362787b17813)]),(10,.ds 0x52 [(31,.dc 0x22764cfd),(72,.ds 0 [(67,.dc 0x9197d55924418c427c7e09c1b)])]),(72,.ds 0 [(67,.dc 0x91d7c5553649cc627c5f1381e)])]
private def c8_20 : Cert := .ds 0x6a85e [(6,.s 0 0x1000200440c1000209 0xc0841000290840 0x1800c0805001130a09 [(32,.s 0 0x10062800000110801 0x80005001080049 0x100c2845101110808 [(67,.c 0 0x20001001080840 0x400c042805001014008 0x400c062840100090040),(14,.c 0 0xc0801001090801 0x40022000001004049 0x40020841100090040)]),(14,.ds 0x8958e31476 [(17,.dc 0x6b98b238731684a0d81b),(64,.dc 0x22681dbd)]),(15,.ds 0x7b [(19,.s 0 0xa0841080080800 0x4002040000008249 0x184082801001080a09 [(54,.c 0 0x104040004001000a09 0x20000001088041 0x104020044080080208),(38,.c 0 0x20000001080a41 0x4010002804001008009 0x4010022840080088040)]),(49,.ds 0x886066393731c861781f [(0,.dc 0x2076f98f55536498c429c04)]),(64,.c 0 0x1000c0805001000a09 0x44020801040028040 0x1440200440c1020209)]),(49,.ds 0x81d8f [(55,.ds 0x6f4a7 [(17,.dc 0x6b98b3148e1684a0d81b)]),(36,.ds 0x8952629c4f [(0,.c 0 0x10c1090841 0x4022000001300001 0x4020041000090040)])]),(64,.c 0 0x1000c0805001000a09 0x440208010402a0040 0x1440200440c1020209)]),(19,c8_19),(74,.ds 0x3e [(67,.c 0 0x1000020041100018400 0x4005000214a88 0x108000004010100ca80),(64,.ds 0x1ec73 [(62,.ds 0x819bf64d272ac4e [(0,.dc 0x2076f955498fd31004)]),(10,.ds 0x52 [(31,.dc 0x89d93555363f4c42ac04)])]),(14,.ds 0x24755cc41cc5206c04 [(2,.dc 0x6e9ae490c62105a0ec16)]),(15,.s 0 0x100024005001000609 0x1001138884 0x100004044080130a89 [(55,.dc 0x919bd550c5),(72,.ds 0x246 [(38,.c 0 0x20004001010e81 0x400000004000100800d 0x4000000044080138a80)])]),(10,.s 0 0x1000020040101000601 0x84005001210089 0x1000080045180130280 [(68,.c 0 0xa0005001010400 0x1100004000000110080 0x1100084045081000000)]),(72,.ds 0x246 [(7,.dc 0x24755d3631004),(16,.dc 0x91e275553641cc406c04),(55,.dc 0x1ba6bd56310a71684e06c04)])]),(7,.s 0 0xe0801041210401 0x9800200000110c085 0x980c2841180218004 [(17,.c 0 0x60041001000404 0x400204400002c080 0x40c4805001020084),(38,.dc 0x4cca6),(50,.ds 0x196 [(54,.ds 0x1b7 [(67,.dc 0x7e5b26bd95558c72b4841f876)]),(36,.ds 0x124 [(0,.c 0 0x10020001001110481 0x400c100c001 0x100040411c0310080)])]),(72,.ds 0 [(62,.ds 0x1f649007 [(55,.c 0 0xa0000001010081 0x1000002040141008005 0x1000080040140310080)])])]),(64,.ds 0x1ec73 [(66,.ds 0x85c1e [(9,.c 0 0x10020801001000600 0x8680500020c000 0x10084044081200200),(62,.c 0 0x10080801081008810 0x26001001200008 0x10020840100008010),(10,.c 0 0x18020801001008410 0x86005001204008 0x18084844180208010)]),(62,.s 0 0x100200000c1000211 0xc6801001208809 0x100c0841100000a18 [(17,.c 0 0xe0841000000818 0x10006040001008210 0x100c0801001020a08)]),(10,.ds 0x52 [(31,.dc 0x89d933f4ab)])]),(14,.ds 0x21f1cc5206c17 [(9,.c 0 0x60801040030404 0x6040000234200 0x800c0841001004604)]),(62,.ds 0 [(67,.c 0 0x1000060801040010818 0x6840100218210 0x1080040041101000a08),(15,.ds 0x247885bd65cc52987b [(17,.dc 0x905f76bd955f4c623c5a1281e)]),(72,.s 0 0x10000200401c1000201 0xc280100101080d 0x10000c0841100330a00 [(4,.c 0 0x600410c0110810 0x100000204010022001c 0x10000c0001101330800)])]),(15,.s 0 0x100020044041000619 0xc6841000018810 0x1800c0805081130a09 [(2,.dc 0x1953e813)]),(10,.ds 0x89e1d64cfd2aca51481b [(32,.ds 0x21963d7f55533318a721c04 [(72,.c 0 0xc0060800001010411 0x82805000110018 0xc00a0045101000009)])]),(72,.ds 0 [(67,.dc 0x21d63d3341cc52ac1b)])]
private def c8_21 : Cert := .s 0 0x1c08411c0010000 0x100010805001218249 0x1800180441c1120209 [(19,.s 0 0x1d0801001000a01 0x124000004001084049 0x1241c0845180004008 [(49,.s 0 0x124012000001004a09 0x180001001088041 0x124182041180084008 [(38,.c 0 0x44081000a09 0x98002040000088040 0x198102004101008209),(73,.ds 0x24f [(56,.c 0 0x110000001080841 0x9800200000100c009 0x98100040080088040)])]),(51,.ds 0x21d8399d550c607807 [(32,.dc 0x95e1983dba66d553103607c04),(15,.s 0 0x40c8001001080800 0x100010005001008249 0x104018044080080209 [(67,.dc 0x21d7c59d5589f1f85f0d81b)])]),(15,.s 0 0x2004010004001080a01 0x1c0801001008041 0x20041c0845080080000 [(68,.dc 0x95e076e924),(67,.c 0 0x110041000080a40 0x4000040844000008008 0x4080140801001088040),(3,.c 0 0x190001001080040 0x4010040804001008008 0x4010140841080088040)]),(74,.ds 0 [(67,.c 0 0x110041100080240 0x4008000044000004808 0x4088100001001080840),(73,.c 0 0x4090005001004a09 0x2000000041081080040 0x2104100044180004209)]),(73,.ds 0x2066e84f [(63,.c 0 0x1001d0801001000209 0x2000000805000084040 0x2100010044181004209)])]),(65,.ds 0 [(66,.c 0 0x12040180104a00 0x20080045001008040 0x2018a805081104800),(14,.s 0 0x4020052801001004a00 0x8001041020040 0x402004a840140024000 [(56,.dc 0x709a717c04),(55,.c 0 0x40140020a41 0x2000a000000024001 0x20080040141000040),(0,.dc 0x9458f5fd263c8730d804)]),(49,.s 0 0x88012000041120801 0x180001001008041 0x88182041180120000 [(9,.c 0 0x20090045041000000 0x2040000008240 0xa0082005081120200),(38,.dc 0x87dff7098f4d9023fcf629c5e)]),(63,.ds 0x20e6f9b65f954499023f4f2 [(56,.dc 0xf6)]),(11,.c 0 0x1d0801041000801 0x44101008041 0x801c8841180128040)]),(64,.ds 0x93a167d99e555053f48e [(14,.s 0 0x1000c2001001004a09 0x41141200040 0x10010a840140004209 [(17,.ds 0x93dc22345e [(47,.dc 0x5f84a)]),(66,.c 0 0x41101000a40 0x204000a001001204008 0x2040188840100004040),(73,.ds 0x24f [(32,.c 0 0xc0001001000841 0x4018002800001004009 0x4018002841100000040)])]),(49,.s 0 0x182000001000a09 0x2044000004041228041 0x20440020441c0020a08 [(68,.dc 0x2264905a),(36,.dc 0x12416806)]),(11,.ds 0x5a [(56,.dc 0x1c74d804)])]),(14,.ds 0x93876 [(32,.ds 0x1bf6dda25fd27408c417c04 [(49,.c 0 0x90001001010841 0x2000002000001004009 0x2000000041100010040),(16,.ds 0x87 [(3,.c 0 0x90041101000040 0x4008040001001014008 0x4008048840100010040)])]),(30,.ds 0x865c56f5a263cf23145a [(51,.c 0 0x100010001001010a09 0x8041040014040 0x100080040041200049)]),(49,.ds 0x21f715bd6898f3148f1684a [(3,.c 0 0x8090001001030040 0x102001001004008 0x8100040000030040)]),(11,.ds 0x5a [(56,.dc 0x87dc56888c)])]),(49,.s 0 0x80020401c0130800 0x100010044000208249 0x108192004001130a09 [(36,.c 0 0x100010001041010a09 0x88002001000338040 0x188002040181120209),(62,.ds 0 [(67,.c 0 0x10040100018a40 0x4002000040210008 0x4100040141008040)])]),(11,.ds 0x5a [(56,.c 0 0x110000041010841 0x4000000044001208001 0x4080100040080138040),(73,.ds 0 [(74,.c 0 0x100090005001010801 0x2080000001000338040 0x2180000044181120001)])]),(73,.ds 0x24e [(32,.dc 0x93e1f699554d905318a707806)])]
private def c8_22 : Cert := .s 0 0x40000401c02b0400 0x10140845000104084 0x941c08010013b0404 [(50,.ds 0x2257c596 [(0,.ds 0x83dc26c955414fd31ca314804 [(30,.c 0 0x30000001041010401 0x404000120c081 0x30100041000114080),(15,.dc 0x64d26310a61ec3e)]),(15,.ds 0x256859b6654c728c9b2347e [(67,.dc 0x945c26c997559243dcc521052),(16,.c 0 0x140001001010480 0x410c1008004 0x1000040400c0010080)]),(65,.dc 0x859fe28c57),(10,.c 0 0x1040011012b0400 0x4018040001041104080 0x40180440400c02b0000)]),(0,.s 0 0x10181d0000041000001 0x805001394081 0x10180108411c0390000 [(15,.s 0 0x1c0801041010401 0x1010010000001188081 0x10101d0841080018000 [(38,.dc 0x95a017158e5f5574ccfa29456),(49,.ds 0x18f [(52,.dc 0x68856),(72,.dc 0x1c26f58b55cf72989e1ec3e)])]),(49,.s 0 0x180005001090481 0x1018012000041300001 0x10180900451c0090080 [(14,.c 0 0x190001141090001 0x20002000001204481 0x20182041000290400)]),(10,.ds 0x52 [(55,.dc 0x6fca3)])]),(52,.ds 0x895a2 [(31,.c 0 0x10040080080080 0x20042841000218404 0x120150801001290480),(15,.dc 0x859f16998b3d8871ec520f813),(49,.s 0 0x24102001101210400 0x80100010411a4080 0x2c0120400402b0000 [(2,.s 0 0x10040140034080 0x20002001000230004 0x120100041001204080 [(19,.dc 0x886097fdf6709a7555243109f)])]),(65,.c 0 0x1100011410a0480 0x4024040801001104004 0x40240508400400a4080)]),(74,.ds 0 [(68,.ds 0x895ba [(15,.s 0 0x80001081008404 0x4004000005001190080 0x4004000044000018404 [(64,.dc 0x2064cc57)]),(72,.c 0 0x4008080001081100004 0x4000005001094480 0x400c000040000190404)]),(65,.s 0 0x1000100041101008400 0x80000050011a4080 0x10880800400801a8000 [(2,.dc 0x91df66e9554d9051ec760f813)]),(15,.c 0 0x41000050010b0480 0x4000000041001108004 0x40840800440800b8080),(72,.s 0 0x4000180001001000404 0x40000050013b4080 0x40040000441802b0404 [(67,.c 0 0x100041100290400 0x1000000044000004080 0x1080000001001290000)])]),(49,.ds 0x18e [(19,.s 0 0x98182001001008004 0x24000005001084080 0xbc00204418000c004 [(10,.c 0 0x10004110100c400 0x120002005001080080 0x1a008204008000c000)]),(15,.ds 0x871f816 [(17,.c 0 0x4100005001020480 0x20082001001008004 0x24080044000020080),(65,.c 0 0x44100044040000480 0x20082041001008004 0xe40800050c1100080),(62,.dc 0x62c7b0f813)]),(65,.ds 0x20e [(17,.c 0 0x4100004000024480 0x20082001001020004 0x24080045001004080)]),(63,.ds 0 [(68,.c 0 0x400c0014480 0x82005000110004 0x100080045081004080)])]),(65,.ds 0x216 [(15,.s 0 0x1c0801001008404 0x1000000045041080080 0x10800008400c0128404 [(66,.dc 0x9060f7dd554dca3)]),(63,.ds 0x919fe [(10,.c 0 0x10001408010400a0400 0x20080805001104080 0x10200800441c10a0000)]),(72,.ds 0x919f1 [(10,.c 0 0x10001408010400a0400 0x20080805001104080 0x10200800441c10a0000)])]),(15,.s 0 0x1000000040041008400 0x1c0805001090080 0x10801c0841080138000 [(64,.dc 0x2076f9b25f95531c8c),(2,.c 0 0x40400040410b0080 0x180801001008004 0x41808450800b0080)]),(63,.ds 0 [(68,.c 0 0x408410c0004480 0x80805000190004 0x100080044081094080)])]
private def c8_23 : Cert := .ds 0 [(67,.ds 0x21d6c99d2787b1cc52 [(21,.c 0 0x4004040005041004c10 0x1000002041001200200 0x5004108844000004210),(32,.c 0 0x4004040840100000418 0xa045000094810 0x4084040805001090808),(74,.c 0 0x1000000041001008a00 0x100005001094408 0x1080108040000098400),(62,.c 0 0x1000040041041008800 0x4002001001090218 0x1004108840000098210)]),(19,.s 0 0x104000804000004e19 0x1c8801001080010 0x1041c0045181004209 [(49,.c 0 0x104000044180004219 0x2041000088c14 0x104180005001084e09),(74,.ds 0x95a217fd243107f05c07 [(9,.dc 0x1f97ddbd5593727c7e13c13),(56,.dc 0x946477e5f17089f1ec5e04c04),(55,.c 0 0x400008004000100c801 0x400800000108040d 0x410400804010008c400)]),(2,.ds 0x6e817 [(15,.c 0 0x40c0005001080a10 0x41081008004 0x4108844080080210)]),(15,.s 0 0x1c0801001080c00 0x4000004001008211 0x4180845080080211 [(3,.c 0 0x140041001008410 0x4008805001080008 0x4088840080088010),(51,.dc 0x6e99e49056)])]),(74,.ds 0x959f66e856 [(56,.s 0 0x4004100004001004409 0x1338005 0x4004000044080334008 [(11,.c 0 0x4004000004080230801 0x4000012c005 0x400410004400121c000)]),(14,.ds 0x73 [(2,.dc 0x1bf55927230841d84a),(36,.dc 0x25755d24318841484e07806)]),(15,.ds 0x8859d2947b [(36,.c 0 0x100000001001010e09 0x1000000041000018004 0x1100008040081120209)]),(36,.c 0 0x100000000001030e09 0x1000008001000330004 0x1100000041181200209)]),(14,.ds 0x1cc52 [(2,.dc 0x1c76fdb25f15649c841d84e)]),(15,.ds 0x8859d3f4a51ec52 [(62,.ds 0x1f6 [(55,.c 0 0x1000000000040030a09 0xa040000138014 0x1000080040001008219),(36,.ds 0x49c4e [(0,.dc 0x1f767d8f555263e8c429804)])])]),(62,.ds 0x1f6 [(55,.c 0 0x80000001010a19 0x100000a040040110014 0x1000000040141220209),(36,.ds 0x49c4e [(0,.dc 0x91df155526310ae29804)])]),(10,.c 0 0x100000044141000611 0x1c2841000210018 0x1001c8805081130201)]
private def c8_24 : Cert := .ds 0 [(19,.ds 0x6e89e1ec56 [(54,.s 0 0x100050044001000e18 0x88004040000088015 0x18801000418100820d [(14,.c 0 0x40040001004e11 0x801400000108000d 0x108014040100084210)]),(14,.ds 0x73 [(2,.c 0 0x4000010041001004a10 0x8086801001080004 0x4108184840100084010),(74,.ds 0x24e875c26fd97408c517c4a [(0,.dc 0x7fdbe554c414804)]),(63,.c 0 0x100110040101000619 0x2000002041000084010 0x2100094801001080209)]),(62,.ds 0 [(67,.c 0 0x4000010801001008a10 0x4106001001080008 0x4004100840100088010),(74,.s 0 0x100090001001000a09 0x4000004001001088004 0x410000004018000820d [(56,.dc 0x709a617804)])]),(74,.s 0 0x4008100001101008404 0x100014005001080209 0x410801004008000820d [(55,.dc 0x9464e7e5be4149e1ec5a04c04),(11,.c 0 0x80010001001008805 0x2000004045081080000 0x2180100040180008005)]),(63,.ds 0x93a27715bd64d7d4cd0226c16 [(49,.dc 0x709be555363f49e1481b04c04)])]),(74,.ds 0x959f66e856 [(14,.ds 0x1c21cc5e [(2,.c 0 0x2000010040000034a00 0x180001001030004 0x2100184041101204000),(36,.c 0 0x10001100030e01 0x2000004040000224009 0x2180000041001014c00),(63,.c 0 0x100114000100030601 0x2000000040000234008 0x2180094040001004201)]),(56,.s 0 0x4008100000001110c00 0x8000400400120800d 0x4088000040080118805 [(17,.dc 0x1a723c7e17c16),(52,.ds 0x1a6 [(20,.dc 0x1ff28c1e),(16,.c 0 0x4100000081010c01 0x400801000000100800d 0x400c110040000018400)])]),(15,.ds 0x7b [(20,.c 0 0x100010044001000e09 0x2000084041000008000 0x2100090005001100209),(36,.s 0 0x2080000001001020c01 0x10001400100100820c 0x2180014040080020209 [(16,.c 0 0x14001000010e09 0x2000000041080018004 0x2180014040081000209)])]),(36,.s 0 0x2080000001001020c01 0x100014001001300208 0x2180014040180020209 [(2,.c 0 0x10001001030a00 0x2000000040080030004 0x2100004041181200000),(16,.c 0 0x10001101010e01 0x2000004040081000009 0x2180000041080010c00)]),(63,.ds 0x1fe [(10,.c 0 0x100014004100030609 0x2000000040080330000 0x2180094044081000209)])]),(14,.ds 0x1cc52 [(2,.s 0 0x10040041004a10 0x1c2801001010004 0x1001c4841100234210 [(63,.ds 0x7fd24 [(56,.dc 0x24e7e4c721024)])]),(63,.ds 0x1fe [(56,.c 0 0x100000001210411 0x8016000041024009 0x8014040040230010),(36,.c 0 0x48010001140030401 0x6041000214218 0x1c8010040001024211)])]),(62,.ds 0 [(67,.c 0 0x50801041010818 0x4106800100218210 0x4140041101000208),(15,.ds 0x7b [(20,.dc 0x2276f4a6)])]),(15,.s 0 0x100010044041000e19 0x1c6841000018010 0x1001d0805081130209 [(2,.dc 0x1953e813)]),(63,.ds 0x1fe [(56,.c 0 0x110004001010419 0x20000020400c0110014 0x20000140440c1220009),(36,.s 0 0x48014001141020401 0x200100131001c 0x48014040080330011 [(68,.dc 0x89da765ca321826),(9,.dc 0x93a117e5a265d8f3d8a31584a)]),(10,.c 0 0x100010044141000611 0x80c6840000210018 0x1080d0804081130201)]),(10,.c 0 0x100010044141000611 0x1c6841000210018 0x1001d0805081130201)]
private def c8_25 : Cert := .ds 0x1a75513713c2407c07 [(75,c8_3),(76,c8_7),(61,c8_9),(8,c8_10),(60,c8_12),(12,c8_13),(28,c8_15),(29,c8_16),(39,c8_17),(46,c8_18),(53,c8_20),(6,c8_21),(7,c8_22),(64,.s 0 0x20440080401c00a0410 0x100006044001208219 0x21441888040010a0609 [(54,.ds 0x6c9053f45a [(14,.dc 0x1952b473)]),(36,.s 0 0x20400080010410a0c00 0x4006001001204219 0x20440080401c00a4211 [(68,.c 0 0x100000410c1000810 0x200000a04000008c410 0x211000c001001080400),(15,.c 0 0x1001000a19 0x204400e0000400a8411 0x20440080410c10a0408)]),(11,.ds 0x5a [(32,.c 0 0x4004080800001004811 0x1000e004001080001 0x401400a840100004010),(14,.dc 0x895bf66d975fcc52bc9f1cc06)]),(14,.c 0 0x100100040101000619 0x204000a0400400a4010 0x21400848000412a0209)]),(65,.s 0 0x10480140401c0020011 0x14a841000104414 0x10c81d4801001020405 [(38,.s 0 0x140000041000c15 0x1000000044100088011 0x1080148040181128004 [(66,.c 0 0x20100044101000210 0x2840000008c14 0x2000a804081100c00),(47,.dc 0x1fe5f8c41f84f),(9,.c 0 0x1000040040040080600 0x20002044001008004 0x10a00080040811a0200),(49,.c 0 0x100044101000411 0x1008002040040088814 0x10880000040c11a0801),(63,.c 0 0x10001400000410a0401 0x4020008004001100015 0x50200000441c00a0010)]),(9,.ds 0xf62784a [(31,.c 0 0x1c801001080200 0x4024042001001008404 0x402404c840080080400),(15,.ds 0x7f [(36,.dc 0x67557490c42948d1ec5213c13)])]),(19,.ds 0x2785e [(0,.c 0 0x1c0801001080c01 0x100801e00000100c001 0x1008194841180088000),(15,.ds 0x7b [(51,.dc 0x6fdb2674fd31c5a14813)])]),(11,.ds 0x5a [(32,.c 0 0x10000d4001001000801 0x402400a801001104014 0x5024014840100004011),(15,.ds 0x7e [(17,.c 0 0x1d0041001000810 0x4024002840000008014 0x402414e801001020000)])]),(15,.ds 0x7e [(17,.c 0 0x1d0041001000010 0x4024002840000008414 0x402414e801001020400)])]),(72,c8_23),(73,c8_24),(74,.ds 0x1ba27856 [(67,.c 0 0x4000010041001008a00 0x4108005001094408 0x400410c040100298400),(14,.ds 0x73 [(2,.c 0 0x100190001001004a00 0xc0010012b0004 0x1001040401002b4200)]),(15,.ds 0x2276747b [(20,.dc 0x64ca5)])]),(14,.ds 0x6c89e1cc52 [(2,.ds 0x1b768817 [(9,.c 0 0x40841040014200 0x1e8010002b0004 0x940400012a4200)])]),(15,.ds 0x89e1d6c99d64cfd2949e1ec52 [(2,.ds 0 [(50,.dc 0x885c7659271784e)])]),(19,.ds 0x1ba27856 [(54,.c 0 0x4040004001080e11 0x10001c00000100000d 0x104014044180080218),(62,.c 0 0x4092800000000a19 0x10c801001080014 0x410204118100020d)]),(62,.ds 0 [(67,.c 0 0x150801001010a10 0x6840140210018 0x80148041141000000)]),(10,.c 0 0x100010044141000611 0x1c6841000210018 0x1001d8805081130201)]
private def c8_26 : Cert := .s 0 0x80010900100c1000900 0x242098031080040 0x81012c60800b0000100 [(72,.s 0 0x2420900c1005800 0x1080018021090100 0x4012820800a0015100 [(74,.c 0 0x1000080018080081800 0x1200090020015180 0x1101200008021090100),(4,.dc 0x8dde6729bd3dcea3148417824),(7,.c 0 0x4000c0010060010180 0x1202098080095000 0x4012420800c1005080)]),(46,.s 0 0x80012c04000b0001100 0x4080000910d0 0x81010800000810901d0 [(30,.c 0 0x200480050004890 0x8001080408020010140 0x8101280080031014190),(14,.c 0 0x80000c0408000090950 0x200480020004080 0x8100200088021090150),(43,.c 0 0x8000000408090011910 0x10804800200010c0 0x8101080008021010110),(11,.dc 0x17847)]),(4,.s 0 0x2400180f0010010 0x1006090000095810 0x1010020880c1005800 [(55,.c 0 0x202090030015810 0x2400000018040090010 0x2400082080041005800),(52,.dc 0x1e669d8e5793b3dc761985e)]),(74,.dc 0x939ce6fd5e388871d86611c3e),(16,.ds 0x21877 [(31,.dc 0x1ce6d98e56d3f3fc3b),(12,.dc 0x24f6e99362d3e314640fc36),(7,.ds 0x3f [(49,.dc 0x97636885e76f53e21c7311c3b)])]),(7,.s 0 0x400240018071000000 0x1002090081085080 0x84010860080c0005000 [(8,.c 0 0x10010061001180 0x242088011084000 0x100256090050005080),(52,.c 0 0x12100800c1005080 0x400042008021080000 0x84012420800a0005080)]),(12,.c 0 0x242090030001900 0x100010018001081040 0x81000d6080011000800),(14,.dc 0x3b877)]
private def c8_27 : Cert := .ds 0x93a36769ca675955d9243e866 [(38,.s 0 0x8008a40010031090150 0x20000204140c1001080 0xa4088284000c0091150 [(49,.s 0 0x88020100d1010800 0x80000200140210801d0 0x8408022000030010150 [(73,.c 0 0x8008800010090091950 0x2014040009000 0x8108000004041090150),(15,.dc 0x1aa1fc5e),(12,.dc 0x2598da257e4e23148419824)]),(43,.s 0 0x8000800b0018950 0x2400028404040011080 0x2500028480061009150 [(74,.ds 0 [(72,.ds 0x2468c5fe77cff3a842 [(11,.dc 0)])])]),(74,.ds 0x2563989b17842 [(6,.c 0 0xa000100b0018840 0x2400028414000091000 0x2500228400021009040),(15,.c 0 0x1000a00010090018800 0x2000028414000090180 0x3100228400001008100)]),(15,.ds 0x7389b1f85a [(59,.ds 0x1da [(16,.c 0 0x24008004000c0010110 0x400040000180d0 0x2500040400041008040),(54,.dc 0x926478c6256dd743e8e731442)]),(16,.c 0 0x20000684000c0010910 0x90002000040000180d0 0xb100228400081008140)]),(11,.dc 0x738ee26c5a)]),(39,c8_26),(52,.s 0 0x2400018001041001880 0xa0208300101c150 0x2500a080020400111d0 [(31,.s 0 0x4400052001021008800 0x2000830010900d0 0x4400a4a0020a0018010 [(63,.c 0 0x4008250001020010010 0xa0810800900c0 0x410801a000081000010),(73,.c 0 0x4000810003080018810 0x242083000090040 0x4100252000001008010)]),(54,.c 0 0x8008810002000091950 0x40004800002000d080 0x8508840002021098150),(60,.s 0 0x4400012002060018800 0x2080820000900d0 0x45002020800210080d0 [(59,.dc 0x1df56c3b),(63,.c 0 0x1212000060010010 0x24000080800000800d0 0x250120a000021010000)]),(29,.c 0 0x8008810003040081950 0x20a081020005080 0x8108a02082021080150),(19,.ds 0x9f [(57,.c 0 0x8008010001000009950 0x2000208001000085080 0xa10820000000100c150)])]),(49,.s 0 0x8008880012081090150 0x100201100100d880 0x84098000030000918d0 [(28,.ds 0x93ce216846 [(55,.s 0 0x2400820010051001800 0x20120010880d0 0x24000a00020400810d0 [(63,.dc 0x22763cc526c3b0cc24)]),(53,.ds 0x8c625799ae4bd24314640dc27 [(63,.ds 0x1ff [(7,.dc 0x8d6267e5aa638e63103b),(30,.dc 0xf6)]),(30,.dc 0x2598dde14b0f70d826)]),(30,.dc 0x96637895e1769464b1243dcc5)]),(29,.ds 0xea [(31,.dc 0x147490ff),(30,.ds 0xf6 [(75,.c 0 0x400802003060000800 0x13000004080 0x500002010021000000),(4,.c 0 0x1880011060000810 0x1008002012000004010 0x1109080003021000000)])]),(53,.ds 0x1aa3c846 [(55,.c 0 0x8200200001d810 0x4000200020400900d0 0x50002200004100d000)]),(73,.dc 0x231895da6fcf23146416846),(30,.dc 0x1bf3c846)]),(54,.ds 0x1b2 [(31,.ds 0x775934bcfd3b89f1ec3f0dc27 [(46,.c 0 0x8800402080008810 0x400020200900d0 0x108040400021018000),(63,.c 0 0x2c010080010010 0x24000400100200900d0 0x250004c000021000000)]),(14,.ds 0x975ff77d9b4bcee27c730dc27 [(46,.c 0 0x800402000014910 0x4000400020200900d0 0x500040400021004800)]),(59,.c 0 0x1000044410030019010 0x80018000100000901d0 0x9101804400001009100),(4,.s 0 0x1008040002030018010 0x100c412000091810 0x1109000410001009800 [(53,.dc 0x6bc5a)]),(15,.c 0 0x9000044002010018840 0x1028412000090180 0x9101024410001008140),(63,.c 0 0x1040010031010100 0x24000284100000910c0 0x250102c400001001100),(37,.ds 0x12f [(60,.c 0 0x1040012030010880 0x240002c402000080040 0x2401028410001010880)])]),(37,.ds 0x6f59e4bc27 [(60,.ds 0x95e498de25799464b0c52107f [(51,.c 0 0x4000000012071010810 0x1000090001088040 0x4401008082030090010),(50,.c 0 0x1000082030090890 0x4000024012040018010 0x4101020090041080880),(30,.c 0 0x2400020402070010010 0x10000920000188d0 0x2401020490041000880)]),(14,.ds 0x1cc37 [(19,.s 0 0x1000084402020080800 0x80000280120000041d0 0x9100024410001080950 [(74,.ds 0 [(73,.dc 0x24e)])]),(74,.ds 0x257 [(6,.c 0 0x80092020014800 0x2000028402000010040 0x2100028490001004800),(8,.c 0 0x20092020014980 0x300000c402000010000 0x3100000490001004880)])]),(15,.ds 0x27c7b [(7,.s 0 0x9000084002000018100 0x204920c0090080 0x91000244100c1008000 [(28,.c 0 0x20410041008100 0x100000082011080080 0x8100084412010008100)]),(74,.ds 0x93e468c6266bd9f6592c31484 [(40,.c 0 0x4000080010091000900 0x3000004012001088040 0x7400008002010080800)])]),(74,.ds 0x257 [(8,.ds 0x39c42 [(11,.c 0 0x1000020490030001900 0x400000c412000091000 0x5100000082011010800)])])]),(14,.ds 0x7fddf6f59e3a89f1cc420dc27 [(11,.ds 0x25d49c5f [(6,.c 0 0x4000200011020014800 0x2400028481040090040 0x64000a8410041004800),(4,.ds 0x6e99f65d773dcee3148416824 [(36,.ds 0x126 [(53,.dc 0x1af),(57,.dc 0x1cf)]),(57,.c 0 0x1000024410060090810 0x100208010000014010 0x1100284400041080800)]),(74,.ds 0x25751d24 [(19,.dc 0x95a4f8ddaf67d775189b1d85e)])]),(74,.ds 0x257 [(6,.ds 0x94631895da6fd273bc9b1d833 [(63,.ds 0xea [(36,.dc 0x124)])]),(19,.s 0 0x2000a80011000080180 0x100800c410000004000 0x3108084401001080080 [(53,.c 0 0x8200001001080100 0x4400020001001004080 0x44080a4000000080000),(29,.dc 0x919fe779bf6557449cea31c3b)]),(36,.ds 0 [(40,.dc 0x256926478c6257f9cf66d46)])]),(36,.ds 0 [(40,.c 0 0x2400a00011020000110 0xc0100400840d0 0x2500004001061080040)])]),(15,.ds 0x27c7b [(4,.ds 0x679273148417c24 [(50,.c 0 0x18200110c0090810 0x204090010018010 0x101200081011080800)]),(7,.ds 0x976566f5af5dd4726c7e [(16,.ds 0x1cf6a8f2 [(46,.c 0 0x8000a004800c0008100 0x1080401000010080 0x8101280081001018100)]),(30,.dc 0x1ec3e)]),(40,.ds 0x25993e468d626739933c8e6 [(36,.ds 0x127 [(8,.dc 0x8c6257299f498f717842)])]),(74,.ds 0x8c6256792717c46 [(72,.c 0 0x18a0001081090900 0x1100200080001008000 0x1101288001000090800)]),(11,.ds 0 [(57,.ds 0x1cf6f59e [(19,.dc 0x976478c6277999327846)])])]),(4,.s 0 0x1a280100b0011010 0x1008004490040090810 0x110982c4000c1001800 [(55,.dc 0x93a418da2177dbd5d8f6),(36,.ds 0x769263e8ee [(53,.c 0 0x2000010d1010810 0x400020081001080000 0x500224000010010010),(51,.dc 0x906367e5cf66d5f3c8ef39c5a)])]),(40,.s 0 0x2400208010061001180 0x4008804010011080840 0xe4088880000d0001880 [(60,.c 0 0x4008a00010071000800 0x11000040100010800c0 0x550880c000040000800),(36,.ds 0x126 [(51,.c 0 0x82000110e1000900 0x1100000001011080040 0x15080080100d0000800),(30,.c 0 0x8000200011031000100 0x10088000010410008c0 0x9108804010040000900)])]),(63,.ds 0x96625678ea31c84 [(31,.dc 0x91e317fd973f8c5),(72,.dc 0x959cf6e99b57cc519c42)]),(74,.s 0 0x1a800010b1010100 0x24000284810010810c0 0x25010ac400020011100 [(72,.c 0 0x1a00081080011900 0x4400028001020090080 0x44010a0080021001800),(11,.c 0 0x20012284010b0001100 0x84081000091840 0x21010ac400081010900)]),(11,.c 0 0x12000010b1010900 0x2400028481041081040 0xa4012ac400060011100)]
private def c8_28 : Cert := .s 0 0x50414031001209 0x8286180800811c0 0x83c20c181200309 [(15,.s 0 0x21060012011000111 0x14006000008ad9 0x21838214081000b88 [(75,.ds 0x25d [(51,.c 0 0x40006011090a01 0x10010001008009 0x400018016000098200),(46,.dc 0x5d12f27c871681e),(16,.dc 0x21006),(19,.ds 0x9f [(3,.dc 0x97ddf6bda64ccc51f81b)])]),(72,.ds 0x247 [(7,.c 0 0x21820012080010101 0x1000040006000088081 0x1021040210001018000),(16,.c 0 0x40006001010a19 0x1820202080018110 0x10401828204081000309),(38,.s 0 0x40014001000a19 0x828210080008110 0x10400828204081000309 [(65,.dc 0x83dda6dd9d3e8c72785e10804),(19,.s 0 0x10000020014001080310 0x1000040010001008808 0x11000848204080080a18 [(0,.dc 0x4)])]),(19,.ds 0x9f [(3,.c 0 0x1000860010081008100 0x12001080018 0x11400048002000088010)])]),(46,.ds 0x1744d92f27c871684709c1e [(7,.dc 0x4dc46)]),(16,.ds 0x84 [(0,.dc 0x1e769806)]),(19,.ds 0x9f [(3,.ds 0x1af4d81e [(8,.dc 0x77da667d333147e11c1b),(40,.dc 0x5112f)])])]),(61,.s 0 0x70410011000801 0x80200000060212901d1 0x80208386120a0210150 [(50,.s 0 0x840002031090111 0x20020210081004089 0x20824212080290110 [(73,.c 0 0x2800012080010111 0x44002010284819 0x2040210011014808),(11,.c 0 0x60002030010911 0x20004212080284011 0x20040210091014800)]),(72,.ds 0x9194407806 [(53,.c 0 0x20002080090911 0x1000040006000204099 0x1000040000001290800),(14,.ds 0x73 [(19,.c 0 0x20040012021000111 0x1000000002000084899 0x1020808210001080900)])]),(73,.c 0 0x40002010290951 0x2010016001004019 0x8002810210081290140),(3,.dc 0x5109e1cc1b),(14,.ds 0x73 [(19,.ds 0x9e [(40,.dc 0x9b1d833)])])]),(65,.ds 0x2668d9ff4bd063145a09c07 [(31,.s 0 0x20040006001000810 0x10000144000010802c1 0x102081c406080000211 [(39,.dc 0x2668da094ec4e0f804),(63,.c 0 0x10404080000291 0x20044400001080041 0x10420058004001000290)]),(50,.ds 0x99635659053109f1cc06 [(12,.c 0 0x880000a010001b11 0x20040000001081080 0x2884400a001000111)]),(38,.ds 0x9963567533318460dc06 [(72,.ds 0x99e37839f9775073104f09804 [(12,.c 0 0x800000000001b11 0x20040004001080091 0x10420848000001001800)]),(32,.dc 0x979fe7799f5dd053103609804)]),(51,.ds 0x8d59b414c627c730dc06 [(72,.c 0 0x1000002000005b11 0x20048002001080011 0x421040000101005800)]),(72,.s 0 0x100884000a000081800 0x1005381 0x1140880000a101080301 [(4,.dc 0x9060f7e5e64ed2c26c7619824)]),(52,.dc 0x99635414c627c730dc06),(14,.dc 0x27c730dc04)]),(75,.s 0 0x8008840002031090001 0x820c001004a89 0x8008800006100294a88 [(53,.c 0 0x400060000011001801 0x6001094289 0x400020002100291200),(46,.s 0 0x40400030005a88 0x800880040e000291000 0x800880020a011014a88 [(32,.dc 0x418e227c731683b06c04),(0,.dc 0xe219804)]),(52,.ds 0x1a74f873 [(12,.ds 0x67 [(9,.c 0 0x50000020211200 0x800880800a000081000 0x8008840202021210000)])]),(40,.ds 0x144 [(0,.s 0 0x40010011005881 0x800e121280001 0x8000800016120205880 [(63,.dc 0x25993e3567d33414ea2ac3f)]),(12,.ds 0x4f933314ab26c64 [(51,.dc 0x966357e59d4d8c4278671381b)])]),(12,.ds 0x67 [(9,.c 0 0x40000031001200 0x800800000e000291000 0x800880820a001010200),(38,.dc 0x6756d4ccab)])]),(60,.s 0 0x1060012031000011 0x1000014402000080ad9 0x100183c610001000a08 [(21,.ds 0xab [(7,.c 0 0x100883041a010000001 0x400044410000200080 0x140884000a011000081),(39,.dc 0x1954ecad),(63,.dc 0x26593e418d5e76bda664c4e)]),(39,.dc 0x996357853b414c42183e0d826),(16,.ds 0x8416807 [(63,.s 0 0x1008050000100010250 0x1028400000010098 0x1009068600001000040 [(50,.c 0 0x8060000001010001 0x10400000200001000299 0x10408044000100010290),(0,.dc 0x996418d59d5d16f31c860cc04)]),(32,.ds 0x107 [(3,.dc 0x235785da6d9aa64c1e),(0,.s 0 0x50000101010881 0x182c200001000041 0x401868200000010880 [(46,.dc 0x177),(37,.dc 0x785b24b905)])])]),(32,.ds 0x41c5a [(3,.s 0 0x1068410011000000 0x8804012001080058 0x409828402100080050 [(52,.c 0 0x8010002101080050 0x400040000001000008 0x408848002000080050)]),(63,.dc 0x2357fde166d6e414c40d826)]),(63,.ds 0x1ff [(9,.c 0 0x2400050410030000200 0x102c410000080040 0x2401068200021000000),(3,.dc 0x2658d5e1510c4278360981b)])]),(72,.s 0 0x60212021000111 0x800e000084a99 0x10400020214101004b88 [(59,.s 0 0x1000040010021000209 0x14001294190 0x1000800000080290319 [(32,.c 0 0x840000001090111 0x14001004089 0x400800010100090110),(12,.s 0 0x840010020211100 0x1000000014000081289 0x1000040000021210209 [(4,.dc 0x1de6c8ea2ac9e0981b)])]),(21,.ds 0x674ab [(39,.c 0 0x10080005b91 0x1000040008000200011 0x1000040010081205880),(31,.dc 0x6ddaa4ccfa31c5e1383e),(12,.dc 0x5112f1905a09c06)]),(31,.ds 0x19d4ccff [(9,.dc 0x6bd6f2104e),(16,.c 0 0x4000e001010811 0x20200081000089 0x1040002820e080010010)]),(16,.ds 0x16b21006 [(12,.dc 0x6753e4bc871905a09c1b)]),(12,.ds 0x19d4cc67 [(9,.dc 0x1af5bc4e)])]),(4,.ds 0x13b2107719c24 [(46,.ds 0x1775b9334b05f [(59,.dc 0x778fd310ab278860981b),(63,.dc 0x2355ad36310ab278860981b)]),(37,.ds 0x19b51d2c [(11,.ds 0x5a [(29,.dc 0x69d935b4fe314761985e)])]),(63,.s 0 0x2400068010030011010 0x14214000294018 0x240003c004001281000 [(31,.c 0 0x8040000021090010 0x34014001200008 0x8038210080090010),(32,.c 0 0x50010110014018 0x240002c014000090010 0x2400068200011004008)]),(11,.ds 0x5a [(29,.dc 0x69d9b65d6d4dcfe314761985e)])]),(14,.ds 0x19b1cc37 [(11,.ds 0x6b96b4bc9f21c5a [(29,.dc 0x176518c417804)]),(16,.ds 0x4b084 [(46,.c 0 0x880040a100010341 0x40400000004089 0x884020a001010140),(63,.c 0 0x8050000101010241 0x20200001004189 0x806c200000010140)]),(63,.ds 0x7fc9f [(53,.dc 0x1b76b8c42784a1083606c04),(45,.c 0 0x2000040000021004181 0x14600001080241 0x12400054400100084280)]),(37,.ds 0x51d2c [(46,.c 0 0x402100280341 0x40400020004089 0x40202021280140),(19,.ds 0x9f [(45,.c 0 0x40002020004101 0x140021000802c1 0x54200101004200),(40,.dc 0x19d5192f418c413c3606c04)])]),(19,.ds 0x9f [(45,.c 0 0x40000021004101 0x144001010802c1 0x54600100004200)])]),(16,.ds 0x12c2105a [(46,.ds 0x7fd77 [(39,.c 0 0x400001001b09 0x400080010100c1 0x40400180011888),(59,.c 0 0x400181001301 0x400040010100c9 0x840400180011040),(45,.ds 0x16b [(7,.c 0 0x400000402180001101 0x40006000010081 0x400040600101011000),(12,.c 0 0x402000001b01 0x8040006000010041 0x8040600001011840)]),(12,.c 0 0x402000001b01 0x80400060000100c9 0x8040400001011840)]),(63,.ds 0x1ff [(51,.c 0 0x10000101001301 0x8040004001010049 0x8058000180011040),(53,.c 0 0x20000081001301 0x80400040010100c9 0x8064000180011040),(45,.c 0 0x14000101001301 0x80400040010100c1 0x8054200180011040),(12,.c 0 0x14000001001301 0x80400040010100c9 0x8054000000011040)]),(12,.s 0 0x50000000011ac0 0x82c00c000001109 0x8682080010101c1 [(37,.ds 0x12f [(51,.c 0 0x50000001001809 0x2001010341 0x18002000011b08),(53,.dc 0x1b76b92c21c6617c420fc04)])])]),(63,.ds 0x1ff [(51,.dc 0x2357e4ab),(53,.dc 0x1b76a8fa39c42),(45,.ds 0x16b [(7,.c 0 0x14400121001101 0x8040004011080081 0x8054600190001000),(19,.ds 0x9f [(31,.dc 0x65cfd)])])]),(11,.ds 0x5a [(29,.c 0 0x50410021001801 0x400e001080141 0x1861a080001940),(37,.dc 0x1935d9464b106314ab19804)]),(37,.ds 0x12c [(46,.dc 0x16b4bcfd2ac9f1183f0dc1b),(40,.ds 0x24f64d463f4ab19c460fc04 [(3,.c 0 0x40012031080140 0x10181001008 0xc002180081140)]),(12,.ds 0x67 [(8,.c 0 0x68002030080100 0x14002000201088 0x38200001081180)])])]
private def c8_29 : Cert := .ds 0x1cf49027 [(46,.ds 0x1da5d8fa3c87f1d84e07806 [(16,.ds 0 [(15,.ds 0x7b [(7,.c 0 0xa00001081010181 0x400000480041008001 0x8400000601040010080),(45,.dc 0x9865d8c6165b44f)]),(45,.ds 0x16b [(7,.c 0 0x80002004001c0010101 0x400000401000004081 0x8400200201001010100)])]),(45,.ds 0x16b [(7,.s 0 0x8200401031008101 0x40000001041084080 0x80480006000c0088101 [(32,.c 0 0x200001011000181 0x40000600001084001 0x440000401110080080)]),(28,.dc 0x96617739773dc9f1f84a11826),(19,.c 0 0x8200001121008111 0x401001084a40 0x800800060008000cb11)]),(65,.ds 0 [(15,.ds 0x96616825ca3d89e1ec5e13c07 [(7,.dc 0x2175dd263dce627c420f804)]),(28,.c 0 0xa00001011000b11 0x480004810410800c0 0x10448a00400140000111)]),(28,.ds 0 [(30,.ds 0xf6 [(9,.dc 0x9663677cad1ec4a),(0,.c 0 0x400800401040000881 0x10000200480010208041 0x10400200081011000080)])])]),(73,.s 0 0x8000204001001290340 0x404880208104100c800 0xc0488040001c0290840 [(4,.s 0 0xa00011091010018 0x48010290040094810 0x48014001141280808 [(15,.dc 0x65d8b5b47b),(49,.ds 0x18b [(45,.dc 0x16d408f239cc527886)])]),(3,.s 0 0x40a14001051080000 0x800800209100100c148 0x80480140901c0088140 [(74,.ds 0x256654fa [(16,.c 0 0xa10001081010108 0x200000408100001c040 0x2400010080101004008),(19,.dc 0x14627c7e)]),(16,.dc 0x235845df56d023e8871ec1e)]),(0,.ds 0x8d5da69d47498fa38804 [(45,.c 0 0x21200114100c001 0x4008004001011090840 0xc00820220009001c801),(50,.dc 0x231654ad),(75,.ds 0x25f [(30,.dc 0x97631),(52,.dc 0x9763177502)])]),(45,.ds 0x69d6d [(28,.ds 0x19338846 [(32,.dc 0x25d8da116390639c9b10833)]),(32,.ds 0x102 [(8,.dc 0x959fe65d8e5ad0527c5e)])]),(40,.ds 0x147 [(59,.s 0 0x8000111d1000040 0x200100108c300 0x8000004010140280340 [(74,.dc 0x959051d833),(66,.c 0 0x802001091004300 0x8000004011001208040 0x8400002010110004200)]),(66,.c 0 0x202001091004b00 0x8008004011001208040 0x8408002010190004800),(28,.dc 0x19338846)]),(28,.dc 0x19538846),(52,.dc 0x25d775a740846)]),(3,.s 0 0x40a280011c0090000 0x8008006091000018158 0x8048828090041088150 [(28,.c 0 0x8008a00091011008150 0x2e001041080008 0x18408028090140088150),(29,.c 0 0x8008200091021000150 0x1040016001041084008 0x904881c0900c0080150),(52,.c 0 0x80002100011c1000008 0x880208100109c150 0x18408a08000080090158),(72,.ds 0x91873 [(51,.s 0 0x10002000811c1008000 0x1001094118 0x1400208080000098110 [(40,.c 0 0x400020001108100c110 0x40008001041080008 0x444000801014008c010)]),(53,.c 0 0x10002200810c1008000 0x2001001094118 0x11400200080100098110)]),(14,.ds 0x73 [(50,.ds 0x1fe769aa6555e414f231087 [(57,.dc 0x7fdae408f6)])])]),(50,.s 0 0xa200010e1008111 0x281001094a80 0x204000120298b91 [(65,.s 0 0x488040010c1080900 0x20008101100c290 0x10448204080150080a90 [(0,.dc 0x83df97299756d263dce20f804)]),(40,.s 0 0x8000110c1004a80 0x204001021288111 0x1040020001012000cb91 [(28,.ds 0xe2 [(30,.dc 0xf61ec4f)])]),(66,.s 0 0x200001031010310 0x82420108120c000 0x104008202001b0014010 [(7,.dc 0x3a83e),(11,.dc 0x738e216846)]),(28,.ds 0x1df6bd6f3dce226c5a1283b [(63,.dc 0x7f9ca)]),(63,.ds 0x1fe [(29,.c 0 0x200001021004311 0x8004081041080080 0x80042000c0004211),(57,.ds 0x1cf [(19,.dc 0x1ca6bd6f3fc9b1dc4a1083b)])])]),(40,.ds 0x66d461fc37 [(74,.ds 0x1da728fa1d85e1383e [(0,.c 0 0xa000100b1008801 0x10000080110012840c0 0x1400200001120288041),(72,.dc 0x959473b8ae1f87717c4f1083b)]),(59,.s 0 0x8000110c1004290 0x400002001121288040 0x1840000201012000c290 [(8,.c 0 0x11031000180 0x104080201004108c000 0x1040800001150280080),(0,.s 0 0x1000000001031280001 0x201004100c0c1 0x90008000110c02800c0 [(32,.dc 0x25990635769050f836)]),(28,.c 0 0x110110002d0 0x40802001041288000 0x4408000101400800d0)]),(0,.ds 0x25963cfa0d807 [(21,.dc 0x674ab1dc3e),(14,.c 0 0x2000011210800c1 0x800a010041004801 0x104080000110400808c0)]),(14,.ds 0x18b1cc3e [(19,.dc 0x1ca3a89f1784e)]),(49,.ds 0x62c3e [(19,.dc 0x9658f3e84e1183b0cc26)])]),(49,.ds 0x18f [(4,.ds 0x1d826 [(15,.c 0 0x20820001090010810 0x1040012001040098000 0x1060030200041080010),(30,.c 0 0x20030001060210010 0x1008802000010004810 0x1028800201031210800),(31,.c 0 0x208200010a0210010 0x1048012000000080810 0x1068010201021290800)]),(75,.ds 0x259 [(15,.s 0 0x40030001051000001 0x2001001098a80 0x8040800200010090a81 [(65,.dc 0x9663685d263dce21684a0f804)]),(66,.dc 0x97e0e77daf6396f3b8ae21873),(0,.ds 0x1d806 [(45,.c 0 0x10001141090881 0x2200031004001 0x400002001030090880),(30,.c 0 0x8032000051010801 0x20000001021204081 0x8028802001030210800)]),(14,.dc 0x769aa6996b3c89e1cc5e1383e)]),(15,.ds 0x7b [(7,.s 0 0x10408300010c1008001 0x20002001001090180 0x1060012200000018101 [(28,.dc 0x8d6116bd8e5bcf738846)]),(0,.s 0 0x10001011090841 0x200222000c1008001 0x208202010c0090040 [(72,.dc 0x2658d5da3e8f2)]),(19,.dc 0x986478c60e7758b3f49f11836)]),(0,.ds 0x1d806 [(31,.ds 0x1da698fa [(45,.c 0 0x10210900c1 0x1008012000001000801 0x10080102010800908c0)]),(45,.dc 0x5ad263c8e7278861cc3e0d804),(30,.c 0 0x20820001061210041 0x12000011004881 0x104200100010302108c0)]),(14,.ds 0x76 [(30,.dc 0x1cc36)])]),(74,.ds 0x76 [(15,.c 0 0x1000210001010018a01 0x200200810010901c0 0x1020a28200081008101),(72,.ds 0x25772842 [(11,.ds 0 [(8,.c 0 0x1000020081021080900 0x20208201001014000 0x1020200080100290800),(0,.s 0 0x1000200001121080801 0x20000280001214001 0x1020008001080290800 [(53,.dc 0x1aa)]),(57,.dc 0x839ce6bd9b5bcfa3b8ae21877)]),(0,.c 0 0x202000011a1210001 0x4000820280001084081 0x4420828201020214000)]),(0,.ds 0x6 [(45,.c 0 0x2000010310900c1 0x8010200001004801 0x80100011800908c0),(31,.dc 0x769a6674fa31884)])]),(0,.ds 0x1d806 [(45,.s 0 0x10001071010801 0x2002000810040c1 0x104002000011b0014080 [(15,.c 0 0x2000010910900c1 0x1000010000041008801 0x90000102010400908c0),(19,.c 0 0x2000011210800c1 0x1008010200011004801 0x90080100010900808c0)]),(31,.ds 0x769aa675263e89e1ec5e0f804 [(52,.dc 0x20e729a73b8ae27c8617c3f)]),(15,.c 0 0x30001041090881 0x1000a00080011008041 0x11400a08001010090880),(30,.ds 0xf2 [(28,.dc 0x965da6a99d498e617804)])]),(15,.ds 0x7b [(7,.c 0 0x40a100010d0090080 0x20020281001018100 0x460030200041080180),(19,.c 0 0x8020030001011000b50 0x1000200001001088000 0x9020a28200080008150)]),(14,.ds 0x76 [(30,.c 0 0x20210001021210b50 0x820281041004080 0x10420a28200060210150)])]
private def c8_30 : Cert := .s 0 0x4000a20238041000300 0x1004030081285888 0x144019202081c0005888 [(15,.s 0 0xa200220d1010291 0x10042b0001008101 0x10401300292010010390 [(3,.ds 0x93d4427c1e [(4,.ds 0x92427 [(16,.c 0 0x408200820c0018010 0x1204002000010018 0x413000a0001008000),(60,.ds 0x1e1 [(66,.dc 0x8de163147e0901b)])]),(16,.c 0 0x408200820c0018000 0x2001204002000010108 0x20413000a0001008100)]),(66,.dc 0x20f6bc5a),(19,.s 0 0xa00002010080a91 0x21024012080008111 0x21120230081080b80 [(73,.dc 0x959df73d4626c7e1684a)]),(11,.ds 0x5a [(53,.dc 0x986317994f4b0e73145f11824),(73,.dc 0x93e315b54d510c521006)]),(73,.dc 0x93e315b54d510c521006)]),(29,.ds 0xea [(9,.ds 0x9455f3f84f [(12,.c 0 0x40204010020001200 0x880009a000081000 0x4880422a021000000),(37,.c 0 0x40300c1080200 0x40400002b2021004000 0x4440004002020080200),(60,.c 0 0x12000b0021000200 0x48800238041080000 0x49a04080060080000)]),(4,.c 0 0x48a0000a060080010 0x1004090080005818 0x499002ba0c1085800),(0,.c 0 0x12000900a1005881 0x400800400a041080001 0x400990029a0c0005880),(43,.dc 0x15f4b81b),(66,.dc 0x2618c6167f96d4b8c51901b),(37,.c 0 0x10000300a1005988 0x4000004032041080000 0x40011002020c0005888)]),(65,.ds 0x2167f95f4b804 [(61,.c 0 0x4040a00002090004911 0x20004082040080091 0x4060004020051004800),(4,.s 0 0x48a040020d0080810 0x400000082100005010 0x448104020141081800 [(39,.ds 0x8da1764d5f4f90239c9b1dc5f [(12,.dc 0x8c60e6593b38866)])]),(28,.c 0 0x204020041001b01 0x40488000aa011080081 0x1444890400a150001800)]),(16,.ds 0x57d2e2182606c04 [(45,.s 0 0x104020000001c0010a10 0x2000204002000010111 0x12402200202101000301 [(12,.ds 0x661283e [(76,.dc 0x2658d5965acc421c5e10804)]),(7,.c 0 0x1200000081010181 0x4048000202041004001 0x4049004002140010080),(60,.c 0 0x1200000100010a11 0x4048004002040000011 0x4049000202041010800),(14,.ds 0x4b077 [(8,.c 0 0x4048200002040010900 0x2004202100014000 0x404a004000141000800)])]),(30,.ds 0x1aa3c846 [(9,.dc 0x7f9e173c4f),(57,.s 0 0x2001200000040014880 0x24008000010119 0x2001320028001004191 [(63,.dc 0x7fdaa)]),(73,.dc 0x93c5a)]),(53,.s 0 0x10402020002180010310 0x1004082000015898 0x104030000a0101005a80 [(0,.s 0 0x8024000081010801 0x3200080001005081 0x1040b204080100011800 [(37,.c 0 0x1020000081005801 0x4000000082001010081 0x4001024002180015000)]),(57,.ds 0x1cf [(11,.s 0 0x4040020020081004800 0x204020001010110 0x14440220000100014110 [(12,.dc 0x66)])])]),(66,.ds 0x1fe [(61,.c 0 0x40a04002080010910 0x2000000002000014098 0x2040004000001000800)]),(73,.ds 0x24f [(11,.ds 0x73c5a [(8,.ds 0x46 [(74,.dc 0x251)])])])]),(4,.s 0 0x48a0001a180080010 0x2400024010040201018 0x244892022a041081000 [(43,.s 0 0x92000a091000810 0x2400000082040005010 0x2400124008141201000 [(63,.c 0 0x80000801d0001010 0x2001024000000205008 0x2009120080011004010),(3,.c 0 0x82000a0d1000010 0x2000004080001005008 0x240010008a110005010)]),(14,.ds 0x1f91d85e [(39,.c 0 0x40000038041080800 0x200030001004018 0x40204008140280010),(37,.dc 0x93a315bd4c414f63107716827),(19,.c 0 0x8924010000080810 0x2200210100004018 0xa204020101080800)]),(11,.ds 0x3885a [(32,.c 0 0x40200022010000810 0x102021a001080010 0x41024230101000800),(57,.dc 0x2498c6177b9e67393f26c66)]),(28,.ds 0xe2 [(32,.dc 0x92635845e77696f5310531026)])]),(43,.ds 0x15f06c04 [(37,.ds 0x12e [(73,.ds 0 [(61,.c 0 0x20000000820c0000901 0x4000004002010204009 0x6000000080011004100),(28,.dc 0x9464f8c52c418e23146616847)]),(53,.ds 0x1aa [(9,.dc 0x944f23984e),(28,.ds 0xe6 [(30,.dc 0xf2)])]),(28,.ds 0xe2 [(8,.s 0 0x82010000980 0x4002140201008 0x100080151001880 [(61,.dc 0)])])]),(73,.ds 0x24f [(11,.ds 0x3885a [(8,.s 0 0x41001900 0x2100088011004000 0x2104008150201800 [(74,.dc 0x256)])]),(28,.ds 0xe2 [(8,.dc 0x8c5fe408f2398c519047)])]),(28,.ds 0xe2 [(8,.s 0 0xa820008011000100 0x80041001888 0xa004008150201888 [(56,.dc 0x71593578f239cc52ac641181b)])])]),(0,.ds 0x14738804 [(37,.ds 0x9865193e31799464b0f73185a [(61,.dc 0x2564bcfa31076),(14,.dc 0xf2)]),(73,.ds 0 [(61,.dc 0x24f8c5da5b5463e8f71d85e),(63,.dc 0x7f96f)])]),(66,.ds 0x38846 [(61,.c 0 0x40820010091004980 0x2000200212001200008 0x2040204002010004880),(37,.c 0 0x1100002090005a80 0x24212001200108 0x10401020210181005980),(73,.dc 0x24f73cfe1681b)]),(73,.s 0 0x2000300c1001b08 0x400880403a011280000 0x440890000a1d0001808 [(45,.ds 0x16e [(61,.dc 0x95a4f8c5955acfa3dce627c76),(14,.dc 0x25193e317f9cf6556b27873),(11,.dc 0x95a375b52c41cfa3dce631467)]),(61,.c 0 0x2000a00032091080100 0x4000000030041004808 0x6000004002040280900),(14,.dc 0x3dc76)]),(28,.ds 0xe2 [(37,.ds 0x12e [(45,.c 0 0x1000200011001b00 0x4000000002040081080 0x4001004202141000100),(53,.ds 0x1af1681e [(7,.dc 0x8dde16a9953dce62b43b),(8,.dc 0x986316a94d4b1073dce63145e)]),(8,.dc 0x26195e314bce71985e0f81e)]),(8,.ds 0x3dc46 [(74,.ds 0x251 [(61,.c 0 0x824030001080900 0x2200030011000088 0x2204200010280800)])])]),(37,.ds 0x12e [(45,.ds 0x261946315b52c418fe31466 [(61,.dc 0x958fa)]),(53,.ds 0x1aa [(9,.dc 0x2513c84e)])])]
private def c8_31 : Cert := .s 0 0x402202410180019110 0x4082801c040094018 0x4429aa428141089000 [(60,.s 0 0x2001228410030010010 0x104880201a040090058 0x304992842a041080040 [(43,.s 0 0x1000820080141008040 0x4000000002031010018 0x15400108082130018050 [(39,.dc 0x6997656d3f414f63a8e20cc1e),(46,.dc 0x1e65d95b4147b0cc1e),(52,.dc 0x7fddf688ee),(63,.ds 0x1fe [(32,.dc 0x1ff)])]),(32,.ds 0x102 [(52,.c 0 0x881002a101090050 0x2001202020001000008 0x2409a0800a000090050),(28,.c 0 0x8a0003a011080050 0x200102a430001000008 0x240902840a100080050)]),(52,.s 0 0x4400010020061008010 0x880202a001090048 0x1440890800a020098050 [(66,.c 0 0x8a0000a021010050 0x40012000001008008 0x1044891800a000018050),(57,.dc 0x235729a64ecf63a87b09c1e)]),(15,.ds 0x1da2787f [(30,.c 0 0x1000a20012050010018 0x100a410000018050 0x100130a422011000008),(37,.ds 0x12c [(40,.c 0 0x1040000012011080040 0x4000002010001008018 0x15440108002000088050)])])]),(52,.s 0 0x20002100a01c1001000 0x800080202a001094158 0x1a400b0808a080091150 [(15,.c 0 0x4000a100200c1000108 0x80000020a2001098050 0x1c400118002040090058),(61,.s 0 0x8000210022061010150 0x20400020a0001084008 0xa040a080820a0090150 [(74,.ds 0x95847 [(57,.dc 0x95e497b9ca69cea27842),(6,.dc 0x95e497b95e4bcef27887)])]),(29,.ds 0xee [(31,.ds 0xff0d826 [(19,.s 0 0x210020021080000 0x800202a001000058 0x881800a080080050 [(56,.dc 0x1c7)])]),(12,.dc 0x7fdca6995b3a81e)])]),(43,.s 0 0x10028200821c0019050 0x80006001014118 0x11402188080101009140 [(39,.s 0 0x40000004081d0011010 0x8000000480020005148 0xc000080088031010150 [(72,.c 0 0x800080e0010110 0x1000000080100015018 0x10000000881c1001000)]),(29,.s 0 0x100a080082020000150 0x400008406040005018 0x140a108480041001040 [(31,.c 0 0x1000800400081000008 0x4000000086021000050 0x15400108406020000018),(59,.c 0 0x8000800480060001150 0x14400000404000005008 0x1c400080080021000150)]),(73,.s 0 0x20000801c1009040 0xc008800006001014018 0xc00a980082000019050 [(8,.ds 0x7690539c42 [(30,.c 0 0x900082010018100 0x2400000006040014008 0x2400000080041008100)]),(28,.c 0 0x2900082110009050 0x2400000006040000018 0x2402080080141009040)]),(28,.ds 0xe2 [(53,.s 0 0x8008020080040009140 0x14000000006010001018 0x1c008080082011008150 [(32,.dc 0x2517fdae57d2c40826)]),(30,.c 0 0x8008900082010008150 0x8406040000008 0x8008088480041008150),(46,.c 0 0x8008900082010008150 0x2000406100001008 0x800a080480101009150)]),(46,.c 0 0x80088000820c0018150 0x2000406100015008 0x800a180480101009150)]),(28,.ds 0xe2 [(37,.ds 0x93e317098b5dd464b036 [(75,.ds 0x8d9c5 [(40,.dc 0x235675444bcc4)]),(8,.ds 0x47 [(30,.dc 0x7a5c55d846),(66,.dc 0x996498d6117159d5d8c7)])]),(63,.ds 0x24f [(76,.c 0 0x40220410050081040 0x8002414000001108 0x480a2020041080140),(8,.c 0 0x202030011000108 0x2000028434041081000 0x240032a400150001008),(6,.ds 0x37 [(51,.dc 0x231859fe408f639c9e19036),(73,.c 0 0x48200010140081040 0x4000002014010001008 0x4048182020051080040)])]),(8,.ds 0x47 [(30,.ds 0x8c5da6754c31046 [(61,.dc 0x93de9)]),(66,.dc 0x99635845da414c4),(73,.c 0 0x4000a02030011000108 0x200003c001089000 0x4002102000110009008)]),(73,.ds 0x37 [(74,.c 0 0x4000900034011000008 0x2200038101089040 0x4002280004100009008),(75,.dc 0x97631769ce7094c4dcc4)]),(6,.ds 0x37 [(51,.dc 0x8c54c31036)])]),(29,.s 0 0x1048a0001a060080150 0xa414080005018 0x104898a42a0c1081040 [(75,.dc 0x8ddef7759d530c4),(61,.ds 0 [(74,.dc 0x1ef775ce6e99d530fd3109f)])]),(72,.ds 0 [(76,.dc 0x2478c5ff769ce6a92f),(74,.ds 0x2567a5ae4f92f4088719047 [(15,.c 0 0x1000a20032081000108 0x80034001098000 0x1000388006000090008),(51,.c 0 0x8080032081090100 0x1002200034101005008 0x100a208002100091000)]),(37,.ds 0x12c [(40,.ds 0x84547 [(19,.dc 0x8d5ba6758b5112f31027),(51,.dc 0x1ef679073d87f)])])]),(73,.ds 0x1ff4bc37 [(75,.dc 0x25f8d6117394c408f231087),(74,.ds 0x95a317f93e4088719047 [(61,.dc 0x7bdda4b842)])]),(37,.ds 0x12c [(40,.s 0 0x40080002081000110 0x200201210000d058 0x10442108010101009040 [(30,.dc 0x1be3c846),(19,.c 0 0x2080010181009140 0x8000002012001084018 0x8002108002100089050)]),(6,.dc 0x8c58b5dd023c836)]),(63,.ds 0 [(76,.c 0 0x480204100c0081140 0x202414000015008 0x48282020041090040),(6,.dc 0x19e40837)]),(6,.ds 0x37 [(51,.c 0 0x22000301c1009040 0x80034001094008 0x402288000000099040)])]
private def c8_32 : Cert := .ds 0x1cf4cc660dc27 [(73,.s 0 0x4028020001c0000a11 0x8008000094000288151 0x840a1022b0101008340 [(12,.ds 0x95e317295e398871905e10827 [(0,.ds 0x8d56e518e23106617c36 [(49,.dc 0x25d8c5c263ce7)]),(66,.c 0 0x8008a00010010011350 0x40002014000201800 0x8048900204001010950),(6,.c 0 0x2000b0011001a40 0x4008002034001290000 0x4008b02280000011040)]),(74,.s 0 0x22000b0101008341 0x4008000024011290801 0x400a900290110018840 [(31,.c 0 0x4008100030001010a01 0x22000a4001288041 0x400aa00290080018840)]),(16,.ds 0x84 [(0,.dc 0x97a317f9ef73d8f41cc421836),(57,.ds 0x1cf [(63,.c 0 0x20402000040c0010110 0x400000000100010250 0x2440100224141000200)])]),(57,.ds 0x728e2 [(30,.c 0 0x8008000010040008951 0x2200004010200211 0x800a300230011008340),(11,.c 0 0x8000000230091000951 0x2200024001288001 0x8402300210100008150)]),(28,.ds 0xe2 [(30,.c 0 0x80080000b0011000b51 0x2000002024041208001 0xa008900294040000150)])]),(43,.ds 0x15f1fc04 [(21,.ds 0xab [(7,.c 0 0x4008204000c0001181 0x100a000484010200001 0x140a100080051001080),(74,.s 0 0x100a000480090001840 0x404001201301 0x100a908080001000341 [(53,.dc 0x1af3f44a)]),(46,.dc 0x2618c5ff77576)]),(16,.s 0 0x8200800c1010310 0x10020000041000190d0 0x11402108080101009340 [(11,.s 0 0x10020000801c0019850 0x28404000010111 0x1002128480101009141 [(75,.dc 0x8d5aa6757656d373108717c04)]),(0,.c 0 0x28204001c1009001 0x40000000840010100c1 0x14402108404100019000),(46,.ds 0x177 [(6,.c 0 0x4041c0011200 0x4008800480000009040 0x4008900004001010200)])]),(65,.s 0 0x88000800c1008951 0x1002000404101000281 0x1140a108480100008350 [(12,.c 0 0x800400011001b01 0x40200004840000010d0 0x14420108004001000311),(28,.ds 0xe2 [(30,.s 0 0x20000004051000a01 0x80080000800010081d1 0x8028908004040008110 [(46,.dc 0x177)])])]),(74,.s 0 0x1000820080091000b01 0x2000404101009081 0x1402108480110009a00 [(29,.c 0 0x800400081001b01 0x40000004840200010c0 0x4400108004021000301),(6,.ds 0x37 [(46,.c 0 0x2000080111009a41 0x8000404081000001 0xa900480180009040)])]),(46,.ds 0x176 [(59,.dc 0x9863177506)])]),(46,.ds 0x5d804 [(15,.s 0 0xa00024091010291 0x40000420041088841 0x10440100404040090a90 [(8,.c 0 0x40900404050080880 0x20200400000018100 0x60200224041090980),(45,.dc 0x261976315b49e)]),(45,.ds 0x1ca5bc5e [(74,.dc 0x2367b9cf5b5063f45a),(66,.c 0 0x80002004000b0011950 0x10402000404100001280 0x18402200200121010350),(16,.dc 0x2618c5ff5b50231424),(29,.ds 0xea [(9,.c 0 0x200404021001200 0x8000600040081040 0x80080000040c1080200)])]),(59,.ds 0x1da [(9,.c 0 0x20000024031010200 0x400000420041281040 0x84208004040e0011000),(66,.dc 0x7b8fa),(74,.dc 0x7b8fa)]),(66,.c 0 0x80202004000b0211950 0x10402100404100001280 0x18422300000121210350),(74,.ds 0 [(61,.dc 0x7b8fa)])]),(66,.ds 0 [(61,.ds 0x1ee7699d638fa [(45,.c 0 0x80002000000b0010950 0x402002004000000090 0x8402202200021010140),(53,.ds 0x6a8e6 [(11,.dc 0x25e7bdae63ce22ac460d826)])]),(15,.c 0 0x8020a20210091000150 0x2004001018a80 0x18420128214000010bd0),(49,.ds 0x839df6bd8e5bcee2b886 [(31,.ds 0xfa [(9,.c 0 0x820014081000200 0x20002210021210040 0x420002004020010200)]),(12,.ds 0 [(16,.ds 0x87 [(45,.dc 0x2375b4c521864),(53,.dc 0x1aa)]),(29,.ds 0x3a85e [(9,.dc 0x4f)]),(21,.ds 0xab [(7,.dc 0x3f)])])])]),(15,.s 0 0x8020200030011010351 0x2024041088881 0x80209082140400909d0 [(53,.ds 0x6b8fd [(72,.c 0 0x2220000c0018111 0x1000000004000090a90 0x1000202020001008b01),(16,.c 0 0x200040c0010a91 0x8000202000000008151 0x8000200024001010bc0)]),(31,.ds 0x3e84f [(72,.c 0 0xa00024081090a81 0x4020002230001008011 0x14420108214000090a90)]),(72,.ds 0x918f621c5e10827 [(40,.c 0 0x4000800010041008811 0x202004001080381 0x1440030a010000008310),(65,.dc 0x996478d60977d363dc5f0f826)])]),(74,.ds 0 [(61,.c 0 0x20a000200b1210941 0x4000020234001080081 0x4420228210020210140),(0,.ds 0x4 [(40,.ds 0x7699d51906 [(72,.dc 0x2578dddd729023a8ab1783e)]),(72,.s 0 0x40202000001a1210001 0x828204001081081 0x4420928200020211000 [(11,.dc 0x95dae6756e3f8ea2ac871985f)])]),(72,.s 0 0x4020200030021210300 0x828234081081080 0x44209282001a0211000 [(11,.ds 0x5a [(8,.c 0 0x20034021090900 0x1000200230101201000 0x1400308004100091800),(57,.dc 0x83d9d408ea2ac5e)])])]),(49,.ds 0x18f [(4,.c 0 0x208200100d0011810 0x400002014120290010 0x420122220161001000),(75,.ds 0x259 [(61,.c 0 0x802020071010801 0x20020034001080081 0x8020022210030210000),(0,.dc 0x1da51804)]),(6,.ds 0x36 [(31,.s 0 0x820034081090a00 0x2230021200041 0x10400102004020090a01 [(65,.dc 0x83c04)]),(0,.dc 0x1da51804)]),(0,.dc 0x1da51804)]),(0,.ds 0x4 [(40,.dc 0x7699d51906)])]
private def c8_33 : Cert := .s 0 0x104029004001c0001a00 0x80210804800202911c0 0x18423180220121210300 [(4,.s 0 0x8a000020f0010810 0x40200068210001d010 0x40a9804201c1009800 [(21,.ds 0x8c6167a5e77697657cfa2ac77 [(39,.ds 0x85de64fcf71d866 [(43,.dc 0x8d9e156cf631cad1cc5a)])]),(39,.ds 0x2365d95f4ed063fc9b1dc5f [(66,.dc 0x8d60f799bf414fe31c761985e)]),(19,.ds 0x9e [(31,.dc 0x8d9ff7b9df5d96d3fc9b1f85f)]),(66,.c 0 0x402800402190019810 0x21200202020014010 0x423380400121009000)]),(15,.s 0 0x8021a80400090000101 0x480000098ac1 0x8021180220081090b80 [(66,.ds 0x2173e886 [(9,.c 0 0x400200402010010200 0x21080002001018040 0x8421880600081000000),(37,.dc 0x4bc5a)]),(30,.dc 0x1cf4bcf239c5a),(37,.dc 0x4bc5a)]),(39,.s 0 0x200420091005a01 0x8021080028021090141 0x80210804001a0215900 [(30,.c 0 0x8021200400030210b01 0x4880400040c1 0x8021280028061210140),(66,.ds 0x2163f4af [(7,.dc 0x1744f9023e8e6314731903b),(12,.dc 0x174398c519042)]),(43,.ds 0x5d15e314af1683e [(32,.dc 0x1023985e)]),(7,.s 0 0x8000200028031010101 0x1000420081085081 0x8401000408180015100 [(21,.c 0 0x1200420081005101 0x28011000081 0x8001080408010205000),(55,.dc 0x6fd764ec9f21c761983f)])]),(0,.s 0 0xa004000d1001801 0x80210800800212900c1 0x184211804001e0211800 [(45,.ds 0x16b3a89f [(14,.c 0 0xc008200400120010801 0x6020400840c1 0xc0080800020410908c0),(7,.ds 0x976578d9ff7856d4bd063f49b [(55,.dc 0x2316f5745b90239cc5)]),(74,.s 0 0x4008200402130010001 0x1000600080081041 0x4009080202091011000 [(11,.ds 0x5e [(37,.dc 0x2515d96b4b05a)])]),(37,.dc 0x986314b1063145f)]),(14,.ds 0x8c5fe7b9cf4bcf22787316837 [(55,.ds 0x1ba [(59,.dc 0x986577a5de6f574408c521836),(30,.dc 0x7a4f6)])]),(37,.ds 0x2577852f [(55,.dc 0x2618c5bd4185a)]),(74,.dc 0x2367b9cf6f5063e85a)]),(14,.ds 0x73 [(19,.s 0 0xa000420001080a00 0xa000220010041c0 0x1040ab00402100080140 [(45,.ds 0x1f96e96b3a84e1083f [(11,.c 0 0x4000200400120004800 0x8000000602000080140 0xc000080002001084900)]),(55,.ds 0x1ba [(9,.dc 0x8c60f779ca6f5744b8ef31436),(29,.c 0 0x200402020004800 0x40088000020000800c0 0x4008880400001004800)]),(29,.c 0 0x200402020004b00 0xc0088000020000800c0 0xc008900420001004a00)]),(6,.dc 0x1cf6f56b4bc37),(37,.ds 0x12f [(55,.c 0 0x40000400140000a80 0x4020000682020214000 0x4060080002061210880)]),(57,.c 0 0x8020280400120210300 0x4048000400040004880 0xc068180220061210900)]),(37,.ds 0x98631715764b0fe3d8e21984a [(61,.c 0 0x80200804000b0210900 0x40400004820400800c0 0xc060080222061210100),(66,.ds 0x216 [(31,.c 0 0x20100002021210200 0x400004000010008c0 0x600006020a0210800),(32,.c 0 0x40080002010010900 0x4000004021000100c0 0x440000600111000800),(12,.c 0 0x8020080400030211b00 0x400004020000010c0 0x8060180202021210100)])]),(28,.ds 0xe2 [(30,.c 0 0x8021280020011200300 0x80004a00410008c0 0x8029980600040200900),(57,.c 0 0x8021280400100201300 0x40480004000100818c0 0xc069180220011200900)]),(57,.ds 0x1cf [(55,.c 0 0x20280400120211200 0x40480004000400818c0 0x4068080200061210800)])]
private def c8_34 : Cert := .s 0 0x1048a0001a070090010 0x40200a21010001d010 0x144a98202a141089000 [(53,.ds 0x1aa56d2c3e85e [(21,.c 0 0x12220820c0005010 0x1048000002010200810 0x10492820a0011005800),(28,.ds 0xf23989b [(57,.ds 0x236845f979dcf6b8f63885a [(15,.dc 0x8c6162787b),(32,.dc 0x237859fe785ca6bd023985e)])]),(57,.c 0 0x1220000180015010 0x1048000000040098810 0x10490a0020041085800)]),(31,.s 0 0x1048800018080018810 0x2020200012020290010 0x306830022a021008000 [(43,.s 0 0x81800a080010810 0x100a000082000218010 0x100a908088081000000 [(29,.dc 0x1da69d9b5793b3e8ee),(65,.dc 0x8d9da719a756cfa)]),(51,.dc 0x1a666caf),(49,.ds 0x18b2787b [(52,.ds 0x1a6 [(39,.dc 0x92617839a76393b3b8ae26c86)])]),(52,.ds 0x1a6 [(39,.dc 0x2494ecaf)])]),(43,.ds 0x15b [(21,.s 0 0x2001010082010005810 0x40000800a040200010 0x2401188088041005000 [(59,.dc 0x2478c5df)]),(51,.s 0 0x400008002160011010 0x100801008201001c810 0x1408098000051001800 [(65,.dc 0x7bda266d5f418e21fc5a)]),(52,.ds 0x6885a [(29,.dc 0x8d9ff7a5df4fd2f3c8ee19026)]),(11,.ds 0x5a [(29,.dc 0x1e971dba4fd2c1985e)])]),(21,.ds 0x23179dcf6898b3c8e62ac5a [(51,.ds 0x1e967c77 [(57,.c 0 0x1208010010005010 0x1048010010040200810 0x1049098020041005800)]),(14,.dc 0x24f7a477)]),(52,.ds 0x6885a [(29,.s 0 0x1210002060000810 0x4880a00a000084010 0x49b00228021080000 [(12,.dc 0x237845f97798f4ecef26c66)]),(57,.c 0 0x2021210000040015810 0x402008008100098010 0x242330022010100d000)]),(11,.ds 0x5a [(29,.c 0 0x1202010020005810 0x104000821a040080010 0x1041182022041085800),(57,.ds 0x1ce3c8e6 [(39,.dc 0x90611839e64ecf73889b1d866),(19,.c 0 0x21000210010005810 0x1002208000100088010 0x102338023010100d000),(66,.c 0 0x402000010110019810 0x21208210000014010 0x423380000101009000)])])]
private def c8_35 : Cert := .ds 0x66 [(39,.s 0 0x20212010020211b00 0x10400000980100810c1 0x1060282028031210101 [(75,.ds 0x25e [(49,.ds 0x18b [(7,.s 0 0x40010018011001001 0x2010020291080 0x440002008021210001 [(41,.dc 0x236534c5)]),(19,.dc 0x25d63d4c5193b3bcc419804)])]),(73,.ds 0 [(74,.c 0 0x210030001001b01 0x40000000a8011090041 0x4000090018010211800)])]),(73,.s 0 0x2040010012010001a01 0x8000082090000291100 0xa040180222001290101 [(59,.ds 0x925de6f437 [(74,.c 0 0x10030001001301 0x40008000a0011090041 0x4000890010010211000)]),(57,.ds 0x7fdce2ac33 [(66,.dc 0x925fe729a6398af17842)]),(63,.ds 0x1ff [(21,.dc 0x6f55f2ac37),(6,.c 0 0x92010010010201 0x2400000090000091040 0x2400102220011001201)]),(6,.ds 0x33 [(49,.dc 0x2496e98f39cab26c4f)])]),(0,.ds 0x9863173dbd63d2c31404 [(40,.s 0 0x200010030001881 0x9008802002000280041 0x90089800120010818c0 [(51,.dc 0x25d66cc42b49b)]),(75,.ds 0x2367759d6396d4bcc4 [(53,.dc 0x966356a95e39cab1783f)]),(72,.ds 0x919da709aa66d6d5785e [(63,.ds 0x2658d5c56756e3a8c4 [(55,.ds 0x1ba [(53,.dc 0x1af)])]),(55,.ds 0 [(45,.dc 0x5b85a)])]),(63,.ds 0x2658d4c4 [(55,.ds 0x1ba [(28,.dc 0x98631839ff729bd66d5f2b436)])])]),(49,.ds 0x18f [(55,.ds 0x1ba [(9,.s 0 0x20080010030011200 0x1048802012000281040 0x1068880202021090040 [(53,.c 0 0x400002002010011200 0x20002000290040 0x4000a2000001001000)]),(28,.s 0 0x20820210010001800 0x400020120002810c0 0x600a02020010800c0 [(63,.dc 0x99635845bf518c419836)]),(37,.s 0 0x1040020012020001040 0x82010000291880 0x10400802020010908c0 [(65,.c 0 0x20082002000001800 0x104000000020000800c0 0x10420002000001001000)])]),(75,.ds 0x259 [(37,.s 0 0x8020010012030011a00 0x40002010000281080 0x8060100222021090080 [(53,.dc 0x97637845af530c4278671383e)]),(66,.ds 0x25f8d98e5b4ee31464 [(53,.dc 0x976376a8e6310ad218671784e),(59,.dc 0x9763185e0e774c72b886)])]),(37,.s 0 0x20010010030211b00 0x400020120000810c0 0x601002220212901c0 [(53,.c 0 0x22020001001900 0x100000000220112902c0 0x10400002002010011a80),(72,.dc 0x91d8e26c3b)])]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.ds 0x8399d3a8e72ac4f [(74,.ds 0 [(72,.dc 0x246)])]),(28,.dc 0x20e674e72ac3f),(74,.c 0 0x20280010020211840 0x4400028010000081080 0x4420220200021210040)]),(74,.c 0 0x20210010030211b40 0x4400028010000081080 0x4420320220021210140)]),(37,.ds 0x12f [(55,.ds 0x95dba [(9,.s 0 0x4020000012030211200 0x400028090000081040 0x44200a8002021210000 [(45,.dc 0x946478c6176f96d4bce7)]),(28,.c 0 0x20020212010001840 0x40008082001080080 0x600a0290001201040)]),(74,.c 0 0x20030012020211140 0x1000008090010081a80 0x10201002a2031210b40)]),(74,.ds 0 [(72,.ds 0x9199d [(53,.c 0 0x4008000020001010b00 0x4000200a0001081080 0x44080a0000000211800)])])]
private def c8_36 : Cert := .ds 0 [(61,.s 0 0xa282100a1004100 0x10400100100110008c0 0x90408b8200090204800 [(65,.c 0 0x1040810002011000840 0x2020a000001004180 0x9060a82002080000140),(73,.s 0 0x2040090010001000800 0x8000202012001214140 0xa040a00202080210140 [(28,.c 0 0xa02010011000900 0x2040000212001200040 0xa040282002000000100)]),(16,.s 0 0x1040210002080010900 0x8282020000140c0 0x10408b8200001004800 [(75,.dc 0x25f66d8b1cc3e),(49,.dc 0x769bf6a9a762d6d1cc5f0fc36)]),(37,.ds 0x12f [(52,.c 0 0x10002021200940 0x40200a000001004080 0x84020022020a0200140),(49,.s 0 0x40020002090004980 0x9000002202000200040 0x90400802000112048c0 [(29,.c 0 0x82010021004900 0x10400000120010000c0 0x9040002202080004800),(40,.dc 0x976176e98e5112f310ad0ec33)]),(11,.dc 0x19b5acfa3b8e21cc5a11836)]),(49,.ds 0x18b [(6,.dc 0x775ba6bd8e5ace62ac5e),(7,.c 0 0x40830010091000180 0x400002210021004000 0x8440092000030200080)])]),(15,.ds 0x7b [(7,.s 0 0x400a02002090018000 0x8021020212000010180 0x84211a2210001008100 [(52,.dc 0x25985e09785a75b442)]),(57,.dc 0x97a0e799cf6e99d518e713c46),(49,.c 0 0x1040810012010010a40 0x8021022210080018100 0x90619a0202081000140),(37,.dc 0x20e7999d5192c3fcc621046)]),(73,.ds 0x7396b4ec76 [(37,.s 0 0x400012002110010a00 0x8001000212080210140 0x8401182010181000300 [(14,.dc 0x8d5ba5112f414c421c76)]),(63,.dc 0x7fde6638ab),(49,.ds 0x18e [(59,.dc 0x97631859bd63d023f4e6)])]),(14,.ds 0x19b1cc36 [(37,.ds 0x12f [(55,.ds 0x1ba [(9,.c 0 0x82002020014200 0x20020212001210040 0x42002a010001004200),(49,.ds 0x18b [(7,.dc 0x3e)])]),(49,.ds 0x18b [(7,.dc 0x8d9aa6396d418ee31484)])]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.dc 0x20e729bf6756b5193b1d833)])]),(49,.ds 0x18b [(7,.dc 0x979ba63c46)])]),(37,.ds 0x7992f [(55,.ds 0x1ba [(9,.c 0 0x82002030010200 0x20020212001210040 0x42002a010011000200),(28,.c 0 0x200a0210001000840 0x4000a002011000080 0x600202121102000c0),(49,.dc 0x839af6396f51d2c3b8c72b886)]),(49,.ds 0x62c37 [(7,.s 0 0x400012002130010000 0x8021020212080010180 0x84211222101a1000100 [(21,.c 0 0x40020012091000180 0x1000012010001200000 0x1440110002010000080)])])]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.c 0 0x20280010030210200 0x20218001010040 0x4200a8000021200000),(28,.ds 0xe6 [(53,.dc 0x99e366f507388ad)])])]),(49,.ds 0x18b [(6,.ds 0x36 [(31,.c 0 0x20012010021210a00 0x820218081000040 0x104209220000a0210000)]),(7,.ds 0x1aa3983e [(45,.dc 0x8d98e5b5063fcee388c52103b),(39,.dc 0x25d91a31859bd63d023f43b),(59,.dc 0x1da698fa)])])]
private def c8_37 : Cert := .s 0 0x9000210012010010a40 0x182a290080018100 0x9001ba8222081000140 [(7,.s 0 0x1000810002040018001 0x8021020292080090180 0x90211b0230081008101 [(28,.c 0 0x8021a20230011000101 0x20a2041088081 0x80211a0212040080180),(57,.dc 0x739bf6a9a25b544),(49,.ds 0x18e [(52,.c 0 0x10022041090081 0x8021002020081008101 0x8021900202080090180),(72,.ds 0x90636 [(0,.c 0 0x18a00020c0090081 0x20002212001008001 0x421180210001090080)])])]),(73,.s 0 0x8001010290091000b01 0xa02002001018041 0x8001b802b2080010140 [(19,.ds 0x9f [(57,.ds 0x729a717c33 [(74,.dc 0x93de76fda65b54c3e85e13847)]),(74,.dc 0x959e75bd2c3fcc526c7e11c33)]),(30,.dc 0x1de7396f56d474b0f731486),(74,.c 0 0xa10012010010b01 0x2001080090080018040 0x2001b80222081000101)]),(65,.s 0 0x8021210020090000b01 0x10008020a2040088041 0x9021b800020c1080140 [(51,.ds 0x67d4d4b033 [(72,.dc 0x8d609729be6754c4bcc417842)])]),(30,.s 0 0x8001090030041010900 0x10002020b2011008201 0x9001b88202010010301 [(53,.s 0 0x8001220002040000101 0x2082010018a41 0x8001282020011010b00 [(72,.dc 0x9963579dbf62d4c4b8c42184e)]),(6,.ds 0x33 [(49,.c 0 0x1010012010010a01 0x802202040008041 0x1980230041010040)])]),(0,.ds 0x4 [(40,.c 0 0x1000a80012091000801 0x4000002010001088040 0x15400b0a002010008001),(16,.ds 0x86 [(72,.c 0 0x18a0000081010801 0x1000202082001008001 0x1001388202000010800)]),(19,.ds 0x9e [(57,.c 0 0x1038200091000801 0x9000200000001088041 0x90013a8200080008000)])]),(19,.ds 0x9e [(57,.c 0 0x1038230091000b00 0x9000200030001088040 0x90013a8200080008100)])]
private def c8_38 : Cert := .s 0 0x8000090022001290941 0x4021020a0101004201 0x8402900202180290340 [(39,.s 0 0x12120b0091004a00 0x8000080038001290140 0x8001282080180294100 [(30,.c 0 0x1010030041010901 0x2020a8011004241 0x8001282090010214300),(0,.ds 0x4 [(40,.c 0 0x4000200010091004801 0x400002008101080041 0xc400082010100204800),(74,.dc 0x24f73dbe57cff2b49e21877)]),(74,.dc 0x938ad)]),(40,.s 0 0x8008880012081000940 0x202010011284201 0x8408b02002110004341 [(61,.dc 0x9765793a31769ce6f4f20cc06),(30,.ds 0xf2 [(55,.c 0 0x8000010051000a41 0xa02002001004001 0x8a80012040200040)]),(74,.ds 0x95833 [(8,.dc 0x1ca17c42)])]),(63,.s 0 0x20010900201c1000101 0x2020a0011284241 0x2401382080090004300 [(45,.ds 0x16b [(16,.ds 0x87 [(14,.ds 0x73 [(6,.dc 0x37)])]),(19,.dc 0xff2784a)]),(16,.ds 0x56c87 [(14,.dc 0x93e37739bd62cf72187312836)])]),(30,.ds 0x738f2 [(55,.dc 0x8c5da6f58f5ace7),(28,.c 0 0x2a02082050000a01 0x8001000202000200141 0x80033020a0011000300)]),(57,.ds 0x1ce [(28,.c 0 0x2001080020011080b01 0x2200220001200041 0x2403380000100080100),(19,.ds 0x9b [(14,.c 0 0x2210020001000a41 0x2000080220001084101 0x2402380000100080140),(74,.dc 0x24e8c5e67156b414fe27c33)]),(74,.ds 0x959ca6f56b3e8c52ac5e10833 [(14,.c 0 0x2000210000100010301 0x4000000200000214840 0x6000380020001004901),(52,.c 0 0x2110020001010a01 0x2001200220001200141 0x2003300000180010100)])]),(28,.c 0 0x402802002110000a01 0x2001000282000280141 0x24031820a0101080300),(74,.ds 0x256 [(8,.c 0 0x2000010082100010100 0x4000800002000294800 0x60009002a0001004900),(19,.c 0 0x4000810002100004a01 0x2001080002080080041 0x6001980220081004800),(6,.c 0 0x4000810002100010a01 0x2001000282080204041 0x60019800a0081014800)])]
private def c8_39 : Cert := .ds 0x18f [(55,.ds 0x1ba [(9,.s 0 0x20020210011010200 0x100880201a040094040 0x10288a020a041280040 [(29,.dc 0x775ba6396d3a8c426c7613833)]),(28,.s 0 0x880000a050080841 0x20022212001200001 0x288a0218041080040 [(32,.s 0 0x880010011080880 0x8002218001000041 0x408082000100080881 [(53,.c 0 0x8022002010000801 0x21000800c1 0x8082000111000800),(37,.c 0 0x20000212010000801 0x20021000800c1 0x20082210101000000)]),(7,.ds 0x7683e [(39,.dc 0x8de0963d464ecc42b49b),(63,.c 0 0x20020210051000001 0x400002000001080081 0x4200a2210040200000)])]),(37,.s 0 0x80002140080881 0x20002002020214041 0x200802000212908c0 [(40,.c 0 0x10000000012040004881 0x400002002120280041 0x10400082010121004080),(53,.dc 0x91daa41c86),(72,.c 0 0x20082000021210801 0x202041084081 0x10420002002160290080)]),(0,.ds 0x4 [(40,.c 0 0x10000800010041004881 0x400002008121080041 0x10400082010120204080),(14,.ds 0x1cc36 [(19,.ds 0x9e [(45,.dc 0x16b)])])]),(14,.ds 0x1cc36 [(19,.ds 0x9e [(45,.dc 0x5ac3e)])])]),(75,.ds 0x259 [(61,.s 0 0x22031290001 0x12030041004881 0x8000810212040290880 [(53,.dc 0x1aa3c8e7),(65,.dc 0x8389f)]),(37,.ds 0x16b4b89e1cc3e [(53,.dc 0x2376bd8b3dcad21804),(0,.ds 0x4 [(40,.dc 0x97e3162d464bcea27c5e)])]),(0,.ds 0x4 [(40,.c 0 0x10031004881 0x8802008041280001 0x408900018140084880),(14,.ds 0x73 [(19,.ds 0x9e [(45,.dc 0x16b)])])]),(14,.ds 0x73 [(19,.ds 0x9e [(45,.dc 0x5ac3e)])])]),(37,.ds 0x12e [(45,.ds 0x16b0f804 [(14,.dc 0x9e1cc36),(19,.c 0 0x10020021a0000101 0x1000010002010080ac1 0x1001012200091000b00)]),(53,.ds 0x6a8fa3c8e613804 [(14,.dc 0x62cae278861cc5f13c460fc36),(11,.dc 0x91de162ce72b89e2185f11836)]),(0,.ds 0x4 [(14,.dc 0x18e4bcf21d806),(40,.dc 0x91de162d464bcea27c5e0f837)]),(14,.dc 0x9e1cc36)]),(0,.ds 0x4 [(40,.c 0 0x100b1004881 0x1008802008041280041 0x114089000181c00848c0),(14,.ds 0x1cc36 [(19,.ds 0x9e [(45,.dc 0x5ac3e)])])]),(14,.ds 0x1cc36 [(19,.ds 0x9e [(45,.dc 0x5ac3e)])])]
private def c8_40 : Cert := .ds 0x4 [(40,.ds 0x769ca5193b1783e [(51,.ds 0x2477f9e166d2f3a89f1cc37 [(55,.ds 0x959ba [(28,.dc 0x8c5bd4b1073149b),(57,.c 0 0x4000200010121004801 0x400008000041280041 0x4400088010040004800)]),(74,.c 0 0x12000101a1004801 0x4000000002011280041 0x4401008012090004800)]),(37,.ds 0x9865991de64bd073dcea2ac76 [(55,.dc 0x2568c5bd2b43b),(61,.dc 0x976568c4fd3d8af27c730ec37)]),(14,.c 0 0x4008200010161000801 0x10009000080010840c1 0xd008980018040280840),(74,.ds 0x959fe3e83b [(39,.dc 0x25191e31799bd41cfd3a83e)])]),(37,.ds 0x95d2f [(55,.ds 0x1ba [(28,.ds 0x986366f56f4b0c5 [(32,.dc 0x94635825bf5b8c7)]),(14,.ds 0x76 [(30,.c 0 0x20080002021210841 0x20280041004081 0x10420028202060210040)])]),(60,.ds 0x1e1 [(72,.c 0 0x4020000002061210801 0x1028280001080081 0x14421128202120210000)]),(14,.dc 0x3c876)]),(14,.ds 0x73dba1cc37 [(19,.ds 0x9e [(45,.c 0 0x4000200200121004001 0x10080100000010808c1 0xd008090200000004800),(74,.ds 0x25791a317f9af66c36 [(57,.c 0 0x4020220000121004001 0x900080010808c1 0x44201b8000000004880)])]),(74,.ds 0x256 [(51,.c 0 0x20290000021010841 0x100a008080001004001 0x102a200080120210040)])]),(57,.ds 0x1cf [(55,.ds 0x1ba [(28,.s 0 0x10002200000111000801 0x282080410800c1 0x100022a8208140200000 [(63,.dc 0x2658d60e729be414ae),(65,.dc 0x99e367bdcf6793e41cf6)]),(74,.dc 0x25666c37)]),(74,.ds 0 [(61,.c 0 0x20210000031210801 0x44000200000010800c1 0x44202282000a0210000),(72,.c 0 0x212000000a1210801 0x4000028208001080081 0x4421320208120210000)])]),(74,.ds 0 [(61,.c 0 0x20090000031210801 0x44000200800010800c1 0x44208a82000a0210000),(72,.ds 0x9599d408fa [(11,.c 0 0x211a0000021210001 0x1000008288001080801 0x10210800801a0290800)])])]
private def c8_41 : Cert := .ds 0 [(61,.s 0 0x4400220030031000000 0xb20012941c0 0x4400828202080290140 [(65,.c 0 0x4000890020011004800 0x202000a20810801c0 0x4420a08002090004900),(52,.c 0 0x2000a2020014980 0x2010002001290040 0x28182a0081004880),(55,.ds 0x1ba3b85a [(28,.c 0 0x2a00082010000840 0x28212001080080 0x22a0290001200040),(57,.dc 0x8d5bf5ad463a8ab1d85f0fc33)]),(11,.dc 0x23573d6e3e8ef26c7616833)]),(37,.ds 0x1e64bc76 [(55,.ds 0x1ba [(28,.c 0 0x92110000a40 0x20028202001080080 0x200a0290101200040),(9,.c 0 0x40200a0212020014000 0x82001290240 0x4420028290001004200),(72,.dc 0x95a0e6bd9f5bd2e3b8ae21877)]),(72,.s 0 0x1000120002120010300 0x1000092080294880 0x10011002b0181004a80 [(65,.c 0 0x10000000a0081080b00 0x4000008022001004080 0x5400100082100080a00),(51,.c 0 0x10000b0081004b00 0x4000008032021290000 0x44010000821a0214800)])]),(57,.ds 0x1cf [(55,.s 0 0x200010130014a80 0x1000008218000290040 0x1000080000011284ac0 [(53,.dc 0x95e418ddaf2ac9b12833),(65,.c 0 0x1008200008011080240 0x88000001004880 0x1408080008100080840),(63,.c 0 0x4000200210111004200 0x800100212900c0 0x4400088200030214000)]),(14,.ds 0x76 [(39,.c 0 0x20210030021010b40 0x1000000038001084080 0x1020200008120290140),(72,.c 0 0x20200030021210b00 0x4000028230001084080 0x4420320200120214100)]),(72,.ds 0x9199b [(53,.dc 0x6a8fa1784e),(31,.c 0 0x200030081090a80 0x4020008238021200000 0x4420100000020290a80)])]),(14,.ds 0x76 [(39,.dc 0x91a312b49e1cc36),(72,.ds 0x95a367759d5b4ee27c73 [(65,.c 0 0x10000800a0001080b00 0x8808020001004080 0x1408900080100080a00),(32,.c 0 0x88a0030001090900 0x10000082b0001004080 0x1008080280100090800)])]),(72,.ds 0x246 [(53,.dc 0x6a8fa1784e),(51,.dc 0x66d5e3e84e),(31,.dc 0x25790636775c65b4fd)])]
private def c8_42 : Cert := .s 0 0x8382380d1000a00 0x80210800b00212901c0 0x184219a82081e0210100 [(68,c8_27),(54,c8_28),(36,c8_29),(50,c8_30),(3,c8_31),(38,c8_32),(46,c8_33),(4,c8_34),(12,c8_35),(66,c8_36),(15,c8_37),(73,c8_38),(49,c8_39),(0,c8_40),(74,c8_41),(37,.ds 0x12f [(55,.ds 0x1ba [(9,.ds 0x20e674ea39c4f [(21,.dc 0x2478c5bd6a99e3c8e62b476),(14,.dc 0x16b5189f1cc36)]),(28,.s 0 0x2110200800 0x200202920400800c0 0x200a0210141200000 [(51,.dc 0x1bf675444b8f6310af)]),(14,.ds 0x76 [(30,.c 0 0x20080002021210840 0x20290041004080 0x10420028212060210040)])]),(60,.ds 0x1e1 [(72,.ds 0x246 [(53,.dc 0x6a8f21784e),(51,.dc 0x2478399d4b9073dcee2b886)])]),(14,.c 0 0x8020030032061210140 0x82b0001084a80 0x18420100082120290bc0)]),(14,.ds 0x73 [(6,.ds 0x16b27836 [(51,.ds 0x1ce6755e3c8ab26c7613833 [(32,.dc 0x20e6e99f56c9f)]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.dc 0x729bf)])])]),(19,.ds 0x9e [(45,.dc 0x73dbe5ac3e),(57,.dc 0x1ce6e9af66d3b26c761383e)]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.c 0 0x20200010020210200 0x400028218040014000 0x4200a0008061200000)])])]),(57,.ds 0x1cf [(55,.ds 0x1ba [(9,.c 0 0x20280010031010200 0x28218041280040 0x4200a8008060090000),(28,.ds 0xe6 [(53,.dc 0x99e366f507388ad),(30,.dc 0x729bf6756b4ece21783e)])])])]
private def c8_43 : Cert := .s 0 0x2080260403030010000 0x120200208300001d048 0x3282120480001009040 [(19,.ds 0x12727c24 [(15,.s 0 0x1000250003010008040 0x2004022403000080408 0x3004360400001088440 [(74,.ds 0x256729a6 [(72,.dc 0x9461d7c5ce709aa4bd2731052),(6,.dc 0x925f669c7b0cc1e)]),(4,.ds 0x24 [(36,.dc 0x2499061d31026)])]),(12,.ds 0x21d719a75dc9e15836 [(73,.c 0 0x342002000001418 0x4008010002010080050 0x4088212000011001008)]),(52,.c 0 0x2340003020080440 0x4008012003000004018 0x408a110000001080450),(10,.dc 0x875c727856)]),(30,.s 0 0x200220083070010410 0x100a01240300001c008 0x120a310480031008010 [(62,.ds 0x8be1d [(56,.dc 0x8b9c23dce21f836),(6,.dc 0x8b9ee6bcf73a8e21f836)]),(6,.ds 0x36 [(28,.dc 0x24f875f97a5c26bcf73887e)])]),(52,.ds 0x1ce69c52 [(43,.s 0 0x2010080000019450 0x2080000002020014018 0x2082100082021009440 [(36,.dc 0x2579261d7fda7490ee14826)]),(6,.ds 0x24f8ba1f7b9a23bc7e19836 [(54,.dc 0x249875ff69cea)]),(4,.ds 0x24 [(36,.dc 0x93e1d73da61f826)])]),(10,.ds 0x73c52 [(28,.ds 0x256926197f9c24b8e631026 [(46,.c 0 0x2140403010009400 0x200200083000000018 0x282200480001009410),(53,.c 0 0x2242083010009400 0x200020003000000018 0x282022080001009410)]),(4,.c 0 0x200340083020018410 0x2000022403000015008 0x228022048002100d010)]),(4,.ds 0x24 [(36,.c 0 0x20020008103001c010 0x2004022401000010008 0x228422048000100c010)])]
private def c8_44 : Cert := .s 0 0x4004060003060010508 0x101a01208301001c000 0x501e1d0020051000008 [(38,.s 0 0x2240020414020081500 0x242490000009048 0x22403400a4001088040 [(16,.s 0 0x8140000001010550 0x2202084001009008 0x8a2020a0000019150 [(74,.c 0 0x1202200080000019540 0x2080020404000010008 0x32823204a0001009040),(46,.c 0 0x200240080040018550 0x2000404000011008 0x2023004a0001009150),(30,.c 0 0x1202220000040018450 0x8002084000010118 0x120a3020a0001008140),(53,.c 0 0x1202020000000019550 0x242084000010018 0x12022420a0001009040)]),(30,.ds 0x22f3d827 [(28,.c 0 0x200220490040008550 0xa002414010000008 0x20a3020a0011008150),(67,.dc 0x21d708ef)]),(74,.ds 0x91def [(28,.c 0 0x2023000b0011009040 0x2000020434001080508 0x2282220480000089540),(67,.ds 0x21d [(56,.dc 0x24f739c2579333b89f1f836)])]),(67,.ds 0x21d708ef [(28,.ds 0x1b238827 [(53,.dc 0x1ca6b98f4ccc419c570d826),(10,.c 0 0x2242090010009410 0x2200000414000080018 0x2202102480001089400)]),(4,.ds 0x26 [(73,.c 0 0x2242090000009410 0x2200000014000080018 0x2202102080001089400)])]),(28,.ds 0x1c26c8e211c27 [(53,.c 0 0x200260020011080150 0x20020a4001009408 0x202022080000089550),(10,.c 0 0x242090010009410 0x2240000414000080018 0x22401024a0001089400)]),(4,.c 0 0x242090020009410 0x2240020414000080018 0x22403224a0001089000)]),(39,.s 0 0x3240240490030001000 0x2418000095548 0x32c00801a8001090540 [(52,.s 0 0x240008020091540 0x4040012000040005008 0x40c0010028041090540 [(43,.dc 0x6895e4fcf23b88715c26),(69,.dc 0x22e6dda263cf23bc8715c26),(4,.dc 0x2163d88419c24)]),(64,.s 0 0x240040008040080450 0x2001202080020004118 0x22412800a8021080140 [(12,.dc 0x85df7729741905711826),(62,.c 0 0x200240480020080150 0x4010002408040000008 0x42100800a8041080150),(46,.ds 0x174 [(4,.ds 0x26 [(66,.dc 0x211818ea)])])]),(30,.s 0 0x200410060010550 0x1200002418010004008 0x1280280128031010150 [(43,.c 0 0x1000000400060010518 0x88010014050 0x1080080480051004008)]),(74,.ds 0 [(60,.dc 0x95e4927836)]),(4,.c 0 0x1042410020015418 0x1200200098010090010 0x12812825a0011005008)]),(40,.s 0 0x2200013020009540 0x404c042003040004008 0x404e1c0010041009440 [(67,.ds 0x91a2e6c9444bce227c24 [(36,.ds 0x90629875fe518c415c26 [(74,.dc 0x25193e478bdf97c456)]),(74,.ds 0 [(10,.ds 0x1ce39c52 [(19,.s 0 0x3000200012031080000 0x200001000100d408 0x3082000002000089400 [(56,.dc 0x1c2)])]),(19,.dc 0x25691df67bd2e1ec640dc1e)]),(10,.ds 0x73852 [(28,.ds 0x8bdfe7bdcf4b8f23987f19026 [(19,.c 0 0x2240012010009410 0x2000002002000080018 0x2002100010001089400)])])]),(19,.ds 0x91df17bdc76c9273889f11824 [(12,.c 0 0x8240012030081150 0x4004002010000001408 0x400c182002001080550),(63,.ds 0x241715b763d44498e727842 [(60,.dc 0x2467f9b238857)]),(74,.ds 0x9464e799c551d242787f15c37 [(72,.dc 0x2567854627c7e15842)])]),(28,.ds 0xe2 [(8,.ds 0x46 [(61,.dc 0x25693e167a5444b8e631042),(12,.dc 0x1b24bc64)]),(4,.ds 0x24 [(36,.dc 0x2117f8c415c26)])]),(4,.ds 0x246739b25112f14824 [(36,.dc 0x241845473c8ee31026)]),(72,.ds 0 [(60,.dc 0x95a117f9e773db263cf23bc52)])]),(44,.s 0 0xa240103030018000 0x4044022003040014408 0x404e120100041008400 [(12,.s 0 0x120402000091550 0x242400030001008 0x242102031090150 [(72,.ds 0x1fe [(74,.dc 0x2468b9f97192f21c42),(62,.dc 0x1f7729c76c9af62cea)]),(73,.dc 0x24f8bdb262d2c3886715824),(69,.c 0 0x140002030010550 0x200022402000001018 0x200020500021011540)]),(60,.ds 0x9589f0dc24 [(46,.ds 0x177 [(6,.ds 0x95e165d1674b8f63bc9e1fc36 [(16,.c 0 0x140402040010008 0x201200002000018040 0x201200500041000008)])]),(72,.s 0 0x1048120002040090410 0x242002020018018 0x1048242100061088000 [(74,.c 0 0x1000220002020010408 0x201000100000098000 0x1201300002001080008)])]),(6,.s 0 0x200360003030090040 0xa00240300001c008 0x20a122500001088040 [(30,.c 0 0x200300003030018040 0x2004022403040014008 0x2204220500061008040),(74,.ds 0 [(73,.dc 0x24f7e5ee739c227c7e)])]),(19,.ds 0x5dc9f [(74,.dc 0x95a4f7e5e958ce61ec761081e),(8,.dc 0x24f7e5e9739c2639653b846),(4,.dc 0x93df97a426)]),(46,.ds 0x959e95dc26 [(8,.dc 0x7fdb658ce61ec761081e)]),(8,.ds 0x42 [(54,.dc 0x24f8b9f97a5651dc46),(28,.s 0 0x202220001011000100 0x2000002003041000008 0x2202200102050000000 [(56,.dc 0x95e498a5ff7ddc2638e21f846),(15,.dc 0x85dca6bd2c388c51f846)])]),(4,.dc 0x24f7a426)]),(66,.ds 0x7c5e65d866 [(6,.ds 0x18e1d833 [(57,.ds 0x1ca [(53,.dc 0x859fe785cf21c7e1cc640d81b)])]),(4,.ds 0x24 [(36,.c 0 0x8210001030018010 0x2044022401000014408 0x204c030400001008410),(57,.ds 0x1ce [(46,.dc 0x1f973c87)])]),(57,.dc 0x91a167f9e173da621c7e1901b)]),(67,c8_43),(12,.ds 0x2416397426c640cc27 [(57,.s 0 0x1010220400030001500 0x400000091058 0x1010380020011090050 [(52,.dc 0x2577fdca69c9e2185611836),(73,.c 0 0x200000010091150 0x2004000000000001408 0x2004180020001090550)]),(16,.dc 0x95df76dda663d7619824),(37,.dc 0x2576dda663d7619824)]),(46,.ds 0x95de95d827 [(54,.ds 0x1b21d833 [(8,.c 0 0x200040400031008100 0x4000002001094008 0x204000402000098100),(19,.c 0 0x40002030008450 0x5000402000084018 0x5000400001088440)]),(19,.ds 0x9b1d833 [(15,.s 0 0x200003010008540 0x5000403000080008 0x5180420001088540 [(4,.dc 0x2067c5e115c26)]),(57,.dc 0x7c5ee729744989e1cc560d81b)]),(57,.ds 0x1ca [(6,.dc 0x3dce21d833),(10,.dc 0x95a067f9773dce21f8570981b)]),(6,.dc 0x3dce21d833)]),(19,.s 0 0x260003030080540 0x101a01200300000c008 0x101a1b0020001088540 [(4,.ds 0x24 [(36,.c 0 0x8210001031008010 0x2004022001001084408 0x200c030000000088410)]),(74,.ds 0 [(60,.c 0 0x1000220002031000408 0x4018010000001088040 0x5018310022010008008),(73,.ds 0x24e [(6,.c 0 0x2210021011008040 0x2004000023001084008 0x2006380002000088040)])])]),(57,.s 0 0x101a030001030010500 0x20000100001c058 0x101a390020011008050 [(74,.dc 0x95e077fdce69ce71f836),(30,.dc 0xf23bc47)]),(6,.ds 0x33 [(14,.c 0 0x202030083040010040 0x2000042003020014008 0x22021c00a0021000040),(49,.dc 0x8b9f1688f23b87e0d81b)]),(4,.ds 0x24 [(36,.c 0 0x200010081030018010 0x2004022001040014408 0x2204020080061008410)])]
private def c8_45 : Cert := .s 0 0x2001c0411040001c02 0x20249203001d010 0x200380323031010012 [(19,.ds 0x9e [(62,.ds 0x919ba [(67,.c 0 0x4240011030001012 0x1000002401000089802 0x1004100610001080810),(73,.dc 0x895c563d665192426c7e0980c),(1,.c 0 0x240311030001012 0x1000002401000089002 0x1000180730001080010)]),(63,.ds 0x939c2 [(68,.c 0 0x8240011030001012 0x2000002401000085402 0x2008080510001080410),(72,.dc 0x875bd63d6e5192426c760980c),(1,.c 0 0x240311030001012 0x2000002401000085002 0x2000180730001080010)]),(72,.ds 0 [(67,.dc 0x247729c53a89f1985e15824),(1,.c 0 0x240003020081012 0x231100000d002 0x180332001080010)]),(73,.ds 0 [(68,.dc 0x24f729bd3889f1985e15824),(1,.c 0 0x240003010081012 0x231100000d002 0x180332001080010)]),(1,.c 0 0x240710030001012 0x240300008d002 0x180333001080010)]),(62,.s 0 0x3000240410070011012 0x200182091000018010 0x3200180721041001002 [(67,.ds 0x2498745e [(45,.dc 0x906297dd6f49027)]),(11,.ds 0x5e [(73,.dc 0x24989566)])]),(63,.ds 0 [(68,.ds 0x93a25 [(44,.c 0 0x240401070011402 0x8002101000014010 0x108000500041001412)]),(72,.dc 0x919ca6f56f3dcea2106715c24),(73,.c 0 0x2000240010050011412 0x200182091000014010 0x2200180321041001402)]),(72,.ds 0 [(67,.dc 0x8a61f71546490860980c)]),(73,.ds 0 [(68,.dc 0x8a6276f546490860980c)])]
private def c8_46 : Cert := .s 0 0x20041d002003302 0x101a0104900100030c0 0x101a01000d012000002 [(14,.s 0 0x230003002010302 0x204004008b0000140c0 0x2040070080002004082 [(40,.c 0 0x824000b020000152 0x2000011002004282 0xa00001a002000350),(65,.s 0 0x2010409002000202 0x202004820000041d2 0x2220000b002000150 [(54,.c 0 0x20010402000000352 0x40408002004082 0x200400020000041d0)]),(46,.s 0 0x12000409002000302 0x2004820200140d2 0x1220000b022010050 [(54,.c 0 0x804040a020010152 0x2000400002004282 0xa00000a002010350)]),(29,.dc 0x1ce6892e3b8cb118360980c),(4,.dc 0x739aa6892e32c860980c)]),(15,.s 0 0x230003002010302 0x10400400870000180c0 0x1040070080002008042 [(40,.c 0 0x4240007010000292 0x1000011002008142 0x5000016002000390),(64,.s 0 0x1020405002000102 0x102004820000082d2 0x11200007002000290 [(54,.c 0 0x10020402000000392 0x40404002008042 0x100400020000082d0)]),(46,.s 0 0x21000405002000302 0x2004820100180d2 0x21200007012010090 [(54,.c 0 0x4040406010010292 0x1000400002008142 0x5000006002010390)]),(28,.dc 0x1ce6a92e398cb1383e0980c),(4,.dc 0x739aa6892e32c860980c)]),(37,.s 0 0x12030410022001102 0x4820100112d2 0x12010012012010290 [(72,.s 0 0x40002020011312 0x21020090002001082 0x21020012002010310 [(66,.ds 0 [(61,.dc 0x20e7bdaa)])]),(66,.ds 0 [(65,.dc 0x217839e969d2e32c4a0d826),(60,.c 0 0x2001020402030010012 0x100100120020102d0 0x2011030410002000202)]),(54,.ds 0x1b2 [(53,.dc 0x81de96b846),(8,.dc 0xe211c3b)])]),(53,.ds 0x1f9799cf6a84f [(4,.s 0 0x4260000010003012 0x3000005002011002 0x7020001000012010 [(43,.dc 0x7dde97995f490841bc6609c0e),(66,.c 0 0x1200001010011012 0x44020004002012010 0x45020001000003002)]),(54,.s 0 0x5020000000011182 0x8040004002003042 0xd0400000000120c0 [(9,.c 0 0x1008060000000003042 0x10000004012011202 0x1018040000010012240),(28,.dc 0x1f17bde16d8e71b836)]),(16,.ds 0x87 [(72,.c 0 0x4020081000003382 0x3200005002011002 0x7200080000012280)])]),(29,.ds 0xea [(4,.s 0 0x4240091020001012 0x104801040d002003002 0x104c010490000002010 [(64,.ds 0 [(60,.dc 0x819fe6dd7457c6e)])]),(9,.s 0 0x250411020003202 0x104800008d002001042 0x1048010490000002240 [(64,.c 0 0x1200405002003202 0x44040488020003040 0x45040085022000002)]),(54,.ds 0x1b2 [(8,.c 0 0x10410020003182 0x404040c002000002 0x4050010000003080)]),(66,.ds 0 [(60,.dc 0x91a167f9474eccb1b83f0d80c)])]),(16,.s 0 0x2000010000113d2 0x304004008d002003002 0x30400400800000120d0 [(62,.s 0 0x240400000011312 0x20004890020010c2 0x2000009002010310 [(72,.c 0 0x4200001000011392 0x40040089002001002 0x44040080000010090),(52,.c 0 0x210001000011352 0x2044040089002001082 0x20442400800000101d0)]),(63,.s 0 0x1200405000011302 0x80104800020010c2 0x9010005002010000 [(4,.ds 0x7f9e76c93749c26 [(52,.dc 0x2177fde1739b76895f490cb)]),(54,.dc 0x91de16d9774cccb0f836)]),(46,.ds 0x174 [(36,.dc 0x21149827)]),(52,.dc 0x739a21183f)]),(4,.s 0 0xc240091000003012 0x101201000d012001002 0x101e010090010002010 [(46,.ds 0x5d127 [(66,.dc 0x21783a067fdf77a577490e2)]),(66,.ds 0x839ff [(60,.dc 0x93e41819f979dcf688e2)])]),(54,.ds 0x6d93b4cccb1b83e0d80c [(40,.s 0 0x1000010012001302 0x20040400080000030c2 0x2005040010002002180 [(38,.dc 0x4cccb1b836)])]),(66,.ds 0 [(60,.c 0 0x1048200400010002042 0x10010418002000282 0x10580100100000022c0),(65,.s 0 0x20200001010003142 0x100201040d002001202 0x1022010400000002340 [(7,.c 0 0x2200409002003102 0x1048010404010003080 0x104a010009012000002)])])]
private def d8_0_ch0 : List (Nat × Nat × Cert) := [(42,0x840000020000,c8_25)]
private def d8_0_ch1 : List (Nat × Nat × Cert) := [(70,0x18c00c0c000180300000,c8_42)]
private def d8_0_ch2 : List (Nat × Nat × Cert) := [(3,0x3303000c00000030c,c8_44),(4,0x402000011012,c8_45),(6,0x300c00000003000ccc0,.s 0 0x400c240010070000001 0x20010208100008c041 0x420c100331041080040 [(55,.s 0 0x100202010051004801 0x200080090021088040 0x30028220003000c001 [(73,.dc 0x24f27c7b)]),(11,.ds 0x5e [(62,.ds 0x1f1 [(67,.c 0 0x80242001031008800 0x4004000091041080040 0x4084302210060008000),(73,.dc 0x89566)]),(73,.dc 0x89566)]),(73,.ds 0 [(68,.dc 0x2257c566)])]),(19,0x4200202000040080000,.dc 0x257885ca6c94c3109e)]
private def d8_0 : D1Cert := .o 0 0x9c0c010c0010803 0xa7b0001100007 0x1005c4bb1101230000 (d8_0_ch0 ++ (d8_0_ch1 ++ d8_0_ch2))
private def d8_1 : D1Cert := .o 0 0x3000200403240411302 0x400000009300049e0d0 0x700000041004000f012 [(25,0x42000042000000,c8_46),(28,0x3000c03000c000,.s 0 0x4024220011200003312 0x4800008b0100810c2 0x406c02001a010002010 [(15,.s 0 0x220410210000352 0x487000088082 0x200172000801d0 [(66,.ds 0x217 [(36,.ds 0x21183daf51d2643c470f827 [(77,.c 0 0x11010008312 0x20440204010000000c2 0x2044020410000008110)]),(77,.dc 0x93df7)]),(74,.dc 0x24f79833),(77,.ds 0x24f [(62,.dc 0x1f76bd774909b1f83b)])]),(38,.ds 0x17457d33 [(73,.s 0 0x20002200000210001202 0x8000094000083152 0x2000a200090010002350 [(74,.dc 0x939ef7290e3886e12846)]),(6,.ds 0x36 [(74,.dc 0x945ef)])]),(73,.s 0 0x400820000b210000312 0x20003000091000081042 0x2400b00001a010001010 [(13,.dc 0x14449c6c0900e)]),(46,.ds 0x174 [(36,.dc 0x9be117e527)])]),(62,0x3c000000000000000,.c 0 0x4024200011200011312 0x30400004810004810c2 0x7064000410000410010),(66,0x20040000000000000000,.s 0 0x3200411200403302 0x4120000130d0 0x3000003000410012 [(77,.ds 0x26f [(4,.ds 0x1474b024 [(12,.dc 0x9a64f91e175192f2dc860980c),(46,.dc 0x5d927)]),(37,.dc 0x17651d2c2d066)])])]
private def orbs_8 : List (Nat × Nat × D1Cert) := [(24,0xd8d80d8db60d8db60000,d8_0),(1,0x2727f27249f27249ffff,d8_1)]
set_option maxHeartbeats 8000000 in
private lemma modes_8_ok : checkModesOk5 l4_8 cands_8 modes_8 badCols_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_8_ok : checkVmCompatOk cands_8 0x0 0xfff 0xffffff000 0xffffff000000000 0xf00000f00000f000 0xff00003f00003f000f 0xff00000fc0000fc000f0 0x3030030410030410000 0x1c1c31c08211c0821311 0xe0e0ce01042e01042c22 0x24240242080242080000 0x49495494104494104544 0x9292a928208928208a88 compat_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_8_ok : checkCandsComplete l4_8 cands_8 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_8_ok : checkAutsOk5 l4_8 cands_8 auts_8 orbs_8 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_8_nodup : cands_8.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_8_ok : chkMode_8 0 (0xffffffffffffffffffff - (0xffffffffffffffffffff &&& foldOrbsD1 orbs_8 0)) 0x1c14212000200e1 0x17d000e820011 0x40bf1000b400f0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb8_0_ch0_ok : checkD1OrbsG chkMode_8 compat_8 0 0x9c0c010c0010803 0xa7b0001100007 0x1005c4bb1101230000 (1 <<< 24) 0x1ffffffefff1f03bdfdf d8_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb8_0_ch1_ok : checkD1OrbsG chkMode_8 compat_8 0 0x9c0c010c0010803 0xa7b0001100007 0x1005c4bb1101230000 (1 <<< 24) 0x1ffffffe7bf1f039dfdf d8_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb8_0_ch2_ok : checkD1OrbsG chkMode_8 compat_8 0 0x9c0c010c0010803 0xa7b0001100007 0x1005c4bb1101230000 (1 <<< 24) 0x73ff3f27bf07009dfdf d8_0_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb8_0_ok : checkD1Cert chkMode_8 compat_8 0 0x1c14212000200e1 0x17d000e820011 0x40bf1000b400f0 (1 <<< 24) 0x1ffffffefff1f03bdfdf d8_0 = true := by
  unfold d8_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb8_0_ch0_ok ?_
  rw [show peelOrbsC 0x1ffffffefff1f03bdfdf d8_0_ch0 = 0x1ffffffe7bf1f039dfdf by decide]
  refine checkD1OrbsG_append_of orb8_0_ch1_ok ?_
  rw [show peelOrbsC 0x1ffffffe7bf1f039dfdf d8_0_ch1 = 0x73ff3f27bf07009dfdf by decide]
  exact orb8_0_ch2_ok
set_option maxHeartbeats 12000000 in
private lemma orb8_1_ok : checkD1Cert chkMode_8 compat_8 0 0x1c14212000200e1 0x17d000e820011 0x40bf1000b400f0 (1 <<< 1) 0x2707f27249f27249f3d0 d8_1 = true := by decide
private lemma orbs_8_ok : checkOrbsG5 chkMode_8 compat_8 0 0x1c14212000200e1 0x17d000e820011 0x40bf1000b400f0 0xffffffffffffffffffff orbs_8 = true := by
  unfold orbs_8
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffffffff - (1 <<< 24)) &&& compat_8 24 = 0x1ffffffefff1f03bdfdf by decide]; exact orb8_0_ok
  rw [show 0xffffffffffffffffffff - (0xffffffffffffffffffff &&& 0xd8d80d8db60d8db60000) = 0x2727f27249f27249ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x2727f27249f27249ffff - (1 <<< 1)) &&& compat_8 1 = 0x2707f27249f27249f3d0 by decide]; exact orb8_1_ok
  rw [show 0x2727f27249f27249ffff - (0x2727f27249f27249ffff &&& 0x2727f27249f27249ffff) = 0x0 by decide]
  rfl
private lemma solve_cls_8 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_8)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_8_ok vm_8_ok comp_8_ok auts_8_ok cands_8_nodup
    root_8_ok orbs_8_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw0 hd0
  have hK5 := K5_of_D4_eq_zero hd0
  have hd3 : ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card := by
    by_contra h; push Not at h
    obtain ⟨τ, hτ⟩ := n45_classify_k5_deg2 hlin hn4 hK5 (fun v => Nat.lt_succ_iff.mp (h v))
    have h3 := (w0_card_eq_of_masks (by decide : 16 < 17) hτ).symm.trans hw0
    exact absurd h3 (by decide)
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_star hlin hn4 hK5 hd3
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw0
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd0
  have hcase : cid = 8 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) == 0) || c == 8) = true := by decide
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
  exact False.elim (solve_cls_8 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
