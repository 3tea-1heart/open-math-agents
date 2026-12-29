import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H2.R1.H3`
(isomorphism classes `['5', '6', '7']`) via finite orbit-reduced 7-coloring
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

private def l4_5 : List Nat := [0xf,0xf0,0x311,0x522,0x1844]
private def cands_5 : List Nat := [0x821,0x1021,0x441,0x481,0x881,0x1081,0xc01,0x1401,0x812,0x1012,0x242,0x282,0x882,0x1082,0xa02,0x1202,0x414,0x224,0x184,0x284,0x484,0x604,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x248,0x448,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0xc10,0x1410,0xa20,0x1220,0x640,0x980,0x1180,0x680,0xa80,0x1280,0xc80,0x1480,0xe00,0x1600]
private def compat_5 (i : Nat) : Nat := (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0x1ffdffffbffffac else (if i < 2 then 0x1ffbffff7ffff5c else 0x1ff7fffbfffff33)) else (if i < 5 then (if i < 4 then 0x19bfffdffefff03 else 0x1d6fffbffffef86) else (if i < 6 then 0x1adfff7ffffdf45 else 0x15ff5ffffffff22))) else (if i < 10 then (if i < 8 then 0xbfebffffffff11 else (if i < 9 then 0x1fff7ffff7facff else 0x1ffeffffeff5cff)) else (if i < 12 then (if i < 11 then 0x1ff7fffdfff33ff else 0x1e3fffefff703ff) else (if i < 13 then 0x1d6fffbffff86ef else 0x1adfff7ffff45df)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0x177df7fffff22ff else (if i < 16 then 0xefbeffffff11ff else 0x1ffe7ffff8effff)) else (if i < 19 then (if i < 18 then 0x1ff9ffffdd5ffff else 0x1fcffff7fe3ffff) else (if i < 20 then 0x1e3fffeffc1f7ff else 0x19bfffdffc2fff7))) else (if i < 24 then (if i < 22 then 0x7b7fbfffc4ffff else (if i < 23 then 0x1ffe1bdbe3effff else 0x1fff56bfa3ffeff)) else (if i < 26 then (if i < 25 then 0x1ffead7f63ffdff else 0x1ff9e3ed1fdffff) else (if i < 27 then 0x1ffdd6bf17ffffe else 0x1ffbad7f0fffffd))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then 0x1ffffcf0fffffff else (if i < 30 then 0x1ff7e3e8dfffbff else 0x1ff79bd8fbffffb)) else (if i < 33 then (if i < 32 then 0x1fcffc06ffbffff else 0x1e3fe305df7f7ff) else (if i < 34 then 0x19bf9b03faffff7 else 0x1d6fd607b7fefef))) else (if i < 38 then (if i < 36 then 0x1adfad076ffdfdf else (if i < 37 then 0x1fefd4b6b7fffff else 0x1fdfac766ffffff)) else (if i < 40 then (if i < 39 then 0x7b783c9d9fffff else 0x177dc2ad97fbfff) else (if i < 41 then 0xefba16d4ff7fff else 0x15ff129bb3fffbf)))) else (if i < 49 then (if i < 45 then (if i < 43 then 0xbfe895b6bfff7f else (if i < 44 then 0x15fe5ffff3efebf else 0xbfe3fffebefd7f)) else (if i < 47 then (if i < 46 then 0x1779f7ff9fdbffe else 0xef9efff5fd7ffd) else (if i < 48 then 0x7b7fbf9fdffbfb else 0x1d4ffeb7ffbefef))) else (if i < 53 then (if i < 51 then (if i < 50 then 0x1acffd77ffbdfdf else 0x37fbcffc7f7f7) else (if i < 52 then 0x142df7afff7a7ef else 0xa1bef6fff757df)) else (if i < 55 then (if i < 54 then 0x112f5f9ffefefa7 else 0x89ebf5ffefdf57) else (if i < 56 then 0x53553fffdfbfbf else 0x2b2abfffdf7f7f))))))
private def modes_5 : List (List Nat) := [[0,0,1,2,1],[0,0,1,2,2],[0,0,1,2,3],[0,1,2,3,2],[0,1,2,3,3],[0,1,2,3,4]]
private def badCols_5 : List (List Nat) := [[0x7fffffffffffff,0x1fffffdffffffff,0x1e7fe72de77ffcf,0x0,0x0,0x0,0x0],[0x7fffffffffffff,0x19ff9f1b3efcfff,0x1fffffeffffffff,0x0,0x0,0x0,0x0],[0x7fffffffffffff,0x19ff9f1b3efcfff,0x1e7fe72de77ffcf,0x1fbffbc7dbff7f7,0x0,0x0,0x0],[0x7ffffffffff,0x7ff80fffdf3f3f,0x1fffffdffffffff,0x1e7fe72de77ffcf,0x0,0x0,0x0],[0x7ffffffffff,0x7ff80fffdf3f3f,0x19ff9f1b3efcfff,0x1fffffeffffffff,0x0,0x0,0x0],[0x7ffffffffff,0x7ff80fffdf3f3f,0x19ff9f1b3efcfff,0x1e7fe72de77ffcf,0x1fbffbc7dbff7f7,0x0,0x0]]
private def auts_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[1,0,2,3,5,4,6,7,8,10,9,11,12],[1,0,2,3,5,4,6,7,8,10,9,12,11],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,5,6,7,0,1,2,3,8,9,10,12,11],[5,4,6,7,1,0,2,3,8,10,9,11,12],[5,4,6,7,1,0,2,3,8,10,9,12,11]]
private def chkMode_5 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0xff 0xff00 0x3f0000 0x7ffffc00000 0x180001c10300 0x60000e020003 0x800070000404 0x7f000f801c3838 0x3003090040000 0x19ce1c1222acc00 0x1e49e42407100cc 0xa92a9404805151 0x15255280900a2a2 badCols_5 m U b0 b1 b2
private def c5_0 : Cert := .ds 0x5d56611432 [(15,.s 3 0x4081c8142 0x20040202000c 0x30003a1e010f [(21,.s 0 0x7000816e 0x30040204804c 0x2302072240123 [(27,.c 3 0x40800814c 0x410200020 0x200007824012d)]),(38,.s 0 0x30001002804c 0x240818814c 0x3060181e0103 [(5,.c 0 0x4000148121 0x300410168001 0x3060180a0164),(49,.dc 0x6340f)]),(30,.s 3 0x2200402028060 0x4002408100108 0x620204a1e012b [(55,.s 3 0x800024081c0002 0x402020128 0x4a1e812b [(49,.c 0 0x2000048080103 0x2100442020001 0x10000a1a810a)])]),(37,.ds 0x12f [(25,.c 0 0x4802000180123 0x41024021c0001 0x90000204816e),(5,.c 0 0x40020001c8141 0x300020068061 0x4b024001a0104)]),(5,.ds 0x2f [(2,.c 0 0x4000410188001 0x43000301a0021 0x30040a068104)]),(49,.dc 0x196)]),(19,.s 4 0x82806020004120 0x41040a00004c 0x2c1407a08016f [(10,.ds 0x5611c32 [(38,.s 1 0x2004400002522 0x300410000403 0x2306018080165 [(3,.c 0 0x2404008002103 0x2104400082401 0x70241800050a),(46,.c 0 0x102410080441 0x2006010082061 0x2504400002504)]),(13,.c 1 0x2450082443 0x302010080041 0x71040a00050e)]),(13,.dc 0x6e11406)]),(29,.s 0 0x102408124108 0x700420060024 0x1260200814614d [(50,.s 0 0x2300000046041 0x700420064024 0x6402408022145 [(1,.c 0 0x300020044102 0x4002420040102 0x6302000026044)]),(11,.ds 0x454ad29c8d170470d81603c04 [(45,.s 0 0x2408200846 0x202810096c 0x30040034010a [(49,.c 0 0x100008300902 0x2000428300142 0x230002000084c)]),(49,.c 0 0x100020100803 0x2000420320103 0x250000822094c)]),(21,.s 0 0x2000420202043 0x1000240820012e 0x230202804614d [(46,.c 0 0x2100400202001 0x2400020242061 0x50240004414c)]),(1,.dc 0x4bc9607c0e)]),(45,.s 0 0x4904400200502 0x1011240800046c 0x4a1605820214e [(49,.ds 0x6351317015 [(20,.c 3 0x2814440000104 0x410000840 0x2800058100d46),(28,.ds 0xe4 [(10,.c 0 0x4304010200102 0x6004400200502 0x231001800044c)])]),(20,.s 0 0xa06050100122 0x10212010102844 0x904440002d66 [(27,.c 0 0x10300010002844 0x10804440002964 0xb04058100520)]),(11,.c 0 0x904010200922 0xa04440240122 0x31205804084c),(18,.ds 0x1132502d [(52,.c 3 0x640020004c 0x10000450000100 0x1080205804054e)])]),(20,.s 0 0x412408120104 0x12816048102121 0x2d04440026c05 [(25,.ds 0x69d13390ce1b8470d82f03004 [(47,.c 0 0x2100002002841 0x10900400000823 0x2802412106142),(37,.c 0 0x100440000c03 0x10002040104923 0x102402106544)]),(1,.s 0 0x2010104d42 0x12810050106106 0x2902440022c44 [(38,.c 3 0x2006400020104 0x10000410002840 0x12002010126d46)]),(6,.ds 0x599434b4e52945c150450d02f [(46,.dc 0x5d52c44c76)]),(28,.ds 0xe5 [(10,.c 1 0x2004018122021 0x2104400000401 0x10510410022524)])]),(30,.s 3 0x80102400004c40 0x41040a000108 0x251004a026d28 [(1,.s 2 0x4100400004c08 0x16010002022048 0x2100042066d42 [(21,.s 3 0x12402200048 0x100400004c00 0x110042044d4a [(13,.c 1 0x100440046502 0x2000244102 0x112402200448)]),(37,.s 0 0x100002064102 0x10000440046902 0x10102042022c48 [(50,.dc 0x1974bcf43348d1b456)])]),(21,.ds 0x624aa2585d0dc05 [(5,.dc 0x971d45e11406),(8,.c 0 0x12002040202901 0x10100440042c01 0x251200a240548)]),(0,.ds 0x1c806 [(18,.ds 0x96 [(11,.c 0 0x41004a040801 0x100440000821 0x51240a060108)])]),(18,.ds 0x96 [(11,.c 0 0x400042060128 0x1240a020168 0x512048040840)])]),(27,.s 2 0x14000018002849 0x6804400200128 0x12904010246d61 [(2,.s 2 0x4104400000c01 0x14004010222020 0x100018266d05 [(49,.c 0 0x4004008204c01 0x4104410200001 0x2100018024d04)]),(17,.ds 0x8f [(47,.c 0 0x100410022841 0x12800010042861 0x2900408064108),(38,.c 0 0x2004010042941 0x10100410022861 0x2104408064508)])]),(1,.ds 0x1976240f [(13,.s 0 0x84904000244402 0x8480641020010a 0x10201206654c [(40,.dc 0x14739417)]),(18,.s 0 0x84814002240046 0x8480641022010a 0x112012064d4c [(52,.ds 0x6e5a345494238771101e [(21,.dc 0x2bc74)])]),(28,.ds 0xe6 [(10,.c 0 0x4100410200502 0x96014010200102 0x8210440202044c)])]),(18,.ds 0x96 [(11,.c 0 0x904010200921 0x510412040801 0xc1600226016c),(0,.ds 0x6 [(14,.ds 0x72 [(40,.dc 0x5e54539c8f),(28,.c 0 0x14804010202021 0x4904400244001 0x1050001206602c)]),(28,.s 3 0x8041440220010c 0x410022020 0x51001206252d [(47,.c 0 0x900002042001 0x10c10400002001 0x10510012060128)])]),(28,.s 0 0x4904000244500 0x50040206444c 0x14c0401222216c [(40,.dc 0x51c8d)])]),(0,.ds 0x6 [(14,.ds 0x39872 [(40,.dc 0x1795148f)]),(28,.c 0 0x86804010202821 0x14110410000c01 0x82d0440222252c)]),(28,.ds 0xe6 [(10,.c 0 0x440001222014c 0x9241400202206c 0x86104410202520)])]
private def c5_1 : Cert := .s 1 0x540000111a084d 0x280406102016c 0x16804470290923 [(13,.ds 0xae298971a855 [(45,.ds 0x16c [(6,.c 0 0x4200010392102 0x4804470380102 0xa04061052440),(43,.c 0 0x884060042402 0x40804303c0402 0x4a0405138200c)]),(25,.ds 0x15f3c8cf [(47,.c 0 0x880002042043 0x8004010d0003 0x80412116148),(14,.dc 0x1d037)]),(43,.ds 0x17d57cf2 [(38,.c 0 0x800101e0403 0x4400142403 0x840110a600c),(14,.c 0 0x880070062003 0x48004603c0003 0x40800113a600c)]),(14,.ds 0x74 [(6,.c 0 0x4000011394002 0x804470154002 0x48040612e2040),(17,.c 0 0x480406114000b 0x804470054003 0x400001113600c)])]),(14,.ds 0x74 [(6,.ds 0x25036 [(50,.c 0 0x4000011014022 0x2000470054022 0x6000063060040),(25,.ds 0x17d33c87 [(30,.dc 0x6dcf229085)]),(17,.c 0 0x52000010114022 0x804470154002 0x52804061060060)]),(17,.s 0 0x400001111400a 0x12804070054023 0x680446116000d [(54,.c 0 0x884070050003 0x40804460060003 0x40080011034004),(43,.ds 0x6357e5751630ca40b41c0580f [(50,.c 0 0x2080060060023 0x4000470040003 0x6080011024024),(52,.c 0 0x10884070000003 0x804460144003 0x1008001116400c)])]),(18,.s 2 0x4804403200001 0x10084032010022 0x4880071254007 [(54,.dc 0x6c97d44cf6314ad2587605805),(3,.c 5 0x100804061240003 0x411014000 0x80007205400b)]),(25,.ds 0x5f55f33c87 [(30,.c 0 0x16080001390001 0x4000441384003 0x5208004201402a)]),(43,.s 4 0x100804060200022 0x44000410100001 0x4480007110402f [(19,.c 0 0x884070080003 0x42804460000023 0x4208001108402c)])]),(45,.ds 0x16c [(6,.ds 0x25036 [(50,.c 0 0x2200070010122 0x4000470000122 0x6200001050440),(10,.c 0 0x40200410310002 0x12004440290122 0x42204051140560)]),(10,.s 2 0x2204440040004 0x44004011180108 0x4628005015052e [(21,.c 0 0x4000040020042a 0x10080411200102 0x5228005004052c),(52,.c 0 0x10080010110502 0x4440150402 0x1028405104010c)]),(18,.s 0 0x4804061240102 0x4020446004012a 0x54a80011210828 [(2,.c 0 0x44004030200122 0x14084400210902 0x50280031050824)]),(43,.ds 0x15e [(50,.dc 0x65d8e3c8ee39c2e)])]),(25,.ds 0x57ccf [(47,.s 0 0x4000040211010a 0x50080013180948 0x128804100d0843 [(5,.c 0 0x11190841 0x804030c0841 0x880012150120)]),(30,.ds 0x3d854 [(50,.c 0 0x2080003050441 0x4000401040441 0x6080042010122),(18,.c 0 0x10080040040c41 0x10000441210803 0x4008040225056a)]),(18,.s 0 0x402250046 0x5400001204016c 0x44000411210d0b [(43,.ds 0x15c [(2,.c 0 0x4080001200c03 0x54000411200021 0x50080012040c26)])]),(10,.ds 0x54 [(2,.c 0 0x4080001390423 0x54000411380001 0x52080012010526)])]),(43,.s 5 0x1000040213c0403 0x400004110a0028 0x44000030160c2b [(47,.c 0 0x108800100c0803 0x42800400060023 0x520800111a0828),(30,.s 3 0x100000401340400 0x40000400020028 0x400000411e0c2b [(50,.c 0 0x4000001040403 0x80400040403 0x6080041020020)]),(2,.s 3 0x100004021340421 0x4000030080822 0x40004111e0c07 [(54,.c 0 0x84020240403 0x40004410220003 0x400800310e0c04)])]),(10,.ds 0x55 [(21,.c 0 0x4000001020042b 0x12000450200103 0x5200004104056c),(18,.c 0 0x44004050040103 0x10004440050423 0x4400041103054c)]),(18,.ds 0x97 [(5,.c 0 0x4804070040901 0x4000410210821 0x804461270144)])]
private def c5_2 : Cert := .s 4 0x1112020040440 0x4410d0009000 0x37090b605a420 [(24,.ds 0xc61e80f [(14,.ds 0x76 [(48,.c 0 0x4000014014022 0x1400051034022 0x5400066022040),(29,.c 0 0x4001084044002 0x20000a1056022 0x6401024032060),(17,.c 0 0x2000044056022 0x4001041044002 0x6001094032060)]),(29,.s 1 0x14000a405b042 0x2600080068060 0x7200021031022 [(36,.s 4 0x2000020048140 0x1000013022 0x2201021070122 [(46,.dc 0x1772542e)]),(8,.c 0 0x6200004012102 0x5000021020122 0x360008507a040)]),(17,.s 1 0x90c405a460 0x1000081069440 0x5009015031122 [(49,.c 0 0x1054019502 0x4008051001102 0x6001005038440)]),(8,.c 1 0x6208056012122 0x5401090008102 0x360908705a460)]),(27,.ds 0x36c8f1e84f [(14,.ds 0x59cf62d475 [(13,.s 1 0x4001018822040 0x1000070062040 0x5101060c54000 [(31,.c 0 0x4000028002040 0x60c22040 0x41000c8434000)]),(23,.c 0 0x30000f0060240 0x4000098820260 0x7100068054000)]),(8,.s 0 0x1101088050440 0x2208068462460 0x73010d0432120 [(15,.ds 0x7e [(44,.dc 0xfc390dd25c8e1f02b)])]),(22,.c 0 0x4001090048640 0x22080a046a460 0x7201018423220),(23,.ds 0x5bcbd [(30,.c 1 0x3300048033420 0x6200040822020 0x5100080858640),(16,.c 1 0x3200038033420 0x4200010822020 0x70000a0858640)]),(30,.c 1 0x3309040033220 0x6208008010020 0x5101088068640)]),(23,.ds 0xbf [(31,.ds 0x3f88d2187a1d80f [(29,.s 3 0x40020815022 0x80a260 0x6000a003b242 [(44,.c 0 0x4100000805002 0x46000a0820022 0x70008002f040)]),(9,.c 1 0x42400c0821202 0x4000000814422 0x610082034660)]),(28,.s 3 0x15000084c460 0x4000000800220 0x4540010055602 [(13,.s 0 0x300012036040 0x1050002062440 0x5340010854402 [(46,.dc 0x65d865d965554e42ec951d455)]),(25,.c 1 0x5140002841002 0x6000000814422 0x310001205c660),(17,.c 4 0x1110000028240 0x2040000841400 0x3100010874622),(48,.c 0 0x1340000014402 0x5000010810622 0x475001000c240)]),(14,.s 4 0x12000014042 0x1140062040200 0x3100022876222 [(46,.ds 0x18e5d42e [(13,.c 1 0x4400040842040 0x1500020050040 0x5142020814000)])]),(9,.s 4 0x4012000800042 0x2040040011420 0x7000022850622 [(17,.c 3 0x52040820220 0x2000020840460 0x3000060071642)]),(17,.ds 0x9723486 [(1,.ds 0xe [(44,.c 1 0x5100060843402 0x6002000820002 0x3112020068440)])]),(1,.c 4 0x2052022040040 0x100004001b400 0x7000022858442)]),(14,.s 3 0x1112022020260 0x4010b0010022 0x15410d2474202 [(49,.s 0 0x6001006020240 0x2410072020042 0x4501054414202 [(42,.dc 0x55487)]),(13,.s 3 0x1530b0014000 0x1410060440002 0x15010d2472042 [(26,.c 4 0x452090020040 0x1100024012000 0x15000f0474042)]),(26,.s 3 0x1442060444022 0xb0020260 0x15000d4470242 [(40,.c 3 0x110004040260 0x1000040420020 0x11000d4474202)])]),(22,.ds 0x2d80e [(29,.s 0 0x4002080048340 0x22000a006a260 0x7602000423102 [(36,.c 0 0x2600000423122 0x4401020001102 0x620100046a260),(26,.c 1 0x140002044b122 0x4000024000322 0x7402084468240)]),(17,.ds 0x23c4f [(15,.c 0 0x4001014001102 0x1008010449122 0x7003084468040),(8,.c 0 0x4001004002122 0x7018000440502 0x3003094462460)]),(9,.ds 0x4f [(46,.c 0 0x2000094040640 0x400b090000260 0x7403004441400)]),(8,.ds 0x7e11c0f [(36,.c 0 0x6200000402102 0x4001000008522 0x261100244a440)])]),(9,.ds 0x1380f [(17,.c 4 0x13090020240 0x2048044011020 0x30090b4070622),(10,.c 4 0x4013010000240 0x2048046011020 0x7009096050622)]),(8,.ds 0x11c0f [(36,.ds 0x12625c8d2187a [(29,.c 0 0x4340000040102 0x4401020018122 0x274100007a040)]),(15,.s 0 0x30020c0068040 0x230a0a6030060 0x5308056058102 [(42,.c 0 0x6200016010122 0x5048030020102 0x3240086078060)]),(17,.ds 0x8f [(1,.ds 0xe [(44,.c 2 0x6002084022040 0x5118020040400 0x31020d0060542)])])]),(1,.s 4 0x13090028040 0x2248046013000 0x320b0b6072402 [(44,.ds 0x166 [(37,.dc 0x16e59c6b)])]),(17,.dc 0x12f23c7a)]
private def c5_3 : Cert := .s 0 0x3290358440 0x180400c0ccdc40 0x4a043052717820 [(44,.s 3 0x10003000a88c40 0x10000250885102 0x200005200fd62 [(31,.s 2 0x100042007800 0x18800002a80122 0x900080a0cd62 [(20,.ds 0x19e29c2b [(47,.c 0 0x8900080005102 0x10800082900122 0x810000210f840)])]),(18,.s 0 0x25000dd42 0x18801000a0ac60 0x901052a47122 [(37,.ds 0x12c [(15,.c 0 0x900202a01122 0x8800040a48122 0x102042049040)])]),(20,.ds 0x638ce2947d1d46e1542c [(11,.c 0 0x1101002900002 0x2801040900122 0x3902052000960),(47,.dc 0x5fce5)]),(47,.c 0 0x1901202801022 0x1a803000884122 0x310201200f940)]),(24,.ds 0x30c0e [(52,.c 0 0x252115102 0x118010d0205102 0x1801083350440),(48,.s 0 0x40000212002960 0x1119ec40 0x4180000231c522 [(30,.c 1 0x41000042016122 0x41384122 0x1000003398c40)]),(47,.s 3 0x4800100108a060 0x8000211095802 0x40001012157922 [(31,.c 0 0x40000002115902 0x8800001097822 0x4080008210a160)]),(8,.dc 0x19b1bc45)]),(48,.s 0 0x20201ee40 0x10002012b82360 0x104205079cd00 [(54,.s 1 0x4000201049cc40 0x802010a80142 0x1800002e1cf02 [(30,.dc 0x1874b8f72f0ac1fc440d40c)]),(47,.c 3 0x10042002984300 0x1000021088a840 0x1251ab62),(1,.ds 0xd [(42,.c 0 0x40000b04d02 0x11000002b90102 0x104001201ee40)])]),(9,.ds 0x6312c494e5338ad258851380d [(54,.s 0 0x3092250240 0x8000042cc1a42 0x480030d0615c02 [(47,.dc 0x17e39487)]),(47,.s 0 0x8040202445a40 0x100010128d0262 0xa843090415822 [(20,.dc 0x29c2b)])]),(47,.s 0 0x42803282000120 0x18803080c95002 0x4a00001241f962 [(20,.ds 0x2982b [(49,.c 0 0x8840000405902 0x801010909102 0xa04101250c840),(42,.dc 0x55c0c)]),(18,.s 1 0x5004020204a940 0x1800201001f840 0x8803012855122 [(22,.ds 0x390b7 [(37,.c 0 0x48000002407802 0x18802000405922 0x4080200204a140)])]),(42,.c 0 0x840000805922 0x18801090898122 0x204109201f840)]),(8,.ds 0x45 [(13,.c 0 0x41240550402 0x8003090390502 0x420d2642140),(1,.ds 0xe [(37,.dc 0x19b4b0971fc5c)])]),(1,.ds 0xe [(37,.c 0 0x48000242407802 0x18002040f95802 0x4000200235a440)])]
private def c5_4 : Cert := .s 0 0x1290358242 0x20140e044a260 0xa047059712022 [(54,.s 3 0x8010001c18042 0x804061840300 0x88070f0670302 [(27,.ds 0xde [(22,.s 0 0x40000038040140 0x8001088260240 0x400010b0628700 [(47,.dc 0x5fc8e)]),(10,.c 0 0x1098250440 0x48000008860440 0x400050d0a30300)]),(46,.s 0 0x8060f0040340 0x8402091410040 0x40c05064c50700 [(21,.c 0 0x400060440240 0x48001025840640 0x404030d4e00500)]),(10,.s 0 0x60d0060340 0x8012091430042 0x48005044c50702 [(21,.c 0 0x40001044c40402 0x80000d0640302 0x40013095a00740)]),(26,.s 0 0x8002090430042 0x8160f1060340 0x48804064450302 [(21,.c 1 0x48010064440102 0x8002041600002 0x120b1248340),(15,.c 0 0x40804064040102 0x8804061458102 0x40002094438040)])]),(44,.s 3 0x281406080a060 0x400208940122 0x2c070f8362102 [(10,.s 4 0x16240000142 0x101c322020 0x20052d0262522 [(46,.s 5 0x2003080a40460 0x400054802120 0x24042d0040540 [(20,.c 0 0x103094000440 0xa0060d0002060 0x2505044902520)]),(23,.c 3 0x2016040802060 0x290a20000 0x20040d8362422)]),(26,.ds 0x3b0d6 [(38,.c 1 0x8104014002122 0x404000148122 0xa502090168040),(30,.c 4 0x201000022a060 0x2084100000 0x24020c0262122)])]),(47,.ds 0x5fd7635cbf [(22,.s 4 0x13090008240 0x80000c140102 0x280109046a322 [(46,.dc 0x5d84f)]),(8,.s 0 0x13219118040 0xa81200d002060 0x2c0109415a122 [(42,.c 0 0x2c01014112022 0x8441010130102 0x284008406a160),(17,.c 3 0x801100501a060 0x8002291020000 0x309c172122)]),(17,.ds 0x8c [(15,.ds 0x971f82b [(1,.c 0 0x2801214910002 0x8043011130002 0x2842085868040)]),(18,.dc 0x971b02e)])]),(46,.s 0 0x403290110440 0xa400095a02060 0x2047044f52420 [(29,.ds 0xed13445 [(22,.dc 0x6798c5d52c49ceb2d8a513c2b),(42,.c 4 0x20140340 0x441080010000 0x24010a4b52320)]),(9,.s 1 0x84422d0050040 0x401084340240 0xa003014f10620 [(38,.c 0 0x404080040240 0xa400084840460 0x2007014910620)]),(8,.c 0 0x2003284212460 0xa0460c1440440 0x445054752120)]),(23,.ds 0x3bcbb [(40,.c 0 0x2000200b32422 0x8010050110402 0xa0000d0a62260),(10,.c 1 0x2044240b42422 0x8002008950402 0xa006098232260),(17,.s 1 0x200029092a260 0x8042098008240 0xa046068862022 [(16,.dc 0x54887)])]),(10,.ds 0x54 [(9,.ds 0x18c1380f [(16,.s 0 0x8042298020240 0x140d0060242 0x804704c050422 [(49,.c 4 0x100054010020240 0x1244000400 0x800101c030642)]),(26,.ds 0xd6 [(28,.c 4 0x100054010020240 0x2000204300020 0x2000014660662),(17,.c 4 0x100054004140200 0x20022c0020040 0x2002084560662)]),(17,.ds 0x8e [(20,.c 0 0x53008100402 0xa005040500422 0x20560d8420260)])]),(26,.s 0 0x2002294032060 0x8002091320142 0x2040004752522 [(38,.dc 0x4dca5),(30,.ds 0xf72b8a5 [(40,.c 0 0x84310502 0xa0000c0222122 0x2010044172460)]),(40,.dc 0x1472b80d)]),(17,.c 0 0x51208150502 0xa005041512422 0x20560d8462160),(8,.c 0 0x53218310102 0x8005051712022 0x20560c8442560)]),(26,.ds 0xd6 [(28,.s 2 0x8004214510002 0x2014201620120 0xa00001023a362 [(42,.c 0 0x2000004350122 0x8040000160102 0x204001423a260),(18,.dc 0x2546a)]),(8,.s 0 0x8002201430042 0x2012025222060 0xa044044652122 [(20,.c 1 0x8044065402122 0x14060108122 0xa052081528040),(31,.ds 0x67d573f0d631cb71f86e0b40d [(21,.dc 0x514f7314ac110350ac0c)]),(15,.s 0 0x2002005230060 0x8002241428040 0x2004264658122 [(42,.dc 0x55cec23c7d110350b00c)])]),(17,.ds 0x8f [(38,.c 0 0x4158202 0x8004001112022 0x200608406a260),(1,.s 0 0x8000241540202 0x801006441a002 0x200208517a240 [(42,.c 0 0x2000024112002 0x8040020130002 0x204008406a240)])]),(1,.ds 0xf [(49,.ds 0x18e [(20,.c 0 0x4064108202 0x8054061400002 0xa040004508240)]),(13,.ds 0x6e [(20,.c 1 0x8050045500002 0x8004060402002 0x560a1002040)])])]),(8,.ds 0x46 [(16,.c 0 0x54269040122 0x800507001a122 0x205309907a040),(36,.s 0 0x11009222060 0x8054249400040 0x45260762122 [(15,.s 5 0x8000021148142 0x8041041220020 0x5220760122 [(27,.dc 0xf636ca3)]),(49,.c 0 0x41240720002 0xa005020300102 0x2054269420140)]),(17,.ds 0x8f [(38,.c 0 0x2098160102 0xa004009140122 0x200609002a060)])]),(17,.ds 0x8f [(38,.c 0 0x3018130002 0xa004009112022 0x200709006a260)])]
private def c5_5 : Cert := .s 0 0x4324c244403020 0x14450d0c91002 0x4261b09d012062 [(15,.ds 0x7f [(29,.ds 0x61cec1100c [(42,.c 1 0x2240004891122 0x1001080888102 0x32010a4018060),(22,.c 1 0x42200024401122 0x10010a0009102 0x3203088488060),(44,.c 3 0x1024888060 0x22022a0000020 0x220308c881102)]),(44,.s 3 0xc040809162 0x20a290800020 0x3070d4081102 [(27,.c 3 0x109090808060 0x180c240801020 0x19050d8081100)]),(47,.s 0 0x42298009140 0x42208095888060 0x43a4b00c001122 [(22,.s 1 0x4080201c081142 0x1003090088040 0x3a01088409122 [(39,.c 0 0x43008000401022 0x1802008481102 0x4280a098008160)]),(16,.c 3 0x40208005888060 0x42209881100 0x4024b09c011122)]),(8,.s 5 0x2051080162 0x100108d098000 0x10052d0418122 [(42,.c 0 0x3209084010022 0x1041080090102 0x2248014008160),(39,.c 0 0x42000290010122 0x10080d0418002 0x43002049488160)]),(1,.c 3 0x4b005890000 0x291888040 0x100d0d4419042)]),(29,.s 0 0x1100220410240 0x42200025882260 0x4334200c417120 [(31,.s 0 0x40340080004240 0x400089881342 0x40740028017122 [(22,.c 2 0x40000004482240 0x6000a0400020 0x600088085342),(26,.c 1 0x40140024007122 0x4000a0010122 0x540081095240)]),(36,.s 1 0x42240220416060 0x2400028003142 0x701008495322 [(24,.c 0 0x600200015102 0x40001001085122 0x42601020012060)]),(46,.ds 0x176 [(44,.dc 0x18c61d773589e1b02b)]),(1,.ds 0xe [(44,.c 0 0x200204007102 0x1100020885102 0x3302024002040)])]),(44,.s 3 0x12050085142 0x1101280080400 0x31090d4807522 [(27,.s 0 0x218085140 0x280c048882060 0x39050d0007500 [(45,.ds 0x16e1b847 [(12,.c 0 0x101298000440 0x2200008880460 0x2b050d0001020)])]),(38,.ds 0x4d4bc [(26,.c 1 0x1500084007402 0x3404000001122 0x2106090084560)]),(47,.c 3 0x1b004882060 0x300290084000 0x709094807122)]),(14,.s 3 0x413091090042 0x42000005882020 0x424412d4c16022 [(27,.s 0 0x2004250402260 0x1801090882240 0x38050c8414020 [(54,.ds 0x6d57e4dd263f8f7394dc2dc4e [(16,.dc 0x17f2184f)])]),(38,.c 5 0x403090814022 0x40000005882260 0x405091090242),(9,.s 4 0x42002004804020 0x4412d0010002 0x42401094890262 [(22,.c 4 0x12000080240 0x140401094000000 0x100401090484222),(40,.c 0 0x40001294814022 0x38100d0014002 0x43801044880260)])]),(9,.ds 0x5f04c [(42,.c 1 0x2a49004811422 0x1c01080800422 0x3608094090240),(22,.s 1 0x80309c080640 0x42208010080260 0x43e0b080401422 [(40,.c 0 0x43200004401022 0x1811080401402 0x42a01094080660)]),(10,.ds 0x55 [(40,.dc 0x63d6f50d26394be274561340c),(12,.ds 0x67 [(36,.c 4 0x100004000080240 0x600248001000 0x601240090662),(31,.dc 0x3f4df)])]),(12,.ds 0x67 [(36,.c 1 0x42a04240011022 0x805040081202 0x2611008090260),(31,.dc 0x51cfd37c641340c)])]),(47,.s 3 0x812009881142 0x1291890000 0x42a0909c013122 [(42,.c 0 0x3a09084012022 0x1841080881102 0x2648014013160),(22,.s 1 0x4041201c081140 0x1803090080042 0x3e11088403122 [(39,.c 0 0x43408000403022 0x1c00008481102 0x4280a098002160)])]),(10,.ds 0x55 [(40,.s 0 0x20002d0080542 0x3010080411440 0x41001054c93122 [(45,.c 3 0x10000c92060 0x1001280880400 0x10010d0413522)]),(8,.ds 0x44 [(22,.s 0 0x1400008400442 0x4260800c082060 0x4320a094402522 [(36,.dc 0x18d5b927154440d40c)]),(48,.c 4 0xe009000440 0x40240204012020 0x20205d092562)])]),(8,.ds 0x44 [(22,.s 0 0x1002090400042 0x4220a094082060 0x4361800c402122 [(36,.c 0 0x600008480102 0x40011008080122 0x42601000402060)]),(48,.c 0 0x4160800c012022 0x1454249010102 0x4024e254082160)])]
private def c5_6 : Cert := .s 1 0x424482d4802060 0x500190414c40 0x4290c024c56f20 [(36,.s 1 0x42140201407840 0x2804160042340 0xd05061555b00 [(10,.s 1 0x40140201540640 0x400141041340 0x541040613520 [(38,.c 1 0x42105000003520 0x2404000110120 0x40501001150640),(49,.c 1 0x2441240010440 0x2100101401440 0x501001711300)]),(21,.dc 0x6d1273c8ec2bc951bc440d42c),(5,.dc 0x941302f)]),(24,.ds 0x1b23d4c728886 [(12,.ds 0x25c65 [(21,.c 0 0x42000205040460 0x81a1240440 0x424000d4201020)]),(21,.s 0 0x251004d40 0x14081a1040c40 0x34000d4246120 [(54,.c 4 0x8101004c40 0x40000194200000 0xf1240d40)]),(48,.ds 0x185 [(8,.c 1 0x4180c264112020 0x408114012120 0x1c04071000d40)])]),(37,.s 5 0x80e060840360 0x40008004d13820 0x804360453b00 [(14,.c 4 0x1006160040240 0x40100300514000 0x1904064e56220),(10,.s 4 0xa104802060 0x40004340140300 0x10c044c52720 [(12,.s 3 0x40a100411040 0xc340040200 0x404044c51620 [(20,.c 1 0x10c044401220 0x404140d00020 0x50a004900640),(21,.c 0 0x40100304000640 0x408140c40260 0x40502044641400)]),(21,.c 4 0x2100200340 0x1100340440400 0x41108004e42720)]),(21,.s 4 0x2104a00060 0x40000340403800 0x108064e43a20 [(8,.c 3 0xa124002840 0x1408360440000 0x1400044642920)]),(44,.c 4 0x102100001840 0x804360140100 0x90c064843920)]),(20,.ds 0x1573d4a2 [(12,.c 1 0x2908124900620 0x2844044c01420 0x54c1f0401240),(48,.ds 0x185 [(8,.c 4 0x14c100400c00 0x114102040 0x940070402d60)])]),(12,.ds 0x62 [(33,.c 0 0x100224050640 0x2808020a40260 0x2d00014211400),(21,.ds 0x2b497 [(29,.c 0 0x2000084a40260 0x401400a0040240 0x42540004e01020)])]),(48,.ds 0x185 [(8,.s 1 0x40444254402040 0x1500130010440 0x1944260610520 [(39,.ds 0x1b65493e428f22dc6e [(11,.c 1 0x40948200210120 0x1c00040600120 0x1508050410840)]),(11,.c 1 0x40944204210920 0x1c04040600120 0x1500074410840)]),(21,.c 4 0x130200240 0x140340404c00 0x40108034c06e60)]),(21,.ds 0xe52b494 [(29,.c 0 0x540280444840 0x424000a4842060 0x42140004e06b20)])]
private def c5_7 : Cert := .s 0 0x1000021114cc40 0x5220813400a860 0x42a04005347522 [(31,.s 1 0x5000008411ec42 0x1080406000a960 0x8040e1235522 [(39,.ds 0x17e4fc87 [(8,.s 1 0x40008001110c62 0x1000004100ac40 0x1108080c021a122 [(17,.ds 0x2305f [(10,.c 0 0x40000080110502 0x100080c0012422 0x50000041122160)])]),(30,.c 1 0x50008040112822 0x8001231022 0x100000c122bc40)]),(45,.ds 0x16d [(21,.c 1 0x2000c1203102 0x400000a0200522 0x50200021008c60),(12,.c 0 0xa04060111002 0x50804061001022 0x50200080118460)])]),(30,.s 1 0x4100000522bc40 0x9100118c42 0x3009041375102 [(52,.c 0 0x208044115102 0x11001040225102 0x1209005370440),(5,.s 1 0x208044155120 0x1209104230020 0x1001001364d40 [(15,.c 1 0x1001040229120 0x208104330120 0x1209005158040)]),(45,.c 1 0x1201041353002 0x43001100210102 0x42200001148d40)]),(36,.ds 0x49c8f [(49,.dc 0x18c5b88c21c7f17c57),(45,.ds 0x1a75b854 [(16,.c 0 0x40a04200003122 0x10805120019902 0x5020100105ac60)]),(16,.c 0 0x40805220023122 0x1080412001dd02 0x4000100107ec60)]),(48,.ds 0x185 [(16,.s 1 0x5180021100ac40 0x1000413000a942 0x1a0c121014522 [(26,.s 0 0x40000211024160 0x11800121020442 0x4180003401ed22 [(38,.c 1 0x41004005022122 0x4000014522 0x1100001103cc40)]),(17,.ds 0x17f40c8e [(10,.c 0 0x51000200010522 0x100c101010402 0x5000c110022160)])]),(17,.ds 0x8f1b047 [(26,.c 1 0x1804025020122 0x40804320104522 0x5100021112ec40)]),(8,.c 0 0x40a04204300122 0x180c121200522 0x5120001510ac40)]),(16,.ds 0x87 [(54,.s 0 0x40200001060440 0x80c121041542 0x40a0401003d902 [(26,.c 1 0x804024059d02 0x40804130044102 0x4000001503cc40)]),(17,.ds 0x69c8c [(11,.dc 0x2545e),(15,.c 0 0x2804204050122 0x80c121061102 0x2000015039060)])]),(17,.ds 0x8f [(26,.s 1 0x42000201127840 0x2804120022162 0x80402504dd22 [(52,.c 0 0x214145502 0x10804030005102 0x804025160440),(28,.ds 0xe4 [(49,.c 0 0x21410dc02 0x2804110005902 0x2804005128540)])])])]
private def c5_8 : Cert := .s 0 0x5200121083a920 0x4300c160c21120 0x1100505845bc40 [(31,.ds 0x5fcfc3bcbb2d8ac1302b [(54,.s 3 0x8080a28340 0x80c060801000 0x8040e8231f00 [(22,.dc 0x5f4ec2dc5f)]),(44,.s 0 0x8308d40 0x80c06080bc60 0xb040e8323100 [(52,.ds 0x1a3 [(39,.ds 0x5f93f29c66 [(30,.dc 0x1a75993b3f0dd2b4a523845)])])]),(20,.s 2 0xc8523000 0x80c0a0800320 0x80406042bf40 [(52,.ds 0x68d6e3f8f73b4b419c4e [(39,.c 0 0x100000c0420240 0x8080120640 0x10800048501500)]),(45,.c 1 0x804068c03920 0xa04060100320 0x200080d0ae40)]),(45,.ds 0x5b047 [(21,.c 0 0x6040ac40 0x102000a0800660 0x2000c860bb00)])]),(21,.ds 0xac [(54,.s 4 0x100c08c40 0x168041100 0x1070e48f00 [(39,.c 1 0x1000048449c40 0x40008000008c40 0x41008050640300),(48,.dc 0x614e7)]),(9,.s 0 0x2200270440240 0x10009130800260 0x3209048e41020 [(11,.dc 0x13b17c2b),(10,.ds 0x57 [(39,.c 0 0x1000208040640 0x12008040440260 0x13000058601400)])]),(44,.ds 0x167 [(30,.c 4 0x10009100008840 0x1000148043400 0x13000008a48d60),(45,.ds 0x16f [(12,.c 3 0x10001010a09020 0x10100320800020 0x100138241440),(48,.c 0 0x1030021000a840 0x1100013800ac40 0x1300008a00520)])]),(45,.ds 0x16f [(12,.dc 0x18f390be1902f),(48,.c 0 0x1020025040a840 0x1100013800ac40 0x1200248e00520)])]),(47,.s 0 0x10800218048940 0x11108110419840 0x43900008c73120 [(9,.s 0 0x2200210430260 0x50009110920240 0x43a09008d50020 [(11,.ds 0x6d93b39cdc2ec8e21c5c1342b [(22,.dc 0x1b7)]),(12,.ds 0x65 [(18,.ds 0x94 [(17,.dc 0x6d9a65fd3b498df2f8b525c85),(28,.ds 0xe6 [(22,.dc 0xb7)])])])]),(20,.c 4 0x1000911000a840 0x1100108521000 0x13900010c2b960),(36,.c 3 0x10100100419840 0x10001300022020 0x901008473920),(45,.c 1 0x42b00200c40120 0x3800108811120 0x1130001845b840)]),(44,.s 0 0x1000021814ac40 0x1110813002b840 0x3104048161520 [(36,.s 1 0x1000120814ac40 0x2004168040560 0x1210506002b920 [(45,.ds 0x16d [(12,.c 4 0x2004160048040 0x308101400 0x12005260140420)])]),(23,.s 5 0x1000005080b860 0x13000028940420 0x3004370043c00 [(17,.c 2 0x1104308121000 0x1000435080a820 0x310007006bc40)]),(45,.c 1 0x3104068041520 0x2204360100120 0x1130021014ac40)]),(20,.s 0 0x58021d40 0x9128108e40 0x12001050d2b320 [(38,.s 0 0x1018108e40 0x12200008822c60 0x220501012b320 [(48,.dc 0x1875b937374a52387c1b82b)]),(48,.s 0 0x11000100408c40 0x10208170022a60 0x120005852a700 [(23,.dc 0x68d033d8ee370bd1f4541382f)]),(45,.c 1 0x2200078503320 0x112201140c02020 0x110001030908f40)]),(9,.s 0 0x3004250460240 0x50009130820260 0x53005048c51820 [(10,.ds 0x55 [(45,.ds 0x6156e [(38,.c 1 0x41005008841620 0x42201000810420 0x13204010050240),(12,.c 0 0x40001210800660 0x12200150440240 0x42201048c51420)]),(12,.ds 0x6d98f4dd263dcbe2dc971582e [(52,.c 0 0x1218060640 0x10008008850440 0x10005050431200)])]),(45,.ds 0x16e [(38,.c 1 0x3204008051220 0x42201000810020 0x51005010840a40),(48,.dc 0x1a35bd043b0e72ec2b)])]),(45,.ds 0x16c [(23,.ds 0x3bcbb [(32,.c 0 0x200050048440 0x4200010084a460 0x43200058813020)]),(8,.s 1 0x40200248442440 0x10001118058c40 0x12205270418920 [(48,.c 0 0x1000208418c40 0x50200118002c60 0x4120407041a120)])])]
private def c5_9 : Cert := .ds 0xa7 [(47,.ds 0x17d5988e [(5,.s 4 0x12190020340 0x140100501800 0x149094c21b20 [(15,.ds 0x4b87a [(45,.c 4 0x1801180008040 0x42110101100 0x1803090d00120)]),(45,.ds 0x16e [(8,.c 4 0x152100400840 0x1801180100000 0x1941090400920)])]),(9,.s 4 0x1b100800042 0x40104501800 0x249090c21a02 [(52,.c 0 0x1809004101202 0x11a40000c21002 0x24b094520240)]),(45,.ds 0x5b80f [(12,.c 3 0x10150100409040 0x10202190000000 0x343090d01002),(48,.c 0 0x1940000c00102 0x10a12110900102 0x134201050a840)]),(1,.ds 0xf [(26,.c 4 0x152100421040 0x1000010410a800 0x1014009042b902)])]),(9,.s 0 0x3090820c42 0x105e1f0421040 0x1245044d01e02 [(52,.ds 0x68d3d [(29,.c 0 0x1001024101202 0x11240020c21002 0x243084520240)]),(49,.c 3 0x10005c130020240 0x9124900400 0x1054d21e42),(5,.ds 0x2e [(11,.ds 0x2385c [(31,.dc 0x559473d8ef2ecb62305e1302b)])])]),(44,.s 4 0x312190020040 0xc160003022 0x30d0b4928422 [(52,.c 0 0x20c064101102 0x11105060801502 0x130b094120440),(11,.s 4 0x16060000162 0x300090120000 0x3050f4820922 [(39,.c 0 0x100010100902 0x1008050100122 0x31020c0020840)]),(8,.ds 0x47 [(39,.c 0 0x1100000120102 0x805010a122 0x31020d002a440)])]),(5,.ds 0x2b [(40,.c 5 0x10050821160 0x1001084900420 0x10010d0421d00),(32,.c 4 0x3104908440 0x240100401000 0x241054d28520),(45,.ds 0x16d [(8,.c 1 0x10050e0108520 0x244060400120 0x1243090408c40)])]),(45,.ds 0x5b40f [(8,.ds 0x46 [(22,.c 0 0x2200030502102 0x1110111b0108102 0x10320308040ac40),(48,.c 0 0x1044040000502 0x1212130100402 0x1024605010a940)])]),(1,.ds 0xe [(42,.c 0 0x1000101490a902 0x1048130121102 0x1304108482bc40)])]
private def c5_10 : Cert := .ds 0x17d5988e [(9,.s 4 0x12100411842 0x40049304800020 0x40209094c31a22 [(52,.c 3 0x1020a004840240 0x11040200c21000 0x1249094471202),(18,.s 4 0x12100c20060 0x40040310011802 0x208014c71a22 [(36,.dc 0x498b7)])]),(18,.ds 0x2540d [(37,.s 0 0x30a204060040 0x10002100433840 0xb08004c53922 [(54,.c 1 0x40a08004841102 0x800100c58902 0x4020a004438840),(15,.c 3 0xa100029140 0x808304840000 0x802004c71122)]),(45,.c 3 0x1001111001a060 0x10040300401800 0x841010c53922),(16,.s 0 0x10059842 0x40058300068140 0x40841214833922 [(52,.c 0 0x10801204011102 0x848000841102 0x10041014070040)])]),(45,.s 4 0x212190018040 0x40840300001102 0x12a02090c13122 [(11,.c 3 0x1052000c00060 0x2800280800120 0x3841090410902),(36,.dc 0x18e494b6)]),(16,.ds 0x18f6157f4b9252146f1180d [(54,.c 0 0x1801004019802 0x41818100801102 0x40003094838940)]),(1,.ds 0xd [(37,.c 3 0x1000a10480a840 0x1008300420000 0x11800004c2b902),(49,.c 3 0x158100420040 0x19304808800 0x141014c29902)])]
private def c5_11 : Cert := .ds 0x5b485 [(8,.s 1 0x4224020041ac60 0x2190208d40 0x32060f0652122 [(52,.c 3 0x11042000440440 0x10004260000100 0x10450f0650502),(40,.ds 0x61d4549cf6390871b0571140f [(21,.ds 0 [(10,.c 0 0x12012c0602022 0x41011090200102 0x42200050442560)])]),(36,.c 1 0x42244260452122 0x100005160240102 0x10220100061ac60)]),(9,.s 3 0x111054040c01022 0x10003290a10020 0x10071f0611242 [(11,.ds 0x1322545e [(48,.ds 0x61ce5 [(37,.c 1 0x40200200e10022 0x1004060a00222 0x1206060410a40)])]),(18,.ds 0x95 [(32,.c 1 0x40240040c01422 0x3110e10422 0x40203010250240),(10,.ds 0x57 [(21,.c 3 0x10013010a00260 0x10040240c01020 0x41050641602),(28,.dc 0x132398b7)])]),(10,.s 5 0x11012000c10462 0x100410d0a01220 0x1005390610602 [(56,.c 0 0x1200250411202 0x1001100c11022 0x22030d0800660)])]),(18,.ds 0x96 [(21,.s 0 0x210209c42 0x250160448c40 0x50241050e43022 [(37,.c 3 0x10002040e03820 0x10000200848460 0x16044bc42)]),(12,.s 0 0x202210058440 0x50011120848460 0x50247050c11020 [(1,.ds 0xd [(42,.dc 0x15639485)])]),(1,.ds 0xe [(42,.dc 0x1552f887)])]),(21,.s 5 0x13020e00422 0x1005007000b840 0x10000390c0ac62 [(48,.c 3 0x1001213020a840 0x1050360000000 0x11040050c0ac62)]),(1,.ds 0xe [(42,.c 0 0x1041000801c02 0x22011a0810c02 0x1324009001b040)])]
private def c5_12 : Cert := .ds 0x25865 [(9,.ds 0x8c2144c [(52,.ds 0x1a7 [(10,.s 0 0x44240021240 0x10003010230240 0x47050e51402 [(39,.c 0 0x40250631002 0x10008010251202 0x4a240460640),(26,.ds 0x354b6 [(1,.ds 0xe [(42,.dc 0x157)])])]),(1,.ds 0xd [(37,.c 0 0x4244611002 0x1000c060c41202 0xa024270240)])]),(11,.ds 0x5d [(21,.ds 0x1552bc0e [(54,.dc 0x498f4394d62d0ae2504e0d40c)]),(1,.ds 0xd [(37,.c 0 0x140004244c40002 0xe060450802 0x140002004830a40)])]),(1,.ds 0xd [(37,.c 0 0x40004244c40402 0xe160651002 0x40002004a31640)])]),(16,.ds 0x21446 [(1,.ds 0xd [(37,.s 0 0x6260051102 0x5000c164842102 0x5000200481bc40 [(17,.s 3 0xa120023040 0x8324018c00 0x404407bd02 [(23,.c 0 0x40004260823002 0x10006160011802 0x4000200087ac40)])]),(17,.s 0 0x40250031902 0x50019134813802 0x5004124486a540 [(38,.c 0 0x5004019d02 0x50004010823102 0x4000101407ac40)])]),(17,.ds 0x1a74b08c1f46f17455 [(12,.ds 0x12d438e52508e1f054 [(38,.c 1 0x50001004819420 0x50005004840020 0x6010078440)])])]),(1,.ds 0xe [(42,.dc 0x1552bc56)])]
private def c5_13 : Cert := .ds 0x53d2e1581e03005 [(25,.ds 0x19b338c313846 [(37,.c 4 0x2002200308 0x10020040c03800 0x10020002c40f0b),(48,.c 0 0x10060050402c01 0x11000051a02803 0x106000260070a),(12,.c 1 0x410d1641403 0x12020001c40401 0x12021092a0020a),(18,.c 0 0x10060050442c01 0x18001051a02803 0x61002e4070a),(10,.c 2 0x600d2200308 0x800100380040a 0x12001090e02703)]),(48,.s 0 0x42011000709 0x101813820030a 0x11062049602c03 [(23,.c 0 0x1042008200c03 0x10052170002e01 0x1000078a0220a),(26,.c 0 0x1000044602202 0x11052141400c02 0x42035202f08)]),(51,.s 0 0x1044c4040b 0x805302d800408 0x80420d9640303 [(41,.c 0 0x2020090240403 0x80000b1202203 0x2032028042708),(49,.ds 0x18e [(1,.dc 0x6798f558ed35cc32b0570740c)]),(13,.s 0 0x1207800010b 0x8052009440508 0x41074e42403 [(31,.c 0 0xc0602103 0x8050069402001 0x804008da0050a)])]),(12,.s 0 0x907400020b 0x12039104c40608 0x2022079e41403 [(42,.c 1 0x2040084a41403 0x10001190040403 0x12009034a00208),(31,.c 0 0xc0601203 0x100380a4a00201 0x1002004dc0140a)]),(9,.ds 0x4c [(1,.s 3 0x5a124800408 0x91b0200200 0x210d4e4060a [(11,.ds 0x5d [(18,.c 0 0x61040e40002 0x1b030a00802 0x62054440a08)])]),(18,.dc 0x2545f)]),(8,.s 0 0x209920050a 0x5a169440409 0x100610d4642903 [(49,.ds 0x18f [(42,.dc 0x155490d4)])]),(18,.dc 0x2545f)]
private def d5_0 : D1Cert := .o 3 0x5240041cc00 0x82804400202020 0x8280400263ecec [(44,0x500000008080,c5_0),(24,0x9002020,c5_1),(19,0x60180000,.s 0 0x4004248024d 0x252070494001 0xa0241201464e [(38,.c 3 0x640000410c 0x80400010402 0x8201009474f),(43,.s 1 0x400d0072080201 0x2202050084205 0x2a92422004406 [(3,.ds 0x1f [(49,.ds 0x18e [(40,.c 0 0x2080050080201 0x810450080603 0x2a8040000440a)])])]),(54,.ds 0x1b7 [(8,.s 0 0x50490503 0x12450080144 0x40012022410447 [(47,.dc 0x17f5b9434b1171143403c04),(45,.c 0 0x40000430010502 0x200440490402 0x40212070400144)]),(37,.c 0 0x800060414603 0x40a00462000201 0x40202002494446),(16,.c 0 0x800460010603 0x40a00070084201 0x40210412014446)]),(8,.s 1 0x5205208014c 0x2202010490101 0x2a1040241044f [(29,.dc 0x3b814)]),(49,.ds 0x18f [(28,.c 1 0x840410080643 0x2200010494241 0x2a1040241440e)])]),(43,0x280000004040,.ds 0x16d5784d03807 [(14,.ds 0x25872 [(40,.c 0 0x6880000240003 0x4481001020400b 0x4208041006420c),(28,.ds 0xe6 [(18,.ds 0x97 [(21,.dc 0x15f394ce2b44e0781603405)])])]),(18,.ds 0x96 [(11,.c 1 0x1400d6010040801 0x100814400240003 0xa82412220a0e),(28,.s 3 0x54054410000001 0x20040202020c 0x5428001206060f [(21,.c 3 0x25040200020c 0x80400040400 0x28001224060f)])]),(28,.ds 0xe6 [(10,.c 3 0x10025440202020c 0x40000400000400 0x4420001222060f)])]),(1,0x202,.ds 0x4d1140e [(18,.ds 0x97 [(21,.ds 0x15751caa [(28,.c 0 0x40400600c02 0x5001041020000a 0x40040012440f0c)]),(28,.s 3 0x40054410020008 0x402040304 0x40000012470f0e [(52,.c 0 0x44010450002 0x10800410010402 0x84440246070c)])]),(28,.s 3 0x184054410200000 0x40202030c 0x184000012630f0e [(47,.dc 0x6d9a6)])]),(0,0x101,.ds 0x11406 [(18,.ds 0x97 [(21,.c 3 0x1040220010c 0x2410000800 0x52012440d0d),(28,.s 3 0x10014410010800 0x40202010c 0x10040012470d0d [(54,.c 0 0x40000010430c01 0x14402410c01 0x40814012060104)])]),(28,.ds 0xe5 [(25,.c 1 0x42840400610401 0x16000010410c01 0x1480041220090c),(2,.c 3 0x100054400020104 0x84000410200000 0x84000010630d05)])]),(18,0x10040000,.ds 0x97 [(21,.dc 0x1565152f39caa2585f),(28,.s 3 0x10014410010800 0x40202000c 0x10040012470c0c [(54,.c 0 0x40800010060004 0x814402040004 0x40014012430c00)])])]
private def d5_1_ch0 : List (Nat × Cert) := [(50,c5_2),(25,c5_3),(51,c5_4),(19,c5_5),(46,c5_6),(24,c5_7),(14,.s 0 0x52002294822060 0x10561f0460040 0x5304404cd56022 [(21,.s 4 0x12190004042 0x1140360040200 0x11010b4a46222 [(22,.c 4 0x1013180200240 0x13c002020 0x10010b0646222),(27,.ds 0x1663dcdb [(33,.c 0 0x1001208240240 0x12000028842060 0x3101030206220)])]),(36,.ds 0x4984c [(44,.c 0 0x101208144002 0x10814168144022 0x2905060022060),(49,.dc 0x18c5f84e),(47,.c 4 0x11100022240 0x50040300410020 0x10001008576222)]),(44,.s 1 0x1816268140042 0x1201210c802060 0x139040f4846022 [(17,.ds 0x8c [(40,.c 1 0x11002d0124022 0x2800054806022 0x3910084862040),(27,.c 0 0x3804270022040 0x10100190822060 0x39041e8144000)])]),(47,.ds 0x68d7e [(54,.c 1 0x41800094054202 0x190c34002 0x1812008c60240),(9,.ds 0x4c [(37,.dc 0x4b40f)])]),(9,.ds 0x4c [(37,.dc 0x4b40f)])]),(27,c5_8),(20,c5_9),(47,c5_10),(44,.s 0 0x10005204a0a922 0x11c130221122 0x1210109486bc40 [(37,.ds 0x61d2d [(30,.s 1 0x2040803d62 0x1002100220c40 0x1308004a60122 [(52,.c 0 0x308044041102 0x11000040a21102 0x130a004260440),(15,.dc 0xae2307f)]),(45,.s 4 0x1102120040440 0x4100203122 0x11104020a48d22 [(33,.c 0 0x1100220241502 0x10202000a01122 0x130202004ac40)]),(18,.c 0 0x104324040502 0xe120a21122 0x1010200426bc40)]),(48,.s 0 0x1010021400ac40 0x1001c17000a162 0x1104044220d22 [(23,.c 0 0x1304270020002 0x11014160a02022 0x300010a2ac60),(45,.c 0 0x1104200200522 0x214170200122 0x1130005000ac40)]),(30,.s 4 0x10100a28160 0x1140003c02 0x309004a60d22 [(31,.ds 0xff [(11,.c 0 0x100004a00922 0x218040a00122 0x3000c4020840)])]),(45,.ds 0x16f [(12,.c 3 0x12001080848460 0x10014320800020 0x20141b0241442)])]),(45,c5_11)]
private def d5_1_ch1 : List (Nat × Cert) := [(18,c5_12),(9,.s 0 0x52000294820260 0x191b0030e42 0x53045044c11c22 [(37,.ds 0x4bc0d [(21,.c 0 0x1000244601202 0x51008160c01022 0x50002004a00e60)]),(21,.s 0 0x402d0401a40 0x520181b4800260 0x53041044e01822 [(10,.ds 0x57 [(52,.c 0 0x9214201202 0x11040050e01002 0x10490c4400640)])])]),(16,.s 0 0x43001284810422 0x105b1a0031502 0x5204201482b960 [(38,.c 0 0x1100500401b802 0x41004010821122 0x5200309403ad60),(30,.c 0 0x1100104401b802 0x41018140821122 0x5200308483ad60)]),(1,.ds 0xe [(42,.dc 0x63d55498fe2b865)])]
private def d5_1 : D1Cert := .plain (.s 0 0x1104425040b840 0x5001913480ac60 0x430470c4e21520 (d5_1_ch0 ++ d5_1_ch1))
private def d5_2 : D1Cert := .o 0 0x29003299201010 0x5201b1b4a02020 0x7b06004dc03830 [(3,0x808,c5_13),(25,0x2400000,.s 4 0x3002240304 0x60241400411 0x52000003c42735 [(31,.s 1 0x600c2200307 0x28000081201013 0x78000003803334 [(22,.ds 0x6c8b5 [(10,.ds 0x1a855 [(52,.dc 0x6a9a718825)])]),(10,.ds 0x55 [(13,.c 1 0x280600c1000413 0x80a02403 0x28000003a02114),(52,.dc 0x1ad69d4f314bf18825)])]),(12,.s 1 0x62250601403 0x52002010a01020 0x52000202c40627 [(24,.dc 0x6352739cc4),(36,.c 0 0x42001200200403 0x52040040401421 0x41042641206)]),(28,.s 0 0x52000010a02023 0x8060211600413 0x52060202c42724 [(53,.dc 0x6b9a3634c72ec6c1584c0ac0e),(48,.c 0 0x50060200402421 0x40040211a00503 0x11020012602326)]),(1,.s 4 0x29003001200210 0x2040242002004 0x2b020003c42616 [(8,.c 4 0x3002240104 0x9060041402010 0x29040203440516)])]),(18,0x40000,.s 0 0x8042249041314 0x10039164842324 0x1806301da03033 [(53,.ds 0x6b856 [(42,.c 0 0x20040030040403 0x49004a42621 0x30001134202306)]),(54,.ds 0x6dc57 [(41,.c 0 0x20001240613 0x48000131200211 0x40032038041506)]),(10,.ds 0x56 [(51,.ds 0x19b [(40,.c 0 0x21204a02623 0x8010014202201 0x8021050840526)]),(12,.ds 0x65 [(0,.ds 0x4 [(2,.dc 0x5392d390dd314ac25815)])])])]),(0,0x303,.s 4 0x1130202201 0x72349001004 0x52012039803325 [(31,.s 0 0x50060000802421 0x48058029001405 0x18020089a03324 [(30,.c 0 0x38000049003001 0x50018040802421 0x68000089a01720),(53,.c 0 0x20050009000401 0x480a1200721 0x30010088a02304)]),(39,.c 3 0x4a040001124 0x21008209000420 0x21000059203705),(10,.ds 0x55 [(52,.c 1 0x63251200601 0x21002009001401 0x31001018a01304),(8,.c 1 0x42061250202421 0x6b000101000401 0x29013019202124)])]),(2,0x404,.s 0 0x21012229001414 0x1a03a10d803024 0x230290b4a02430 [(42,.c 1 0x1a048104803024 0x8009190200004 0x330010b4a02430),(54,.c 2 0x40021084800400 0x1a1b0200010 0x902301da01414)])]
private def d5_3 : D1Cert := .plain (.s 0 0x64249440412 0x1403d164cc0802 0x1604308d8a0d14 [(25,.s 1 0x40042203140714 0x10062041402c10 0x100210d2452b06 [(50,.ds 0x6558f5292f3fcf22d0871a857 [(23,.c 1 0x4042050810012 0x6000080840402 0x2002092052614)]),(49,.c 0 0x61250590802 0x2001011910412 0x2060042c80f04),(19,.s 1 0x60241c80512 0x3091410410 0x3092892306 [(54,.c 0 0x40021040c80402 0x220d1490012 0x40003092810704)]),(23,.c 1 0x40040202940612 0x2090950402 0x100020d2012a14)]),(54,.s 0 0x300d880c14 0x3d164cc0806 0x40026059460512 [(31,.s 0 0x40000084820704 0x300c14a0b14 0x4002c064c80c02 [(27,.ds 0x13e3acdd21455 [(38,.dc 0x6dd362ec9b17426)]),(16,.ds 0x85 [(38,.c 0 0x40000080030402 0x4081010712 0x400040048a0b04)])]),(9,.ds 0x2184c [(23,.ds 0x3d0e637cbd2508717c57 [(38,.c 1 0x40004008010e12 0x2018030c02 0x60108e0214)]),(11,.c 0 0x40024050460002 0x36068450812 0x4000b01c030a04)]),(16,.ds 0x86 [(24,.s 0 0x210440d0c02 0xd125010c10 0x4002c1700e0102 [(2,.ds 0x580f [(41,.dc 0x14f410ec17c57)])])])]),(20,.s 0 0x42019100710 0x10019134900b04 0x1206704dc02c14 [(31,.s 0 0x44049500410 0x1003802d902c00 0x100640c4c22b14 [(1,.ds 0xc [(24,.dc 0x13c4d0f73b0d630ca615823)])]),(1,.ds 0xc [(9,.ds 0x53936490e52f0b62345413425 [(37,.c 0 0x24060c00e12 0x10028104d00c02 0xe064120214),(49,.ds 0x18e [(42,.dc 0x15735816)])]),(17,.ds 0x8d [(38,.c 0 0x2010120502 0x2004001100412 0x12007014822904)])]),(17,.ds 0x8d [(38,.c 0 0x12003010022904 0x2006001820314 0x1000501c102e10)])]),(28,.s 2 0x1404430c002804 0x40143110a0310 0x10020014ce2f06 [(39,.s 3 0x2048001040014 0x201410c12 0x20080104f0f06 [(13,.c 0 0x40402094c0502 0x4008018090112 0x40011472414),(27,.c 0 0x2180e0314 0x140080080c0904 0x16000010430e10)]),(49,.s 2 0x400430c0a0304 0x6034301c00410 0x2020010cb0f06 [(42,.dc 0x548d7)]),(16,.ds 0x86 [(2,.ds 0x6954a428de3546d174560540e [(18,.ds 0x5e [(52,.c 0 0x64208050402 0x19030712 0x10064014860304),(13,.c 2 0x4024304822104 0x4054309040410 0x40018870506)])])])]),(13,.ds 0x12e2f49d21c6f [(50,.s 0 0x69044c22004 0x190a4842116 0x40620c9460102 [(10,.ds 0xc315c45 [(16,.ds 0x87 [(18,.ds 0x96 [(17,.s 0 0x4003008010502 0x39005850412 0x402a04c862104 [(42,.dc 0x157)])])])]),(16,.s 1 0x4063045822010 0x52009060114 0x401902c850106 [(31,.c 1 0x78069012012 0x4008024810002 0x405008d820114)])]),(31,.ds 0xbf27c8f2146c1544705c0d [(26,.c 0 0x440c0010502 0x100a14b0412 0x440454a2104)])]),(9,.s 0 0x3288030614 0x7d1e0460204 0x1406604ccd0c10 [(49,.s 0 0x12080b0e06 0x20391248a0204 0x206404cc10c12 [(50,.c 0 0x60048430402 0x4011028010612 0x6069044c20204)]),(1,.ds 0xf [(42,.c 0 0x48120050402 0x14008124890812 0x140410848e0e04)])]),(16,.ds 0x86 [(42,.c 0 0x410800b0502 0x140011a0010c12 0x160481048e0904),(24,.ds 0x3b8c3 [(32,.dc 0x499073d4d615023),(39,.c 0 0x14000280010c02 0x2008081050412 0x160080400e0904)])])])
private def d5_4 : D1Cert := .o 2 0x64000202120b0c 0x1c001100090c02 0x4504247070f [(40,0x50000000000,.s 0 0xa000200450c03 0x46011000140409 0x4c0010405b0b0e [(53,.dc 0x6b98d2d09f2548f2105c1380c)]),(29,0x60000000,.c 0 0x64000200510803 0x1a0000204d0903 0x6600122016030c),(49,0x2000000000000,.dc 0x18d)]
private def d5_5 : D1Cert := .o 1 0x60060280560704 0x1c0000900a0b04 0x1c07c1324c0c00 [(16,0x10000,.s 0 0x64202060304 0x181a2030707 0x1c0640900d0c03 [(53,.s 0 0x10000080090c07 0x1001c1220c0904 0x200140b2070703 [(42,.ds 0x55ceb [(25,.c 0 0x20000012010803 0x10040010090c03 0x20040082040704)])]),(54,.s 0 0x480000100a0904 0x801c1220c0a04 0x4000c0b2070703 [(41,.ds 0x53ceb [(25,.c 0 0x20010010c03 0x48000012090803 0x40020082040704)])])]),(0,0x3,.ds 0x6 [(41,.c 0 0x44020010100c01 0x5c0101321c0001 0x300a2060f04)])]
private def d5_6 : D1Cert := .o 0 0x60044242540009 0x5c1f0440301 0x7c000092180b08 [(41,0x8020000000000,.dc 0x19f65d4d3f046)]
private def orbs_5 : List (Nat × Nat × D1Cert) := [(34,0xc00000000,d5_0),(6,0x78000000c0c0,d5_1),(21,0x800000200000,d5_2),(4,0xd803030,d5_3),(36,0x3003000000000,d5_4),(2,0x30404,d5_5),(0,0x303,d5_6)]
set_option maxHeartbeats 8000000 in
private lemma modes_5_ok : checkModesOk5 l4_5 cands_5 modes_5 badCols_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_5_ok : checkVmCompatOk cands_5 0xff 0xff00 0x3f0000 0x7ffffc00000 0x180001c10300 0x60000e020003 0x800070000404 0x7f000f801c3838 0x3003090040000 0x19ce1c1222acc00 0x1e49e42407100cc 0xa92a9404805151 0x15255280900a2a2 compat_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_5_ok : checkCandsComplete l4_5 cands_5 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_5_ok : checkAutsOk5 l4_5 cands_5 auts_5 orbs_5 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_5_nodup : cands_5.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_5_ok : chkMode_5 2 (0x1ffffffffffffff - (0x1ffffffffffffff &&& foldOrbsD1 orbs_5 0)) 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_0_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 34) 0x1d6fd607b7fefef d5_0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_1_ch0_ok : checkChG chkMode_5 compat_5 0 0x1104425040b840 0x5001913480ac60 0x430470c4e21520 (1 <<< 6) 0x15ff5f3ffffff22 6 d5_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_1_ch1_ok : checkChG chkMode_5 compat_5 0 0x1104425040b840 0x5001913480ac60 0x430470c4e21520 (1 <<< 6) 0x15305f3f4e7bf22 6 d5_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb5_1_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 6) 0x15ff5f3ffffff22 d5_1 = true := by
  unfold d5_1; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb5_1_ch0_ok ?_
  rw [show peelCh 0x15ff5f3ffffff22 d5_1_ch0 = 0x15305f3f4e7bf22 by decide]
  exact orb5_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb5_2_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 21) 0x7b07b3ffc43f3f d5_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_3_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 4) 0x1d607f3ffdf2f06 d5_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_4_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 36) 0x1fe0543625f0f0f d5_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_5_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 2) 0x1fc07c3b25f0f03 d5_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb5_6_ok : checkD1Cert chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 (1 <<< 0) 0x1fc07c3f25c0b08 d5_6 = true := by decide
private lemma orbs_5_ok : checkOrbsG5 chkMode_5 compat_5 2 0x602c041cc00 0x7c000190180008 0x6401c03255cc08 0x1ffffffffffffff orbs_5 = true := by
  unfold orbs_5
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ffffffffffffff - (1 <<< 34)) &&& compat_5 34 = 0x1d6fd607b7fefef by decide]; exact orb5_0_ok
  rw [show 0x1ffffffffffffff - (0x1ffffffffffffff &&& 0xc00000000) = 0x1fffff3ffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1fffff3ffffffff - (1 <<< 6)) &&& compat_5 6 = 0x15ff5f3ffffff22 by decide]; exact orb5_1_ok
  rw [show 0x1fffff3ffffffff - (0x1fffff3ffffffff &&& 0x78000000c0c0) = 0x1ff87f3ffff3f3f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff87f3ffff3f3f - (1 <<< 21)) &&& compat_5 21 = 0x7b07b3ffc43f3f by decide]; exact orb5_2_ok
  rw [show 0x1ff87f3ffff3f3f - (0x1ff87f3ffff3f3f &&& 0x800000200000) = 0x1ff07f3ffdf3f3f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff07f3ffdf3f3f - (1 <<< 4)) &&& compat_5 4 = 0x1d607f3ffdf2f06 by decide]; exact orb5_3_ok
  rw [show 0x1ff07f3ffdf3f3f - (0x1ff07f3ffdf3f3f &&& 0xd803030) = 0x1ff07f3f25f0f0f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff07f3f25f0f0f - (1 <<< 36)) &&& compat_5 36 = 0x1fe0543625f0f0f by decide]; exact orb5_4_ok
  rw [show 0x1ff07f3f25f0f0f - (0x1ff07f3f25f0f0f &&& 0x3003000000000) = 0x1fc07c3f25f0f0f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1fc07c3f25f0f0f - (1 <<< 2)) &&& compat_5 2 = 0x1fc07c3b25f0f03 by decide]; exact orb5_5_ok
  rw [show 0x1fc07c3f25f0f0f - (0x1fc07c3f25f0f0f &&& 0x30404) = 0x1fc07c3f25c0b0b by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1fc07c3f25c0b0b - (1 <<< 0)) &&& compat_5 0 = 0x1fc07c3f25c0b08 by decide]; exact orb5_6_ok
  rw [show 0x1fc07c3f25c0b0b - (0x1fc07c3f25c0b0b &&& 0x303) = 0x1fc07c3f25c0808 by decide]
  rfl
private lemma solve_cls_5 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_5)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_5_ok vm_5_ok comp_5_ok auts_5_ok cands_5_nodup
    root_5_ok orbs_5_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7
private def l4_6 : List Nat := [0xf,0xf0,0x311,0x522,0x1a04]
private def cands_6 : List Nat := [0x821,0x1021,0x441,0x841,0x1041,0x481,0x881,0x1081,0xc01,0x1401,0x812,0x1012,0x242,0x842,0x1042,0x282,0x882,0x1082,0x414,0x144,0x444,0x184,0x484,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xc08,0x1408,0xc10,0x1410,0x940,0x1140,0x640,0xc40,0x1440,0x980,0x1180,0x680,0xc80,0x1480]
private def compat_6 (i : Nat) : Nat := (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 0xfffffff7fffeb4 else (if i < 2 then 0xffffffeffffd6c else 0xf8ffff7feffcc3)) else (if i < 5 then (if i < 4 then 0xfdbffeffffdea2 else 0xfb7ffdffffbd61) else (if i < 6 then 0x1fffefffbffc1b else 0xb7ffdffffefe16))) else (if i < 10 then (if i < 8 then 0x6fffbffffdfd0d else (if i < 9 then 0xbdebfffffffc92 else 0x7bd7fffffffc49)) else (if i < 12 then (if i < 11 then 0xffeffffefed3ff else 0xffdffffdfdb3ff) else (if i < 13 then 0xfeffffbfff0fff else 0xfdbffefffe8bf7)))) else (if i < 21 then (if i < 17 then (if i < 15 then 0xfb7ffdfffd87ef else (if i < 16 then 0xdffff7fffc6fff else 0xb7ffdffffc5bbf)) else (if i < 19 then (if i < 18 then 0x6fffbffffc377f else 0xffcfffff2bffff) else (if i < 20 then 0xff3fffdfc7ffff else 0xf8ffff7fa3fffb))) else (if i < 24 then (if i < 22 then 0xe7fffbff97ffff else (if i < 23 then 0x1fffefff8bffdf else 0xffc1ef7c7bffff)) else (if i < 26 then (if i < 25 then 0xffeb5ef47ffbff else 0xffd6bdec7ff7ff) else (if i < 27 then 0xfffdf7a3ffffff else 0xfffb5ee2fffffe))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i < 29 then 0xfff6bde1fffffd else (if i < 30 then 0xff3e781ff7ffff else 0xfefdf41bffefff)) else (if i < 33 then (if i < 32 then 0xf8f1ec1f6ffffb else 0xfdbb5c16ffdff7) else (if i < 34 then 0xfb76bc0dffbfef else 0xe7fe03dfdfffff))) else (if i < 38 then (if i < 36 then 0xdffd83bbff7fff else (if i < 37 then 0x1ff1837f3fffdf else 0xb7fb02f6feffbf)) else (if i < 40 then (if i < 39 then 0x6ff681edfdff7f else 0xf7ba5ad6ffffff) else (if i < 41 then 0xef7639cdffffff else 0xdef1e73b7fffff)))) else (if i < 49 then (if i < 45 then (if i < 43 then 0xbde14e767ffeff else (if i < 44 then 0x7bd0ad6d7ffdff else 0xbdcbfffe7bfaff)) else (if i < 47 then (if i < 46 then 0x7bc7fffd7bf5ff else 0xf53f7edff7dff7) else (if i < 48 then 0xeb3efddff7bfef else 0xd8fdff3fefeffb))) else (if i < 52 then (if i < 50 then 0xb8abfe7fefdef3 else (if i < 51 then 0x7857fd7fefbdeb else 0xa7bf5bffdeffbf)) else (if i < 54 then (if i < 53 then 0x677ebbffddff7f else 0x1efde7ffbf7fdf) else (if i < 55 then 0x15ebcfffbefe9f else 0xbd7afffbdfd5f))))))
private def modes_6 : List (List Nat) := [[0,0,1,2,2],[0,0,1,2,3],[0,1,2,3,1],[0,1,2,3,3],[0,1,2,3,4]]
private def badCols_6 : List (List Nat) := [[0xffffffffffffff,0x39f38c67ac9fff,0xffffffffffffff,0x0,0x0,0x0,0x0],[0xffffffffffffff,0x39f38c67ac9fff,0xffff94bcffff27,0xffffeb5f7fffdb,0x0,0x0,0x0],[0xfffffffffff,0xffffffffffffff,0x39f38c67ac9fff,0xffff94bcffff27,0x0,0x0,0x0],[0xfffffffffff,0xfff07ffffffcff,0x39f38c67ac9fff,0xffffffffffffff,0x0,0x0,0x0],[0xfffffffffff,0xfff07ffffffcff,0x39f38c67ac9fff,0xffff94bcffff27,0xffffeb5f7fffdb,0x0,0x0]]
private def auts_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,12,11],[8,1,5,10,9,2,11,12,0,4,3,6,7],[8,1,5,10,9,2,11,12,0,4,3,7,6],[8,1,5,10,9,2,12,11,0,4,3,6,7],[8,1,5,10,9,2,12,11,0,4,3,7,6]]
private def chkMode_6 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0x3fc00 0x7c0000 0xfffff800000 0x300003840c00 0x1c000003 0x7c003e018701c 0xf8007c006380e0 0x18c18420280000 0x21020844009000 0xe73e1080d40324 0x4a54a109012549 0x94a94212024a92 badCols_6 m U b0 b1 b2
private def c6_0 : Cert := .s 0 0x4200020493084d 0x19000400a01049 0xbb000404723c24 [(8,.s 0 0x1100a608311900 0xb0000400603500 0xa140a008daac00 [(51,.s 0 0x890008081a8900 0x20000a00488500 0x29000200d03c82 [(26,.c 0 0x89000000d03482 0x21000200108482 0x280002048a9900)]),(35,.s 0 0x1000a00590d02 0x800088080a0980 0x91008008b33482 [(46,.ds 0x177 [(27,.s 3 0x800100d00 0x11000208030080 0x11000808b21c82 [(22,.c 0 0x400200c30482 0x11400008801082 0x11000a08401d00)])])]),(7,.ds 0x3d [(15,.c 0 0x400204c8a480 0x100a00c102480 0x140a408b88900),(26,.c 0 0x20402200d12480 0x1408400803080 0x21008604681d00)]),(26,.ds 0xd7 [(53,.s 0 0x2040a0041a0902 0x2040b0d00 0x30408200a13402 [(34,.c 0 0x600913402 0x20400400180402 0x204000048a3900)]),(1,.ds 0xd [(17,.c 0 0x400200d22402 0x140a400803002 0x100a604681500)])]),(1,.ds 0xd [(17,.c 0 0x20400200ca2402 0x2100a008502402 0x140a408ba1100)])]),(37,.s 0 0x9200000482b083 0x1002000909807 0xb1002204520ca4 [(3,.s 0 0x30000200f08008 0x11002000a0100a 0xa10022040896a2 [(17,.dc 0x2d88a),(11,.s 2 0x200809002 0x800022001802a0 0x80000004e89aaa [(52,.dc 0x6b4d7)])]),(9,.s 0 0x20402204088201 0x34000041a0a00 0x33000200b2b801 [(22,.c 2 0x2004002600 0x4022004a0800 0x4000048abe01),(10,.c 2 0x2004280600 0x13002200120000 0x13000004ba9601)]),(46,.s 0 0x1002000b09c07 0x80400004829083 0xa1400204620ca4 [(52,.dc 0x6985f)]),(21,.c 0 0xa000220400a4a1 0x20000200a09003 0x83000004b23ca6),(19,.ds 0x9c [(12,.c 0 0x90002000881083 0xb0000200401421 0x22000204ca0ca6)])]),(7,.ds 0x5d11e2703c [(3,.s 0 0x40000e04780c08 0x400a18008 0x100880c999c80 [(51,.dc 0x1ac67c7c),(53,.c 0 0x600a11808 0x20008408200808 0x2000800c981480)]),(15,.s 0 0x42400204e82081 0x3400404002c80 0x1008408b88c05 [(51,.c 0 0x200000cd8a081 0x200888401 0xb000204002c84)]),(39,.c 0 0x41008200a91081 0x20000000e82401 0x23008804503c84),(27,.s 0 0x60400a00892c80 0x400008e03080 0x23000c08781c04 [(51,.c 0 0x23000808580c04 0xb000200000004 0x28000a00883c80)]),(0,.ds 0x7 [(51,.c 0 0x2000204c03081 0x20000800881c01 0x2b000804182c84)])]),(9,.s 0 0x48000608712640 0x2400c04202e08 0x4a400a048b8849 [(53,.s 2 0x18000000a01048 0x2081a0849 0x1800000cbb3e01 [(34,.ds 0x454d720c06 [(49,.c 0 0x20000200831441 0x2000400801841 0x2200060c080e00)]),(39,.s 0 0x220080041b0e00 0x204090641 0x30008200a03841 [(3,.c 0 0x30000200a01808 0x20008000120808 0x10008004bb1600)]),(49,.c 0 0x1a000200a21041 0x20000208000841 0x3800000ca91e00)]),(48,.s 0 0x59000e04602600 0x804002e49 0x19000400ab8849 [(46,.ds 0x5d056 [(27,.c 0 0x51000208c30040 0x400a10c40 0x11400c08228e00)]),(39,.s 3 0x40008200010240 0x4682c00 0x40000204ab8c49 [(35,.c 0 0x11008000e22809 0x50000200a10049 0x41008a000b0e40)]),(27,.c 2 0x8280848 0x40000200c38048 0xc08abae00)]),(52,.s 0 0x42408a0c40b208 0x8008199240 0x12400804992049 [(10,.c 0 0x42400a04c80049 0x10000000980441 0x1240880c109608),(11,.c 0 0x52000204813049 0x8008d01841 0x1240880c58aa08)]),(39,.s 0 0x40000204490e49 0x80041b8600 0x8000b2b849 [(49,.c 0 0x200eb0441 0x2000804880841 0x2008a04609e00),(35,.c 0 0x40000200e13049 0x8000920849 0x88007a3e00)]),(12,.ds 0x64 [(10,.c 0 0x42400a0c5a0009 0x80000089a1041 0xa400c04a01648)])]),(46,.ds 0x1743787c03007 [(6,.ds 0x175474b21f46415c0d [(55,.c 0 0x80400208808042 0x1400400a09002 0x1000e04301c44)]),(35,.c 0 0xc0400200e11023 0x11000008a21003 0x91400808520c24)]),(15,.s 2 0x2000204200848 0x91000600502444 0x13000404b88c0f [(5,.c 0 0x9008408988803 0x12000004a8a00b 0x1b008604302c28),(27,.c 0 0xc8000208c88042 0x12000400a8a00a 0x5b000600302c4c),(39,.ds 0x1a64fc5f [(10,.c 0 0x40008200d0804b 0x80000004880449 0x93008004388406)])]),(39,.s 2 0x100800012084c 0xe0000200412468 0xa1008000fa2c27 [(12,.s 0 0x52000204a3180d 0x10008000f01003 0xa20080045a0c2e [(6,.s 3 0x2008004120804 0x20000a00480402 0x220008049a1c46 [(21,.c 0 0xa0008000821042 0x20008200200402 0x2000a04b01c44)]),(35,.c 0 0xc0008200e11023 0x800b81c03 0x920088005a0c2c)]),(35,.ds 0x11c [(6,.c 1 0x80008000c22800 0x13000200a00044 0x130088003a0c06)]),(26,.ds 0xd7 [(53,.c 0 0x20000200892443 0x80009a0841 0x32008004322c0e)])]),(35,.s 0 0xd8000208e13040 0x13000000b23804 0x4b000a001b0847 [(3,.c 0 0xc9000208611022 0x9000800381c02 0x90000808da0c28),(5,.c 0 0x19000208b31003 0x13000808122001 0xa000800a83c22),(10,.dc 0x15404)]),(27,.s 2 0xa0000000402468 0x400002081b0848 0xa8000008fa3c22 [(2,.s 0 0xd8000608610044 0x38000400280c04 0x60000200893c42 [(17,.c 0 0x68000200c81042 0x20000400282402 0x8000408a23444)]),(34,.s 0 0x400002089b0848 0xa0000000c02468 0xa10004085a3c22 [(49,.dc 0x63464)])]),(19,.ds 0x2701e [(1,.ds 0xc [(6,.c 0 0x800000048a3842 0x20000200c03402 0x33000604480c44)])]),(1,.ds 0xf [(52,.c 0 0x41000200913042 0x20000000c03c22 0x33000004500c6c)])]
private def c6_1 : Cert := .s 0 0x3000418f05042 0x23018420208002 0x2401882480d654 [(47,.s 2 0x3000440100844 0x8000005c622440 0x3000414f0bc06 [(35,.c 3 0x8800100e04 0x80800008820040 0x800810f03c46),(9,.s 1 0x22800008928000 0x54e02440 0x2080841c60b600 [(48,.c 0 0x80001cc08840 0x1008004020840 0x1808400a2a600),(11,.c 0 0x22808018908040 0x800044c00840 0x2000844c60ba00)]),(39,.ds 0x13e [(49,.c 0 0x2000054629c02 0xa0008010009002 0xa0808044e00c40)])]),(46,.ds 0x1771700f [(55,.s 0 0x8000005c905040 0x1000400a05c44 0x81400c44208c06 [(4,.s 0 0x80400c0c200c10 0x400a09410 0x1410814909840 [(30,.dc 0x1473d4e72f8a71f85d)]),(40,.c 0 0x8040080880d042 0x400844208802 0x1010044b05c44)]),(52,.ds 0x690f4 [(11,.c 0 0x21400850508842 0x30400800809002 0x1500004c801a54)]),(17,.s 2 0x400054400040 0x4000c48120654 0x4400c14e01616 [(40,.c 1 0x400000cb20614 0x1010840801040 0x25410004601656)]),(30,.c 1 0x24400008c04800 0x10050908044 0x20410410708e16),(40,.dc 0x619745191f2f0ad1f07717c0c)]),(52,.ds 0x6900f [(30,.s 0 0x6008048108a54 0x20000050400c42 0x30008018c0a616 [(14,.c 1 0x12000008d04004 0x20000050880440 0x32008010188606),(19,.c 2 0x4008048000244 0x20000050482c40 0x24008008888e16)]),(13,.ds 0x2786c [(48,.c 1 0x14c82840 0x11000808800010 0x1100802c088a42),(11,.dc 0x6b1a74f0ee2fc7c1bc5e0900c)]),(19,.s 2 0x4000804000654 0x20008018404840 0x24008804c8ce16 [(12,.ds 0x65cb3278651784f09c17 [(53,.c 0 0x22000014080c52 0x30000000801412 0x1400800c881a44)])]),(11,.c 2 0x4000804000254 0x20008038500840 0x24008824809a16)]),(55,.s 1 0x83010438100004 0xc64080c40 0x3010814b87c04 [(39,.s 2 0x8040008054 0x2000854180c40 0x8804a8fc14 [(48,.c 0 0x8000081428a412 0x1008800008812 0x1008014a84c40),(1,.ds 0xd [(14,.ds 0x29873 [(49,.c 0 0x2000844288402 0x80008800088002 0x80008044a04440)])])]),(4,.ds 0x25 [(12,.c 1 0x80000428801040 0x2010c30100010 0x2010014b81c40),(13,.c 1 0x8000042080a010 0x1010c70100040 0x101001cb88850),(15,.dc 0x2bc7d)]),(15,.ds 0x7e [(48,.c 0 0x8000042088a402 0x42c204c02 0x101001ca8c840),(1,.ds 0xd [(14,.c 0 0x8000002888c042 0x64288402 0x2010444b04444)])]),(1,.ds 0xd [(14,.ds 0x27477 [(10,.ds 0x56 [(49,.c 0 0x82000c4c004402 0x2000c00a80002 0x80010064a80440)])])])]),(13,.ds 0x2786c [(48,.s 0 0x1010c10002252 0x101001c600840 0xc0cea8a12 [(29,.c 0 0x81ce02212 0x20a28012 0x100082402aa40),(39,.c 0 0x810e8a212 0x1008800028212 0x1008004aa0840)]),(30,.s 0 0x410e82252 0x4008008988044 0x4008448328a16 [(40,.c 0 0x489a8842 0x20010000c8a002 0x24010040602a54),(53,.c 0 0x20000058122842 0x20000010a82002 0x4008440a80a54)]),(17,.dc 0x115398d62f0b72988a),(11,.dc 0x454d62f05e)]),(17,.ds 0x2dc8a [(30,.c 1 0x22010410520400 0x4008448000254 0x24018018e80616),(28,.c 0 0x26008c20520614 0x4000c00a80614 0x21008030e81040),(19,.ds 0x9e [(12,.ds 0x64 [(49,.c 0 0x22018c00420612 0xc0c080612 0x2001800cc81040)])])]),(19,.s 0 0x81cc85c40 0x7000400805044 0x7008c04088e16 [(30,.s 4 0x20018050088042 0x448404654 0x20000410888616 [(11,.s 2 0x40808052 0x18458400044 0x20018400888816 [(9,.c 0 0x20018018c88040 0x2000400880840 0x22018440008a00)])]),(53,.s 0 0x600000c885840 0x8400805252 0x2001841c080e12 [(2,.dc 0x14705c0d)]),(40,.dc 0x65547474d51f072154360540c)]),(30,.c 1 0x24008008c04800 0x2010050908044 0x22018418708e16),(11,.ds 0x5c [(1,.ds 0xf [(40,.c 0 0x26000800909042 0x2000080c608802 0x101000ce01844)])])]
private def c6_2 : Cert := .s 0 0x43800410a19003 0xa1000400603423 0xa080000cd3ac24 [(8,.s 0 0x9000c5c301902 0xa0000844402d00 0xa9800400e1b402 [(17,.c 0 0x20800818f03402 0x9008400a03002 0x29808c44020500),(39,.c 0 0x80000054f13402 0x21008000a03802 0xa1808844408d00)]),(9,.s 2 0x844012600 0x858d28001 0x9000404a3b601 [(49,.s 0 0xa000c44221600 0x2000084c400e01 0x28800408e19801 [(39,.c 0 0x22800854608c01 0x20800800838001 0x8044e31e00),(28,.c 0 0x20800010c38401 0x2800c00808801 0x2a000c50601e00)]),(39,.c 0 0x61808810528801 0x20800800a0b001 0x1008044b33e00),(11,.dc 0x19c5d)]),(35,.s 0 0xc0800008e21023 0x10a13403 0x42800810512c24 [(48,.c 0 0x48800810a10003 0x1808808020801 0x89008008e22c22),(51,.dc 0x19c0bc06),(39,.ds 0x6fd3f3888f2086a [(10,.dc 0x62855)])]),(51,.dc 0x19c3d006),(30,.ds 0x4f4f4 [(34,.c 0 0xc0800048838003 0x20800010c0a421 0x62000450512c26)]),(39,.ds 0x13d [(26,.c 3 0x3008000200804 0x80000004532420 0x83000004e0bc27)])]
private def c6_3 : Cert := .s 0 0xa200fc19400030 0x3c200b8010 0xa009802b4b9061 [(51,.s 0 0xaa005004460430 0x8200844040811 0xa0291852409c21 [(27,.s 0 0xa20050084e0430 0x9000a449010 0xa8291042089c20 [(35,.c 2 0x10800441010 0x8828080a020010 0x82900224c1c20),(29,.c 0 0xa28400a069010 0x80001008048010 0xa8281022401c20)]),(24,.ds 0xc6 [(36,.c 1 0xa201054000800 0x10210a0010 0x82100640e9801),(29,.ds 0xef [(35,.c 0 0x82200021421821 0x8280030000801 0x88080811441030)]),(19,.ds 0x9e [(22,.c 0 0x22948100a9801 0x8200844080801 0x8090055409010)])]),(29,.ds 0xee [(36,.c 0 0xa200016009801 0x200022069001 0x8001024060c10)]),(19,.ds 0x9e [(22,.c 0 0xa2048440a8801 0x90812089001 0x8290056401c10)])]),(52,.s 2 0x202860040051 0x8281a098010 0x202810624d8c61 [(24,.ds 0x56d1e3bcd6310830dc07 [(15,.dc 0x36),(12,.ds 0x1945f [(53,.dc 0x6bc35)])]),(26,.ds 0x15e48cef354ce2cc9d25c66 [(53,.c 0 0x12282006011041 0x20280022081c41 0x320080240c0c10),(39,.c 3 0x8000058010 0x1004480c20 0x2800060d9c71)]),(39,.ds 0x4f52339c66 [(10,.c 2 0x20001840080420 0x8850448010 0x202890020c9471)]),(12,.c 0 0x32000038441c21 0x1028000a0d1041 0x20283822490c70)]),(21,.ds 0x16d2b497 [(40,.s 1 0x2011000061041 0xa0003809000030 0xa001004d241c61 [(15,.c 1 0x8000104c200c20 0x2013001008030 0x2210044248c41),(16,.s 0 0x220004d250010 0x20001809200811 0x20211844051821 [(55,.c 0 0x80000049211801 0x2010040200801 0x8201080d041010)]),(45,.ds 0x16d [(10,.c 0 0x22210040021461 0x20004c201041 0x2001380c200430)])]),(11,.s 0 0x2008f019209010 0x20008069048051 0x2080874241841 [(55,.c 0 0x8000a069011841 0x2000074200841 0x8200881d249010),(5,.c 1 0x2080034210820 0xe829008030 0x200804d249811),(16,.ds 0x87 [(0,.ds 0x6 [(28,.c 0 0x22009810041801 0x20001860010801 0x8061251010)])])]),(26,.ds 0x35054 [(36,.s 3 0x8020078000 0x201002001041 0x200026279451 [(24,.c 0 0x201020079041 0x2200004041041 0x2000025238010)]),(37,.c 0 0xa2280022029421 0x280006209001 0xa0002024240430),(6,.dc 0x6fdaf3b8c72b0962287e)]),(30,.s 0 0x208e01b220010 0xa000b009000430 0xa0281052240461 [(16,.dc 0xe221406),(15,.ds 0x7c [(37,.c 0 0x82200040048421 0x280012248001 0x80082052200430)])]),(6,.ds 0x6b08e15037 [(15,.c 0 0x8008d009208410 0x2000013200410 0x220803a048040)]),(10,.c 0 0xa2284032201421 0x28800a269001 0xa000b828068430)]),(45,.ds 0x5b4f5 [(40,.ds 0x51856 [(27,.c 0 0x222018080a8410 0x20001840010450 0x210048499060),(26,.c 0 0x22010001429421 0x210004099041 0x20203005490470),(24,.c 0 0x220118004a1021 0x20201840090041 0x210041419070)]),(26,.s 1 0x2200d420420020 0x3401009011 0x20208024499061 [(10,.c 0 0x22040240a8061 0x20a420089001 0x2000b404401470)]),(10,.ds 0x54 [(37,.dc 0x6b12d3d807)])]),(11,.s 0 0x2094010059051 0x3c00058810 0xa009bc09401861 [(29,.s 1 0xa0085030400021 0x2029049030 0xa200180c449801 [(6,.c 0 0xa0085019449010 0x2200080d008010 0x2000834441840),(16,.c 2 0x809001030 0x80085814050010 0x2000003d451821)]),(26,.s 2 0x2005090050 0x80097401041011 0x2001c4044d1861 [(15,.ds 0x4cc7f [(34,.c 0 0x2080004088861 0x80080001488001 0x80000405440870)])]),(30,.s 1 0x2005450040041 0x93401018010 0x20098048458861 [(55,.c 0 0x2010050018841 0x80000049080841 0x8001a4190d8010),(19,.ds 0x9f [(40,.c 0 0x20001049480861 0x2010040008841 0x220120090d8030)])]),(19,.ds 0x9f [(34,.c 0 0xa0080019481061 0x2080400001841 0xa20004010d8830)])]),(26,.s 1 0x2094422029001 0xa0003421400430 0xa0091006459461 [(39,.c 0 0xa20850024a0061 0x880020c9041 0xa0009004459430),(19,.ds 0x9d [(18,.c 0 0xa20940030a9421 0x90006059041 0xa00034050d0470)])]),(30,.s 0 0x200e049060051 0x9a01b018010 0xa0091052458461 [(34,.dc 0x114374c527c54),(19,.ds 0x9d [(22,.c 0 0x2094052400441 0x900020b8041 0xa0494b8410)])]),(10,.s 0 0x200fc18068010 0x93c02001051 0xa009802a469461 [(19,.ds 0x9d [(22,.c 0 0x9481a481441 0x2090002029041 0x200ec000a8410)])]),(18,.ds 0x94 [(36,.c 0 0x10200f9041 0x2010012041041 0x201803b0b8010)])]
private def c6_4 : Cert := .s 0 0x1409090a0d11 0x110011540410 0x82908125c1901 [(31,.s 0 0x110093423430 0x8300001040410 0x82108124c3921 [(55,.s 0 0x8000880040911 0x8010012043010 0x8001081b083901 [(10,.c 0 0x8001001a0c1101 0x8000082080101 0x8010890041410),(44,.c 0 0x8001001a083801 0x8000082080801 0x8110890003010)]),(27,.s 0 0x820008a460810 0x10008441130 0x8310802081d20 [(13,.dc 0x1bc45)])]),(55,.s 3 0x40800180901 0x8001011a003000 0x110813183c11 [(29,.s 0 0x89100812142010 0x140809041010 0x904003b101901 [(10,.c 0 0x904001a101101 0x80000020001501 0x89000832140410)]),(18,.c 2 0x80000801000410 0x50918043010 0x800100130c3d01)]),(29,.s 0 0x8380812403410 0x100808160411 0x828002a161921 [(24,.c 2 0x820000930 0x1080811122010 0x1000021561921),(42,.c 0 0x240032463021 0x9200020140801 0x9000812503c30),(48,.ds 0x187 [(18,.c 0 0x80038062121 0x900000a060801 0x9000822000d30)])]),(13,.ds 0x1542886f [(5,.c 2 0x10013002030 0x3c0801040010 0x31081a1e2821),(48,.s 3 0x390800040000 0x104a2901 0x3408090e0911 [(25,.c 0 0x9000802082101 0x1408000a0101 0x914000a460010)])]),(48,.ds 0x185 [(43,.c 3 0x180800040010 0x109400420 0x1008014e0d31),(45,.dc 0x5b8b411c2f),(5,.c 2 0x801000430 0x150918060010 0x1100130c0c21)]),(5,.ds 0x2982f [(18,.c 0 0x409090a0c21 0x90812081801 0x8090013041430)])]
private def c6_5 : Cert := .s 0 0xc0090032483961 0x481290a0941 0x4015891b461030 [(51,c6_4),(31,.s 3 0x40018012401020 0x8800b0901 0x40100813681d31 [(6,.s 0 0x700880262410 0x80108009600410 0x8061881b443040 [(11,.ds 0x9e2545e [(52,.c 0 0x408819482010 0x10108009041010 0x105008800c1840),(13,.c 0 0x80008089602810 0x108809080010 0x1108902c0840)]),(52,.s 0 0x10100890442410 0x108809041010 0x1020808b081440 [(46,.dc 0x1a75d91e3fcda3109619454)]),(19,.c 0 0x80108889020410 0x110810443410 0x8021801b4e3040)]),(13,.s 0 0x401008124c2930 0x80108809060010 0xd000808b2a0921 [(45,.c 0 0x402108900a0121 0x10200800282001 0x50018019602130),(40,.dc 0x14627c5d)]),(27,.s 3 0x210008280900 0x40000082431020 0x4030080a6c1830 [(52,.c 0 0x6008884d0810 0x10100008440410 0x50700802081d20),(10,.c 0 0x600880660410 0x80000008680410 0xc061080a0c1120)]),(52,.s 2 0x40000013401030 0x608081050010 0x406088124c1921 [(10,.s 0 0x40000892400430 0x608800040410 0x50608012441121 [(19,.c 0 0x40200892081121 0x10200800080401 0x50008012441530)])]),(18,.s 2 0x40010013001130 0x812b0c10 0x400108122c1d21 [(39,.c 2 0x810000430 0x8880071010 0x80122c1d21)])]),(45,.s 0 0x648129330010 0x40809280111 0x40618930481121 [(6,.s 3 0x18010180040 0x640908022000 0x600811782450 [(29,.c 0 0x10040819603410 0x1000800120410 0x11240029321040),(12,.c 2 0x18800401010 0x409181a0050 0x10018011781440)]),(13,.s 0 0x40050030602130 0x1048009320010 0x412188291a0121 [(52,.dc 0x69d3c)]),(10,.s 0 0x40050118621530 0x800780411 0x40618830181121 [(52,.s 2 0x820080111 0x40040918401030 0x51000030581521 [(39,.dc 0x1b34fce3)]),(48,.s 2 0x820080111 0x40050908420030 0x41010030680521 [(39,.dc 0x1b34fc8e)])]),(52,.s 2 0x40000820080130 0x48919500010 0x51048129081121 [(16,.ds 0x83 [(22,.ds 0xb7 [(42,.dc 0x558ef)])])]),(48,.s 0 0x1050119230010 0x448029600030 0x1618830490021 [(54,.dc 0x1b241c8f),(8,.c 0 0x608129630010 0x1010019600010 0x1618930080100)])]),(46,.s 3 0xc0800100801 0xc001001a401160 0x40110813301d71 [(16,.s 2 0x808540011 0x101c0801210010 0x1015001b741121 [(48,.s 3 0x1010002000901 0x100c0019210000 0x1114080b240811 [(22,.c 0 0x1490812010801 0x11150002000101 0x10540809400910),(5,.c 0 0x1490012010821 0x1105000b200001 0x10540809240830)]),(11,.ds 0x5e [(18,.c 0 0x80480810010921 0x10010800041901 0x90450009241030)])]),(17,.ds 0x2588b [(22,.c 0 0x4d0012401141 0x101000b021141 0x1500819420410),(48,.c 0 0x410d001a020161 0x1400808060001 0x40510813240570)]),(52,.s 0 0x11100019501411 0x40100003000d70 0x51400802041961 [(42,.c 0 0x1440012500861 0x11000002141841 0x10400810441430),(43,.ds 0x568de [(22,.c 0 0x480000400941 0x11000009001941 0x11580809001410),(20,.dc 0xa619c5d)])]),(18,.ds 0x96 [(11,.c 0 0xc1090010001961 0x1400800040841 0x40450819241130),(48,.c 2 0x40010812000170 0x10c0801200410 0x4101001b240561)]),(48,.ds 0x61c46 [(54,.c 0 0x40490802000801 0x109001a000001 0x1400819200c10),(5,.c 0 0x1490012000821 0x105000b200001 0x540809200c30)])]),(16,.s 0 0x80188810451030 0x1008022c0911 0x9004810b681921 [(40,.c 0 0x81010109511021 0x1050000281901 0x801409096c0930),(29,.ds 0x3b865 [(20,.c 1 0x101c0030211120 0x80000829000030 0x9014000b301901),(48,.ds 0x185 [(42,.dc 0x69d8455d1d330ac2545c09404)])]),(20,.c 0 0x8008811b110821 0x10040002301901 0x90148909201130),(48,.c 3 0x140800040110 0x80088119410020 0x8010890b6c0831)]),(10,.s 0 0x40908760411 0x90012601410 0x400908321c1161 [(55,.ds 0x6e987 [(39,.dc 0x13f394cd),(42,.c 0 0x1050012341041 0x800100201c0041 0x81000832281410)]),(39,.s 0 0x11088010641011 0x40008002440170 0x51000802381561 [(17,.ds 0x39c8a [(43,.ds 0x15e [(48,.c 0 0x400808000c0161 0x1008800060001 0x410080006a0570)])])]),(52,.s 0 0x4004091a441030 0x8200c0151 0x51000032581561 [(43,.c 0 0x40080128481161 0x11080000101441 0x510008201c0530)]),(48,.c 2 0x40000812000170 0xc09082a0410 0x400900326c0561)]),(20,.s 0 0x800c811b223010 0x40058029000170 0x40090832303961 [(44,.c 2 0x18820000030 0x80080918223010 0x98032303861),(52,.s 0 0x40088012003170 0x8800100811 0x5004090b101961 [(29,.c 0 0x40080032102961 0x1004000b101841 0x50040829001130)])]),(52,.ds 0x1a7 [(39,.dc 0x6d1874f8e233007),(48,.s 0 0x101c0919042010 0x401008200c0970 0x5104012b080961 [(22,.c 2 0x80812002010 0x140909400010 0x1c0033082941)])]),(21,.ds 0x610ac11836 [(29,.ds 0x3b8cc1905e [(28,.ds 0xe2 [(55,.dc 0x618ec398ae1985c11034)])])]),(48,.ds 0x187 [(42,.dc 0x1be611443b8e2330b22785f),(32,.c 0 0xc10001004a0961 0x1090012020801 0x401908120c0170)])]
private def c6_6 : Cert := .s 2 0x112010009010 0xa008f108402030 0xa01181f8429821 [(34,.s 0 0x10049c1b0010 0x1100440001051 0xa140015c483061 [(15,.ds 0x568a61f85f [(25,.dc 0x1023fcda354ce),(26,.c 0 0x80480184482861 0x1080480100041 0x1500404188830)]),(43,.dc 0x568a62385e),(25,.ds 0xcf [(30,.dc 0x3d8da27c86)]),(11,.ds 0x5e [(28,.ds 0xe2 [(31,.c 0 0xa0400090092861 0x80401841 0xa0500400481030)])])]),(16,.s 0 0x11195084201011 0xa010810c600030 0xb101c11a591021 [(29,.dc 0x1ba4c8ef3785f),(30,.s 0 0xa0409018590030 0x9c00a400011 0xb0595042280021 [(11,.ds 0x5e [(55,.dc 0x1674f4f439cdd2b05c09404)])]),(46,.c 0 0xb0481088411821 0x9101401a101001 0x21515016700830),(11,.ds 0x5f [(55,.dc 0x594e6370d52889c2085c09404)])]),(46,.s 2 0x96012001010 0x10020c8120851 0xa14950d2401861 [(15,.ds 0x7e [(38,.c 0 0x14040c0500861 0x10000cc200841 0x50000c608030),(26,.ds 0x123354a7 [(21,.c 0 0x81403080100861 0x1090082108841 0x80590006208030)]),(21,.c 0 0x10120da300861 0x814810c0200801 0x80591012008070)]),(26,.s 0 0x197006201051 0x1100084320810 0xa1490082521861 [(52,.dc 0x69c5d)]),(21,.ds 0xaf [(6,.c 0 0xa0501008320010 0x194012201010 0xa14950d2001840)])]),(25,.s 0 0x810212c2a8010 0xa8001004602030 0xa11010224ab061 [(30,.s 0 0x9810b040602010 0x800a0081a8011 0x1010004a3a8061 [(53,.c 0 0x1010004a3a0041 0x20000002182041 0x3810a040202010)]),(31,.ds 0x13f3e8df [(37,.c 0 0x90002080423021 0x300000820a8001 0xa010000668b030),(52,.c 0 0x82483061 0x10100006080041 0x3010800c40b030),(13,.ds 0x164358ae2748a1f06e [(51,.dc 0x19d2d89f0b807)])]),(39,.c 0 0x91001002523061 0x111000043a0001 0x20108006289070),(20,.ds 0xa2 [(32,.c 1 0x88001104120060 0x10101000201030 0x38100006309041),(52,.c 1 0x10300c100030 0x10001002003060 0x3010002400b011)]),(52,.c 2 0x200c080030 0x2000312040a010 0x2100012e089061)]),(6,.s 0 0xa008d1e8422810 0x20118008409010 0x1101f41a9840 [(48,.ds 0x615454f8d42b09f [(52,.c 0 0x1118100800a010 0x108120408810 0x1100813c480840)]),(52,.ds 0x1a7 [(15,.c 3 0x80014180040 0x11e0402800 0x81fc188850)]),(21,.ds 0x5754535caf1f065 [(20,.ds 0x15a [(12,.c 0 0x2010812c320810 0x80105004200010 0xa009d130001840)])])]),(21,.s 1 0x8019503000b020 0x10021e0020821 0x11100dc229811 [(39,.c 0 0x81085090123821 0x11000c4320801 0xa010904420b030),(53,.c 0 0x960f0123801 0x200001e8020801 0x2019011c203010),(20,.ds 0xa7 [(30,.dc 0x2bca52345d08c05)])]),(19,.ds 0x9d [(30,.ds 0x1653d8e52387d17806 [(40,.c 0 0xa00130084a2021 0x880000480a0801 0x2811004040a830)]),(31,.s 0 0x811e090021010 0x8800a004402030 0xa011401c483821 [(52,.c 2 0x2014402030 0xa080009010 0x2000801c48b821),(15,.c 0 0x8000008c48a821 0x114090008001 0x811e01c080830)]),(26,.c 2 0x2000a100400830 0x801870040a2010 0x201181044a9821)]),(20,.ds 0xef374a5 [(30,.s 0 0x2808f00810a810 0x20118018008010 0x98112050120801 [(5,.c 0 0x8405812a821 0x10110008128001 0x1811a040000830)]),(26,.ds 0xd5 [(0,.ds 0x16157545358a62387d1945e [(51,.c 0 0xa0085120122821 0x110000129801 0x28110124009030)])])]),(26,.ds 0x3bcd5 [(31,.s 0 0x8811400400b010 0x28008004400830 0x30118080429821 [(37,.c 0 0x80002084422821 0x10110080021801 0xb011000440b030)]),(0,.c 2 0x2000a120400830 0x80187004022010 0x20118124429821)])]
private def c6_7 : Cert := .s 0 0x202c91e9440010 0x30008409601111 0x11210572351101 [(38,.s 0 0x24400d390010 0x20448129600030 0x216081e4490821 [(8,.s 0 0x2100c089511010 0x20208169440010 0x12041642c1900 [(46,.dc 0x5dcf5)]),(18,.ds 0x96 [(19,.c 0 0x21044180081821 0x1004044051001 0x2000804d0d0830),(12,.c 0 0x404084051821 0x2000c120041001 0x2044812d200830)]),(12,.c 0 0x204041a0511021 0x204004281801 0x2064812d680830)]),(55,.s 0 0x105851a150010 0x8440241111 0x81410072391101 [(31,.c 2 0x1d040010 0x18481011010 0x1841e2c1901),(24,.c 2 0x45200910 0x80400031190010 0x804104642c1901),(26,.ds 0x4f916414d433ca227c821985f [(42,.ds 0x55c06 [(25,.c 0 0x81400006391001 0x1000422241001 0x804404240c0010)])]),(11,.ds 0x5f [(12,.c 0 0x80400528281901 0x10410351101 0x4580301d0810)])]),(5,.s 0 0xc009d390010 0x10010409241011 0x104185341d1821 [(25,.s 0 0x481e8150010 0x11048408201011 0x114005622c1021 [(26,.c 0 0x114485a0201021 0x11000402381001 0x4080261d0030)]),(30,.c 0 0x680050290821 0x10210440340801 0x104584091c0030),(45,.c 0 0x11410494191021 0x11218520001001 0x64813d280030),(48,.c 0 0x11490414090821 0x11018520040001 0x44812d2c0830)]),(46,.ds 0x5d8d6 [(30,.s 0 0x206c100b400810 0x20010019550010 0x10610052350901 [(34,.c 4 0xc0003000911 0x200059550010 0x200442050901)]),(11,.ds 0x5e [(18,.c 2 0x15050010 0x10c1089200810 0x1101041c251901)])]),(19,.ds 0x61d6d51cf5398d53389e25446 [(32,.ds 0x49102 [(43,.c 0 0x11080400091901 0x20000100080901 0x31000504441010),(11,.dc 0x3945e)]),(11,.ds 0x5e [(28,.ds 0xe5 [(30,.c 0 0x10000450050901 0x41040080901 0x300494014c0010)])])]),(26,.ds 0xd6 [(29,.ds 0x699875b4ed33cae29c9517c46 [(12,.ds 0x6956e3b8d72b4962186511405 [(25,.dc 0x69ccd)])]),(32,.s 0 0x10091404441111 0x1000006550010 0x11210502311901 [(53,.c 0 0x10290402311101 0x30010500001901 0x20280106240810)]),(11,.c 0 0x110d1480201901 0x404350901 0x31018005551010)]),(11,.ds 0x5e [(18,.ds 0x95 [(48,.c 0 0x10d1430010901 0x10000521200901 0x11018119250010)])])]
private def c6_8 : Cert := .ds 0xa51f035 [(22,.ds 0x15d4d8b219456 [(46,.ds 0x1a761d764c8d62d88a17857 [(34,.s 0 0x4c009e428010 0x100040c400c10 0x1680452009c40 [(24,.dc 0x354c419c5d)]),(45,.dc 0x16d549474dcfa3d4e6)]),(45,.s 0 0x481f942a010 0x1105c409009010 0x112145e40a1040 [(10,.ds 0x57 [(12,.c 0 0x1005c588421010 0x801c400410 0x10214434081440)])]),(26,.s 0 0xcc10542a410 0x11010404401410 0x110585a1029840 [(25,.s 0 0x10040584423410 0x8024408410 0x1000842208b040 [(48,.c 1 0x4852040a010 0x11000422020040 0x110480040a8410)]),(19,.ds 0x9d [(31,.dc 0x1373e86f)])]),(19,.ds 0x5189d [(12,.dc 0x57d52408fa39cb42286617457)])]),(45,.s 0 0x2004819d1a8410 0x20208069008050 0x205474183440 [(40,.s 0 0x641184202410 0xd3a8410 0x16101091ab040 [(30,.c 1 0x6010001a8000 0x41049200050 0x2065000928a410),(53,.c 2 0x9201010 0x401841a0050 0x2001000d383440)]),(46,.s 0 0x20440099328010 0x45409201010 0x20605454009040 [(48,.c 2 0x40009028010 0x5014000050 0x1104041d228440),(52,.dc 0x69d52488df35ca719454),(10,.ds 0x57 [(12,.c 2 0x200008201010 0x40094120050 0x20541c301440)])]),(48,.ds 0x1a5614ae27c6e [(36,.c 0 0x11001009222410 0x208121208410 0x1120813c0a8040)]),(52,.ds 0x1a5 [(36,.ds 0x122 [(32,.dc 0x41467)])]),(21,.ds 0xae [(20,.s 0 0x20005010303410 0x20049109028410 0x24816922b040 [(26,.ds 0xd5 [(29,.dc 0x1af55927350c62b08a1f86f)])])])]),(46,.s 0 0xa0445009128010 0x110400c9208410 0xb14910d2201440 [(34,.ds 0x6b15a549173e8d629c952385f [(25,.c 2 0x42009040 0x400cc060050 0x100040e149410),(30,.c 2 0x40048050 0xc0059020040 0x40409168c10)]),(26,.s 2 0x1000001200c10 0xd1083001050 0x11090006361c40 [(38,.c 2 0x40001009010 0x4004140050 0x1040085349c40),(15,.dc 0x18756d462b4a62587e17c55)]),(11,.c 2 0x10040009201010 0x95010148010 0x110500d9349840),(18,.ds 0x1ac6155a54936488fa2588e [(55,.dc 0x1bf2b07e)])]),(53,.s 0 0xd41961a3840 0x10000404380c40 0x3009c41b203410 [(29,.c 0 0x100c401d362010 0x20040029200c10 0x30000026161c40),(30,.s 0 0x2000c049320c10 0x30018409042010 0x100904522c2c40 [(42,.dc 0x1524dca5)]),(18,.c 0 0x3004c589062010 0x2000800d280c10 0x100944162c3c40)]),(19,.s 0 0x800cd00d08ac10 0x105801b009050 0x110101d60a1c40 [(34,.s 0 0x810401c9028c10 0x4040904b010 0x10804d20c3c40 [(26,.ds 0xd5 [(43,.dc 0x187569062588e1f86a17454),(25,.dc 0x6fd85549163e8d727c941b865)])]),(18,.ds 0x95 [(31,.c 0 0x9000808d02a410 0x1c019049010 0x900140160c3c40)])]),(10,.ds 0x56 [(12,.ds 0x6fd524fd363e8df350ac25854 [(29,.dc 0xdc2988e19457)]),(26,.c 2 0x8122068040 0x10d5482100040 0x101c524368410),(18,.ds 0x94 [(42,.dc 0x18525c8a)])]),(18,.ds 0x95 [(25,.s 1 0x8004908800a010 0x11000482201040 0x11048568269010 [(26,.c 0 0x90041484202010 0x8520268010 0x9100812606b040)]),(26,.ds 0xd5 [(40,.c 0 0x80011004243010 0x40105228010 0x105018106b840)])]),(26,.ds 0xd5 [(40,.dc 0x61557518fd350c72b07f1b85d),(25,.s 0 0x491a4028010 0x10000404203010 0x1100852232b040 [(55,.c 1 0x800001a4202010 0x10004a2100040 0x1048404309010)])])]
private def c6_9 : Cert := .s 2 0x1016011100410 0x600c3083400830 0x71014412701d21 [(27,.s 2 0x94002001010 0x110000c8320410 0x710950c2601c20 [(34,.ds 0x11633446 [(43,.c 0 0x21080408500c10 0x20400008468010 0x41400440169d20),(18,.c 0 0x810004c8060c10 0x20400400048010 0x614000c2009d20),(15,.c 0 0x8060040a408410 0x1000480100410 0x416000c2108920)]),(18,.s 0 0x8009400a069010 0x110000c0248410 0x314950c2201c20 [(54,.c 0 0x50014008061010 0x40480002008010 0x114940c2249c00),(8,.c 2 0x10000c0200c10 0x10085008060010 0x110100ca269d00)]),(15,.s 0 0xc0005048600930 0x11000088700410 0x516800c2108d20 [(40,.c 2 0x8108010 0x410010c0600c10 0x10100c8308d20)]),(8,.ds 0x46 [(43,.dc 0x6a55d2cc8e1945e)])]),(17,.s 2 0x60012013400030 0x10c3481201011 0x61010456621121 [(20,.ds 0x29447 [(30,.s 4 0xc2041200111 0x60012013120030 0x60011452200121 [(10,.s 3 0xc0040200101 0x60010012120020 0x60011452200531 [(37,.c 0 0x20012052120121 0x680040020101 0x20690012200430)])]),(10,.ds 0x56 [(54,.c 0 0x680412321001 0x40210400201001 0x40490016000410),(25,.c 0 0x20400402321121 0x43400201101 0x20443006000430)])]),(18,.ds 0x1a925446 [(10,.ds 0x19857 [(0,.ds 0x5 [(26,.s 0 0x60453402041021 0x1010480061001 0x21400086220430 [(43,.dc 0x15a)])])])]),(10,.ds 0x56 [(54,.c 0 0x40690016001001 0x10900c2021001 0x16004c4220410),(25,.c 0 0x204410c2020121 0x1002440021101 0x21402406601430)])]),(30,.ds 0xf5 [(34,.ds 0x11639c5d [(18,.c 0 0xe0040041000d21 0x480052008901 0xa0480413048430),(15,.ds 0x15d3dce3334b328c7d17847 [(42,.c 0 0x80200440500c21 0x600412000801 0x80440052008430)])]),(18,.ds 0x96 [(10,.ds 0x1a939c5511c06 [(15,.ds 0x7e [(38,.c 0 0x40440040200121 0x4040200501 0x404000048430)])]),(15,.ds 0x7e [(38,.c 0 0x40440040200921 0x4040240901 0x404001048030)])]),(15,.ds 0x7e [(38,.c 0 0x4041700d21 0x600040208901 0x40640001408430),(10,.ds 0xe715406 [(8,.dc 0x29c46)])])]),(26,.ds 0xd7 [(53,.s 2 0x2003201111 0x100d6481140010 0x10614406341901 [(10,.dc 0x25457)]),(25,.s 0 0xc0443404440030 0x11002480140410 0x91400086509521 [(21,.dc 0x12a2b47c)]),(18,.ds 0x25447 [(21,.ds 0x1452b87d [(38,.c 0 0x41044084001921 0x1404000049001 0x40400005248d30)]),(15,.dc 0x1a64587d)]),(15,.ds 0x1a64587d [(21,.ds 0x1452b8a517847 [(38,.c 0 0x41044084100921 0x1604000108001 0x40600005208d30)])])]),(15,.s 2 0x40003001400830 0x100c6481140011 0x50015412548921 [(21,.s 2 0x40002013000130 0x10c3081200c10 0x41010012348d21 [(38,.c 0 0x41044080100921 0x1604000148001 0x40600001248d30)]),(10,.s 2 0x2002008111 0x400c3090400030 0x51014412508521 [(18,.dc 0xcf25847)]),(48,.ds 0x187 [(18,.dc 0x48cce25446)])]),(18,.c 2 0x40002003000930 0x10c3091200410 0x51014412241d21)]
private def c6_10 : Cert := .s 2 0x200d540010 0x800871e1022810 0x101fe569900 [(34,.s 0 0x20200419543410 0x200001c1020c10 0x2005c20eb900 [(43,.s 0 0x800040ea110 0x2000010d440010 0x210005095a8d00 [(12,.c 0 0x20000509540410 0x20080001401410 0x804041e1900),(30,.c 0 0x20080401542410 0x20000009488410 0x4481e8900)]),(48,.dc 0x6e98745d02394d62d08a),(55,.s 1 0x80000588042000 0x85180c10 0x4161cbd00 [(30,.c 0 0x8000041814a410 0x403080410 0x5b1c8900)]),(26,.dc 0x6bcfa350c72d08a1fc5d)]),(39,.s 0 0x20209080568410 0x20085012403410 0x28c0162cb900 [(55,.c 0 0x810080c0242c10 0x80041c0010 0x10000d6389d00),(48,.s 0 0x8d0046c2c10 0x11008000460010 0x110000162a8d00 [(45,.dc 0x5b93e4dcd42c8ac27454)]),(52,.ds 0x694f5 [(11,.dc 0x1a65693c488a727c7f1b866),(19,.c 0 0x20289080443010 0x30008044400410 0x102000560cb500)]),(30,.dc 0x5693f4c8f6388cd29c8f1fc6a)]),(21,.ds 0x5b8ae [(10,.s 0 0x802811e4200410 0xc368410 0x8021417a169100 [(48,.c 0 0x8028710c240410 0x1010016200410 0x121213a068100),(37,.s 2 0x20002020000410 0x92092129010 0x20090076209500 [(18,.c 0 0xa00020a0060410 0x92012049010 0xa0090076209500)]),(53,.ds 0x1ac35cae [(29,.dc 0x57d37368d533cad2889622867)])]),(20,.ds 0x1063d8df35ca7 [(29,.dc 0x6e5af5a4de358ad2988e1fc5e)]),(18,.ds 0x25c5e [(31,.dc 0xfe37cd7)])]),(45,.s 2 0x21e1020010 0x301d582010 0x100141fc1a1100 [(48,.ds 0x1a761d474dce53549d1f857 [(27,.dc 0x3b4de)]),(53,.s 1 0x2040ac1a0000 0x100020e1001110 0x3021005c083500 [(32,.c 0 0x28200100020410 0x20000014180410 0x18214014181100),(51,.s 0 0x2820005d100410 0x20014001003410 0x82140640a3100 [(31,.dc 0xfa394dc3548a19857)])]),(15,.ds 0x7e [(30,.c 0 0x8203049402010 0x10016009100410 0x18214050188500),(10,.ds 0x57 [(27,.dc 0x12736ca3)])]),(10,.ds 0x57 [(27,.dc 0x12736ca3)])]),(53,.ds 0x1a6 [(10,.s 0 0x2800202c1c0410 0x180001c4060010 0x300141f20a1500 [(43,.ds 0x6bda5578f53bc8a [(37,.c 0 0x30002044160410 0x20080000001410 0x100800640e1100)])]),(19,.s 0 0x8096192043010 0x280020090c0010 0x2009405f0a3900 [(52,.c 1 0x8009c042010 0x20002183080800 0x3000004e0c1910)]),(51,.c 0 0x8094096143010 0x2800010d040010 0x2009417b023900)]),(19,.ds 0x9d [(40,.ds 0x37cb32789717856 [(30,.c 0 0x88003040442c10 0x80020090e8010 0x100490a8d00),(31,.s 0 0x88000084442c10 0x800200d0c0010 0x12089089d00 [(17,.c 0 0x12009443410 0x8000081000410 0x80100844e3100)])]),(12,.s 0 0x98083189060010 0x80020040c0c10 0x9000411f0a1d00 [(22,.c 0 0x18002189400410 0x84013401410 0x180840960a1900)]),(10,.dc 0x6f9353ecf637c971fc56)]),(10,.ds 0x56 [(27,.dc 0x1be4d4fb3d8ee37ca725c7f),(18,.dc 0x6f9353ecf625c7f)])]
private def c6_11 : Cert := .ds 0xa6 [(45,.s 0 0x58047400321010 0x60053010002430 0x3821851820b420 [(24,.s 0 0x20204421128011 0x2001001100b030 0x18210474203021 [(36,.c 0 0x21107000b001 0x10200061120001 0x18010015329010),(54,.c 0 0x50214470003001 0x200061128001 0x1001440532b010)]),(29,.ds 0x3b405 [(27,.c 0 0x48204020128010 0x58000008201010 0x3020102820b420),(26,.ds 0xd6 [(12,.c 0 0x60243020001421 0x10204000121001 0x38004024320430)])]),(30,.ds 0xf6 [(34,.c 0 0x20200410122421 0x40200440000001 0x6004005800a430),(0,.c 0 0x50057010122421 0x18204040320001 0x2821805020a430)]),(26,.s 0 0x68053004202430 0x18004404300011 0x3021c40010b421 [(32,.c 0 0x60201100029021 0x10214400109401 0x78015404300430),(17,.dc 0x4548f)]),(0,.ds 0x6 [(51,.c 0 0x2024110002b421 0x214010109001 0x28015010102430)])]),(12,.ds 0x65 [(53,.s 0 0x28004034300c10 0x804a10d200010 0x3005a529001c01 [(25,.c 0 0x2004012a221401 0x10000006301001 0x3800a424100410),(43,.s 0 0x1000a10d120410 0x2000a029000811 0x38080024301c01 [(34,.c 0 0x80400121801 0x20000509000801 0x2008010d001410)]),(17,.c 0 0x20058139120001 0x28012420001001 0x804a505221410)]),(21,.s 1 0xc0015020100021 0x4a129020830 0xdc11a321801 [(10,.c 0 0xc004b128120021 0x9401a121001 0x8009c136201430),(26,.c 0 0xc00df122001021 0x94006121801 0x80008125320830)]),(26,.s 1 0x48040124020820 0x10016421100430 0xd8095404101c01 [(39,.c 0 0xd0085002001821 0x10008000121001 0x40008006120c30),(25,.c 0 0xc0042122021021 0x98000024120001 0x58001406101430)]),(10,.ds 0x56 [(51,.c 0 0x800d5128021421 0x80085012101001 0x8010032100430),(0,.c 0 0xd004f120120021 0x10094012121001 0x80098532001430)]),(0,.c 1 0x800cd120020820 0x48002033001030 0x58058512121801)]),(15,.ds 0x7c [(37,.c 1 0x80074202c20 0x90002020000030 0x90010046308c01),(21,.s 0 0x800c916900a830 0x5c00b108011 0x14176300c21 [(54,.c 0 0x9c11b10a001 0x40010062108801 0x4000816d200c10)]),(26,.ds 0x6dda5518ee354cf294550bc06 [(32,.c 0 0x80091102008c21 0x10094402108001 0x58005404100c30),(51,.c 0 0x8009502210ac21 0x50003108001 0x8040025000c30)]),(10,.ds 0x56 [(51,.c 0 0x800c5168000421 0x80095012108001 0x8010072108430),(0,.ds 0x7 [(32,.dc 0x57d3649d02)])]),(0,.c 0 0x90095560102821 0x58010412100001 0x48048173008830)]),(21,.s 0 0xc004b169020810 0x4a01d202410 0x14176322c01 [(43,.c 0 0x2000a169120821 0x80060222c01 0x60088105202430),(5,.dc 0x2282e),(53,.dc 0x1ac5492a)]),(26,.ds 0x1a767157450ed358c717856 [(25,.s 0 0x1804a504022410 0xe800b400000030 0xf0001006102421 [(29,.c 0 0xf0043020120421 0x10000002122001 0xa8000026002430)]),(0,.ds 0x5 [(54,.c 0 0x1009c520122801 0x50010404100001 0x40008125020c10),(5,.c 1 0x10040124022420 0x800a421100830 0x1809c404102c01)])]),(10,.ds 0x56 [(51,.c 0 0x8005416a120021 0x8094012100001 0xa8081070000430),(0,.ds 0x7 [(32,.dc 0x15f4d9244088a)])]),(0,.ds 0x6 [(51,.c 2 0xa0000101002030 0xd5013100010 0xa0014172122821)])]
private def c6_12 : Cert := .s 0 0x110541d8222401 0x1920a4c0201001 0x6821f410403410 [(29,.s 2 0x60002021400030 0x7015202410 0x6020003c609421 [(42,.c 0 0x2024003042a421 0x11204020009001 0x39004014603430),(17,.ds 0x22c6f [(36,.c 0 0x9001030223001 0x20002c020001 0x920001d201410)])]),(24,.s 0 0x68205054602010 0x71011400401011 0x192104452a9001 [(5,.s 1 0x40110aa020 0x11010400001031 0x192104452a9001 [(31,.c 1 0x8000094220020 0x10014401003030 0x1821441428b001)]),(31,.s 0 0x6000401548a010 0x50000084420011 0x382004812a9001 [(40,.c 0 0x2000812a9001 0x2021000040b001 0x68010005682010)])]),(5,.s 0 0x5a198022430 0x1104e408001011 0x19214454203421 [(15,.ds 0x7c [(37,.dc 0x4a8ff3dc9d),(19,.s 0 0x1105c588008011 0x8208048008010 0x19214454080421 [(13,.ds 0x5506a [(31,.c 0 0x20009c08a021 0x10214008088001 0x1801c414002030)])])]),(19,.s 0 0x824a1880a0011 0x1901e400001010 0x1121441c083421 [(30,.c 0 0x2400580a0421 0x10214040002001 0x1801e410082430)])]),(26,.s 0 0x6904b580421010 0x70015000402410 0x1921e404283400 [(15,.s 0 0x59043084600010 0x14404602410 0x1921c58000a400 [(19,.ds 0x6d1a74f92e458fa27405 [(32,.c 0 0x48200104088001 0x11214400088001 0x59015404400410)]),(0,.c 0 0x11055484602401 0x1121c500008001 0x4820a10460a410)]),(0,.s 0 0x11054584223401 0x1921e400001001 0x6820b004602410 [(19,.ds 0x9e [(13,.ds 0x2386a [(42,.dc 0x558d7),(31,.c 0 0x70014080422001 0x102000840a0001 0x6821a404480010)])])])]),(15,.s 2 0x110020c0200011 0x40007410402410 0x1104d5c820a401 [(40,.c 0 0x21010848a401 0x92000c8288001 0x490530c0200410),(19,.s 2 0x4a148000010 0x40005550402400 0x24f40808a411 [(31,.c 0 0x50200098488401 0x20400808a001 0x1800e480002410)])]),(19,.ds 0x9e [(40,.dc 0x1ae61d6c4b4fa3dcdc2d89c),(13,.dc 0x55932388de2306a)])]
private def c6_13 : Cert := .ds 0x7c [(37,.s 1 0x800800f4402420 0x20a2280810 0x800100466c8c21 [(52,.c 1 0x10000f0402c20 0x10002024040030 0x110800c60c8c01),(48,.c 0 0x800900320ca021 0x1012020048801 0x1002016680c30)]),(26,.s 0 0x81095006602411 0x40000024680c30 0x4105c123088821 [(34,.s 2 0x5442010 0x1040581000c10 0x10804064cac01 [(5,.c 1 0x1040580000c20 0x5042030 0x10804060cac01)]),(31,.s 0 0x9800808160a010 0x1c003008011 0x58014086280821 [(10,.dc 0x1b225055),(18,.ds 0x94 [(24,.c 0 0xc00140040ca821 0x18010080248001 0x58000085280830)])]),(52,.s 2 0x40000003080830 0xc1005402410 0x400081264cac20 [(0,.s 2 0x10000005002410 0x40049121400830 0x1008812648ac21 [(18,.ds 0x96 [(10,.c 0 0x510c1002080021 0x11008120048001 0x400081260c8430)])])]),(51,.ds 0x19c25057 [(22,.c 2 0x5400c10 0xd4103002010 0x9402648ac01)]),(18,.ds 0x94 [(10,.c 0 0xc10d5022080021 0x101c102048001 0xc00081242c8430),(21,.dc 0x51d322b85e)])]),(10,.s 0 0xc00c90e8448030 0x801a2c8010 0xd1014472680420 [(32,.s 2 0x80112088000 0xc0015100440001 0x944122c8411 [(5,.c 0 0x11014500080421 0x19094412200001 0x80800122c8430)]),(51,.c 0 0x810d50e2400421 0x101401a088001 0x880000784c8430),(0,.ds 0x7 [(28,.c 0 0x11041490280421 0xd1000460600001 0xc00080704c8430)])]),(19,.ds 0x9d [(40,.c 0 0xc00111004ca821 0x90100c0048001 0x490410c9080830),(22,.c 0 0x190005c0402801 0x10840d2080801 0x180cc41b088010),(0,.ds 0x6 [(51,.c 0 0x810850d2082821 0x10401c1008801 0x80401130c8030),(18,.ds 0x96 [(48,.c 0 0xc1085412082821 0x11040501000801 0x500481130c8030)])]),(18,.ds 0x96 [(48,.dc 0x1a755d3e37cc72505e)])]),(18,.ds 0x94 [(42,.c 0 0x90014460042821 0x19010412240001 0x9040072208830),(24,.s 0 0x190840d120a010 0xc0001001008030 0xd90114e0240021 [(11,.ds 0x5e [(52,.c 0 0x510810d0002821 0x110000e0040001 0x40001021048830)])]),(0,.ds 0x6 [(51,.c 0 0x810851e0002821 0x10100d2008801 0x8010132048030)])]),(0,.ds 0x6 [(51,.c 2 0x80000161400030 0xc5091002810 0x800511e2408821)])]
private def c6_14 : Cert := .ds 0xd5 [(40,.s 0 0x8052104643010 0x9000084220811 0xe10110804e3821 [(24,.dc 0x1b2488c5)]),(53,.s 0 0x2004a1830a0811 0x1804a005200010 0x380044062c3801 [(29,.c 0 0x20086022203801 0x30040021020801 0x180c0007263010),(43,.c 0 0x2008a4000c3801 0x300001010a0801 0x1800a505261010)]),(25,.s 2 0x2002603010 0x4b1a0060010 0xc00081266e3020 [(34,.dc 0x45d0322c07),(0,.ds 0x6 [(13,.ds 0x6b [(42,.c 0 0x81000022682021 0x11040002220001 0x180400240e0030),(31,.c 0 0xd00000824a2021 0x1000a080060001 0x4800a0062c0030)])])]),(19,.s 2 0x20010a0811 0xc7481043010 0xc00044044e3821 [(32,.c 0 0xd10055000a1821 0x19084400001001 0x480810044c0830),(39,.c 0 0xc1085004083821 0x11000080021001 0x500080844e0830)]),(18,.ds 0x19c25006 [(42,.c 0 0x81040420220821 0x11004400203801 0x98004024043030),(24,.dc 0x11431807)]),(0,.ds 0x6 [(51,.c 0 0x810851a0422821 0x1040081021801 0x8040125401030)])]
private def c6_15 : Cert := .s 0 0xc14a02a2303 0x600102324a0121 0x6501a61b702226 [(18,.ds 0x94 [(8,.s 0 0x24090296282100 0x100800d2a0100 0x2101a41b062002 [(29,.c 0 0x2008102c062002 0x25002021000002 0x500201f260100),(36,.c 0 0x5009009242002 0x18212040002 0x501021f2a0100)]),(19,.s 0 0x600d1692042022 0x500a401042006 0x6501a21f0a0024 [(9,.ds 0x4f [(48,.s 0 0x4104b0090a0200 0x1020a080201 0x1018217062001 [(34,.c 0 0x41000613040001 0x404080e0001 0x104000f0a2200)]),(0,.ds 0x5 [(26,.ds 0xd4 [(34,.dc 0x116)])])]),(0,.ds 0x5 [(26,.ds 0xd4 [(34,.ds 0x117 [(24,.dc 0xc6)])])])]),(26,.ds 0xd4 [(29,.ds 0xef [(25,.c 0 0x60043022042023 0x1000020060003 0x25000006222224),(0,.dc 0x6d9ae3b0d72bc6f13c2e)]),(0,.ds 0x7 [(5,.c 0 0xd0682260001 0x501a401040001 0x508a207202020),(54,.dc 0x19251114428d623404)])])]),(26,.ds 0xd4 [(29,.s 0 0x400c3006202324 0x1000005120324 0x21080023722003 [(50,.c 0 0x40043024020103 0x4000021200003 0x24000007622120)]),(0,.s 0 0x600d12824a0021 0x500a0011a0005 0x6501a207702224 [(34,.ds 0x117 [(24,.c 0 0x64080284480021 0x20000400082201 0x41000405522224)])])])]
private def c6_16 : Cert := .ds 0x5f [(55,.s 0 0x10526a0108904 0x8100a409100804 0x8001823d04a100 [(1,.s 0 0x810102a014a002 0x104a089100002 0x5a629248904 [(26,.dc 0x6fd524f12c3e8d73106f)]),(21,.c 0 0x8004a01d202104 0x1000094300904 0x105a2a9148800)]),(26,.s 0 0x600d54a0442820 0x6500a021500824 0x501e405342304 [(33,.s 0 0x1003404302b04 0x104a401108802 0x60048205608326 [(18,.c 0 0x4004360024a202 0x21008401202202 0x21008205048924)]),(15,.ds 0x7f [(37,.c 0 0x5082080702802 0x1002064a002 0x1012024148b24),(48,.s 0 0x41085005602822 0x40000404400b20 0x1018421248302 [(42,.c 0 0x5042024a202 0x1004400202202 0x1014024448820)]),(1,.s 0 0x40c108170a006 0x18420642002 0x44018425148924 [(38,.c 0 0x4000c024442922 0x48021640002 0x44040085308924)])]),(1,.s 0 0x10cf481142002 0x6101a021500022 0x60014424642924 [(50,.dc 0x6c9ac65d464a8ed35cb42bc2d)])]),(18,.ds 0x95 [(8,.s 0 0x20085610202902 0x5002409200900 0x2501b02904a002 [(31,.c 0 0x2001e01904a002 0x20008081008002 0x14490242900)]),(15,.ds 0x7d [(38,.c 0 0x4004c02004a802 0x50080a0248002 0x45040089200a24)])]),(15,.ds 0x7d [(38,.c 0 0x400440a040a822 0x5048089108002 0x45008029700b24)])]
private def d6_0 : D1Cert := .o 1 0x17016408904004 0xc0000840c01038 0xf341c560509026 [(33,0x6300000000,c6_0),(6,0xd8,c6_1),(47,0x18c00000000000,c6_2),(8,0x300,.s 0 0x80000018f97402 0x18430190402 0x18464a27900 [(15,.s 0 0x84010438188102 0x10464600d00 0x54f8ec02 [(39,.c 0 0x1000010d8e402 0x85008010100402 0x84008044a88900),(48,.c 0 0x81000010e8a402 0x100001c204c02 0x1042c88c900)]),(35,.ds 0x184474b72748a [(50,.ds 0x192 [(17,.dc 0x510b423c0e)])]),(48,.dc 0x6109d),(53,.ds 0x6bd92 [(34,.dc 0x11439cdf27c82)]),(50,.dc 0x648ed398d62f0b619c56)]),(13,0x36000,.s 0 0xe4010028c88023 0x14a8a003 0x61018434702824 [(35,.c 2 0x1008808120804 0x40010830402020 0x41018028fa0827),(30,.ds 0x1453d88c1780f [(53,.dc 0x6bcae)]),(17,.dc 0x6548a)]),(28,0x18000000,.s 0 0xe0000030d89021 0x840809c01 0xe7000c60280c24 [(39,.ds 0x6293d2dcaf [(35,.dc 0xb62b09f)])]),(19,0x280000,.c 0 0xc6000044c09023 0x20000800889c03 0xe1018c44480c24),(0,0x3,.c 0 0xe6000020c09021 0x844809c01 0xe1018c64500c24),(26,0x4000000,.c 0 0xe0018024400c24 0x7000404100c24 0x27018420d09000),(10,0xc00,.dc 0x62856)]
private def d6_1_ch0 : List (Nat × Cert) := [(49,c6_3),(35,c6_5),(44,c6_6),(16,c6_7),(6,c6_8),(46,c6_9),(8,c6_10)]
private def d6_1_ch1 : List (Nat × Cert) := [(20,c6_11),(45,c6_12),(15,c6_13),(10,.s 0 0xe00cb0a8440030 0x1101e408041011 0xf1014434681421 [(32,.c 0 0xf1010512621021 0x11085400281401 0x680950164c0430),(30,.c 0 0x7005005a620021 0x90085040280401 0xe809f4124c0430),(51,.c 0 0xa00d50a00a0421 0x89085012081001 0x2901003e441430),(25,.ds 0x1bd338af [(29,.c 0 0xe1043022201421 0x11000002221001 0xb000002c460430),(17,.dc 0x6113f4bcb52b49e25c8c09404)]),(17,.ds 0x6ddaf619143bcde2dc8e0bc06 [(12,.s 0 0xc10ac2a0011 0x2001001c600430 0x2001a4304e1421 [(54,.c 0 0x984a80e0001 0x400000180a1001 0x40018434241410)])])]),(26,c6_14),(19,.s 0 0xf10011c04a2821 0x110940d2021001 0x600df01b081830 [(34,.s 0 0x1040589420811 0x8001b403010 0xe1080412083821 [(30,.c 0 0xe0080052422821 0x400490a0801 0x6004041b4c0030),(18,.ds 0x94 [(24,.c 0 0xe10000810a0821 0x1080090023801 0x200804110c3030)])]),(51,.s 0 0x80d411a043010 0x90000c0060811 0xa10950d20a3821 [(22,.dc 0x155314b2),(24,.dc 0x488c5)]),(18,.ds 0x94 [(31,.dc 0x6f0fa370ce25c8a1bc64),(48,.c 2 0x40002013080030 0x800cf109022810 0x5005811a0e0821)])]),(18,.s 0 0xc10950d2203821 0x110401c9220801 0x5805a51b061030 [(29,.c 0 0xf0085028062821 0x1900001a261001 0x69042033201830),(53,.c 0 0x80c21da221801 0x100144c0062801 0x3809c413243010)]),(0,.ds 0x6 [(51,.c 1 0x90401e0020820 0x94033003030 0xa9095052403801)])]
private def d6_1 : D1Cert := .plain (.s 0 0x990cf409203010 0x4a1e9020810 0x790105f2621820 (d6_1_ch0 ++ d6_1_ch1))
private def d6_2 : D1Cert := .o 0 0xc21d501210e104 0x601a01b108204 0x4414a049404f20 [(45,0x300000000000,.s 0 0x42247050282003 0x20208049604021 0x6004b0095bc026 [(8,.s 0 0x15050606502 0x140101b8100 0x20a0487b8402 [(34,.c 0 0x20200059590402 0x20000401086402 0x20044003e100),(24,.c 0 0x2020104168e002 0x20010011198002 0x214050330100),(53,.s 0 0xa0083a4102 0x20010010282500 0x2021a050112402 [(38,.c 0 0x20c048110402 0x20000040016402 0x20208008286100)])]),(34,.ds 0x6c952454a6238861f86d1540d [(2,.c 1 0x20040418426406 0x40000441010004 0x6020005049a403),(28,.dc 0x6b56f450f7394c62d4871d02d)]),(40,.ds 0x145 [(10,.c 0 0x40243048284003 0x20010040400423 0x222100087a8424),(17,.dc 0x147374c52888a1bc2d)]),(10,.c 0 0x4024b04860c003 0x20000050680423 0x2220c0181a8424)]),(34,0x400000000,.s 0 0xc00190fe003 0xc0000048464021 0xc6040441588026 [(8,.s 0 0x8408040918c900 0x20000410406d02 0x200000595fa402 [(25,.dc 0x368ce)]),(9,.s 0 0x4204041218a600 0x20000408406e01 0x2000005a5fc801 [(24,.dc 0x388c6)]),(53,.ds 0x6b9573d0df31c8f1dc5e1580c [(25,.c 0 0x2204000a0a6003 0x200000400d0003 0x6000442152404)]),(11,.ds 0x5c [(18,.ds 0x6d19763cf4378950b01703405 [(55,.dc 0x634941741503004)])]),(25,.ds 0xce [(42,.c 0 0x80040040466423 0x424d8003 0x8400040219a424),(10,.c 0 0xc00000484e4023 0x4000440440403 0xc6000402188424),(1,.c 0 0xc0000048476022 0x20da002 0xc6000442588024)]),(10,.c 0 0xc004004856c023 0x800101c8403 0xc6080450480424)]),(16,0x30000,.s 0 0xa00c9049410222 0x40214b03 0xa201c01b704925 [(50,.s 0 0x240010404d0823 0x14052440103 0x2005d01b080920 [(21,.ds 0xac [(18,.ds 0x6bd464d927398ce2b45f1182f [(39,.dc 0x1ad4dcae1742d)])])]),(19,.ds 0x9f [(14,.dc 0x57cb4250871c84f11404),(18,.c 0 0x200c10420d0803 0xa000800b080a21 0x8201c059050326)]),(18,.ds 0x94 [(9,.ds 0x4e [(53,.c 0 0x2054012240801 0x2000800b204801 0x2001c059054200)])])]),(53,0x20000000000000,.ds 0x1ae2b45e03406 [(42,.c 0 0x20040042284a03 0x200140120c2801 0x4014050342606),(8,.c 0 0x2400a0091c4402 0x20094013082402 0x9e05a342900),(19,.ds 0x9e1dc4d [(18,.ds 0x9515805 [(9,.dc 0x1341c84f)])]),(18,.s 0 0x4096050046403 0x2000042240807 0x2209c01b202c04 [(9,.c 0 0x2201c012042801 0x2000200b004801 0x1a049244600)])]),(18,0x40000,.s 0 0xc004b049044223 0x800402c0403 0x8209c01b280724 [(50,.s 0 0x400570120c2920 0x14050242003 0x4400804b288923 [(10,.dc 0xe615c04)]),(13,.ds 0x6f [(11,.c 0 0xc00c7040282903 0x10050248901 0x4005a0190c8226),(19,.dc 0x1ba6dd5a55d324bc7e1a82d),(15,.ds 0x7d [(38,.dc 0x4dcac25c7e1342d)])]),(11,.ds 0x5f [(43,.dc 0x18e4f4dd314ae1fc5e1182d),(15,.c 0 0x4004b040248903 0x80000049280b21 0x8201c0190c8226)]),(15,.ds 0x7d [(38,.dc 0x13f37cac278971fc56)])]),(21,0x200000,.ds 0xad1780d [(5,.c 0 0x20d601a206003 0x409c003108001 0x600805130ac22),(0,.c 0 0xc00c7040206c01 0x2010052300801 0x8609c01310a604)]),(0,0x3,.s 0 0xc004b041404a21 0x6000040508805 0x8609c01310a224 [(10,.c 0 0xc00c7042484421 0x2094012180001 0x86018050508624),(19,.c 0 0xc00c7040484821 0x82094012082001 0x601805340aa24)]),(19,0x80000,.ds 0x9e [(14,.c 0 0x4004a049404224 0x2018013008324 0xc2095052488500)])]
private def d6_3 : D1Cert := .o 0 0x50cb489302206 0xe0000420602222 0xe501e23b500124 [(17,0x20000,c6_15),(0,0x80001,.s 0 0xe00952324c2021 0x502a0640801 0x6504a093380824 [(34,.s 0 0x50c0481108a05 0xe1000400180821 0xe40000154ca224 [(25,.ds 0xcf [(55,.dc 0x1ba615563f8d7334941a815)]),(33,.c 0 0xc0040204442221 0x200002014c8001 0xa100040518aa24)]),(9,.s 0 0x61017292500801 0x1048081108801 0x6005821760a200 [(29,.s 0 0x61047002140801 0x21000016602801 0x403474a200 [(24,.dc 0x6ddaf4c8ef398d6314b62b06a)]),(19,.ds 0x9f [(39,.c 0 0x100d08004a801 0x61000292400801 0x600082164c8200),(18,.dc 0x6c9af5493633c96)]),(18,.ds 0x1b26bd524d896 [(25,.dc 0x1b66b9874bcfa2507c)])]),(26,.ds 0xd6 [(53,.s 0 0x240da2a1100005 0x20010222280801 0x400a0073c2804 [(38,.dc 0x55d323fc9c)]),(25,.dc 0x1be548fa33cb71f06f),(15,.ds 0x7c [(22,.dc 0x1563f8d727c7e)])]),(15,.ds 0x7c [(22,.c 0 0x4a021482801 0x40802a0088801 0x50de293008004)])]),(11,0x8800,c6_16),(18,0x4040000,.ds 0x94 [(9,.s 1 0x400430b4040000 0x2100c2ab000000 0x2100841d242200 [(40,.dc 0x518d5)]),(26,.s 2 0x60010223000020 0x80085007202104 0x6001a624240126 [(31,.c 1 0x80004084202100 0x60010083000020 0x6001a404240122),(42,.c 3 0x40004200004 0xa0014202002020 0x20010626240026)]),(21,.s 0 0x800cf029042002 0x40010232040122 0x4505a29b200124 [(53,.c 0 0x2409c2a0042002 0x2004a029000002 0x5601b242104)])])]
private def d6_4 : D1Cert := .o 0 0xcb5a9040203 0x14632040103 0x1e31f000f24 [(49,0xc6000000000000,.ds 0x6e98f4c89d1fc66 [(33,.s 0 0xa00012000c9423 0xa009049203 0xa200b409280e20 [(26,.c 0 0x2000b600049003 0x22000204208801 0x820084052c1e22)]),(53,.s 3 0x9a009001200 0x2004014280c00 0xa42d2c1e03 [(25,.c 0 0x22008422040003 0x2000200a001001 0xa42c2c1602)]),(21,.ds 0xad [(5,.ds 0x2e [(37,.dc 0x15e4a8e6338ae1f02d)])])]),(48,0x21000000000000,.ds 0x615152b47c [(5,.s 0 0x1084614280c23 0x4210d080c20 0x105a529248003 [(25,.c 0 0x4212a2c8003 0x1008420048003 0x1008406280420)]),(19,.s 0 0xd721b080300 0x1014612000901 0x100a5090c8a03 [(10,.s 0 0x105611c080700 0x1094212008401 0x886060c8303 [(36,.dc 0x4890537847)]),(26,.ds 0x12f35804 [(24,.c 0 0x1085404040801 0x1010600000901 0x102050c8302)])]),(26,.ds 0x15651132430d713c0e [(25,.c 0 0x4b122048103 0x1000402208101 0x1008524240602)])]),(12,0x9000,.ds 0x64 [(29,.ds 0x3b416 [(26,.dc 0x57d2a3b0ae19c5611415),(21,.c 0 0xc7030040403 0x29241203 0x8401b201f24)]),(21,.ds 0xad [(5,.ds 0x2e [(37,.dc 0x12c39807)])]),(19,.ds 0x9d [(2,.ds 0x16 [(32,.dc 0x57d25408d6)])])]),(19,0x280000,.ds 0x9d [(2,.ds 0x16 [(32,.dc 0x57d25408d6)])])]
private def d6_5 : D1Cert := .o 0 0xe20d5392480420 0x80085420080700 0x6501a63a500324 [(0,0x1,.s 0 0xe40cb3a0408021 0x4080280288601 0xa301c132780624 [(34,.c 0 0x820c0182089221 0x60080212488001 0xe5000610501624),(12,.ds 0x64 [(31,.c 0 0x1e080201001 0x60000092600001 0xe0018012481620),(33,.c 0 0x204a200701001 0xe0001200680001 0xe004b000081624),(50,.dc 0x1975109d)])]),(1,0x2,.s 0 0xa20d53a0600422 0x2040182209102 0x2501a622509524 [(54,.c 0 0x400803a2281002 0x44008028088002 0x509c40a309404),(27,.ds 0xdd [(34,.c 0 0x85080688501422 0x21000400188402 0xa200000a489124),(19,.c 0 0xa4081288481422 0x21005000080402 0x8301400a409124)]),(19,.ds 0x9f [(12,.c 0 0xa40cb380080422 0x4a102401002 0xa2015402481524)])]),(21,0x280000,.s 0 0xe305f11a100024 0x7094292300404 0xa4088388209720 [(29,.ds 0xed [(12,.c 0 0xa200403a100524 0x6084002200304 0xe40c3020201620)])]),(12,0x9000,.ds 0x67 [(29,.c 0 0xa200403a500524 0x6084002000304 0xe40c3020001620)])]
private def d6_6 : D1Cert := .o 0 0xc20c51a0280122 0x22050382600002 0x6501a22b580124 [(34,0x420000000,.c 0 0x470c0680180002 0xe0040109480002 0xa300050b500124)]
private def orbs_6 : List (Nat × Nat × D1Cert) := [(23,0x20000800000,d6_0),(4,0x18c000000000d8,d6_1),(30,0x300840000000,d6_2),(13,0x36000,d6_3),(18,0x4040000,d6_4),(10,0x9c00,d6_5),(1,0x280003,d6_6)]
set_option maxHeartbeats 8000000 in
private lemma modes_6_ok : checkModesOk5 l4_6 cands_6 modes_6 badCols_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_6_ok : checkVmCompatOk cands_6 0x3ff 0x3fc00 0x7c0000 0xfffff800000 0x300003840c00 0x1c000003 0x7c003e018701c 0xf8007c006380e0 0x18c18420280000 0x21020844009000 0xe73e1080d40324 0x4a54a109012549 0x94a94212024a92 compat_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_6_ok : checkCandsComplete l4_6 cands_6 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_6_ok : checkAutsOk5 l4_6 cands_6 auts_6 orbs_6 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_6_nodup : cands_6.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_6_ok : chkMode_6 0 (0xffffffffffffff - (0xffffffffffffff &&& foldOrbsD1 orbs_6 0)) 0xe20d5392420029 0x80085420000309 0x6501a63b500324 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_0_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 23) 0xffc1ef7c7bffff d6_0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_1_ch0_ok : checkChG chkMode_6 compat_6 0 0x990cf409203010 0x4a1e9020810 0x790105f2621820 (1 <<< 4) 0xfb7dfdff7fbd61 6 d6_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_1_ch1_ok : checkChG chkMode_6 compat_6 0 0x990cf409203010 0x4a1e9020810 0x790105f2621820 (1 <<< 4) 0xf92df5ff7ebc21 6 d6_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb6_1_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 4) 0xfb7dfdff7fbd61 d6_1 = true := by
  unfold d6_1; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb6_1_ch0_ok ?_
  rw [show peelCh 0xfb7dfdff7fbd61 d6_1_ch0 = 0xf92df5ff7ebc21 by decide]
  exact orb6_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb6_2_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 30) 0xe63df41b7fef27 d6_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_3_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 13) 0xe50df6bf7e8b27 d6_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_4_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 18) 0xe70df7bf289f27 d6_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_5_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 10) 0xe70df7ba789327 d6_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb6_6_ok : checkD1Cert chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 (1 <<< 1) 0xe70df7ab780124 d6_6 = true := by decide
private lemma orbs_6_ok : checkOrbsG5 chkMode_6 compat_6 0 0xe20d5392420029 0x80085420000309 0x6501a63b500324 0xffffffffffffff orbs_6 = true := by
  unfold orbs_6
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffff - (1 <<< 23)) &&& compat_6 23 = 0xffc1ef7c7bffff by decide]; exact orb6_0_ok
  rw [show 0xffffffffffffff - (0xffffffffffffff &&& 0x20000800000) = 0xfffdffff7fffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfffdffff7fffff - (1 <<< 4)) &&& compat_6 4 = 0xfb7dfdff7fbd61 by decide]; exact orb6_1_ok
  rw [show 0xfffdffff7fffff - (0xfffdffff7fffff &&& 0x18c000000000d8) = 0xe73dffff7fff27 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe73dffff7fff27 - (1 <<< 30)) &&& compat_6 30 = 0xe63df41b7fef27 by decide]; exact orb6_2_ok
  rw [show 0xe73dffff7fff27 - (0xe73dffff7fff27 &&& 0x300840000000) = 0xe70df7bf7fff27 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe70df7bf7fff27 - (1 <<< 13)) &&& compat_6 13 = 0xe50df6bf7e8b27 by decide]; exact orb6_3_ok
  rw [show 0xe70df7bf7fff27 - (0xe70df7bf7fff27 &&& 0x36000) = 0xe70df7bf7c9f27 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe70df7bf7c9f27 - (1 <<< 18)) &&& compat_6 18 = 0xe70df7bf289f27 by decide]; exact orb6_4_ok
  rw [show 0xe70df7bf7c9f27 - (0xe70df7bf7c9f27 &&& 0x4040000) = 0xe70df7bb789f27 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe70df7bb789f27 - (1 <<< 10)) &&& compat_6 10 = 0xe70df7ba789327 by decide]; exact orb6_5_ok
  rw [show 0xe70df7bb789f27 - (0xe70df7bb789f27 &&& 0x9c00) = 0xe70df7bb780327 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe70df7bb780327 - (1 <<< 1)) &&& compat_6 1 = 0xe70df7ab780124 by decide]; exact orb6_6_ok
  rw [show 0xe70df7bb780327 - (0xe70df7bb780327 &&& 0x280003) = 0xe70df7bb500324 by decide]
  rfl
private lemma solve_cls_6 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_6)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_6_ok vm_6_ok comp_6_ok auts_6_ok cands_6_nodup
    root_6_ok orbs_6_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7
private def l4_7 : List Nat := [0xf,0xf0,0x311,0xd02,0x1604]
private def cands_7 : List Nat := [0x421,0x821,0x1021,0x441,0x841,0x1041,0x481,0x881,0x1081,0x1801,0x1012,0x222,0x1022,0x242,0x1042,0x282,0x1082,0x814,0x124,0x824,0x144,0x844,0x184,0x884,0x418,0x818,0x1018,0x128,0x228,0x428,0x828,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0x1808,0x1810,0x1120,0xa20,0x1820,0x1140,0xa40,0x1840,0x1180,0xa80,0x1880]
private def compat_7 (i : Nat) : Nat := (if i < 27 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 0x7fffffdfffffb0 else (if i < 2 then 0x7e7fffbff7fd68 else 0x7ebfff7fffecd8)) else (if i < 4 then 0x7ffffbffffff86 else (if i < 5 then 0x73fff7ffdffd45 else 0x75ffefffffbcc3))) else (if i < 9 then (if i < 7 then 0x7fff7ffffffe36 else (if i < 8 then 0x1ffeffff7ffc2d else 0x2ffdfffffefc1b)) else (if i < 11 then (if i < 10 then 0x36cffffffffc49 else 0x7fdffffbfeabff) else (if i < 12 then 0x7f7fffefff47ff else 0x7ebfff7ffea3fb)))) else (if i < 20 then (if i < 16 then (if i < 14 then 0x7bfffdffff17ff else (if i < 15 then 0x75ffeffffe8bdf else 0x5fffbffffe57ff)) else (if i < 18 then (if i < 17 then 0x2ffdfffffe2aff else 0x7fdffffd55ffff) else (if i < 19 then 0x7fbffff7a3ffff else 0x7e7fffbf51fffd))) else (if i < 23 then (if i < 21 then 0x7dfffeff8bffff else (if i < 22 then 0x73fff7ff45ffef else 0x6fffdfff2bffff)) else (if i < 25 then (if i < 24 then 0x1ffeffff15ff7f else 0x7fff7bd8ffffff) else (if i < 26 then 0x7fc6f7b8fdffff else 0x7fc9ef78fffbff))))) else (if i < 41 then (if i < 34 then (if i < 30 then (if i < 28 then 0x7fbbde07fbffff else (if i < 29 then 0x7f77bd07fff7ff else 0x7fff7b06fffffe)) else (if i < 32 then (if i < 31 then 0x7e66f705f7fffd else 0x7ea9ef03ffeffb) else (if i < 33 then 0x7dfbc0f7efffff else 0x7bf7a0efffdfff))) else (if i < 37 then (if i < 35 then 0x7fff60defffff7 else (if i < 36 then 0x73e6e0bddfffef else 0x75e9e07bffbfdf)) else (if i < 39 then (if i < 38 then 0x6ff81ef7bfffff else 0x5ff41defff7fff) else (if i < 40 then 0x7ffc1bdeffffbf else 0x1fe417bd7fff7f)))) else (if i < 48 then (if i < 44 then (if i < 42 then 0x2fe80f7bfefeff else (if i < 43 then 0x6da9ce73ffffff else 0x5b66b5adffffff)) else (if i < 46 then (if i < 45 then 0x36c0e739fffdff else 0x36cffff9fdf9ff) else (if i < 47 then 0x6cbbff77fbeffb else 0x5a77ffaff7f7fd))) else (if i < 51 then (if i < 49 then 0x360fff3ff7edf9 else (if i < 50 then 0x65bbeeffefbfdf else 0x5377f5ffdfdfef)) else (if i < 53 then (if i < 52 then 0x30cfe7ffdfbdcf else 0x2db9dfffbefeff) else (if i < 54 then 0x1b76bfff7f7f7f else 0x6ccffff7efc7f))))))
private def modes_7 : List (List Nat) := [[0,0,1,2,3],[0,1,2,1,3],[0,1,2,3,1],[0,1,2,3,4]]
private def badCols_7 : List (List Nat) := [[0x7fffffffffffff,0x36ec631f56afff,0x7ffdad6bfffedb,0x7ffed6b5ffff6d,0x0,0x0,0x0],[0x1fffffffffff,0x7fffffffffffff,0x36ec631f56afff,0x7ffed6b5ffff6d,0x0,0x0,0x0],[0x1fffffffffff,0x7fffffffffffff,0x36ec631f56afff,0x7ffdad6bfffedb,0x0,0x0,0x0],[0x1fffffffffff,0x7fe3fffffffdff,0x36ec631f56afff,0x7ffdad6bfffedb,0x7ffed6b5ffff6d,0x0,0x0]]
private def auts_7 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,2,3,4,6,5,7,8,9,10,11,12],[0,1,2,3,4,6,7,5,8,9,10,11,12],[0,1,2,3,4,7,5,6,8,9,10,11,12],[0,2,1,3,4,5,6,7,9,8,10,12,11],[0,2,1,3,4,5,7,6,9,8,10,12,11],[0,2,1,3,4,6,5,7,9,8,10,12,11],[0,2,1,3,4,6,7,5,9,8,10,12,11],[0,2,1,3,4,7,5,6,9,8,10,12,11],[8,1,10,11,4,5,6,7,0,9,2,3,12],[8,1,10,11,4,6,5,7,0,9,2,3,12],[8,1,10,11,4,6,7,5,0,9,2,3,12],[8,1,10,11,4,7,5,6,0,9,2,3,12],[8,10,1,11,4,5,6,7,9,0,2,12,3],[8,10,1,11,4,6,5,7,9,0,2,12,3],[8,10,1,11,4,6,7,5,9,0,2,12,3],[8,10,1,11,4,7,5,6,9,0,2,12,3],[9,2,10,12,4,5,6,7,0,8,1,3,11],[9,2,10,12,4,6,5,7,0,8,1,3,11],[9,2,10,12,4,6,7,5,0,8,1,3,11],[9,2,10,12,4,7,5,6,0,8,1,3,11],[9,10,2,12,4,5,6,7,8,0,1,11,3],[9,10,2,12,4,6,5,7,8,0,1,11,3],[9,10,2,12,4,6,7,5,8,0,1,11,3],[9,10,2,12,4,7,5,6,8,0,1,11,3]]
private def chkMode_7 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0x1fc00 0xfe0000 0x1fffff000000 0x200007020400 0x1c000f80c1807 0xe001f00306038 0x7003e000c181c0 0x12442108540000 0x2488421000a800 0x8421000049 0x6db90842aa0292 0x5b761084015724 badCols_7 m U b0 b1 b2
private def c7_0 : Cert := .s 0 0x4000242f00a810 0x20473180a0050 0x60c19074aa844 [(30,.ds 0x4b4f42586d17c26 [(20,.s 0 0x40000440000458 0xe200026014 0xa04512ec48 [(36,.ds 0x65d2c498f531c8e1f85e15435 [(3,.s 0 0x40001041100000 0x400e040000404 0x4400a001128c08 [(13,.dc 0x8f1bc55)])]),(42,.ds 0x558f531c8e1f85e15435 [(50,.c 1 0x40040020848 0x4000c440004400 0x4c00112cc4c)]),(50,.c 2 0x5108804 0x4000e400024004 0xe04512cc48)]),(39,.s 1 0x2041140028800 0x8044444418 0x604130446ac1c [(21,.c 2 0x240006004 0x2049300208804 0x204114444ec08)]),(21,.s 0 0x40002540400408 0x630504a004 0x4004564ac48 [(36,.s 0 0x40002001202800 0x604000044c 0x40001041442c48 [(15,.dc 0x6c9273d4b72b8971f8550d41d)]),(14,.dc 0x55cf5318af2587617c1d),(49,.ds 0x634f5358c62dcae1f85e15c1f [(13,.c 1 0x44040448 0x40006440200000 0x600564244c)])]),(14,.c 0 0x44002505440010 0x6340004044 0x404004546c858),(3,.dc 0x1962d87f1b85507413),(10,.c 0 0x42043500028810 0x4006201442014 0x604114146ac40)]),(21,.ds 0x17f4f4ad2585f [(43,.ds 0x578d3314b61581e [(14,.c 1 0x4210c000848 0x8a128644000 0xc040544c84c),(13,.ds 0x1234106f [(49,.c 1 0x82008040448 0x4000242c402000 0x8800564244c)]),(15,.ds 0x7d [(39,.c 0 0x42040108008000 0x910c200004 0x20c800064840c)])]),(14,.ds 0x10435cb61d81f [(15,.ds 0x7d [(39,.c 2 0x40308000004 0x808210604004 0x84011e44c008)])]),(3,.s 2 0x420704a004 0x284d320200804 0x284310f04ac08 [(28,.ds 0x394b5 [(37,.dc 0x1b36252f490d42bc17)]),(22,.ds 0xb5 [(27,.s 0 0x4000800a202000 0x2004203008804 0x4280000d40ac08 [(36,.c 0 0x4000000b00a800 0xd008200004 0x80c00360ac0c)])])]),(22,.s 2 0x4218200444 0x204d720008004 0x204111f60ac40 [(47,.ds 0x17f [(15,.ds 0x1f837 [(10,.c 1 0x2841108000040 0x8728600400 0x2841603408444)])])]),(10,.ds 0x410550d413 [(28,.ds 0xe5 [(39,.dc 0x4f9073307f)])])]),(39,.s 0 0x42041902028800 0x880a12500404 0x28c91105eec00 [(50,.s 2 0x4000001800000c 0x20491000ac804 0x4204111e568808 [(10,.ds 0x55 [(25,.s 0 0x4000801a080008 0x2000102108804 0x46000118548c08 [(42,.dc 0x1572981f),(36,.c 0 0x800a188004 0x4001008440400 0x44000012548c0c)])])]),(27,.ds 0x37024 [(35,.ds 0x11e35c8d [(49,.c 0 0x40008808082000 0x2000800028804 0x4280000c42ac08),(3,.c 0 0x88080ae000 0x40000800100804 0x4080000c52ac08)]),(25,.ds 0xce2981f [(36,.c 0 0x40008008082810 0x100a108014 0x4080000250ac0c)]),(26,.c 2 0x20802a004 0x2888200184004 0x288000c52a818),(3,.c 2 0x20802a004 0x2009200184804 0x288800852ac08)]),(26,.s 0 0x400089000c6000 0x880b10500004 0x8880145ce818 [(49,.c 0 0x400008040ca010 0x2008a00020814 0x28880144ea808),(17,.ds 0x8e [(18,.dc 0x951dc5e)])]),(4,.ds 0x24 [(25,.s 1 0x2841100000810 0x80005c4410 0x284110254ac04 [(33,.dc 0x43ca5),(28,.ds 0xe7 [(18,.c 0 0x40008002046000 0x2041102008004 0x204911004e410)])])]),(3,.ds 0x1f [(20,.s 0 0x809802184400 0x40a0202a004 0x4084801012ac08 [(43,.c 1 0x80000000408 0x410000ae800 0xc800012ac0c)])])]),(47,.s 0 0x42803528004040 0x630840041c 0x280100754c458 [(35,.s 0 0x40042828022000 0x4805540004 0x84200d562448 [(14,.c 0 0x40000825148000 0x806800404004 0x84200d56c048),(49,.ds 0x1b76392c468ee370d51f86f [(22,.dc 0x1b263d1c3bcde2d47f1b836)]),(15,.c 0 0x40000825148000 0x802800400404 0x84200d568448)]),(42,.c 0 0x40000423446010 0x804200100454 0x84000356e448),(13,.ds 0x17f418b52386d0dc24 [(20,.c 0 0x340a022010 0x40006029100014 0x40800027122448)]),(17,.s 0 0x4080242c000458 0x6209540014 0x2801105568448 [(14,.dc 0x410c62d8a62548f1dc370941d)])]),(20,.ds 0xa6 [(13,.ds 0x578e6354cd3146d1583607c13 [(35,.dc 0x4bd1c37c9d),(36,.c 0 0x300a0a2010 0x40006029100014 0x40080033122448)]),(3,.s 2 0x4207108804 0x5a38004404 0x4203f1acc08 [(43,.ds 0x15f3749b [(29,.c 0 0x40082020100400 0x30000a4004 0xc10041acc08)]),(50,.ds 0x65c73 [(28,.dc 0xe435c16)])]),(14,.ds 0x77 [(42,.s 0 0x40040c200a0050 0x84a10004014 0xc00131ac840 [(50,.c 2 0x4003108804 0x40044420080004 0x400131ac840)])]),(10,.ds 0x15413 [(28,.dc 0x156498cf31ca72788e0d417)])]),(18,.ds 0x2585f [(14,.s 0 0x40080d30004040 0x46b0000081c 0xc201704c858 [(50,.ds 0x6552c2387f [(25,.c 0 0x44002520000004 0x6112044040 0x404000204c84c)]),(17,.c 0 0x40000d25048010 0x84b10004044 0xc201506c858)]),(3,.ds 0x135471043945507413 [(50,.ds 0x6587f [(25,.c 0 0x42041122008800 0x4006012000004 0x6043100048c0c)]),(37,.ds 0 [(35,.dc 0x4b4e7)])]),(10,.c 0 0x42043520028810 0x6213002014 0x60c190306ac44)]),(14,.ds 0x77 [(32,.ds 0x104 [(3,.ds 0x1e [(24,.c 0 0x40000101084000 0x4084110400004 0x4408000142880c)]),(4,.dc 0x33426)]),(42,.ds 0x558cc0981e [(24,.c 2 0x4211008810 0x4084a10404004 0x40c08014a885c)]),(3,.ds 0x1e [(24,.dc 0x31c8e)])]),(3,.ds 0x1e [(13,.ds 0x135410e52d85507413 [(35,.ds 0x133470dd [(37,.dc 0x12d39c9d)])]),(24,.ds 0x1b64891a410e51fc5507413 [(50,.dc 0x6c99649ce32d89d17c16)]),(10,.ds 0x2787f17c56 [(25,.c 0 0x42041122088000 0x400620a000404 0x6043118488c08)])]),(10,.s 0 0x42043528028810 0x621b402014 0x60c190342ac44 [(19,.ds 0x9e [(11,.dc 0x18f55d2741cce318b627c13)])])]
private def c7_1 : Cert := .s 0 0x1108b4888 0x4008121200094 0x4108031a6a818 [(47,.ds 0x17e15836 [(23,.s 0 0x10000121814010 0x10010004a004 0x1090000105a458 [(39,.dc 0x4f41e)]),(22,.dc 0x5f5624f8b521c7f1d86e1541d),(17,.s 1 0x50498 0x108021006090 0x812107e40c [(6,.c 0 0x100101058010 0x10000120022004 0x1080002107e450)]),(52,.dc 0x69d3a)]),(53,.ds 0x1ae2585d15835 [(17,.ds 0x1623948d1d81d [(16,.s 1 0x100100000848 0x121450010 0x10800146285c [(28,.ds 0x39c96 [(24,.c 0 0x20100101000000 0x100000004 0x20000011030000)])]),(13,.ds 0x69d3d38cb707815 [(6,.ds 0x3189715c16 [(29,.dc 0),(52,.dc 0)])]),(22,.dc 0x3b8c62d48f17c550dc25),(52,.ds 0x1a5 [(6,.dc 0x6bda63b8c625c7715c26)])]),(22,.c 1 0x100100000848 0x8130294410 0x100031612c5c),(28,.ds 0x69d3a39c87 [(24,.s 1 0x10000110010018 0x1001000c4440 0x100000110d645c [(21,.ds 0xad [(13,.dc 0x6f)])])]),(52,.dc 0x69d3a)]),(6,.ds 0x69cb72b835 [(15,.ds 0x598e52e8aa2587e1d455 [(17,.dc 0x588e325416)]),(10,.s 0 0x14100021402010 0x10a20814 0x14000131ea2c40 [(18,.ds 0x69d95410e631cbe2b8952386f [(4,.ds 0x27 [(13,.dc 0x6e)])])])]),(22,.ds 0xb5 [(15,.c 0 0x4108121200090 0x110404484 0x40080316ac418),(10,.ds 0x57 [(24,.s 0 0x4100001402094 0x110020890 0x40001014a2c0c [(21,.dc 0x167410e52d4aa17813)])])]),(52,.ds 0x698ba [(10,.ds 0x57 [(24,.ds 0xc61b81d [(17,.dc 0x69562394972347e),(28,.dc 0x658e7)])])]),(10,.c 0 0x1001010ca080 0x4008120200494 0x4008031aeac18)]
private def c7_2 : Cert := .s 1 0x10047802880 0x38072294400 0x13583ec84 [(43,.ds 0x15f2d8970f024 [(6,.ds 0x20c37 [(52,.s 0 0x10000121a80010 0x20010400a804 0x1028002504ec50 [(17,.dc 0x69cea3588f1f85e)]),(29,.s 0 0x20020e92010 0x200100028814 0x280120c6ec40 [(26,.c 0 0x120ab8010 0x80000444014 0x801044fe840)])]),(52,.ds 0 [(45,.c 0 0x8021ac6090 0x200100008894 0x102881010ce808),(29,.c 0 0x100001208a6080 0x104208894 0x1008002426ac18),(3,.c 1 0x80100040488 0x10588e880 0x8800526ac0c)]),(29,.s 0 0x120834094 0x22000400a890 0x280100c6ac0c [(19,.dc 0x539073589e1b813),(21,.dc 0x16e53d04358af1f86e17813)]),(3,.c 0 0x28105e82080 0x80100054484 0x280005c7ec08)]),(38,.s 1 0x3001060008c8 0x41602b4080 0x304007ea284c [(4,.s 2 0x41008a0004 0x304062016844 0x300107ce2850 [(10,.ds 0x55 [(24,.dc 0x58cc72fc36)])]),(10,.ds 0x57 [(17,.c 2 0x4021002084 0x104140020844 0x121462cc8),(18,.dc 0x1674d8cf2b4961bc5f15837)]),(18,.dc 0x4d4c72fcad2588d1bc5f)]),(44,c7_1),(45,.s 1 0x121218090 0x2001108848c8 0x21803121a85c [(30,.s 0 0x14101e880 0x4028100200094 0x422800124a858 [(23,.s 0 0x10020040814018 0x4008041042004 0x1422810105a818 [(6,.dc 0x1961fc35)]),(53,.s 0 0x20020041254000 0x1000004040001c 0x30200101444858 [(39,.c 1 0x10000100400818 0x200140056000 0x1020800064281c),(13,.c 1 0x200100040048 0x10020140210010 0x1022000165205c)]),(52,.dc 0x1a75b93e31c961f45d0d825),(22,.ds 0xb5 [(6,.dc 0x52cb72b8861b45d09817)])]),(41,.s 1 0x2000100008d8 0x20021e86090 0x20200131c0e84c [(18,.s 1 0x20100040098 0x2001208068c0 0x22000124a85c [(28,.ds 0xe7 [(13,.dc 0x2ac6d)])])]),(22,.ds 0xb7 [(6,.s 1 0x210100000840 0x10030294010 0x4200131602854 [(15,.c 0 0x210100288000 0x4010021400014 0x4a0013140c050)])]),(52,.ds 0 [(53,.c 0 0x2081002c2040 0x20000121004004 0x30208031046858),(18,.ds 0x3ac96 [(21,.c 0 0x21810004e080 0x10000121200084 0x10a0003124a848)])]),(18,.ds 0x3ac96 [(21,.c 1 0x2001100008c8 0x18120254080 0x21801104e84c)])]),(4,.ds 0x2d827 [(14,.ds 0x6b4bf23c26 [(18,.ds 0x96 [(11,.c 1 0x10142020840 0x38066044010 0x20020105860854),(6,.ds 0xbd1f837 [(29,.dc 0x6bd43338bf2347d0d824)])]),(6,.ds 0x37 [(23,.c 0 0x12780c800 0x10020100000014 0x10820057008850),(29,.ds 0x3ac9f [(41,.dc 0x1a9418ef334b726c8d0d824)])])]),(52,.ds 0 [(53,.s 0 0x20000064040410 0x1000a0054 0x300001070e2c40 [(28,.ds 0x4e906394d733cc7268972346f [(6,.ds 0 [(24,.dc 0x1af6990731835)])]),(39,.c 0 0x100001420a2800 0x8100000014 0x30008006062c10)]),(18,.ds 0xbd2587e [(11,.dc 0xeb31c5f15836),(6,.ds 0xbb1f436 [(24,.c 0 0x10101848010 0x10000100022004 0x1080005106a450)])]),(6,.ds 0x2ec36 [(24,.c 0 0x10100828810 0x10000001082014 0x108001510aac40)])]),(18,.ds 0xbd2587e [(11,.c 0 0x20018063800004 0x30046050410 0x20000101870c54),(6,.ds 0x36 [(15,.c 0 0x10162828004 0x30047040010 0x800111068454),(24,.dc 0x50d043d8e631c971b456)])]),(6,.ds 0xb720c36 [(23,.c 0 0x12780a800 0x20100010014 0x82005701ac50),(24,.dc 0x418c52386d)])]),(6,.ds 0x2fcb720c36 [(24,.s 1 0x10040044440 0x301402b8800 0x101c6ec44 [(28,.ds 0xe6 [(52,.dc 0x69d43410e72ecaf2787d),(18,.dc 0x10531c972346f)]),(52,.dc 0x1a7414c72ec8d1f46f)]),(52,.ds 0x1a73acbb2bc9e2588f1cc5f [(10,.ds 0x56 [(13,.c 0 0x10010072aa0000 0x20810142000404 0x30800130062440)])]),(18,.ds 0x96 [(11,.c 0 0x24030046250400 0x10062804004 0x24000124864c40)])]),(22,.ds 0x3dcce2d83c [(3,.ds 0x1e [(13,.s 1 0x800140090488 0x38130220080 0x8000736b240c [(26,.c 0 0x81202b2080 0x20010104000084 0x2081807042200c)]),(24,.s 0 0x24000141094084 0x20100228880 0x24800011628c0c [(40,.dc 0x511072b813)])])]),(52,.ds 0 [(53,.s 0 0x20000164044408 0x8110220004 0x30008007262c0c [(19,.c 0 0x10008103086800 0x130000004 0x30000037002c08)]),(18,.ds 0x2fc96 [(11,.ds 0xeb35c7617c1f [(10,.c 0 0x4008121a40080 0x10000102020884 0x14018043060c08)]),(3,.ds 0x3ac1f [(14,.c 1 0x106048088 0x10170a24080 0x8037a6800c)])]),(3,.ds 0x1f [(29,.c 0 0x1010282e880 0x14000120200084 0x148000262aac08),(14,.ds 0x73 [(21,.c 0 0x1810520c880 0x102000084 0x10800057208808)])])]),(3,.ds 0x1f [(29,.s 1 0x20104200880 0x1208d4488 0x200062fac0c [(40,.dc 0x1472b49e258831bc5f1581e)]),(14,.s 1 0x110a20880 0x381040c4088 0x20017ae880c [(30,.c 0 0x2000014504c080 0x4028100200084 0x24028005a68808)]),(18,.ds 0x97 [(28,.c 1 0x110010488 0x3810704a080 0x17a7a40c)])]),(18,.ds 0x96 [(23,.c 0 0x12780a800 0x4028100040004 0x482805705ec00),(11,.c 0 0x38062234800 0x4010007040004 0x24028105260c80)])]
private def c7_3 : Cert := .s 0 0x8000a844d0 0x100000540094 0x10108010574448 [(50,.ds 0x65872 [(34,.s 1 0x20000100200c0 0x1000001dc080 0x2100410d68044 [(10,.c 2 0x2000000028004 0x100400dc0004 0x21000105684c0)]),(49,.ds 0x634bd2081f [(15,.ds 0x588e331cbf274961f417 [(3,.c 0 0x4108001040080 0x20000000a8084 0x6008011ce8408)]),(24,.c 0 0x4100001050080 0x20000000a00c4 0x6000011cf0448)]),(24,.s 1 0x100004c8 0x1000001dc080 0x100011d4844c [(17,.c 2 0x100044c4 0x100001540004 0x1157c4c8)]),(15,.c 1 0x10c00488 0x1080001c40c0 0x100010d6844c)]),(53,.s 2 0x1540004 0x108000086044 0x100011552458 [(21,.ds 0x69d6644cc72bc871b835 [(14,.c 1 0x100000040048 0x10008010204000 0x1010041164004c)]),(34,.s 1 0x10004450 0x1004005d0010 0x100010566444 [(52,.s 0 0x20100400000410 0xc6054 0x300004100e6440 [(20,.c 1 0x10100450 0x1000000a6010 0x200004101a6444)])]),(52,.c 2 0x80000a6044 0x20100001140004 0x200080111e6458),(17,.dc 0x58d3e31cb729c97238761b836)]),(34,.s 1 0x103004d0 0x1000000de090 0x100410f4a444 [(17,.dc 0xb72347d)]),(49,.s 0 0x1e92094 0x100010048098 0x2108001c6a04c [(10,.s 1 0x10c00490 0x1080002c00d8 0x100011c4a44c [(17,.c 0 0x10000104a080 0x20080000200c4 0x200801146a458)])]),(13,.s 1 0x10010498 0x1080003c00c0 0x100011d5245c [(17,.c 0 0x100001442090 0x80001004d4 0x10008011572448)]),(15,.s 1 0x1308094 0x1080000c00d8 0x100011f4c44c [(17,.ds 0xb723435 [(10,.s 1 0x10400498 0x100001148080 0x801156841c [(6,.c 0 0x100000028014 0x10000011400010 0x10000001568444)])])]),(24,.ds 0xc62d837 [(10,.c 1 0xc04d8 0x100010a20090 0x11fe044c)])]
private def c7_4 : Cert := .s 2 0x3158004 0x1801040441c 0x40013ff8418 [(35,.s 2 0x101004c4 0x88010d6004 0x480111ee4c8 [(23,.c 0 0x48800806000 0x801158004 0x24001195a448),(22,.ds 0x5b8b6 [(6,.c 0 0x2000080101c000 0x200810400404 0x202400114aa440),(7,.c 0 0x408000ba080 0x8001004084 0x2480114ae408)]),(53,.dc 0x16e)]),(7,.s 0 0x8410390480 0x3446084 0x4001377e408 [(45,.s 0 0x2084004c4088 0x10310084 0x24041075a008 [(24,.c 0 0x4040000096080 0x11308084 0x424000174a00c),(50,.dc 0x19755d15398a6274952141d)]),(50,.s 1 0x10014480 0x484000a8088 0x400135bc40c [(18,.c 0 0x4008403050000 0x12004484 0x404801106c488)])]),(34,.ds 0x5bd17398bb2b8971b4560d426 [(15,.s 0 0x4050002a84010 0x210012140440 0x4240400368454 [(22,.c 0 0x2104020ac000 0x10012400414 0x4240410628450)]),(20,.s 0 0x104028b6000 0x4050002000014 0x42400109a6450 [(53,.c 0 0x20040400090010 0x200010100414 0x20240012126440)]),(25,.c 2 0x2046044 0x40400a90004 0x40012ec6450)]),(6,.ds 0x2ec35 [(13,.s 0 0x50002ab2000 0x10003440014 0x240011de2450 [(53,.ds 0x6b8e333c9a2546f09017 [(17,.dc 0x6bd55398b6298972346d15813)])]),(45,.dc 0x16f29c26)]),(13,.ds 0x6d [(21,.c 0 0x18003252000 0x20050002000004 0x20248011442408),(45,.ds 0 [(53,.c 0 0x80010d2010 0x200010500014 0x202480115c2008)])]),(45,.ds 0x16f [(4,.dc 0x29c26)])]
private def c7_5 : Cert := .s 0 0x2188021d4440 0x31806a20004 0x10208010f6045c [(44,c7_3),(42,c7_4),(7,.s 0 0x100288122b0008 0x200806540404 0x12201014574488 [(34,.s 1 0x2000012004080 0x2200067d0400 0x220041456c484 [(13,.dc 0x624a61bc56)]),(24,.s 2 0x2100100a004 0x2210004d4408 0x220001154a48c [(21,.dc 0x2ac75),(17,.s 2 0x10038008 0x4001011406004 0x400000157a48c [(41,.ds 0x14b [(14,.c 0 0x114c080 0x4000810400084 0x402080156800c),(35,.c 0 0x2080002a004 0x2000811100080 0x200000156a48c)]),(35,.c 1 0x810400408 0x801154080 0x1156a48c)]),(35,.c 1 0x200810400408 0x208000d6080 0x20001154e48c)]),(13,.s 1 0x812100080 0x2208066d0408 0x20801456248c [(36,.c 0 0x2010024c2080 0x8000300484 0x10208012772408)]),(50,.s 2 0x21006028004 0x2210044d4408 0x220001256848c [(39,.ds 0x13b [(16,.c 1 0x10030088 0x2010065c0080 0x420801657000c)])]),(15,.ds 0x7f [(10,.dc 0x18f49cb62949523c55),(22,.dc 0x6396d49d1f354cd1f4760f01d)])]),(34,.s 0 0x210406dc0400 0x14030002210014 0x16220014774450 [(53,.s 1 0x10004450 0x2200067d0010 0x200416564444 [(52,.c 2 0x2026044 0x2004041c0404 0x10200016366450),(13,.dc 0x2986f)]),(15,.ds 0x7e [(22,.dc 0x14a458d72dcaa23857),(10,.c 1 0x10012100440 0x40304028c0010 0x4020010368454)]),(13,.ds 0x6e [(20,.dc 0x6996d538e7354a523855),(10,.c 1 0x10002042040 0x30012680410 0x410c62454)])]),(49,.s 1 0x2010812820000 0x2308062d0448 0x220001586a44c [(4,.s 1 0x10003058010 0x2380120a0040 0x200011c7a054 [(26,.ds 0xd6 [(16,.c 0 0x4452010 0x20010010800014 0x22018004ce2044)]),(10,.ds 0x57 [(17,.dc 0xb62347d)])]),(39,.c 2 0x20000604a004 0x20088002b0004 0x2208016cea408),(22,.dc 0x1976256e31cb7234560d81e)]),(50,.s 0 0x100100128b4008 0x231006540400 0x1420801157040c [(6,.ds 0x2d437 [(15,.s 0 0x110028ac004 0x14010013400000 0x14200005568444 [(41,.dc 0x52ce533897)])]),(15,.c 2 0x7148004 0x390008a4004 0x201017dec408)]),(53,.ds 0x6bcc7 [(21,.c 2 0x21007402004 0x10029014214000 0x1020001365244c),(17,.ds 0x23424 [(22,.dc 0x2386e15425),(13,.c 1 0x10000810030018 0x21804140450 0x1000801517244c)]),(13,.ds 0x29c6e [(10,.c 1 0x812400418 0x298020c2040 0x200080115c245c)])]),(24,.ds 0xc7 [(17,.s 0 0x31801158000 0x1081040041c 0x1157e458 [(52,.c 0 0x1080100e014 0x1800140450 0x1000001116a44c)]),(15,.dc 0x2e87f),(13,.dc 0x2a86f)]),(15,.dc 0x2e87f),(13,.dc 0x2a86f)]
private def c7_6 : Cert := .ds 0x1a75b93e21c36 [(41,.s 1 0x20000800a890 0x40a0a082c00d0 0x4280e01c4a844 [(30,.ds 0xf41bc1e [(4,.ds 0x434c71fc6e0d827 [(20,.c 0 0x2000044100c014 0x20200802010 0x2020060190a844),(14,.c 0 0x2000044104c010 0x20200c00014 0x20200601c48844)]),(7,.c 2 0x201046084 0x2020240308004 0x220044154e888),(20,.c 0 0x4000240806040 0x20020041100004 0x2420060110a84c),(14,.c 2 0x20001208800 0x20640c04004 0x200601e4884c)]),(29,.ds 0xee2986d [(11,.s 0 0x22020020a84090 0x4080a00440014 0x26280820c448c8 [(20,.dc 0x14b43cba298720f017)]),(3,.s 2 0x20806084 0x40a0a00680004 0x4280a20c4e088 [(20,.s 1 0x200800008008 0x20820886080 0x2028002090e08c [(33,.c 0 0x820000984080 0x20000220000084 0x20a20020108008)])]),(14,.ds 0x19143477 [(35,.dc 0x4703f)])]),(20,.ds 0xa6 [(13,.s 0 0x8a0800180010 0x20000c01800094 0x20a804099020c0 [(3,.dc 0x5fd5f318be29c6e0f81d)]),(3,.c 0 0x20800009984080 0x40a0a08000084 0x24a80a0110880c),(14,.c 1 0x4080a080000d0 0x820008984890 0x248a0e01108844)]),(3,.ds 0x1b41e [(14,.ds 0x5f969538bb2dcad1f473 [(53,.c 0 0x200200092c4000 0xa08000004 0x20200801444808)])]),(14,.ds 0x64477 [(35,.dc 0x11c37c3f),(33,.ds 0x10d [(24,.ds 0xc7 [(6,.c 2 0x200208040044 0x20200e84004 0x200009c4c850)])])])]),(15,.s 1 0x4080a080000d0 0x201408cc4098 0x4280e0174804c [(30,.s 1 0x200440440008 0x20410408040c0 0x22404017480cc [(4,.c 2 0x209200140040 0x1641c04004 0x248401d48054),(33,.ds 0x10e [(39,.ds 0x4ecbf [(3,.ds 0x6241f [(7,.c 0 0x208000000080 0x200000084 0x200040008008)])]),(3,.dc 0x1895bd5643cf32f8b725c3c)]),(39,.dc 0x13b49cbf)]),(40,.ds 0x5b94349d1643cb627c960dc1e [(42,.ds 0x645574381f [(29,.c 2 0x200220500004 0x50200284044 0x2400207c8058)]),(50,.c 1 0x210008040048 0x201102018c000 0x220042954804c),(29,.c 0 0x210020348000 0x2811200084044 0x12a010005cc058)]),(39,.ds 0x65d6e57d3e47d0f [(42,.ds 0x5a5564ecbe2781e [(47,.ds 0x17e [(23,.c 0 0x20080094c010 0x8a00000014 0xa48000148008)])]),(3,.dc 0x13d378961f81e)]),(29,.s 1 0x40000288090 0x2000208440d8 0x42c0a006c804c [(36,.dc 0x645262aca5),(20,.dc 0x29c1e)]),(42,.s 0 0x48400008840d0 0x200600440098 0x4a4040174804c [(35,.c 0 0x800801d84000 0x408000000c4 0xa400015480c8),(43,.c 1 0x400000000d8 0x80400cc4090 0xc000174c04c)])]),(7,.ds 0x3d4dc2d43c [(35,.s 0 0x8829016080 0x12844008000884 0x12a48021546800 [(19,.ds 0x3b49e [(3,.ds 0x1f [(49,.dc 0x6386d)])]),(3,.ds 0x1d [(20,.dc 0x6957d5bd5529c5d)])]),(49,.s 2 0x400c221200004 0x20464049080c 0x4208429642888 [(43,.c 0 0x80292d2080 0x2080008000084 0x22884014c2808)]),(20,.s 0 0x10881448090008 0x4269006084 0x10a88021116888 [(50,.s 0 0x14040048094080 0x20440800088c 0x14248421100808 [(36,.c 0 0xc048180084 0x14001029010080 0x1420c02111080c)]),(42,.c 2 0x4221006084 0x8c640190004 0x8c0061116888)]),(14,.ds 0x45872 [(18,.ds 0x17f5b55f454f23a8c62b895 [(42,.ds 0x157 [(43,.c 1 0x40000000888 0x88020244080 0xc040104480c)])]),(42,.ds 0x1554fcf23a8b627417 [(43,.c 2 0x421000084 0x88000684004 0xc0421404888)])]),(42,.ds 0x1554e8b62585d [(43,.c 2 0x40000002884 0x8421290004 0xc8421442888),(30,.c 0 0x4008041252000 0x44240000084 0x4248401442888)]),(18,.c 2 0x5600000884 0x400c221242004 0x14881441052888)]),(42,.ds 0x155 [(43,.ds 0x57cea274971dc24 [(21,.c 2 0x8001006004 0x40420210844 0xc8001646848),(20,.s 1 0x40000000858 0x8421886010 0xc000198684c [(16,.ds 0x83 [(39,.dc 0x4fcbe)])]),(22,.c 1 0x40000000858 0x8421096010 0xc802140684c),(24,.c 1 0x40000000858 0x800000d4010 0xc000184284c)]),(20,.ds 0xa6 [(13,.ds 0xbf2086f [(4,.s 1 0x40000082050 0x20c060110010 0x24c401982044 [(40,.c 0 0x810401090010 0x200020100014 0xa40421192040)])]),(14,.ds 0x72 [(34,.c 0 0x24840400880010 0x14040004014 0x24a50040104840)])]),(22,.ds 0x4e8b6 [(6,.ds 0x35 [(53,.dc 0x1af45d0e3c8ad2087217424),(14,.dc 0x45872)]),(14,.dc 0x45872)]),(18,.ds 0x96 [(11,.ds 0x5d [(53,.c 1 0x40800000858 0x200e60054010 0x24860124084c),(14,.dc 0x1161c835)]),(14,.ds 0x72 [(34,.dc 0x6b97e5b5575091625435)])]),(14,.ds 0x72 [(34,.dc 0x1ae5f96d55d1617435)])]),(49,.ds 0x18d [(3,.s 1 0x200048400808 0x4080a48ad0000 0x429ca0045080c [(29,.c 2 0x204220002004 0x4084a006d0004 0x4290820c42808),(13,.c 1 0x20094048040008 0x2808848290000 0x2289c001cc200c),(24,.s 0 0x22890840290000 0x14a41c00804 0x22a80009c40808 [(50,.dc 0x1972f85e)])]),(18,.ds 0x96 [(11,.ds 0x6396d5793d454f63a8aa25c5d [(53,.dc 0x1ae448f4318af2548217c35)])]),(27,.ds 0xdf [(24,.s 2 0x204208002044 0x4084a00a90004 0x4280809412850 [(40,.c 0 0x4010001690010 0x2810200000804 0x6a00009402850)]),(22,.c 1 0x208008002850 0x2094008290010 0x229ce00402844)]),(22,.ds 0x4e8b6 [(6,.ds 0x35 [(53,.dc 0x6bd173d4aa20824)])])]),(22,.ds 0xb5 [(53,.s 0 0x20000c01290014 0x201a00000858 0x2020046140684c [(39,.c 0 0x208840682800 0x20001a40004004 0x20201008416818),(27,.c 0 0x808296050 0x20001a01000014 0x2020040940684c)]),(14,.s 0 0x4018861284010 0x894a40000044 0x4a80421600858 [(27,.ds 0xde [(24,.dc 0x197374b717835)])]),(27,.ds 0xdf [(24,.ds 0xc5 [(43,.c 0 0x9692014 0x81008000010 0x28000140284c),(3,.dc 0x6597f5b527374c62d8aa2085f)])])]),(27,.ds 0xdc [(35,.c 2 0xc001086004 0x204800110844 0x20208009986848),(40,.ds 0x17e5b542499162787217435 [(13,.c 0 0x210008002050 0x1009300014 0x10a0040139204c),(20,.c 0 0x210008104850 0x4001209000014 0x14a0040119084c)]),(14,.ds 0x29872 [(34,.c 0 0x14000408a80010 0x20884008004014 0x34a80000304840)]),(20,.ds 0xa5 [(3,.c 2 0x204208002004 0xd201980804 0x10288009112808)])]),(14,.ds 0x29872 [(34,.c 2 0x204000140044 0x94440884004 0x10290040344850),(18,.ds 0x95 [(47,.c 0 0x10800821a00010 0x1ca00004014 0x10a18001044048)])]),(18,.ds 0x95 [(47,.dc 0x25835)]),(20,.ds 0xa5 [(3,.ds 0x1a53d4a62146f [(53,.dc 0x1af468a72746e)])])]
private def c7_7 : Cert := .s 0 0x20429e90090 0x194a4a000094 0x2198c63c20840 [(50,.s 0 0x401846a050400 0x13404600080c 0x612000c8f0c08 [(24,.s 0 0x2130008820880 0x40480804cc 0x6000041ce0c48 [(15,.ds 0x7e [(23,.dc 0x1973d0c62f4971541d)]),(16,.dc 0x6598f3c8c62f49623c861741d)]),(7,.ds 0x1f43c [(30,.c 0 0x2028040000880 0x4004044440404 0x6000404478c88),(25,.c 0 0x202800a008880 0x4004028400084 0x60004224d8c08),(22,.ds 0xb7 [(41,.dc 0x14a45cee)])]),(15,.ds 0x1f436 [(23,.c 0 0x200046a808000 0x4008048000444 0x6128006048448),(22,.ds 0xb7 [(41,.dc 0x529173b49a)])]),(6,.ds 0x2e835 [(22,.ds 0xb7 [(41,.dc 0x14a45cee)])]),(22,.ds 0xb7 [(41,.dc 0x14a45cee)])]),(53,.s 0 0x22028861280000 0xa4805041c 0x2210002f052c58 [(34,.c 1 0x10004e002840 0x200486d0410 0x100406462c54),(17,.ds 0x1624f48d [(26,.dc 0x11a370d72dc82),(22,.ds 0xb7 [(16,.c 0 0x8848032850 0x22000229000014 0x22108021422848),(27,.c 0 0x120801402810 0x2008a00020054 0x22008009422c48)])]),(22,.ds 0xb5 [(6,.dc 0x3dc820dc24)])]),(47,.ds 0x5f497 [(26,.s 0 0x10c04c40018 0x14a28238004 0x280802c678058 [(7,.c 0 0x80c25a080 0x200c228020084 0x280842446a008),(13,.s 0 0x2818c00010040 0x1400444001c 0x280802cc62058 [(21,.c 0 0x2c252040 0x201c008000004 0x281c404442048)])]),(15,.s 1 0x28a20090 0x38e00440490 0xe2be68404 [(44,.ds 0x599133acdc2fcad2588d0d81e [(24,.ds 0 [(17,.c 0 0x100009440090 0x2000208028094 0x2800001468448)])]),(6,.s 1 0xa08040450 0x30429c00010 0xe21e68444 [(25,.dc 0x334ab)]),(3,.ds 0x1442ac1e [(29,.dc 0x14e3acbb)])]),(17,.ds 0x17e53d1a448ed1bc560d81e [(24,.ds 0x17f58942258871b8570d41f [(41,.c 1 0x80200d8 0x20a08440490 0xa0146244c)]),(22,.ds 0 [(6,.c 2 0x4208022044 0x134620010004 0x130808422450)])]),(3,.s 0 0x838802210408 0x114a02442004 0x2900021c52488 [(27,.s 0 0x2038803210000 0x14a0a802084 0x2808009c02488 [(44,.dc 0x63d664fcdc31cba2d8851b83c)])]),(13,.ds 0x6e [(34,.dc 0x1bc56),(10,.s 0 0x13000b442090 0x280c0080000d4 0x2808023e42440 [(35,.dc 0x4e91c3b8dd2f8950f435)])]),(10,.ds 0x56 [(24,.dc 0x1625091e31cbf2bc96)])]),(26,.s 0 0x10844ec0018 0x14a6802a004 0x200002c46a8d8 [(34,.s 0 0x408ad8090 0x400c0028d4 0x209044405a840 [(17,.s 1 0xc0028d0 0x94048050090 0x9440406a844 [(22,.c 0 0x10448038090 0x400c402894 0x208040443a840)]),(22,.dc 0x144448de2dcae0d426)]),(39,.ds 0x4e8bd [(43,.c 0 0x800ce82890 0x2000008028094 0x2080004c7a808),(16,.c 0 0x88482b2000 0x2000248800884 0x2008004ce2898)]),(43,.c 0 0xce92890 0x2000028028094 0x2080024c6a848),(16,.dc 0x2fc82)]),(15,.ds 0x4e87d [(3,.s 0 0x2038841a80080 0x10a68028004 0x218002bc68088 [(10,.ds 0x33055 [(44,.ds 0x588af2783c [(39,.dc 0x59cdc2f4aa268972387e)])])]),(6,.ds 0x37 [(40,.c 0 0x2010028028010 0x609440014 0x20004216e8440),(18,.c 1 0x80842040440 0x120863208010 0x80621a68454),(10,.ds 0x56 [(24,.ds 0xc5 [(17,.dc 0x1625791e3d88f)])])]),(18,.ds 0x18e454c52548e [(10,.ds 0x57 [(25,.dc 0x45ccd),(44,.dc 0x1624fcaf)])]),(10,.ds 0x56 [(24,.c 0 0x1300082a8090 0x2000209800094 0x2080841ea8400)])]),(13,.ds 0x6e [(34,.s 0 0x21b004a0000d0 0x44080d0490 0x2080442cd2444 [(17,.c 0 0x80448410490 0x134008042094 0x21b0040462440),(21,.c 0 0x20408650480 0x2094008000084 0x2190442442440)]),(18,.s 0 0x180862210058 0x2004801800094 0x21b80438420c8 [(17,.s 0 0x2118861000090 0xa4000050498 0x208802107240c [(6,.c 2 0x84840000444 0x134020022004 0x80861072450)]),(10,.dc 0x15d529464e8ef1b8550d41d)]),(3,.ds 0x1f [(35,.c 0 0x288080b2080 0x2004029000084 0x2028021ca2408),(10,.ds 0x13a33457 [(44,.c 1 0x4008080488 0x108028220080 0xc021ea240c)])]),(10,.ds 0x13a33457 [(44,.dc 0x5893d2bc9d)])]),(3,.s 0 0x1b8842680080 0x2014200820884 0x218084ac70c08 [(29,.dc 0x15d3bc5e),(24,.c 0 0x2110849800880 0x242082b0084 0x20a0001ef0c08)]),(18,.ds 0x97 [(30,.dc 0x63d3e3d4bf2588f17c55),(10,.ds 0x56 [(24,.c 0 0x2130001000890 0x4200a20094 0x2080801a60c40)])]),(10,.ds 0x56 [(24,.dc 0x63d6257942478f631cbf2b49f)])]
private def c7_8 : Cert := .s 1 0xd308890 0x19080a094090 0x190a07b2a804 [(36,.s 1 0xb00a890 0x810088804d8 0x9c00310ac4c [(21,.ds 0xad [(40,.c 0 0x1000121a800 0x811000400004 0x80100940ac48),(16,.c 0 0xb612084 0x8090080008c0 0x2088c00340284c),(22,.c 0 0x800b602880 0x20005008008084 0x2088100340ac48)]),(17,.ds 0x8e [(16,.ds 0x21c36 [(22,.ds 0x6bd474dd26314b520c6d [(39,.c 0 0x8008032890 0x24001008000094 0x2488800042280c)]),(24,.s 0 0x4801009010090 0x20094008100094 0x24890001130848 [(13,.dc 0xa61b41f)])]),(22,.ds 0x50d3b498c52d46d [(38,.dc 0x4dc36)]),(24,.dc 0x51d37314a71f46d0d81e)]),(16,.ds 0x2d887 [(6,.ds 0x15d31c36 [(22,.c 0 0x4800009490010 0x20095008000014 0x24894003402844)])]),(22,.ds 0xb6 [(15,.c 0 0x1800b008094 0x4081008400090 0x488000348844c)])]),(38,.s 1 0x8000080844d0 0xc0f412890 0x804007786c44 [(23,.c 2 0x4001806004 0x104c06100844 0x10000f916c58),(17,.s 0 0x800c05510880 0x400000049c 0x80400d526c58 [(50,.c 2 0x40080044c4 0x104005500804 0x40d534cc8),(44,.c 0 0x1000080260d0 0x804009500894 0x800401536c48)]),(3,.ds 0x1632181e [(14,.c 0 0x800009584880 0x4004808200084 0x4900807700808)]),(44,.c 1 0x1000080028d0 0x4008394490 0x104401702c44)]),(41,.ds 0x52d1d454ce2d4ab1b8570dc1f [(23,.ds 0 [(35,.c 0 0x80180e800 0x820800100004 0x82000910ac48),(14,.c 0 0xb90c014 0x40a0208000050 0x488060310884c),(20,.c 0 0x4020408802010 0x20b108814 0x48a000310ac48)]),(17,.ds 0x8e [(14,.ds 0x1dc1e [(20,.ds 0x65d4e47d0f314a51f473 [(34,.c 0 0x40802c890 0x24020008000094 0x24880400128844)]),(24,.s 0 0x20820009004090 0x4080a08400094 0x24880801424848 [(15,.dc 0xb61f437)])]),(20,.ds 0x5391b44cc52947d [(33,.dc 0x43c1e)]),(24,.dc 0x47d0f314b71f46d0d81e)]),(20,.ds 0 [(13,.c 0 0xc0b002094 0x200a0008100090 0x2088000318244c),(14,.ds 0x77 [(3,.c 0 0x20800009184080 0x40a0a08000084 0x24880a0310880c)])]),(14,.ds 0x77 [(3,.dc 0x15d31c1e)])]),(39,.ds 0x4ecb7 [(10,.ds 0x5f95e2d8ab1fc5f1581e [(20,.ds 0 [(3,.ds 0x1f [(35,.c 0 0x8080aa080 0x808008100884 0x208080009aac08)])])]),(16,.ds 0x5791e35cce2ac8617c1f [(20,.ds 0 [(35,.c 0 0x8808012880 0x2080000c100084 0x208080049a2808)])]),(3,.ds 0x1f [(35,.c 1 0xcc00888 0x88080a6080 0x8004dae80c)])]),(34,.s 1 0xc2804d0 0x1040883c090 0x804067b8444 [(13,.s 1 0x19000a100090 0x40c2904d0 0x190006f02444 [(17,.ds 0x8d [(22,.c 3 0x180008022044 0x404410414 0x1000c4224d0)])]),(44,.c 1 0x1000081008d0 0x408c94490 0x100400f28c44),(11,.ds 0x5f [(16,.dc 0x14544cd72fcb726c8e20c5e)])]),(10,.s 1 0x11000a000898 0x4080a08a804d0 0x4190a0202ac4c [(20,.ds 0xa6 [(3,.s 0 0x11080b108880 0x2088a2084 0x208802039aac08 [(50,.dc 0x1972f49d23457)]),(24,.ds 0xc5 [(17,.c 0 0x11080802a890 0x24000209000094 0x2488000112ac40)])]),(22,.ds 0xb6 [(40,.c 0 0x4010009402010 0x208228814 0x48000016aac48),(24,.ds 0xc5 [(17,.dc 0x6456346cb723836)])]),(24,.ds 0xc5 [(17,.dc 0x16350c8e)])]),(3,.ds 0x1f [(35,.c 0 0x8088b6080 0x2000000d108084 0x20800005dae808),(22,.ds 0xb5 [(17,.c 2 0x205002884 0x190200404004 0x18000d43a888)])]),(6,.ds 0x37 [(40,.c 0 0x100082bc010 0x400020d402014 0x48000057ba840),(22,.c 2 0x208022044 0x180a02494004 0x18080f62a850)]),(22,.ds 0xb5 [(17,.dc 0x58d5d50d1b23c871dc6e)])]
private def c7_9 : Cert := .s 0 0x28863286080 0x145a46008804 0x14142505ec88 [(43,.s 0 0x8401094084 0x61004028888 0xc8401568c0c [(13,.c 0 0x404200b2080 0x29005300084 0xc80017e240c),(21,.dc 0xea2a875),(29,.c 0 0x80020554480 0x61004080084 0xe10045e8c08)]),(50,.s 0 0x14106400c880 0x244000d0488 0x41494050d8c0c [(25,.s 2 0x244000d0408 0x2c022504004 0x414025d0c8c [(15,.c 1 0x400440488 0x69020084080 0x614025c840c)]),(20,.s 2 0x2d004020004 0x16104409c808 0x14c02112888c [(34,.dc 0x4d11635455),(10,.c 0 0x121041100880 0x400c060000404 0x40480211a8c88)]),(22,.ds 0xb5 [(39,.c 0 0x4008040094480 0x101004400084 0x4149004428c08),(17,.ds 0x8f [(10,.c 0 0x4121061400000 0x4440000484 0x4040421428c88)])]),(17,.ds 0x1975393f4548d2087d07413 [(24,.c 0 0x4121001040080 0x4040014484 0x404004107cc08)])]),(47,.ds 0x17d [(20,.ds 0xa5 [(34,.dc 0x5594e448cf29c8e1d43c),(17,.s 0 0x101821118080 0x86420400008c 0x86802513e008 [(10,.dc 0x1555353f29c6e15c1d)]),(3,.ds 0x1f [(36,.dc 0x13d48887)])]),(18,.ds 0x96 [(29,.s 0 0x921806000408 0x4a22238004 0x80002427e488 [(42,.c 0 0x4082222a000 0x4a02044084 0x84000007e488)]),(17,.s 0 0x961804000088 0x4601058084 0x86840507e008 [(10,.dc 0x5fd555353f318961f86e15c1d)])]),(17,.s 0 0x961804000088 0x4601018084 0x86842503e008 [(10,.ds 0x534ef2d856 [(42,.dc 0x1554fc7d)]),(22,.s 0 0x101821406080 0x86420400008c 0x86042543e008 [(39,.dc 0x17d59d3e49cb5238821fc1d)])]),(22,.ds 0xb5 [(16,.ds 0x82 [(39,.dc 0x17f5953e48d1a354cd0f016)])])]),(20,.ds 0xa5 [(34,.dc 0x5594f448a7238821f8751783d),(17,.s 0 0xc060114480 0x161204000888 0x16c00412ac0c [(35,.c 0 0x28821016000 0x4804100484 0x4802512ec88),(24,.c 0 0x121001006080 0x4240110484 0x4004113ec08)]),(3,.ds 0x1f [(36,.c 0 0x100300a880 0xc020100084 0x806319ac08)])]),(17,.ds 0x8d [(10,.s 0 0x161040028808 0x4061002084 0x40e2146ac88 [(39,.c 0 0x4800002a880 0x101a00440084 0x14184046ac08)]),(18,.dc 0x14f448ea2587d),(22,.ds 0x2dc7d [(42,.dc 0x1554fd1a45cf22d8821743c)])]),(22,.ds 0xb5 [(16,.ds 0x82 [(39,.dc 0x595564fd263546f)])])]
private def d7_0_ch0 : List (Nat × Nat × Cert) := [(54,0x48000000000000,c7_0),(32,0x2100000000,c7_2),(28,0x10000000,c7_5),(45,0x200000000000,c7_6),(49,0x12000000000000,c7_7)]
private def d7_0_ch1 : List (Nat × Nat × Cert) := [(27,0x8000000,c7_8),(7,0x90,c7_9),(14,0x14000,.s 0 0x1b88423c0040 0x14a61c04004 0x1c0023d6c848 [(53,.ds 0x6bcd62d835 [(34,.dc 0x14b45cf234cad1c817)]),(47,.ds 0x5f4d51f835 [(34,.c 2 0x24400008004 0x134006d44000 0x140406768044),(17,.ds 0x17e5893e35ca725c7d1d836 [(29,.ds 0x59cea [(41,.c 2 0x20000148000 0x20a20404004 0xa0056804c)])])]),(50,.s 0 0x184628a4040 0x15404200880c 0x41480054ec848 [(41,.ds 0x14d45cc62d8a627c8f1c85e [(6,.s 0 0x4020462840000 0x43500804 0x40200015e4840 [(15,.dc 0x19752cc6298971f816)])]),(20,.c 1 0x150046000848 0x1c4628a4000 0x14c0051ac84c)]),(34,.c 0 0x104428ac004 0x1b4042540000 0x1c0404768844),(26,.dc 0x4fcea354ba2d8af27c8f1c837)]),(15,0xa000,.ds 0x2947e0d41e [(41,.s 0 0xc628a0048 0x40a0a42440400 0x40802017e844c [(47,.c 2 0x20001108004 0x20e20e40400 0xe0356844c)]),(17,.s 0 0x18c65540000 0x4890a40000444 0x48c1005568440 [(44,.c 2 0x8200140444 0x100221400004 0x8421568448),(3,.ds 0x1d [(36,.c 1 0x90040440408 0x19061100000 0x8802156840c)])]),(22,.ds 0xb5 [(6,.dc 0x195499172dcaa)]),(18,.ds 0x95 [(47,.c 0 0x818c23a00000 0x151a02008004 0x949405048448)])]),(17,0x20000,.s 0 0x24898c60000400 0x14a45540004 0x248e1005560c00 [(44,.c 2 0x4200540404 0x10c621000004 0x8421560c48),(6,.ds 0x35 [(41,.c 1 0x80a40040440 0x20c60020800 0xa0201560c44)]),(3,.ds 0x1d [(36,.c 1 0x94040040408 0x19060020800 0x85001560c0c)])]),(20,0x500000,.ds 0x2941e [(6,.dc 0x6bc35)]),(18,0x40000,.ds 0x95 [(47,.c 0 0x818c23a00000 0x175a02000004 0x969405040448),(6,.c 0 0x20010c63a00000 0x175a46000804 0x241e1425040c40)]),(6,0x48,.c 0 0x20010c63a80000 0x175a46000804 0x249e1425000c40)]
private def d7_0 : D1Cert := .o 0 0x171c46882800 0xc01ca63200014 0x2c9e8025202c18 (d7_0_ch0 ++ d7_0_ch1)
private def d7_1 : D1Cert := .o 0 0x98c60015000 0x718c0a80000 0x2c0000a95049 [(11,0x54a800,.s 0 0x18c60e00808 0x318c10d4000 0x200401dd4849 [(42,.s 1 0x10c61c00000 0x50840094049 0x48421f00849 [(18,.c 1 0x18c41000800 0x90860a54000 0xc8401054849),(43,.ds 0x5791331476 [(29,.dc 0x3acbf27c35),(23,.dc 0x2ec86)])]),(43,.c 2 0x21480c00808 0x290a12d4000 0x80401dd4849)]),(24,0x1000000,.c 1 0x10841094000 0x718c0a01000 0xe1001094049)]
private def d7_2 : D1Cert := .o 3 0x1610000a0248 0xa1020a15400 0xd08000b5448 [(11,0x40800,.s 2 0x121000500a00 0x61020ab4000 0x1c0000fe0e48 [(35,.dc 0x4741f),(40,.dc 0x51437)]),(13,0x50a000,.ds 0x1b81f [(20,.ds 0xa7 [(3,.c 0 0x49110820100200 0x718008a2000 0x11c00009b3608)]),(22,.dc 0x2dc83)])]
private def d7_3 : D1Cert := .plain (.dc 0xb6298951f46d17c06)
private def orbs_7 : List (Nat × Nat × D1Cert) := [(2,0x36c063180001b6,d7_0),(45,0x200006000000,d7_1),(29,0x8420a95000,d7_2),(0,0x54a849,d7_3)]
set_option maxHeartbeats 8000000 in
private lemma modes_7_ok : checkModesOk5 l4_7 cands_7 modes_7 badCols_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_7_ok : checkVmCompatOk cands_7 0x3ff 0x1fc00 0xfe0000 0x1fffff000000 0x200007020400 0x1c000f80c1807 0xe001f00306038 0x7003e000c181c0 0x12442108540000 0x2488421000a800 0x8421000049 0x6db90842aa0292 0x5b761084015724 compat_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_7_ok : checkCandsComplete l4_7 cands_7 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_7_ok : checkAutsOk5 l4_7 cands_7 auts_7 orbs_7 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_7_nodup : cands_7.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_7_ok : chkMode_7 0 (0x7fffffffffffff - (0x7fffffffffffff &&& foldOrbsD1 orbs_7 0)) 0x49190842015400 0x718c6aa0000 0xc0001ab5692 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb7_0_ch0_ok : checkD1OrbsG chkMode_7 compat_7 0 0x171c46882800 0xc01ca63200014 0x2c9e8025202c18 (1 <<< 2) 0x7ebfff7fffecd8 d7_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb7_0_ch1_ok : checkD1OrbsG chkMode_7 compat_7 0 0x171c46882800 0xc01ca63200014 0x2c9e8025202c18 (1 <<< 2) 0x249fde6fffecd8 d7_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb7_0_ok : checkD1Cert chkMode_7 compat_7 0 0x49190842015400 0x718c6aa0000 0xc0001ab5692 (1 <<< 2) 0x7ebfff7fffecd8 d7_0 = true := by
  unfold d7_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb7_0_ch0_ok ?_
  rw [show peelOrbsC 0x7ebfff7fffecd8 d7_0_ch0 = 0x249fde6fffecd8 by decide]
  exact orb7_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb7_1_ok : checkD1Cert chkMode_7 compat_7 0 0x49190842015400 0x718c6aa0000 0xc0001ab5692 (1 <<< 45) 0xf9ce1fdf849 d7_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb7_2_ok : checkD1Cert chkMode_7 compat_7 0 0x49190842015400 0x718c6aa0000 0xc0001ab5692 (1 <<< 29) 0x491f1800fffe48 d7_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb7_3_ok : checkD1Cert chkMode_7 compat_7 0 0x49190842015400 0x718c6aa0000 0xc0001ab5692 (1 <<< 0) 0x491f18c156ae00 d7_3 = true := by decide
private lemma orbs_7_ok : checkOrbsG5 chkMode_7 compat_7 0 0x49190842015400 0x718c6aa0000 0xc0001ab5692 0x7fffffffffffff orbs_7 = true := by
  unfold orbs_7
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffffffffffff - (1 <<< 2)) &&& compat_7 2 = 0x7ebfff7fffecd8 by decide]; exact orb7_0_ok
  rw [show 0x7fffffffffffff - (0x7fffffffffffff &&& 0x36c063180001b6) = 0x493f9ce7fffe49 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x493f9ce7fffe49 - (1 <<< 45)) &&& compat_7 45 = 0xf9ce1fdf849 by decide]; exact orb7_1_ok
  rw [show 0x493f9ce7fffe49 - (0x493f9ce7fffe49 &&& 0x200006000000) = 0x491f9ce1fffe49 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x491f9ce1fffe49 - (1 <<< 29)) &&& compat_7 29 = 0x491f1800fffe48 by decide]; exact orb7_2_ok
  rw [show 0x491f9ce1fffe49 - (0x491f9ce1fffe49 &&& 0x8420a95000) = 0x491f18c156ae49 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x491f18c156ae49 - (1 <<< 0)) &&& compat_7 0 = 0x491f18c156ae00 by decide]; exact orb7_3_ok
  rw [show 0x491f18c156ae49 - (0x491f18c156ae49 &&& 0x54a849) = 0x491f18c1020600 by decide]
  rfl
private lemma solve_cls_7 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_7)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_7_ok vm_7_ok comp_7_ok auts_7_ok cands_7_nodup
    root_7_ok orbs_7_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw0 hd4 hd0 hd2
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero hd0)
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw0
  have hd_eq := disjOrd_eq_of_masks hcid hL4_eq
  have hne4 : (maskDisjOrd (n45TargetMasks cid) != 4) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd4)
  have hne0 : (maskDisjOrd (n45TargetMasks cid) != 0) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd0)
  have hne2 : (maskDisjOrd (n45TargetMasks cid) != 2) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd2)
  have hcase : cid = 5 ∨ cid = 6 ∨ cid = 7 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) != 4 &&
        maskDisjOrd (n45TargetMasks c) != 0 && maskDisjOrd (n45TargetMasks c) != 2) ||
      ([5, 6, 7] : List Nat).contains c) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hne4, hne0, hne2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    exact h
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
  rcases hcase with rfl | rfl | rfl
  · exact False.elim (solve_cls_5 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)
  · exact False.elim (solve_cls_6 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)
  · exact False.elim (solve_cls_7 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
