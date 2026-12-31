import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H4.R1.H2`
(isomorphism classes `['13b']`) via finite orbit-reduced 7-coloring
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

private def l4_13b : List Nat := [0xf,0x71,0x381,0x492,0x922]
private def cands_13b : List Nat := [0xc01,0x1401,0x1801,0x242,0x1042,0x1202,0x114,0x214,0x814,0x1014,0xa4,0x224,0x424,0x1024,0xc4,0x144,0x244,0x444,0x844,0x1044,0x884,0x1084,0x504,0x1104,0x604,0xa04,0x1204,0xc04,0x1404,0x1804,0x118,0x218,0x818,0x1018,0xa8,0x228,0x428,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0x1110,0xa10,0x1210,0x1810,0x10a0,0x620,0x1220,0x1420,0x8c0,0x10c0,0x540,0x1140,0x640,0xa40,0x1240,0xc40,0x1440,0x1840,0x1880,0x1500,0xe00,0x1600,0x1a00,0x1c00]
private def compat_13b (i : Nat) : Nat := (if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1bdffff7fffff7fffff8 else 0x15bfdfefffffeffffff8) else (if i < 3 then 0xe7ffddfffffdffffff8 else 0x3fe3fffffefffffeffc7)) else (if i < 6 then (if i < 5 then 0x3f2d7ffff7fffff7ffc7 else 0x27efeefbfffffbffffc7) else (if i < 7 then 0x3fffffbfffffbf3f7c3f else (if i < 8 then 0x3ffffe7fffff78fef43f else 0x3ffffd7ffffed5ebfc3f)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3ffffcbffffdcb57dc3f else 0x3ffffbfffffbffcf83ff) else (if i < 12 then 0x3fffe7fffff7f8fec37f else (if i < 13 then 0x3fffd7ffffefe6bdc3ff else 0x3fffcbffffdfcb57c1ff))) else (if i < 16 then (if i < 15 then 0x3fff3fffffbfffc03bff else 0x3ffcffffff7fff303fbf) else (if i < 17 then 0x3fe3fffffefff8f03777 else (if i < 18 then 0x3f9afffffdffe6b02fff else 0x3f57bffffbffd5e03eff))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then 0x3f2d7ffff7ffcb501def else 0x3effbfffefffd5cbbaff) else (if i < 22 then 0x3eff7bffdfffcb4799ff else (if i < 23 then 0x3dfeffffbfffe63d6fbf else 0x3dfdffbf7fffcb175dbf))) else (if i < 26 then (if i < 25 then 0x33fbf7feffffe0bce77f else 0x2bf7ff7dffffd0eaf67f) else (if i < 27 then 0x27efeefbffffc856d55f else (if i < 28 then 0x1bdffff7ffffc4a9eefe else 0x15bfdfefffffc215cdfd)))) else (if i < 34 then (if i < 31 then (if i < 30 then 0xe7ffddfffffc143dcfb else 0x3fffffbf3f7c3fffffbf) else (if i < 32 then 0x3ffffe78fef43fffff7f else (if i < 33 then 0x3ffffd55ebfc3ffffeff else 0x3ffffc8b57dc3ffffdff))) else (if i < 36 then (if i < 35 then 0x3ffffbffcf83fffffbff else 0x3fffe7f8fec37ffff7ff) else (if i < 37 then 0x3fffd7e6bdc3ffffefff else (if i < 38 then 0x3fffcbcb57c1ffffdfff else 0x3fff3fffc03bffffbfff)))))) else (if i < 58 then (if i < 48 then (if i < 43 then (if i < 41 then (if i < 40 then 0x3ffcffff303fbfff7fff else 0x3fe3fff8f0377ffefff7) else (if i < 42 then 0x3f9affe6b02ffffdffff else 0x3f57bfd5e03efffbffff)) else (if i < 45 then (if i < 44 then 0x3f2d7fcb501dfff7ffef else 0x3effbfd5cbbaffefffff) else (if i < 46 then 0x3eff7bcb4799ffdfffff else (if i < 47 then 0x3dfeffe63d6fbfbfffff else 0x3dfdff8b175dbf7fffff)))) else (if i < 53 then (if i < 50 then (if i < 49 then 0x33fbf7e0bce77effffff else 0x2bf7ff50eaf67dffffff) else (if i < 51 then 0x27efeec856d57bffffdf else (if i < 52 then 0x1bdfffc4a9eef7fffffe else 0x15bfdfc215cdeffffffd))) else (if i < 55 then (if i < 54 then 0xe7ffdc143dcdffffffb else 0x3dfdfcbf7ffdbf7ffdbf) else (if i < 56 then 0x2bf7fc7dfffe7dfffe7f else (if i < 57 then 0x27efec3bfffd7bfffd5f else 0xe7ffc1ffffcdffffcfb))))) else (if i < 68 then (if i < 63 then (if i < 60 then (if i < 59 then 0x3eff4bffdfdbffdfdbff else 0x33fbc7feffe7feffe7ff) else (if i < 61 then 0x27efc2fbffd7fbffd7df else (if i < 62 then 0x15bfc3efffcfefffcffd else 0x3e573fffebbfffebbfff))) else (if i < 65 then (if i < 64 then 0x3e2d3bffd7bfffd7bfef else 0x3d98ffffbd7fffbd7fff) else (if i < 66 then 0x3d2c7fbf777fff777fef else (if i < 67 then 0x3382f7fefcfffefcfff7 else 0x2b43bf7dfafffdfafff7)))) else (if i < 73 then (if i < 70 then (if i < 69 then 0x27216efbf6fffbf6ffc7 else 0x1b12bff7f9fff7f9fffe) else (if i < 71 then 0x15085feff5ffeff5ffed else (if i < 72 then 0xe053ddff3ffdff3ffeb else 0xe7f39dfcfffdfcffffb))) else (if i < 75 then (if i < 74 then 0x15bcdfaf3fffef3ffffd else 0x3d3f774fffff4fffffe) else (if i < 76 then 0x1abc6eaffffeaffffdd else (if i < 77 then 0x267ec59ffffd9ffffdb else 0x1fddc7ffffc7fffff8)))))))
private def modes_13b : List (List Nat) := [[0,1,2,3,4]]
private def badCols_13b : List (List Nat) := [[0x3fffffffffffff,0xffffc00fffc00fffdf,0x1f1fddc7f1ccc7f1ccef,0x2f65efd97257d97257fb,0x37ab7eead4bd6ad4bd7d,0x0,0x0]]
private def auts_13b : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,8,7,9,11,10,12],[0,1,3,2,5,4,6,8,7,9,11,10,12],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,3,2,7,8,9,4,5,6,10,11,12],[0,1,2,3,8,7,9,5,4,6,11,10,12],[0,1,3,2,8,7,9,5,4,6,11,10,12],[1,0,2,3,4,7,10,5,8,11,6,9,12],[1,0,3,2,4,7,10,5,8,11,6,9,12],[1,0,2,3,7,4,10,8,5,11,9,6,12],[1,0,3,2,7,4,10,8,5,11,9,6,12],[1,0,2,3,5,8,11,4,7,10,6,9,12],[1,0,3,2,5,8,11,4,7,10,6,9,12],[1,0,2,3,8,5,11,7,4,10,9,6,12],[1,0,3,2,8,5,11,7,4,10,9,6,12]]
private def chkMode_13b (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x7 0x38 0x3fffffc0 0x3fffffc0000000 0x3c00003c00003c0 0x3c00003c00003c00 0xffc0000fc0000fc018 0x100c400304400304400 0x2030040c08040c08040 0x1c1c19870108870108a8 0x2e652819421019421003 0x35a842aa14012a140105 0x3bd2b774a82234a82236 badCols_13b m U b0 b1 b2
private def c13b_0 : Cert := .s 0 0x1000400840900c38 0x20011080200800000980 0x101806000c01045b8 [(59,.ds 0x8993c [(32,.s 0 0x20080000008000800008 0x100408100104430 0x801006000009044a8 [(68,.dc 0x26e892074fcba1d856),(64,.dc 0x9ae1c7dddf705062e8560b826)]),(67,.c 0 0x200800000000c0804400 0x90100408000100130 0x200101006080c01044a0)]),(32,.s 0 0x5100401800904820 0x20001000008900001c10 0x200041006090001044a0 [(3,.ds 0x1f [(39,.dc 0x1c14f11e)]),(64,.c 0 0x20010000000900800c00 0x5100001800905030 0x15100200100104ca0)]),(36,.ds 0x4f126 [(10,.s 0 0x20180000008040800400 0x190180001080000190 0x200501802080c0000480 [(3,.dc 0x4f01e),(5,.dc 0x8653f3f8bc11c2a)]),(62,.ds 0x226 [(66,.c 0 0x20000000008040800820 0x80001080800190 0x200400802080c0000880),(30,.dc 0x9aa017ddc16e56d48cbf10c3d)]),(30,.s 0 0x20001000000040904020 0x1c0000001000800118 0x1c10002000401040a8 [(11,.ds 0x21c854a71782f [(14,.ds 0x26e87e172e85c [(5,.dc 0)])])])]),(12,.s 0 0x11000608800900120 0x20000000000840805010 0x200111004080c01041a0 [(3,.s 0 0x20000000200840800008 0x10080408800801180 0x200100804080c0004188 [(20,.dc 0x79db929c3d)]),(55,.dc 0x9ba25856017dde75dcf629c2f),(62,.c 0 0x200040000008c0801000 0x11100408800800130 0x151006080c00010a0)]),(39,.ds 0x13c [(35,.s 0 0x20000000008800800400 0x4100000800104130 0x200041002080001044a0 [(3,.dc 0x7053c47c1e),(55,.dc 0x896155a8bc)]),(62,.ds 0x226 [(66,.c 0 0x20000000008000800c20 0x80000080800190 0x20040080208080000c80)])]),(62,.ds 0x226 [(66,.c 0 0x20000000400840800c20 0x80000880800190 0x200400802000c0000c80)])]
private def c13b_1 : Cert := .s 0 0x20000201800400968 0x200200000009c0007c00 0x200001000010c40047e8 [(60,.s 0 0x21080200100401400 0xc1000001040000348 0xe00800001c00014c8 [(20,.ds 0x5c96d3f8a218c4f [(30,.c 0 0x41000200040500008 0x20081000001000001000 0xc0000001040101288),(22,.c 0 0x1000201000500008 0x20021080000180000000 0x20080001180100288)]),(14,.ds 0x75 [(7,.c 0 0xe0000400040400008 0x21000001100005000 0xc1000200140004088),(46,.c 0 0x20041000200000000148 0x81000400100001200 0xc0000600080004348)]),(46,.c 0 0xc0000600000000148 0x200a0080000180001400 0x600802001800017c8),(62,.ds 0x26f831e13f84d [(66,.ds 0x215 [(7,.dc 0x3d83f)])])]),(59,.ds 0 [(55,.c 0 0x600044502428 0x20004800000004002240 0x4800400040104668),(20,.dc 0x9ae1e825725b9072d8a21b02a),(67,.dc 0x872095c96e0f82a),(46,.dc 0x1725b82a)]),(20,.ds 0x5d8a6 [(6,.c 0 0xe0000600800100868 0x20080001980003800 0xc0180200184002048),(66,.ds 0 [(55,.dc 0x2158252347cf63506c)])]),(46,.ds 0x176 [(6,.c 0 0xe0000600804000868 0x20020080000980003c00 0xc0080200180007448),(62,.dc 0x9ae166fd725b9073486f19c2a),(66,.c 0 0x20080400984004c20 0x60000200800003900 0x40180200180004780)]),(62,.ds 0 [(55,.c 0 0x20000000000044003c28 0x4000001804402a40 0x44000200840401468),(66,.s 0 0x20000001804000be0 0x200200000009c0003c00 0x400002011c00037c0 [(22,.c 0 0x60000200940402c00 0x24000001804000b20 0x441000001c40024a0)])]),(66,.ds 0 [(55,.dc 0x2158256d478d41382a)])]
private def c13b_2 : Cert := .s 0 0x200010002080044028c0 0x101000009144083e38 0x201001000001c00054f8 [(23,c13b_0),(15,.s 0 0x101000601800108138 0x2000100000094000bc00 0x100100401144103fb8 [(31,.ds 0xff [(11,.dc 0x9be155c96d48ca21fc5c12c43),(59,.dc 0x9a9df5bcfd3507f1b05612c43),(62,.c 0 0x101000400004003438 0x2000100000108400a300 0x20140000200080009438)]),(55,.s 0 0x2000500000084000b800 0x101000401800108638 0x144000600040103c38 [(26,.dc 0x9b9f777db75c8d218c5608c1e),(59,.dc 0x1de6d86b),(54,.c 0 0x20101000400800100c38 0x108000180000b800 0x140080601000108438)]),(59,.dc 0x9be1c40cf61fc6c15843),(62,.ds 0 [(66,.s 0 0x20001000400804008880 0x1000001940009730 0x20040000200140001cb0 [(13,.dc 0x9be16418f61b83d0a823)])])]),(65,c13b_1),(55,.s 0 0x20000000408044482c20 0x5800001804187010 0x20045800208840104c00 [(68,.ds 0x891b749c6b [(6,.ds 0x28837 [(14,.c 0 0x20000800200800000840 0x10080409800003800 0x10880608000006040)]),(9,.ds 0x4b [(12,.ds 0x1775a93f478f71d84d [(62,.dc 0x2254f91c3d84f)])])]),(9,.s 0 0x5000600840504820 0x20001000001800001c18 0x20044000400040104628 [(59,.c 0 0x20000000408040100438 0x10080208000400200 0x10080600040504438),(39,.c 0 0x1000208000401c38 0x20005000009800104800 0x44000001800105638)]),(3,.ds 0x1e46dd6a4f09d1d45c0d81e [(10,.dc 0x81df1765bf6c5774fd1c35457),(46,.dc 0x26b5b8a219837)]),(6,.ds 0x28837 [(14,.dc 0x13c1d85c)]),(54,.ds 0x1b7 [(60,.ds 0x1e4 [(19,.dc 0x26b785be49c66)])])]),(59,.s 0 0x20100000408044102428 0x2081040821d0 0x1001006000c01045e8 [(9,.s 0 0x201800002000c0404400 0x190000408100100030 0x200100004080c0104620 [(3,.ds 0x9a9765b53c41cff2dca612c1e [(14,.dc 0x26b5dd6a4fd063f4b21d44f)])]),(22,.ds 0x9ba275a8fe2c8a71d83d0bc1f [(67,.dc 0x21c4fcd5)]),(64,.ds 0x207 [(6,.s 0 0x20180800200000000040 0x180000000100182438 0x900200080104478 [(26,.dc 0x87a07764d408c1e),(62,.c 0 0x100000200000082078 0x20010000000100082400 0x110100000180000478)]),(67,.dc 0x9ba1c3f8d5288760f42a)]),(67,.c 0 0x800608004102160 0x20000000008144086410 0x200009002000c00045c0)]),(64,.s 0 0x100000201800100938 0x200000000009c0007c00 0x201000000010c41047b8 [(19,.ds 0x21e7d9e4715b63f49b0d81f [(8,.c 0 0x20001000000840001c28 0x11000201800080900 0x101002000c0001528),(5,.s 0 0x940181c20 0x20084040001800080040 0x84040201140001cc0 [(31,.c 0 0x84040200000000840 0x10000001000101c20 0x94040000080180460)]),(12,.dc 0x9ba1981df179db13d8a72701e),(20,.dc 0x785c15b4ff2881e)]),(6,.ds 0x8796d350a21b0360a823 [(35,.ds 0x11f [(10,.c 0 0x200800000078 0x20010000000900000400 0x110100000104000478),(62,.dc 0x9aa2581dc55bd1c3546b0b826)]),(62,.dc 0x9aa0748d070b826)]),(54,.s 0 0x111000000104102c20 0x20101000001884004110 0x20010000200980006c80 [(3,.s 0 0x1000200104003c08 0x20005040001804104800 0x4040001980107488 [(8,.dc 0x26a6d96d48cff1b043)]),(12,.dc 0x18c46)]),(62,.c 0 0x20100000000144003c38 0x10000001884002b00 0x1100002009c00014b8),(67,.s 0 0x20080000000884006020 0x80000001140003f10 0x200000002009c0005c90 [(20,.ds 0xa2 [(26,.dc 0xd718c23)])])]),(8,.ds 0x47843 [(19,.s 0 0x20000000408840480c20 0x80040001800081108 0x200c0040208040001c08 [(31,.c 0 0x20001000408000400c28 0x41000209000001900 0x20040000200080080508)]),(46,.c 0 0x181000400004003c28 0x20001000000880006910 0x201c0000200880005408),(62,.c 0 0x1000208044403c38 0x20001000009884002900 0x201400000008c0001438)]),(35,.ds 0x11e [(7,.s 0 0x1c0000400800480428 0x4040000940187000 0x1c4040200040104488 [(4,.dc 0x9ba19845b14f11f3d8761b023),(39,.ds 0x26e886198453e [(3,.dc 0x2696d96a4f11f26c66)])]),(20,.ds 0x5dd0329c4d [(12,.c 0 0xc0040200800080248 0x408940181030 0x1c0140408044100268)]),(46,.ds 0x9adf65d91c3589c1b84e [(6,.s 0 0x1c0000400804080068 0x20000000000900087400 0x201c0000200000004448 [(4,.dc 0x9ba19855c75dd6a478d41b023)])]),(62,.dc 0x855c1)]),(46,.ds 0x5dca7 [(12,.c 0 0x1c0040400004180268 0x20100000000184085010 0x200c00402000800042c8),(62,.ds 0x215705725b4d21ac2a [(31,.dc 0xfe15837)]),(32,.c 0 0xc0040400004102a68 0x20000000000104086c10 0x200c00402000000046c8)]),(20,.ds 0xa7 [(12,.c 0 0x1c0040200004080248 0x101000008144181030 0xc11400080c01002e8),(32,.dc 0x12740c4d)]),(62,.ds 0 [(66,.dc 0x2157056d3fc2a)])]
private def c13b_3 : Cert := .ds 0x831c54f13548d1e2887e17023 [(63,.ds 0x7e443 [(22,.ds 0x85cb2 [(20,.ds 0xa7 [(67,.ds 0x269879ff77d2747d032d8a2 [(30,.dc 0x48d1c)]),(32,.ds 0x103 [(36,.dc 0x9ae117fd27418b62881e)])]),(67,.dc 0x21c4f92747d1740cf617856)]),(46,.ds 0x21f5c903 [(44,.ds 0x9a61e7fddf5d91c1f05f1581e [(66,.ds 0x9adfe15c46 [(6,.dc 0x2167f5c15c966)]),(6,.dc 0x6317037)]),(66,.dc 0x26b859fd7051c41c7c17c46)]),(64,.s 0 0x80000100140101c00 0x20080000001c00000140 0x8000001d40001d40 [(59,.dc 0x26e81df97150315c430d81e),(3,.dc 0x1701e)]),(66,.ds 0x217 [(12,.dc 0x9be167f5c14fd1c40c7c18c46)]),(67,.ds 0x21f [(32,.dc 0x26f8713f4990318c5f)])]),(62,.ds 0x5c8b2 [(64,.ds 0x9aa06759c15751c27443 [(59,.dc 0x81dd77155c45d033d89c0981e),(6,.dc 0x12740c6315837)]),(66,.ds 0x85dd7 [(12,.c 0 0x20060400000c00088140 0x20000408940089010 0x40400488440000140),(8,.c 0 0x20020000408840488c00 0x60400001c00088110 0x20040400088440000c00)]),(8,.ds 0x43 [(19,.dc 0x26f7593f4709c18c5f1181e),(58,.c 0 0x20020400400800408008 0x20800009840009910 0xc00488040401808)]),(58,.ds 0x1d7 [(12,.c 0 0x20020000000840088058 0x20400408900089000 0x400488040000058)])]),(64,.ds 0 [(59,.ds 0x9be06759032705610c37 [(67,.ds 0x21c [(19,.ds 0x9b [(8,.dc 0x15c46)]),(43,.ds 0x15b [(32,.dc 0x45d06)])])]),(8,.ds 0x87c43 [(19,.c 0 0x20080000000840001c08 0x100105c00000900 0x80100104440081408)]),(67,.ds 0x21f [(32,.dc 0x21981c9c18c5f)])]),(22,.s 0 0xe0400188400400c08 0x20800089900180910 0xc0d00005c00104508 [(30,.ds 0xf6 [(34,.dc 0x9aa177055b3dcb627443)])]),(46,.s 0 0x20000480800189c00 0xe0400000d00088158 0xc0500084400005c48 [(44,.ds 0x1de5995b [(10,.dc 0x15c36)]),(59,.dc 0x1de15c36)]),(59,.ds 0x21f75d03 [(8,.c 0 0x200a0400008040008408 0x2010018c400008110 0x80500104440084408)]),(8,.c 0 0x20000101c00088108 0x20020000088840089c10 0x2000010000d440004d08)]
private def c13b_4 : Cert := .s 0 0xc0400108404100c28 0x2000000000898400c910 0x201c0400080c8008c408 [(38,.s 0 0x20000004000800188c20 0x10480001980488110 0x20010480004184400c80 [(68,.ds 0x2245c87f [(12,.c 0 0x20000040004800009000 0x100000400900108100 0x100040404080101080),(35,.dc 0x9aa265dd032987c)]),(12,.ds 0x26987a166d97740c6311c1e [(31,.dc 0x26a866116c576298460b826)]),(59,.ds 0x1e [(46,.ds 0x172 [(50,.dc 0x21f5dd03),(67,.dc 0x21f40cfe)]),(67,.dc 0x9ae0677dd6418fe2c8a711c27)]),(3,.ds 0x1e [(11,.c 0 0x40401000588008 0x20000000004100088900 0x20000044005080100808),(46,.dc 0x9ad76348a615c46)]),(46,.c 0 0x40040400804188420 0x20000000004900088990 0x20040044004080100c80)]),(50,.s 0 0x4008100109c10 0x20010480008400008180 0x10480000500085d90 [(22,.s 0 0xc0404100400400408 0x20000004008100000990 0x200c0400008400084c88 [(20,.s 0 0x484008100500800 0x20000000009400080818 0x20000480000500400088 [(59,.dc 0x87903)]),(55,.dc 0x9adbf6553c49c9f17027),(36,.dc 0x21948d06)]),(36,.s 0 0x40404100100108408 0x20000004009000008990 0x20040400008100084c88 [(55,.dc 0x26a7ddd16d99559d3c2989b),(64,.ds 0x206 [(3,.ds 0x26a805f7745b659d2640ca6 [(10,.dc 0x26e81df16c59248d072703d)])])]),(44,.ds 0x1de5dd66 [(10,.ds 0x21e765945d9624fc1e [(4,.dc 0x9aa19819df6f9674f8430f423)]),(3,.ds 0x7641e [(11,.dc 0x26a745b96d9954fc9c17c43)])]),(46,.s 0 0x20000004400000108880 0xc0404000500008518 0x200c0400000400084c88 [(55,.ds 0x26b7d9de745b619827 [(66,.dc 0x2117ddbe6dd1619c5f15826)]),(12,.dc 0x21918c47)]),(59,.ds 0x1e [(67,.ds 0x9ba1c4fd1640c7f10c23 [(7,.ds 0x3e [(10,.dc 0x9aa1f819964f09b1f03d)])])]),(62,.ds 0x26a855944f90326c23 [(3,.ds 0x9b9924fd16270630f41e [(11,.dc 0x4f1172747f17043)])]),(3,.ds 0x1e [(11,.dc 0x7f17046)])]),(36,.s 0 0x110480180180588020 0x20100000089000080d10 0x20010480008184408c80 [(3,.ds 0x1f [(14,.c 0 0x40109004400808 0x20000000008184004900 0x20000040081080004088),(11,.dc 0x13c2745c),(39,.ds 0x13c [(19,.ds 0x9b [(8,.dc 0xfd2c846)])])]),(14,.dc 0xd21d43f),(62,.ds 0 [(66,.ds 0x854d2 [(7,.dc 0x2165753c2c89b1f056)])])]),(7,.ds 0x2245709c18c3d [(64,.ds 0x206 [(3,.dc 0x9ba017dddf745b7),(67,.ds 0x219 [(59,.dc 0x9ba1c81dd75751726c76)])]),(39,.s 0 0x4840108800504020 0x1c0000008500080418 0x1c4840000c00104488 [(12,.ds 0x26a8661159c630bc27 [(19,.c 0 0x40400100c00180028 0x20000000008900081000 0x20040400008400000088)]),(58,.c 0 0x20100000108100400038 0x4840008800184000 0x1048401009005040b8)]),(22,.dc 0x2697dddf6dcb229c9b),(46,.ds 0x172 [(44,.dc 0x2115d95b)])]),(12,.ds 0x21918c46 [(55,.ds 0x745b65c966 [(62,.c 0 0x20000000000c04088028 0x10480488800089010 0x20150480408400000008)]),(64,.ds 0x206 [(3,.s 0 0x20000000100104001008 0x4040080804104100 0x4040100980185008 [(34,.c 0 0x20000000080404000008 0x10000080100101100 0x20010000000480184108)])]),(46,.ds 0x172 [(44,.c 0 0x400500804088128 0x20100000080800089010 0x100400480080005118)])]),(55,.s 0 0x4840108804504820 0x20040400008404000c08 0x144c40080c00184408 [(4,.ds 0x21574427 [(15,.c 0 0x80400c00108410 0x20004840100800008800 0x48c0100404000c10),(46,.c 0 0x80400c04000c10 0x20004840100800100800 0x48c0100400104410)]),(15,.ds 0x845d96fdb15d91c358a21f05e [(3,.dc 0x1f1348a61fc5c1581e)]),(46,.ds 0x172 [(44,.c 0 0x400500804000c28 0x20000080000800004800 0x100480480000084408)])]),(64,.ds 0x206 [(3,.c 0 0x20000000180404000c08 0x4840080900100900 0x20004840000c80184408),(67,.ds 0x219 [(59,.ds 0x26b8715f3f4d229c7511c27 [(32,.c 0 0x20010000080400000420 0x840080100184010 0x10840000404104420)])])]),(46,.ds 0x172 [(44,.dc 0x2115d95b470d2)]),(22,.ds 0xb2 [(20,.dc 0x2112d89b)])]
private def c13b_5 : Cert := .s 0 0x1c0000188040100868 0x10080089100080910 0x1d00840001c0004148 [(15,.s 0 0x4004500040108820 0x1c0004000500008118 0x1c4000484440000808 [(31,.c 0 0x140000500400100828 0x20000000001080008910 0x20140000184480008008),(55,.ds 0x895bf4dd23 [(3,.dc 0x9adf76e5774d526458f717c1e),(66,.dc 0x26b8453549c27)]),(36,.dc 0x26f89a19859f148d0617c1e)]),(38,.ds 0x5c935 [(31,.dc 0x26f846014dcb627443),(22,.ds 0x648b2 [(20,.dc 0x87d2740ca6)]),(50,.ds 0x192 [(46,.dc 0x5dd03)])]),(46,.ds 0x26b865725991627427 [(50,.ds 0 [(19,.ds 0x9f [(8,.dc 0x59c46)])])]),(62,.s 0 0x20140000088140000808 0x4004089000400970 0x1440040001c0480068 [(34,.ds 0x45903 [(30,.c 0 0x20000004000040400828 0x10080080400080910 0x20150080000440000108)])]),(22,.ds 0xb2 [(20,.dc 0x21f64917418b7),(34,.dc 0x9be196e59245d0327443)]),(34,.dc 0x9be016e59245d0327443)]
private def c13b_6 : Cert := .s 0 0x1000c080c010c401 0x1000109410008018 0x80003844d0004489 [(62,.s 0 0x20000c08050008408 0x4020200009400008051 0x4000000e804400004d9 [(64,.s 0 0x4010000a80400000080 0x200881040000059 0x100002004d00000d9 [(10,.dc 0x805f75e96a3d8560fc2607806)]),(66,.ds 0x216 [(46,.c 0 0x200006004000080c1 0x60200080000008410 0x402002004900004c1),(31,.c 0 0x20000a88410008041 0x60200889000000410 0x40200200480008441)]),(31,.dc 0x5e9725b95f458fd394570d806)]),(65,.s 0 0x21000500050104000 0x4220000204400000041 0x40010006044c01040c1 [(67,.ds 0x87d23 [(38,.c 0 0x200000040001000c1 0xa0200401040000400 0x800004040d00004c1),(10,.dc 0x785cb5dd6e3dc570d806),(0,.c 0 0x800003004100000c1 0x81200401040100000 0x10006004c01040c1)]),(10,.ds 0x229859e1739231581e [(30,.dc 0x16d4d4f7),(46,.c 0 0x21000304000000041 0x20200400010000408 0x12004040800004c9)]),(36,.s 0 0x21000100090100000 0x1200001040000049 0x200002040c01000c9 [(14,.dc 0x831e75b8fd1dc3607806)]),(3,.ds 0x8a5e172c750fc1e [(74,.dc 0x251825e45c967398a2)])]),(69,.ds 0x22e [(14,.c 0 0xc88050000018 0x200b894000000c0 0x7004c00040d8),(6,.c 0 0xc88010100418 0x200b8d400000040 0x8000704480100458)]),(67,.ds 0x21f [(44,.c 0 0x10001880100080d1 0x81000c09040008400 0x88000c800c00044d1),(6,.ds 0x7f96e579363f4e515c36 [(14,.dc 0x39c75)])]),(74,.ds 0x256 [(6,.c 0 0xd88010100418 0x4000200a8d400000040 0x4008000604480104458),(31,.ds 0x2525d96a4dcfd298750981e [(43,.dc 0x257785cb5895c3887f)])]),(6,.s 0 0xb8c410000041 0x200c89000100418 0x8000604480104459 [(66,.ds 0x791c95fd5b4fc23 [(36,.dc 0x15e)])])]
private def c13b_7 : Cert := .s 0 0x2025010d00000d88040 0x202000010c0a8d401 0xd0003840c06044c1 [(28,c13b_6),(39,.s 0 0x4001000308400e00048 0x2001210009000105402 0x2408010100480d8444a [(66,.ds 0x1c95b9622e8b22b43e08c06 [(62,.ds 0x1f7 [(10,.dc 0x24a6956d3f89b1583f0dc0e)])]),(4,.ds 0xf426 [(23,.dc 0x959a55b5623fcba15806),(0,.dc 0x925a5588ff2c8af0f806)]),(0,.ds 0x9296e588ba2c8ad1d43e07c06 [(70,.dc 0x2bc770f41e)]),(7,.ds 0x3d [(19,.dc 0x95e4e6956245cb22989f1580d)])]),(4,.ds 0x215785162b43e0980f [(22,.ds 0x871f1 [(38,.c 0 0x8000c0300411 0x1200805000400000 0x10100040c0400493),(74,.c 0 0x4000000a000c0304400 0x200901400400010 0x101004c0504492),(7,.c 0 0x80000b00400400091 0xc0200801040300400 0x40010000440304493)]),(62,.ds 0x1f1 [(64,.ds 0x949f6791c9699262e823 [(34,.dc 0x1f7785cb6957c2a82603406)]),(74,.ds 0x256 [(7,.c 0 0x6001000000400a08402 0x5000c01040009010 0x2004010e00440000482)])]),(38,.c 0 0x2001010c04000908041 0x4280000001040a09410 0x42810000040c02004c3),(67,.ds 0x21c [(15,.dc 0x2197916745cfe3d8560fc06)]),(74,.ds 0x256 [(44,.dc 0x95cfd2bc0d),(7,.c 0 0x4001000e0004030c400 0x2001000001400809010 0x2000010400440b04482)])]),(34,.ds 0x235879e4458be27c1e [(65,.ds 0x2167c5e1694b229c0d [(74,.dc 0x2097dde42d8aa),(0,.ds 0 [(20,.c 0 0x21010400040100041 0x20200000400401008 0x10000004c04000c9)])]),(62,.s 0 0x6001000400400c08041 0x405000880040081000 0x40040008004c08090c3 [(52,.s 0 0x10000400c08048 0x4000200000040289001 0x40000000004c0e800c9 [(64,.dc 0x949f7694ff2e8aa27006),(66,.c 0 0x1000000400c080c1 0x50100000c0009000 0x40000004c02810c1)]),(21,.ds 0xaa [(22,.c 0 0x880040600009 0x4040200880400000000 0x44400000004c020008b),(73,.dc 0x94a4985df173d173d87c18c1e),(3,.dc 0x94a355dc7c18c1e)]),(3,.ds 0x1f01e [(74,.ds 0x948b6 [(73,.dc 0x2497c5cb574ff27c63),(46,.dc 0x8d5e75dcbc27063)])])]),(1,.ds 0x95dff3f40d [(43,.ds 0x949e77257756cbc2a8a7 [(69,.dc 0x785cb5c95d3fcb22bc0e)])]),(74,.dc 0x95dc956cfd)]),(1,.ds 0xf [(21,.ds 0x94a1f7917f5dd363f4aa07c0d [(65,.dc 0x946197dde75c9674dcf62dc1e),(43,.ds 0x15e [(62,.ds 0x1f7 [(3,.ds 0x1f178576570f62dc7f0dc1e [(64,.dc 0x207)])]),(44,.c 0 0x480040200048 0x11200181000409000 0x110001000c04080ca)])]),(67,.ds 0 [(64,.c 0 0x80003840009800c0 0x80200801040881400 0x88000a840c00054c2)]),(74,.ds 0 [(64,.ds 0x206 [(62,.dc 0x25281df17855c3d8ba0780e),(6,.dc 0x252805e15a95c29c750780e),(3,.dc 0x94a017855c2e8a60780e)]),(3,.ds 0x1f [(14,.dc 0x79d7c5dd6a5895c3f4be0780d),(31,.c 0 0x20000d00000d88408 0x4028200285000089040 0x4008000e8408010044a)])]),(3,.ds 0x1f [(14,.dc 0x7857c5dd6a5895c3f4be0780d),(31,.s 0 0x20000d00000d88408 0x28200285000089040 0x8000e8408010044a [(62,.ds 0 [(64,.dc 0x81d7a5b95c15c36)])])])]),(67,.ds 0 [(70,.c 0 0x80000c000c0b04401 0x81200901000c09040 0x10003040c040c4c1),(64,.c 0 0x800108000c0b04401 0x802003050008010c0 0x80003840c02844c1)]),(74,.ds 0x257 [(31,.s 0 0x4001010e00000108408 0x5200105000c09040 0xc010504080f84448 [(43,.ds 0x939c956caa [(36,.ds 0x1f1785cb5707f [(64,.dc 0x1f7)])])]),(3,.s 0 0x4001000e00040308408 0x5200105000c09040 0x40c000584040f80448 [(14,.c 0 0x4000000b80000c00048 0x1200481040005000 0x1010500040c040c8),(52,.ds 0x20c785a52703d [(63,.dc 0x946077e5e4588ba2c8a715c36)]),(7,.dc 0x23179d6d4d4ba2703d)])]),(3,.ds 0x1f [(14,.c 0 0x2020000c000c0c04001 0x20200b01000801048 0x4000103800c00040c9),(31,.ds 0x4d8fd [(43,.s 0 0x2000000480000300409 0x200181000c09040 0x100080e08449 [(62,.dc 0x207574ff2f0b22bc7c15c36)]),(45,.c 0 0x20000200000c88049 0x2030200401000989400 0x2410000400080100449)])])]
private def c13b_8 : Cert := .s 0 0xa6000400840200842 0x220200003c00001881 0x2860040024c00000c3 [(52,.s 0 0x4020a00004800201800 0x20010100c00400868 0xa001044804010e8 [(66,.c 0 0x20000104c004008e1 0x240100008c0001800 0x40000044c02010c1),(30,.ds 0x95a2e765c9689353d8ae18c06 [(62,.dc 0x95dcb694b20a81e),(67,.dc 0x21f695624d9163dcb22bc2a)]),(0,.c 0 0x20000104c004008e1 0xa0210000800001808 0x800100044802000c9)]),(5,.s 0 0x20000504c004008e2 0x26a00001840001800 0x68001044c02010c2 [(37,.s 0 0x284000402040400060 0x200006000001883 0x2840000040c02008c3 [(66,.c 0 0x20000400040200843 0x24000106000401820 0x40001040c04010e3),(44,.c 0 0x4220000102000400861 0xa0000400040201800 0x42800004020c02000c3)]),(0,.dc 0x87deb765c95dd6218c06)]),(22,.s 0 0x220000102c00400881 0xa6200001840000802 0x2860000024c0200083 [(50,.ds 0x8a619855df649664d80e [(0,.dc 0x21f85df17a5d9655622bc1f),(3,.dc 0x95e2f7c5e9765352bc3d0780d)]),(38,.dc 0x1354bd273f8f62b83d07c0d),(3,.c 0 0x20000100840600809 0x4220200003c00000800 0x42000000024c020008b)]),(38,.ds 0x65d350f41e [(31,.dc 0x12e3fc0d)]),(44,.ds 0x5981e [(67,.c 0 0x8020004102800000841 0xa2000401840201800 0x800044020c02000c3),(30,.c 0 0xc220004000840200801 0x22000103800001808 0x420000010004020108b)]),(3,.c 0 0x4220004002c00000841 0x20200401840201808 0x42000004024c02000cb)]
private def c13b_9 : Cert := .s 0 0xc220404202c04000861 0xa2010001840003c08 0x42804002024d000344b [(21,c13b_8),(62,.ds 0x1f739c3d [(10,.ds 0x4acf62dc56 [(46,.s 0 0x60200400804000428 0x20004202810000041 0x402042020800004cb [(74,.dc 0x95deb64976)]),(45,.ds 0x5b4ff [(1,.dc 0x95e177c5cb5b8fd3dcb615c1e),(6,.c 0 0x20000200804000069 0x4060200001800000400 0x4040000200090000449),(3,.dc 0x966517bdcb5a8d52c81e)]),(6,.dc 0x259945ef72da74bce50dc1e),(3,.ds 0x1e [(74,.c 0 0x1400281040040a 0x62040038c0000000 0x60100000c400048a)])]),(22,.ds 0x35cb2 [(75,.dc 0x965f173d6a4ad2745cf61ac1e),(3,.ds 0x1e [(74,.dc 0x251745ce5a92b)])]),(46,.s 0 0x8024004400804000860 0x22400202c10003809 0x80044042024800000eb [(74,.dc 0x95df1739925d8370a81e)]),(3,.dc 0x946097bdcb694ff18c1e)]),(14,.ds 0x39c75 [(7,.ds 0x25d2c83e [(74,.s 0 0x204501800404020 0x2404202c10003008 0x61060340000408a [(30,.dc 0x7b9cb4b1233d8e61d46e0fc1e)]),(46,.ds 0x172 [(50,.ds 0x195 [(1,.ds 0x22b5980e [(58,.dc 0x1d7)]),(44,.dc 0x177588e31ac63)]),(44,.dc 0x96977588e31ac63)]),(44,.ds 0x162 [(50,.ds 0x195 [(1,.c 0 0x20004100000402008 0x20a00001040005000 0x80010004000608a)])])]),(22,.ds 0xb2 [(75,.dc 0x9662f72d6a5892f45cf61b81e),(26,.dc 0x1d75bd624ad173d8b7),(44,.dc 0x2578bdd7655624acf60780e)]),(46,.s 0 0x20000500c0400086a 0x4222400202810003801 0x420040430248000404b [(75,.dc 0x25a8a5d673d775b9624b806),(67,.ds 0x21e [(44,.dc 0x21f659775892e03406)])]),(44,.ds 0x162 [(50,.dc 0x2578bdd7654f6388630780e)])]),(38,.s 0 0xa201400081010082a 0x2206000018c0003c01 0x2824100040d400248b [(37,.ds 0x5c92e2d836 [(28,.ds 0xe5 [(7,.dc 0x22e87c3e07c06)]),(1,.ds 0xd [(26,.ds 0xd2 [(20,.c 0 0xc0000400044100048 0x200200006004401000 0xc02000040c040104a)])])]),(22,.ds 0xb2 [(20,.ds 0xa6 [(67,.ds 0x97a19 [(59,.c 0 0x80014000044102021 0x80600000080402000 0x4000040c44000a3)])])]),(46,.ds 0x172 [(50,.c 0 0x4220004000000100841 0xa2400400010003c08 0x42804004040000004cb),(6,.dc 0x39436)]),(6,.dc 0x39436)]),(44,.ds 0x162 [(50,.ds 0x1955dce22c863 [(1,.c 0 0xa0400500040402c08 0x220204001000001840 0x2804044000400024ca),(7,.ds 0x3e [(74,.c 0 0x404500050402408 0x2204001000001000 0x2400400040002488)])]),(22,.dc 0x4acf62dc6e1583d),(46,.dc 0x5dce318c3d),(7,.c 0 0x8020000100850000429 0x42a2400003800003000 0x42804100020400024ab)]),(20,.ds 0xe72883d [(26,.s 0 0xa0010602c00500048 0x4222400001840001001 0x4280400202444400049 [(1,.dc 0x945d672cfd35c0d),(31,.ds 0xff [(74,.dc 0x251825ef759cb3f4d4)])]),(22,.dc 0x5bd2b45cf62dc6e),(46,.dc 0x5dce31ac63)]),(22,.dc 0x5bd2b45cf62dc6e1583d),(46,.dc 0x5dce318c3d),(7,.ds 0x3d [(28,.c 0 0x4002850000429 0x2c0604203c00000000 0x2c04002004400004a9)])]
private def c13b_10 : Cert := .s 0 0x8004800180044104820 0x200081800c09840 0x48000008c0d0c0c2 [(28,.s 0 0x4000800180810000840 0x4200401840104820 0x40048004800c01040e0 [(67,.ds 0 [(15,.c 0 0x1808001088a1 0x80400401840008000 0x804004800d0000881),(64,.ds 0x21c77d1f394a217c3e0a806 [(30,.dc 0x1cf575273d8e31783d),(14,.ds 0 [(11,.dc 0x5e)])]),(0,.ds 0x6 [(59,.dc 0x87dd9759c9570e3288750f82a)])]),(15,.ds 0x2511f05e [(0,.ds 0x765d67255b49cf607806 [(11,.dc 0x855f172d5c48cfe3dc7e1701f)]),(3,.ds 0x1f [(62,.c 0 0x4000400480040000808 0xa00081810008800 0xe004018c0008088)])]),(3,.ds 0x1f [(62,.ds 0x95df1765d65d95f3d83707807 [(64,.dc 0x949f777dc95712747ce30d806)]),(14,.ds 0x75 [(7,.ds 0x95ddf7397656d261dc1e [(0,.dc 0x7)]),(0,.ds 0x6 [(59,.dc 0x1d9759c956c1e)])]),(0,.ds 0x6 [(59,.dc 0x207765d67255c3d8e32881e)])]),(0,.ds 0x6 [(59,.ds 0x765d67255b1d43e [(64,.dc 0x1df570e32882a)])])]),(74,.ds 0x176 [(64,.ds 0x25757d1c2e82e [(3,.s 0 0x4000000180000800848 0x42000810c0105802 0x40001000c49040ca [(35,.ds 0x11f [(30,.dc 0xf6)])])]),(3,.s 0 0x500804c00848 0x42000018c0105802 0x40001800c0d040ca [(15,.c 0 0x200101800109008 0x4000480844008800 0x42004010c400188a)])]),(67,.ds 0 [(46,.ds 0x5d807 [(59,.c 0 0x4800048080e1 0xa00100000908000 0x8001800801040c3)]),(64,.s 0 0x8080000100004900860 0x2000010c4005803 0x800000800c08040c3 [(59,.c 0 0x804001000048000e1 0x80800080040900000 0xc000000c01040c3),(35,.dc 0x21c73d5b47cf6354bc03806)]),(0,.ds 0x7 [(22,.dc 0x978ff354b2)])]),(46,.ds 0x5d807 [(59,.ds 0x1725995f2f07c1d43f [(3,.s 0 0x400400004808049 0x4000180000908002 0x44001000801000cb [(14,.dc 0x22b5dd62570ba1dc0d),(69,.dc 0x22f75d663fcd52880e)])]),(3,.ds 0x1e [(62,.dc 0x965f1759720d806),(14,.dc 0x73d7756d1c2f8770d806)])]),(0,.ds 0x7 [(22,.c 0 0x400100044400829 0x4200001884104800 0x44000808c0104089),(3,.ds 0x1f [(15,.c 0 0x400100044100809 0xa00081804009800 0xe000018c0008089),(35,.c 0 0x8000400100044900049 0x4000080804805000 0x44000008400040c9)])]),(3,.ds 0x1f [(15,.dc 0x1f177dd673d5b49cd42881e),(35,.c 0 0x8000000100804c00048 0x4200000840105002 0x4000080040d040ca)])]
private def c13b_11 : Cert := .s 0 0x4804800840584020 0x20000d804080881 0x840481080c044104883 [(3,.s 0 0x400108044400809 0x4214809004104800 0x4044148000c010408b [(35,.s 0 0x10900800580008 0x8004200000840084002 0x800400010404440408a [(70,.ds 0x2375f9673d8b229c06 [(62,.dc 0x8d53c47cd4),(39,.dc 0x2355893c47cd4),(14,.dc 0x23373d62)]),(39,.s 0 0x10080058000a 0x200008804080081 0x800001000800410408b [(62,.c 0 0xc000400008004000009 0x4000008804480000 0x441000080040008b)]),(0,.dc 0x1a75f9623d8b229c06)]),(38,.s 0 0x1480000050080a 0x2006008010c0000801 0x2004100040c410008b [(70,.dc 0x8d5d65e9373f4f6350b728806),(19,.c 0 0x2004148000c0100801 0x200001000480808 0x2006000040c040008b)]),(69,.s 0 0x4100004580008 0xa00809044080800 0x800081090804010480a [(7,.dc 0x25a6897c4f0b62889f1dc3d),(31,.c 0 0x210808004500808 0x8000800109004080800 0x8000a0010008040400a)]),(19,.ds 0x9c [(11,.dc 0x969d1689925f1672dca22740e),(39,.dc 0x2567c5a2649674f8b72881f)])]),(4,.ds 0x651621d426 [(62,.c 0 0xc000404808044000801 0x4000809880400810 0x40044100008c0400083),(47,.ds 0x5f11e [(31,.c 0 0x900080404803 0xa00801000100810 0x8000800005084104013)]),(31,.ds 0xfe [(59,.ds 0x77cd4 [(0,.dc 0x87dd975dc968d3c4d4b728806)])])]),(31,.s 0 0x108084484821 0x4a00809004100800 0x8404810800080184003 [(38,.ds 0x979a65f1373f4d72989d03807 [(59,.c 0 0x10804004180021 0x680400000004480000 0x80400004080400023)])]),(44,.ds 0x162 [(50,.dc 0x6509e)])]
private def c13b_12 : Cert := .s 0 0x90889488c800 0x200c09040101838 0x4000104008c018c0ba [(50,.ds 0x196 [(19,.s 0 0x4408040180800 0x4200101000081040 0x400050c0400008c2 [(64,.ds 0x206598f7 [(3,.ds 0x1f [(62,.dc 0x94a077c5d66541e)])]),(3,.dc 0x13c4dc9d1703f0780f)]),(6,.ds 0x7d836 [(38,.dc 0x8de07651724d4e52885f0981e),(14,.s 0 0x4000400008000000848 0x400000109010001812 0x40040410001000404a [(46,.dc 0x945d172d7259826)]),(64,.dc 0x2527dd97598e50981e)]),(38,.c 0 0x4400050908018 0x410204001000009800 0x41000040404010089a),(62,.ds 0x1f6 [(64,.c 0 0x4000404000040800008 0x4004001000001890 0x440000005000088a),(15,.dc 0x7dd945d8f61f05f0981e)]),(64,.dc 0x207650f62987517c3f0981e)]),(38,.s 0 0x400010c00890988002 0x200001840889078 0x4000000040d40000fa [(11,.ds 0x818e51780d [(31,.ds 0x95a35805363f4be17036 [(19,.dc 0x95da65f1372742a0780e),(15,.c 0 0x4000000c01000100838 0x400410000080008800 0x40040509010803a)])]),(64,.ds 0x2063943e [(1,.c 0 0x800044980078 0x10200001884881000 0x100000048c00000fa)])]),(6,.s 0 0x10d08004000878 0x4200009804105802 0x40400010089018407a [(64,.ds 0x9491c3fcd5 [(52,.ds 0x1a7 [(31,.dc 0x3f4d4)])])]),(62,.s 0 0x10c00840888038 0x4200001804889880 0x4040000000d40008ba [(39,.c 0 0x200009004001828 0x404000008890880810 0x421000189080108a),(64,.s 0 0x4004000800894800800 0x200001044001838 0x40100008d00000ba [(19,.dc 0x7dda7470fd3d89c17c2e0780f)])]),(64,.s 0 0x10010900804980880 0x200001840881038 0x100001000d40008ba [(14,.ds 0x75 [(28,.c 0 0x100810000838 0x4000200801840004800 0x40000008000c00040b8)])])]
private def c13b_13 : Cert := .ds 0 [(31,.ds 0x1a7588fd [(64,.ds 0x21c5f13726c6603c07 [(52,.c 0 0x80010004004900021 0x80a00100000801810 0x800104084084831),(20,.dc 0xd72880d)]),(0,.ds 0x7 [(52,.c 0 0x108084988821 0xa0000c004005810 0xa1000408088c001),(46,.s 0 0x80400400000908021 0x8080000104014801010 0x800040010409408c001 [(70,.dc 0x235865df745cb350bf1d85c),(11,.c 0 0x8000000104000908821 0x20040000088c010 0x200404090004801)]),(20,.c 0 0x8080400808000908021 0x80000805004801810 0x40040000c094088801)])]),(64,.s 0 0x10014900804980880 0x200001840881031 0x80100001040540008b3 [(59,.s 0 0x80800100054880010 0x80214800000104000 0x814804040184092 [(5,.c 0 0x80000900040984021 0x90410800010800000 0x10400004040084083),(0,.s 0 0x80414800040900001 0x90000100004880090 0x10400104044004081 [(28,.c 0 0x80004900010004001 0x80a00000040100010 0x804804040104091)])]),(14,.ds 0x75 [(28,.c 0 0x4900050004021 0x10204801800000810 0x102000008400048a1)])]),(7,.ds 0x3d [(28,.ds 0x194588e2 [(5,.s 0 0x80400d08040100020 0x8080080181000c000 0xc0040d84000c080 [(0,.ds 0x6 [(46,.dc 0x172)])]),(0,.s 0 0x490881000c001 0xa00809040100010 0x80400484010c091 [(46,.c 0 0x4100800108091 0x80404400810008000 0x80400404000004091)])]),(44,.s 0 0x8080400d08040800020 0x8000080180088d011 0x40041040884008c083 [(50,.ds 0x197 [(19,.dc 0x21977dd172d945c96703806)])]),(0,.ds 0x28807 [(46,.dc 0x87dd975dc91d806)])]),(44,.ds 0x162 [(50,.ds 0x1942e89f [(0,.c 0 0x410801080c801 0x80400409040001810 0x48040440004008c001)]),(0,.ds 0x7 [(46,.dc 0x25d77dcb5c9671d85f09c06)])]),(0,.ds 0x7 [(46,.c 0 0x440080498c021 0xa00004004881810 0x8400a0400481000c801),(20,.c 0 0x14808844988021 0xa00005800889810 0x8400a0000c054000821)])]
private def c13b_14 : Cert := .s 0 0x8000a0400c804888820 0x4000c0184098d010 0x404a10c0c050104802 [(73,.s 0 0x200000410c804108881 0x204204001840009060 0x20400000c0c40848e1 [(59,.s 0 0x200080018800018c000 0x200088040000079 0x80000404408c0f9 [(62,.c 0 0x404008044008069 0x2004000088000088010 0x20044000000c00000c9),(50,.ds 0x194 [(39,.c 0 0x22004001080001000c1 0x80000008000080018 0x2804040000000040c9)]),(31,.ds 0x7395b3f4d426c23 [(38,.ds 0x136 [(15,.c 0 0x2080000000000100039 0x280400000080008000 0x400004084008039)])])]),(43,.s 0 0x2000000180040100869 0x20008188000d800 0x8c400c0e9 [(62,.ds 0x1f7 [(15,.s 0 0x2004000000804008880 0x200001840009029 0x40000800440008a9 [(31,.c 0 0x4000400080004008821 0x40200081000001808 0x4040400000080008009)])])]),(3,.ds 0x8a41f [(62,.c 0 0x4000400000840088049 0x200009804089880 0x4040080c40008c9)]),(4,.ds 0x8a427 [(62,.c 0 0x4000404008044008041 0x2004000009800009810 0x60044000008c00008c1)])]),(43,c13b_10),(22,c13b_11),(74,c13b_12),(6,.s 0 0x14808004100879 0x8004a0000d004005800 0x840480000409000407b [(19,.ds 0x59c9d [(35,.ds 0x1724700f [(39,.c 0 0x8000400108800180021 0x40200000800081048 0x4041000800000004b),(67,.dc 0x96a1f69d7f5dd624d49c0a80e)]),(46,.ds 0x1720a80e [(50,.dc 0x6505f)]),(67,.ds 0 [(1,.dc 0x8797c0a80e),(64,.dc 0x96a1c73da36597c5886717c2a)]),(1,.dc 0x17c0a80e)]),(35,.ds 0x969a55f16247cd229c2a [(38,.dc 0x9763781da25e9724d4d42882e),(46,.dc 0x5dd1c3882e),(67,.dc 0x23781ce21d42e)]),(46,.ds 0x172 [(50,.ds 0x194 [(44,.ds 0x19759807 [(59,.c 0 0x4100010000059 0x680404400000000000 0x8040040000000405b)]),(11,.ds 0x5f [(14,.dc 0x8dd9539c751700f)])]),(44,.ds 0x166 [(0,.ds 0x25d3fc07 [(59,.c 0 0x80000100004000079 0x480400400010000000 0x400400080004079)])])]),(67,.ds 0 [(44,.s 0 0x80400908004000860 0x4809080005811 0x8480414000090004043 [(64,.ds 0 [(59,.dc 0x871df68d9259cfd38c7509c06)])]),(64,.ds 0x976074d4ff [(59,.ds 0x87201778d503c07 [(5,.dc 0x6957c4d82a)]),(14,.dc 0x25a65d7c3f4e235c75)])]),(44,.ds 0x166 [(0,.c 0 0x8000000908004000879 0x400a10809010001800 0xa04001080005059)])]),(67,c13b_13),(3,.ds 0x1f [(14,.s 0 0x404100854800009 0x204c09800001880 0x8000410c0804000488b [(59,.ds 0x8ce2b81dc95f0fd [(52,.dc 0x22f68d3c)]),(31,.c 0 0x10c08004800809 0x8400200109014001802 0x840000010009080400b)]),(62,.c 0 0x414800840888009 0x10200409804889880 0x4104004080d400088b),(31,.ds 0x1a7588fd [(0,.ds 0x1a319807 [(46,.c 0 0x400400000988009 0x200104004889800 0x400400104094000809),(20,.ds 0xa2 [(26,.c 0 0x410808000108009 0x410000009080009000 0x410400004084000009)])])]),(44,.ds 0x1623883d [(50,.ds 0x650ba26c66 [(0,.c 0 0x404100050808009 0x10004409000009880 0x410400408040080889)]),(0,.ds 0x7 [(46,.dc 0x765d6724e335c5f07806)])]),(7,.s 0 0x14c00840988008 0x20000d800889081 0x840000040c05000008b [(59,.dc 0x8ce2b81dd6725774d406)]),(0,.s 0 0x400c00840988009 0x40081000c810889800 0x8000c0400c044001809 [(36,.dc 0x23564923394d7)])]),(31,.ds 0x1a7588fd [(0,.ds 0x1d672406 [(59,.ds 0x1d9 [(38,.c 0 0x10c00000908021 0x410400000080888010 0x10400004094000021),(64,.dc 0x77da53f8d42889b)]),(38,.c 0 0x10c00000988811 0x8000200005004889020 0x8400000004094000831),(11,.c 0 0x400908090808801 0x404000c09000184830 0x800441040108010c021)])]),(7,.ds 0x3d [(28,.ds 0x194588e2 [(5,.ds 0x17c4f1354991e38ca21f876 [(0,.s 0 0x4001088001080a1 0x480080184000c000 0x4c0080c050004081 [(46,.dc 0x7657738c75)])]),(0,.ds 0x77dd6725353d806 [(46,.dc 0x1d9)])]),(44,.ds 0x162 [(50,.ds 0x1942e89f [(0,.dc 0x207765d77253f3d89e1d806)]),(0,.dc 0x207765d77257e4fcf61d806)]),(0,.ds 0x28807 [(46,.c 0 0x4004008009080a1 0x404004000800889010 0x8004404004000005081),(62,.dc 0x1df759c93d806)])]),(44,.ds 0x162 [(50,.ds 0x1942e89f [(0,.ds 0x7 [(46,.dc 0x765d7725963889d1f87617006)])]),(0,.ds 0x7 [(46,.c 0 0x400400804888021 0x400000100810889810 0x8400400100000004811)])]),(0,.ds 0x7 [(46,.s 0 0x440080090c021 0x400a00000000889810 0x8000a04004814005801 [(62,.c 0 0x8000404000804888021 0x4000400800889810 0x404400400010000801)]),(62,.dc 0x77dd6724f617c06),(20,.c 0 0x14808844988021 0xa00005800889810 0x8400a0000c054000821)])]
private def c13b_15 : Cert := .ds 0x1f64fcba [(64,.s 0 0x10204882404a00400 0x488205008204b 0x102102004400004cb [(4,.ds 0x27 [(1,.ds 0x3f40d [(45,.dc 0x16a350bc)]),(31,.c 0 0x10a02404802041 0x10200000004802410 0x10200002490200441)]),(5,.ds 0x2f [(1,.ds 0x3f40d [(45,.dc 0x5a8bc)]),(31,.c 0 0x10a00000882061 0x10200082400882400 0x10200000490200461)]),(31,.c 0 0x10a0000488204b 0x10200082404882400 0x1020000049020044b)]),(6,.s 0 0x4014c0a004200040 0x400000888400080439 0x401400249000046b [(45,.ds 0x93d775a8d41b02e [(0,.dc 0x2357c5cb2742607806)]),(13,.dc 0x24a5e86c),(73,.dc 0x24a350ad)]),(1,.s 0 0x4c8a044a02400 0x204882400400038 0x4084c04024ba [(19,.dc 0x739925dd6a4fd163dcb226c1e),(45,.c 0 0x200000c08438 0x20040804480a000 0x4080c40024ba),(15,.dc 0x1cf4ac7f1ac2e0981e)]),(5,.s 0 0xa00c8a000408020 0x4000008820d0282401 0xa102080c020a481 [(23,.c 0 0x10282400800001 0x20048a040000420 0x4000004084c08004a1),(34,.dc 0x92a35765cb4f11639c9f0b806)]),(31,.s 0 0x2000210c00004c0a000 0x400000282404882019 0x200202490608009 [(39,.c 0 0x208404202419 0x200401000a004c02000 0x2404000000490c80419),(10,.c 0 0xc02004008409 0x2404000082090c88010 0x2004010a00090c00409)]),(34,.s 0 0x2000014808400c08008 0x40400048804008a010 0x2004000400454e02008 [(7,.ds 0x3983d [(21,.c 0 0x2000014c08040208001 0x204000400408018 0x400000088440600099),(0,.s 0 0x8400c08019 0x2004010c0801008a080 0x2004014c80400000099 [(70,.dc 0x235648f72f83d),(30,.dc 0x24a7c5cf6959445cf63883d)])]),(0,.ds 0x6 [(73,.dc 0x929f173d9545cf62b86e),(22,.dc 0x1a35fcd42c89d1b026)])]),(10,.ds 0x17f35857 [(3,.ds 0x1f [(39,.dc 0x6593c4b8d4)])]),(3,.c 0 0x200000480a044a0a001 0x400204402010488008 0x210688044602089)]
private def c13b_16 : Cert := .s 0 0x2000004d0a050508400 0x600004082004a8a011 0x200010e08044b02481 [(63,.s 0 0x80004102404c0a060 0x80010c0a050102400 0x8000d084c0d084c0 [(73,.s 0 0x2200004108004108021 0x8000000a40000a048 0x2880040024840000e9 [(10,.dc 0x22b4acf73507e15c36),(30,.dc 0x650f6)]),(64,.s 0 0x90004902004900420 0x8000080205000204b 0x180040000c01004eb [(52,.ds 0x68c6c [(34,.dc 0x81da245cf635cbc2883607806)]),(34,.c 0 0x8000480004090006b 0x90000800414802000 0x180000004c40000cb)]),(1,.ds 0x8ad2b2f00e [(22,.dc 0x87994588d42c86b1581e),(3,.dc 0x7c1ac1e)]),(69,.ds 0x8ada25e93c4acd40bc1f [(28,.dc 0x6517f4fd2c3887c0b81e)]),(3,.s 0 0xd08054d02408 0x1400a00400a041 0x8004c020c01084c9 [(34,.c 0 0x4008404c0a041 0x10c08054102008 0x8000c004c09080c9)]),(0,.ds 0x6 [(22,.ds 0x358b2 [(44,.dc 0x65962)]),(44,.dc 0x6597c5892e2f06f)])]),(38,.ds 0x1350780d [(52,.ds 0x879a63fcf7354bc288570d82a [(22,.dc 0x870a6),(64,.dc 0x87207688f629c6c0b806)]),(64,.c 0 0x80000802054a00079 0x90004802080182400 0x100040040c01004fb),(6,.ds 0x93a1c65cd22a86c0dc2f [(31,.s 0 0x80000804014200043 0x280000c02000102438 0x40000040408018047b [(73,.c 0 0x2080000002000102069 0x280000002080282410 0x200000004084200469)])]),(5,.ds 0x3fc2e [(47,.c 0 0x280000800080302421 0x480000800010488000 0x20000000408060a483),(67,.c 0 0x4020c030a421 0x2480000002010c88000 0x20800000040c0e02483)]),(31,.ds 0xff [(26,.c 0 0x2080000c02080408003 0x680000802000100418 0x408410841b),(67,.c 0 0x2000000c00080b0a401 0x480000002000c88010 0x80000006090602403)]),(67,.ds 0x21e [(20,.dc 0x21f5e97239cd62dca21b806)])]),(14,.s 0 0x2010200508014c02000 0x6000102824048020c1 0x21020460a4800040c1 [(47,.s 0 0x6900009000840000a0 0x80000800410002059 0x6100000004800040db [(22,.c 0 0x100404402039 0xa00800004006000 0x4008008004800040bb)]),(30,.ds 0x879c9694f6398230780e [(5,.c 0 0x2080000102050c06003 0x690010082400002020 0x2100002004400040a3),(64,.dc 0x8720759d2c388d22e806)]),(1,.s 0 0x90004608004c02080 0x80000182400802078 0x100005084840040fa [(69,.ds 0x22b [(43,.dc 0x15c2e86b)])]),(4,.ds 0x23 [(52,.ds 0x21e725a64f0ba [(64,.dc 0x8720768d16348bc0f83609806)]),(67,.c 0 0x2080000302410c000c1 0x90000408004002010 0x1000460a4840060c1)]),(5,.c 0 0x2280000302410c020c1 0x49001048a000002020 0x2100006084800040e1),(3,.ds 0x13c2e81e [(64,.c 0 0x14282000800049 0x10000182414002080 0x100001004848040c9)]),(67,.c 0 0x2080000302410c000c1 0x490010488004002000 0x1000460a4840060c1)]),(62,c13b_15),(64,.ds 0x21c819965f0f7348ba0b81f [(34,.s 0 0x90014800404900080 0x80000080040a82019 0x100000004d420208b [(5,.c 0 0x800000004009020e3 0x80810880040802000 0x8008004d02800c3),(6,.dc 0x2b46c0dc0f)]),(6,.s 0 0x80014a0200000204b 0x90000082080102410 0x1000000009438044b [(5,.c 0 0x80000902000100063 0x90000802090282400 0x10010280080200443),(44,.dc 0x1a56557c588e2348af26c6f)]),(31,.c 0 0x80000b02004802029 0x90000080080b82410 0x10010a0209030040b),(1,.ds 0xd [(45,.dc 0x87d6a350bc)])]),(1,.s 0 0x80004102404c0a060 0x80000c8a040182410 0xd084c0d084c2 [(21,.s 0 0xa04c08000208000 0x4982400400078 0xa001084804080fa [(30,.dc 0x8ae1e765c95752c3d87c0780e)]),(45,.s 0 0xa00208004c08000 0x400044982438 0xa004080c01084ba [(6,.dc 0x8ae1e765c94f09d1b0360780e)]),(3,.ds 0x1e [(15,.c 0 0x4c80044100408 0x20000098240000a000 0x5004c010848a),(69,.dc 0x22b5712b2706b)]),(69,.ds 0x22b5712b2706b [(4,.dc 0xbc1f026)])]),(34,.s 0 0x14800404d82068 0x400a0008800488a010 0xa00008490608068 [(73,.s 0 0x2080004008400108028 0x20000008804428a011 0x22800000004c4202089 [(6,.dc 0x350ad1b037)]),(46,.ds 0x5c806 [(50,.c 0 0x4400400308059 0x28000400001088a000 0x6800000004008000d9),(7,.c 0 0x400400b08039 0x28000000001088a000 0x6800000804000000b9)]),(30,.c 0 0x200004000044b0a021 0x480000080410c88018 0x280010000454602089),(7,.s 0 0x200014808400108021 0x480000088010a8a018 0x280000000410a020a9 [(22,.dc 0x1a55f1172dcae1b82a)]),(0,.dc 0x87dd97253c2fcb726c7e07c06)]),(6,.c 0 0x20000430a004102061 0x2480010c88004082418 0x2280014e02090200449),(5,.ds 0x3fc2e [(47,.c 0 0x280000800000300421 0x8000090001048a000 0x6000001000804084a1),(67,.ds 0x21c [(15,.c 0 0x1020c030a421 0x2480010402010008000 0x20800006800c0202481)])]),(31,.ds 0xff [(26,.s 0 0x2000000c08004100419 0x1038a004408000 0x400000300080408419 [(69,.c 0 0x2000000d08004108408 0x20000000a080408010 0x2000010e80080500418),(67,.ds 0x21e [(4,.s 0 0x80000b0a004400001 0x2080010c02000100410 0x2000010408084100401 [(15,.c 0 0x2000010c02080108411 0xa00302000008000 0x800300084000411)]),(0,.s 0 0x2080000102080408001 0x480010c8a000100400 0xc08084108401 [(45,.dc 0x87d725bd3c2dca21f056)])])]),(3,.c 0 0x200000308000e0a001 0x2000010c8a000108408 0x2600000c00090b82409),(67,.ds 0x21c [(15,.dc 0x698ad1fc6c)])]),(3,.ds 0x1e [(39,.c 0 0x220000430a014c00001 0x8004382408 0x600014202000300489)]),(67,.ds 0x21c [(50,.dc 0x659774fcf72e8a71f86c15c06),(15,.s 0 0x8000030205020a000 0x2400010c82000108410 0x2080010c00054302480 [(0,.s 0 0x2000000b82000108001 0x480010c82050202400 0x8000060004420a481 [(4,.s 0 0x2080010c02040100411 0x8000030201000a000 0x300044008491 [(21,.dc 0x24f87da75fd77588ae1f023)])])])])]
private def c13b_17 : Cert := .s 0 0x80000f08044400408 0x201000b804008043 0x88000c8484000844b [(70,.s 0 0x4000000c0a844008401 0x200303800408048 0x4400000b080c0400449 [(38,.dc 0x2514dc1e)]),(69,.ds 0x7bdcb69d6d4f92c470d21f01f [(4,.s 0 0x2000004028c4008400 0x307800408050 0x2000103040c0400442 [(47,.ds 0x5f8fd [(61,.c 0 0x900800408050 0x202000000880008400 0x200000104084400450)]),(39,.c 0 0x308804400050 0x20201000b004000400 0x200000000880400452),(61,.c 0 0x500804408050 0x2020000008c0008400 0x2000003040c0400450)]),(22,.ds 0x8bdeb725a34f12b47cff3501e [(1,.ds 0xe [(47,.dc 0x1f972c0d)])]),(31,.s 0 0x200508004008408 0xa01028f000008040 0x820068408000044a [(47,.c 0 0x200090000000804a 0x200200001080008400 0x20200010408400044a)])]),(62,.s 0 0x4000000c0a844008401 0x6010083800008050 0x40060108090c0000443 [(22,.s 0 0xa88040400419 0x601088b880000002 0x40000008c400041b [(74,.ds 0x256 [(3,.dc 0x9497a574d42dc0e)])]),(45,.ds 0x16d48c0f [(3,.s 0 0x400000020084000840b 0x10200409804008000 0x100004080c400040b [(6,.ds 0x95d725b8d215c3603407 [(64,.dc 0)])]),(31,.dc 0x85e077c5e973d6e4f0570d80d)]),(3,.ds 0x1e [(39,.dc 0x949eb68d3c4bd1f3500e),(74,.ds 0x949f17a5cf68d764ad1f3507f [(6,.ds 0x2077b97a5dd2615c36 [(35,.dc 0x95dcb470d2)]),(64,.dc 0x7ddeb7257a575233fc0e)])])]),(4,.s 0 0x4000000c0a844008401 0x307800408050 0x4000010b0c040400443 [(61,.ds 0x7bcfd [(22,.c 0 0xb080c0400411 0x2200808800000000 0x2000048c4000411),(45,.ds 0x87d6d [(31,.dc 0x8661781de973d6e4f07e15c36)]),(67,.ds 0x21c [(15,.dc 0x87deb5fd77589353f826),(35,.c 0 0x80000100804000051 0x82000c08040000400 0xc0c840000451)])]),(31,.ds 0xfd [(52,.dc 0x95e1f68d624f1353f8d52c826),(67,.ds 0x21c [(15,.dc 0x87d7f5dd6d589353f80e)])]),(67,.s 0 0x80000f0a040400400 0x80000003800008053 0xc0c844008443 [(52,.c 0 0x100840408051 0x10210008800008400 0x1020000c044000451)])]),(74,.ds 0x959725bd674f91c348b71f01f [(1,.s 0 0xd08044400408 0x400800028f004000040 0x4008000e840c000044a [(15,.dc 0x11c3487c),(35,.ds 0x9597259d5b4f935470d22dc1f [(63,.ds 0x2517e5cb5d962 [(64,.dc 0x206)])])]),(31,.ds 0x578fd [(38,.ds 0x137 [(3,.ds 0x2575d81e [(22,.dc 0x945cb350b2)])])])]),(31,.ds 0xff [(6,.c 0 0x8000b8c004000041 0x82010c8b000000408 0x8800060408000044b)])]
private def c13b_18 : Cert := .s 0 0x10214e08800808400 0x4060000838008880d0 0x801620040f0100004c2 [(73,.s 0 0x40204102804008428 0x4200004003840088051 0x42482002840400004c9 [(31,.ds 0x16f57d3c4dd2b3f49d [(4,.dc 0x85dcb5b5354bcfe09806),(69,.ds 0x22b [(36,.dc 0x24e8a5cb)])]),(39,.ds 0x1974f12f47cd4 [(74,.ds 0x251929f97ddcb0b826 [(19,.c 0 0x4000004302800000068 0x20400b800080400 0x2001080000004e8)])])]),(26,c13b_17),(63,.s 0 0x10204d0a010c00400 0x2014803800008043 0x182004088800084c3 [(75,.s 0 0x8000000d08840808400 0x280000003800808048 0x88000c0b0c00004c8 [(22,.dc 0x97e29865cb4fd2c48cb207806),(0,.c 0 0x8000000108800808041 0x80000c0b040008408 0x88000c008c08004c9)]),(30,.ds 0x470f71f01f [(5,.c 0 0x4200000100840c08421 0x82010003810808002 0x4288000000050000483)]),(3,.ds 0x1e [(64,.dc 0x95e017257f4ad1c15c3603806),(39,.dc 0x73d3f4ad1c15c3603806)]),(5,.ds 0x12b2f02a [(28,.c 0 0x902810008041 0x10200c0b000000420 0x180004088800084e1)])]),(22,.s 0 0x204b8e000400000 0x2014883040000439 0x40020000c0c00004bb [(75,.s 0 0x100840480419 0x200a83800080080 0x8000000a86040000499 [(39,.s 0 0x200308000400408 0x20000000b800080011 0x200200002880000489 [(67,.dc 0x871cf4f92c49c06)]),(31,.dc 0x15c3f81f)]),(62,.s 0 0x4000004a82040000439 0x6004883880400000 0x4040100008c04004bb [(19,.s 0 0x4000004808840480421 0x40200203800080008 0x4040010a0a04000048b [(31,.c 0 0x4000000a0800000040b 0x601000b000400020 0x400000008048042b)]),(39,.dc 0x1974f12b)]),(35,.s 0 0x4000000908840400421 0x48201000080008001a 0x4082010a8c04000048b [(69,.ds 0x22e [(39,.dc 0x8a5cb6956a4fc9c0b8260780d)])]),(19,.ds 0x9b [(52,.dc 0x1cf4fd373d89c1582e07806),(61,.c 0 0x4a08040400429 0x220090c000000080 0x20001040c00804a9)])]),(5,.s 0 0x3848008880e1 0x42c2010803840888400 0x46c0000a840d00004c3 [(39,.c 0 0x308800880421 0x62100038008800c0 0x40601000b0900004e3),(46,.ds 0x172 [(62,.dc 0x1e972d2e),(44,.dc 0x946338a619845cf5dd2e38c3d)]),(62,.c 0 0x4000000a00840808421 0x4060100838008880c0 0x60100030d00004e3)]),(30,.s 0 0x8006014102810808002 0x204003840008419 0x800601028405000049b [(19,.ds 0x25a8792e2700f [(50,.s 0 0x4280004000040000401 0x82000101000080008 0x420200010404000048b [(62,.dc 0x94a1781de973d940780e)]),(74,.c 0 0x400000000084008040a 0x6010103800080000 0x400030404000048a)]),(67,.ds 0x21e [(75,.dc 0x25a87dc94bcf62f05608c06)]),(74,.c 0 0x4000004002840808418 0x6204107810008002 0x601038405000049a)]),(3,.ds 0x1e [(39,.s 0 0x1430800000004a 0x4200200009000000401 0x460000010009008044b [(37,.c 0 0x102010880049 0xc000200008000080400 0xc40000000a0800004cb),(35,.s 0 0x800201010081088004a 0x4600000008800880401 0x40020003080000004cb [(62,.c 0 0x4000000200800800049 0x400200008810080400 0x2100080008004cb)]),(23,.dc 0xbe0f40d),(7,.ds 0x3983d [(19,.c 0 0xc000014008000080401 0x220010100008000a 0x400200030800000048b)])]),(64,.s 0 0x4000004a82000000409 0x60049870000800c0 0x80060101040100004cb [(23,.ds 0x97d6d5752b470ba0f40e [(31,.ds 0x1a3570fd [(45,.dc 0x25981df17a5cb5a8bc)])]),(35,.dc 0x17a56d1c),(31,.dc 0x25f7ada35e92b3f49c)]),(0,.c 0 0x43868108080c1 0x214c03800008408 0x400010e840800804c9),(44,.s 0 0x204d82010800408 0x8002014883000088042 0x84022104000800084ca [(35,.c 0 0x800200010081088804a 0x200c00800888400 0x402010c800000004ca)]),(31,.ds 0xfd [(75,.c 0 0xc03000888048 0x200200000080888400 0x200000287080000448),(38,.dc 0x2354dd2b48c9c)])]),(31,.ds 0xfd [(75,.ds 0x969f15bd6257d3748c07 [(47,.ds 0x17c [(15,.dc 0x8ba1f7ddc95fd353f806)]),(37,.dc 0x4b0bf)]),(38,.s 0 0x10c00080888411 0x4080200003000888040 0x4080000006090000453 [(61,.dc 0x22f7adc9)]),(44,.ds 0x69d7c5887f [(0,.c 0 0x188010808051 0x82010c0b000008400 0x480000c80080080451)]),(0,.ds 0x21f805c927406 [(46,.c 0 0x602000808041 0x440200080000880410 0x40200202090008441)])]),(0,.s 0 0x8084000103800888040 0x402014880810888401 0x84004a870000004c1 [(39,.ds 0x13f [(50,.c 0 0x41000108000c1 0x204009000080410 0x4402000080000004c1),(4,.dc 0x7b9a538823)]),(46,.c 0 0x43068108080c1 0x400204482800088410 0x80402006040000004c1),(4,.c 0 0x8000004900810808401 0x86010003800808050 0x86014a070000004c1)]),(44,.ds 0x167 [(37,.dc 0x4b0ba),(36,.c 0 0x8000004988010808040 0x4280000889000080410 0xc6800040000000084c2)])]
private def c13b_19 : Cert := .ds 0x5c8a20a806 [(4,.ds 0x1952a826 [(45,.ds 0x95a2e72423 [(67,.dc 0x25a871eb5dce32f05f09c0d),(23,.c 0 0x400000900811 0x4240200200000800000 0x4240000200080004813),(15,.c 0 0x400000108811 0x4240200200000008000 0x4240000200090000813)]),(23,.s 0 0x8006000504000100802 0x4200000000000800811 0xc206004104080804003 [(67,.dc 0x96a1c7ad775892b2f05e09c06),(37,.s 0 0x200502000800800 0x4000002080100010 0x8004200404080104802 [(0,.dc 0x969c95dd2b3f8bc2885f09806)])]),(37,.s 0 0x284000402000300840 0x8000c811 0x828400000609000c043 [(74,.dc 0x2567dd674dcfd39c7e1d40f),(44,.c 0 0x8000000102010008043 0x200402000000810 0x20040008020c843)]),(15,.dc 0x1f05e)]),(23,.ds 0x2f81e [(45,.s 0 0x4004000400000904820 0xc0200200000000808 0xc400060008010402a [(69,.dc 0x22f1d41e),(0,.c 0 0x8080000200000900029 0x486000400000800800 0x4000600080004809)]),(50,.ds 0x8cdeb739975d9624d4ba29c77 [(0,.s 0 0x88000404000900801 0x4c2000100000800008 0x48004104000004809 [(62,.dc 0x8dde972cbe1701e)]),(1,.dc 0x1ff72d925dd662f8a21d40d)]),(67,.c 0 0x80000104000900823 0x80200482000800000 0x8200404080004803),(74,.dc 0x94a337adc95d92c2e8a617c2e),(37,.s 0 0x500000900828 0x20c000006000004800 0x840c00040400010402a [(0,.c 0 0x402000100829 0x4200104000800800 0xc000106080804009),(31,.dc 0x97dfd3f40f)])]),(67,.ds 0 [(70,.dc 0x233871c95bc5f)]),(74,.ds 0 [(70,.ds 0x2352a82f [(14,.dc 0x2578cdc96556f5992f0b81e),(3,.dc 0x651664b07c17c1e)]),(3,.ds 0x1e [(50,.ds 0x1f97399538caa26c37 [(15,.dc 0x1ee72d943987c17c0e)]),(15,.s 0 0x200058000010080a 0x4000200282000008800 0x400200030209030800a [(38,.dc 0x2517adce4d52b3fcaa2880d)])])]),(3,.ds 0x1e [(50,.s 0 0x200050001030080a 0x600004000000008841 0xa00410401000c04b [(19,.c 0 0x200004100000100841 0x200400000080808 0x20020440400000004b),(62,.dc 0x7adcf654e30d806)]),(15,.s 0 0x200050201030800a 0x200286000008801 0x40a00038409000080b [(75,.c 0 0x8000000384000108801 0x200402000008008 0x8200684080200809)])])]
private def c13b_20 : Cert := .s 0 0xa006014b0c010000802 0x10200009000408810 0xa01620010409060c002 [(23,.s 0 0x8084014104000900800 0x4280000203000800011 0x4204000306080004803 [(61,.ds 0x2527bd955a93f3dca7 [(69,.c 0 0x20001080c0900800 0x200004208000000810 0x2020042040c0104000),(0,.dc 0x7dd624f806)]),(39,.ds 0x13e [(62,.c 0 0x400000420a000800801 0x8004010009000000810 0x8004014202080000003),(44,.c 0 0x4102080800003 0x20400b000000810 0x8000210008080004803)]),(30,.ds 0x4d4f6 [(44,.dc 0x695955880e)])]),(37,.s 0 0x20000001080c0304801 0xa000408850 0x80000000060d060c043 [(62,.c 0 0x600000000a010408841 0x8004000008040000812 0xc0040000020c0208043),(69,.ds 0x22e [(14,.dc 0x38875)]),(74,.c 0 0x600000010a010408840 0x80c0300810 0x40000000060c030c042),(67,.ds 0x21f [(15,.dc 0x96a1973d374b0fd2b47c1780e)])]),(6,.s 0 0x4000014a08000000851 0xa00620010d010000802 0xe006000104090204053 [(20,.s 0 0xc280004a08000100840 0x2010809080000811 0x4280000204090000053 [(73,.dc 0x24a8be1f85d954d8fd08c06)]),(67,.ds 0 [(64,.c 0 0x8000004b04010000801 0x82014801000000052 0x82010204080204843)])]),(30,.s 0 0x200000000040308801 0xa006000105010008012 0xa206014304050000803 [(14,.c 0 0x2000004100050400811 0x4282014201000000000 0xc280000200040004813),(74,.ds 0x2527d9ee6516a394a617c0d [(22,.dc 0x654b71700e)]),(67,.ds 0x21c [(22,.dc 0x25d865e972d945bcb70980d),(15,.dc 0x97649865e972d945bce50980d)]),(22,.s 0 0x200000300040600801 0x6010001000100810 0x8206010005040300003 [(50,.dc 0x19259d23)])]),(20,.s 0 0x8010214808000508800 0x2002000809090000812 0x2012200204090408002 [(0,.ds 0x92a1f805c96596f3f8e52dc06 [(61,.dc 0x21981deb73d925e96d1fc26)])]),(0,.s 0 0x14a08000008811 0xa00620010d010008000 0xa006000104090204811 [(64,.dc 0x21c),(22,.ds 0x5f0b2 [(52,.dc 0x855f173da3588fe1dc5c)])])]
private def c13b_21 : Cert := .ds 0x24a588f7388a7 [(38,.s 0 0x200004000040c88821 0x402010001010b88008 0x820000000504030080b [(73,.c 0 0x4002040308029 0x2000204007000008800 0x2000000004040080829),(74,.s 0 0x4000000000040b00828 0x10204003000408800 0x1000400605050802a [(52,.dc 0x257805c968cbf2c8ae27c2a),(19,.c 0 0x400004050082a 0x4002000007000000800 0x400000000404018000a)]),(37,.ds 0x87d2f2dcaa2889b [(5,.ds 0 [(21,.dc 0x22b4b0b22bc0e)])]),(67,.ds 0x21f [(20,.ds 0xa2 [(22,.c 0 0x8000004000040100823 0x200005000480800 0x400210004040400003)])])]),(67,.s 0 0x8000180040384821 0x10204283000408800 0x841801420205068c003 [(23,.c 0 0x8080000100040904023 0x48a010003000800800 0x408004280040004803)]),(74,.s 0 0x4008000180050e84800 0x10204283000008800 0x441801420204028c002 [(20,.s 0 0x2002000080050d0080a 0x4000010283000008800 0x440a00020204018800a [(50,.dc 0x25181dcb65cb7),(5,.ds 0x7ac2e [(1,.c 0 0x40988822 0x10200003000c88000 0x18200280040400802)])]),(5,.ds 0x3942a [(23,.dc 0x95e017fdf67adc968d5f4ac2e)]),(3,.ds 0x1f [(15,.c 0 0x400000420005020800a 0x2006014103000008800 0x240c00018005000080a),(50,.s 0 0x2000100050c0080a 0x4008200001000284800 0x400a00400004028400a [(62,.dc 0x2527dd97394b72b49d)]),(64,.c 0 0x400000028005020080a 0x6010183000800800 0xc00010005088400a)])]),(0,.ds 0x6 [(52,.ds 0x725a359cf60b81e [(15,.dc 0x2157e5f173d622887f)]),(5,.ds 0x2f [(61,.dc 0x7256d56c9b1d82e)]),(3,.ds 0x1e [(15,.c 0 0x4102040308009 0x8204283000008800 0x408000280050200809),(50,.dc 0x2357adc965cf62b877)])]),(3,.ds 0x1e [(15,.c 0 0xa00200410205010800a 0x400214083000008800 0x40a01028005020080a),(50,.dc 0x1ee65cf62980e)]),(5,.ds 0x2f [(61,.c 0 0x204000100040988820 0x2000280000c88000 0x20c000280040604800),(1,.c 0 0x4000100040988822 0x200283000c88000 0xc000282040604802)])]
private def c13b_22 : Cert := .s 0 0x14a8a000c08840 0xa00620098d010000802 0xa00e01430609028c042 [(46,c13b_19),(4,c13b_20),(30,c13b_21),(67,.ds 0 [(70,.c 0 0x8000090c000900821 0x80204a03000c08040 0x420e08060c841),(64,.s 0 0x8000004880080b80821 0x82010883010000840 0x88000007080a84041 [(45,.dc 0x871ef5b8fd2f09b1780d),(1,.dc 0x1664d92b48cfd2b49d0d80f),(44,.c 0 0x8000004980010000861 0x82010883000800800 0x88004000080a84061)]),(20,.ds 0x2882a [(23,.c 0 0x808000400c000900823 0x8a010283000800000 0x800028c080000803),(22,.c 0 0x800000488c000100823 0x82010a8b000400800 0x88000204080480003),(0,.c 0 0x8008004a8c000100861 0x21088b000008800 0x8200204090088041)]),(5,.ds 0x2a [(23,.c 0 0x8000010c000800823 0x82010283000800000 0x800028c080004803),(0,.dc 0x2497a5a2388b70bc06)]),(0,.dc 0x96a497a5a2388bf2dc06)]),(74,.ds 0x252 [(22,.ds 0x959e969d975fd624d92f29c2a [(1,.dc 0x2516497c59d374b8b62881e),(3,.ds 0x9497a5a9662d81e [(38,.c 0 0x2010803000300808 0x400200804000480800 0x2214007080400008)])]),(20,.ds 0x2568d5c969d922889b0a81f [(23,.dc 0x2577fdeb68d6f4acbe0780d),(38,.ds 0x2498c5cb4d52f3949e0dc0d [(31,.ds 0x24f8d5c94d92b39c9d0d80f [(15,.c 0 0x2000010803000108028 0x402200006010008800 0x20000508000082a)])])]),(5,.ds 0x2e [(52,.dc 0x725a3),(45,.dc 0x8cdc95b5263fce326c77),(37,.ds 0x2568cdc9589353fce326c2a [(23,.dc 0x8d5ff4dd2b3f4be1dc0d),(21,.dc 0x4dcfd)])]),(3,.ds 0x1e [(15,.s 0 0x600200098001020080a 0x214a83000008800 0x240a01430209000800a [(38,.dc 0x926317a5ce68d354acff3940d)]),(50,.ds 0x24e7fdee65566398aa0dc0e [(19,.dc 0x24f7bdc959c9b0d80f)])])]),(5,.ds 0x2a [(23,.s 0 0x200000188000900821 0xe01008f000004800 0x60c000004080804003 [(45,.dc 0x2318a5ef72d6d3f80f)]),(20,.ds 0xa2 [(22,.ds 0x8d5eb739a34fd2b2d807 [(45,.dc 0x22e7bdc94f0b229c9b03406)]),(0,.c 0 0x2000010888000108861 0xa00028f000000800 0x408000204090088061)]),(0,.ds 0x6 [(52,.dc 0x725a3)])]),(20,.s 0 0xa402010888010d00802 0x204a8b000008841 0xa40a014202080188043 [(38,.ds 0x135 [(19,.s 0 0x2000010802000500848 0x200004001080080801 0x820000400608040004b [(61,.dc 0x2297adcf649373f4b727406)]),(3,.ds 0x25d8c41e [(31,.s 0 0xa000210800000500808 0x2000807000800841 0x400200004090c0004b [(15,.dc 0x2317bdcb5f9354b8ff1fc06)])]),(31,.c 0 0xa000010800000908841 0x2200807000400800 0x200004090c08043)]),(3,.ds 0x8c41e [(75,.dc 0x968be2dca20d806)])]),(3,.ds 0x1e [(15,.ds 0x24a688e21fc06 [(50,.dc 0x93e357c5944d8aa1f05e07c0e),(38,.c 0 0x10804000008803 0x200200003000008008 0x20000509020080b),(62,.dc 0x966498d5f17a5cf68d2b2a80d)]),(50,.dc 0x1922f806),(0,.ds 0x6 [(52,.dc 0x1a22f8b7)])]),(0,.ds 0x6 [(52,.dc 0x1a22f8b7)])]
private def c13b_23 : Cert := .ds 0x8795d3d8d21f01e [(47,.s 0 0x8006000904010108002 0x20020000100420b001 0x860e000104094202083 [(3,.ds 0x8a41f [(26,.dc 0x949f17bd67358a703c06)]),(4,.ds 0x8a4ff354ad0fc27 [(13,.dc 0x25d1b80d)]),(5,.ds 0x2f [(13,.c 0 0x400000010400010a021 0x2c0200801000008000 0x46c0000804080002083),(21,.c 0 0x4080000900000008021 0x86200805000001082 0x4006000004080208083)])]),(46,.ds 0x5c967 [(4,.ds 0x2193f8aa09806 [(28,.dc 0x39ca2),(13,.ds 0x2886f [(75,.dc 0x25a7c5775883e),(1,.c 0 0x400450400010a000 0x42c0004200000008010 0x42c4000304080002082)])]),(74,.ds 0 [(70,.dc 0x2355b9373f4d72886f),(31,.ds 0xfe [(3,.dc 0x1f62a81f)])]),(0,.s 0 0x80080043860040080a1 0x204402000309008 0x408000684090300089 [(13,.ds 0x2886f [(66,.dc 0x1f7)]),(66,.dc 0x1fd7ddeb724e335cad2882f)]),(31,.ds 0xfe [(67,.dc 0x8de19),(3,.dc 0x25a8ddf15d9623fce2)])]),(4,.ds 0x2193f8e209806 [(13,.ds 0x96a4a689672886f [(1,.dc 0x16a2980d)]),(21,.dc 0x1a559d372a80d)]),(74,.ds 0 [(70,.c 0 0x4000004202040308028 0x400410700400b000 0x4040001040c41020a8),(31,.ds 0xfe [(3,.ds 0x1f [(62,.dc 0x7d8aa)])])]),(31,.ds 0xfe [(67,.ds 0x8de19 [(0,.ds 0x6 [(28,.dc 0x3882f)])]),(3,.ds 0x968e207c06 [(62,.c 0 0x201420a009 0x210281000009000 0x40001028208000200b)]),(0,.ds 0x6 [(28,.dc 0x3882f)])]),(0,.s 0 0x800000410204430a021 0x402214003010009008 0x8200285044203089 [(66,.dc 0x24f7ddc969d2339c63)])]
private def c13b_24 : Cert := .s 0 0x8006000504014982022 0x600004282004882051 0x820e004306090204043 [(67,.ds 0x8709b [(26,.c 0 0x88000606004000041 0x482000182000101010 0x40a000304080104043),(12,.ds 0x27463 [(70,.c 0 0x80000602000b000c1 0x80200104000801020 0x43060800040e1),(7,.c 0 0x8080004302000900021 0x88000480000a85010 0x8004606000284083)]),(7,.ds 0x3f [(50,.dc 0x1ff654aa)])]),(74,.ds 0x257 [(50,.s 0 0x200400000b83008 0x4060001040108820c2 0x42041040000050ca [(4,.c 0 0x4000504000b000c2 0x4002000000010803010 0x40040041040000040d2)]),(12,.ds 0x18c3e [(70,.ds 0x2568c5f772d6e59d374b83f [(3,.ds 0x946355992f2a8a71dc3d0d81e [(38,.dc 0x4b8a2)])]),(3,.s 0 0x482004b00008 0x42001860000010c2 0xc0005040801840ca [(45,.dc 0x16a350bc)])]),(7,.c 0 0x4002000102010a0200a 0x404000482000186030 0xe0007040101040aa),(3,.ds 0x1e [(38,.dc 0x2357ad374ace52a86b0d80d),(62,.c 0 0x602004a82048 0x4000200080000882000 0x440000028209000004a)])]),(3,.ds 0x1f [(50,.ds 0x8a5ff7c5cb655372a8630fc1e [(70,.dc 0x2317dd670d806)]),(12,.ds 0x63 [(70,.c 0 0x602004b00049 0x4200104004801080 0x40003060800040c9),(69,.ds 0x8b96e59d2e0f80f [(38,.dc 0x97e2972d372a83d0d81e),(75,.c 0 0x582000b00048 0x200200282000001080 0x2080003000808840c8)]),(7,.c 0 0x402000b84001 0x20010000088100a 0x800038600000408b)]),(7,.ds 0x8ad5d2a83d [(14,.c 0 0x10001080000b 0x200200402000006000 0x20068000000408b)]),(69,.ds 0x22b [(43,.c 0 0x580004a00048 0x8202000080000106000 0x800200010009090404a)])]),(7,.ds 0x3f [(50,.c 0 0x8000400000b82091 0x6200104010883002 0xe004104010004093),(12,.ds 0x63 [(70,.c 0 0x102000b00021 0x4200402000005000 0x4000604000a04081)])]),(12,.ds 0x63 [(70,.dc 0x8c5f772d965b9674dd2e0d806)])]
private def c13b_25 : Cert := .ds 0x3f8d2 [(70,.s 0 0x4004004b06004a02000 0x4803040001068 0x4040001040c48020e8 [(14,.c 0 0x300044802068 0x204803004807000 0x4000048020c00040e8),(20,.c 0 0x4800044903028 0x4000000207004802040 0x4400000a040c00010c8)]),(30,.s 0 0x6002000100014a8200a 0x4010003044986020 0x200e0003840501040aa [(50,.s 0 0x4008004000040386000 0x2002000101010883008 0x6008000104050a0408a [(62,.c 0 0x4000000000050a8200a 0x10204001000083000 0x1000400005000008a)]),(12,.ds 0x24f59cf62e8660b80f [(14,.c 0 0x10004480002a 0x4000200002000805000 0x400001028204000408a)])]),(6,.s 0 0x4000004b86004000060 0x200201488201010300a 0x600a01020408038404a [(62,.s 0 0x4002014a8200020004a 0x4204883004001020 0x601000009408006a [(13,.dc 0x93dc969d7a4986b0b80d)]),(36,.ds 0x6497a59d5e48ce7350a22706c [(5,.dc 0x925fe72d7c5895c2bc9f1bc0d)])]),(64,.ds 0x206 [(28,.c 0 0x4000004a83000100028 0x4004186010000080 0xc0001050801040a8),(19,.c 0 0x4002014a0200010000a 0x4004107000081020 0x60101040801010aa),(23,.c 0 0x4000004180000801028 0x6014083080104002 0xc0003040801050aa),(3,.s 0 0x4002014a8200030000a 0x4204987004001080 0xe01010408410408a [(13,.c 0 0x4000000b0000010200a 0x4014001080006000 0xc00418408010408a)])]),(3,.ds 0x1e [(19,.c 0 0x6002014a02000100008 0x4004107000081000 0x200601010408010108a),(31,.c 0 0x6002010a82000300008 0x200987014803000 0x200201010409490600a)])]
private def c13b_26 : Cert := .s 0 0x4000410810040a00c 0xc10080009400008194 0x45008010450000618a [(74,.ds 0 [(62,.s 0 0x4010004008000408004 0x950000211c 0x41000400140040819a [(46,.dc 0x2517dd975c9161f0460981e)]),(46,.dc 0x23f8cd945d96240ca210c17),(20,.dc 0x8cd26459072dca21fc6c0f416)]),(20,.s 0 0x1008400810050a000 0x80000000d400002015 0x410080004500408087 [(46,.ds 0x8cd945c9351f06e07c0f [(59,.ds 0 [(67,.dc 0x87903),(69,.dc 0x22b6fd1641c6b09c1e0580d)])]),(3,.s 0 0x400840010200f 0xe1008000810040a000 0x1008000450040808f [(36,.ds 0x8a523 [(70,.dc 0x2316e5b749d032c8a71f06b)])]),(59,.ds 0 [(69,.dc 0x8bd35459031f06b09814),(67,.dc 0x8ce1c81d3e4d5032dc1603806)])]),(46,.ds 0x233655724dc0f [(0,.ds 0x7 [(55,.ds 0x1be4d81f [(44,.dc 0x2116fd945dd6207806),(66,.dc 0x855bf659371f8761b006)]),(8,.c 0 0x8000440000000a001 0x4c0040100400002118 0x4004410440000c009),(59,.c 0 0x8000440000000e001 0x480040100500002018 0x4410440000c089)]),(59,.ds 0 [(67,.dc 0x87d925dd35459031bc430f80d),(69,.dc 0x22b1ac26)])]),(0,.ds 0x6 [(66,.ds 0x84596589071f8761b03d [(62,.dc 0x2156493e49d0310c3f),(34,.dc 0x8f1924f9031d46b0fc27)]),(44,.ds 0x8d61c659624fc7e1d86c [(3,.dc 0x8dd954f07c1d46e)]),(32,.ds 0x8cddf49d1640c7f1dc6c0f426 [(64,.dc 0x8f21c805f76dc6b),(71,.dc 0x8e5b61f06b)]),(59,.ds 0 [(67,.dc 0x8ce1c4fd161fc6c10c3e)])]),(59,.ds 0 [(67,.dc 0x8796740c43),(69,.dc 0x8ac27)])]
private def c13b_27 : Cert := .s 0 0x100000a030818040a004 0x10800010089c00008114 0x800080005d80006012 [(62,.s 0 0x10040020408100402020 0x9c0000a117 0x40030280d00008087 [(55,.c 0 0x408c0040a027 0xb0089000002010 0x40080201c00008017),(31,.c 0 0x1000000040808040a027 0x30089400002110 0x40000201480008117)]),(46,.s 0 0x108000a0400180102024 0x1080002008080000c117 0x8020498000e083 [(44,.dc 0x6fd775891e3f47e1d86f03806),(34,.c 0 0x1080002040008010c027 0x108000a0000500002190 0x8008048000c197)]),(20,.s 0 0x10800020001c00108034 0x100000a000c10000a086 0x80009028dc00000092 [(31,.ds 0xfe2d807 [(34,.dc 0x8fdaf6895f4f0fd2dc2e03406),(36,.c 0 0x8080102027 0x1080002000900040a010 0x10000020284080408007)]),(0,.ds 0x7 [(55,.s 0 0xc80010a021 0x840040001c00008010 0x4005028c400002001 [(53,.ds 0x2156d9af4f11e458b71fc6c [(38,.dc 0)]),(22,.dc 0x2116fdb14f137479162dc6c)]),(22,.ds 0xb6 [(36,.c 0 0x10000000008000102021 0x10800020009100400010 0x20284100402081)])]),(22,.ds 0xb6 [(36,.c 0 0x10000080008100102024 0x10800020289000400014 0xa0284100402082)])]),(7,.s 0 0x10800000009c00402030 0x2000810000e007 0x800010281c0000c097 [(38,.c 0 0x10000020004000408027 0x80002000190000a014 0x800010005800000093),(44,.dc 0x99e3b589231f87608c1603806)]),(0,.ds 0x6 [(32,.dc 0x2626956d5753640c761ac2a),(55,.c 0 0x108c00402031 0x8000b008900000e000 0x90205c0000c011),(5,.dc 0x23c4f936470fd1fc2f)]),(5,.ds 0x2a [(53,.dc 0x6ac47),(45,.dc 0x16e40cfd1ac46)])]
private def c13b_28 : Cert := .ds 0 [(39,.s 0 0x800030209c00002004 0x108100402138 0xc00000101d804000ae [(20,.dc 0x8fd1f45d032986b0b82607817),(62,.dc 0x1f747d031ac460b82607814),(14,.ds 0x8cc75 [(7,.ds 0x3e [(35,.c 0 0x20308100402038 0xc00000008800006004 0x100009000040be)])])]),(62,.s 0 0x4000000201c0000813c 0x1003008098000a004 0x4100000015800021ba [(46,.dc 0x6b1765711f45d033f47f1ac17),(22,.dc 0x6b1a55711f40cb71ac17)]),(36,.s 0 0x2030008040e006 0x800000001000102138 0x8408010c1ae [(70,.c 0 0x20301000502028 0x40000000018000e104 0x508010c0ac),(32,.s 0 0x800000001000500038 0x80000000010000e006 0x28500010c0be [(64,.dc 0x81d6a570750fc0d)]),(64,.c 0 0x800020381000100138 0x810000080080002084 0x100000050801041be)]),(15,.s 0 0x4000060304c00008004 0x40090010a13c 0x40000504844001001b8 [(1,.ds 0x3f40d [(43,.dc 0x2516c5725995f0b81e)]),(31,.ds 0xfd [(43,.dc 0x2516c5725995f0b81e),(52,.c 0 0x1000040010813c 0x80000010400000a004 0x104480002138)])]),(20,.s 0 0x80003040040050003c 0xc10020000980002004 0x410000284c804000b8 [(1,.ds 0xf [(64,.dc 0x1aa5a95c29c0d)])]),(35,.s 0 0x4800060304800404004 0x80000040090000213c 0x44000504840000041b8 [(1,.c 0 0x800000500900402028 0x810020280800000190 0x1002030410000608a)]),(3,.ds 0x1a33f41e [(64,.ds 0x207 [(38,.dc 0x4d4ff)])])]
private def c13b_29 : Cert := .ds 0x9891c [(53,.s 0 0x100a040880040a000 0x840400000080010c130 0x801408040c0001060a2 [(3,.ds 0x976077c5bf5dd3f1d43f07806 [(20,.ds 0x8c62b805b96d9372986b03c07 [(46,.dc 0x96a296fdab4d4a21bc3d03406)])]),(0,.s 0 0x20000800408031 0x1008040880000a180 0x801008040c0000041b1 [(20,.ds 0x96a356ad3e4d8b72886e0f42a [(4,.ds 0x27 [(64,.dc 0x805b66bd1e1b023)])]),(70,.dc 0x2354d876)])]),(39,.ds 0x4f903 [(20,.s 0 0x18800000008800500034 0x1000000020810000200d 0xc0001020080040009b [(55,.ds 0x25d8f1bf4f91c2dc6e08c06 [(3,.c 0 0x20800040200d 0xe00040008800102000 0x800005000080010000f)])]),(3,.ds 0x6fd6a5893f07806 [(76,.dc 0x992354f11f1dc3d)]),(0,.c 0 0x10880040100800404021 0x10c80080008100002110 0xd0208800006081)]),(15,.s 0 0x100000803840001081a4 0x1080000000090000a014 0x8c00090284800000192 [(0,.ds 0x7 [(71,.c 0 0x8000040100800108029 0x9040090000a100 0xd0604000000189),(3,.s 0 0x1040080000a009 0x404040100900108100 0x4040384000102089 [(75,.dc 0x25a7c5bf6c577588a2)]),(46,.c 0 0x800000010080010a021 0x10400080400900008110 0x10000080684000002081)]),(3,.c 0 0x1000004050080010800c 0x8028490000a184 0x84000d038400010018a),(46,.c 0 0x18800000100800108026 0x10c00080400100002110 0x8068480000a086)]),(20,.ds 0x28807 [(76,.c 0 0x10000040400800402001 0x1000010010201a 0x5028480010008b),(3,.s 0 0x80004040080050000c 0x800090280900002084 0x80000d028400010008a [(0,.dc 0x6e5a54dc07)]),(22,.c 0 0x8800000284800100025 0x800080000900402014 0x400090284000400093)]),(0,.ds 0x7 [(44,.s 0 0x40100800402021 0xc10000480000002190 0x8010050400800004181 [(3,.ds 0x8041f [(7,.dc 0x968b71d83d)])]),(3,.s 0 0x10800000600800400009 0xc00090080900002180 0x8400090284000004189 [(64,.c 0 0x8800010000800002009 0x804040000900004100 0x4040284000006089)])]),(3,.dc 0x2076fda35993511c1e)]
private def c13b_30 : Cert := .ds 0 [(67,.s 0 0x90030608000100120 0x8000000018000e007 0x1000048c08010c1a7 [(44,.c 0 0x8000010008040e025 0x490000488000002110 0x1001040808000c087),(70,.ds 0x8d4b2 [(38,.c 0 0x80000404000102025 0x48002000010040a100 0x20004080408085),(34,.ds 0x45cfd [(14,.c 0 0x408400402025 0x400820008100006100 0x820000480004085)])]),(34,.ds 0x1a545cb2 [(4,.s 0 0x80010400400102087 0x9000000810000a110 0x1000000848000c087 [(22,.ds 0x6bcb7 [(39,.dc 0x21e4f0b2)]),(53,.ds 0x1af [(39,.dc 0x21e6a93c)])]),(14,.s 0 0x80000400400402027 0x90030088000002180 0x10000008480004187 [(32,.dc 0x1a55793e45d031ac3e05c0d)]),(31,.c 0 0x8002000040040a007 0x90010488000102120 0x10000408480108027)]),(4,.c 0 0x8001040c000102087 0x9002020010040a110 0x1002020c08040c087),(22,.ds 0xb2 [(52,.c 0 0x8000000c0001020a5 0x80000000180402100 0x1000c080404085)])]),(69,.s 0 0x100000a010818040c006 0x1020000040800010a13c 0x906801801041ba [(38,.c 0 0x1000003040010010813c 0x102000a000400040a004 0x800041804001ba),(34,.ds 0x117 [(46,.dc 0x1ac5c8a2),(20,.ds 0x2dca2 [(53,.dc 0x1ac4f8fd)])])]),(39,.s 0 0x10800020108000502024 0x400000208500002119 0x1080002020048040008f [(55,.ds 0x23b6fda51d41e [(0,.c 0 0x20308400402029 0xc04840008000102010 0x4850000400104029)]),(52,.s 0 0x1000001010800050012c 0x10800000008500002094 0x800010000480104198 [(0,.ds 0x7 [(71,.dc 0x8e5b669d1629c771b0430f406)])]),(14,.c 0 0x10000060308000404005 0x1000000000850000213c 0x4000400004800041bb)]),(20,.ds 0x8eca21f007 [(22,.c 0 0x1080003000040010003d 0x108000a0284100402004 0x4000802844804000bb),(3,.dc 0x689350f41f)]),(15,.ds 0x7c [(71,.s 0 0x40304400008001 0x9040010000a100 0xd0404480000183 [(3,.ds 0x1e [(38,.dc 0x1a25c9371bc43)]),(5,.ds 0x2a [(45,.dc 0x5c96f)])]),(3,.ds 0x1a2598fd07807 [(55,.c 0 0x3040040000800f 0x486010000000a004 0x484038440000000b)]),(0,.ds 0x7 [(44,.dc 0x176588ff)])]),(3,.ds 0x1a34d41f [(7,.ds 0x1660f407 [(14,.s 0 0x1080002040040040000f 0x10800860000100006004 0x85028040000408b [(44,.dc 0x98a3781dd96c567570750fc16)])]),(0,.ds 0x7 [(44,.dc 0x176588fd)])]),(0,.ds 0x7 [(44,.dc 0x176588ff)])]
private def c13b_31 : Cert := .s 0 0x108100a0400180402024 0x10c00020384400000194 0x8010090304580006082 [(50,c13b_26),(66,c13b_27),(74,c13b_28),(35,c13b_29),(59,c13b_30),(36,.s 0 0x1000002030900050812c 0x10c0000008810000a094 0x8c000000850001041ba [(55,.ds 0x1bf [(71,.dc 0x96a3b81d6f48cb72886e0a806),(64,.ds 0x81c26 [(43,.dc 0x25a571232886f0a81603806),(0,.dc 0x25a6b16e48ca21bc2a08c06)]),(0,.s 0 0x60308000402009 0x8004000009000106030 0x8004040084000104029 [(15,.c 0 0x800002010000010a029 0x4000a0001000008010 0x400080284000002009)])]),(64,.s 0 0x18810020100180102024 0x1080002000100000011f 0x1000028418000208b [(14,.ds 0x77 [(3,.s 0 0x800060381000000008 0x800000080180002085 0x800004000108000408f [(8,.dc 0x991b756d273f86e10c1f05006)])])]),(0,.s 0 0x1000006030c00040c001 0x1000000000910010a138 0x4000400850001041b9 [(75,.s 0 0x800000010808010e001 0x800000009100002118 0x28418000c189 [(53,.dc 0x1af2dc43),(22,.ds 0xb7 [(8,.c 0 0x800000380000402009 0x880000008d000000110 0x800000000c080006009)])]),(31,.dc 0x8ee336c55b3f4751b823)]),(31,.dc 0x8ee3356cff1bc23)]),(39,.s 0 0x104000a0308080400084 0x1000000000810010213c 0x84000900000801041ba [(71,.ds 0x23e45c6c10c07 [(55,.dc 0x96a3b6fd6f2dca20a81e03806),(20,.c 0 0x800000000840010002b 0x800000008180402000 0x80001020048040008b)]),(0,.s 0 0x20308400402039 0x400080008180002180 0x80000900004800040b9 [(76,.dc 0x7ddb669cfd29c770f423),(20,.c 0 0x8000010008000102039 0x800a0208500402000 0x4800802004804000b9)]),(34,.ds 0x116 [(31,.c 0 0x8000010008400502028 0x10400020008000002114 0x1000002000048040402e)])]),(20,.ds 0x8eca21f007 [(3,.ds 0x1a24d41f [(22,.c 0 0x1880003000040010000f 0x108000a0284100402000 0x40008028448040008f),(7,.c 0 0x1080007040040010000d 0x1880002000010000a006 0x800004028440000808b)]),(22,.c 0 0x18800030000400100035 0x108000a0284100402004 0x4000802844804000b3)]),(0,.ds 0x7 [(44,.ds 0x176588ff [(3,.ds 0x23781dbf07806 [(15,.c 0 0x8000040100000008009 0x40009048000000a100 0xc0400080002089),(46,.dc 0x96a335dcfd)]),(15,.dc 0x25a871bf5dcfe1f86f0f406)]),(15,.ds 0x7c [(71,.ds 0x6fd031f86b11c06 [(3,.ds 0x8e5b61f01e [(31,.dc 0x8edb1689351b81f)])]),(3,.c 0 0x10000070400400008009 0x104000a000018000a100 0xc0284480002089)]),(3,.ds 0x1a34d41f [(7,.c 0 0x10800060480400400009 0x8804030080100006000 0x8004050204400004089)])]),(3,.ds 0x1a34d41f [(7,.s 0 0x1080006050040040000c 0x18804020004100006006 0x800405038440000408a [(15,.dc 0x8e47c)]),(15,.ds 0x7c [(71,.ds 0x8eda2 [(8,.ds 0x47 [(44,.dc 0x96a3f68d76588fd10c1e)])])])]),(15,.ds 0x7c [(71,.c 0 0x800090604400000100 0x880000010010000a020 0x80000803044800081a2)])]
private def c13b_32 : Cert := .s 0 0x10080040401c2400002c 0x800809b0401104 0x80800c000159040500a [(74,.s 0 0x101c3040012c 0x10000480824001884 0x100004014840049aa [(32,.s 0 0x10000480c24000824 0x40081110001808 0x10040001c2000400e [(22,.c 0 0x400000c0440082c 0x1920004806 0x40008050040408a),(7,.ds 0x6d9173bc760f417 [(64,.ds 0x81d26 [(3,.dc 0x94a011dc1e)])])]),(58,.ds 0x1d6 [(36,.ds 0x1d7571233acd22d85c11c16 [(5,.c 0 0x1800004009a4 0x4000040001020004804 0x4000040080090004182)]),(5,.dc 0x2065d8ef39c5c0f82a)])]),(59,.s 0 0x10010480500030400084 0x1000000008042000012d 0x104804004800040ab [(26,.ds 0x870d22d817 [(32,.ds 0x5c906 [(69,.dc 0x22f07814)]),(69,.dc 0x22b75dbf5dd5c4584707816)]),(32,.ds 0x87dd75c95e40ce30a806 [(64,.ds 0x207 [(3,.c 0 0x1000000000043000000f 0x10000840000100004000 0x84008040000408f),(67,.ds 0x8660677dd6571163bc17 [(0,.dc 0x872077655e)])]),(69,.c 0 0x1000000048042040002c 0x840080110004000 0x84000042000408e)]),(67,.ds 0x21c [(2,.dc 0x21e81dd75dd16398470fc2a),(29,.dc 0x81d77458ef0a806)]),(69,.ds 0x22f [(3,.ds 0xfc1e [(55,.dc 0x8add76fd77571163b816)])])]),(7,.s 0 0x10000000400820404027 0x1008004000153000100c 0x80040081c0000408b [(75,.ds 0x96962 [(22,.c 0 0x400100c0040000d 0x8000000001920004004 0x8000400080500004089),(46,.dc 0x8657647007)]),(44,.ds 0x162 [(46,.c 0 0x40010083000000d 0x10000000480820005024 0x100004004000000040ab)])]),(11,.ds 0x5c [(29,.ds 0x8660775db1571233acb20b806 [(44,.dc 0x25a5dd623f4b70a80e)]),(0,.s 0 0x8000400180400000829 0x10010080480100400900 0x10010480400480404009 [(28,.ds 0xe2 [(5,.ds 0x75c2e [(36,.dc 0x123)]),(36,.dc 0x21f805d16d927)]),(36,.ds 0x123 [(32,.dc 0x98907)])]),(44,.ds 0x21981dd76c576588e22c82e [(76,.dc 0x267805d16d97749cfd)])]),(0,.ds 0x6 [(36,.ds 0x9925a87162575233ac76 [(3,.dc 0x26297db959d5c3f4d72c875)]),(67,.ds 0x219 [(44,.c 0 0x1008a4404021 0x10400480024001100 0x8010400400890004101),(64,.dc 0x96a075711e40cfd3bce318c47)]),(44,.ds 0x162 [(76,.dc 0x1673f4b2),(46,.dc 0x25a75db15dcfd3886311c2e)])]),(44,.s 0 0x1800000010083440102c 0x10480480820000104 0x1048050009040500a [(36,.dc 0x26487a01745b65892639cb7)])]
private def c13b_33 : Cert := .s 0 0x108100244080244008a4 0x10c00860001920004114 0x8010850409814004882 [(43,c13b_32),(55,.s 0 0x800024400824004025 0x84006010142000101c 0x8440054100c1000400b [(59,.s 0 0x8104a0508030400004 0xe0002000042000000f 0x1049440840000400b [(4,.ds 0x23 [(26,.c 0 0x200020108404400005 0x10480408000000014 0x210490400404004003),(69,.ds 0x22f [(1,.c 0 0x24108420000010 0x200480408020400000 0x480500400404012)])]),(5,.c 0 0xa00420100420400025 0xc100b0408030000004 0x210480408400004003),(26,.c 0 0x2010840440000d 0xe10480408004000000 0x1049040040000400f)]),(69,.ds 0x25a8b9b66491639cb71d467 [(46,.c 0 0x2050043400002e 0x200060000820001814 0x8200044100c1000480a),(11,.s 0 0x200040108010400804 0x2000942000083c 0x820005000140000403a [(50,.c 0 0x10843000080e 0x480009000400814 0x48410040040400a)]),(39,.ds 0x13c [(53,.c 0 0x9414400038 0x200060008804001000 0x8200040001c0000403a)])]),(11,.ds 0x2c85c [(29,.ds 0x4f0eb [(4,.dc 0x1953b0751780e)]),(39,.dc 0x8edaa4f02e)]),(22,.ds 0xb2 [(26,.dc 0x23b6a93c35016),(39,.ds 0x8ed3c [(53,.ds 0x1aa [(5,.dc 0x231845d76fdb66b13f45875)])])]),(39,.ds 0x8ed3c [(53,.ds 0x6a8d4 [(5,.dc 0x2116fdb66ad2745877)])])]),(12,.s 0 0x10800004100c2400003c 0x810420408920001184 0x801041050840000419a [(70,.s 0 0x10000004408824004025 0x42000852000110c 0x400404000c80004189 [(44,.dc 0x2645dd62)]),(31,.ds 0x968fd [(0,.ds 0x26458806 [(52,.ds 0x8eda23502e [(44,.ds 0x871d6694fe3bcd20a823 [(3,.dc 0x1f)])])]),(52,.dc 0x9923b759a259d3c35c460bc23)]),(0,.ds 0x6 [(44,.ds 0x65562 [(76,.c 0 0x10000040408800004001 0x10108000001118 0x40100800005099)])])]),(31,.ds 0x588fd [(75,.s 0 0x8810420500000400804 0x80002000142000091d 0x10400400480404019 [(39,.dc 0x13e2dc06)]),(52,.s 0 0x1088040010042440002c 0x10a00050000020000905 0x280440000480404809 [(64,.ds 0x262779d16d96645c5e09c1f [(67,.ds 0x21c3a82f [(2,.c 0 0x10400100404000824 0x80010000000000914 0x90410000480004000)]),(74,.dc 0x95db7458ea1702e0981e)]),(4,.ds 0x4f026 [(67,.dc 0x87dd76c5a545cfe3acb717006),(58,.c 0 0x200400108080400805 0x10000000008024000914 0x102004100000a4004001)]),(39,.dc 0x8fe29865df6c53c350b205c06)]),(0,.s 0 0x10000040408004404821 0x800020009424000918 0x400040001490004119 [(64,.s 0 0x10800060100424000029 0x10800820001020004110 0x840001490004009 [(67,.ds 0x871ab45ceb38875178470bc27 [(59,.dc 0x81dd975db10b826)]),(11,.dc 0x6dd233ace21d45f0b826)]),(59,.s 0 0x10800420400020400029 0x10c00020100434000110 0x400100494004009 [(67,.ds 0x8713e [(29,.dc 0x21f5dd624f116),(53,.dc 0x865df6bd3c458e535077)]),(39,.dc 0x1624fd163882f)]),(44,.dc 0x992335dd623b0e21d45e0bc23)]),(3,.ds 0x8add96c5173887511c1f [(58,.ds 0x1d7 [(36,.c 0 0x80006010101040080c 0x10c10020008024000904 0x100100400090a400400a)])]),(34,.c 0 0x10010000408424400920 0xc00820008004004814 0x108200004b0004106)]),(34,.s 0 0x1080006400042040002d 0x10c10020408124000994 0x801005040840400488b [(28,.ds 0x654e2 [(5,.ds 0x8b9b138c5c11c3e [(67,.ds 0 [(59,.dc 0x21c6ace20bc16)])]),(59,.ds 0 [(67,.ds 0x21e [(0,.dc 0x21c6c5ab11c26)]),(69,.dc 0x8bdb16ad764f11711826)])]),(59,.ds 0 [(69,.dc 0x2628bdb16a9764f1170b826),(67,.ds 0x21e [(0,.ds 0x1955c807 [(64,.dc 0x871b16bd923bcd20f806)])])])]),(0,.ds 0x6 [(46,.ds 0x1965c967478d51d85f [(3,.s 0 0x10800400400824000009 0xc00820100900000900 0x8000c24100100004809 [(28,.ds 0x991d96b177589033883f [(35,.dc 0x9863975db66ac47)]),(7,.dc 0x1d940c3f)]),(7,.ds 0x6d99538c750fc27 [(59,.c 0 0x10800024100030004021 0x10c80420400120000010 0x804044000000040a1)])]),(64,.ds 0x201 [(3,.ds 0x25a65562388d21d41f [(35,.dc 0x2676d9af470770f41e),(59,.dc 0x81dd9759b159cea0fc1e)]),(67,.s 0 0x80074000800004001 0x80800101120000910 0x8000840100914004811 [(5,.ds 0x1af6942a [(7,.ds 0x3d [(28,.dc 0xe3)])]),(7,.s 0 0x8000024100830004001 0x80060001120000010 0x80054001800004081 [(59,.dc 0x21c81dd66c5af654ef1d43e)])]),(44,.dc 0x9699658923388d21d85f0f42e)]),(3,.s 0 0x10800420100030400009 0x10c00020008124000980 0x8000414008004004889 [(35,.c 0 0x10000040108814404001 0x10800420008124000108 0x450000900004189),(36,.dc 0x745b74f9273585e0f81f)]),(44,.ds 0x162 [(50,.dc 0x654e2)])]),(3,.s 0 0x1080006010103040000c 0x10c10020408124000984 0x801005040900400488a [(50,.ds 0x195 [(1,.s 0 0x410810040080a 0x810400409020000980 0x1040050010000418a [(69,.dc 0x8bd955c843)]),(59,.dc 0x8ee2b759b141846)]),(59,.dc 0x8ee2b759b141846),(35,.c 0 0x1080002010092440000c 0xc10410408810000184 0x801042050810040418a)]),(44,.ds 0x162 [(50,.ds 0x654e2 [(1,.dc 0x6496748c75)])])]
private def c13b_34 : Cert := .ds 0x1de56d3c4187e [(22,.s 0 0x1080006400042040042d 0x10c00820088120080114 0x85008840000058b [(26,.s 0 0x80060008404400408 0x8184000117 0x48005008048000040f [(69,.ds 0x8b9d66c5173f81f [(55,.ds 0x22b6f916 [(4,.dc 0x8bcd70500d)])]),(55,.dc 0x23b8cdf777db756c1603806),(58,.ds 0x1d7 [(1,.dc 0x15b41c0d),(2,.dc 0x233759b169d5f3f4d22d814)])]),(55,.s 0 0x8004a4008020400424 0x80002000042008001f 0x40049008840000040b [(69,.s 0 0x6400842040040c 0x200800088020080014 0x85008040008041a [(5,.c 0 0x80008420400426 0x200430088020000004 0x200480000400080402)])]),(31,.s 0 0x10000820008020400124 0xc0042008042008041d 0xc0000848000050b [(52,.c 0 0x1000040000842040042d 0x800810008020000114 0x800c00000480080419)]),(58,.dc 0x262759b1)]),(31,.s 0 0x1000006040040400842d 0x10400820088020088114 0x8400084b000050b [(52,.s 0 0x10800800008004088034 0x41000840000850d 0x800c00000480080419 [(29,.ds 0x8ba1e765d6689163ac560bc27 [(64,.dc 0x87206)]),(64,.ds 0x23c87206765d64589d15817 [(4,.dc 0x20775da53fc2305806)])]),(64,.s 0 0x10810420000424000424 0x80002008002000011f 0x1040000049008040b [(67,.ds 0x21f [(0,.dc 0x21c81daf3bc06)])]),(58,.dc 0x98a3b759b1)]),(46,.ds 0x172 [(50,.s 0 0x80044400420008408 0x4000100008197 0x48004000041008048f [(69,.ds 0x8b9d66c4570f81f [(55,.ds 0x22b6f856 [(4,.dc 0x8bd970500d)])]),(55,.dc 0x23b8cdf777db726c1603806),(58,.ds 0x1d7 [(1,.dc 0x9b11c0d),(2,.c 0 0x40440000000810c 0x484000000110088014 0x84400400010000188)])]),(3,.s 0 0x1000002000043400840f 0x10a004a0400000008184 0x40048048040008058b [(32,.c 0 0x1000040040042400840d 0xc00800080110088004 0x800c0008040000048b)]),(0,.s 0 0x108804a0400424000420 0x800020080120000191 0x480480080410080481 [(15,.c 0 0x10800020000434008021 0x10c804a0400100000510 0x804804804000084a1)]),(10,.s 0 0x108000a0400024000426 0x800820000120088114 0x400880080000088482 [(28,.dc 0x23e8ba1e765bf39c7c)])]),(3,.s 0 0x1000006000043400840d 0x104104a0008100088184 0x104d4088400000589 [(1,.ds 0x6500d [(43,.dc 0x98a2b6c5070f40e),(69,.ds 0x22b [(19,.dc 0x2626c5aa6493c45d062740e),(32,.dc 0x2628bdd66c5974f03d)])]),(69,.ds 0x22b [(19,.dc 0x1d66c5aa689924f1174189d),(32,.dc 0x8bdd66c5974f03d)])]),(0,.s 0 0x100104a4000134008100 0x10c00024080400088431 0x104900005000005a1 [(67,.ds 0x87dd75713e40c7e0b806 [(8,.c 0 0x80034000400000421 0x490400088000008110 0x10400008414088421),(64,.ds 0x871d66ad95575160f82f09c07 [(19,.dc 0x1aa)])]),(39,.c 0 0x10800424008024000421 0xc000a0000530080110 0x490008410080481)]),(10,.ds 0x57 [(8,.dc 0x23e6bc9e1f043),(7,.dc 0x8fe0677d5f3ace31f0560f427)])]
private def c13b_35 : Cert := .s 0 0x100bc0901400 0x200000203c00800191 0x2000002067c0005483 [(52,.ds 0x99a296953e4dd032e85c [(20,.ds 0x6893f4d9163f4f72f06317c3d [(59,.dc 0x991df4f1072f806)]),(62,.ds 0x99e168193f458f719c571183d [(31,.c 0 0x10000000008400800411 0x10004810008000001900 0x4800000480001c11),(0,.c 0 0x10000000008840800c01 0x50000000d00801110 0x50010008440000d81)]),(59,.ds 0x9922f6993c4d4ff3dc571183e [(34,.dc 0x81da53f8f61d8430f406),(64,.c 0 0x100000c0804401 0x800100100800110 0x8001040c0004481)]),(31,.dc 0x26468d3f458fd19c5f09806)]),(46,.ds 0x172 [(44,.c 0 0x10000000400a00804401 0x800102800801910 0x800100280005c93),(11,.s 0 0x10000000404400800801 0x40000002300100910 0x40000006680904003 [(45,.dc 0x2645b8bf2885e)]),(62,.c 0 0x10000000400c00800083 0x2980801510 0x40000200780001493),(59,.c 0 0x10200000602400800001 0x380904510 0x200000206680104483),(66,.dc 0x21740c7618c470f406)]),(11,.s 0 0x10c400900801 0x91c0004912 0x400002047c0804003 [(62,.ds 0x1f64bd2745d033f8f62e80e [(0,.ds 0x7 [(36,.dc 0x7dc06)])]),(37,.dc 0x992114d52b3d8bf1d45e0980d),(69,.ds 0x22e [(38,.dc 0x13543c0d)])]),(59,.ds 0x992074f1032e8760f406 [(20,.ds 0xa6 [(0,.c 0 0x206400800081 0x80000a140100010 0x80020c6c0100081)])]),(62,.s 0 0x2880800083 0x1000000000a940001510 0x100400002082c0001483 [(34,.dc 0x992117dd3c4590f3f43d),(36,.c 0 0x10000000208240000401 0x10004000009100800110 0x40000012c0800483),(64,.dc 0x985f743cff1583d)]),(39,.s 0 0x1000000010bc00800100 0x10000000008380105410 0x3e80104582 [(45,.dc 0x5b4a603c07),(0,.ds 0x7 [(20,.dc 0x12f49d17434fd2f8a20fc06)])]),(66,.ds 0x216 [(31,.dc 0x2175b47618c4703806),(12,.dc 0x21740c7618c470f406)])]
private def c13b_36 : Cert := .ds 0x5f1031ac63 [(35,.s 0 0x1000000080080050c400 0x40001049000081d2 0x40009040103046c2 [(13,.s 0 0x1000000000080040a041 0x4000800100106110 0x400080480010c0c3 [(44,.c 0 0x1008004080d1 0x24000080080000a100 0x400008000000041d3)]),(12,.ds 0x2645e91e2887518c4e11836 [(0,.ds 0x6 [(8,.dc 0x2625f91c19c43)])]),(0,.ds 0x6 [(20,.dc 0x99d7a4d4b72887f0f836)])]),(44,.s 0 0x250000900010602c00 0x80108000d813 0x25000000008020e683 [(6,.c 0 0x200000800010202c01 0x40800901000001050 0x240800100080006c43),(59,.c 0 0x1000000090001040c401 0x1021000000000020a310 0x210000800080206683),(8,.c 0 0x1000000010001060a001 0x10000000801000009d10 0x800080207c03)]),(59,.s 0 0x1001000080000050a000 0x45000023d1 0x1001000000448060c2c1 [(10,.c 0 0x10000000800010408401 0x10004800004100008350 0x48008040800006c3),(28,.c 0 0x100000000044100080c1 0x10004800800100108110 0x48008044801040c1),(69,.c 0 0x100000008044001081c2 0x1020000000018040a210 0x45806041d2),(1,.ds 0xd [(21,.dc 0x2074d5163fcaf0f436)])]),(62,.ds 0x1f7 [(10,.c 0 0x10000000800010408401 0x10004000001100008350 0x40008010800006c3),(15,.c 0 0x10000000800080008803 0x801510003990 0x40000001480208393),(0,.ds 0x2157c52341ce71bc6710c06 [(64,.dc 0x985f75e92740cfd3946c13823)])]),(38,.ds 0x1352bc6f1382303407 [(15,.c 0 0x10000000804000108883 0x1000000000118000b510 0x4190203e83),(20,.dc 0x4d9273f4e31ac3d09c06)]),(15,.s 0 0x1000000080000010ac01 0x10000000001500009390 0x1490202f81 [(1,.ds 0xd [(21,.dc 0x2675f126458aa1fc5c1183e)])]),(0,.ds 0x7 [(20,.c 0 0x800400102ac1 0x1190403810 0x400000005904002c1)])]
private def c13b_37 : Cert := .s 0 0x100000004094004029d0 0x1000a2c0106c02 0x14d03047d2 [(23,c13b_35),(45,.s 0 0x100000004080c0506c02 0x800009900003b50 0x8002018c01047c2 [(15,.s 0 0x10200000600000108881 0x100000000011c000b510 0x2000002001d0003e81 [(35,.s 0 0x1000400040085000b000 0x900008513 0x4000200050003483 [(9,.dc 0x9862f855f7288631584f03806),(20,.c 0 0x400840108011 0x24000020091000b000 0x240000200040000093)]),(1,.ds 0x8a616778fd17c460f40d [(9,.dc 0x85ddf5bd063d8661785612c26)]),(62,.ds 0 [(66,.ds 0x215 [(28,.dc 0x845f75dd6a49d033f4f61583f)])])]),(28,.s 0 0x10004800009810000040 0x100000000081c0104510 0x48002018c01044c0 [(11,.ds 0x2618be155d8a61d85c0dc07 [(31,.c 0 0x10000000608000000841 0x4000009000104910 0x4000200090104041)]),(46,.ds 0x98a2e765725b91c3f4e50f806 [(62,.dc 0x85df1)]),(0,.ds 0x7 [(20,.dc 0x1df5a92747cfd3d8e309806)])]),(62,.ds 0x1f6 [(10,.dc 0x1de4991e3fcf715c4e10c3603c07),(0,.ds 0x6610c07 [(59,.dc 0x2077c5d941cff12c3609806),(36,.dc 0x986157dd6a0fc06)])]),(0,.ds 0x6 [(20,.ds 0xa7 [(6,.dc 0x16e3f436),(9,.ds 0x261854a2 [(22,.dc 0x16a29c4d)])])])]),(47,c13b_36),(12,.s 0 0x100040004082c0309000 0x1000000000c5000083d1 0x40100046c00052c3 [(44,.ds 0x167 [(37,.s 0 0x100000005020000082c0 0xa040209011 0x1080c02042c3 [(8,.dc 0x59d3e3d8ad19c4303806)]),(35,.ds 0x989664fd1c3dcaf18c4e0f836 [(8,.ds 0x66 [(33,.dc 0x26459d3c4790d2a86703806)]),(33,.dc 0x4340e)]),(0,.ds 0x9861569d622b47618c4d11c06 [(46,.c 0 0x100000004000002080d1 0x10000000100000009300 0x1002800050d1)])]),(37,.ds 0x4d52f [(9,.dc 0x85e077c47618c4d03806)]),(35,.ds 0x11f [(7,.c 0 0x1000001040880030c001 0x10004000008340009010 0x4000004a40204083),(38,.c 0 0x200010400840308001 0x4900009152 0x240000004240200343)])]),(38,.s 0 0x100000004068004080c3 0x394000ad10 0x4150202ec3 [(33,.ds 0x10f [(13,.dc 0x1df4d51e29c7e1b03d),(59,.ds 0x77ca7 [(10,.dc 0x8be0776535)]),(20,.ds 0xa7 [(11,.dc 0x4d47e1700d)])]),(52,.s 0 0x10000010000800508840 0x9c0202d11 0x100000000040c060a6c1 [(59,.ds 0x22f [(64,.dc 0x992073d806)])]),(31,.ds 0x9862f778fd2a8a21384603407 [(22,.c 0 0x10200000000000602a01 0x3080102d10 0x200000004080300613),(66,.ds 0x21710c06 [(11,.dc 0x992114ac27)])]),(59,.ds 0x8bd03 [(64,.c 0 0x2040300403 0x800002110002150 0x8000040400007d3),(20,.dc 0x22977d3538ca71ac27)]),(20,.ds 0xa7 [(13,.dc 0x4d52747d033d86b0f427),(11,.ds 0x4d52e499032987f1703703c07 [(30,.dc 0x2674b1233d8b72885e03806)]),(32,.dc 0x49d03)])]),(44,.ds 0x59807 [(15,.s 0 0x102000004028c000a401 0x103800008992 0x2000001000d0202e83 [(52,.dc 0x991a55891f2b84b0f427),(33,.ds 0x10e [(13,.dc 0x6f0f40d)])]),(35,.s 0 0x108810402241 0x10000000408040006510 0x100000104008400046c3 [(21,.c 0 0x10000000408840600001 0x1008000001d2 0x101082402000c3),(33,.ds 0x4340e [(7,.c 0 0x10000000408800400403 0x100810002090 0x108200004493)])]),(36,.c 0 0x1080d0406c03 0x200000009200002bd0 0x400000010c02045d3),(59,.ds 0x1de [(7,.ds 0xaf0f40d [(28,.c 0 0x10000000100050000411 0x1021000040a200000080 0x10000408040004491)]),(8,.ds 0x43 [(33,.c 0 0x10200000100210400401 0x10010000408000202110 0x210000408200206403)])]),(8,.ds 0x43 [(33,.c 0 0x10000000100010400c03 0x10000000408000202110 0x408200206c03)])]),(15,.s 0 0x1000000040140030a800 0x2000000003c0002d11 0x102000100016d0008403 [(9,.s 0 0x10200010402c00108001 0x100000000011c0008412 0x240000002dc0000603 [(11,.ds 0x5f [(31,.dc 0x22985d2f45cfd1784b0980d)])]),(35,.s 0 0x24000040084030a400 0x4010000910008112 0x244010000050202482 [(33,.ds 0x21543406 [(7,.c 0 0x10000000400800308011 0x1004000000021000a400 0x40000000a00000493)]),(0,.dc 0x992116951f2a806)]),(37,.c 0 0x10200000400040308c01 0x10004000002100008190 0x2040000020d0000c83),(7,.ds 0x3d [(28,.c 0 0x10200000400240108401 0x10000000001510008090 0x240000001640000491),(62,.c 0 0x10000010400400008083 0x1000000000114020a410 0x40000000740202483)]),(62,.ds 0 [(66,.ds 0x217 [(31,.c 0 0x10000010000410008403 0x1000400040100000a910 0x4000400480202c03),(0,.c 0 0x10000010400240008c01 0x1000000000151000a110 0x40000001640200d11)])])]),(35,.s 0 0x10000000008810400241 0x10000000408140304510 0x104008403046c3 [(13,.dc 0x2627dd7243c6c),(33,.ds 0x4340e [(62,.ds 0x98a1581d3f4703e [(28,.dc 0x267)]),(7,.dc 0x5c91f438e72dcaa288761580d)]),(62,.c 0 0x10000000408840400403 0x40100009000001d0 0x40100080502006c3)]),(32,.ds 0x12341c06 [(20,.s 0 0x1000001040b000502800 0x200000008500002ad1 0x2000100034101002c3 [(59,.dc 0x819a5)]),(59,.ds 0x22e69d2e40c23 [(64,.dc 0x99e076952c45ce22a8751380d)]),(62,.dc 0x7dda74bd2740c560fc3708c0e)]),(59,.ds 0 [(64,.s 0 0x4800002000302240 0x22c0006511 0x48100002d0004643 [(7,.dc 0x1f777d16388a71583d03806),(34,.ds 0x45d0e3d87613c37 [(31,.ds 0xfd [(52,.dc 0x688ad)])])]),(69,.ds 0x22b [(52,.dc 0x1a52bc4b)]),(0,.dc 0x10f10c06)]),(62,.ds 0x1f7 [(10,.s 0 0x100000004022c0400401 0x40000030000003d0 0x40100002d00006c3 [(39,.c 0 0x100000000080104000c3 0x1000001000b080000510 0x400000002800006d3)]),(0,.dc 0x48d0f10c06)]),(0,.dc 0x48d0f10c06)]
private def c13b_38 : Cert := .s 0 0x4034a082c0104804 0x108500c08954 0x40001006d0f0c240 [(29,.s 0 0x80000c0a060000803 0x80000b02500408050 0x1430864040c843 [(38,.ds 0x866076fd364bd2317036 [(30,.dc 0x1a3649354acec2c85e0980d),(31,.dc 0x68d354acff0980d),(32,.ds 0 [(36,.dc 0x1964d5071f80d)])]),(31,.s 0 0xb0a400408841 0x100008090a0000810 0x100100024a000c043 [(46,.dc 0x25685d725b9673f4ea),(62,.dc 0x95a017dd6e3a8b7)]),(62,.ds 0x81df66fd6d4f12f17036 [(36,.ds 0x48d07 [(0,.dc 0x2157c5925e96a3ac26)]),(0,.ds 0x80407 [(22,.dc 0x855f1689925e96a438ec17806),(55,.c 0 0x14a0a420008041 0x4000408060000810 0x44000402640008841)])]),(74,.ds 0 [(36,.c 0 0x4000000b08040400850 0x809120008802 0x400000400034000c052),(64,.c 0 0x4000004b02400000050 0x4002360000800 0x10100740004852)]),(36,.ds 0x123 [(32,.dc 0x866076596e4f1071f85c0d80d),(55,.dc 0x6fd6a5893c3acb2170360980f)]),(55,.ds 0 [(69,.c 0 0x14b08420408040 0x20000040a260000810 0x50044040c852),(66,.ds 0x217 [(15,.dc 0x1945f90e1f00d),(22,.dc 0x1945a9623bcb2)])])]),(37,.s 0 0x1080d0f00804 0x400000000a100008955 0x40000000060c030c043 [(62,.ds 0x2157d8ad1340e [(46,.ds 0x5c8e6 [(23,.dc 0x945f74b0ff2fc5e05806)])]),(55,.ds 0x176 [(9,.c 0 0x10a040108807 0x80402000408210 0x8040c040404817),(69,.c 0 0x108010e08844 0x20000040a040100814 0x50404050c052),(66,.ds 0x216 [(46,.c 0 0x40200030c805 0x40000100000800854 0x4000010601080c043)])]),(9,.ds 0x761340e [(46,.dc 0x945774b0a21f85f05806),(67,.dc 0x2072dca205806)]),(67,.ds 0 [(46,.c 0 0x402000308845 0x104110800914 0x10609080c043),(64,.ds 0x206 [(30,.c 0 0x80000000040b04005 0x80000102000800910 0x104050004817)])]),(46,.c 0 0x402000308845 0x104110800914 0x10609080c043)]),(46,.s 0 0x24400000308807 0x24104500808350 0x40000304600800a47 [(14,.ds 0x8ba176596e438fd1d45c0500d [(28,.dc 0x8a6116fd955dd624590d38836)]),(55,.ds 0x845f76f9954587e17014 [(28,.ds 0x855f165d6f4d8e61fc07 [(44,.dc 0x845bf65577588e21f83605806)]),(0,.dc 0x2156e5944d8be1f05f13836)]),(74,.ds 0x1f765566458e71f85c0d814 [(31,.dc 0x16e3f40d)]),(28,.c 0 0x20600400108845 0x4020104110000914 0x4004304690008041),(31,.dc 0x845f75b9163f47e170360500d)]),(38,.s 0 0x34804000100847 0xa0801180c08910 0x80004190e08247 [(33,.ds 0x8ba16819b94d50e2a8370500d [(0,.ds 0x7 [(22,.dc 0x8553643406)])]),(30,.ds 0x25787d353d8af1f05e [(22,.dc 0x946194dcad17014)]),(74,.ds 0 [(64,.dc 0x9597a49d033f4be2bc4e0500d)]),(67,.ds 0 [(64,.dc 0x87d7a49d033f4be2bc4e0500d)])]),(55,.ds 0x123 [(1,.ds 0x8540e [(33,.c 0 0x4000108000f00840 0x80009400008812 0x4080100600c0c042),(69,.ds 0x22f5f0b2 [(15,.dc 0x8a5bf6b1945bd622885e),(44,.dc 0x197588ba)])]),(69,.ds 0x22e [(14,.s 0 0x200000108410c00a44 0x34a09200000814 0x200034a00600004240 [(30,.dc 0x8bdac6959545cf612c26)]),(20,.ds 0x8a5bf [(6,.c 0 0x9400100854 0x200034a08200000804 0x200004a01410000050)])]),(0,.ds 0x6 [(20,.ds 0x85e076bd6f4590f2f8a21f836 [(22,.dc 0x2156b13e45d0d),(30,.c 0 0x20000040100811 0xa0001410808a00 0x94201440808011)]),(62,.s 0 0x24a00410c08041 0x4024801240000810 0x44000200640208a41 [(52,.c 0 0x8040a00851 0x10090008400408800 0x50080000440408251),(39,.dc 0x7c5bf6ad964f12745d0b17027)]),(66,.ds 0x215 [(28,.c 0 0x20b08040000851 0x80809410008800 0x8400164000c051)])]),(66,.ds 0x215 [(28,.ds 0x1af65d7e5b562434e2 [(34,.ds 0 [(53,.ds 0x1ac [(39,.dc 0x13e)]),(50,.ds 0x196 [(30,.dc 0x216648e5)])])])])]),(67,.ds 0 [(1,.s 0 0x80000809400b00a40 0x24a08300408910 0x80024201680c0c242 [(30,.s 0 0x24200040700800 0x10000101400000b10 0x10000100440304202 [(15,.dc 0x1ac5bcad2887f1340e),(23,.dc 0x1ac6556f2e80e)]),(44,.c 0 0x908000c08842 0x80000809000200b10 0x8000400028020c242)]),(64,.s 0 0x80020801410a00a40 0x208001c0004915 0x800142016c0004245 [(44,.ds 0x162 [(21,.dc 0x21981d233d8af05806)]),(20,.c 0 0x348000c0100815 0x80020001510800a44 0x800002016c0800251)]),(36,.ds 0x123 [(32,.ds 0x21e5f1262f8b21dc3605c07 [(20,.c 0 0x4a08000108845 0x9100c00814 0x200110c08241)]),(0,.ds 0x6 [(20,.dc 0x17c43cff3dcbe2c8a71f836)])]),(0,.ds 0x6 [(20,.ds 0x1ab5f10b28826 [(45,.dc 0x5b8ff3dce22e8b229c7e0d823)])])]),(74,.ds 0 [(1,.ds 0xe [(33,.c 0 0x4000000108400e08840 0x4000009200100910 0x400010060050c042),(64,.s 0 0x10024b00400100800 0x4020001100800b50 0x14000301480804242 [(21,.ds 0x5f0aa [(30,.dc 0x2077d9aa59d2345cf62b40e),(50,.dc 0x2528059559d260d80f)]),(30,.c 0 0x4020300040100802 0x4000000001400800b10 0x4004004000440904202)]),(36,.ds 0x123 [(32,.c 0 0x4a08000708840 0x4000809100800a10 0x4004201000c0c242)])]),(64,.s 0 0x4000034a00400800a44 0x40000003c0104914 0x40040000006d0b04240 [(44,.c 0 0x4000000100050800854 0x14801200000b04 0x40000148002c0204050),(36,.ds 0x123 [(32,.dc 0x25265d7f498aa)])]),(36,.ds 0x123 [(32,.dc 0x7dd965b9272e8b629c7e1dc36)])]),(1,.ds 0xe [(33,.dc 0x123434aa),(36,.ds 0x123 [(32,.c 0 0x4a08000708840 0x4000809100800a10 0x4004201000c0c242)])]),(0,.ds 0x6 [(20,.s 0 0xa08410c08841 0x8090c0100a10 0x142006c0108051 [(53,.dc 0x1aa394be13423),(32,.dc 0x689925e907394bf2dca213423)]),(62,.ds 0x1f75f11643cff3dcbe1f836 [(22,.dc 0x2157c5a348d072c826),(36,.dc 0x5e927438fd3d8bf1f05e13c37)]),(36,.ds 0x123 [(32,.c 0 0x4a08010c08841 0x809100000a10 0x420100020c241)])]),(36,.ds 0x123 [(32,.dc 0x7dd965b9272e8b629c7e1dc36)])]
private def c13b_39 : Cert := .s 0 0x24e08224209004 0x400000000c500808355 0x4000034a04600805243 [(37,.ds 0x4f92c3d816 [(20,.dc 0x22f87e174d4d52886303806),(62,.ds 0x251819f76f93c4b86311814 [(30,.ds 0x3dcba1340f [(0,.dc 0x856016e52c3d86710c06)]),(0,.c 0 0x2024a08241 0x1008040a100009110 0x50080408000000341)]),(67,.ds 0 [(64,.c 0 0x80000002064a00047 0x80000102100001310 0x104140005057),(44,.c 0 0x102044808047 0x40a020009310 0x408060204347)]),(44,.ds 0x251819be59d3c4b86311814 [(0,.ds 0x85e016e53e4b006 [(8,.dc 0x8452b2f06710c27)]),(30,.s 0 0x102044809004 0x250000002000208310 0x250000000040205206 [(29,.dc 0x95a2e85a013bc63)])]),(55,.dc 0x8be174d46303806)]),(44,.ds 0x21e6f99559d0d [(30,.s 0 0x100044809014 0x250000000020208304 0x250014000040205210 [(0,.dc 0xef2b87618c4708c06),(1,.dc 0x6500d)]),(74,.ds 0x94607659775890e3bcd72e8af [(6,.c 0 0x508024200046 0x4000000808000001014 0x4000014900200004042)]),(0,.s 0 0x108004808051 0x80080808020009300 0x80094800200005051 [(21,.ds 0x866075f1772bc7e18c23 [(8,.dc 0x21c8057259d3e2a867)]),(46,.ds 0x2195dcec350be1f86311c27 [(9,.dc 0x1f04e)])]),(1,.ds 0 [(33,.c 0 0x80000100024a08042 0x80080408000001110 0x8050820000c142),(50,.c 0 0x4100020a08240 0x10084408000009110 0x10080508000004342)])]),(20,.s 0 0x34e08040108014 0x4080080008700809004 0x4080080404444900210 [(0,.ds 0xdc07 [(55,.c 0 0x34c04400908241 0x24008044009010 0x4000020c644800241),(67,.ds 0x219 [(64,.dc 0x87dab5bcd42f0a20d806)])]),(6,.s 0 0x42c0020600404000044 0x34800300101014 0x42c0014a04600100042 [(39,.c 0 0x8404100046 0xa0008304001010 0x94200400000056)]),(1,.s 0 0x10024e08204108000 0x240000008504801210 0x250024204600808202 [(30,.c 0 0x24000040908002 0x250000200400809010 0x250000204444100202)])]),(30,.ds 0x879f66b0f6 [(45,.s 0 0x400000006080c006 0x10080200000009114 0x14080200044004302 [(0,.c 0 0x20002480c001 0x84000000064801110 0xc400000004000d201)]),(50,.ds 0x194 [(2,.ds 0x94a2e654ba18c47 [(55,.dc 0x2296fd922fcad1d84d)]),(55,.ds 0x8bd35 [(66,.dc 0x855f16fd372e87618c4d03806)])]),(55,.ds 0 [(69,.dc 0x22e2e863),(66,.s 0 0x3000004000c007 0x4424809010 0x40000004464a04207 [(62,.dc 0x1bf3b0d42f07f)])])]),(62,.ds 0 [(64,.s 0 0x4034a00224801000 0x524800157 0x4004800600201247 [(74,.c 0 0x4000020800420800146 0x10020000124201214 0x10014200604200342)]),(55,.c 0 0x34a00424808047 0x80408024a01010 0x40080408600208247),(66,.ds 0x217 [(0,.c 0 0x10c08424808041 0x24208324001110 0x40024200600a09241)])]),(67,.ds 0 [(64,.s 0 0x80000804424a00340 0x80000800100805017 0x14204600004347 [(53,.dc 0x1aa354ad)])]),(55,.ds 0x8bda64d463 [(66,.ds 0x217 [(0,.c 0 0x40c424a08241 0x40020a08000009010 0x40034a04600804241)])])]
private def c13b_40 : Cert := .s 0 0x80080c08400d08004 0x400083000a240008054 0x4080880004454c00250 [(45,.ds 0x5b86b [(23,.c 0 0x80000408040900007 0x4280800000000800010 0x4040800208040000017),(0,.ds 0x7 [(59,.dc 0x871b94fcb229c7e1b03608c06)]),(1,.c 0 0x800408044100050 0x1008020800440a200 0x10880200040408052)]),(50,.ds 0x6486b12c0d [(0,.ds 0x7 [(46,.dc 0x7657645cbc),(59,.c 0 0x80004000400c0a041 0x80800008040902010 0x80000c450108241)]),(46,.dc 0x2518b9d96fd771bc4e0d823)]),(13,.ds 0x1b00d [(0,.ds 0x866076fd173d8b71fc3609806 [(59,.ds 0x1d9 [(67,.ds 0x21c [(39,.dc 0x87d16)])])]),(15,.c 0 0x830c00040108014 0x20002000440000a006 0x40800004640000012),(2,.ds 0x21981816 [(55,.dc 0x8ae17805b96890f1ac3609814)])]),(1,.ds 0xd [(9,.c 0 0x820c0a040508000 0x250020002400008210 0x25080080c440100202),(26,.c 0 0x800c08044100050 0x100a000a604408000 0x10880004440408052)]),(0,.ds 0x7 [(59,.ds 0x1d9 [(64,.dc 0x21c818bc)])])]
private def c13b_41 : Cert := .s 0 0x4000804a00040808050 0x3000a200808407 0x400080000c054000657 [(29,.ds 0x81dbf688ec1fc5603406 [(66,.ds 0x859b965d6f4f12f4383708c07 [(62,.c 0 0x14a02040008051 0x8000a020008402 0x40080008240000453)]),(59,.ds 0x8add9 [(67,.ds 0x879975f96f4f12f4383708c07 [(64,.c 0 0x80014a02040000051 0x90000002220000400 0x10000004240000453)]),(6,.dc 0x57)]),(6,.dc 0x57)]),(67,.ds 0 [(64,.c 0 0x80034a00000800407 0x80800002240800050 0x800004054000657)]),(62,.ds 0 [(64,.s 0 0x4820802014800240 0x20802040000417 0x4814200240000647 [(74,.s 0 0x10004a00004800404 0x4000030002244800050 0x4010000000050000654 [(1,.c 0 0x4024802044800042 0x4000024802200000610 0x4004000200040000452)])]),(66,.s 0 0x34a0a040008407 0x4000002014808010 0x44000008254800607 [(6,.dc 0x6b1a76517c5b4e234837)]),(55,.ds 0x1d96fc06 [(2,.dc 0x1f6779b96893c3dcbe09c14)])]),(55,.ds 0 [(66,.s 0 0x34a0a040008407 0x40000002000808250 0x4000000c054800647 [(33,.dc 0x4f10f388d22e87e15c36)]),(69,.dc 0x22b6a9a2)])]
private def c13b_42 : Cert := .s 0 0x4000d00830d81000 0x40030082b60a82400 0x44000304150603480 [(50,.s 0 0x4104410c08081 0x80000400116000b400 0x4540287481 [(20,.s 0 0x4408040d08000 0x80000400151008b000 0x80000040d440180080 [(0,.ds 0x7 [(36,.c 0 0x400804090a001 0x800000001110c88000 0xc150402081),(71,.dc 0x8f1925dd3f458f72f8a71f806)])]),(62,.s 0 0x4004401020c82000 0x8170a83401 0x4000409040200481 [(15,.c 0 0x4400060208401 0x400151000b080 0x40000001440000481),(34,.dc 0x855f15dd162b46b0f806)]),(46,.c 0 0x4400020a8c401 0x4000010051088b000 0x40004104400004481),(39,.c 0 0x4108030c04401 0x800000009520003080 0x800004001400284481)]),(34,.s 0 0x10800020000430a88001 0x10804020800340107000 0x401088064018c081 [(22,.c 0 0x10000020888400400081 0x40000888160382000 0x40010000660304081),(39,.s 0 0x10000010008400100081 0x10040020008320a03000 0x40000000420a86081 [(28,.dc 0x388a7)]),(46,.dc 0x5c8e32f8a2)]),(14,.s 0 0x10800020900270c04001 0x10800020003920003000 0x10a83a40004081 [(46,.dc 0x2678fdab5dd2e4790b2f06c),(39,.dc 0x98639855ab69d3c4790b1b03f)]),(39,.s 0 0x10804020103820d00000 0x10800020008130282401 0x401020b800300481 [(12,.c 0 0x108820980081 0x4030002b20881000 0x4401020a000200081),(33,.s 0 0x800000108830e82401 0x804000001a20180000 0x4000009000302481 [(76,.ds 0x9911f [(19,.dc 0x4f123438b72889b)])])]),(36,.s 0 0x10040020100150e0a000 0x10000020881220088401 0x40000a84340202481 [(20,.ds 0xa7 [(0,.s 0 0x10000020800240108001 0x10800020001110c88000 0xa84350c00081 [(13,.dc 0x23c5e90f1fc6e)])])]),(15,.ds 0x7c [(29,.c 0 0xc02860008401 0x4000106b00009000 0x4010b84040000481),(0,.s 0 0x30886800008081 0x40295030b400 0x40000684240300481 [(44,.c 0 0xc02a40208401 0x4000010281000b000 0x40010980240000481),(76,.c 0 0x10000000402840208401 0x4010802b1010b000 0x4010a84240300481)])]),(0,.s 0 0x800000b82a30c80001 0x840020000960283400 0x40000a86240202481 [(52,.ds 0x6953629c6b [(76,.ds 0 [(62,.dc 0x2623d8bc2b856)])]),(20,.c 0 0x20c82800c80001 0x40020882350103000 0x40000204a40980081),(46,.s 0 0x10000000400820a80401 0x40020202b10883000 0x40020286200200481 [(44,.c 0 0x182820880081 0x400830a83400 0x40000482200200481)]),(76,.ds 0 [(62,.c 0 0x10000000000840e80401 0x40000802b10883000 0x40000a82240200481)])])]
private def c13b_43 : Cert := .ds 0x8f1664acbe [(75,.ds 0x25a [(47,.c 0 0x8800000900800000c09 0x80000000082048aa40 0x800000608449),(3,.ds 0x1e [(15,.c 0 0x800000400860202c09 0x8800000182a00008800 0x800000010004000a609),(0,.ds 0x7 [(46,.c 0 0x800000102800800849 0x800080400820282e00 0x80482200200449)])]),(0,.ds 0x7 [(46,.dc 0x8fd62478bc1b006)])]),(59,.s 0 0x4c08060402408 0x81018a22080a040 0x800d00054a88648 [(71,.s 0 0x1008050a014a0a400 0x802040008209 0x10094c08240202409 [(22,.c 0 0x908040602409 0x9080a200000200 0x94002044202409),(6,.dc 0x5f037)]),(0,.ds 0x6 [(46,.c 0 0x4482024200409 0x80418201088a240 0x800100200808449)])]),(0,.ds 0x7 [(46,.c 0 0x800000102814808841 0x800000400820282e08 0x4482200208449),(3,.ds 0x1e [(15,.c 0 0x410284000a409 0x800014882a20008800 0x10880254202e09)])]),(3,.ds 0x1e [(15,.c 0 0x450284000a408 0x800014882a20008800 0x10c80254202e08)])]
private def d13b_0 : D1Cert := .o 0 0x200000049864048000c0 0x4882340083608 0x200080000047c02054c8 [(45,0xa02200a02200,c13b_2),(56,0x29100000000000000,c13b_3),(54,0x440000000000000,c13b_4),(11,0xc88000c880,c13b_5),(4,0x30,.ds 0x85523350a210c23 [(22,.s 0 0x4804100044500000 0x80084001504000110 0xc4880001440100000 [(10,.dc 0x9ba197dddf6e456)]),(46,.s 0 0x80080400100101410 0x200c0000000400000140 0x40084000504001550 [(44,.c 0 0x40804100004000140 0x80084400004001410 0xc0880400000000540)]),(59,.dc 0x26f871f67799545d033d8d5),(62,.ds 0x9aa17819be654d518c46 [(6,.dc 0x21681dbf)]),(64,.dc 0x26b87195498d511826)]),(55,0x14880000000000000,.s 0 0x20004804180000000040 0x140004081040101408 0x144800100044180448 [(22,.c 0 0x140004100044500408 0x20100084001404000000 0x40080081440180408),(46,.c 0 0x140000500404180048 0x20100080000004081400 0x40084180400001448),(34,.c 0 0x20100004000044180048 0x110080080404081000 0x20050080000440000048)]),(8,0x501100501100,.c 0 0x180000480040481408 0x140000181400080100 0xc0004100444001408)]
private def d13b_1_ch0 : List (Nat × Nat × Cert) := [(60,0x1000000000000000,c13b_7),(65,0x20000000000000000,c13b_9),(58,0x400000000000000,c13b_14)]
private def d13b_1_ch1 : List (Nat × Nat × Cert) := [(59,0x800000000000000,c13b_16),(10,0x400000400,c13b_18),(11,0x800000800,c13b_22),(15,0x8000008000,c13b_23),(46,0x400000400000,c13b_24),(4,0x10,.ds 0x958f6388d22e83609806 [(13,.s 0 0xa084014a04000006002 0x4280000001040002051 0xe2040000040c00040c3 [(44,.c 0 0xa0000049000000000d1 0x4280014801040002000 0x42800000000c00060d3),(20,.c 0 0xa000014a040001000c1 0x4280004801040002010 0x42800002040c00020c3)]),(21,.c 0 0xc280014802040000041 0x2086000907000001092 0x62060001040c02000c3),(67,.ds 0 [(31,.dc 0x871c95b9363f47508c0d),(64,.c 0 0x80000b060148000c1 0x82000803040101012 0x80020142040401040c3)]),(31,.c 0 0x6200010a02004900041 0x8006000105014801012 0xc206000306090004043)])]
private def d13b_1_ch2 : List (Nat × Nat × Cert) := [(74,0x4000000000000000000,c13b_25),(67,0x80000000000000000,.s 0 0x14a000c4b86000 0x82000850048830c1 0x84080000840d03040c3 [(37,.c 0 0x800001060148000c3 0x8080200002040101020 0x80080000040c03840e3),(5,.s 0 0x800003840009020e1 0x2482010001010803002 0x24080102840902840c3 [(47,.dc 0x23173d7c49ce31ac0e),(30,.c 0 0x100040b86021 0x82210001010883002 0x8a010284050204083)]),(44,.s 0 0x80004980054a02000 0x2048810000010c3 0x880000000d02860c3 [(52,.c 0 0x800001000048000c1 0x880000000c0283000 0x80100000c02840c1),(64,.c 0 0x8008004980054284001 0x82004881000803040 0x880000010c0a840c3)]),(64,.c 0 0x8088014a840009000c1 0x82000801054a83000 0x80002840d42860c3)]),(6,0x40000040,.s 0 0x4382004102061 0xa006210001014003002 0xa00e014282090284043 [(38,.ds 0x1924dc1e [(52,.dc 0x6882e),(47,.dc 0x5e82e)]),(47,.dc 0x5e9670b81e),(3,.s 0 0xa00201010001410200a 0x204283004003041 0x200a01428209028404b [(62,.c 0 0x1428200000004b 0x10200083004203000 0x41000000009428204b)])]),(31,0x80000080,.ds 0x3f8d2 [(0,.ds 0x6 [(28,.dc 0x1c95b9374acfd39ca21d41e),(3,.s 0 0x10a82000100009 0x4200187004803000 0xc000304084a86009 [(64,.dc 0x969eb7257e4b89c)])]),(3,.ds 0x9681f [(14,.c 0 0xa002010100014802008 0x200a83000803000 0x2002010a8208000400a),(62,.c 0 0x10a82014a80008 0x10200081000083000 0x410010a0208000200a)])]),(3,0x8,.ds 0x388d207806 [(19,.dc 0x975a26497a5b9674b8a22700d)]),(0,0x1,.ds 0x6 [(28,.dc 0x3882e)])]
private def d13b_1 : D1Cert := .o 0 0x4982014e82020 0xa006214883000105002 0xa00e010204014b86082 (d13b_1_ch0 ++ (d13b_1_ch1 ++ d13b_1_ch2))
private def d13b_2 : D1Cert := .o 0 0x18000024080824001c24 0x810480203c20080194 0x4104b0282410001d82 [(13,0x202000202000,c13b_31),(14,0x105800105800,c13b_33),(59,0x4800000000000000,c13b_34),(15,0x408180408180,.s 0 0x188000a40001a4008024 0x10c0042008042000051d 0x49000059000840b [(7,.ds 0x3d [(28,.c 0 0x1000042400040000842d 0x800020400110008014 0x800400480400000499),(46,.dc 0x2625dd5d4590303806)]),(46,.ds 0x97572 [(50,.c 0 0x440042000840d 0xc00484000100008110 0x48000051000050f)])]),(0,0x9,.dc 0x6b15b07806)]
private def d13b_3 : D1Cert := .o 0 0x84024802074a00042 0x2000a4803400002390 0x840902016400001d2 [(76,0x18000000000000000000,c13b_37),(11,0x880000880,c13b_38),(12,0x1100001100,c13b_39),(20,0x500000500000,c13b_40),(10,0x440000440,c13b_41),(64,0x14000000000000000,.s 0 0x4834a00200004004 0x10000000024202214 0x14800004234206202 [(23,.s 0 0x10024202200800004 0x4800004000004014 0x14834206200004002 [(0,.dc 0x872016a9a26496a4b10d2f806)]),(37,.s 0 0x10080002034200004 0x4080000000000000214 0x4090080006000004202 [(0,.dc 0x87007)]),(0,.s 0 0x80034a00000000011 0x84800004020006000 0x4800004014204211 [(33,.dc 0x13543caa)])]),(14,0xc00000c000,.s 0 0x200034a08024802205 0x80080008030000016 0x280080000214806203 [(37,.dc 0x12f3880d)]),(2,0x6,.dc 0x21977816),(0,0x1,.c 0 0x14a02234802001 0x40820000024802010 0x40824a02200200201)]
private def d13b_4 : D1Cert := .o 0 0x10800004a00c20c08040 0x10800030082360003c00 0xd54e8be40 [(7,0x4080004080,c13b_42),(8,0x100100100100,.s 0 0x108c14c8a801 0x3488b204003d00 0x40024a80e00289401 [(46,.ds 0x2625c8be [(28,.dc 0x991ac6517756d0d1f05f),(44,.c 0 0x4400a04a88401 0x18280088b900 0x40004100200003c01)]),(30,.s 0 0x10000024000840c0bc00 0x40010303c00808100 0x40000300454283c00 [(43,.s 0 0x10000000100054c03c00 0x81c0400a900 0x10040000001c40209400 [(0,.ds 0x7 [(36,.dc 0x992117dcd51f06e17806)])]),(0,.ds 0x6 [(12,.c 0 0x10000024300c00808001 0x10804014002040009100 0x804000000c44a81001)])]),(76,.ds 0 [(62,.ds 0x1f7 [(43,.c 0 0x10000000080010c08c01 0x10000000001c0000b100 0x40000081c00200d01),(10,.dc 0x13e4709c1f056)])])]),(36,0x401000401000,.s 0 0x24888054a02c01 0x10000024881020488240 0x1004000020824040ac41 [(55,.ds 0x1bf [(6,.dc 0x6593f1bc5c15c36)])]),(39,0x8800008800,.ds 0x98a398596e4fd1c2f007 [(55,.s 0 0x3420ac04000841 0x80008034282e00 0x40080002e00200441 [(23,.dc 0x4acbe)])]),(55,0x4080000000000000,.s 0 0x804024882074a00040 0x24882400082601 0x844000200640000441 [(52,.dc 0x2397c5bf688eb350bc2b406)]),(0,0x1,.dc 0x6)]
private def d13b_5 : D1Cert := .o 0 0x14a02c20d88040 0x20488a60883c00 0x60a45460ae40 [(14,0x5000005000,.s 0 0x24982c10c00241 0x800024c8b064002800 0x10408e44006a41 [(45,.ds 0x25d5a91c3b0bc18c1e [(28,.ds 0x8e6066f9764f8e31703707c07 [(36,.dc 0x8ee016e56f4f0f63883607806)]),(59,.dc 0x1df5c96d4f0eb350be1dc6c)]),(12,.ds 0x968ef2f863 [(3,.ds 0x1e [(35,.dc 0x9763c6ad7f56d1c42cec348ba)])]),(75,.ds 0x25d [(33,.dc 0x966076fd1c1701e),(3,.ds 0x1e [(35,.dc 0x1ab5fd5b4f0ec1b01f)])]),(59,.ds 0x1de [(34,.ds 0x8f1df6557f5c8e32f86b12c1e [(26,.dc 0x8edab56cd4)]),(3,.ds 0x8e607765bf654f638c6b12c1e [(26,.ds 0x8ccd2 [(22,.c 0 0x20908044400009 0x80081008a204000000 0x800800800040004009)]),(70,.c 0 0xc08060402009 0x82010a220802240 0x804900040804249)]),(0,.ds 0x7 [(46,.c 0 0x800020482024000041 0x800820180010802200 0x804102200804041)])]),(3,.ds 0x1e [(35,.dc 0x6ad7f56d3c3b0d41b01f)])]),(44,0x100800100800,c13b_43),(71,0x8800000000000000000,.ds 0x976076fd6a2bc7c12c1e [(30,.c 0 0x54a08409 0x10080202400c0a200 0x8010094202440400409),(0,.ds 0x6 [(22,.dc 0x13c4bd172dcae1b856)])]),(59,0x4800000000000000,.ds 0x1be68d6a4f12b2f89d1b01f [(6,.c 0 0x4a00434000049 0x100b4c8a200202400 0x410080608400282449),(64,.dc 0x2062f007),(70,.ds 0x237 [(46,.c 0 0x24402424208409 0x482400200080a200 0x4800200600800409),(3,.s 0 0x24a08264002409 0x400080008424c0a000 0x80000640e08609 [(37,.dc 0x4bcba)]),(0,.c 0 0x2480a064a02401 0xa4a02600408200 0x40008020844060a401)]),(0,.ds 0x7 [(46,.c 0 0x24002434a08409 0xa440200008a200 0x80680600000409)])]),(0,0x9,.c 0 0x24208424c0a041 0x10c8a264002408 0xc00450a88649)]
private def d13b_6 : D1Cert := .plain (.s 0 0x109c14c02900 0x30c8a244002c08 0xc01cc0284508 [(50,.ds 0x6513f1f06f18c5f07807 [(38,.s 0 0x4000000e8a009 0x1040089d00 0x4050a03c09 [(46,.ds 0x177 [(12,.dc 0x65d722f0aa)])]),(46,.ds 0x176 [(34,.c 0 0x400400a8a801 0x10003908 0x400041088d009)])]),(45,.s 0 0x208880c8a801 0x10000000409040006d00 0x180000004008d488c401 [(12,.c 0 0x10000000408844888001 0x800000200800889108 0x2080c0004109),(3,.ds 0x1f [(14,.ds 0x76 [(23,.dc 0x2598f16e4fd1c3f4ba1d41e),(76,.dc 0x98635)]),(76,.dc 0x98635)])]),(12,.s 0 0x18000000108884a88001 0x1000003088a200009108 0x20804a80a85009 [(30,.ds 0x6b0f7 [(34,.dc 0x458ad)]),(34,.c 0 0x18000000008404808009 0x30c88200009100 0x10c00480a84109),(46,.ds 0x97572 [(44,.dc 0x2598f167434fd2a87e)])]),(38,.s 0 0x100000004008c0e8a001 0x30803a00808d00 0x80000308042d4282c01 [(3,.ds 0x1f [(11,.ds 0x6b1a35f10e3fcbf27c7f1701e [(21,.dc 0x10f)])])]),(75,.ds 0x8ed2e43c07 [(15,.c 0 0x8000020980c00008801 0x20c83040202d08 0x400ec020a409),(46,.c 0 0x800020100c00880801 0x800000482800202d08 0x400680a86409)]),(15,.s 0 0x20980c14008801 0x30c83040202d08 0x400ec020a409 [(76,.ds 0 [(70,.ds 0x235 [(33,.c 0 0x10000000400800202c09 0x101c00008900 0x10060020a409)])])]),(76,.ds 0x2334b90f10c07 [(46,.c 0 0x10000000400800202c09 0x182c10880900 0x100690a86409)]),(0,.ds 0x7 [(46,.dc 0x6b10d348af2786f10c06)])])
private def d13b_7 : D1Cert := .plain (.c 0 0x24882034200049 0x18000024882400082400 0x18000010200600000449)
private def d13b_8 : D1Cert := .plain (.dc 0x2649759207806)
private def orbs_13b : List (Nat × Nat × D1Cert) := [(77,0x20100000000000000000,d13b_0),(57,0x302b300000000000000,d13b_1),(54,0x440000000000000,d13b_2),(4,0x36,d13b_3),(66,0x42c0000000000000000,d13b_4),(55,0x14880000000000000,d13b_5),(8,0x50d98050d980,d13b_6),(6,0x440000440,d13b_7),(0,0x9,d13b_8)]
set_option maxHeartbeats 8000000 in
private lemma modes_13b_ok : checkModesOk5 l4_13b cands_13b modes_13b badCols_13b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_13b_ok : checkVmCompatOk cands_13b 0x7 0x38 0x3fffffc0 0x3fffffc0000000 0x3c00003c00003c0 0x3c00003c00003c00 0xffc0000fc0000fc018 0x100c400304400304400 0x2030040c08040c08040 0x1c1c19870108870108a8 0x2e652819421019421003 0x35a842aa14012a140105 0x3bd2b774a82234a82236 compat_13b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_13b_ok : checkCandsComplete l4_13b cands_13b = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_13b_ok : checkAutsOk5 l4_13b cands_13b auts_13b orbs_13b = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_13b_nodup : cands_13b.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_13b_ok : chkMode_13b 0 (0x3ffffff4f8fff4f8ffff - (0x3ffffff4f8fff4f8ffff &&& foldOrbsD1 orbs_13b 0)) 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma init_inv_13b_ok : checkInitInv cands_13b auts_13b 0x3ffffff4f8fff4f8ffff = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_0_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 77) 0x1fddc4f8ffc4f8fff8 d13b_0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_1_ch0_ok : checkD1OrbsG chkMode_13b compat_13b 0 0x4982014e82020 0xa006214883000105002 0xa00e010204014b86082 (1 <<< 57) 0xe6ffc14f8fcd4f8fcfb d13b_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_1_ch1_ok : checkD1OrbsG chkMode_13b compat_13b 0 0x4982014e82020 0xa006214883000105002 0xa00e010204014b86082 (1 <<< 57) 0xe6de814f8fcd4f8fcfb d13b_1_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_1_ch2_ok : checkD1OrbsG chkMode_13b compat_13b 0 0x4982014e82020 0xa006214883000105002 0xa00e010204014b86082 (1 <<< 57) 0xe6de014b870d4b870eb d13b_1_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb13b_1_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 57) 0xe6ffc14f8fcd4f8fcfb d13b_1 = true := by
  unfold d13b_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb13b_1_ch0_ok ?_
  rw [show peelOrbsC 0xe6ffc14f8fcd4f8fcfb d13b_1_ch0 = 0xe6de814f8fcd4f8fcfb by decide]
  refine checkD1OrbsG_append_of orb13b_1_ch1_ok ?_
  rw [show peelOrbsC 0xe6de814f8fcd4f8fcfb d13b_1_ch1 = 0xe6de014b870d4b870eb by decide]
  exact orb13b_1_ch2_ok
set_option maxHeartbeats 12000000 in
private lemma orb13b_2_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 54) 0x1ced4cb478fdb478fdbf d13b_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_3_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 4) 0x1c2d48b4f0fff4f0ffc7 d13b_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_4_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 66) 0x108040b4f8fff4f8ffc1 d13b_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_5_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 55) 0x8c14834f8fe74f8fe49 d13b_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_6_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 8) 0x18c00034f8fed4e8fc09 d13b_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_7_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 6) 0x18c00034a82634282409 d13b_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13b_8_ok : checkD1Cert chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 (1 <<< 0) 0x18c00034a82234a82208 d13b_8 = true := by decide
private lemma orbs_13b_ok : checkOrbsG5 chkMode_13b compat_13b 0 0x1c001104a0080000c824 0x30082a34a82a04 0x180011040000b4a8e2a2 0x3ffffff4f8fff4f8ffff orbs_13b = true := by
  unfold orbs_13b
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3ffffff4f8fff4f8ffff - (1 <<< 77)) &&& compat_13b 77 = 0x1fddc4f8ffc4f8fff8 by decide]; exact orb13b_0_ok
  rw [show 0x3ffffff4f8fff4f8ffff - (0x3ffffff4f8fff4f8ffff &&& 0x20100000000000000000) = 0x1feffff4f8fff4f8ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1feffff4f8fff4f8ffff - (1 <<< 57)) &&& compat_13b 57 = 0xe6ffc14f8fcd4f8fcfb by decide]; exact orb13b_1_ok
  rw [show 0x1feffff4f8fff4f8ffff - (0x1feffff4f8fff4f8ffff &&& 0x302b300000000000000) = 0x1ced4cf4f8fff4f8ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ced4cf4f8fff4f8ffff - (1 <<< 54)) &&& compat_13b 54 = 0x1ced4cb478fdb478fdbf by decide]; exact orb13b_2_ok
  rw [show 0x1ced4cf4f8fff4f8ffff - (0x1ced4cf4f8fff4f8ffff &&& 0x440000000000000) = 0x1ced48b4f8fff4f8ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ced48b4f8fff4f8ffff - (1 <<< 4)) &&& compat_13b 4 = 0x1c2d48b4f0fff4f0ffc7 by decide]; exact orb13b_3_ok
  rw [show 0x1ced48b4f8fff4f8ffff - (0x1ced48b4f8fff4f8ffff &&& 0x36) = 0x1ced48b4f8fff4f8ffc9 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ced48b4f8fff4f8ffc9 - (1 <<< 66)) &&& compat_13b 66 = 0x108040b4f8fff4f8ffc1 by decide]; exact orb13b_4_ok
  rw [show 0x1ced48b4f8fff4f8ffc9 - (0x1ced48b4f8fff4f8ffc9 &&& 0x42c0000000000000000) = 0x18c148b4f8fff4f8ffc9 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18c148b4f8fff4f8ffc9 - (1 <<< 55)) &&& compat_13b 55 = 0x8c14834f8fe74f8fe49 by decide]; exact orb13b_5_ok
  rw [show 0x18c148b4f8fff4f8ffc9 - (0x18c148b4f8fff4f8ffc9 &&& 0x14880000000000000) = 0x18c00034f8fff4f8ffc9 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18c00034f8fff4f8ffc9 - (1 <<< 8)) &&& compat_13b 8 = 0x18c00034f8fed4e8fc09 by decide]; exact orb13b_6_ok
  rw [show 0x18c00034f8fff4f8ffc9 - (0x18c00034f8fff4f8ffc9 &&& 0x50d98050d980) = 0x18c00034a82674a82649 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18c00034a82674a82649 - (1 <<< 6)) &&& compat_13b 6 = 0x18c00034a82634282409 by decide]; exact orb13b_7_ok
  rw [show 0x18c00034a82674a82649 - (0x18c00034a82674a82649 &&& 0x440000440) = 0x18c00034a82234a82209 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18c00034a82234a82209 - (1 <<< 0)) &&& compat_13b 0 = 0x18c00034a82234a82208 by decide]; exact orb13b_8_ok
  rw [show 0x18c00034a82234a82209 - (0x18c00034a82234a82209 &&& 0x9) = 0x18c00034a82234a82200 by decide]
  rfl
private lemma solve_cls_13b {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_13b)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_init : ∀ u < cands_13b.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_13b.getD u 0) → (0x3ffffff4f8fff4f8ffff).testBit u = true) : False :=
  solve_class_of_orbs5_gen modes_13b_ok vm_13b_ok comp_13b_ok auts_13b_ok cands_13b_nodup
    init_inv_13b_ok orbs_13b_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 hS_init (Or.inl root_13b_ok)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  refine False.elim (solve_cls_13b hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7 fun u hul hu3 => ?_)
  obtain ⟨b', hb'3, hbm⟩ := hu3
  obtain ⟨hb'L, hb'c3⟩ := mem_filter.mp hb'3
  obtain ⟨t, htL, rfl⟩ := mem_image.mp hb'L
  have ht3 : t.card = 3 := by simpa [mapBlk_card] using hb'c3
  have hnot_bits : ¬ ((blkMask (mapBlk σ t) &&& 0x11b3) = 0 ∧ (blkMask (mapBlk σ t) &&& 0x000c) ≠ 0) :=
    fun hb => hpm13 ⟨t, htL, ht3, (hpm13_iff t htL ht3).mpr hb⟩
  have hall2 : (List.range cands_13b.length).all (fun i =>
    let m := cands_13b.getD i 0
    ((m &&& 0x11b3) == 0 && (m &&& 0x000c) != 0) ||
    (0x3ffffff4f8fff4f8ffff : Nat).testBit i) = true := by decide
  have h := List.all_eq_true.mp hall2 u (List.mem_range.mpr hul)
  rw [← hbm] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨h1, h2⟩ | hok
  · exact absurd ⟨h1, h2⟩ hnot_bits
  · exact hok

end
