import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H3.R1.H2`
(isomorphism classes `['9b']`) via finite orbit-reduced 7-coloring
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

private def l4_9b : List Nat := [0xf,0xf0,0x311,0xc21,0x542]
private def cands_9b : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x282,0x882,0x1082,0xa02,0x1202,0x1802,0x414,0x814,0x1014,0x124,0x224,0x1024,0x244,0x844,0x1044,0x184,0x284,0x484,0x884,0x1084,0x904,0x1104,0x604,0xa04,0x1204,0x1404,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0xa40,0x1240,0x1840,0x980,0x1180,0x680,0xa80,0x1280,0x1480,0x1880,0x1900,0x1600,0x1a00]
private def compat_9b (i : Nat) : Nat := (if i < 35 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7fe7fffdffffeffffc else 0x71bfffbffffdfffefc) else (if i < 3 then 0x7fff7ffffbffffd573 else 0x7fff3ffff7ffffb2d3)) else (if i < 6 then (if i < 5 then 0x7ffdffffdffffef98f else 0x7ffcffffbffffdf2c7) else (if i < 7 then 0x7c7ffff7ffffbff82f else 0x76dfffdffffefff43b))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x71bfffbffffdfff215 else 0x3efbfbffffdffff12b) else (if i < 11 then 0x1df5f7ffffbffff087 else 0x27ef5ffffefffff053)) else (if i < 14 then (if i < 13 then 0x7fffbffffd6f7f8fff else 0x7fff7ffffadaf78ffb) else (if i < 15 then 0x7fff3ffff635ed8ff7 else (if i < 16 then 0x7ffeffffeff3dc7fff else 0x7ffdffffdf8fb87fef))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then 0x7ffcffffbe35ec3fdf else 0x7ff3ffff7f8fa2ffff) else (if i < 20 then 0x7febfffefedae3dfff else 0x7fe7fffdfe35e1bffe)) else (if i < 23 then (if i < 22 then 0x7f9ffffbfff01f7fff else 0x7c7ffff7ff8c1affbf) else (if i < 24 then 0x7b7fffefff6c1fefff else (if i < 25 then 0x76dfffdffed817df7f else 0x71bfffbffe340dbefd)))) else (if i < 30 then (if i < 28 then (if i < 27 then 0x6fdfff7ffed2d75fff else 0x6fbefefffe31cd3fff) else (if i < 29 then 0x5f7ffdffff0f3aefff else 0x3efbfbfffe8ab2ddff)) else (if i < 32 then (if i < 31 then 0x1df5f7fffe05a8bbff else 0x5bffaffffe256dafff) else (if i < 33 then 0x27ef5ffffe10e597ff else (if i < 34 then 0x7fffadeff1ffffefff else 0x7fff5b5ef1ffffdffb)))))) else (if i < 53 then (if i < 44 then (if i < 39 then (if i < 37 then (if i < 36 then 0x7fff06bdb1ffffbff7 else 0x7ffefe7b8fffff7fff) else (if i < 38 then 0x7ffdf1f70ffffeffef else 0x7ffcc6bd87fffdffdf)) else (if i < 41 then (if i < 40 then 0x7ff3f1f45ffffbffff else 0x7febdb5c7bfff7ffff) else (if i < 42 then 0x7fe7c6bc37ffeffffe else (if i < 43 then 0x7f9ffe03efffdfffff else 0x7c7ff1835fffbfffbf)))) else (if i < 48 then (if i < 46 then (if i < 45 then 0x7b7fed83fdff7fffff else 0x76dfdb02fbfeffff7f) else (if i < 47 then 0x71bfc681b7fdfffefd else 0x6fdfda5aebfbffffff)) else (if i < 50 then (if i < 49 then 0x6fbec639a7f7ffffff else 0x5f7fe1e75defffffff) else (if i < 51 then 0x3efbd1565bdffffdff else (if i < 52 then 0x1df5c0b517bffffbff else 0x5bff84adb57fffffff))))) else (if i < 62 then (if i < 57 then (if i < 55 then (if i < 54 then 0x27ef421cb2fffff7ff else 0x5bff2ffff57fffaff7) else (if i < 56 then 0x27ef1ffff2ffff97f3 else 0x6fbcfeffaff7fd7fdf)) else (if i < 59 then (if i < 58 then 0x1df4f7ff9fbffcfbcf else 0x3ee3fbfe7fdff3fdff) else (if i < 60 then 0x1de1f7fd7fbfebfbfe else (if i < 61 then 0x27e35ffcfeffe7f7fe else 0x669fff5bfffadfff7f)))) else (if i < 66 then (if i < 64 then (if i < 63 then 0x619efebbfff5dffefd else 0x587ffde7ffef3fffbf) else (if i < 65 then 0x345bfbd7ffdebffd3f else 0x1035f7b7ffbdbffabd)) else (if i < 68 then (if i < 67 then 0x513fafafff7d7ffefd else 0x208f5f9ffefcfff67d) else (if i < 69 then 0x278e5e7ffef3fff7ff else (if i < 70 then 0x1975a5ffff2ffffbff else 0x4e153fffe9ffff1ff)))))))
private def modes_9b : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,4]]
private def badCols_9b : List (List Nat) := [[0xfffffffffffffffff,0x73efcf8cbe7c65f65f,0x7db7f6b177b58bbab7,0x34fd5397929cbc9ffd,0x0,0x0,0x0],[0x3fffffffffffff,0xfffc07ffe03fff1ff,0x73efcf8cbe7c65f65f,0x7db7f6b177b58bbab7,0x34fd5397929cbc9ffd,0x0,0x0]]
private def auts_9b : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,1,3,2,5,4,6,7,10,11,8,9,12]]
private def chkMode_9b (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0xc0000e0000700c 0x300007000038030 0x1c000380001c0001 0xfe0007c0003e001c2 0x10610184100c208000 0x638e0e08a070450650 0x248052100290801000 0x5934a4a10525082a84 0x7e5bf94249ca124d2b badCols_9b m U b0 b1 b2
private def c9b_0 : Cert := .s 1 0x100020881010008a8c 0x94026082028 0x80005c2409aaa4 [(54,.ds 0x1b6 [(11,.ds 0x1dc71db157927 [(26,.c 0 0x100015412010000 0x800080400010800 0x140085014000810),(4,.s 1 0x880412000810 0x40091000088000 0x4080542200a010 [(56,.dc 0x771c76c55f)])]),(2,.s 0 0x2040814022010010 0x800084024080020 0x2140881004098034 [(53,.ds 0x775c76a8d632c84 [(28,.c 1 0x920001010008004 0x800000006080030 0x100081004088034)]),(28,.dc 0x775c7571474c8e7358cb2682a)]),(56,.ds 0x1c7 [(26,.dc 0x1ad39cd20fc26),(4,.dc 0x1463349e0ec26)]),(4,.s 0 0x80000502200a080 0x20094430002000 0x2860811414008090 [(19,.dc 0x1323309a)])]),(56,.ds 0x1c6 [(11,.ds 0x10e1985a [(47,.c 0 0x800830011800 0x900080820092000 0x100880212083010),(4,.ds 0x27 [(29,.dc 0x45ced)])]),(12,.ds 0x66 [(2,.c 0 0x2020810802011010 0x820000824090000 0x2100880024081014),(4,.c 0 0x1a0010c22080000 0x8a0080c00001088 0x2900800024081090)]),(33,.ds 0x10e [(2,.dc 0x1ef5790f3b4cc26c27),(4,.ds 0x27 [(29,.dc 0x6fced)])]),(4,.ds 0x27 [(29,.dc 0x1ad5fcea)])]),(12,.ds 0x66 [(2,.c 0 0x2020810802011030 0x20084824090000 0x2800805024089034),(4,.s 0 0x80080402008888 0x800004c26080000 0xa0894824089818 [(61,.dc 0x1ed6f1ac50927470ca),(36,.dc 0x779bc6b15b4991c334661681b)]),(15,.c 0 0x28a0810c02001000 0xa0084c20080028 0x2800804020089aa0)]),(33,.ds 0x10e [(2,.s 0 0x14226080030 0x102000884030010000 0x102800801214098034 [(53,.c 1 0x81030008004 0x80206080030 0x20001204098034)]),(4,.ds 0x6fd3549ced3589e1fc6d17c26 [(7,.dc 0x885df6e43f)]),(36,.ds 0x49cee3589e1684f0fc2e [(13,.c 0 0x20010010012820 0x2800080200002088 0x2820011212010280)])]),(4,.ds 0x27 [(29,.dc 0x6fd3545ced),(38,.s 0 0x8008400008a884 0x2880080004002008 0x200081040600889c [(28,.ds 0xe6 [(15,.dc 0x5f946458e73387d1743d09815)])])])]
private def c9b_1 : Cert := .s 1 0x102060000a10050c88 0x500011002008608 0x2540081a0005a280 [(5,.s 1 0x100420801812040200 0x10a000580a1 0x40008120201a281 [(70,.c 0 0x40090a0000a020 0x881002042000 0x2040801a12018081)]),(38,.s 1 0x600000080200008e88 0x102000890012050008 0x10200080421005aa80 [(4,.s 1 0x100000810012040818 0x400400004200048088 0x40040089020200a010 [(0,.s 0 0x14012042880 0x44008420000a008 0x2440800210048891 [(68,.c 0 0x44009400000a088 0x100000080012042000 0x100440010210048019)])]),(0,.ds 0x6 [(11,.c 0 0x44001420200a000 0x84000042800 0x2440880210018801)])]),(4,.ds 0x25026 [(47,.s 0 0x440080800042808 0x10008020200a080 0x540800a00048099 [(28,.ds 0x1d73983a [(54,.dc 0x6d406)])]),(7,.ds 0x3f [(58,.dc 0x8bdd1705b747006),(0,.ds 0x7 [(56,.c 0 0x60090800002008 0x100080012042080 0x140000a10040099)])]),(0,.ds 0x47006 [(54,.c 0 0x46009000000a800 0x100081012042000 0x2540011010048011)])]),(47,.ds 0x17a [(11,.c 0 0x640000a00042800 0x30008000200a000 0x540880a10058001),(0,.s 0 0x40080a02042080 0x50008000000a608 0x540800a10058281 [(57,.dc 0x739b746c93)])]),(0,.ds 0x7 [(56,.ds 0x745c1 [(70,.dc 0x8c8e7),(69,.c 0 0x520080000002a00 0x90802042008 0x2500010202010281)]),(58,.ds 0x1d1 [(69,.c 0 0x42008080000a808 0x200000081002002000 0x202400001a00018089),(57,.dc 0x1ce6c51c)])])]
private def c9b_2 : Cert := .s 0 0xa0005800098a84 0x22a0880800011428 0x2200801602009eb4 [(68,.s 0 0x5c100900a5 0x40080c02018008 0x4008121000969d [(57,.c 0 0x240000e02080000 0x200080410001008 0x40001a10089285),(69,.dc 0x8b805)]),(56,.ds 0x1c55791432c651343d09c1e [(54,.s 1 0x400100080010000e84 0x880402080010 0x120800412010094 [(0,.s 0 0x60080402080000 0x120000400000684 0x2140880010090285 [(11,.dc 0x39ccb16825),(4,.dc 0x39c25)])]),(28,.s 0 0xa0800c02080010 0xa0080a00000e08 0x100800612000e94 [(61,.ds 0x1ef4504e [(11,.dc 0x7b5c65790d39ccb2785a09405),(0,.dc 0x1ed7195e33c5313c2705805)]),(0,.ds 0x7 [(11,.c 0 0x100080c00080800 0x800c12000000 0x100880210080011),(10,.dc 0x1c65fd14438ca27805)])]),(0,.ds 0x7 [(10,.dc 0x1ed718cf14c05)])]),(54,.ds 0x6d55d450cb0a827 [(28,.s 1 0x20081010008a85 0x884402080030 0x400200801402008295 [(10,.c 0 0x60084402080000 0x2000800412000400 0x2040881010088085)]),(0,.ds 0x6 [(11,.dc 0x1ee7317e49c7d17c26)])]),(28,.ds 0x1143984d [(15,.s 0 0x20a0804c10080021 0xa0080e02000018 0x2000800212008a95 [(10,.dc 0x7bd7f5750e39ccb278560e805),(57,.c 0 0xa0000c02008a84 0x2a0080e00080008 0x2200800210088a85)]),(0,.ds 0x6 [(11,.c 0 0xe02080810 0x2200084402000000 0x2200805a10080011)])]),(0,.ds 0x6 [(11,.dc 0x1ed7315e49d1b450cf19405)])]
private def c9b_3 : Cert := .ds 0x56d27434970fc1b [(60,.ds 0x795c74dc65 [(29,.ds 0x78934454ec3347f19825 [(54,.ds 0x1b709815 [(56,.dc 0x1ef7155d458cb)])]),(13,.ds 0x851f46c [(35,.c 0 0x110008100000a280 0x80812052000 0x23008018100586b0),(54,.ds 0x731b6 [(5,.dc 0x7bd7f4984e0f82f),(10,.c 0 0x1100085010042000 0x2000880002002400 0x2140805010058480),(9,.dc 0x1e273db557125398cb25886)]),(9,.dc 0x730e62584f)]),(9,.ds 0x7bde27197f4d91d330871f466 [(36,.dc 0x4951f43865),(26,.c 0 0x1240080404010000 0x300004c10051028 0x140084216001220)]),(54,.c 0 0x3200800406000430 0x40080402018000 0x23408050140584b4),(15,.dc 0x1f466)]),(59,c9b_0),(13,c9b_1),(19,c9b_2),(38,.ds 0x137 [(11,.ds 0x3bc6517406 [(54,.s 0 0x814422000810 0x2000004030050001 0x2040890416018011 [(58,.c 0 0x440004402008000 0x80412010800 0x2440800014018811)]),(58,.ds 0x1d71f467 [(28,.dc 0x7b5d65f50e354cc1f85a09405)]),(15,.dc 0x1f466)]),(69,.ds 0x6 [(68,.c 0 0x400014422050000 0x100000080600011018 0x100400004220049295),(15,.ds 0x1f466 [(29,.c 0 0x8008402000808c 0x810422000000 0x208089060000901d)]),(12,.ds 0x65 [(29,.dc 0x6fd3445cec1983d05405)])]),(12,.ds 0x65 [(29,.dc 0x1bf4d1173b07d1983d05405),(15,.c 0 0x480014402040000 0x2080880400001418 0x2400804000049695),(0,.ds 0x5 [(58,.dc 0x7bdd65fd3635c6615c3d09c15)])]),(15,.ds 0x7d [(29,.c 0 0x2040014222000080 0x8008402000840c 0x20c0880600008095),(0,.ds 0x6 [(10,.ds 0x1b65711514c05 [(58,.c 0 0x4c0084200008080 0x2080880002000400 0x2440800610008405)])])]),(0,.ds 0x6 [(10,.ds 0x1d66d95d438ee3549614c05 [(47,.dc 0x5fd5c4c8e533c850f415),(61,.dc 0x7bc15)])])]),(56,.ds 0x1c5 [(54,.ds 0x1b6 [(10,.c 1 0x880014010485 0x500090022040000 0x520000430050085),(0,.s 1 0x402000880024000211 0x100090012040084 0x2120800414050095 [(11,.dc 0x3bc5a)])]),(12,.ds 0x65 [(29,.ds 0x1aa57546458ec3385a14c07 [(55,.dc 0x7b5c65f55c508ef3283e09405),(61,.dc 0x1ed7195e51d1733c2505805)]),(0,.ds 0x6 [(10,.c 1 0x880004040405 0x2000010002041080 0x20a0080c00011085)])]),(0,.ds 0x6 [(10,.c 0 0x5a0010e22040000 0x20a0880c04000400 0x2500800234050485)])]),(69,.s 1 0x200400880224040028 0x91002008a8c 0x4a0001e20058aa4 [(4,.s 0 0xa0011c02008884 0x4a0080e20040008 0x102400801224048894 [(12,.ds 0x65 [(26,.dc 0x7586617c3f05c05),(0,.ds 0x5 [(68,.dc 0x89dd6494ee2587d19c3d09c15)])]),(0,.ds 0x5 [(68,.dc 0x89dd64950e3b8961f43d09c15)])]),(12,.ds 0x66 [(29,.s 0 0x10c22000820 0x8182000808d 0x100020811402009085 [(55,.dc 0x1ed6fd7e0f405),(61,.dc 0x1ed6a82d)]),(18,.c 0 0xa0090402001820 0x1020a0800c04040008 0x102000881004009aa5),(0,.ds 0x7 [(11,.c 0 0x400011c02001000 0x80c00018800 0x2400801004019801)])]),(0,.ds 0x7 [(11,.c 0 0x400011c22040000 0x80e00018800 0x2400801224058801)])]),(12,.ds 0x65 [(29,.c 0 0xa0011c02008884 0x22a0880c00001438 0x2200801020009cb5),(15,.s 0 0x10c02008285 0x1000a0080c00040808 0x1022a0800000049eb5 [(58,.c 0 0x4a0000c02000820 0x22a0880c00001418 0x2600800002009495)]),(0,.ds 0x5 [(58,.s 0 0x4a0001c02010880 0x2a0080c04010428 0x2600801006001431 [(2,.dc 0x1ef5fd253286609c15)])])]),(15,.ds 0x7d [(29,.s 0 0x20810c22000810 0x2200080a20000428 0x22008106020084b5 [(55,.dc 0x7b5be5fd5e51d0d32c7e0e825),(54,.dc 0x1ee6d97f5754745ccb0f827)]),(0,.ds 0x5 [(54,.s 0 0x2060880000040800 0x200090402000430 0x22408104000486b5 [(58,.dc 0x7bdd65fd5b450e53307e),(28,.c 1 0x100020080010008a85 0x890402000430 0x4002008104000086b5)]),(58,.s 0 0x4a0000e02000800 0x22a0880c00000438 0x26008002020084b5 [(28,.ds 0x1aa478e53307e [(55,.dc 0x1ed5f55c32c3a)])])])]),(0,.ds 0x5 [(58,.s 0 0x4e0001c00010888 0x22a0800c06010430 0x264088100400043d [(33,.dc 0x56d25438e53383d0a81b),(28,.c 1 0x10002008101000088d 0x2200880006000438 0x2280801c040004b5)]),(54,.ds 0x1b6 [(10,.c 0 0x60010422050000 0x2020880404000400 0x2040801034050485),(57,.ds 0x1cc [(53,.c 1 0x20001010040285 0x40000026040000 0x40081024000285)]),(5,.dc 0x1253bc3d0bc15)])])]
private def c9b_4 : Cert := .s 0 0x1000001220200a2c1 0xc40042800042408 0x119460000a10048ac9 [(47,.s 1 0x200000900810040c28 0x10040000a020482c0 0x1004010220000aee8 [(63,.ds 0x7f852 [(0,.ds 0x2325f91f1684a07006 [(5,.c 0 0x440002a00042020 0x8000802002002000 0x8440800a00048281)]),(56,.dc 0x7fdc76d90e3346f16c4e0f81c)]),(56,.ds 0x1c7 [(54,.s 1 0x100408000020006c0 0x100100012040800 0x101400020100422c0 [(0,.dc 0x8ca016c57e1684a0fc06)]),(0,.c 1 0x2000008008100402c9 0x400000100a02040c08 0x400000102200002ec1)]),(0,.c 0 0x10440002a02008a80 0x802012040468 0x10440900a1004a229)]),(61,.ds 0x1ef [(58,.ds 0x759c659833 [(5,.dc 0x7fded6d9af5891e32c370a805),(0,.ds 0x5 [(11,.dc 0x7fded71db65891e32c7f16837),(53,.c 1 0x8020000010008449 0x500100202000408 0x850010220000a041)])]),(5,.c 0 0x1060012a02008240 0x2800002012040020 0xa040100a1000a261),(56,.ds 0x1c6 [(0,.s 0 0x8120012002002040 0x102a02040e08 0xa100100210002e41 [(54,.c 1 0x408000100000002e41 0x120010010040040 0x8100102012042001)]),(44,.ds 0x166 [(6,.c 0 0x3060002802040808 0x800102002002040 0x2940110810042008)])]),(44,.ds 0x166 [(6,.dc 0x77833)])]),(5,.s 0 0x10040012a0000a2e0 0x109020002012002000 0x119c60140a100482c0 [(0,.ds 0x5 [(58,.ds 0x1d6 [(6,.dc 0x16239437),(7,.ds 0x5883d [(42,.dc 0x156)])]),(18,.dc 0xcc24c6d)])]),(56,.ds 0x1c6 [(44,.ds 0x165 [(53,.s 0 0x820002002002001 0x100400020020006c8 0x10d401000000422c1 [(28,.c 1 0x820100010000409 0x1000000020006c8 0x9001020000022c1)]),(28,.s 1 0x1800100010000c09 0x400108020006c8 0x18401028000022c1 [(70,.c 0 0x40012802002008 0x100102000002040 0x140100810000089)]),(0,.c 1 0x410000000800040ec9 0x500110802040008 0x105001020000020c1)]),(0,.s 0 0x120012012040080 0x10440042a02000608 0x18540000a100422c1 [(11,.dc 0x14624c5a)])]),(44,.ds 0x165 [(53,.c 1 0x100200000100086c9 0xc00100002040408 0x10c0010200004a2c1),(28,.c 1 0x100000100010008c09 0x100400108020006c8 0x1004010280000a2c1)])]
private def c9b_5 : Cert := .ds 0x1e205405 [(68,.ds 0x88562518660d82a [(69,.c 0 0x10400012a22080020 0x100000042002041040 0x110400100a20009045),(15,.ds 0x7d [(28,.c 0 0x10440012a02088020 0x800142002000440 0x10c40140a10008005)])]),(53,.s 0 0x10060002202001040 0x900042032040420 0x18140100230049065 [(58,.ds 0x1d6 [(6,.ds 0x1c66dd5535c7f0cc2e [(28,.ds 0x598e5 [(61,.dc 0x1ef)]),(61,.dc 0x7bc7d)]),(26,.ds 0x167394d7 [(56,.dc 0x71407)]),(61,.c 1 0x8020100010008405 0x500000200001420 0x8500102202009005)]),(26,.s 0 0x20102006000420 0x10840042202041040 0x18040100214001465 [(56,.c 0 0x10060002202001040 0x900042012040404 0x18140100214041045)]),(19,.c 1 0x8820140010008405 0x10900040200081460 0x18100102202009045),(61,.ds 0x1ee [(6,.dc 0x77433)])]),(44,.s 1 0x200800900804008445 0x11000108300c0060 0x900102032048025 [(54,.ds 0 [(70,.c 0 0x2040812006080000 0x100002012040060 0x2140900014048025),(61,.dc 0x75cea38854)]),(61,.ds 0x232 [(58,.c 0 0x500100802008000 0x2000000810001460 0x2500102010009025),(12,.c 0 0x11000120220c0020 0x2000002802001440 0x2900100020049425)]),(12,.ds 0x67 [(29,.c 0 0x1100012022000020 0x802802001440 0x900900020009465),(18,.c 0 0x11100012002001020 0x802806040440 0x10100900004009465)])]),(6,.s 0 0x1c00012202088020 0x2040842802001040 0x3d40840210049004 [(29,.c 0 0x3040852002001000 0x100002a22000060 0x2940840220009025),(26,.c 0 0x1040012a06000040 0xd00042002041020 0x540000a14001065),(0,.c 0 0x440012a020c0020 0x100002002008044 0x2540840a10049005)]),(56,.ds 0x1c5 [(12,.s 1 0x208100000804040404 0x38008508000c1001 0xa900842002001005 [(29,.c 0 0x8100010822000004 0x2800840820000400 0xb100842000001005)]),(0,.ds 0x6 [(10,.ds 0x53 [(18,.dc 0x1fe7bc95)])])]),(12,.ds 0x1f466 [(26,.c 1 0x200800040804040405 0x401400010800041020 0x401c00042002001005)]),(15,.c 0 0x11440012a22080000 0x2800842012040420 0x1a440840a30048025)]
private def c9b_6 : Cert := .ds 0x27c3a [(40,.s 0 0xc0002802040080 0x800142206008409 0x9c0110a14049021 [(29,.ds 0xee [(55,.dc 0x1ff76dbf43806),(63,.c 0 0x40012822001000 0x8100040820000428 0x89400022000090a1),(68,.dc 0x8bddd589474343d0a805)]),(68,.ds 0 [(69,.dc 0x89d42434931f83d0a805),(63,.dc 0x7fddb5090d0f42a07805)]),(63,.c 0 0xc0012802040028 0x900042202001480 0x81c0000a04049089)]),(12,.s 0 0x1090a0002002000080 0x1028060c0428 0x1098a0940004081429 [(58,.s 1 0x200000802006001401 0x4001400020000a8 0x4a0142800001029 [(15,.s 1 0x100020840000001481 0x400140800008428 0x400002802009089 [(55,.dc 0x22a)])]),(29,.ds 0x1c73bc1b [(10,.c 1 0x20842000001481 0x8100140002008400 0x8100102820009081),(15,.ds 0x7e [(68,.dc 0x8ba21)])]),(56,.c 1 0x200000842004041489 0x81001400020c0008 0x81a0102800081081),(15,.c 0 0x200000942002080420 0x90a0002802048008 0x2098a0840000009481)]),(44,.ds 0x166 [(47,.s 0 0x5001020220c00a0 0x8c0002802008408 0x5c09008300c8029 [(60,.dc 0x1e26d57f5891d3987d0f41b)]),(56,.s 0 0x10c0102802080008 0x800002026000401 0x1c0000834040089 [(58,.c 0 0xe0002806000000 0x5a0100800000408 0x540102014000081),(53,.c 0 0x60002026080000 0x100002012040488 0x9401000340c0081)]),(0,.s 1 0x200000000006008481 0x4401008220c0028 0x4c0002820048089 [(53,.c 0 0x200060002006008000 0x4001020220c0428 0x2004401000340c80a1),(28,.dc 0x3987f)]),(15,.c 0 0x10a0102012080020 0x440002822040408 0x201ce0000830048080)]),(56,.s 1 0x2080a0840814000408 0x1000402200c0488 0x81a0002a320c0000 [(54,.c 0 0x14600020220c0000 0x900042012000480 0x85408000340c0081),(0,.c 0 0x5000022220c0080 0x80a0042812000408 0x85a0800a340c0001)]),(15,.s 0 0x4000020220c0028 0x1098a0042010000400 0x1094e0000a300c80a8 [(47,.ds 0x1bc5fc07 [(60,.dc 0x22f788e63301b)]),(0,.dc 0x1b64790e3302a06c05)]),(0,.s 1 0x208000840014000409 0x440040a200c0488 0x8440802a320c0001 [(53,.dc 0x8a5b16a8e23582f),(5,.ds 0x2f [(54,.c 0 0x4400420200c0020 0x8000802006000000 0x84408400340c0081),(35,.dc 0x55d1c)])])]
private def c9b_7 : Cert := .s 0 0x20c0012006000008 0x1010a0000810001840 0x1035601022340c1828 [(47,.s 1 0x2000c0800810008048 0x11001002200c0860 0x1c0002a220c8028 [(12,.c 0 0x5001020220c0820 0x1080002802008048 0x1d808000200c9041),(0,.c 0 0x4c01028200c0828 0x180002202008040 0x540800a300c8049)]),(59,.s 1 0x100820100a14008840 0x50822080068 0x880142224088028 [(12,.ds 0x1ee59d5635c66 [(15,.c 0 0x20110820088060 0x80002822000808 0x28a0052000009848)]),(56,.dc 0x1d971db659d544789e0d81c)]),(42,.ds 0x155 [(33,.c 0 0x15000120220c0020 0x1000a0042012000808 0x1005a0000234048861),(56,.ds 0x8dd534b11e3949e0d81b [(58,.c 1 0x200000040814001009 0xe0000800000848 0xc0042012001041),(0,.s 0 0x180012032040000 0xc0042804080008 0x1400008340c1049 [(53,.dc 0x71db66b12e3bce73589e24c1e),(11,.dc 0x71db651d1e39cd63309e24c5a)])]),(15,.s 0 0x1000012002081061 0x1000a0042012040800 0x1014e0000810009849 [(29,.c 0 0xe0050820000028 0x1000a0002802001800 0x101040042020009849)]),(0,.ds 0x7406 [(54,.c 0 0x4400420020c0820 0x20012012000040 0x4600500340c0001)])]),(15,.s 0 0x14001122220c0020 0x100020002012001840 0x1004e0100a30049828 [(0,.ds 0xa806 [(58,.dc 0x1ee755bf58866),(18,.c 0 0x40112002008828 0x1000a0002802040040 0x1020e0010200009049),(61,.ds 0x1ee [(29,.c 0 0xc0102820000828 0xa0012002008040 0x2060010a20009049),(44,.c 0 0xc0102800080828 0xa0012002008040 0x2060010810089049)])]),(61,.c 0 0x10a0112002008808 0x440002a220c0040 0x24c0100a300c9828)]),(0,.ds 0x6 [(54,.c 1 0x102020002014000841 0x5001100020c0060 0x4025001020240c0021),(3,.c 0 0x520112222080000 0x102000002012041008 0x102500100234081041)])]
private def c9b_8 : Cert := .s 0 0x2000812006080428 0x10c40042a22040200 0x11b4e0800a34000e28 [(34,.ds 0x7896245405 [(11,.s 0 0x2000102402001801 0x18900040402048040 0x1a140002024089041 [(28,.c 1 0x800040014008841 0x2840142000080000 0x2040002406008041),(58,.dc 0x1d535865)]),(68,.ds 0x2211f82a [(6,.c 0 0x4401020220c0028 0x200800002402008040 0x200c400404300c9009),(69,.dc 0x8b47d1983e06c06),(7,.c 0 0x4401020220c0028 0x8800042402008400 0x84400004300c9089),(12,.c 0 0x4001420220c0028 0x8800002400008400 0x184001404200c9229)]),(6,.s 0 0x1001004320c0020 0x1800040402001041 0x3940042034041029 [(58,.dc 0x758e71f82a),(15,.dc 0x5587f1941e)]),(7,.s 0 0x40002406080088 0xd00140422040420 0x95401020340c0029 [(12,.c 0 0x5000004220c00a0 0x8800140406008408 0x95001020240c9029),(15,.c 0 0x4400020220c0080 0x8000042412000428 0x9c401004300c8021)]),(56,.ds 0x1c5 [(0,.ds 0x6c06 [(10,.s 0 0x5001020220c0000 0x12040042000001400 0x1a5401004300c1001 [(26,.dc 0x20671db65951739cd525c66)]),(12,.c 0 0x10500000422080200 0x2000042402041008 0x1a500102024001201)]),(12,.ds 0x67 [(29,.dc 0x1ef3b853)])]),(12,.ds 0x1f467 [(29,.dc 0x1ef3b853)]),(15,.c 0 0x11440102022080200 0x2800042012040428 0x1a440040430048229)]),(13,c9b_4),(2,c9b_5),(7,c9b_6),(6,c9b_7),(12,.s 0 0x105a0010822000200 0x28a0840804040428 0x113500802024001e28 [(19,.s 0 0x1080a0102002080820 0x10100002002008608 0x11a9a0840000009a01 [(35,.ds 0x11b [(10,.dc 0x22115406)])]),(63,.s 0 0x9020002006008801 0x500002822040208 0xa500840024009621 [(55,.c 0 0x580012022000200 0x2880842000041420 0xa500840024009621),(59,.s 1 0x2800840820001208 0x20010800008828 0x2820852002009000 [(26,.c 0 0x820012006000000 0x8100002802000028 0x8900040004001a20)]),(40,.c 1 0x2000040824041009 0x400000010800048e28 0x402000042002009e01)]),(0,.s 1 0x202000840804041409 0x10500100820040a28 0x12500042022001201 [(53,.c 0 0x10520002002008200 0x2000042002041428 0x12500140024009621),(40,.ds 0x143 [(11,.c 0 0x100112002008800 0x42826040000 0x12100010824009001),(15,.c 0 0x12000050022001420 0x110080002820040008 0x102080142000009621),(44,.dc 0x81967)]),(15,.ds 0x7f [(29,.dc 0x8bd7e3a857)])]),(44,.ds 0x166 [(64,.c 0 0x10a0112002008800 0x200800802806040408 0x210980900004009c20),(15,.ds 0x7e [(29,.ds 0x6f8ec [(53,.dc 0x7b5ae59c53)])])]),(15,.ds 0x7e [(29,.dc 0x1be6b8ec)])]),(44,.ds 0x162 [(40,.s 0 0x20c0012806000008 0x880102000008e00 0x2140100834048a28 [(68,.c 0 0x40102822040028 0x200800012012000400 0x210040010830048209),(64,.s 0 0x80012012040820 0x880102004008409 0x10840100814048821 [(56,.ds 0x1c6 [(11,.c 0 0x10040102802000800 0x900012012040000 0x10140010814000001)])]),(0,.c 1 0x400000100804008e09 0x100010832040028 0x180102034048021)]),(56,.ds 0x1c7 [(35,.c 1 0x400000000830040e01 0x2038009008040c0000 0x202800802036000001),(54,.ds 0x1b6 [(10,.c 1 0x800034040401 0x15201000000c0000 0x500102032080001),(0,.ds 0x2347b5ac5f52e32c9e16805 [(18,.dc 0x8c5ee6a97e5952c35496)])]),(0,.dc 0x2545306c06)]),(0,.ds 0x9514c2a06c06 [(15,.ds 0x7f [(29,.dc 0x8ba216fdb66bced16805)])]),(15,.ds 0x7f [(29,.c 0 0x202800900820000c20 0x40002822000008 0x2038e0802000008408)])]),(56,.ds 0x1c7 [(35,.ds 0x7791b [(0,.ds 0x5 [(11,.c 1 0x2000840834040001 0x2080000108000c0800 0x20a000852012080001),(42,.dc 0x1c647cee398d525853)]),(42,.c 0 0x9000012806080000 0x800042012040c00 0x18500000834040a00)]),(54,.ds 0x1b6 [(10,.c 1 0x8000840014040401 0x15200500200c0000 0x8500002032080001),(0,.s 0 0x10460002022000a00 0x81000520020c0000 0x1a540810024080201 [(28,.c 1 0x402000840012000a01 0x40012006080000 0x2060842014000001)])]),(0,.ds 0x6c06 [(10,.c 1 0x2000840016000401 0x4200102220c0000 0x24800422300c0001)])]),(15,.ds 0x7f [(29,.s 0 0x2040012822000008 0x1098a0040820000c00 0x10b0e0002200008809 [(47,.c 0 0x40002a22000820 0x9080002002008408 0x98c0800a20008001),(5,.ds 0x1b54b11d3b8cc0a806 [(61,.dc 0x7f5ef795bd6ddad47d0e)])]),(0,.ds 0x2a06c06 [(10,.c 1 0x108020840010008401 0x440050a020c0400 0x84c0002a000c8001)])]),(0,.ds 0x2a06c06 [(10,.c 1 0x102020840214000401 0x4400508220c0400 0x24c0002a240c0001)])]
private def c9b_9 : Cert := .s 0 0x1208104830052000 0x24884d002002008 0x40841a30051658 [(49,.s 0 0x1300004820013020 0x100400418200186c8 0x1034200500200b2e4 [(4,.s 1 0x2042840804041018 0x10000180204808c 0x214084502000b094 [(64,.ds 0x205 [(13,.c 0 0x1010000500200a000 0x1002004800042008 0x11142841000008010)])]),(26,.ds 0x35867 [(56,.c 1 0x10204000404048c 0x10040040002041248 0x101420008000112c4),(18,.dc 0x13424c56)]),(61,.ds 0x1ee [(56,.c 0 0x1000000020003640 0x2040000822052008 0x214200080005164c),(13,.c 0 0x1202004000002020 0x2240000802052008 0x3042001800058648),(18,.dc 0x13424c56)]),(47,.ds 0x17e24c56 [(38,.ds 0x4d06c [(16,.dc 0x8619c53)]),(56,.c 1 0x10280080004240c 0x100400008020412c8 0x101420000200132c4),(13,.c 1 0x100408008000486c8 0x2000802042028 0x1024200000001a2e0)]),(18,.ds 0x93 [(10,.dc 0x811c555934498cb25c7d1583d)])]),(50,.s 0 0x3004100206000410 0x404081205004c 0x230004421405343c [(54,.s 0 0x1204100006002030 0x1040050120404c4 0x34000501405a0b4 [(42,.ds 0x153 [(6,.dc 0x1cf6d955394951f86f0bc15),(63,.dc 0x7f5c56dd3524c871fc6d15815)]),(61,.ds 0x1ff7b495 [(15,.ds 0x7f [(28,.ds 0x7b9cf4d8e61f46f [(4,.dc 0x27)]),(38,.dc 0x1fd7b9b74d4931b4560dc15)])]),(63,.c 0 0x1204000006000430 0x44000002058080 0x834000500401a4b4)]),(36,.ds 0x739251542e [(63,.ds 0x7f4560fc1b [(12,.ds 0x66 [(26,.s 1 0x1804041488 0x200000800050038 0x204001002011090 [(2,.dc 0x17)])])]),(7,.dc 0xfc1b)]),(15,.s 0 0x40040020034d0 0x2204040802040028 0x320014020000b470 [(28,.s 0 0x3004004812000080 0x204140002002470 0x220014481000a0bc [(33,.ds 0x10d0d41b [(2,.dc 0x7bc16)])]),(63,.dc 0x7fdee79dce5550e1fc6d0b815),(2,.dc 0x8bde6438570a815)]),(63,.ds 0x7f5ce [(7,.c 1 0x200040804043438 0x1000004a00050088 0x1204040202013430),(12,.ds 0x66 [(26,.c 1 0x20004080405040c 0x1000004800041038 0x1204040002011014)])]),(7,.c 0 0x1104104012001080 0x4040a02050408 0x300004a140530b0)]),(64,.s 0 0x1208104804002430 0x804c81205000c 0x1024014021405343c [(36,.ds 0x125 [(33,.dc 0x4386c)]),(56,.s 1 0x20000084801605040c 0x1040108202001010 0x4804021005301c [(35,.dc 0x4746f)]),(15,.c 0 0x1208944000003430 0x1024800ca0200a000 0x10040840a1004943c),(47,.c 0 0x1208904000003430 0x1024800ca02002000 0x10040800a1005143c)]),(63,.s 0 0x1208004200003610 0x24800c822052008 0x8140001a2005961c [(5,.ds 0x1ee5f95643c2e [(26,.c 1 0x8049006040004 0x400082020012a0 0x40041a00051284),(9,.ds 0x1fe7bde6555261f8651342a [(47,.c 1 0x808000041220 0x40008a02058000 0x48800a0001b020)]),(7,.dc 0x1fe7997d555261f8650e82d)]),(26,.s 1 0x10804500404068c 0x40040202041018 0x140005a00011294 [(57,.c 0 0x1240000200001280 0x8200008806000000 0x8040041a0404128c),(39,.ds 0x13c [(42,.ds 0x157 [(33,.c 0 0x1000000202010210 0x8000044004010408 0x810000c206000294)])])]),(47,.s 1 0x10080800000868c 0x40008a22050008 0x348004a2005a284 [(4,.ds 0x25027 [(12,.c 0 0x1000804022000010 0x800c820041088 0x8108808002009094),(29,.ds 0xed [(51,.ds 0x19c [(3,.dc 0x1e)])])]),(12,.dc 0x73d9f4dd1d3b49421467)]),(61,.ds 0x1ee [(9,.c 0 0x2248004802012008 0x920800d00004a000 0xb140001a00019208)]),(7,.s 0 0x48004a20050080 0x20804c802003410 0x924004122005b410 [(56,.c 1 0x1008048000041418 0x40008a02050088 0x1040040a20013090),(3,.c 0 0x820800500000a088 0x20804c022052000 0x9000041220059018)]),(42,.ds 0x156 [(33,.dc 0x157)])]),(5,.ds 0x795b65550e3947f13c3f0a817 [(26,.c 0 0x10480018000012c0 0x8108a06000020 0x401412140512e4),(47,.s 0 0x1008100820018084 0x40008a22011240 0x488002100492e4 [(13,.dc 0x6711e2186c)]),(61,.s 0 0x104810100000a240 0x8008832052000 0x2040001a30059260 [(2,.s 0 0x2008108820011020 0x1000000a22018040 0x3008009210049044 [(54,.c 0 0x1040101020010040 0x2000000032050020 0x2048009010048064)])]),(6,.ds 0x37 [(2,.c 0 0x1000141012001020 0x40000a22050040 0x1048049a30059004)])]),(56,.ds 0x1ef7143d09c1e [(10,.s 1 0x2040808206001480 0x1000148012040004 0x2040040a30051084 [(13,.dc 0x11e2186d)]),(2,.ds 0x5591c35c16 [(29,.dc 0x19e55cec)]),(26,.dc 0x156470d7)]),(61,.ds 0x7b87f [(29,.c 0 0x1040104a20001050 0x20220800c822000400 0x20224800120000945c),(2,.c 0 0x3208104a00001410 0x4800d802008040 0x2240001210059454)]),(7,.s 1 0x200040808a06018480 0x149032040008 0x248045a3005a088 [(12,.s 0 0x8104820050088 0x20880c806000410 0x1200941024051418 [(15,.c 0 0x200008004822008080 0x100010c820040008 0x201208940000009490)]),(4,.c 0 0x100810c02000a080 0x845032042008 0x48849a14048098)]),(26,.c 0 0x1248104a04000050 0x20804d002001600 0x40041a1405165c),(15,.ds 0x1f46709c1e [(2,.ds 0x16 [(35,.dc 0x1cf470ec),(29,.dc 0x1ce678ec)])]),(2,.c 0 0x1208904000001450 0x24800ca22010000 0x40841a30051454)]
private def c9b_10 : Cert := .ds 0x7152724c7f0fc1b [(68,.s 0 0x10000104a20081271 0x1040405c822040008 0x2004040192020092d5 [(13,.s 0 0x40411c002002020 0x10000004a0004a2c9 0x2104040592020082c1 [(4,.s 0 0x4045002002081 0x404018802048008 0x10040015920000a011 [(64,.c 0 0x210000015802008000 0x1000004c800042008 0x20000014120000a011)]),(16,.ds 0x2298956550927434ca2142e [(42,.c 0 0x40401c002010020 0x200000040800012008 0x2104040582020022c1)])]),(16,.ds 0x81884 [(38,.ds 0x132 [(44,.s 0 0x200000004000010084 0x10004008002011201 0x21040410000008128d [(40,.dc 0x5183a0dc15),(6,.c 0 0x404004002080008 0x100004008002001040 0x10040010800009100d)])])])]),(19,.s 1 0x1248090020082c0 0x8014800209082c 0x10180045800018acc [(4,.s 0 0x10120005800088080 0xa014c80200080c 0x1218014120000989d [(47,.dc 0x5f50e),(50,.dc 0x6513246ccc06c16)]),(33,.c 0 0x101240042000882e0 0xa400900200080c 0x12180841200018acd),(12,.ds 0x66 [(15,.c 0 0xa410400008882c 0x100240088020002c0 0x12080940800009acd),(0,.ds 0x6 [(56,.s 0 0x124108800091000 0xa004080201080c 0x10184048000001acd [(47,.dc 0x8117d4ec871383e),(61,.ds 0x1ed4ec4e [(6,.dc 0x36)])])])]),(0,.ds 0x6 [(56,.s 0 0x101241000000802c0 0x2400880200000c 0x121008480020102c5 [(11,.dc 0x81d974ed1c32c9e2105a),(55,.dc 0x6f197)])])]),(13,.s 0 0x1000010420000aae1 0x40400c802042008 0x104248182020182d1 [(36,.ds 0x126 [(33,.ds 0x1ed51d0d [(53,.c 0 0x420001002010280 0x12020008200050028 0x12400001202002271)]),(61,.ds 0x7b547 [(53,.dc 0x1ef759ac4ecce2106d0d405)])]),(42,.ds 0x15351d1d [(56,.dc 0x1d6719ac470841b43a0d405)]),(56,.ds 0x1c6 [(61,.ds 0x1ed51c05 [(53,.dc 0x1ef759ac5993b328841b435)]),(0,.ds 0x51c05 [(53,.dc 0x6a965)])]),(61,.ds 0x7b547 [(53,.c 0 0x420100200008220 0x2020008002050008 0x240010020005a259)])]),(38,.s 0 0x10004814022000080 0x10004008220041259 0x80910202019a55 [(58,.s 1 0x20008094000401880c 0x442000010d9 0x80100202019855 [(61,.dc 0x1ef0d01e)]),(61,.c 0 0x8411002201880c 0x200400c020040000 0x2080104200019a5d),(26,.c 0 0x1008415000201080c 0x1000400c000041280 0x80144204011add),(42,.dc 0x54d3e)]),(42,.s 0 0xa0018802018884 0xa0040a04050059 0x10504008224008ad5 [(5,.ds 0x2d [(9,.dc 0x13d1944e),(12,.ds 0x65 [(29,.c 0 0x20010820001060 0x80048822000000 0xa00500000090c5)])]),(12,.ds 0x65 [(29,.dc 0x719bf6bcec17c3509405)])]),(6,.ds 0x360b406 [(33,.ds 0x10d [(50,.c 0 0x104001002008860 0x8400000205000c 0x2180001204058045),(61,.s 0 0x1a0010000018860 0x4a0009022050008 0x2500011220048049 [(2,.c 0 0x520010222050020 0x2020008000010040 0x2500009220048025)])]),(61,.s 0 0x4a4118802010020 0xa000180005084c 0x240401900204180d [(29,.ds 0x719bf599424f51b3b8ca1fc2d [(0,.ds 0x6 [(56,.dc 0x6f13f47005)])]),(15,.dc 0x1bf651675091b328961fc2e),(56,.dc 0x1c659cca)]),(44,.ds 0x165 [(50,.c 0 0x104101002001820 0x8400080205000c 0x180001004059045),(12,.ds 0x66 [(26,.c 0 0x5a0118000011820 0xa000180205000c 0x500019006001045)])]),(12,.ds 0x65 [(29,.dc 0x1c65f53f4951b3b8350b805)])]),(33,.ds 0x10d [(50,.c 0 0x1040010020088a4 0x84000002050008 0x2180001204018095),(0,.dc 0x4f0b406)]),(44,.s 0 0x104a4100820010828 0x1a0009802018284 0x1250480102400829d [(40,.s 0 0x10100011022011280 0x2000000824050038 0x12180101004009ab4 [(0,.ds 0x6 [(56,.dc 0x7b5bf59cd517c2505c05)])]),(18,.ds 0x20725816 [(50,.c 0 0x1041010020018a0 0x8400080204800c 0x2180001004009095),(12,.ds 0x65 [(26,.dc 0x815c5498d71343d09c07)])]),(12,.ds 0x65 [(26,.dc 0x1c6594ca1985f0b81b)])]),(12,.ds 0x65 [(29,.dc 0x7b5c65f4ee09405),(0,.dc 0x4f0b406)]),(0,.dc 0x4f0b406)]
private def c9b_11 : Cert := .s 0 0x4224082cd0 0x8004c03205200c 0x104c40402140d165c [(49,.s 0 0x10440014022001200 0x440240c2458 0x1044200000408bed4 [(55,.s 0 0x800040000116d0 0x4800400220d0000 0x4020400240c9651 [(64,.dc 0x811bf5f94626887),(61,.s 0 0x4800140220d0000 0x80000000011650 0x24020040200c1651 [(15,.s 0 0x2000014022001011 0x4000040200c0440 0x24820000000c9011 [(9,.c 0 0x82010002088000 0x2000004002040000 0x2082004000009201)])]),(47,.ds 0x17e [(9,.dc 0x2689619c4f)]),(40,.dc 0x1535093735cca24c3d)]),(61,.ds 0x7b4871fc6c17c530cc1f05c05 [(19,.dc 0x7b98f4c8cc268861944d0941e),(18,.dc 0x1ee63c961944d0941e),(4,.dc 0x1ee75d4733c7d1682606c15)]),(16,.s 0 0x14006092040 0x10440040000011608 0x10442004004083ac4 [(47,.s 0 0x2004002082005 0x2001ec0 0x42800000013a8d [(64,.c 0 0x10040804000090008 0x10000000002001c00 0x42800000013c0d),(58,.c 0 0x40800002010888 0x400004002001440 0x44280400001300d)]),(0,.ds 0x5 [(11,.c 1 0x2040002003801 0x14006080040 0x44004013041)])]),(47,.ds 0x5fc6c [(19,.c 0 0x10040004002081280 0x2000002008c0c 0x10042800000009ad5),(0,.c 1 0x400002000000048a8d 0x800002041458 0x280402000b4d5)]),(0,.ds 0x5 [(11,.ds 0x6dd5651cd532c9e2586c19c5a [(64,.c 0 0x10040014006080000 0x10002044000048800 0x4200000408b811)])])]),(47,.ds 0x5f90d1f466 [(19,.ds 0x5889a17c3d [(63,.ds 0x1ff [(16,.s 0 0x8000c002090004 0xc0000200011688 0x8040808202001285 [(11,.dc 0x1ff6d93b4dd0e32c9e1945a)]),(0,.ds 0x5 [(54,.dc 0x7f5b65f53f4c8cc1fc531383f)])]),(0,.ds 0x5 [(54,.c 0 0x410040804000080050 0x410000108002008e00 0x40900010018ed5)])]),(63,.ds 0x1ff [(16,.s 1 0x8000808002002405 0x40000000c202001a80 0x408080000200013a05 [(3,.c 0 0x400004202010280 0x8000013008 0x8400800202003201)]),(18,.ds 0x2547f [(9,.c 0 0xc0004200003200 0x80800002042008 0x8040800202009201),(0,.c 0 0x40004202042080 0x808000400000ac0c 0x80c0800200049895)]),(0,.ds 0x6 [(10,.c 0 0x4c0004220002080 0x80808002003400 0x8440800220009405)])]),(44,.ds 0x162 [(7,.ds 0x3d [(58,.c 0 0x4c0004000018088 0x80100002012410 0x44090001000b419),(0,.ds 0x5 [(54,.dc 0x6d97f5953e328851f8530f825)])]),(0,.ds 0x6 [(10,.c 1 0x808010041401 0x80108002058004 0x8010403001b005)])]),(0,.ds 0x6 [(10,.s 1 0x808000058485 0x10440008202041000 0x1044000422001b085 [(28,.dc 0x3987f)])])]),(40,.s 0 0x80054032052808 0x120400042200034c0 0x120c0140210059a8d [(4,.ds 0xd509416 [(63,.dc 0x7f95324c7e),(15,.ds 0x7f [(12,.dc 0x1ed59865),(61,.c 0 0x2040014222002010 0x80004030042808 0x20c0100210048815)])]),(26,.dc 0x7f4d513c16),(63,.c 0 0x2040054022052000 0x808000402000ac0c 0xa0c0040200059a85)]),(61,.ds 0x7b9622687d1985f [(6,.ds 0xd406 [(58,.dc 0x7b5d66d967394ca1fc650cc05),(50,.ds 0x1ed651664c90d3306e19433 [(15,.ds 0x7e [(13,.c 0 0x4010420000a840 0x4004002042008 0x2044000212008041)])])]),(63,.ds 0x1ff [(18,.s 0 0x8084004002002004 0x4000002048e08 0xa0c000020000be14 [(0,.ds 0x5 [(54,.dc 0x2377f5ee6d86d09815)])]),(16,.ds 0x8619406 [(10,.c 0 0x20c0004200091000 0x484008002010400 0xa444008202003005)]),(0,.ds 0x6 [(10,.c 0 0x4c4004020082000 0x2080008202003400 0xa444000220009405)])]),(0,.ds 0x6 [(10,.s 0 0x44400c02200a000 0x80004030052404 0x24c4008210059005 [(19,.dc 0x1ee651654c8cc268851f466),(44,.dc 0x59ce5)])])]),(63,.ds 0x7f5d76f5b765c7d19c4f07415 [(18,.s 0 0x44004202001010 0x4040002048a8c 0x804000020400ba95 [(55,.dc 0x7fdbf434d61f8651584d0e825),(10,.dc 0x35c570e815)]),(16,.s 0 0x484008002010880 0xc0040200011608 0x844400c206083200 [(2,.c 1 0x48006010405 0x44000c202081000 0x400444040200011005),(0,.ds 0x7 [(54,.c 1 0x400000048002010e01 0x800000c006082080 0x8004040004092001)])]),(0,.ds 0x5 [(55,.s 1 0x48006001611 0xc202088080 0x4040220009291 [(58,.dc 0x75c3b)]),(3,.c 0 0x400404004220008280 0x408004008026080008 0x840004020408b219),(42,.ds 0 [(50,.dc 0x6d99454d3735ccc27c6f19853)])]),(42,.ds 0 [(50,.c 0 0x44000202001890 0x4044006082408 0x80c000420408b014)])]),(44,.ds 0x162 [(7,.s 0 0xc4004002008088 0x4008032050001 0xc010003409a419 [(58,.dc 0x759bc4dcca2106714c3f06c05),(12,.ds 0x21867 [(29,.dc 0x4f8ed14c27)])]),(15,.ds 0x7d [(12,.ds 0x9a1985f [(0,.ds 0x5 [(58,.dc 0x1d64d8cc168530dc2706c15)])]),(0,.ds 0x5 [(58,.dc 0x759b6594ca1f85f14c330941e),(54,.ds 0x1b6 [(10,.dc 0x8199659ce53289f24c7e15c15)])])]),(0,.ds 0x5 [(58,.c 0 0x440004002001000 0x80004010010c4c 0x4c010001401381d),(54,.ds 0x1b6 [(10,.c 0 0x10044004022002000 0x10c0240c2400 0x10044100014090405)])])]),(15,.ds 0x7d [(12,.s 0 0x41008400802200880c 0x4104040440200c0400 0x48000c0000c9acd [(4,.c 0 0x4104040040200c0880 0x41008400802200800c 0x4800440000c901d)]),(0,.ds 0x5 [(58,.c 0 0x440004202008080 0x80000012000c4c 0x4c004021000a81d),(54,.ds 0x1b6 [(10,.dc 0x81996394ca27c931f8570f415)])])]),(0,.ds 0x5 [(58,.c 0 0x440004202001080 0x80040012010c0c 0x4c0000214013855),(54,.ds 0x1b6 [(10,.c 0 0x10044008022040000 0x10004044024082400 0x4000c0140d2085)])])]
private def c9b_12 : Cert := .s 0 0x222c810006000430 0x80ae14000004880c 0x1a2c2900204009efc [(13,.ds 0x6c [(50,.s 0 0x200100200002cb0 0x830004100004a048 0x8104101202008470 [(54,.s 0 0x204100002002800 0x2200040000042430 0x20440410020084f0 [(56,.c 0 0x2044040002040880 0x8104100002000440 0xa140140000042011),(63,.c 0 0x20440000020408a0 0x204040002002410 0xa24000100004a091),(0,.c 0 0x2044140002040820 0x204000002002450 0x224004100004a091)]),(61,.c 0 0x8104101002008820 0x2204000202040408 0xa30000120000a451),(0,.c 0 0x8104001002008880 0x204140202040428 0x830010120000a471)]),(53,.ds 0x6bd254381b [(44,.s 1 0x20100000040438 0x1000010020482c8 0x30010100000a6f0 [(0,.ds 0x7 [(56,.c 0 0x2060000002040080 0x10120000000000648 0x121401000000422d1)])]),(56,.s 1 0x20040000040658 0x2002040202040089 0x20020002000026d1 [(54,.ds 0x1b6 [(10,.c 0 0x2060000002040080 0x10120040000000400 0x1a142000000042081)])]),(49,.c 0 0x100600010020082c0 0x2220040000040438 0x1224204100000a6f1),(0,.c 0 0x100600002020082c0 0x2220040000040438 0x1a24004120000a6f1)]),(36,.ds 0x4950e [(0,.ds 0x5 [(54,.ds 0x1cc6d82f [(10,.dc 0x2077f5ef635654989614c3e)])])]),(56,.ds 0x1c5 [(54,.s 1 0x408102140000040e00 0x850002040051 0x810a900000002051 [(7,.c 0 0x40010002042080 0x810a100000002400 0x8142940000040091)]),(0,.ds 0x6 [(10,.c 0 0x10100010202040080 0x18002100000002400 0xa102940200042081)])]),(0,.ds 0x5 [(54,.ds 0x731b61f42f [(10,.dc 0x81dfd635655589614c3f)])])]),(36,.ds 0x4950e [(0,.ds 0x5 [(54,.s 0 0x1006c0110020002c0 0x222c000004040430 0x1a2421010040006f5 [(11,.c 1 0x1800a001004040001 0x40110000040850 0x18044011002000051)])])]),(56,.ds 0x1c5 [(54,.ds 0x1b6 [(10,.c 1 0x840004040485 0x8102150002040000 0x8126100000000085),(0,.ds 0x7 [(11,.c 1 0x840004040851 0x8102150002040000 0x810e900004000051)])]),(0,.ds 0x6 [(10,.c 1 0x12000840204041481 0x8082150002040004 0x1a0a6100200001085)])]),(0,.ds 0x5 [(54,.ds 0x1b6 [(10,.dc 0x819fd6357f594d71f4570f815),(57,.s 0 0x100640100020002c0 0x2224840004040000 0x1a2429000040082c5 [(11,.c 1 0x8004840004048041 0x2150002040800 0x8202100004008841)]),(5,.c 0 0x41006c0100020002c0 0x40202c840004040020 0x1a0429000040082e5)])])]
private def c9b_13 : Cert := .s 0 0x444041022000828 0xe108206008001 0x462951224009049 [(55,.s 0 0x80110226010020 0x80841010011041 0xe949234009021 [(56,.ds 0x7bdd57159e6598e5953e434ed [(26,.c 0 0x50c018002001000 0x8c040010010040 0x582158214011001)]),(57,.ds 0x1ce [(29,.c 0 0x2200850022001000 0x80009020000040 0x2282941200009041),(58,.c 1 0x2841014001041 0x400100202008040 0x480941210009001),(61,.ds 0x1ee [(44,.c 0 0x204118000008000 0x280001002000040 0x2084019010009041)])]),(58,.ds 0x758d5 [(61,.dc 0x1ef66d8f4947e194350bc05)]),(61,.ds 0x1ef [(36,.ds 0x12643ce60bc06 [(44,.c 0 0x4110022010020 0x88009020010040 0x2084011012001041)])])]),(13,.ds 0x7319c6558d5f93d334871b033 [(53,.ds 0x1aa [(56,.s 1 0x22100210000041 0x2040040002010048 0x2042140200012009 [(39,.c 0 0x60000202000040 0x120108000002008 0x2140140210012041)]),(5,.s 0 0x22108002010020 0x460000200018040 0x44204920200a001 [(28,.c 0 0x460100200008020 0x20009002002040 0x244004121000a041),(61,.c 0 0x460101000018020 0x20008002012040 0x244200120000a041)]),(28,.c 1 0x20008212008041 0x440149002000008 0x44004120000a049),(61,.ds 0x1ed3381d [(54,.c 1 0x2008002002041 0x440109002008000 0x46000100001a041)])]),(40,.s 0 0x30801100200a000 0x2208040010012041 0x2102141010018829 [(33,.dc 0x7b55543ce52145f0d82f06c05),(54,.ds 0x1b6 [(56,.c 0 0x48010000002840 0x10a100002002000 0x2142150010010041)])]),(56,.ds 0x7b9d771c86 [(28,.c 0 0x44c108000002808 0x108000202002040 0x2544848210000049),(0,.ds 0x6 [(3,.c 0 0x50c008002002000 0x2008840000012048 0x2506948200010009),(54,.c 1 0x2008002002841 0x2040948002010000 0x40204c840000012041)])]),(58,.dc 0x7b58f5f562554e533c851f805),(28,.c 1 0x40000c008202008041 0x949012000828 0x20084121000a049),(61,.c 0 0x2248100200012820 0x20e008002002008 0x2046009200018049)]),(57,.s 0 0x26110206008001 0x2404101000084c 0x220294121400980d [(29,.s 0 0x240851002001000 0x20200800000884c 0x4294922000980d [(53,.s 0 0x22100220008001 0x1022000044 0x2202141202009005 [(54,.c 0 0x60001020008040 0x2200048022000000 0x2242141000008045),(3,.s 0 0x2200040022000000 0x2108220008009 0x2222140200009041 [(36,.dc 0x1ef731aa599253b8cb07805)]),(39,.c 0 0x2200100220001000 0x20008022008040 0x2220041200009045)]),(61,.ds 0x1ee [(36,.ds 0x4950e [(44,.dc 0x59d3e)])])]),(39,.ds 0x1ce5fd3d1f4671741d05407 [(54,.c 0 0x60100004008840 0x2220808002000000 0x2240841014008045),(61,.c 0 0x2200100202001800 0x20008002008048 0x2220001210009045)]),(58,.s 0 0x2020840012001801 0x200100206000040 0x2640941214009009 [(49,.ds 0x7bd8e5fd551f816 [(12,.ds 0x65 [(3,.c 0 0x600001002008000 0x220840000001048 0x2422801004009041)])]),(2,.ds 0x17 [(26,.dc 0x1d66d9ac5550e394ca05405),(33,.dc 0x7bdd67317f55d0e39cce05405)])]),(54,.c 1 0x26900004008041 0x51012000844 0x202141014008805)]),(28,.s 0 0x40006c100204008860 0x40002c00900200000c 0x204084121400804d [(40,.ds 0x5085f [(56,.c 1 0x40214000849 0x10015000200000c 0x400108100204000045),(44,.dc 0x7b9474947f1683707815)]),(58,.ds 0x1d7 [(56,.s 0 0x528100202000000 0x2028800004000041 0x250094021400080d [(54,.c 1 0x20140010000845 0x2040800006000040 0x2048940004000005)]),(2,.ds 0x7bdd65fd57494e73343305407 [(26,.dc 0x1d7554e533c05)])]),(56,.dc 0x1ee71d7e43c3707815)]),(2,.s 0 0x524110222000020 0x44841002001040 0x54a949220009024 [(26,.s 0 0x40002c010204000061 0x40046c049002001000 0x542141204001045 [(16,.ds 0x85 [(49,.c 0 0x460051000011020 0x122000002010004 0x542041004001045),(56,.dc 0x71db655405)])]),(61,.ds 0x1ef [(16,.s 0 0x2068000202010000 0x52c018000001060 0x2546118200011025 [(36,.ds 0x125 [(49,.dc 0x5092733c841982a),(44,.dc 0x234651424f92733c851982a)])]),(36,.ds 0x13f49405 [(49,.dc 0x8d1b66b1263282f),(51,.dc 0x1ee75db6671673bcca1982f)]),(0,.c 0 0x40206c018002001000 0x40052c000220000060 0x2542108220009025)]),(16,.s 0 0x40006c851002001000 0x40012e100200000060 0x142941200011025 [(39,.dc 0x8c5554ed2521036),(58,.ds 0x1d6 [(47,.dc 0x1d76356521867)])]),(0,.ds 0x7 [(54,.c 0 0x40046c050020000020 0x40012e108002008004 0x542941020008045)])]),(56,.s 0 0x64810002001840 0x200e048006000008 0x254a918224001040 [(16,.ds 0x55d3b21c07 [(49,.c 0 0x60840002010808 0x500010002001040 0x2542850004011009),(51,.c 0 0x2048940000010808 0x508010002001000 0x2540850204011049),(26,.dc 0x1675150e35865)]),(0,.ds 0x6 [(40,.c 0 0x400048140020000808 0x400108010002001040 0x2142050224001049),(54,.s 0 0x40046c140020000800 0x40012c008002000040 0x2540840024000041 [(49,.dc 0x23175daa6357e54cef33036)])])]),(16,.ds 0x7b886 [(58,.c 1 0xa841004001049 0x400140202000828 0x420801202011041),(36,.c 0 0x40006c110000010828 0x40002c009002001040 0x2042011204011049)]),(61,.ds 0x7bd62 [(15,.ds 0x7d [(12,.c 0 0x40042c110022000028 0x40002e008000008840 0x2402108020009829)])])]
private def c9b_14 : Cert := .s 1 0x202148010002c38 0x10440018202008208 0x41066c14020000a630 [(47,.s 0 0x1064810020000aa20 0x820a008012002008 0x18442800210018219 [(10,.c 1 0x908200018401 0x8102008012000000 0x810210021001a001),(56,.ds 0x1c6 [(54,.dc 0x6d407)])]),(36,.ds 0x127 [(16,.s 1 0x800e009002002001 0x400000118202000e20 0x408020101200012e01 [(3,.c 0 0x41042c011002000200 0x40202c008200010008 0x1a402101200012201),(61,.ds 0 [(58,.c 0 0x2060000200010820 0x428001002010400 0xa442101202002001)])]),(33,.ds 0x8c6017fdee7450e1bc5212807 [(28,.ds 0x56 [(9,.c 0 0x208001002002220 0x228018010002008 0x2020011212000201)])]),(61,.ds 0 [(63,.c 1 0x408000009000002e09 0x2200018002000038 0xa22c001000002031),(0,.ds 0x6c407 [(58,.c 0 0x468101000000828 0x228000002002410 0x2642001010002419)])]),(0,.s 1 0x408000009010000e09 0x200118002002038 0x822c101010002031 [(49,.c 0 0x10460001002000a00 0x200010002000438 0x10642011000002231)])]),(16,.s 1 0x102048000002e28 0x150202010409 0x40012e108200012021 [(63,.ds 0x7f9ef [(39,.ds 0x4f052 [(42,.ds 0x157 [(33,.c 0 0x120000200010a20 0x20048002010408 0x8100008202002201)])])]),(61,.c 1 0x402000008200010e09 0x102118002002028 0x212e100200012021)]),(61,.ds 0x71db1 [(63,.ds 0x2327b9cd705b76a9974386d [(0,.ds 0x330521282b07c06 [(53,.ds 0x1ab [(5,.c 0 0x460000200008220 0x2020008002000000 0xa44000020000a201)])])]),(0,.ds 0x7 [(58,.s 0 0x46800000000a808 0x208100202002430 0x2642100210008439 [(56,.c 1 0x2020000210000c19 0x102100002000408 0x210a100200002011)]),(56,.dc 0x4fd0e1bc5413806)])]),(0,.ds 0x7 [(58,.s 1 0x8022140010008c09 0x40202000438 0x820a10020000a031 [(56,.dc 0x1b7)]),(54,.ds 0x1b1 [(63,.ds 0x7fc4a [(56,.c 0 0x64018002000800 0x8108000002002400 0x8144058000002211)]),(56,.dc 0x805c76713f1bc5413806)])])]
private def c9b_15 : Cert := .ds 0x1c5 [(33,.ds 0x1bf6510d [(42,.s 0 0x1052c010022000200 0x80a8040010000c0c 0x18584000234000a15 [(39,.c 1 0x8206000611 0xa004801200080c 0x40008004023000021d)]),(0,.ds 0x6 [(10,.c 1 0x2000808206000401 0x80a0018012000004 0xa084000230000005)])]),(44,.ds 0x167 [(54,.s 0 0x400128110010000800 0x402028808006000410 0x12544810034000610 [(2,.s 1 0x108108006000404 0x2020818002000011 0x402104900020000015 [(28,.ds 0xe7 [(4,.dc 0x705b76b59c388d732c06)])]),(0,.ds 0x7 [(10,.c 1 0x2000808016000401 0x120118002000000 0x2104100030000001)])]),(28,.s 1 0x108012000a11 0x2020818006000408 0x40200c900004000619 [(55,.c 0 0x10584010002000200 0x88108004000410 0x12504900014000611),(2,.dc 0x9c16)]),(12,.ds 0x65 [(29,.c 0 0x128110022000000 0xa8008000000c0c 0x2180908020001815),(0,.ds 0x6 [(10,.c 0 0x105a4010002001000 0x20a0808004000400 0x12504900004001405)])]),(0,.ds 0x6 [(10,.c 0 0x105a4010022000000 0x20a0808004000400 0x12504900024000405)])]),(54,.s 0 0x40802a010012000804 0x41052c040020000600 0x1a546800034000a14 [(39,.c 1 0x400000048012000e05 0x2060808006000010 0x2040840034000015),(0,.ds 0x6 [(11,.c 1 0x200a800014000811 0x448050002000000 0x2444840024000011)])]),(12,.s 0 0x80a201000200080c 0x1050c008022000200 0x1a586840020001e1c [(26,.c 1 0x8048004001611 0x808201800200080c 0x4080a6040000001a1d),(0,.ds 0x5 [(10,.c 0 0x105a4010022000000 0x20a0848000001400 0x1a506840020001405)])]),(42,.c 1 0x8048006000611 0x80a201801200080c 0x408086040030000a1d),(0,.ds 0x6 [(10,.c 0 0x105a4010022000000 0x20a0808004000400 0x1a506800034000405)])]
private def c9b_16 : Cert := .ds 0x1564ec4e [(26,.s 0 0x82310604400001 0xc408004840040410a 0xc400210c204001303 [(54,.ds 0x1de6d58f5b1554c8b3 [(40,.dc 0x76db66356554d34354b413805),(60,.dc 0x1f37898e5893e4dcb710c0e)]),(60,.ds 0x1e2 [(45,.dc 0x16c2cc74)]),(59,.ds 0x1de [(49,.c 1 0x2044004005208 0xc400025000000410a 0xc4080004400401302)])]),(45,.s 0 0x2000c020410008c000 0x4408000810040610a 0x24404020820000b303 [(60,.dc 0x229799b56396a4d10e1d46c),(59,.c 0 0x40082004100486100 0x840204000408008 0x40c220030000f20a),(49,.c 0 0x40040204000488108 0x4082004100406000 0xc220010000f20b)]),(47,.s 0 0x1800904100481001 0xc400000c00040410a 0xc4840800200009303 [(55,.dc 0x849f36fd8f10c0d),(13,.c 0 0xc0040804000402108 0x480000c000002202 0x504290020040820b),(49,.dc 0x8558f)]),(61,.s 0 0x3080014400481000 0x82108500406108 0x200210430000f203 [(54,.c 1 0x802108100008201 0x1800018400082102 0x10440040a303),(66,.s 0 0x42082018400086000 0x188000060040a009 0x380200c20000d201 [(32,.dc 0x45d04)]),(59,.ds 0x76c42 [(3,.c 1 0x2004100403008 0x110200488208 0x10460000b202)])]),(40,.s 0 0x1c0082014100002100 0x420040a00b 0x1800c204030000d203 [(62,.c 0 0xc0014100406008 0x4880000100007200 0x4042110200409209),(44,.ds 0x166 [(67,.dc 0x21f77806),(59,.c 0 0x88010410000e000 0xc0010100406108 0x840110000409202)]),(59,.c 0 0xc008201030000e102 0x8c0040100406008 0x8004200420040920a)]),(44,.s 0 0x188010440008a001 0x8408000840040210a 0x8584010800000d303 [(32,.c 0 0x40104100408008 0x20480000c400400100 0x20084000040000920b),(69,.c 0 0x84080004400083102 0x101080008400406008 0x185000100000409303)]),(59,.ds 0x1db [(3,.c 0 0xc0002004100482000 0x800044400408008 0x480200070008b202),(15,.c 0 0x82004500486000 0x84880040600401102 0xc404200030000f302)]),(0,.ds 0x1cc06 [(54,.dc 0x8861a7cd374087d10c05),(15,.ds 0x7d [(32,.dc 0x22f7d93445d0210c05),(68,.dc 0x22f88445)])]),(15,.c 0 0x181082004700480000 0x408004840040710a 0x1c504200830000b302)]
private def c9b_17 : Cert := .ds 0x1ee75c26 [(13,.s 0 0x82000a44000002091 0x10420040ac08 0x46400b40200008d13 [(54,.ds 0x1b6 [(0,.c 0 0x80440004000408980 0x6000a44000400410 0x2442b0000000a411),(49,.c 0 0x8044000400000a980 0x4002004000402002 0x6442a40000008412)]),(69,.c 1 0x200000b40000400019 0x40000020040898a 0x40034420000a013),(49,.c 0 0xc0400004000408982 0x4002004000402408 0x46402a4000000a013)]),(2,.s 1 0x20000284000400c407 0x1c6000040200005110 0x106002004200409017 [(44,.ds 0x21f7d16340c44 [(14,.ds 0x1f1 [(8,.c 0 0x400004000004100 0x102000800004404010 0x102400904004008015)])]),(45,.ds 0x8456b [(8,.c 0 0x440204000405000 0x100000004304400110 0x10044200030400d015),(32,.ds 0x40854 [(69,.dc 0x8b9f103c07)])]),(32,.ds 0x84503 [(8,.c 0 0x2040844100001010 0x400004200400100 0x2442840200009115)])]),(26,.ds 0x16535405 [(67,.dc 0x21e6dc77),(11,.c 1 0x200002240004005011 0x4000100600004802 0x4000244600401013)]),(44,.ds 0x165 [(67,.dc 0x21f7597d589344547f09405),(0,.s 1 0x100000100100008d09 0x2040804000005598 0x20c090040040d011 [(69,.s 0 0x48010010000c908 0x2080004000405080 0x2400804400009199 [(68,.dc 0x22759d32450b41cc650e81b),(62,.dc 0x1f659d324107f1985f0e81f)])]),(15,.ds 0x7f [(62,.ds 0x7cc1f [(10,.dc 0x7597d59d071f87719455)])])]),(0,.s 1 0x100002000600400d09 0x2040a44000005598 0x820c0a40700405011 [(69,.s 0 0x480004400408188 0x184080040700400800 0x182400a00300009919 [(14,.dc 0x21a7ddef4d1154387316842)]),(15,.ds 0x1022d47e [(67,.c 0 0x80040840400405010 0x400004400400408 0x44284420000d011)])]),(15,.ds 0x7f [(62,.ds 0x7cc1f [(10,.dc 0x7598f5f56d439071f87719455)])])]
private def c9b_18 : Cert := .ds 0x16510c27 [(67,.dc 0x21f4fc9a1fc6d09405),(39,.ds 0x13b [(10,.s 0 0x1080900500484001 0x80004100007400 0x4080c40040b081 [(1,.c 1 0x40808000405480 0x100500488002 0x4000c40000f082),(62,.s 1 0x400080c000003400 0x5000108100088081 0x440040b081 [(14,.c 0 0x10400000c480 0x5000008000084000 0x1000900400488401)])]),(0,.s 0 0x500080104500400880 0x4040808400404108 0x5000c0900100007819 [(19,.s 0 0xc0804400485010 0x4080108400400908 0x4090000000d899 [(68,.dc 0x22e1f8771943e0941b)]),(15,.ds 0x7e [(32,.dc 0x1b65f56741c1e),(68,.dc 0x22e885b659c1b)])]),(15,.s 0 0x40804400087012 0x50108010050040280a 0x5010c090810000d990 [(62,.s 0 0x40804400405090 0x4000008500482000 0x4010c090010008f810 [(3,.c 0 0x1000104100488080 0x80c400400008 0x400080040000b090)])])]),(0,.ds 0x7 [(19,.s 0 0x80004400488d08 0x40c4800400405000 0x4490000000dd19 [(68,.dc 0x8b9b614c430f81b),(7,.c 0 0xc4804400405080 0x4080000400480418 0x404490000008d011)]),(62,.ds 0x7cc7f1b45f15c2507c05 [(32,.c 0 0x40914100401010 0x4004004400400408 0x4044810400009091)]),(15,.s 0 0x100080104100002980 0x40814000407018 0x1000c491050000d811 [(10,.c 0 0xc4814100007080 0x80000500406400 0x44910400409001)])]),(15,.ds 0x7d [(32,.c 0 0x104100008480 0x400400050040010a 0x4044910400009512),(68,.c 0 0x200040104000488080 0x401440040050a 0x20004401040000f092)])]
private def c9b_19 : Cert := .s 0 0xc4a14400405080 0x4408004040048250a 0x1c5046a10300087902 [(9,c9b_16),(58,c9b_17),(61,.ds 0x1ee5953f2684309817 [(59,.s 0 0x40084014500086102 0x88010010040e00c 0x42844110600009116 [(11,.ds 0x76d8f4d0b41f8771bc5a [(19,.dc 0x10f27c75)]),(49,.s 1 0x42000100405018 0x4000001400048810a 0x400c001040000f112 [(2,.c 0 0x42040014000485110 0x800004100400000 0x204200010000d016)])]),(50,.s 1 0x40004000000408d0a 0x1000004200481019 0x4108400030000f113 [(2,.c 0 0x1044104100485000 0x40000004000408506 0x4204400020000d017),(44,.c 0 0x30c0100100405810 0x80004000482508 0x204400400008f013)]),(40,.s 0 0x40082114000402004 0x420040850b 0x20c210020000f017 [(11,.c 0 0x240040114000408800 0x2002004200404000 0x24204201020000b013),(32,.dc 0x10d41817)]),(0,.ds 0x1f405 [(11,.c 0 0x4204010c000085000 0x2004200408800 0x204200860000f811),(32,.dc 0x8498f589344550e41c15)]),(15,.ds 0x7d [(32,.dc 0x5893d4d1174390207415)])]),(2,.s 0 0xc500000c100480102 0x844a54000405400 0xc4046b1800000d107 [(68,.ds 0x65827 [(69,.c 0 0x100004204200085010 0x421800040c102 0x100000158200009117),(33,.c 0 0x214200480410 0x4000404c000404102 0x40804008200088517)]),(26,.ds 0x868d6 [(62,.c 0 0x1044214000405000 0x480200c000400404 0x4046308204005015),(33,.c 0 0x1004214000404004 0xc0804248000004500 0xc000000c204400117),(4,.ds 0x27 [(50,.dc 0x1dd6d9551cc470980f)])]),(33,.ds 0x2157d5e64f50e418420980d [(0,.ds 0x21a849f327856 [(32,.ds 0 [(10,.dc 0x2167d93e4350214c16),(39,.dc 0x55d3b)]),(39,.dc 0x55d3b)]),(15,.ds 0 [(62,.dc 0x1f3789dd40856)])]),(4,.ds 0x27 [(50,.dc 0x21a7dddd6d89e1cc470980f)])]),(59,.ds 0x1db [(26,.ds 0xd711427 [(3,.c 0 0x80002304004400088 0x44804054400400002 0x4400611060400101a),(44,.s 0 0x84004014400000982 0xc0004000404010 0x48c4110404004012 [(12,.dc 0x45c66)]),(62,.c 1 0x4802000604000010 0x804210000005880 0x4004214600405010)]),(3,.s 0 0xc000401440000a082 0x104300482018 0x40804b50700089012 [(62,.ds 0x7d98f589154089a1fc660fc26 [(50,.dc 0x1f5779974387e1b4650f825)]),(49,.c 0 0x8000200410008a080 0x800244000403008 0xc0802a50400009092)]),(44,.ds 0x165 [(67,.dc 0x21f2687f1b425),(15,.ds 0x8847d [(32,.c 0 0x800104100408080 0x4004004400400102 0x844810400009092),(4,.ds 0x26 [(50,.c 0 0x80104000408980 0x844004000405000 0x40c410000008f012)])]),(4,.ds 0x25 [(11,.c 0 0x104400482800 0x4804000400400002 0x4044814000087012)])]),(15,.ds 0x8847d11427 [(32,.c 0 0x2004300408180 0x44804044400400002 0x44046a10600009192)]),(4,.ds 0x26 [(50,.ds 0x197 [(13,.c 0 0xc4000004000402982 0x804044000400000 0x44044000200002012),(19,.dc 0x2212683d)])])]),(26,.ds 0x4fcd7 [(44,.s 1 0x200000008004005489 0x400411840000490a 0x4004014400401183 [(54,.c 0 0x8104000c000400880 0x4004014400400502 0x4044118404000093),(4,.c 0 0x85084018400401902 0x80004400404088 0x400411c004001193)]),(62,.ds 0x7cd3b15c1f [(0,.s 0 0x80004400400c88 0x40c4218400405000 0x46210204005c09 [(4,.dc 0x63825)]),(4,.c 1 0x204002008604004018 0x44218000005888 0x4044214600401010)]),(0,.ds 0x21f63cd517c3f09405 [(66,.ds 0x8498e5093e4dc67 [(11,.c 0 0x2004204400800 0x4000401c400404000 0x40006250604001011),(45,.dc 0x85dbe5a93435c65)])]),(4,.ds 0x26 [(50,.c 0 0x80004004200001982 0x108404000040400a 0xc10c0000204401910)])]),(44,c9b_18),(39,.ds 0x4fc26 [(19,.ds 0x9a [(7,.ds 0x7d0f405 [(68,.dc 0x8be214f87f1943e0940d)]),(0,.s 0 0x5c0080004000480800 0xc60040c508 0x580080a40600009d11 [(54,.c 0 0x8004000c000408900 0x4000044000480400 0x4040a48400088011),(62,.c 0 0x4000204200085010 0x8020800000cc08 0x4080808600409811)]),(15,.ds 0x7d [(68,.c 0 0x40000004400488500 0x20004024c000404008 0x200040240600009512)])]),(0,.ds 0x6 [(54,.c 0 0x8004000c100408880 0x4000044000402500 0x4040a4840000a091),(14,.c 0 0xc4000004000400990 0x200000a4c000404400 0x244000a40600008411),(15,.ds 0x7d [(68,.c 0 0x240000204400408080 0x4c000402508 0x24000004060000b411),(32,.c 0 0x4400000c100000180 0x700408408 0x44000a48600009511)])]),(15,.ds 0x7d [(32,.c 0 0x4700008580 0x4400000810040000a 0x44040a48600009512),(68,.c 0 0x4000020c000408182 0x200000044400406408 0x24004000860000b512)])]),(0,.s 0 0x1c0082014100082900 0x40844000407018 0x1800c6a4050000d811 [(10,.s 0 0x800c4a10500405000 0x80044400482400 0x46a1420008f081 [(62,.s 0 0x4080004400482080 0xc4a10400405400 0x4046a1020008f001 [(32,.c 0 0x44a14100401000 0x4000004400400400 0x4046a10600009081)]),(66,.c 0 0x80a44100087400 0x40084010500406000 0x40006a50600009481)]),(62,.ds 0x7d947439022785a [(55,.dc 0x7ddbc65d7d4c89a1f8650f825),(7,.c 0 0x40814100087010 0x4004000500406008 0x4046810600009091)]),(33,.ds 0x10e [(55,.dc 0x6fd7d1f83e),(7,.c 0 0x4044100086090 0x240004810000404008 0x24000085030008a011)]),(7,.s 0 0x2400c0014400408080 0x80040500486018 0x24004481010008b011 [(49,.dc 0x63c25)])]),(4,.ds 0x26 [(50,.s 0 0x44004004000082182 0x181084000100400808 0x1c50c0040100087912 [(33,.dc 0x1f56f19643d042747e1d06c),(15,.ds 0x7f [(32,.dc 0x85db741466),(68,.dc 0x8be21)])]),(15,.ds 0x7d [(32,.c 0 0x2004300008080 0x4400001050040010a 0x44042a50600009112),(68,.c 0 0x200460008a182 0x24000001040040200a 0x24004225020000d190)])]),(15,.ds 0x7d [(32,.c 0 0x2004300408180 0x4400004440040040a 0x44046a10600009182),(68,.c 0 0x2004600408182 0x240000040400482408 0x24004621020008f102)])]
private def c9b_20 : Cert := .s 0 0xc508010a100086102 0x280800800426028 0xc424080a200021322 [(51,.s 0 0x1048800100087000 0xc400800000040210a 0xc414090020002d302 [(55,.c 0 0x1801002004a8320 0x44088000000400000 0x44100900200029203),(5,.ds 0xa805 [(32,.dc 0x8599b5f56243d042d47e19c4e),(60,.dc 0x2157d5e75890f1fc0d)]),(0,.s 0 0xc0040800100424108 0x4108000100027000 0x414090020040b209 [(19,.ds 0x9a [(67,.ds 0x21f [(56,.dc 0x21c7197d2d44e)])])])]),(49,.ds 0x18e [(56,.s 1 0x80080040120b 0xc0102000800482108 0x182800100087003 [(54,.s 0 0x80040800000402102 0x1802000100082002 0x1142800100480200 [(0,.dc 0x71d7d410b313805)])]),(66,.s 1 0x2000800408209 0x402008008004a0028 0x28280010002e021 [(12,.c 0 0x402000000000a8220 0x1282000900420008 0x41882800100009201)]),(59,.ds 0x1df4107d19c2a [(17,.c 0 0x80880800000020000 0x8408200080048210a 0x4842800000083302)]),(0,.s 0 0x800c0800100025020 0x84082000900482108 0x404280000008f301 [(57,.ds 0x21a73874 [(54,.dc 0x21f731022686c)])]),(15,.dc 0x1f467)]),(59,.ds 0x1df4107d19c2a [(17,.c 0 0x80880902000020000 0xc408000280048210a 0x44840800200083302),(56,.ds 0x1c5 [(54,.dc 0x21f76db65f92c408b611c0f)])]),(56,.ds 0x71407 [(54,.c 0 0x81040902100480000 0x8010000a000000300 0x140800000402203)]),(0,.ds 0x5 [(54,.c 0 0x80040900100420020 0x8420000a100082100 0x24080200048a201),(15,.dc 0x1f467)]),(15,.dc 0x1f467)]
private def c9b_21 : Cert := .s 0 0xc5008010000082102 0xc8041000406008 0xc41c014120002c30a [(32,.ds 0x1464590219c1b [(45,.ds 0x2177ddc66d56e198470b80f [(36,.c 0 0x40201100400028 0x44008000100000100 0x4404000120040130b),(0,.c 1 0x200100408009 0x4100000200401328 0x4108200200009201)]),(5,.ds 0x1ef0bc05 [(54,.dc 0x7cdee6d96254d47495172dc0d),(36,.dc 0x1624950f)]),(61,.s 0 0x2048100300001000 0x4000801040040010a 0x42140011600009302 [(0,.c 0 0x40048101100008200 0x108010400400108 0x42140011600409201)]),(0,.ds 0x5 [(56,.dc 0x1c76d9625551743cb719443)])]),(26,.s 0 0x80310604420021 0xc4088000400400102 0xc4040141204005303 [(3,.c 1 0x1008041004401009 0x100310200420208 0x1100141600021203),(56,.s 0 0x41080010404400102 0xc8240400405000 0x40140340204005302 [(67,.dc 0x869c76d95651cd51d86613805),(0,.dc 0x21210806)]),(60,.c 1 0x4008041004005300 0x5000300200420120 0x1000041600405202)]),(45,.ds 0x16a2782a [(12,.ds 0x1e72287f1941b [(0,.ds 0x5 [(56,.dc 0x2127196e26842)])]),(60,.s 0 0x1048200000006008 0x4108000200402120 0x4014020120040c22a [(17,.dc 0x7d9e76d56a438b32284606c0e)]),(0,.ds 0x22805 [(56,.c 0 0x400c0200000086108 0x188000000406000 0x140200200400209)])]),(61,.ds 0x7bd1619c1b [(55,.c 0 0x401801102000a0120 0x2088000000401000 0x2108101200029223),(5,.s 0 0x2040010400485020 0x40008001400402002 0x4204010120000f203 [(60,.c 0 0x3048100000007000 0x8000600402020 0x4204000160000d222)]),(36,.ds 0x126 [(34,.c 1 0x800100040120b 0x41000100400480108 0x40000001400025303),(0,.dc 0x9e22805)]),(0,.c 0 0x42040010400484108 0x108100600428200 0x214010020002f209)]),(34,.ds 0x11619c1b [(67,.ds 0x19b589142d0660a81f [(0,.ds 0x5 [(17,.dc 0x27c8a),(56,.dc 0x21a71db659d5527c761941e)])]),(5,.c 0 0x40140400485220 0x44008000400400002 0x4504004100000d203),(0,.c 1 0x8100000408209 0x40040041000485108 0x4014140002d201)]),(12,.ds 0x71d62555474948f1fc6506c05 [(5,.c 0 0x40080110000488220 0x84088000000400002 0xc5000141000009203),(55,.c 0 0x401801100004a8100 0x4088040000400000 0x108101000029203)]),(5,.ds 0xa805 [(60,.c 0 0x100810020000a020 0x44008000000402002 0x4504014120000c202)]),(0,.ds 0x21a849c65189e10805 [(17,.ds 0x21e8594222846 [(19,.c 0 0xc00c0001000420108 0x40080400000a0000 0xc8101200480209)])])]
private def c9b_22 : Cert := .s 0 0x13a0310d004a0020 0xc40a004ac0040410a 0xc434021a200021322 [(47,c9b_20),(51,c9b_21),(13,.s 0 0x402221a800422122 0x1820140a00400009 0x590210b20000a303 [(67,.s 0 0x80302102200022020 0x24001a80040a008 0x142159200028221 [(59,.dc 0x21c77db555d421f46f)]),(66,.ds 0x855cc719aa4b11b2cc8e1b02e [(42,.ds 0x157 [(33,.ds 0x10e [(39,.dc 0x227849af54d0d2dc05)])]),(61,.dc 0x2177b5e2775274347f13c05)]),(57,.s 0 0x101222310200002000 0x4240008800402108 0x101042101a0040820b [(42,.c 0 0x1060010a00408200 0x200048000400108 0x242040a0000a203),(61,.ds 0x7b9e2 [(44,.dc 0x1e76d9af589474781b)])]),(54,.ds 0x1b5 [(56,.s 0 0x1060012000402002 0x280024a000002103 0x2940340000400201 [(49,.s 1 0x102000000402200 0x1800050000400101 0x1922240000002001 [(1,.dc 0x1ab5ac0d)])]),(61,.c 1 0x1802108000008201 0x80001b000022122 0x102210300040a103)]),(61,.ds 0x7b9db595274348d1bc420780f [(60,.dc 0x7892f10c2e)]),(69,.ds 0 [(68,.dc 0x89c05)])]),(26,.s 0 0xa2310604420021 0xc40a000ac0040410a 0xc404214b204001303 [(57,.ds 0x789cc6a96c2cc75 [(55,.dc 0x849f373d6f59d3b2d04203805)]),(60,.s 0 0x4500020a400020102 0x2300e04420028 0x4404214b204005322 [(56,.dc 0x71cd6)]),(59,.ds 0x1de [(56,.s 0 0xc00a2002c04400108 0x8e0250c00405000 0x142312204005208 [(1,.dc 0x16a5886507c0e)]),(49,.dc 0x1db470751181e)]),(56,.ds 0x1c554d1c [(54,.c 0 0x80060340000000200 0x80120018400400100 0x142052404400203)])]),(61,.s 0 0x30a201ac00484000 0x3a0100e00420128 0x230210b20002c223 [(54,.ds 0x1b5589474ed1740806 [(59,.c 1 0x902100100028200 0x800013000080122 0x120103400428202),(1,.ds 0x1b64f8b3 [(49,.dc 0x1b56a91427c8e0b80c)])]),(32,.ds 0x16240867 [(59,.ds 0x849de63d674b11b410b319842 [(34,.c 1 0x102001100401208 0x4000010040040812a 0x40100003400009302)]),(66,.ds 0x2154ec06 [(40,.c 0 0x40100013100008200 0x200002900401028 0x2302001200009221)]),(40,.c 0 0x102110300008120 0x2200002900400008 0x2302103200009203)]),(59,.ds 0x849db1081e [(12,.dc 0x715654bd27234670b80f)]),(66,.ds 0x212 [(60,.c 0 0x1302000600020020 0x220000ac00425008 0x4210200b20000d220),(12,.dc 0x7bdc64bd1b2cc8e19c2e)]),(12,.dc 0x7bdc65993b4bc8e19c2e)]),(59,.ds 0x779c55a966509254388a1f82a [(32,.s 0 0x40302900400028 0x40800052500008102 0x44140010e0040930a [(36,.ds 0x1f76d58e599254710e418b4 [(3,.c 0 0x40002310500000000 0x800201400400008 0x4802101300001202)]),(49,.c 1 0x802240900401008 0x40040010800408328 0x40840240400009202)]),(54,.c 0 0x84022012400480122 0x920340400420000 0x84142303000028202),(49,.ds 0x18f [(66,.dc 0x21571c9f1f466),(19,.ds 0x9f [(67,.c 0 0x801020000000a8020 0x80800000c00400008 0x90204140002d200)])]),(19,.ds 0x9f [(67,.c 0 0x80800143000081020 0x80000002e00404008 0x900041600429200)])]),(49,.ds 0x63d25 [(66,.c 0 0x403a02105000a0020 0xa0041900405208 0x130224140002d221),(15,.ds 0x1f466 [(0,.ds 0x5 [(54,.dc 0x21a7cdcc6d9aa5b0b627c2f)])]),(0,.ds 0x5 [(54,.c 0 0x80260210500420000 0x43022004000a0120 0x142051000480221)])]),(69,.ds 0x7d19c05 [(68,.c 0 0x21a400421122 0x200000041c00484008 0x20000014b200089303),(36,.dc 0x13b4950f)]),(36,.ds 0x125 [(33,.c 0 0xc40a0010300080302 0x802a0208100024028 0x5200201200420223),(0,.ds 0x5 [(54,.c 0 0x80060011100480120 0x84220208500020000 0x240301400420201)])]),(15,.ds 0x1f466 [(0,.ds 0x5 [(54,.c 0 0x80060212100008200 0x8420014a100080120 0x240140400488221)])]),(0,.ds 0x5 [(54,.c 0 0x80060002500480000 0x4300218400420120 0x3403520000a0221)])]
private def c9b_23 : Cert := .s 0 0x3220100500420820 0x828003400402407 0x264401b00002a027 [(19,.ds 0x1ed7198e5992d2787f1082a [(57,.c 1 0x2009000008907 0x44108000080100 0x64001400408007),(50,.s 0 0x4001000480926 0x904100000028402 0x2140101000428814 [(0,.c 1 0x100000400c11 0x100001000488124 0x104101000028015)]),(4,.ds 0x4ec25 [(17,.ds 0x16222846 [(11,.dc 0x1ee6d98f494b527c8c09805)])]),(17,.c 1 0x400828001000400c05 0x80a10a000080502 0x200b400420107)]),(49,.ds 0x18e [(57,.c 1 0x22000100408807 0x1400011000400100 0x160200140000a007),(56,.s 0 0x3060000500400810 0x500010400400500 0x2542010000002017 [(59,.dc 0x76dc511c0f)]),(8,.ds 0x77c43 [(4,.ds 0x25 [(58,.dc 0x1d76d98d2287f1b42605405),(15,.c 0 0x3060010100002010 0x2000100402100 0x2842000400008115)])]),(4,.ds 0x1df6a8b31fc6c0940c [(58,.dc 0x1d76d98d2306d0981503405)])]),(56,.ds 0x7b5d6719965193e4b425 [(8,.ds 0x77c43 [(51,.c 0 0x3048100100002010 0x508010000002100 0x2540010400400015)])]),(8,.s 0 0x1a28100500402004 0x424018400428100 0x2e4c01200002a014 [(0,.ds 0x49806 [(51,.dc 0x7b9b666d252286d11c2605405),(57,.c 0 0x464118500408000 0x2220000400400100 0x264401900000a005)]),(36,.s 1 0x400828001000402004 0x1404118100400100 0xe04019400022104 [(4,.s 0 0x1020101500402100 0xc2c018400420000 0x2444019000022110 [(2,.s 0 0x204c100100020010 0x102c018000400100 0x3860011000400014 [(58,.dc 0x1d72cc42)])])])]),(4,.c 0 0x3060100500400810 0xc2c018400428000 0x244401100002a017)]
private def c9b_24 : Cert := .s 0 0x80020002504402990 0x328300400420420 0x740343104022030 [(47,.s 0 0x80708102100022820 0x20a00200000a507 0x542900000428027 [(4,.s 1 0xa800000400013 0x80100100000428984 0x10090010002a017 [(62,.c 1 0x2000100408885 0x40900000420010 0x4880000000a095)]),(7,.ds 0x3a [(32,.ds 0x66d04 [(57,.c 0 0x240900100000000 0x4600000000400002 0x4442800000008083),(62,.c 0 0x40902100400020 0x4408002100000400 0x4442800000408081)]),(62,.c 0 0x240902000422020 0x4608002000002400 0x4442800000408081)]),(62,.c 1 0xa000100008c05 0x48900000420420 0x24080200040a005)]),(62,.s 1 0xa001104008c84 0x4008302000022430 0x402000340040a894 [(57,.dc 0x1f4735af2dc6d17c06),(0,.ds 0x6 [(11,.dc 0x1f16dd2e49cd61fc6e16826)])]),(15,.ds 0x639571f427 [(2,.c 1 0x100022000100408007 0x80000340000400530 0x20a342000008437),(1,.c 0 0x46000050000a802 0xa002400402082 0x64a3420000084b0),(0,.ds 0x6 [(32,.c 1 0x2200500408001 0x1400004005b0 0x208342400008431)])]),(1,.ds 0xe [(32,.s 0 0x200340500000432 0xa002400400086 0x64a3430000004b4 [(56,.c 1 0xa002000400484 0x40340100400010 0x42242400000096)]),(2,.s 0 0x460341000420020 0x28002004400412 0x542043004000016 [(57,.dc 0x7358f)]),(49,.ds 0x18e [(4,.c 0 0x460241400000880 0x122200400420000 0x542041004022012)])]),(2,.s 0 0x80268242100000010 0x708102000020520 0x540341000420035 [(49,.s 1 0x100002041004000505 0x80320200100020520 0x300241000420025 [(4,.dc 0x875c16ddad5b557408b622c27)]),(26,.ds 0x5a8d6 [(42,.ds 0x153 [(8,.dc 0x759cf6b1564b4d52cc4209417)])])]),(49,.ds 0x18e [(4,.s 0 0x80460041500400800 0x102000400420180 0x542041004022091 [(45,.dc 0x1d76356e49d042cc8c10826)]),(0,.c 1 0x100002041104002401 0x80300200000020da0 0x320241400422021)]),(0,.ds 0x6 [(32,.s 0 0x440003100000180 0x108002500400420 0x540341400400031 [(57,.dc 0x7316c589564510210c3d)])])]
private def c9b_25 : Cert := .s 0 0x81124212500028802 0xa0810a004082432 0x344b114044aa430 [(61,c9b_23),(58,c9b_24),(8,.ds 0x67043 [(59,.c 0 0x24212504082110 0x864a41400400000 0x14290310442a014),(49,.s 0 0x60a50400420010 0x20001400408105 0x4284110408a015 [(60,.c 0 0x1240a40400020010 0x202200404422100 0x14284100400a114),(56,.dc 0x8d1c75b917410b32686f10805),(57,.c 0 0x260a10500400000 0x202240404082100 0x4281100448a105)]),(42,.ds 0x157 [(26,.c 0 0x40006c01a004000100 0x40032c000400420004 0x134004a404020015),(2,.c 0 0x1268042100080010 0x30c01a000028100 0x1440580004a8015),(0,.c 0 0x268042100082010 0x30c01a40002a100 0x1440504004a8011)]),(2,.ds 0x65016 [(40,.c 0 0x248102104020010 0x308012000400100 0x140011004408015),(45,.c 0 0x1248002104080010 0x30820a000028100 0x140201004428015),(0,.ds 0x6 [(56,.c 0 0x40006c900104080010 0x40012c008000400100 0x140802004400015),(17,.dc 0x1ac4b88a)])]),(0,.ds 0x73007 [(19,.ds 0x9a [(53,.c 0 0x60001000488100 0x320108000420000 0x340103000028011)])])]),(62,.ds 0x7cd9c [(59,.s 0 0x8201014004088a4 0x4022002504482000 0x846a1310408a084 [(17,.ds 0x8a [(11,.dc 0x7d5db6d9945f96c2d89d23025),(4,.ds 0x25 [(50,.c 0 0x441000040a0010 0x4004000000402000 0x4840001004082094)])]),(4,.ds 0x25 [(50,.c 0 0x4100104082890 0x4044000000400000 0x84010110448a014)])]),(49,.ds 0x18e5b1142303e05806 [(40,.ds 0x145 [(36,.ds 0x509042286c1782a [(0,.ds 0 [(11,.dc 0x5f)])])])]),(2,.ds 0x6d9945f82605405 [(17,.ds 0x19d5b1424f52d498b623027 [(0,.c 0 0x40006c3020040a0010 0x40402c818000000400 0x40813004480415)]),(15,.ds 0x27 [(47,.dc 0x17f5889a)])]),(7,.ds 0x1ae2283a [(32,.dc 0x6d9945fd6251d172d87d0f405),(60,.ds 0x79994 [(34,.c 0 0x401014004280a0 0x4208008404400400 0x1248003004008490)]),(0,.ds 0x6d9aa65142499150f805 [(17,.dc 0x6b12e)])]),(0,.ds 0x6 [(40,.ds 0x51526 [(17,.c 0 0x40101000420800 0x4008010000020400 0x4040013004402011)]),(17,.s 0 0x443024040a0810 0x400c208400022400 0x48803004482411 [(53,.dc 0x6a967)])])]),(42,.ds 0x157 [(26,.ds 0x194639454b9143588c03806 [(2,.s 0 0x8106000a004400000 0xb00050000420420 0x34201a004020027 [(51,.c 0 0x80040010004020022 0x80108000000400006 0x1140040004400015),(50,.dc 0x650b50980c),(4,.dc 0x4fc26)]),(7,.ds 0x1ac2283a [(60,.s 0 0x1004040000020092 0x10c000400400422 0x114004a404400030 [(57,.dc 0x1cf63957450b3),(49,.dc 0x79dc6639534508e0b825)]),(56,.c 0 0x60040400400090 0x92c018400400400 0x14605a004000013)]),(56,.c 0 0x81060040400400810 0x90c018400400400 0x14605a004000013)]),(2,.ds 0x6518e51416 [(0,.ds 0x6 [(17,.dc 0x4b88c),(56,.c 0 0x80060040100480010 0x10c018000400400 0x14605a000080015)])]),(49,.ds 0x639454503e [(0,.ds 0x23006 [(56,.c 0 0x480060010100400880 0x400122040100080400 0x142010400482011)])]),(0,.s 0 0x8006c00a100008880 0x30c012400420020 0x34005840002a0b1 [(10,.ds 0x6b19754d2e2d09a1fc53 [(67,.dc 0x871965192c454b527c8a1f86f)]),(19,.ds 0x9f [(17,.dc 0x67d2e4508c),(34,.dc 0x731564fd152787d0e826)])]),(7,.s 0 0x3080124004220a0 0x101a28042100002410 0x101164018500408030 [(19,.ds 0x22127c0f [(53,.c 0 0x12000a000028082 0x840042000400402 0x3400080004a80b0)]),(1,.ds 0xc [(57,.dc 0x1ce55945450b3),(51,.c 0 0x110000050002a082 0x8010400402022 0x1400500004280b0)])])]),(7,.ds 0x3a [(53,.s 0 0x3201000004a00a0 0x822002000402403 0x34210a00408a023 [(4,.c 0 0x60001000488080 0x922108000420000 0x14210100402a093),(36,.c 0 0x601010004200a0 0xa20008004482400 0x242001004082483)]),(32,.ds 0x104 [(49,.c 1 0x802800500000413 0x8400110000084a0 0x40801400408093),(0,.s 0 0x4c10a100008000 0x20c812400400430 0x2408194000084b1 [(56,.dc 0x71d9b65d7d4b9152d0530f825)]),(1,.c 0 0x44103100008082 0x90c00a000400002 0x3408114004084b0)]),(60,.ds 0x6518e5883e [(34,.ds 0x114 [(37,.c 0 0x40102404020022 0x1000000400400402 0x1140002004408080)])]),(49,.c 0 0x240011400482020 0xb0200040002a480 0x142801004428093),(0,.ds 0x1b665142499152283e0a805 [(56,.c 0 0x44910400480000 0x108008400400480 0x14481a004002091)])]),(49,.s 0 0x81260a01500420800 0xa002004040a2430 0x4280100448a037 [(40,.ds 0x146 [(56,.dc 0x1c503007),(36,.s 0 0x2010000422027 0x840000004400410 0x480042001104002817 [(57,.c 0 0x80240010100000800 0x100202000004400000 0x100042011004002007)])]),(56,.ds 0x7140f [(0,.dc 0x1c763cd62d426)])]),(2,.ds 0x65016 [(40,.s 0 0x40102104420010 0xb08010000400420 0x340013004008037 [(67,.c 1 0x808001004408405 0x40110000420030 0x80840013000008015)]),(45,.s 0 0x12402081040a8000 0xa08202000020413 0x14000b004408017 [(5,.dc 0x79d6a4ed2d41cb427c2a03405)]),(0,.ds 0x6 [(56,.c 0 0x48006410a100080000 0x480128000000400404 0x14480a004400015),(17,.dc 0x4b88c)])]),(0,.ds 0x6 [(40,.ds 0x51526 [(56,.dc 0x71cd614c26),(17,.dc 0x4b88c)]),(56,.s 0 0x80060002104480810 0x108108000402000 0x144b02404082011 [(10,.dc 0x13e27c53)]),(17,.dc 0x1b66516c4f92e4508c14c05)])]
private def c9b_26 : Cert := .s 0 0x810a0000d04482d00 0x8a04ac0040408c 0x10e21a004083584 [(47,.s 0 0x80182102300084980 0x200888002900406408 0x20090a900200083413 [(60,.s 0 0x4010210a000006084 0x1000002200406508 0x1102808200401096 [(51,.c 0 0x41008900000002012 0x8000200007188 0x40100800200401196),(35,.c 0 0x40000802000003512 0x1000102800402002 0x1102908000001494)]),(39,.ds 0x8a6174fc17 [(10,.dc 0x849674f90f27c6c0f816)]),(58,.ds 0x229849d663d2f1b05f0fc17 [(10,.c 1 0x2802800402407 0xc0000100a00401080 0x80082002300007087),(51,.ds 0 [(11,.dc 0x21775d9c59cb61cc5a)])]),(2,.ds 0x84817 [(10,.dc 0x5503c07)]),(66,.ds 0x2122683e [(11,.c 1 0xa800800001811 0x40108000a00480000 0x100802200407011)])]),(59,.s 1 0x106250104005008 0xc000004200008699a 0x401a4212c00483012 [(2,.s 0 0x82820250100001100 0xc0020002904480012 0x42902342004081016 [(50,.c 0 0xc0004100304080112 0x2804040800005002 0x2900140304481014),(33,.c 0 0x82020202304004010 0x40800052100084102 0x42100010204480116),(14,.s 0 0x80022212000004102 0x40800142004084010 0xc0102100004480116 [(61,.c 0 0x40020012000480112 0x2820000000404000 0x2102102000004016)])]),(33,.ds 0x875924390535cb6 [(45,.dc 0x5ac7516844),(40,.c 0 0x80180002300402980 0x2880042104006008 0x42900010204400012)]),(44,.s 0 0x800a0100d04482990 0x28a0002c00404008 0x2104112104087018 [(1,.c 0 0x1a4110500401800 0x28a0000c00404088 0x2904012004083092)])]),(58,.s 1 0x20000a140304004c08 0x8000004200000719b 0xa2102f00403813 [(45,.s 1 0x20000a000a04400d08 0x40000200800401019 0x80202300007d11 [(2,.ds 0x18e148430580e [(33,.c 0 0x100202100404004 0x40408002100004500 0x40500000204400117)]),(1,.dc 0x5b15c0e)]),(2,.ds 0x84c16 [(32,.s 0 0x508102300000000 0x2008042800401410 0x2502140200001417 [(66,.c 1 0x2040900400005 0x42000000a00401410 0x2008042200001415),(8,.dc 0x1ed75d8e5550f1944709416)]),(33,.dc 0x7bd2e43c0e),(61,.c 0 0x40520100800400100 0x2028000800405410 0x2502102000005017)]),(61,.ds 0x84def [(13,.dc 0x2177b98a58c5b1504409806),(1,.dc 0x58d0316c0e)]),(66,.c 1 0x8042004007419 0x122040300004888 0x182002e00403091)]),(61,.s 0 0x30a0102900405810 0xa0000c0040250f 0x210600a400007017 [(51,.s 0 0x42008010200083111 0x1088100100006808 0x3180100700401815 [(1,.ds 0x1e2589474089f1680f [(55,.c 0 0x100010000480002 0x88100000000002 0x2180100200401010)])]),(40,.c 1 0x400000000a00401c1b 0x4010211080040010c 0x182102300007017),(33,.s 0 0x11a0000100406804 0x4008400a00000650a 0x4210400a200400017 [(19,.s 1 0x602000008200004419 0x400a0008000484908 0x20a4002200400813 [(2,.c 0 0x40124000000480104 0x202400a000004400 0x210000a200404017)])]),(19,.ds 0x8489a [(11,.c 0 0x102100800480800 0x40004008c00404002 0x42106102400081013)]),(66,.ds 0x217 [(0,.ds 0x6 [(14,.ds 0x73 [(10,.c 0 0x4010600a000004004 0x24002400404400 0x2122008400400005)])])])]),(33,.s 0 0xc1024202104086812 0xc20800000458c 0x4010800a204482096 [(55,.c 0 0x40180210000480180 0x8c04a000400400 0x10c20a204000093),(40,.s 0 0x40100010100406104 0x4210400641b 0x80100002204400897 [(51,.ds 0x19b [(3,.dc 0x8699f518d50fc2503405),(42,.ds 0x1c7670d62dc730981703806 [(32,.dc 0x1c655d072cc3e0941603405)])])]),(0,.ds 0x6 [(19,.s 0 0x4012c000000480104 0x8002c04a000000c88 0x8010000a200400895 [(45,.dc 0x66d6c1d01f),(14,.ds 0x73 [(10,.dc 0x6bd3e4b0b51d03e)])]),(66,.ds 0x85d53 [(51,.c 1 0x40304004819 0x10024000040408c 0x108000204402015),(7,.dc 0x7193e4b0d71bc3e09c05)]),(42,.c 0 0x8012c000000400984 0x2c04a100006408 0x10000a304406015)]),(42,.ds 0x153 [(8,.c 0 0xc002304080110 0x102c042000404000 0x1120008304482014)])]),(44,.ds 0x59826 [(8,.s 0 0x4000a0110104082111 0x4000ac00a900005000 0x10c10a404403015 [(60,.c 0 0x100c102000005010 0xc00a804400100 0x100008404007114)]),(1,.ds 0xf [(51,.dc 0x162518d727c6f1983d0540e),(7,.c 0 0x1124010400001082 0x8400ad0040400a 0x18010a104087490)]),(0,.ds 0x6 [(10,.c 0 0x801a4018500401000 0x80100c04486400 0x10411a004083485),(19,.s 0 0x10c10a000081080 0x4800ac002800004808 0x4801a0008400401885 [(4,.ds 0x8c427 [(11,.dc 0x19f65d3f450b42786516825)])])])]),(66,.ds 0x85826 [(10,.s 0 0x410a000ad04482000 0xa4250c00405400 0x4010621a004007084 [(0,.s 0 0x401a4210c00481000 0xa0048d04402400 0x10621a104003085 [(14,.c 0 0x40104218000084084 0x24240400404400 0x12200a404400085)])]),(0,.ds 0x7 [(51,.s 0 0x40108210000003080 0x8040104086018 0x100200504481095 [(55,.dc 0x6f19f354b426825),(11,.dc 0x85d6d55546458b61bc6516825)]),(39,.dc 0x1574ec3d)])]),(1,.ds 0x980e [(10,.c 0 0x10a4210d00405000 0x80042c04482402 0x10621a004087086)]),(0,.ds 0x7 [(51,.s 0 0x80108210000003980 0x8040104086018 0x100210504481015 [(55,.dc 0x6f19f508d52d09a0f825)]),(39,.c 0 0x801a0008500400884 0x80000c04486508 0x100248004083595),(4,.c 0 0x801a4210c00401980 0xa0040d04484018 0x106210104083015)]),(4,.ds 0x26 [(8,.s 0 0x1124210400480004 0x2e208c04000100 0x182048104406114 [(12,.s 0 0x4001a4210500080100 0x4000aa008900400004 0x110e258400001014 [(26,.c 1 0x20010a008804400004 0x50800401110 0x124248400001014)])])])]
private def c9b_27 : Cert := .s 0 0x810a200010000e885 0x4448000080048610a 0x44602a104000a81a7 [(10,.s 0 0x810a0a10d00401400 0x40080040c04486002 0x40002a100040ab486 [(61,.s 0 0x10a0010c00483003 0x400a0001c00408404 0x4200200100002f007 [(32,.dc 0x7594640805),(58,.c 0 0x404a0001c00428000 0x20a0000c00405400 0x4240200100000f007)]),(62,.s 0 0xa0211c00428085 0x44a0000c00401400 0x440200110408b085 [(60,.c 1 0x2800804428484 0x1000001800407000 0x220140002f084),(47,.c 0 0x44800001000a6000 0x80800800407400 0x4402800000089485),(14,.c 0 0x420211400404000 0x4000000404480400 0x40200100408c485)]),(36,.s 1 0x2001104002407 0x40000210000085480 0xa0201c00407087 [(58,.dc 0x88a1175d6b22c3b),(17,.c 0 0x810a0211c00421000 0x400a0000c04482402 0xc1002001004083087)]),(58,.s 1 0x100002840904401400 0x80000200c00408087 0x8084040000f407 [(53,.c 0 0x420000000425000 0x40020040004402402 0x4040200000400f087),(17,.dc 0x21d22c6f)]),(0,.ds 0x5 [(17,.c 1 0x840804403401 0x400020108004a0084 0x22240400023085)])]),(61,.s 1 0x2202000900005838 0x4000001180008610f 0x22a0001400403037 [(17,.ds 0x8e [(12,.ds 0x2174748b11006 [(19,.c 0 0x400a0001c0048090c 0x28a2000c00420000 0x200200100002181f)]),(4,.ds 0x85cb427c8b11c06 [(2,.c 0 0x41420011800480102 0x822000800420004 0x42402001000020117)])]),(15,.ds 0x7f [(13,.c 1 0x2200080040880b 0x42200010800400138 0x220200000000a033)])]),(26,.s 0 0x4810a0211c00421820 0xa2040c0040408d 0x4c1002001004001987 [(57,.s 0 0x812a0200c00401880 0x44480050c00404108 0x44602210004001183 [(2,.s 1 0x2000804400007 0x1420051800405000 0x600241000005007 [(8,.c 0 0x1620250000001000 0x202000804004100 0x1402041004401105)]),(36,.s 0 0xc5620210400000900 0x200201c00405088 0x44402011004005183 [(55,.dc 0x1f373dbc5a947498b410c3a)])]),(59,.ds 0x1db1183e0941f [(14,.s 0 0x80820241400400084 0x44020010400404012 0x44802051004000136 [(11,.c 0 0x800241000004800 0x2200004404000 0x44802051404000012)]),(62,.dc 0x1f6494d71743d09815)]),(62,.s 1 0x200180400488c 0x1000210800025039 0x10a0001400401895 [(70,.c 0 0x4000210400421030 0x2000c04404008 0x4002001004001095)]),(58,.ds 0x1d611825 [(11,.dc 0x2125b15646cb32307617c05),(67,.c 0 0x80400041400025000 0xc04420038 0x402041004005035)]),(4,.ds 0x25 [(8,.dc 0x2315552546cd711c2605405)])]),(59,.s 0 0x800a0a10d00401830 0x880041c0040c08c 0x4802a1100008b1b6 [(17,.s 0 0x800a0a10c00401810 0x44880040c00482102 0x44022a100000a3196 [(3,.c 0 0x820a51400021000 0x80022000400400088 0xc4802841000083092),(36,.dc 0x21e7d9ac5a94249c8a1740e)]),(66,.ds 0x2126b105 [(11,.dc 0x2687d1bc5d)])]),(42,.ds 0x55547 [(34,.ds 0x4508c19425 [(14,.c 0 0xc0400000400480982 0x200040400404030 0x41602000000088033)]),(12,.ds 0x19425 [(17,.c 0 0xc14a0010800480900 0x8204080042008c 0x404020100000a1197)]),(4,.dc 0x8e09405)]),(36,.ds 0x127 [(62,.s 1 0x200190000488d 0x4000210800027038 0x40a0001400403095 [(19,.ds 0x9f [(12,.c 0 0xa2200c0042088c 0x42a0000c00480030 0x20200100008183d)]),(57,.c 0 0x5620210500001800 0x282200c00406008 0x4482011000007085)]),(12,.ds 0x11419425 [(17,.ds 0x8c [(55,.c 0 0x404802110000a0100 0x82000000400080 0x40402001000081193)])]),(4,.ds 0x25 [(17,.ds 0x8e [(0,.c 0 0xc04a02110000a0100 0x800a200080040088c 0x40402001400082995)])])]),(4,.s 0 0xc54a0000500082902 0x82000c0042a08c 0x44402a100000ad196 [(0,.ds 0x7 [(17,.dc 0x51805)])]),(12,.ds 0x45065 [(17,.c 0 0xc54a0010c00480802 0x82000c0042018c 0x44402a100000a1087)])]
private def c9b_28 : Cert := .s 1 0x100000803004000507 0x2200340100021530 0x2220243800401037 [(67,.s 1 0x200008001804408405 0x940800425030 0x8000084300000d015 [(57,.s 0 0x80600001000005000 0x200000a04408000 0x400141a0400d005 [(47,.dc 0x17f46d0e1f477)]),(33,.c 0 0x80408002200028000 0x8842004004430 0x400801204428435)]),(51,.ds 0x6707e [(8,.ds 0x5fd021dc43 [(17,.c 0 0x408300200021100 0x102008800004400010 0x102400841204001115),(44,.c 0 0x400101100005100 0x800010040c004 0x2408801004009115),(33,.s 0 0x40000030000c100 0x102008800104004010 0x102400801204408015 [(42,.dc 0x19c5590f41cb31f476),(45,.dc 0x5b107)])]),(14,.ds 0x1dc2b [(33,.ds 0x2276696b5510f35c74 [(47,.dc 0x19f4387f09817)])]),(33,.ds 0x10f [(42,.c 0 0x40408040000020020 0x100008000304400010 0x100400040304028037),(45,.dc 0x5ad02)])]),(14,.s 1 0x240000843004004406 0x40034020000c120 0x40420003200408106 [(57,.ds 0x2227dc7e [(0,.ds 0x6 [(66,.c 0 0x40420200200008000 0x2220a40004004000 0x2600801204408005)])]),(4,.c 0 0x4420300200400102 0x24002004100040c004 0x246400801204008117),(0,.ds 0x6 [(66,.ds 0x217 [(33,.s 0 0x40420000200408000 0x2020840004404420 0x2400803204008425 [(45,.dc 0x16f)])])])]),(69,.s 0 0x4420300300021120 0x102020800904400010 0x106400803204001117 [(42,.dc 0x54d2f471072d07d),(15,.ds 0x7d [(37,.c 1 0x100020800800408007 0x4400300a00401120 0x4400002300009107)])]),(33,.s 0 0x40420001100428102 0x6220040204400430 0x42600003204008537 [(47,.s 1 0x800000408007 0x300420520 0x200002200008527 [(4,.c 0 0x4400000300020100 0x40000800000400010 0x44400800200008117)]),(45,.dc 0x1f65a92c495042cc7d0a80d)]),(15,.c 0 0x44620002100000102 0x2200a42800401430 0x46400b40000009537)]
private def c9b_29 : Cert := .ds 0x156 [(40,.ds 0x8494241005 [(67,.s 0 0x280808012004028400 0x80200002a00401030 0x200a08040204009435 [(14,.c 0 0x80208002204000430 0x208052000404000 0x800010204408435)]),(33,.ds 0x855cf54d2c438b62287d0a806 [(4,.c 0 0x140000010304400010 0x808040000424000 0x10000004030402c017)])]),(19,.ds 0x9e [(0,.ds 0x5 [(39,.s 0 0x640220040800480400 0x20008a00405030 0x600200040200009435 [(17,.c 0 0x1c0020000a00481010 0x20048800420400 0x180000008200021015),(67,.dc 0x87c2a)]),(33,.s 0 0x4020c0022000a0020 0x18002c042000000410 0x180220000200420035 [(14,.dc 0x21a2dc9e1f47315826),(15,.dc 0x868b72787d15826)]),(12,.s 0 0x1c002c002000081010 0x20c042800420020 0x180220040000029035 [(10,.dc 0x1af54d2e47cb723053)]),(66,.dc 0x2126bc56)]),(12,.c 0 0x180020002800481030 0x4082c008800408402 0x1c020404a000029016),(33,.ds 0x10f [(51,.c 0 0x2004a0032 0xc0000040000404000 0xc0008000200088016),(69,.c 0 0x180004002200080032 0x24042000404002 0x180020008200428014)])]),(0,.ds 0x5 [(39,.ds 0x2174fc56 [(69,.c 0 0x180020000a00421030 0x20048904404000 0x180000008304009015),(33,.c 0 0xc0220000204400430 0x20048100424000 0x20004030402c435)]),(33,.ds 0x8dd55438d6 [(37,.dc 0x2318ba1654d0f2dc7e14c2f),(66,.dc 0x2126bd9741056)]),(66,.ds 0x212 [(32,.dc 0x19741056),(53,.dc 0x2176b1532d08a1cc56)])]),(33,.ds 0x10f [(51,.dc 0x19c55d0e3588f1f477),(69,.dc 0x229899574b10e3588f1f42f)])]
private def c9b_30 : Cert := .s 0 0x81224a10100025030 0x20080c00080442c400 0x244a08a1a004009436 [(58,c9b_28),(61,.s 0 0x32001021000a5010 0x4080c01810002c502 0x4220401b000409117 [(53,.c 0 0x2220100200421430 0x4002000a000484102 0x42a00003200089517),(5,.ds 0x1de4b11b4382a [(60,.dc 0x855ef7999f650b31f40d)]),(35,.ds 0x7792d46cb31580d [(4,.dc 0x7740f)]),(33,.ds 0x10e [(37,.dc 0x4b08e)])]),(8,.s 0 0x2421a800421100 0x1020140b00484010 0x201a0c10a300081114 [(47,.c 0 0x800a1000a4104 0x200800900425010 0x1a0890a200009015),(26,.ds 0x35c07 [(60,.c 0 0x204300204024110 0x1004241800425000 0x120814b204001014),(36,.s 0 0x220310204024010 0x4008800425100 0xa04109204001115 [(51,.dc 0x19c59d0f35cb52287619843)])]),(36,.s 0 0x242101000a5100 0x101808108300024010 0x101024301200401015 [(57,.c 0 0x1200100b00085000 0x24218800004100 0x224211200401005),(35,.c 0 0x1010043001000a1010 0x4218800420100 0x100800019000001115)]),(15,.ds 0x7d [(57,.c 0 0x1220040900480004 0x24218800405100 0x20435020000d005),(0,.ds 0x22989d9e5949a10805 [(45,.c 0 0x100000200300084110 0x820a800405000 0x10000800a300009015)])]),(0,.ds 0x7 [(32,.c 0 0x20c212100001010 0xc00aa00400100 0x200350a00401015),(19,.ds 0x9a [(45,.c 0 0x2002002000a5110 0x10000820a800024000 0x10020000a200401015),(17,.c 0 0x2c1400000a0104 0x10002c00a800400000 0x10000014a200021015)])])]),(42,c9b_29),(19,.s 0 0xc4020302800420032 0x200228008800484400 0x2c4a08003000088417 [(50,.s 0 0xc40041002000a5002 0x204000800424430 0x284a00001200009436 [(0,.dc 0x22989805)]),(47,.s 0 0xc0000800000025003 0x200100a004a4430 0xa08908200089437 [(37,.ds 0x7d5df5892d2687f1582e03407 [(67,.dc 0x21c7757f4b10e23c7d1dc05)]),(62,.ds 0x22d7cd624ecb626867 [(35,.dc 0x8a5f77313f2cc661582e09805)])]),(33,.ds 0x10e [(37,.s 0 0x2002000ac021 0x100820200000424400 0x144020002200408007 [(67,.dc 0x87805)]),(66,.dc 0x849db7399b5bc9a23c771582e)]),(12,.ds 0x66 [(66,.dc 0x21576c06)])]),(36,.s 0 0xc5024218100024002 0xa0c300204024430 0x44200119204400037 [(68,.s 0 0x100000300a00025030 0x4080c018800004402 0x140004019200401017 [(57,.dc 0x1cc46c73)]),(35,.s 0 0x1204310100021430 0xc4004008800420002 0xc4a00219000001437 [(26,.ds 0xd7 [(67,.dc 0x21c65d473588a19c2a),(62,.dc 0x16c5994235867)])]),(12,.ds 0x66 [(66,.dc 0x85dcc6582e)])]),(44,.ds 0x162 [(53,.c 0 0x20102000425030 0x204a20008004400400 0x200a0000200400d417),(67,.dc 0x8a5dd5953f4bc7d15805),(0,.ds 0x5 [(39,.dc 0x7cd3b470b522856),(62,.dc 0x2297cd2c47cb522856)])]),(33,.ds 0x10f15807 [(51,.s 0 0x81000200304024013 0x4000a10000424020 0x8810204408037 [(66,.c 0 0x40000a10104024030 0x101008000300404000 0x141000800204408015)]),(69,.ds 0x229 [(68,.dc 0x8996a5093f4b10e2287d0a805)])]),(0,.ds 0x5 [(39,.ds 0x2174fc56 [(69,.dc 0x22989df75b0d61f467),(62,.dc 0x7cd3b47cb5)]),(62,.s 0 0x4024212100025000 0x208800904024430 0x4204802004401435 [(15,.c 0 0x224a12100005430 0x400c00280000c000 0x208a10800409435)]),(66,.ds 0x212 [(53,.dc 0x85dac2d08a1cc56),(32,.dc 0x19741056)])])]
private def c9b_31 : Cert := .s 0 0x454a4118d00480002 0x200aa8040c04406408 0x244e0c01b004003483 [(47,.s 0 0x4508010a900086002 0x20088800080040c088 0x244a0880a00000b4b2 [(17,.s 0 0x1480100a004a0080 0x4488800a800402400 0x4540090a200083013 [(3,.c 0 0x4440800a000022082 0x1008102200482018 0x45c00908200081013)]),(58,.ds 0x8a5d659d2c46d0f4106c0e807 [(51,.c 1 0x80020040101b 0x81000004080a8 0x8800030000f093)]),(33,.ds 0x22943c07 [(51,.c 0 0x808001004060a8 0x44088000100086012 0x4500080020048803b)]),(0,.ds 0x8a407 [(51,.dc 0x4106c0a805)])]),(17,.ds 0x8a [(60,.s 0 0x100604022492 0xc00ac0040200a 0x100c14b204001410 [(66,.c 0 0x100c043000021080 0x4000c00a804402008 0x41000049604003410),(62,.ds 0x1f7 [(51,.dc 0x67117)])]),(19,.ds 0x1dd4b89f [(33,.ds 0x10d [(4,.s 0 0x1000ac008000020080 0x82c041000400009 0x104880049200080013 [(66,.c 0 0xa00410004a0088 0x408ac008000400000 0x40004041200080019)]),(36,.ds 0x127 [(51,.dc 0x66c1f)])]),(4,.ds 0x26 [(50,.dc 0x8a6276fd9459d5546cb32783a),(39,.dc 0x55d3b)])]),(33,.s 0 0x1000a8002000422080 0x4440c05a00000240a 0x144ca4018204400003 [(4,.s 0 0x4442c018000020082 0x20082c041000402008 0x244c00059204002013 [(55,.c 0 0x480041000420080 0x4488c018000400000 0x44404051204000013)]),(36,.ds 0x8ba21779ac651262cc6e1580d [(55,.dc 0x8a5db759bc66d972d053)])]),(4,.ds 0x26 [(50,.dc 0x8a627775675551b2cc6c0e827),(39,.dc 0x85d6549cd51b4660e825),(58,.c 1 0x20000804100000300b 0x100000140004020098 0x1000a0101c04403013)])]),(5,.ds 0x2a [(60,.s 1 0x204008043004005080 0x44004148000008022 0x4000400bc0040d082 [(13,.c 0 0x1008143000002020 0x4400c00a000402002 0x45004049a00008082),(33,.c 0 0xc0030000040a0 0x500c042200400000 0x4100000920440c082)]),(32,.ds 0x8a5db43d07 [(51,.dc 0x7cd9c51d2645d0d408b71f82f),(15,.dc 0x1f37752c47d17435042dc7e)]),(33,.ds 0x4347d [(37,.ds 0x5092e [(58,.c 1 0x20000004020400c081 0x1000a0040000404020 0x1000a000220040a083)]),(36,.ds 0x127 [(51,.dc 0x19b4950f2d49e1d06c0e82f),(26,.dc 0x8a4d50fc0d)])]),(15,.dc 0x1fc6d0fc0d)]),(33,.ds 0x4347d [(37,.c 0 0x44480012100086082 0x1010a0042100406408 0x145c20010204488003),(36,.ds 0x127 [(51,.s 0 0x480001100006088 0x44088010100086012 0x4540001120048001b [(26,.c 0 0x44408010000000080 0x1088001000404008 0x45480011204400013)]),(57,.dc 0x1aa4950f2cc9f1d06c),(26,.dc 0x229795dd4950f0e827),(4,.s 0 0x8a0011000006081 0x4448400800040600a 0x145c04009300000093 [(19,.c 0 0x44024000200080012 0x1000a4008000404008 0x104880001200400093)])]),(4,.ds 0x26 [(58,.ds 0x6a956354b31fc741b03f0940d [(66,.dc 0x1bf6b19c55d071f8771bc3a)]),(50,.ds 0x1f7775973586e [(69,.c 0 0x4004040000086090 0x101084000100404008 0x10508004030408a013)]),(39,.dc 0x8a6277953f41c9e1b83a)])]),(4,.s 0 0x454a4118500080002 0x8a0001c00408089 0x44c0405900000f093 [(51,.ds 0x19c [(55,.c 0 0x40480011000481002 0x4088040000408080 0x408101004009093),(26,.c 1 0x8140004400019 0x1000011000405088 0x141400005093),(34,.c 0 0x1408140100085000 0x4400800040040001a 0x4440004140000d093)]),(68,.dc 0x8be121d86c03005),(26,.c 0 0x1ca0041400401080 0x440a4018c0040400a 0x45c04159004001013)]),(15,.ds 0x7e [(62,.ds 0x7cc1e [(14,.ds 0x75 [(0,.s 0 0x24012400404080 0x420c00a000084400 0x228110400488401 [(58,.c 1 0x28100000408001 0x200200000400400480 0x20020010240000c401)])])])])]
private def c9b_32 : Cert := .s 0 0x200aa8010c04480520 0x5810a0040f00404808 0x781a08002304003c13 [(50,.ds 0x229849952786e0b826 [(17,.c 0 0x408040400000a3500 0x181084000800420808 0x181880040204003c13),(59,.c 0 0xc008400010000e902 0x880040900407008 0x40804040204089032),(15,.dc 0x9a1f466)]),(58,.ds 0x7552f4346e16827 [(17,.s 1 0x200408040204020408 0xc000004200000311b 0x4a0002e00423013 [(11,.dc 0x8445b)]),(66,.s 1 0x100020042100007c18 0x40204008429 0x80002e0440f011 [(51,.ds 0x67874 [(4,.c 0 0x40480000500408800 0x88040404406008 0x4040800020400b011)]),(57,.dc 0x73874)]),(15,.ds 0x2291f466 [(0,.s 0 0x608042000007920 0x1802a8002900402018 0x1804a004070000d011 [(10,.dc 0x8861a6f1aa40857)])]),(0,.dc 0x8861a408450b407)]),(39,.s 0 0x40200040c00483530 0x8e0440c00b 0x5812a004030400bc33 [(17,.c 0 0x400a0008c004a0100 0x1810a0040e00401c08 0x181000008204023813)]),(17,.s 0 0x1c10a0012c00481900 0xa0040c0440241b 0x181000002204023813 [(51,.c 1 0x804000400301b 0x40000050200480908 0x600423813),(59,.c 0 0x808a0000e00401900 0xa0050c00420008 0x408000122040a3012)]),(66,.s 0 0x2a0010d00401c20 0x400a0042c04486018 0x41a0001220408b431 [(51,.s 0 0x40080010400483011 0x101080040700404808 0x10100800030400b811 [(5,.c 0 0x4008001010408e020 0x88000700406000 0x41000040604409001)])]),(15,.ds 0x7e [(57,.dc 0x1cd03806)])]
private def c9b_33 : Cert := .ds 0x4389e [(39,.s 0 0x40200a010004a0101 0x5812a0208100024808 0x5830a0801304400c31 [(62,.s 0 0xa01100426028 0x4050a000810000e800 0x4012a0801204488c18 [(0,.ds 0x6 [(3,.c 0 0x42202001000a2010 0x200a09000420008 0x400080120448a011)])]),(13,.s 0 0x2c1020001000402800 0x2200a08000400538 0x242200a0120000a433 [(17,.c 0 0x281020a01000020c00 0x4000020800042210a 0x242000809200002513)]),(1,.c 0 0x2010a0001100408c00 0x2280a08000424028 0x202200a012040a8432),(15,.c 0 0x42200a00000480530 0x1800a0008100404808 0x1832a0a00300008c31)]),(66,.s 0 0x410a0002104482810 0x88ca10000404408 0x42204a122040a6038 [(58,.s 1 0x100020000300408809 0x2200a00004420438 0x228080220400e431 [(51,.s 1 0x102008800204000011 0x8201000420828 0x2080001304406819 [(15,.c 0 0x4048000030000e000 0x88000100406828 0x2400a00200408839)]),(36,.dc 0x12643cb61502b)]),(36,.ds 0x1945b126354b7230740bc25 [(55,.dc 0x217731be65d422d89a0a805),(0,.ds 0x5 [(57,.dc 0x2177394649cb31bc1b)])]),(15,.s 0 0x4220ca12000080430 0x10ac002000404808 0x3aa0a00200408c31 [(32,.dc 0x85d47408b3),(13,.dc 0x217789cc6a99751cb31b05a)]),(0,.s 1 0x502020000304400819 0x40004a100004a0028 0x2084a12204026031 [(10,.c 0 0x140024a100004a4000 0x84202100026400 0x1020a0802304402001),(51,.c 0 0x40080010100486828 0x88a00100026000 0x2000a00204420839)])]),(4,.ds 0x8a6257b5975bd473548f1fc25 [(59,.s 0 0x800a421010002e800 0x2880800004406008 0x6804a102040a8012 [(8,.s 0 0xa0001100488100 0x8a4a10000424000 0x102004a1120402c110 [(13,.c 0 0x24210200028100 0x804001000422000 0x10280080120000a110)]),(36,.dc 0x6f9945b1454990f2306e)]),(51,.ds 0x22167005 [(55,.dc 0x1bf5a94249c8a),(14,.ds 0x77 [(15,.dc 0x1ef5fd464347d09c0d),(36,.dc 0x1e766d6c51927434b71d042)]),(36,.dc 0x21f79d6a50927435072285f)]),(0,.ds 0x5 [(68,.c 0 0x4042110000a8100 0x100004200200424008 0x10040000120040a011),(36,.dc 0x6fd945b14649d0d2306f)]),(36,.c 0 0x810a4201100026800 0x44042100004a410a 0x106480011204082112)]),(36,.s 0 0x2a042102040a4520 0x5810a4200100424808 0x583aa0001304002c03 [(51,.s 0 0x81080211100026820 0x2008000004406008 0x87488001304080902 [(0,.s 0 0x80211100426800 0x408000100086128 0x2480001204480929 [(67,.dc 0x871d667cb31d86f0a81e),(62,.dc 0x1f70a81e)])]),(58,.s 0 0x80080201100026820 0x202200000004406408 0x286680001304000d02 [(53,.dc 0x8a5aa2306e0bc06),(0,.s 1 0x2000000204400c01 0x400201000420128 0x2480001304006109 [(57,.c 0 0x84600200000000900 0x280201100406008 0x6480001304006001),(69,.ds 0x22a [(11,.c 0 0x400201000024800 0x6000200200424000 0x6400001204002001)])])]),(62,.s 0 0x10a0001100406808 0x4004210000026000 0x2842112044a0428 [(59,.c 1 0x820000304400808 0x80011000482028 0x884201204026000),(0,.ds 0x6f006 [(3,.c 0 0x4224210100020000 0x2002010004a2008 0x4004011204082001)])])]),(0,.ds 0x5 [(5,.ds 0x2e [(40,.c 0 0x202088012100006020 0x84080002100406000 0x286008000204008001),(62,.dc 0x8a5af65d6a410d51fc2a),(15,.ds 0x7d [(47,.dc 0x8a61f66d042d49a1f82a)])]),(40,.c 1 0x600008000204408409 0x200010000420908 0x28001230402e001),(17,.s 1 0x202008000204400409 0x4020002000482908 0x60042022040a2101 [(47,.c 0 0x44080022000a2000 0x80088002000002d08 0x84480800200480801),(58,.s 0 0x4408202000022100 0x1000a8002000402c08 0x1064a0000204400901 [(67,.dc 0x21a67d2f438b42386d)])]),(15,.ds 0x7d [(47,.ds 0x17f [(51,.dc 0x66d0d410b71081f)])])]),(15,.ds 0x7d [(47,.c 0 0x81280802100006820 0x448000220048610a 0x604e08800200088522),(5,.s 0 0x186080212300006020 0x18a8002100406000 0x187424000200408002 [(19,.dc 0x21d6b1975bd2e434b426877)])])]
private def c9b_34 : Cert := .s 0 0x200a28300c04422420 0x44424018c0040410a 0x6c5e8c019104002d02 [(19,.s 0 0x440a0300c004a0032 0x202aa8008c00404408 0x2c6a08001000081d12 [(50,.ds 0x8799446cb32688c1d055 [(55,.c 0 0x2801010004a0020 0x44a04000000020502 0x46084001000401113),(0,.s 0 0x400041000000a4d28 0x186004000800424010 0x186000001000001d39 [(57,.c 1 0x100000001800401809 0xc4000100800480108 0x84004001000005101)])]),(0,.ds 0x5 [(67,.dc 0x8792627c25),(11,.dc 0x2297316c4fd1b2d48c19c5a),(8,.dc 0x1ed4989f1d86610c25)])]),(61,.ds 0x2297b866 [(13,.s 0 0x203a28100800400c00 0x424018800420128 0x202e0c011000022423 [(66,.ds 0x2177759c4fcb30b826 [(17,.ds 0x8a [(60,.c 0 0x41004001000420000 0x200c008800020008 0x3000001800402418),(11,.c 0 0x404010800420800 0x40808009800402000 0x42404011000022011)])]),(4,.s 0 0x1424001000020902 0x280c008800420008 0x2c08109000002113 [(40,.dc 0x1422286c1780c)])]),(4,.ds 0x9806 [(51,.s 0 0x41080101500400902 0x488010400404008 0x4240001100000511b [(17,.dc 0x759bf519272dc8c)]),(59,.dc 0x76d021d81d)]),(0,.ds 0x6 [(10,.dc 0x1d453),(51,.ds 0x19b [(3,.dc 0x4081d),(14,.dc 0x1d45a)]),(57,.c 0 0x404a4118500400900 0x22a0000c00404008 0x42604019000001101)])]),(0,.ds 0x9806 [(10,.c 1 0x100000001104003401 0x404318000024400 0x4a4019c00427001),(51,.ds 0x19b [(14,.s 1 0x8001004404001 0x40400110000004920 0x40400211400400101 [(4,.s 0 0xc0400201000004900 0x8210400404000 0x40400111404400111 [(62,.c 1 0x8100004000811 0x8211000004000 0x101404404011)])]),(3,.ds 0x8719e5b117408b31b46509c05 [(58,.c 1 0x8200004401019 0x40400101100420008 0x40400201400003011)]),(12,.c 1 0x100008100104000811 0x80008211000021120 0x80080101404401111)]),(57,.s 0 0xc4624218500000900 0x280300c00404008 0x44484119000007101 [(26,.ds 0xd7 [(55,.dc 0x8496549cd519842),(14,.dc 0x85df765d6551d3f498d51d847)])]),(69,.ds 0x8a467 [(68,.c 0 0x404211400025120 0x100004208c00420008 0x100400109000007011)]),(12,.ds 0x66 [(26,.c 0 0x444a4218400020120 0x4800a0001c00401808 0x4c4404109004001911)])]),(4,.ds 0x21619c26 [(51,.ds 0x19b [(14,.c 1 0x4008210004004110 0x44400101000000902 0x40400211400404012),(3,.c 0 0x81000201500420008 0x4408210400021002 0x4440011100440301a)]),(59,.s 0 0x800301000027800 0x44004210c0042410a 0x1c48a4011500003112 [(26,.ds 0x869aa594d5 [(55,.dc 0x1bc5a88a)])]),(69,.c 0 0x810a4201500026800 0x4404218c0042110a 0x104480119004007112)]),(12,.ds 0x67 [(66,.s 0 0x4410a4201500000800 0xa2c200c04400408 0x401e88019104001c20 [(17,.c 0 0xa0210c04420008 0x40cac008c00400400 0x41404009004001808)])])]
private def c9b_35 : Cert := .s 0 0x122201a444030100 0x10e44040440075200 0x1854600f014805304 [(51,.s 0 0x10500011000825300 0x10088000410074004 0x580101614851215 [(54,.c 1 0x8140004040311 0x9100011010840104 0x8100141410830215),(60,.s 0 0x1000140400835210 0x108001410070004 0x100041214045314 [(63,.c 1 0x108041004044004 0x40200005310 0x100001600071214),(64,.ds 0x204 [(16,.dc 0x819c6675534990f35c7311c15),(34,.c 1 0x8040004045110 0x1000101010860100 0x1000041410805010)])]),(63,.s 1 0x88040404054004 0x50200005311 0x80000600071215 [(58,.c 0 0x8180000400030104 0x488041400015000 0x8500041204025015),(36,.dc 0x12645485)]),(42,.ds 0x157 [(34,.c 1 0x8040004805211 0x40010044100 0x410871211)])]),(35,.ds 0x1c746c05 [(59,.s 0 0x8100101810830004 0x10804040800011200 0x18106003014801304 [(4,.c 0 0x10004010804020110 0x10904041010821000 0x8102101814801014),(40,.ds 0x142 [(44,.ds 0x59927 [(28,.dc 0x20439c4e)])])]),(44,.ds 0x162 [(4,.s 0 0x10504018000021100 0x10000001850060004 0x504109054041015 [(60,.c 0 0x11004100804000010 0x10004001050041100 0x100009814021114)]),(40,.ds 0x14739c4d [(64,.c 0 0x10100011810001100 0x10200100840070004 0x300103014031005)])]),(4,.s 0 0x1000051050820005 0x10504008040061100 0x10504041814001015 [(49,.c 0 0x10102010800020104 0x411400041840841000 0x401502001004821015),(63,.ds 0x1fe [(42,.dc 0x719534fd1c3cc8e11c05)])]),(42,.ds 0x554ba [(63,.ds 0x7599654d2c474f33548f19817 [(0,.ds 0x22807 [(56,.dc 0x1c64fd2f4704e10805)])])])]),(55,.s 0 0x8180007010830000 0xc8405a040051100 0x8506119214801101 [(57,.s 0 0x10484010000800200 0x80049010041101 0x10604141214001201 [(49,.dc 0x73d8d54d262fc6610805),(63,.c 1 0x4008204040201 0x400059000041100 0x600041204001001)]),(9,.ds 0x4e [(28,.dc 0x1bf55d424ed3449ce723842),(63,.dc 0x1424d8d71944d)]),(4,.s 0 0x1050401c000021100 0x18880045050860000 0x8584109214801011 [(49,.dc 0x18f498be)]),(64,.s 0 0x10080010200031001 0x980045050850000 0x1010200f214801101 [(44,.c 0 0x10180007000031000 0x20008001a050050100 0x210900111054001001)])]),(33,.ds 0x10e [(37,.dc 0x819d67192f3ccd71d04e11c05),(39,.s 0 0x9320004050830004 0x200049040034300 0x8100045214004215 [(64,.dc 0x20473d263dcbe21c74)]),(4,.c 0 0x19124015010824004 0x10c04040040064100 0x8500005214840115),(0,.ds 0x5 [(38,.c 0 0x10404010000014300 0x8000044050850004 0x18404004214804205),(56,.dc 0x7f9c66b10d3cce6354be10816)])]),(44,.s 0 0x11664010440035200 0x20000f440070104 0x10444107004005215 [(59,.s 0 0x24110410030100 0x10924005400001200 0x10140017014011310 [(14,.ds 0x811161d017 [(53,.ds 0x7756639c841cc4e10826 [(37,.dc 0x76dc56bd624b8d61d04d11815),(64,.dc 0x81ddb71525394d61dc15)])]),(2,.s 0 0x64012004000110 0x924005010001000 0x140107014031014 [(64,.ds 0x204 [(53,.s 0 0x10820100004020000 0x10040002000030110 0x940103014010014 [(12,.dc 0x67)])])])]),(28,.ds 0x71ce7 [(37,.dc 0x811d759d2e454e53587413c15)]),(56,.dc 0x1c759d2d)]),(4,.ds 0x1943cc27 [(58,.c 0 0x460045440825000 0x8102000450020104 0x8542041014005015),(64,.ds 0x204 [(34,.ds 0x4d115 [(36,.c 0 0x11040001440825000 0x802008450060100 0x10042001014005111),(0,.c 1 0x200002048004041111 0x10000c410860100 0x100040450805011)]),(0,.c 1 0x200002049014040105 0x6001c000841110 0x40051050025015)]),(0,.ds 0x1474c805 [(56,.ds 0x7f9c66b13f398d52f84209416 [(49,.c 0 0x60050440805000 0x102000440040104 0x142040004005015)])])]),(0,.s 0 0x10664010440835200 0x830000d450070104 0x18546007014005205 [(42,.ds 0x156 [(50,.dc 0x54cf32fc42),(64,.ds 0x207 [(28,.c 0 0x1006000e004024000 0x10300010400024100 0x34005a414000005),(2,.s 0 0x10022018004824100 0x10300044040065000 0x30200e004011105 [(54,.ds 0x6d98d55d3b4d0f721c43 [(56,.dc 0x54c42)])])])])])]
private def c9b_36 : Cert := .s 0 0x1a00100540ab0001 0x224000a440075110 0x13d40007020a05211 [(51,.ds 0x1e267957 [(15,.ds 0x7d [(29,.c 0 0x3040140020805010 0x8000020000100 0xa04804040000d011),(63,.c 0 0x1448000100085200 0x8008000400048100 0xa44004040000d211),(0,.dc 0x819d66d99c454bd1f84e09405)]),(63,.s 1 0x408001020240300 0x3048040100285010 0x2440041420075110 [(0,.s 1 0x2008040120200011 0x448001000085300 0x2440041400235211 [(18,.c 0 0x48001100025200 0x8108000400040100 0xa140041400205211)])]),(0,.ds 0x5 [(58,.ds 0x7b5d749c25 [(56,.c 0 0x2040040100005100 0x508100100a04000 0x2540140400811011)]),(56,.ds 0x2067199c454ee2f4ad13825 [(16,.c 1 0x8100100a00201 0x2048040000285100 0x2040140400815201)])])]),(15,.ds 0x7e [(63,.ds 0x1fe [(59,.c 0 0x8000000520088100 0x2800046120000000 0xa04000640000d210),(42,.ds 0x155 [(38,.c 0 0x440044160085200 0x9000008160048100 0x944004040000d211)])]),(68,.s 0 0x10200004420880110 0x1084004e060045000 0x64010a40080d210 [(69,.c 0 0x10400144020084300 0x21000000c420048000 0x20040014240080d211),(0,.c 0 0x240006440805010 0x6001484600c0100 0x1044014202008d211)]),(23,.ds 0xba [(32,.c 0 0x10640006100008200 0x202a0004e000040100 0x212c40040400808211),(19,.c 0 0x10240006000088300 0x2a0004e040004000 0x12840008400808211),(42,.ds 0x157 [(37,.c 0 0x10440000020008300 0x10800040460044000 0x1c40002400848201)])]),(42,.ds 0x157 [(37,.c 0 0x10440000120005300 0x18000421600c0000 0x1144000240008d201)])]),(68,.ds 0 [(69,.s 0 0x1024008b1011 0x1040000d420070300 0x210400047020a01211 [(14,.c 0 0x10400145020084200 0x11000000e020050100 0x100400043400a14211)]),(63,.s 1 0x80000a020240211 0xc400490000c5100 0x640043440235011 [(38,.c 0 0x440040060095300 0x880000c060050000 0x8440044400205211)]),(42,.c 0 0x6400404400b4300 0x10a0000c460070000 0x10440046020805211)]),(63,.ds 0x1fe [(59,.c 0 0x100005420030300 0x88000405002b0000 0xa140007120085210),(42,.c 1 0x40100000a160041111 0x44004c0000c4300 0x1640042400035211),(21,.c 1 0x40100000a160240111 0x44000d0000c5300 0x1640003400235211)]),(42,.ds 0x156 [(23,.ds 0xba [(32,.c 0 0x240042100010210 0x1070000e000050100 0x10d40044400800211),(19,.c 0 0x24000a4000b4100 0x10b00044440030000 0x1014000e000804211)])])]
private def c9b_37 : Cert := .s 0 0x13064010200821010 0x10c0c0090202e0100 0x24401412200c1315 [(55,.ds 0x6f406 [(9,.dc 0x7fdbf59d252fc9a2586510805),(63,.c 0 0x4040510200e0100 0x888c008000220000 0xa480041220041011)]),(35,.ds 0x11e [(63,.s 0 0x40500200a0304 0x2804008820240010 0xb000041800220215 [(58,.dc 0x1d655d1c2286610c15),(12,.ds 0x7f9551944d [(60,.c 0 0x3004000820200010 0x4049020041300 0xa000041800221214)])]),(69,.ds 0 [(68,.ds 0x8b5674951b2f84e10806 [(39,.dc 0x8a626470ec2688f13405)]),(12,.ds 0x79d6251d253b0ae24c8a19443 [(2,.ds 0x795d559d4205c07 [(19,.dc 0x5893f46cab2688c1984705405)])])]),(12,.ds 0x65 [(2,.s 0 0x114041180000a1100 0x12000040800220011 0x2c04059000241115 [(29,.dc 0x1e65553b470ec2284309805)]),(44,.c 0 0x114040110200e0100 0x12804008800221000 0x2c00109020041311)])]),(69,.dc 0x226),(63,.ds 0x1fd [(9,.dc 0x2277fde76bd252689619442),(42,.dc 0x5590f)])]
private def c9b_38 : Cert := .s 0 0x30a0010300081011 0x104e4008100048300 0x212e4c000240009215 [(29,.s 0 0x1228150020800001 0x2248008200001110 0xa0c0140220009015 [(59,.dc 0x77db659557438ec19826),(69,.dc 0x227)]),(44,.ds 0x162 [(40,.c 0 0x12248010000001100 0x100a88000140040010 0x1120c0100100009215)]),(63,.s 0 0x208000240081311 0x9aa8040140040000 0x94e4018300009211 [(2,.s 0 0x40160c018140080100 0x402a48040240041010 0xa444018200009115 [(53,.dc 0x7b9d76d9aa5593b27c6611c26)]),(61,.c 0 0x40064c010040088300 0x409aa8008140040000 0xb4e4000300009211)]),(23,.ds 0xba [(19,.ds 0x1b627807 [(61,.c 0 0xe4008000088100 0x2a2c000240000010 0x22c0008200808215),(42,.ds 0x155 [(51,.dc 0x6f59c)])]),(42,.ds 0x155 [(51,.c 0 0x10448010200008100 0x101088040100040010 0x1114c0000300808215)])]),(42,.ds 0x155 [(51,.c 0 0x10448010200081100 0x101088040100040010 0x1114c0000300009215)])]
private def c9b_39 : Cert := .s 1 0x20004a000a50018400 0x8008104040820ca8 0x8240102a0081a828 [(4,.s 1 0x204000900050002011 0xc002000000028888 0x802a10480000a819 [(33,.s 0 0x40800400002a880 0xc008805010802008 0x8400801210828019 [(30,.ds 0x7d9ad5f50e3ccbd1fc07 [(3,.ds 0 [(0,.dc 0x5)])]),(53,.dc 0x6bd262281e)]),(23,.s 0 0x468004800802808 0x400a00400002a080 0x442800800028099 [(30,.dc 0x1f76b126470f32f47e1bc3a),(36,.dc 0x1f766d8d4991b2306f0f427)]),(36,.ds 0x127 [(49,.c 0 0x440001040020888 0x4020000840020010 0x462001800002019)])]),(53,.ds 0x6ac8e0f834 [(30,.s 0 0x8022102000802028 0x304000a0c1 0xc4021012000080e9 [(54,.c 1 0x8022000040008001 0x401010408000e0 0x804200300000a0c1)]),(54,.ds 0x2ec8f [(36,.c 1 0x8022000010002441 0x401010008004e0 0x8242001000032081),(0,.s 1 0xc022000010002001 0x40001000008280e0 0x820200200003a0c1 [(10,.dc 0x1ff6ad8f59ce62186d1483e)])]),(36,.c 1 0x208002001010002449 0x2001002008304a8 0x82200012000320c1),(0,.ds 0x6 [(17,.dc 0x2ec8f0d81c)])]),(36,.ds 0x58d270f82b [(6,.s 0 0x200100040832861 0x420a000a40030000 0x4442001200002049 [(28,.c 0 0x648100800002828 0x4208000200022040 0x440001a10020049)]),(0,.ds 0x6 [(35,.c 1 0x1810000c81 0x208002100800802020 0x208202001050032081),(54,.c 1 0x4008001050000481 0xc002100000802820 0x8202001010032081)])]),(6,.s 0 0x8106200802861 0x4208806040032000 0x640800a40038049 [(49,.c 1 0x2800040002041 0x40000800818868 0x24200480003a009),(28,.dc 0x730e723807)]),(47,.ds 0x17a [(49,.c 1 0x800840018489 0x4002000800802828 0x420200400003a081),(0,.ds 0x1f46c59d599353c8e714806 [(35,.dc 0x1f158d1c0f82b)])]),(0,.ds 0x6 [(35,.c 1 0x200000000850010481 0x8002100800828820 0x820200201003a081),(54,.dc 0x1fe6dd662f8871fc5a0fc2b)])]
private def c9b_40 : Cert := .s 1 0x4060808a10000250 0x4000019000028c28 0x248007a0000ae58 [(50,.ds 0x19758c5a [(10,.c 0 0x40104a0002a080 0x4004004000002400 0x5044001a10008081),(7,.s 0 0x4400400002a088 0x4200100200002030 0x1244101210008039 [(35,.c 0 0x2041000000220b0 0x4004000810000000 0x5a0010101000a031),(59,.dc 0x7d5db5893749d0d39c3f0a825)]),(0,.c 0 0x240104a00022070 0x4200005010002808 0x44001a10008859),(36,.dc 0x19239c5f)]),(64,.ds 0x1e6779b159806 [(35,.ds 0x206785d95fd6351c7e16827 [(36,.c 0 0x11000011810020820 0x14a00008800000400 0x1a00101010002c11),(0,.c 0 0x10200012800022030 0x14000108800008c00 0x20090201000ac11)]),(4,.ds 0 [(59,.s 0 0x10020815010020008 0x10800104200028800 0x400090121000a818 [(54,.dc 0x6d9af5fd6251ce71f85a)])])]),(7,.ds 0x3e [(4,.ds 0x59c7e09c07 [(36,.ds 0x4990f [(35,.c 0 0x11810020080 0x405800008800000000 0x401800101010002091),(3,.c 0 0x404028010000022010 0x401828108200000008 0x5800101210002091)]),(3,.c 0 0x4008004000022090 0x28818010002008 0x5820910210008011)]),(0,.s 0 0x420811e000022020 0x248006a0000a488 0x4040819a10008081 [(53,.c 1 0x4020008210000081 0x4000109000028428 0x20000320000a489)]),(44,.ds 0x163 [(40,.c 0 0x4200116010022020 0xa08007000002480 0x4040011810008088)])]),(0,.s 0 0x20811600002ac28 0x424800ea00002250 0x40901a10008e59 [(53,.c 1 0x4020008210000251 0x4000109000028428 0x20000320000a659)]),(44,.ds 0x163 [(40,.c 0 0x20010700002a828 0x4a08016010002400 0x4040011810008a58)])]
private def c9b_41 : Cert := .s 0 0x11028000200822ac0 0x200808801800042408 0x21480680b2000206c0 [(40,.s 0 0x100480130000220c0 0x8102800842c08 0x14040101200800ed8 [(59,.ds 0x1db [(35,.s 1 0x802100800800800 0x100000118000202c0 0x108001030008022c0 [(4,.c 0 0x10000011800800880 0x10802100800020000 0x4002101000022890)]),(49,.dc 0x18f2e88c1b44e)]),(49,.ds 0x6344e [(4,.dc 0x1f751cba2306d1682706c05),(0,.dc 0x7cd2747805)]),(0,.dc 0x1f3595274790e2f405)]),(4,.s 0 0x102a100a00020081 0x828009800840808 0x5002101200802819 [(50,.c 0 0x1044100200820880 0x4004000800060018 0x4840001200002091),(54,.s 0 0x102a100000822800 0x4808009000042081 0x842901000020091 [(64,.c 0 0x11060801000860800 0x14808008000020010 0x4042901000042011)]),(47,.s 0 0x10808008800022080 0x15002100a00040800 0x180a908200802811 [(3,.c 0 0x11000900000860008 0x14808008000022010 0x4002800200042099)]),(64,.s 0 0x1002a008000820800 0x11800100a00060009 0x580a108200002011 [(36,.ds 0x127 [(33,.dc 0x8bdf6789dd67d3b4950e09805),(44,.c 0 0x15000100000020810 0x10028008800060008 0x4828001800002011)])])]),(54,.ds 0x76db725c53 [(0,.s 0 0x1006c003000800ac0 0x400c80a000060000 0x100429010000222c1 [(10,.dc 0x1ac5892d49cbf22857)]),(44,.c 0 0x102c802000022800 0x40480810a000042400 0x4108449010000206c0)]),(44,.ds 0x162 [(53,.c 0 0x402010a000022000 0x820000000040408 0x1480000b0000422c1),(0,.c 0 0x8103000022c08 0x1400800a8000422c0 0x10004801800000ec9)]),(0,.ds 0x8a407 [(10,.c 0 0x10024000a00860080 0x1400600a000022400 0x400280ba00042081)])]
private def c9b_42 : Cert := .s 0 0x502e00e800800800 0xa28104840042430 0x1420610a20000a6f1 [(58,c9b_39),(16,.ds 0x7fd9b5893721053 [(3,.s 0 0x902a114000802000 0x1002800d0000002c9 0x1c0021012000122c1 [(50,.dc 0x1df651624d836),(59,.ds 0x1de [(63,.c 0 0x20814000012080 0x8800001000002008 0xc020811200010208),(49,.c 0 0x20810000812008 0x4802000000002000 0x140028050000102c8),(47,.c 0 0x904000812008 0x4800004000002000 0x140008002000102c8)]),(47,.c 0 0x1008904000812008 0xc00a00c000002000 0x180028002000102c9)]),(40,.ds 0x14649c2a [(49,.dc 0x7ddb663d3449486),(54,.dc 0x7f5f76d9474d12521c6c1383e)]),(47,.ds 0x81dfd6dd7d47d0f1b84f0fc2a [(60,.ds 0xdc2d [(38,.c 1 0x2140408082000006c0 0xc00210c000802000 0x180421002000122c0)]),(38,.ds 0x4d0851b037 [(63,.c 1 0x404800008200000e01 0x404080c000010080 0x840800200012001)])]),(54,.ds 0x6d525 [(0,.ds 0xa807 [(38,.c 1 0xc006008000002041 0x40400010c000800e80 0x408000100000812e41)])]),(36,.ds 0x125 [(33,.c 1 0x41402c0082000002c1 0x204800009000802c20 0x2108000012000126c1)])]),(28,c9b_40),(63,.s 1 0x4024809000048a80 0x404a00018240060420 0x400a0800724000ae80 [(35,.ds 0x1cd49d1e [(11,.s 0 0x200002800002810 0x420481a000062000 0x8004811800028011 [(59,.c 0 0x804001000028800 0x8004810800020000 0xc80081300000a010),(30,.dc 0x7d97d4fd2e470f31fc6e)]),(4,.s 0 0x900000100000a081 0x4004818000062000 0x9004811800028011 [(59,.dc 0x1ff7d5de6511b2286d),(30,.ds 0xf7 [(50,.dc 0x1f7470f31b405)])]),(0,.c 0 0x40028000282a0 0x420481a040040400 0x820081184000a681)]),(4,.s 0 0x802c005000028888 0x482c008000042001 0x884081100000a819 [(60,.ds 0x795b765d7e4fd0d1fc6c [(30,.ds 0x1f5789343cc3f [(50,.dc 0x1e64c87e0e81f)])]),(30,.ds 0x6a90f3d07f1b85f0fc06 [(50,.c 0 0x44004000002888 0x4000004240002010 0xc044001200008019),(3,.dc 0x509343dc7e1b005)]),(33,.ds 0x6b53443c6c [(50,.c 0 0x4004000000022890 0x8004005000060008 0xc80000520000a011)])]),(3,.s 0 0x1a2801620000a081 0x420c00e000062200 0x8804801200028289 [(30,.dc 0xf61fc07)]),(54,.ds 0x1b6 [(11,.c 1 0x8800801040040801 0x84401c040068000 0x824c81b00000a001),(0,.ds 0x8c9ff735b16bd7f51cf214806 [(50,.c 0 0x2400040000620a0 0x4204000040002400 0xc044001000048081)])]),(0,.ds 0x6 [(11,.c 0 0x20c812040020800 0xc00c00f000042000 0x820081524002a001)])]),(17,c9b_41),(40,.s 0 0x10248106a0080aae0 0x600a08007040042408 0x614840011a400086d0 [(49,.s 0 0x14000014800802030 0x108000058400006c1 0x400200100000aad9 [(57,.c 0 0x240010000802800 0x4202000800042008 0x140420110000082c1),(54,.ds 0x81df56d9461fc6c16836 [(18,.c 0 0x1004000500080aae0 0x4000014000042410 0x100420110000086d1)]),(18,.c 0 0x4002004000802820 0x14800042418 0x140020110000086d1)]),(0,.ds 0x46c06 [(54,.dc 0x2316dcf325c53)])]),(3,.s 1 0x100248090000480c9 0x5000108200840218 0x1420800720000a2d1 [(49,.s 1 0x4002000000042018 0x100200050008482c9 0x1420000104000a2d1 [(47,.s 0 0x5202004000802000 0x10a0000404004a008 0x14002800000008059 [(9,.dc 0x1df5fcf725c7d1341b),(7,.c 0 0x404200004040002090 0x400a00800040840008 0x580280000080a011)])]),(30,.s 0 0x1020905040800000 0x1002000c2000082c9 0x1400080324000a2d1 [(50,.c 0 0x410400080a008 0x4000005040002080 0x10040012400080d9)])]),(54,.ds 0x6d525 [(47,.s 0 0x1004810600080aaa0 0x500800e000042051 0x11a408000400086d1 [(49,.ds 0x63c36 [(4,.dc 0x815f7789db5f8f31f43d09805)])]),(0,.s 0 0x410268001040808ac0 0x404208108040042430 0x1004610300000a6f1 [(38,.ds 0x132 [(11,.dc 0x7dd9763d624fd343cc6c0d425)])])]),(36,.ds 0x125 [(33,.dc 0x7ddcc6a9974fd0e1b0560b826)]),(47,.dc 0x7ddce63d7e5893f4bc560b826)]
private def c9b_43 : Cert := .s 1 0x26900304080400 0x11040011000805480 0x100c2101b04095080 [(39,.s 1 0x10040808204005480 0x9000109100884005 0x180e0001a00811085 [(38,.ds 0x137 [(0,.ds 0x6 [(54,.c 0 0x10040004100090080 0x1400080c004000400 0x8040900004810485)])])]),(63,.s 1 0x4000805004000484 0x5444010100085000 0x464015800015084 [(33,.ds 0x1e16f5334390521806 [(2,.s 0 0x1024000300014001 0x4404010000084400 0xd400015200090005 [(47,.dc 0x7fdf6789d65fd34268851dc05),(26,.c 1 0x204014401 0x9020015000004004 0x8004005200010005)]),(36,.dc 0x7fdf178dd16fd9550d2741c74)]),(0,.ds 0x6 [(38,.dc 0x4d486)])]),(38,.s 1 0x4404810004005400 0x1002104300084080 0x5486110300091000 [(2,.ds 0x7d1d1654bb2187505806 [(40,.s 0 0x10000014100805000 0x2100304004401 0x14002104204011005 [(54,.c 1 0x2100104010405 0x4000010000800400 0x4000104000010005)]),(12,.c 1 0x2000104010405 0x1004900000081400 0x10004804000011005)]),(23,.ds 0xbb [(0,.ds 0xfc07 [(19,.c 0 0x100c0004000094080 0x4082000200010400 0x14046800200804081),(32,.c 1 0x2000300010481 0x44810000800400 0x10044804200010081)]),(7,.s 0 0x82004304090080 0x44c4000000014000 0x446810304884400 [(60,.dc 0x1e76d99463cd52e8861d03e)])]),(0,.s 1 0x4000800204010481 0x4404110100085000 0x10404014200015081 [(49,.c 1 0x10002000104001481 0x40814000084400 0x100c0810000015081)])]),(2,.s 1 0x4000801000800405 0x5002110304080000 0x22101b04810005 [(50,.c 0 0x1044000900095000 0x4000100a04010400 0x44101204805405),(14,.ds 0x34877 [(33,.dc 0x2077c474)]),(12,.dc 0x6397f59927408d219c57)]),(0,.ds 0x6 [(32,.s 1 0x4000801000001481 0x4002110300800000 0x2101b00011081 [(50,.c 0 0x40100b00810000 0x4004000100000400 0x4044001a00011081)]),(19,.c 0 0x100e0101800094080 0x40a2000a00010400 0x14046801200805081)])]
private def c9b_44 : Cert := .s 0 0x100400058008112e0 0x4c0c018800010000 0x144461193000012c0 [(63,.s 0 0x4404018900011000 0x808005800010284 0xc40481d0000012ac [(54,.s 0 0x800c004100000020 0x400c009000000285 0x80408150000102a5 [(58,.dc 0x7fdd66d97f4d1260f42f05405),(59,.c 1 0x4804001000000284 0x4040814000010020 0x840811100010084)]),(33,.ds 0x1454ed0e [(50,.c 0 0x4004004200010020 0x8004000100000008 0xc800001300010085),(0,.ds 0x7 [(38,.dc 0x7fd7f51d342144e0f41b05405)])]),(0,.ds 0x7 [(38,.c 0 0x4404004100001200 0x800081c000000008 0xc404810000011285)])]),(3,.ds 0x6c06 [(51,.c 0 0x4400110100010000 0x8801000810008 0x144008112008012c9),(59,.c 0 0x4910100810008 0x4802000200010000 0x140068152008012c8),(47,.c 1 0x2100008082000012c9 0x210c100800008 0x100021003000112c1)]),(47,.ds 0x17e4ec4f [(7,.s 1 0x20400a108300000000 0x480080c000801081 0x802900b00811001 [(5,.c 1 0x80a008300001081 0x200848908000800020 0x200040800a00011081)]),(64,.s 0 0x10040104b00010000 0x1400a00c000000004 0x84a808a00811005 [(5,.s 1 0x4800808100801001 0x20400a108000000024 0x20080a800800811005 [(33,.c 0 0x14000000300000000 0x10808808000800020 0x4000800200810025)])]),(2,.ds 0x17 [(58,.ds 0x46d0f4108505405 [(49,.dc 0x8619c33)]),(0,.dc 0x1f36718f59d0f41c8505405)]),(0,.ds 0x6 [(54,.c 1 0xa008100000241 0x48908000810020 0x40804000010241)])]),(2,.ds 0x4ed0e4186705405 [(54,.s 1 0x400e108000010005 0x400001d000800060 0x105100010045 [(59,.ds 0x207779022f885 [(50,.c 0 0x44100100800020 0x800005100000040 0x4044005000010044)])]),(64,.c 0 0x14000014800010024 0x1080a10cb00000000 0x4002101300811005),(36,.ds 0 [(33,.c 0 0x40c018100000020 0x400c000200010040 0x4c00019200810025)])]),(0,.ds 0x6 [(54,.c 1 0x4002108100010001 0x400001d0008002e0 0xc1050000102c1)])]
private def c9b_45 : Cert := .s 0 0x90a801580088080c 0x1446c00c800005200 0x184c4001200815a8d [(10,c9b_43),(32,c9b_44),(59,.s 0 0xe4010800014888 0x40a2100a04090020 0x846911204885028 [(9,.s 0 0x80a2110804890020 0x8c0801800014008 0xc042901204085228 [(38,.dc 0x51d32)]),(2,.ds 0x5f93219815 [(63,.dc 0x7f5df2682a),(64,.dc 0x2047d5db6a9424d1262e885),(6,.ds 0x36 [(50,.c 0 0x804005000805020 0x4044000a04084040 0x840101a04891044)])]),(63,.ds 0x7fd37 [(33,.ds 0x5f90d [(36,.dc 0x1fe7dddb65d47498d52742d)])]),(64,.ds 0x815f776d7e589352e82a [(26,.ds 0x8198d595474990d35467 [(38,.c 1 0x4002010000005808 0x800104204804008 0x4880110204011000)])]),(6,.s 0 0x40a2100a00890820 0xe4010800014048 0x4846811200085008 [(38,.ds 0x132 [(44,.dc 0x7d5db6557f5153635836),(26,.c 1 0x4006010000005808 0x40004204804048 0x40c4010204011040),(11,.dc 0x1db6d595515371d437)]),(26,.s 0 0x4024010800811820 0x8e0001800014040 0x40c6111204005040 [(3,.c 0 0x820110204810000 0x4006000000010008 0x4806101204001040)])]),(38,.ds 0x132 [(11,.c 0 0x104004890800 0x4802000200010000 0x4046814204085000)])]),(49,.s 0 0x44a0014000890020 0x100a0001800015249 0x14402011000081ac5 [(60,.c 1 0x400280000400000c 0x140400050008052e0 0x100420018000152cc),(54,.ds 0x7cdd76d9373585a0d805 [(40,.dc 0x819424d1263548717c4e0f817),(47,.ds 0x17e [(19,.dc 0x811f763d3427c8613433)])]),(47,.ds 0x17f [(9,.dc 0x2744e),(64,.c 0 0x10000804800885020 0x14082000800004808 0x8280000081180d)]),(26,.ds 0x3543f [(11,.dc 0x13716805),(2,.dc 0x819f3509374991c35c7619805)])]),(6,.ds 0x1e55fd650dc2a [(50,.c 0 0x44004a04884020 0x408410000001480c 0x10c0101a0409184d),(58,.s 0 0xa0100a04810861 0x40e0800800014008 0x440805204005049 [(51,.ds 0x6d59f1d417 [(3,.c 0 0x408101000801000 0x4008000200010008 0x4400801204011041),(47,.c 0 0xc0900000805860 0x4488000200004000 0x4440800200011045)]),(2,.ds 0x6d5371d417 [(47,.dc 0x759b659532214741983705405)])]),(26,.ds 0xd7 [(14,.ds 0x4dc74 [(53,.c 0 0x20100204810020 0x4020008000014040 0x4000009204000005),(51,.c 0 0x1008100204800820 0x4008010000014040 0x4000011204010025)]),(12,.dc 0x799bd1981d05407)])]),(47,.ds 0x5f562 [(7,.ds 0x3f [(33,.c 0 0x4480004000084080 0x8088808000804028 0xd400800200890029),(58,.dc 0x7f5d66f1b667d372e8841d82a),(5,.dc 0x7982a)]),(33,.s 0 0x10000804000094021 0x1808800800080480c 0xc480800200810a0d [(60,.dc 0x1e65fd0e0bc15)]),(5,.ds 0x2a [(60,.c 0 0x1040900800815000 0x18008008800010020 0x1c040800000005224)])]),(44,.ds 0x162 [(40,.c 0 0x100480158000052a0 0x408800480001080c 0x100c0101004015a8d),(5,.c 1 0x204008009004000285 0x14444108000085020 0x10464001800015285),(26,.s 0 0x114e4100000014808 0x40a0009000010285 0x1044c00580400428d [(12,.ds 0x66 [(3,.c 0 0x1042c005000001280 0x402c008004000008 0x11400105004011209)])])]),(5,.ds 0x2a [(60,.s 1 0x204048008a04010000 0x40000090008002a4 0x10044001a00014284 [(12,.dc 0x20765d264748519c4e0f816)]),(26,.ds 0x1b565127474d52e8860f806 [(55,.c 1 0x204008008204010081 0x4400019000801220 0x10404001200811281),(63,.ds 0x7f5b7 [(33,.ds 0x10e [(2,.c 1 0x40802c009000004005 0x18204004020 0x8000001204010005)])])])]),(26,.s 0 0x114e4010800015200 0xc08000980081080c 0x1844c005004805a0c [(7,.s 0 0x90a0005000810081 0x44a4010800015008 0xd40c019004801001 [(54,.dc 0x6d59b),(33,.ds 0x4ed0d [(51,.c 1 0x8000204004089 0x9000011000804008 0x8080001200810081)])]),(33,.ds 0x43405 [(51,.c 1 0x10008000204004201 0x908001100080480c 0x18080001200810a0d),(38,.ds 0x1fd75d9751d0e2e87716806 [(2,.c 0 0x15404010200800000 0x1800400c004004000 0xc400004204010005)])]),(0,.s 0 0xa801480081080c 0x1446800d800005200 0x184c0001004015a0d [(50,.dc 0x6f1b665932210761985f07c17)])])]
private def c9b_46 : Cert := .s 0 0x11028104b000a82c0 0x4c2c01c800000400 0x14484019210028acc [(57,.ds 0x7311b1cc06 [(53,.ds 0x1f56a9674ed2643cd727c1b [(58,.dc 0x1f36d925438d61dc3d07c05),(54,.dc 0x1f373db66b1620f405)]),(47,.s 1 0x10000800a1000c2c9 0x108010890008480c 0x10280008200008ac5 [(54,.c 0 0x11640100100088200 0x4200008010000884 0x10440800010008ac5)]),(54,.s 0 0x1200110100080840 0x14644008000008200 0x114440110100882c5 [(26,.ds 0x788d6 [(40,.dc 0x1665085d0dc06)])]),(26,.ds 0xd6 [(9,.c 0 0x5080010810000000 0x280108a04004008 0x4200101214000201),(7,.dc 0x795660e81b),(64,.c 0 0x11200110a04004000 0x14080008800004808 0x28010121400080d)])]),(5,.s 1 0x1086c808a000082c0 0x4808018010080024 0x140c0000b1000c2c4 [(26,.s 0 0x280118100000a4 0x1446c008800004200 0x10c44101214004285 [(55,.s 1 0x888009014000000 0x108080182000002e1 0x100840012100002c1 [(44,.ds 0x163 [(40,.c 0 0x80110004000020 0x4888000010000000 0x140001010140002c1)])]),(60,.c 0 0x100c100204000020 0x1404c008800004240 0x10040101a140042e4),(6,.ds 0x16251c35 [(59,.c 0 0x824110204000020 0x4064000800004040 0x840101a14004044)])]),(0,.s 1 0x4024809010000085 0x4040018a00088260 0xc0001b1000c2c5 [(51,.s 0 0x4480110100084020 0x100c800030000c240 0x144400112100882c5 [(47,.c 1 0x8800010008285 0x10048100200080060 0x100c000030000c2c5)]),(44,.c 1 0x2080181000c2c5 0x4004118800084060 0x404084019100008285)]),(36,.s 0 0x4044a4110100080020 0x4108e8008900004240 0x144440118100042c4 [(60,.dc 0x7959443c740fc16),(33,.dc 0x8c6046fdaf65142439071d04e)]),(44,.ds 0x163 [(40,.c 0 0x100c001010000c2e0 0x400888100900004000 0x4148401000100082c4)])]),(14,.s 0 0x1142c014000084200 0x482810c204008400 0x10c0410121400ce84 [(6,.ds 0x1f64f8730cc07 [(47,.dc 0x5f5624fd0e2785a05c05)]),(47,.s 1 0x80080801000c085 0x5000108200004a10 0x4808004200008295 [(10,.c 0 0x1140010420008c000 0x14000808000004400 0x1400900210008485),(19,.c 0 0x1000010400000ca84 0x14808008200084010 0x4000900210088a15)]),(4,.ds 0x9c07 [(59,.c 0 0x10024104204084010 0x14804010010004000 0x4000111214088894),(15,.s 0 0x41102410420000c800 0x1000c008010004085 0x405000110210088895 [(58,.c 0 0x428104200008880 0x4028004000004010 0x4400100210008015)])]),(0,.ds 0x5 [(11,.c 0 0x10404005000084800 0x1400c018010004000 0x4400115214088001)])]),(47,.ds 0x81df35f93b43c8f1fc5613c26 [(59,.ds 0x1de0fc37 [(54,.dc 0x811f776db639c8c1f44d0f436),(4,.c 1 0x408080001000880c 0x40001043000a0090 0x10080100b0008881c)]),(7,.s 0 0x4004c0004900028088 0x404080108300080410 0x440900a10088419 [(60,.c 1 0x1000900210000418 0x4000c000028488 0x1048108a00008010),(51,.ds 0x67107 [(55,.dc 0x1f766d664388e)])]),(54,.ds 0x1b6 [(10,.dc 0x811d65fd3e2307e15c05),(0,.ds 0x5 [(11,.dc 0x17d2785a)])]),(0,.ds 0x6 [(10,.c 0 0x14400104b000a0000 0x1008000c800008404 0x4480808210088005)])]),(54,.s 0 0x1142c104100028a00 0x406800c004080050 0x104440010140a82d5 [(10,.dc 0x811b66a9675193e23057),(59,.ds 0x2047dddb6d99451d3523036 [(53,.dc 0x81df549cd62788a1fc4f0fc26),(26,.dc 0x39cd613426)]),(40,.c 0 0x10040104104020850 0x14008014010020000 0x40400110140082d5)]),(4,.ds 0x4ec27 [(58,.c 1 0x8100a14000011 0x800580002888c 0xa010130400881d),(50,.s 0 0x1004005110020884 0x804100a04028009 0x4800105214088095 [(55,.dc 0x1be4c83a)]),(26,.s 0 0x808104a04020081 0x408800981000080c 0x18a011121400081d [(64,.c 1 0x4028108204000011 0x408001901002080c 0x10080105a1400081d)]),(0,.dc 0x9f22806)]),(26,.s 1 0x140000082040006c1 0x408001901002080c 0x100a8005a10000acd [(50,.dc 0x1f1799de655664cd1c0ec34),(44,.ds 0x163 [(40,.c 0 0x8801481002080c 0x4808104804000400 0x10880101014000ecd)])]),(0,.ds 0x6 [(17,.ds 0x8a [(19,.s 0 0x2c1088000a0000 0x40a800181000080c 0x10084009210020acd [(10,.c 0 0xa0100a000a0400 0x140a4008800000000 0x10004101210080485)])])])]
private def c9b_47 : Cert := .s 0 0x10028004a00801ac1 0x422810c800080430 0x102c01012000856f9 [(30,.s 1 0x100448002400012c0 0x808010104088082c 0x180e0005a00801acc [(4,.ds 0x2056a826 [(7,.s 0 0x24804040801080 0xc080009040008008 0x80e4801a00889018 [(44,.ds 0x167 [(36,.c 0 0xe4108800080008 0x40a0001840000080 0x44009040001099),(0,.ds 0x6 [(53,.dc 0x7d9ac594f327805)])]),(0,.ds 0x6 [(53,.dc 0x1b66a90e2f49f1f8650f805)])]),(15,.ds 0x805f46c5674f1333d4be1fc06 [(35,.c 0 0x18000100800088804 0x14004008840000000 0xc004908000809815),(33,.c 0 0x100a400c00000880c 0x14004000240080010 0xc08080820088881d)]),(39,.dc 0x2017d1b16b53c3c806),(0,.ds 0x6 [(54,.dc 0x805fe7ddb1498bb27c5b09c16)])]),(15,.ds 0x7e [(12,.ds 0x2017e5f44f0f21fc06 [(50,.c 0 0x4004004040081020 0x8080100840000848 0xc08410000000988d)]),(39,.dc 0x7d1b96c5674f1333c806),(0,.ds 0x6 [(54,.c 1 0x4000800040008285 0xc000104000880860 0x80240040000882c5)])]),(39,.dc 0x7d1b96c53c3c806),(0,.ds 0x6 [(54,.c 1 0x4000801040000285 0xc000104000880860 0x80240050000802c5)])]),(59,.s 1 0x82480180000c08c 0x40100a00085278 0x108400052000292d4 [(11,.c 0 0x180041040000ac800 0x14804801000825000 0x8840901a00809850),(55,.ds 0x81df6771274387f1984e0fc26 [(23,.c 0 0x100800050000282c0 0x884800000800020 0x14004801200888270)]),(63,.s 0 0x8240050000880a4 0x4024000a00005218 0xc800801200029294 [(54,.c 0 0x440040000a0230 0xc024800000020000 0x8860801000008294)]),(23,.s 0 0x108000050000ac0a4 0x14040000a00024250 0x864801a008082d4 [(3,.c 0 0x100240050000282c0 0x824800000800008 0x14800801200888250)])]),(50,.ds 0x6508c1f474 [(35,.c 0 0x204100000821c30 0xc0040008000a0040 0x82000018000894d5),(38,.s 1 0xc080100000800c0c 0x40000042000810c1 0x80841002008050cd [(4,.c 0 0x44004200085010 0xc084100000804808 0x80c010020080989d),(15,.ds 0x7e [(23,.dc 0x6fd0e2fc3e0d81f05c06)])]),(2,.dc 0x7f5b605405),(63,.ds 0x1fd [(54,.dc 0x6d805)])]),(17,.ds 0x8a [(11,.c 0 0x10040100a008a0810 0x14008008000021000 0xc040801a00081051),(2,.ds 0x1fd6d8bd05405 [(47,.ds 0x5f90f [(64,.c 0 0x10040100a000a0000 0x14008008000000404 0x4040808a00881015)])]),(63,.s 0 0x4000e00008000a0088 0x4040a0008200001610 0x8040801a00081619 [(51,.dc 0x7dd9b)]),(23,.s 0 0x28800800880011 0x40e8009800000008 0x100c08012008202d9 [(10,.dc 0x1bc6d97f438bf2788a15c05)]),(47,.ds 0x17d [(55,.c 0 0x100801002000a0280 0x4088008000000400 0x140008082000212d1)])]),(2,.ds 0x1fd6d90f1f47605405 [(47,.ds 0x17e [(64,.ds 0x204 [(51,.dc 0x1f766d620a826)])])]),(63,.ds 0x1fd6d90f1f4761742a [(47,.ds 0x17e0e82f [(9,.c 0 0x2c8004800088028 0xc208808000004000 0x80c0800a0000d209),(0,.ds 0 [(54,.c 0 0x24000c0000088a0 0x4208004000080410 0xc040808000088091),(14,.c 0 0x208004000080cb0 0xc20880c000004000 0x800080020008c431)])]),(0,.ds 0 [(54,.dc 0x16805),(14,.dc 0x7e1d45a)])]),(47,.s 0 0x208904000881430 0x1400800c2000082c1 0x102c0800a0080d6f9 [(11,.c 0 0x248104a00880810 0x420880c000005000 0x10040800a0008d051)]),(15,.ds 0x7d [(14,.dc 0x10d1d805)])]
private def c9b_48 : Cert := .s 0 0x1046c000820020280 0xc0a810880084080c 0x194c4100220801a5d [(10,.s 1 0x4000809004040485 0x5440108a20840000 0x10444001a20020085 [(53,.s 1 0x10040008204041480 0x8000109000860005 0x18060001200801085 [(29,.c 0 0x60108000021080 0x4020000220000400 0xc040009220801085)]),(12,.dc 0x1f77853f470ed22c67)]),(59,.s 1 0x4020800a00001250 0x80801008008208cc 0x1c084100220801a1c [(54,.s 0 0x14004100020820000 0x10804001000020a84 0x4040801024000ad4 [(63,.c 0 0x64800004020090 0x4824000020000200 0xc040801024000a14),(53,.c 0 0x10060000024800050 0x14800001020000080 0x8401010040202d4)]),(26,.s 0 0x10824001000021080 0x1c08410000082080c 0x8880101a048018dc [(9,.c 0 0x8a0100a04020000 0xc0a0000800000008 0x8800101204801208)]),(36,.ds 0x127 [(44,.ds 0x163 [(7,.c 0 0x804101020021080 0x4004000820000008 0x48a0001000001090)])])]),(47,.ds 0x5f50e [(60,.s 0 0x15000100a20801210 0x1000800882004008c 0xc0088002000212d4 [(54,.dc 0x1ff7cdb66757f23c3d0d815)])]),(26,.ds 0x35466 [(60,.s 0 0x11044100200821250 0x1400c008000060084 0x8048008a040012dc [(36,.ds 0x1b74ed2643c670f83709c16 [(51,.ds 0x7f99d13c1e [(7,.c 0 0x1008001000821080 0xc008100000040008 0x9040101204801018)])])]),(36,.ds 0x126 [(50,.c 0 0x44000a040208d0 0xc08410000006000c 0x80c0101a0480105d)])]),(36,.ds 0x126 [(50,.c 0 0x1044100200821850 0xc084000800060008 0x80c0001a000010dd)])]
private def c9b_49 : Cert := .s 0 0x10444100160804220 0x5800008340045001 0x19ce4000a20009241 [(51,.ds 0x6f19f5f5254387f1943f05c05 [(26,.c 1 0xc008001004040005 0x140401002008412e0 0x180c00012000052c5),(60,.s 1 0x140400002200482c0 0x4000901000845020 0x1004880120000d0c0 [(2,.c 0 0x1048900000805040 0x14008000220040020 0x1804080122000d064)]),(63,.ds 0 [(12,.ds 0x66 [(29,.dc 0x7dd9b5f8ef1f43a0b815)])])]),(26,.s 0 0x114e4000800805200 0x4880009800044085 0x10c441012040012a5 [(30,.s 0 0xa01018408000a4 0x144e4008800001200 0x104440012440012c5 [(60,.s 0 0x11004100040801020 0x4000009040000284 0x10044001a040012e4 [(63,.ds 0x7f5b76512643cf619c3e0b416 [(35,.dc 0x65d1c)])]),(63,.ds 0x1fd [(33,.ds 0x10f [(50,.dc 0x7dd25438f33583a0b815)])])]),(63,.ds 0x1fd [(33,.ds 0x10e [(50,.c 0 0x4000204004020 0xd084000000044000 0x9880001204000085)])]),(6,.ds 0x6d5620d42e [(53,.c 0 0x460100000805020 0x4020008204040040 0xc40001204005045)])]),(47,.ds 0x7957f4790e [(7,.ds 0x3e [(58,.dc 0x7ddd76f17d3cc7e1cc05),(29,.c 0 0x40900820804020 0xd080008820008000 0x98c080020000d081)]),(2,.ds 0x15 [(60,.s 0 0x1000900060801020 0x10040000a6000c040 0x14040808a00849064 [(63,.dc 0x1fd7cd3b3bc931f474)]),(6,.dc 0x77437)])]),(7,.ds 0x3f [(60,.c 0 0x100a608080a0 0xd000009060040000 0x9044001a0000d080),(36,.ds 0x126 [(50,.dc 0x7dddb6f1974951e438f30f805)])]),(2,.ds 0x49415 [(53,.s 0 0x10420000260801020 0x4040009060044040 0x1844010120000d065 [(59,.c 0 0x10060100000805060 0x4820000220000000 0x1c04000122000d044)]),(35,.c 0 0x14404108820801020 0x19800000960040040 0xd404009100009045),(6,.dc 0x77437)]),(36,.ds 0x126 [(50,.dc 0x7dde576dbc65d254790e3cc05)])]
private def c9b_50 : Cert := .s 1 0xc000908004048405 0x15464008000845000 0x1844410016000d005 [(51,.ds 0x805d16697f49c37 [(33,.s 0 0x15400000220844000 0x10008000104004050 0xc400001324048055 [(47,.ds 0x17f [(32,.dc 0x2067cd9c408bd24c7e)])]),(4,.dc 0x16349827)]),(35,.s 0 0x15404108820801000 0x10800800864040450 0xc404809004009455 [(57,.ds 0x73d9446d022fc9619c33 [(26,.c 0 0x11604100000801000 0xc200008804040040 0x18404001804001045)]),(32,.ds 0x102 [(23,.dc 0x7cddd4ecbe)])]),(6,.s 0 0x401024100324008001 0x404044809020045040 0x200a4090124400d045 [(58,.s 0 0x460101100805000 0x4020000304008041 0x20064000124400d045 [(47,.dc 0x17f4387e1d067)]),(23,.ds 0xba [(32,.dc 0x229731b665d252fc7d0d805)])]),(33,.ds 0x4990f3bc75 [(50,.dc 0x648d715c27),(4,.s 0 0x1020800144804010 0x4c00008360044000 0xc400801224008015 [(64,.dc 0x8be047cddd5fd0e418f7)])]),(4,.s 0 0x11064800120005010 0x14804108024048001 0x884090100480d015 [(58,.dc 0x75d6549cf4358bf1f47419c05),(30,.dc 0x595273dcd52e87d05c05)]),(36,.c 0 0x11464000160005000 0x4a00108064040400 0x18e44101004805405)]
private def c9b_51 : Cert := .s 1 0x4000808204005618 0x460008920044808 0x404648000a60041210 [(59,.s 1 0x80080180400c088 0x4020000b00005a18 0x4804001220009290 [(54,.c 0 0x824001120008880 0xc004800024000000 0x8840801004008290)]),(50,.s 1 0x4044000804048008 0x4200000200041c90 0x240000b4400d418 [(0,.ds 0x7 [(10,.c 1 0x4000001000041481 0x4040000b04048000 0x44001a0400d081),(57,.s 0 0x4204000000001880 0x8280001900044008 0xc08400130400d001 [(54,.dc 0x1fd7cdb665d264083e)]),(36,.c 0 0x40000b44004890 0xc080001140044008 0x80c4001a04001019)]),(36,.ds 0x126 [(35,.c 0 0x9000001900000880 0x4004000840041000 0xd204001104001410),(26,.ds 0xd7 [(12,.c 0 0x9280001040000880 0x4204000040041008 0xd084001004001410)])])]),(15,.s 1 0x4000808200048681 0xd0a0008900044808 0x408288000a4000c289 [(29,.s 0 0x68000a20000880 0x4228808800001410 0x82c0800220009418 [(14,.dc 0x7dde57397e43cef1cc5609805),(60,.ds 0x1e2 [(7,.s 1 0x4040008820008008 0x4200008200001490 0x248000a00009418 [(47,.ds 0x17f [(33,.dc 0x10e)])])]),(0,.ds 0x6 [(54,.dc 0x5)])]),(12,.s 0 0x4092a8000940008808 0x404208008040040281 0x8080800800009699 [(58,.c 1 0x20800100001c19 0x8080000800008488 0x8288800840009011)]),(4,.s 0 0x401028000340008881 0x40c088008840044008 0x80c0800a0000c099 [(58,.ds 0x1d66d805 [(7,.s 0 0x4e0000900004088 0x80a8000140008001 0xc440000a0000c019 [(47,.dc 0x7f5f75f50f1f87409c05)])])])]),(36,.ds 0x127 [(35,.s 0 0x400400000160001a80 0x4000008964040010 0x409400001804001211 [(10,.dc 0x7fdf64f89619453),(57,.dc 0x1e273d26471023543f)]),(7,.s 1 0x4440009124044008 0x4000008200041490 0x400648001240005418 [(53,.ds 0x1cf6a8ed [(26,.ds 0xd7 [(12,.dc 0x1fe7c5d1735af3485207006),(0,.ds 0x73407 [(10,.dc 0x56)])]),(0,.ds 0x7 [(10,.c 0 0x460008000005080 0x4020000220040400 0xc440009220045001),(57,.c 0 0x660001020000008 0xc200008000044000 0x8440001220005089)])]),(0,.ds 0x7 [(10,.dc 0x1053b452)])]),(0,.ds 0x1f4408ea2507707c06 [(10,.dc 0x40ced)])]),(0,.ds 0x7d1023a8941dc3b07c06 [(10,.dc 0x1053b43e),(53,.ds 0 [(7,.ds 0x3e [(4,.ds 0x1ff7c5d16bc750ec1c [(54,.c 0 0x440008060040080 0xc020000060000000 0x8460008004040011)])])]),(47,.s 0 0x8288000840004888 0x4648008260040200 0x84c0800a20005219 [(32,.ds 0x102 [(7,.ds 0x3f [(58,.c 1 0x8000800900000009 0x40000a00001098 0x8248800200001011)])])])]),(7,.ds 0x3b [(32,.c 1 0x4200008300041410 0xc000808000040088 0x8208800a00001418),(53,.ds 0x759af3b89619c27 [(54,.c 0 0x440008060040080 0xc020000060000000 0x8660008004040410)])])]
private def c9b_52 : Cert := .ds 0x3d [(4,.s 0 0x1800101160008081 0x40c0008860044008 0x8e000180080d099 [(51,.c 0 0x4c0101120844008 0x408800010000c080 0x1448001220049099),(58,.c 0 0x4e0100900808008 0x40a0001140004080 0x440001a4000d099),(50,.ds 0x194 [(30,.dc 0x10d3d8ba1fc05),(33,.dc 0x10d414ba)]),(33,.dc 0x49d0e)]),(23,.ds 0x2e87d [(32,.s 1 0x4000009100840408 0x4440008a00048080 0x44c001a00808408 [(0,.s 0 0xc000100800408 0x444c008a00040000 0x440001a00808489 [(57,.dc 0x73196)])]),(36,.ds 0x125 [(33,.s 0 0x12a8001040804008 0x460c008060040000 0xc84001220004089 [(10,.dc 0x1bc1d056)])])]),(44,.ds 0x58925 [(53,.s 1 0x4020108000048408 0x4440009000045080 0x44010106000d408 [(0,.s 0 0x20100060000408 0x4440008060045000 0x44010100000d489 [(57,.dc 0x730ee)])]),(15,.ds 0x7d [(12,.s 0 0x1288100940008008 0x460c008060040000 0xc84000820009089 [(10,.dc 0x1bc47056)])])]),(36,.ds 0x125 [(33,.s 0 0x10a0001100004081 0x4484008120044008 0x400e04001260000489 [(51,.dc 0x1f7795d666cee2583a07805)])]),(15,.ds 0x7d [(12,.s 0 0x10a0000900008081 0x44a4008820040008 0x400e0c000020009489 [(30,.dc 0x1f7795d66593e3cc3a07805)])])]
private def c9b_53 : Cert := .s 0 0x1820a0100e00811830 0x101a000cc000342c8 0x3921000452000a12d0 [(47,.s 0 0x101001042000a82a0 0x1008000e800a2484c 0x18080a200a18a9f [(67,.dc 0x871664c88e21065),(12,.dc 0x819364b08e2107f1943506c0c)]),(50,.s 0 0x20040440000a5031 0x180084000800234808 0x1821800410000198d1 [(2,.ds 0x5950f2b88d2147319c330540c [(56,.c 0 0x80104100000890002 0x80000040800214046 0x2104040200a01015),(36,.c 0 0x1820001002000b1030 0x4000800a34040 0x182004001200a01017),(23,.c 0 0x4004a008a4070 0x182004040000024000 0x182000000a00098057)]),(23,.s 0 0x1040042000a80e2 0x18200400080001401a 0x1821800012008388d0 [(42,.s 0 0x4044000090033 0x104000a0002c0ca 0x1001800402008388d1 [(67,.dc 0x871c66595347c8e2107e09405)]),(0,.ds 0x899be43cbe2307d1783d0d405 [(56,.c 0 0x801040000000808c0 0x84000800804008 0x2180000200890051)])]),(33,.s 0 0x180084004000090822 0x200404000020401b 0x1821800402002388d1 [(36,.s 0 0x800840010000a4820 0x202004000000224088 0x282080001200010893 [(6,.c 0 0x40010000a0062 0x18008400000001480a 0x182080001200290841)])]),(44,.ds 0x162 [(38,.ds 0x135 [(1,.dc 0x7b5674c87e1d4650f8360940c),(15,.dc 0x89a1e59d321fc7319405)]),(1,.ds 0xe [(61,.c 0 0x8010100009880a 0x104000800034042 0x2184001000029838)])]),(1,.ds 0x1d80c [(17,.c 0 0x8404100002088a 0x4000800280042 0x102080041000081858)])]),(2,.s 0 0x280000047000890022 0x82000002a00214053 0x2021000492002a8015 [(53,.s 0 0x2020140000290030 0x1012000820003c040 0x12100043200228077 [(12,.dc 0x2ac66),(23,.ds 0xbd [(1,.ds 0x22d6b9554b0be0a80c [(61,.c 0 0x20002200890032 0x200000a000034042 0x21000092000ac034)])])]),(44,.c 0 0x101001058000a4060 0x19200000a800205010 0x182100007000099057),(12,.s 0 0x10000007800081023 0x192000040800210010 0x18210000b000039017 [(6,.c 0 0x1000048000b8060 0x182000048800211000 0x18210000b000029047)]),(64,.s 0 0x10000007800884020 0x10000040a00214013 0x10000f200838017 [(68,.c 0 0x10000004a000b4030 0x11000004a000a24000 0x10000000ba00818017)])]),(37,.ds 0x12e43c7f [(21,.c 0 0x101801020000a42e0 0x1800a0002800205808 0x190120000600021ac3),(1,.c 0 0x1020a0102c00801820 0xa0040c0008400a 0x1121000022000a92c2),(0,.ds 0x88406 [(67,.c 0 0x80100002000881020 0x80000142800024208 0x100140600829261)])]),(15,.ds 0x1fc07 [(38,.s 0 0x180080108400080802 0x1200004440000508a 0x19208000c200009ac1 [(4,.c 0 0x90000004600088082 0x10008010840080480a 0x192080140200809891),(23,.dc 0x2057b9bf4c8bf17c3d)]),(1,.c 0 0x10000100e000882c2 0x1000a000840080480a 0x1120a0040a00809af0)]),(21,.ds 0x2212ac0e [(14,.c 0 0x101001050000842e0 0x180020008000204800 0x190120005600010ad3),(0,.ds 0x6 [(67,.c 0 0x100105c000b0020 0x80000008c00210008 0x80100005200081251)])]),(1,.ds 0x8840e [(61,.c 0 0x1a0105c00880860 0x20a0008c00034008 0x21000052000b1252)]),(0,.ds 0x88406 [(67,.s 0 0x800001008000b0070 0x8010000d000815208 0x100005e00881251 [(42,.c 0 0x8010000c0000b0020 0x80000040c00814008 0x100008e00821271)])])]
private def c9b_54 : Cert := .s 0 0x50400c0208310a2 0x1010a000092001401a 0x1015a4008304a09031 [(13,.ds 0x7957f4b09321c6c [(36,.dc 0x1e76b19459d2543cae1b40d),(42,.ds 0x153 [(35,.dc 0x8be21554ba238851f83f0a825)]),(44,.ds 0x165 [(21,.dc 0xab25c25)])]),(34,.ds 0x1534bd14 [(29,.ds 0x8b621799674b926454bf0bc06 [(56,.c 0 0x1100100020804000 0x4a000205088 0x10000a420001093),(39,.dc 0x5593b)]),(36,.ds 0x79567494d72b865 [(18,.dc 0x589262f4ad24c761983e0a825)]),(18,.ds 0x93 [(14,.dc 0x8be21795664b4d72f4961fc25),(44,.dc 0x589360f82a)]),(44,.ds 0x165 [(21,.dc 0x1674b115410ab214740940d)])]),(47,.s 0 0x108010230083c080 0x580006920244028 0x5008042200790b3 [(39,.ds 0x13b [(35,.dc 0x1e77193e41cec2102a)])]),(37,.ds 0x6f1664b10e410ee2fc931d067 [(42,.ds 0x54c0d [(35,.dc 0x4bd1c41cec2f866)]),(1,.dc 0xab2580d)]),(36,.s 0 0x1003008250a1 0x1010a0000900234018 0x1014a0001220051093 [(26,.c 0 0x14a4108000830020 0xa0001800055088 0x4040092040250b3),(50,.c 0 0x101080100300034090 0x84000900a44028 0x101004101200a11033),(39,.c 0 0x101000100320030032 0xa0008820a1400a 0x1010a0101b00a01091)]),(42,.ds 0x1534700d [(18,.dc 0x24c74)]),(18,.ds 0x93 [(14,.dc 0x651624d8ba2ac961d03e0a80d),(44,.dc 0x194589360f82a)]),(44,.ds 0x165 [(21,.ds 0xab [(14,.dc 0x651664ecee214740940d)])])]
private def c9b_55 : Cert := .s 0 0x10004107020821020 0x191024000920004050 0x181020007100819017 [(26,.s 0 0x91524000000031020 0xa04034053 0x10504007204801037 [(39,.ds 0x13e [(44,.ds 0x167 [(1,.c 0 0x1020100004010032 0x10000005800015042 0x1010010d004021074),(64,.c 0 0x1120104800030004 0x20008804014030 0x10100005004021035)]),(42,.c 0 0x9112000c000821020 0x10000044800034044 0x100048204811037),(64,.dc 0x4ed3647cba03405)]),(18,.s 0 0x91024000a04024050 0x10104044000865020 0x100007a04801077 [(44,.c 0 0x10104105000060024 0x91024000800005040 0x81120007004041017)]),(44,.dc 0x204651674d9262142f03405),(42,.c 0 0x91524004000825020 0x10004040a04024050 0x500006a04811077)]),(47,.s 0 0x91000804920005050 0x1050010ca20060020 0x50090020003d077 [(37,.ds 0x872075892c46d042e8ab [(29,.c 0 0x81100100220028002 0x800820005062 0x100902200a29025),(18,.ds 0 [(21,.dc 0x1022b40c)])]),(23,.ds 0xba [(32,.c 0 0x10000c100840024 0x10400000b00008040 0x10500808a00058017),(67,.c 0 0x8010000c000838024 0x80400000a20054000 0x500808220068055)]),(21,.ds 0xab [(18,.c 0 0x91100104100060004 0x10000004a00224060 0x100900200241037)])]),(61,.ds 0x1ef789aa5950f4088d0bc0c [(56,.ds 0x1c54f89521c07 [(58,.dc 0x7592c)]),(58,.ds 0x7592c [(0,.ds 0 [(17,.dc 0x6b1624b5254708a)])]),(18,.ds 0x97 [(4,.c 0 0x2024004200825010 0x1004100900064000 0x3000101300009017),(0,.dc 0x8c)]),(39,.s 0 0x2000100220811033 0x1020000920014042 0x3020008300029015 [(38,.dc 0x59d32),(36,.ds 0x127 [(53,.dc 0x4ed252f48a0dc05)])]),(0,.ds 0 [(17,.dc 0x7b9af5892d4951f438bd22826)])]),(58,.s 0 0x280020140100220024 0x80020000b0001c043 0x200500045200a19007 [(4,.ds 0x27 [(15,.c 0 0x420104a00801000 0x180020044900004010 0x180400000300009017)]),(37,.c 0 0x80520100300828020 0x280020040900204044 0x200500042200229007)]),(56,.s 0 0x81024042100200007 0x4102a20054042 0x100148220a51005 [(64,.c 0 0x11120008900804004 0x10000140a00254000 0x10010a200851017),(4,.dc 0x719574f90d2f8ab1d02503405)]),(21,.s 0 0x9102400c100220020 0x10000104a20074040 0x410b220250027 [(4,.s 0 0x191004100320021010 0x1002400c820240000 0x181020005a00201017 [(14,.dc 0x21f6a9664c9272b4971cc0f)]),(68,.dc 0x89d944c8ec228650a816),(12,.ds 0x2ac66 [(6,.s 0 0x81020007920001003 0x400c820200060 0x410b000231027 [(18,.dc 0x11b2548c)])])]),(42,.ds 0x19654d3e4c91c [(18,.ds 0x24c74 [(6,.ds 0x37 [(67,.dc 0x8799447d0f2e88c),(33,.dc 0x1ae4b10f)]),(33,.dc 0x6a9944bd0e2e88c0b826)]),(6,.ds 0x37 [(67,.dc 0x1945551b43c871fc33),(33,.dc 0x19443416)]),(33,.dc 0x19443416)]),(39,.ds 0x4ed1c [(33,.c 0 0x181020004120810030 0x10000008220034040 0x191020001300028057),(6,.dc 0x13e4d12546d0221c2e)]),(18,.ds 0x24c74 [(33,.c 0 0x181024006100804030 0x10004002200064040 0x191020001300028057),(6,.dc 0x6b92f494ba23036)]),(33,.c 0 0x111024004120020070 0x9000400022001c002 0x181020003300818057)]
private def c9b_56 : Cert := .s 0 0x105a0105c00810a20 0x1810a0040f00014008 0x191504805300001203 [(61,.ds 0x1ed4ec37 [(13,.ds 0x1e271d374346e13c2d03806 [(50,.dc 0x79dc66513646c850d82a03005),(58,.c 0 0x520100200810822 0x200000480001000a 0x2500105200002061)]),(50,.dc 0x6fd9446d0d214660d80c),(1,.c 0 0x3000100700010822 0xa0008c0001404a 0x25a0005a00801260)]),(26,.s 0 0x10504105400801222 0x810a4000c0001480a 0x915a0005204011a41 [(39,.s 0 0x811a0008c00811820 0x10080045c00014248 0x1010000d204801263 [(44,.c 0 0x101a0105c00011a60 0x810a0008c00014008 0x91100005004001243)]),(42,.c 0 0x911a0004c00010a40 0x484040c00815028 0x10504004204801263)]),(13,.ds 0x2ac6d [(50,.dc 0x1b836),(47,.c 0 0x81500104000802820 0x1000000ca00202248 0x10500900a00810263),(6,.ds 0x35 [(1,.c 0 0x201000141000812802 0x2000c80021004a 0x200520045a00002060),(39,.dc 0x2264f93449487)]),(39,.ds 0x13b [(42,.dc 0x811af4f934434871b84d)])]),(21,.ds 0x4ecab [(14,.ds 0x75 [(0,.ds 0x871170dc07 [(68,.dc 0x450ad1cc05)]),(1,.c 0 0x100024900400010822 0x1404008600204002 0x111520805200210240),(6,.c 0 0x81024801400004040 0x50400c400200020 0x100500905200014860)]),(6,.ds 0x36 [(58,.c 0 0x1801a0100300001860 0x804a0005900200008 0x100500805600011043)])]),(39,.ds 0x4ec36 [(42,.ds 0x155 [(1,.c 0 0x1010a0000f00810820 0xa0048c0001400a 0x11110000c300001242)])]),(6,.ds 0x36 [(58,.s 0 0x800a0941100004808 0x800a0000f00010043 0x50084560081502b [(68,.c 0 0x400105400810022 0x200000040c0001400a 0x200400045200001041)])])]
private def c9b_57 : Cert := .s 0 0x462080a063 0x1810a000092004280a 0x1914a400070000da41 [(47,.s 0 0x804100807033 0x10400008b20046208 0x91480800a20009a13 [(6,.s 0 0x804120803023 0x80080008920046840 0x81480908200049803 [(3,.c 0 0x140010432080a000 0x8000000812004200a 0x81400900200009043)]),(44,.dc 0x58937)]),(61,.s 0 0x404100120806a22 0x2000000b00047019 0x34a4000220009253 [(34,.s 0 0x3000104120840820 0x8120005258 0x2000004400049273 [(58,.dc 0x1ef759371f8740cc2a0941e)]),(38,.c 0 0x140410402080aa02 0x8000c120046048 0x248400030000d253),(39,.c 0 0x10a010012080a860 0x2000008920006008 0x30a0008200009253)]),(42,.ds 0x153 [(35,.s 0 0x91000000920003851 0x10000048820840020 0x40400800080b273 [(68,.dc 0x89c2a)]),(4,.ds 0x204651554ec6d0940e [(58,.dc 0x759141cc05)]),(39,.ds 0x5593b4550d1f4731984e0d405 [(64,.dc 0x114)])]),(44,.ds 0x16216827 [(38,.ds 0x4ed34 [(1,.dc 0xdc0e)]),(39,.c 0 0x1810a0100120002832 0x8c2000e00a 0x1910a0000d00009251)]),(4,.c 0 0x114a0004920806800 0x180080008300047018 0x190404004e20009013),(39,.c 0 0x1810a0004120802822 0x8c2000e00a 0x1910a0000f00009a41)]
private def c9b_58 : Cert := .s 1 0x200000800a04005253 0x20144800844868 0x4140600061a3b [(32,.c 0 0x10104100700000242 0x4004c00a4002a 0x12100844200a01271),(61,.s 0 0x10a4100400806840 0x124004c00060028 0x2180004200027071 [(9,.c 0 0x11a0100400822020 0x2080004c00046008 0x2100104200061223),(1,.dc 0x719bf6a9674d88e1dc6f0b40c)]),(13,.s 0 0x81020000a00002a52 0x484000084200b 0x10104804a00820271 [(68,.c 0 0x10004104000820062 0x20000404080004200a 0x210000044200222251),(44,.c 0 0x91124004000020a42 0x480080024002a 0x10100904000062271),(21,.c 0 0x91120004200022a40 0x4004800242028 0x10104800200220273)]),(64,.ds 0x2052b075 [(34,.c 0 0x11100104000825820 0x210000040400264008 0x200100004404201033),(56,.dc 0x78dbf)]),(21,.s 0 0x4100600220233 0x104004c0004104a 0x1811a0004200201a51 [(14,.ds 0x1161d04f [(47,.c 0 0x81100004000004a40 0x100200244020 0x100904200040273),(1,.c 0 0x104104400040822 0x101024000400004042 0x101120004200240210)]),(47,.c 0 0x80180104000020a60 0x81080000a00240008 0x1100804200221253)]),(56,.c 0 0x11a4100c00801a00 0x800a0040e0004400a 0x80104800204041253)]
private def c9b_59 : Cert := .s 0 0x9132000420002aac0 0x20010c000a02438 0x121009402108386f1 [(65,.ds 0x20c [(38,.c 0 0x104010c00080a880 0x22000844010012008 0x2040848210218299),(36,.c 0 0x22040100a00032030 0x21020008010a02808 0x3060001a10810a91),(35,.s 0 0x21000100000802a11 0x22000840810202020 0x21009480108282b1 [(16,.dc 0x7b5c65f5625553f2e8850f805)]),(54,.c 1 0x1020848010210011 0x100108000a28aa0 0x2110004000003a291)]),(30,.ds 0xf5 [(35,.s 0 0x900010100000a863 0x40840a02212 0x8b000009800a082d1 [(64,.c 1 0x809040208003 0x1000148000a02830 0x4180000a033),(56,.c 1 0x840840200251 0x830001088008008c0 0x82000048000202293),(47,.c 1 0x808040202013 0x108800a08ae0 0x8000000080000a2d3)]),(36,.s 0 0x81020000240000a13 0x8000108040202028 0x180401012000022f3 [(61,.ds 0x1ee2e84d [(1,.ds 0x6d80d [(6,.c 0 0x40101000802862 0x102000800000200a 0x3060001240000040)])]),(23,.c 0 0x10040000240800ae0 0x81020008040000018 0x910600012000022d3)]),(63,.ds 0x1ff71d3703006 [(4,.s 0 0x89120004040002800 0x824020800b 0xa14084420000a013 [(7,.c 1 0x84024020001b 0x1060048000208088 0x4000c20000a093)]),(54,.ds 0x1b6 [(0,.dc 0x1ee5f9563d07d1bc4d0f405)])]),(54,.ds 0x1b6 [(56,.c 1 0x948040202011 0x1120008000a00ac0 0x801001400000022d3),(1,.ds 0xc [(38,.dc 0x1ef589534fcf32e8af0940d)]),(0,.c 1 0x848040202011 0x40108000a08ae0 0x6004400000a2d1)]),(0,.c 1 0x848040202019 0x100108200a08ae8 0x12004420000a2d1),(1,.ds 0xc [(38,.dc 0x1ef589573dcba0940d)])]),(63,.s 0 0x83260008000030880 0x20004020023061b 0xa14000d200002293 [(5,.c 0 0x81060000a00018282 0x2000848000210022 0xa040841a0000a2a1),(15,.ds 0x4d11d1f46c [(47,.c 1 0x400000808000000e1b 0x80040008a00008088 0x240804a0000a013)]),(35,.ds 0x7bdcf5fd574ed1e15c4e [(0,.dc 0x1c64708e0e805),(1,.ds 0xc [(17,.c 0 0x9000001000022802 0x8800202282 0xb000841800000e90)])]),(47,.s 1 0x400000808000210e1b 0x81040008200200088 0x240804200012093 [(17,.c 0 0x81040008000002880 0x8000800000222408 0x8040808200020293)])]),(35,.ds 0x1cf4780c [(17,.s 1 0x400000008800020ec0 0x1000941810800041 0x849010022083 [(4,.c 0 0x91000101810800880 0x12000848800220000 0x82000841010022093),(21,.c 0 0x91000000800020ac0 0x108000222400 0x100009018100026c3)]),(56,.ds 0x1c7 [(10,.c 0 0x1100108800802000 0x92000040800200480 0x92100808010012083),(4,.c 0 0x491100100010800880 0x490000008800202002 0x2100848010002093)]),(36,.c 0 0x81200100000802c32 0x2000008810212002 0x122001018108106f1)]),(36,.s 0 0x81220100000812c30 0x900600082002102c8 0x102401012100026f3 [(61,.ds 0x1ef6a88c [(9,.c 0 0x2240100200032020 0x1220008010802008 0x3060001210810203),(6,.c 0 0x1060001000802842 0x20010820002202a 0x2240101210030061)]),(17,.ds 0x8f [(54,.s 0 0x81020100010022802 0x8000a02013 0x91060001010800ad1 [(10,.c 0 0x90060100000020080 0x80020008000202402 0x11040009010802083)])])]),(1,.ds 0x73c0c [(38,.dc 0x6d97f588e72e8ad21c550940f),(54,.ds 0x1b5 [(28,.ds 0x7bde56d9ad5fd6255c8a1742a [(56,.ds 0x1e27145a [(53,.c 1 0x20148010200610 0x1000080002000c0 0x100140000002652)])])])]),(54,.ds 0x1b5 [(28,.ds 0x20473db62306f [(56,.ds 0x1c7 [(10,.dc 0x1534f853),(4,.dc 0x8d1ee5f96539c6d0fc25)])]),(0,.ds 0x6 [(17,.c 1 0x848000202411 0x108000a20ac0 0x4800200400000222d1),(56,.c 0 0x490060100000800ac0 0x480120048000202400 0x121408080000122d1)])])]
private def c9b_60 : Cert := .s 0 0x8132a106200022820 0x64c01680020a048 0x2546950250278028 [(59,.ds 0x1dd [(36,.ds 0x1252f40c [(28,.s 1 0x80020001810000842 0x44110800220068 0x8004401100020200a [(33,.c 0 0x82820000200202802 0x4010000022062 0x2804011210220028)]),(16,.ds 0x871ef5091f2e8841b45e [(50,.c 0 0x804101000802822 0x4400080020004a 0x82840001200012040)]),(61,.ds 0x1ee [(44,.c 0 0x2044100800020828 0x824010000020040 0x206001180000204a)])]),(16,.s 0 0x8006481400081000a 0x80002000a00210862 0x846950200202828 [(61,.c 0 0x2611000080082a 0x904004000002042 0x2142104a00012868),(56,.c 0 0x8002481000081080a 0x80902140000212002 0x146910a00002048)]),(28,.ds 0x1363980c [(17,.c 1 0x860040a10200840 0x804950000220008 0x44812a0000204a),(33,.dc 0x1ee76dc55fd53434ab1f435),(44,.c 1 0x64810810208008 0x100104800002868 0x8014401600020a042)]),(23,.ds 0xba [(67,.c 0 0x80004816000802028 0x840046800002040 0x146810a00828068),(1,.ds 0xc [(38,.dc 0x4c85e)])]),(1,.ds 0xc [(38,.dc 0x4c85e)])]),(36,.ds 0x125 [(16,.ds 0x8719b508ba2106d1783503005 [(61,.ds 0x1ee51c5a [(44,.c 0 0x40206c100800010828 0x40142c010000000040 0x344001180001200b)])]),(23,.s 0 0x48162c010040800828 0x402248000a40040040 0x2444011a0084202b [(17,.ds 0x8c48c [(51,.ds 0xba2386c [(67,.dc 0x87db6508bd2588a),(3,.dc 0x1424381f)]),(49,.dc 0x21c6d98f46cba24c8f0d40c)]),(49,.s 0 0x202010040802023 0x481220000840000840 0x48146200100004280b [(61,.c 1 0x2001800002843 0x1420010800840068 0x40060000104004202b)])]),(0,.ds 0x5 [(30,.c 0 0x464110800200828 0x82022000a40000000 0x82446011200202049),(18,.ds 0x930d41b [(61,.c 1 0x2001800042849 0x200110a00060028 0x40022c101200002041)]),(61,.ds 0x1ee [(44,.c 1 0x20001810002049 0x404110800020828 0x40060c011000022041)])]),(1,.ds 0xd [(30,.ds 0x1ef6514247cf31b45e0d40c [(58,.c 0 0x44010100000282a 0x20000840002042 0x2462001a00200048)]),(61,.ds 0x1ee [(44,.ds 0x162 [(53,.dc 0x1d56d9af39c8a0a81e)])])]),(61,.ds 0x1ee [(44,.c 1 0x20001810042848 0x1404110800060028 0x40060c011040022060)])]),(0,.ds 0x5 [(30,.s 0 0x80424016000a02828 0x2000846840002040 0x2406950240a08029 [(54,.s 0 0x80060816000002840 0x500146040802020 0x546910000a08061 [(61,.c 0 0x464114000808820 0x120004040002040 0x254601200000a041)]),(56,.ds 0x1c6 [(21,.c 1 0x2900a40000041 0x80424010800200848 0x406112200202009),(3,.s 1 0x840040002049 0x122150200800008 0x106102200002041 [(58,.ds 0x1d7 [(49,.c 0 0x500000040000000 0x2000040000008 0x502000000002041)])])])]),(18,.s 1 0x124810800068048 0x2002100a00a40829 0x230a01620022a041 [(42,.ds 0x154 [(35,.c 0 0x480100010000828860 0x480200040800042000 0x30605200002a041),(54,.c 0 0x8026801600000a840 0x30e046000062020 0x146010000828061)]),(54,.ds 0 [(70,.c 0 0x2040816000842000 0x102106000022060 0x2142900000268021),(67,.s 0 0x80248816000002040 0x30a106000062020 0x146910000a20061 [(15,.dc 0x18d2fc7d)])])]),(23,.ds 0xba [(67,.ds 0x8782a [(17,.c 0 0x448052000022008 0x8000a002a00002040 0x80446840200800009),(56,.dc 0x869c76d98d5f956434bf2181e)])])]),(23,.ds 0xba [(67,.s 0 0x8030a00620002a000 0x208846840052040 0x506850240878028 [(54,.ds 0x1b7 [(30,.c 0 0x40816000802060 0x504042040002000 0x80546810000008040)])]),(1,.ds 0xf [(3,.ds 0x1d [(30,.s 0 0x3024852040800002 0x600220000800a 0x210284424000a040 [(58,.dc 0x75d8d4c90d1f46c0cc1f)])]),(54,.ds 0x1b5 [(30,.s 0 0x3020842040802802 0x106002000002062 0x2546850040008020 [(38,.dc 0x79d954c85f)])])])]),(1,.ds 0xc [(51,.c 0 0x300094001005280a 0x508010000222022 0x2540850210078068),(57,.ds 0x1ce [(49,.dc 0x7b9cc6d98d5f9562587d0780d)]),(38,.dc 0x1e64c85e)])]
private def c9b_61 : Cert := .s 0 0x9146400000000280a 0x2090a10024002a002 0x12546140200228019 [(35,.s 0 0xb150400000002a802 0x28800841050842003 0x1a504801810a28011 [(7,.ds 0x5183a [(60,.s 0 0x20000841050042082 0x2010600080022a002 0x1106941050868010 [(63,.c 1 0x4840840240010 0x100041040068080 0x10000180020a012)]),(49,.ds 0x18e [(58,.ds 0x75d7d47caf03405 [(36,.dc 0x82dd663d26470bd2b48a1bc0e)]),(40,.dc 0x23777d575091b3dcbd0f805)]),(44,.s 0 0x20000801050062082 0x2050401080020a002 0x504911050048011 [(59,.c 0 0x104010800028080 0x800801810200002 0x10491101002a012)])]),(40,.s 1 0x2802040850240010 0x8900150040868800 0xa10001080022a012 [(36,.s 1 0x802001850240800 0x110800a20011 0x20800101040842013 [(63,.c 0 0x488000011000020800 0x482800000840240000 0xa000001800202813),(70,.c 0 0x11010860002 0x2002000800220000 0x2002101010242013)]),(0,.ds 0x8d60d7a5665591c3d46e16806 [(21,.c 0 0x18102110800022000 0xb0000000850040800 0x88102100010242811)])]),(44,.ds 0x162 [(67,.dc 0x165470f72ac971b405)]),(49,.ds 0x18e [(58,.ds 0x1d75f51f2bc05 [(36,.c 0 0xa0400001040800800 0x22002000840220000 0x2402001000822013)]),(64,.c 0 0x11102000000828800 0x10800841840240000 0x90284104006a013)])]),(38,.s 0 0xb1444110000a08808 0xb2800044050040080 0x244401401020a09b [(63,.s 0 0x900000400000a882 0x84485004004200a 0xb044810200208819 [(58,.ds 0x869ff759b65f534438ae17c0d [(61,.dc 0x1374345a0780c)]),(67,.dc 0x869fd6d934438ae1f426)]),(49,.ds 0x18e5085e [(58,.c 0 0x82040844000002890 0x20400004040a02008 0x2442840000a0801b),(47,.s 0 0x8100200400000a882 0x2084080004004200a 0x81042800000a48819 [(64,.c 0 0x1104000400080a808 0x802004040242000 0x1004280000020801b)]),(54,.c 0 0x20040014000a02012 0xa180204004004a802 0x93042010000208891)]),(47,.s 1 0x800800250040013 0x1c40100000a48808 0x44000420020a01b [(7,.c 0 0x2044000400020a08a 0x21800100240042012 0x1440900210a08019)]),(33,.ds 0x21f81de54c90d1b00c [(11,.c 1 0x800040250040813 0xc04054040a48000 0x2040401020020a013),(28,.ds 0 [(64,.dc 0x20651cab)])])]),(47,.s 1 0x808800050202013 0x190a100200a28880 0x4b010200020002a093 [(63,.s 0 0x8810000000002a882 0x84880004004200a 0x9140800200268019 [(58,.c 1 0x80024020001b 0x88100000000228888 0x810800020002a013)]),(18,.c 0 0x4b1040900000840808 0x4b010a000200228080 0x14280020006a09b),(3,.ds 0x7641c [(51,.c 0 0x1150810020082a000 0x80008000010202088 0x90500800210028093)])]),(63,.s 0 0x48812c010000028880 0x40082c041040042003 0xa14001120022a013 [(60,.s 1 0x2048040240240018 0x100041000062088 0x2144001200202012 [(15,.c 0 0x900c000000008008 0x204c040240040080 0xa04000020000a09a)]),(58,.s 1 0x468041040008008 0x82000040240200891 0x244000120020a01b [(17,.s 0 0x44004100002208a 0x8028000000202802 0xa460041200000819 [(67,.dc 0x87407)])]),(3,.ds 0x1b [(30,.ds 0x6bd9751d263d0ab1fc6e03405 [(61,.dc 0x6a80f)]),(59,.c 1 0x82024040200200018 0x800051000228088 0x8280000120000a092)])]),(40,.s 0 0x8010210020002a882 0x2080801005080200a 0x2102150210a28019 [(64,.ds 0x819b558957515272e897 [(49,.c 1 0x802040040a40811 0x840051040068008 0x40001000a0a01b),(0,.ds 0x59555508f42ac8c1b45f [(54,.dc 0x811c76d962518f32b85a)])]),(36,.s 0 0x80000101010842882 0x2084801004020200a 0x82040011210240899 [(49,.ds 0x6d58f508ad2306f03c07 [(3,.c 0 0x20800011040062082 0xa200200000000200a 0x82802001040a40091)]),(17,.c 0 0xa2040010200060082 0xa0808001010a0080a 0x2040101210842899)]),(18,.s 1 0x400008050000a40018 0x80102140200068888 0x20102110200a2a012 [(0,.s 0 0x2010a11020082a000 0xa0008000000042888 0x82102140200228891 [(54,.ds 0x1ee6d98f595562f4ae2287f [(56,.c 0 0xa0048010000002890 0x20108140000842000 0x2142110000a00011)])])]),(54,.ds 0x1b5 [(0,.ds 0x71c06 [(17,.c 0 0x40110000a20800 0xa200a000010020080 0x82042050010202091)])])]),(36,.s 0 0x91024100010860800 0x3080c001040022003 0x82060001210242813 [(58,.s 0 0xa046000100080080a 0xa200a000240020082 0x2442101200022099 [(28,.c 1 0x2028000200200019 0x80000101010020888 0xa2000001210202893),(21,.ds 0xab [(30,.dc 0x869af6350d2bc6c0e827)])]),(49,.c 0 0xb106000100000280a 0x22802000040062082 0x12042001000a20099),(7,.s 0 0x101006208a 0x42082c000040a02002 0x401024101210a40019 [(54,.c 1 0x40182c100000a00011 0x800001050260080 0x21000101050842013)]),(3,.c 1 0x40182c000240240011 0x800101050860008 0x21000001210a0201b)]),(28,.s 0 0x3044400000002a08a 0xa1820040010202802 0x91464100210008819 [(51,.s 0 0x83008100010000880 0x10508040200228008 0x9250000021002a093 [(54,.c 1 0x1008040010200011 0x80508100000028880 0x150014000022a013)]),(61,.ds 0x7b562 [(56,.s 0 0x403024000010000808 0x420d24100200000000 0x250010021000201b [(54,.c 1 0x20800000010002013 0x21d00100000000800 0x400524000000002013)])]),(56,.dc 0x869e271daa1683f)]),(18,.c 1 0x40102c040000a40019 0x80102140200068888 0x21102100200a2a013),(23,.ds 0x2e83f [(67,.dc 0x19c54cbd)]),(7,.dc 0x1652b83f)]
private def c9b_62 : Cert := .ds 0x1fe518ad [(35,.s 0 0x82a00842040002c82 0x504012800222022 0xbf04851040028421 [(9,.s 0 0x89000803000002003 0xb00052040062022 0x8300811800228221 [(16,.c 0 0x81100011000010202 0x88000000800212022 0xa900841000002221),(61,.dc 0x7bdcc719424951f2382e03405)]),(16,.c 0 0x81504010000002822 0x2800040800212482 0xa5048118000100a1),(18,.ds 0x93 [(21,.ds 0xae [(47,.c 0 0x89300002000022820 0x200002800242480 0x81008008000600a3)])])]),(36,.s 0 0x89220000040032820 0xa08000240230603 0x844000120004222b [(50,.s 0 0x81004000200070802 0x2a04000040220488 0xaa00001240052083 [(5,.c 0 0x44000000202022 0x82800000240052082 0x8b044001200210081),(54,.c 0 0x83240000040070880 0x8a00001040232400 0xa044001000042083)]),(40,.s 0 0x8208010000022828 0x2a08000240252480 0xa000001240050a8b [(67,.c 0 0x80040010200230220 0x80a08000040050408 0x8a48001240202601),(54,.c 1 0x400808001000202e03 0x28480100002600a0 0x2240001040052083)]),(7,.ds 0x3f [(1,.c 0 0x146000100005000a 0x8808000000212422 0x86400012400620a8)]),(61,.ds 0x7f5ee75cf32586d07805 [(54,.ds 0x1b6 [(5,.dc 0x7bdd625c4e0bc0c)])])]),(7,.s 1 0x24840240250488 0x401c00050000228428 0x401e0800624005a080 [(0,.s 0 0x26801620001a080 0x70c046000222428 0x85448002000380a1 [(30,.c 1 0x840240208089 0x8120054000202028 0x810400620000a0a1),(18,.c 1 0x40002c040200208489 0x40850000260428 0x24080620004a081)]),(54,.ds 0x1b63d0af [(1,.s 0 0x83080060000220a0 0xa08842040052402 0x8544810000258022 [(53,.c 1 0xc60040040248000 0xa000400400624a0 0x64000200021a422),(60,.s 0 0x9004002000028082 0x30c006040002422 0x934084400005a020 [(21,.c 0 0x9104006000002022 0x4c002000240482 0x83408040400720a0)])])]),(1,.s 1 0x401c2c040240208400 0x88008540400204a8 0x940081220020a02a [(16,.dc 0x1d12b086),(18,.c 0 0x20c806000022022 0x308046200242488 0x9124810200048082)])]),(0,.ds 0x6dc05 [(58,.s 0 0x88328006000022820 0x64800220020a408 0xa540844200038021 [(30,.c 1 0x8000840040208009 0x80520040200200828 0x850000620000a021)]),(33,.ds 0x10d [(50,.dc 0x54d0f3dc1b)])]),(1,.ds 0xc [(57,.dc 0x73d7e54d0f24c1b),(38,.ds 0x136 [(40,.dc 0x6dd424345d),(33,.dc 0x5f9534d10f3dcab0780d)]),(33,.ds 0x10d [(50,.dc 0x1ed65d532bc952147f)])]),(33,.dc 0x1c56717e54d0f3dcab2341e)]
private def c9b_63 : Cert := .ds 0x4951f [(50,.s 0 0x20004100000a2202a 0x22840000a40052482 0x83044001a10a508a8 [(57,.c 0 0x1244100000a02800 0x82200000a00042088 0x82044001210200083),(0,.c 1 0x1050202409 0x2040100a00a50ca8 0x2044001a00072081)]),(7,.s 0 0x421228010850850080 0x42020a100240220428 0x2101a100720a3 [(59,.dc 0x76db6438e52f46c0740c),(58,.ds 0x1d7 [(49,.c 0 0x460001800030088 0x20220000840a10420 0x642001000a0202b),(54,.c 1 0x28001010200481 0x208100040a30420 0x20200001040032083)]),(54,.ds 0x1b6 [(28,.dc 0x8c5e76bd9b589473948a1b02a)])]),(40,.s 1 0x80000001810240e0a 0x2110800222029 0x4a020a101050042003 [(59,.c 1 0x2100a10220a08 0x800011800a02028 0x80800101200032202),(16,.s 0 0x2204001080081200a 0x2000a100200202c22 0x12042101a00010a29 [(67,.c 0 0x48011800800220 0x80008000a00210408 0x80042101200012201)]),(33,.s 1 0x400008001050840c08 0x10200260229 0x20000001210a02a03 [(57,.c 0 0x80200011010842800 0x12200000000202008 0x92000001210040a03)]),(23,.ds 0xbb [(17,.c 0 0x492040010800060008 0x4b0008001000800e00 0x2042001800842a0b)])]),(23,.ds 0x819d66dcbd03005 [(57,.c 0 0x11660001000802a00 0x82200000800042008 0x92442001200000203),(49,.ds 0 [(58,.c 0 0x80460000800810828 0xa2022000040030400 0x244200180002200b),(64,.c 0 0x11060000800850808 0x10802000040020420 0x4200180007202b)])]),(1,.ds 0xc [(57,.c 1 0x402100a10240008 0x11060001800200a08 0x10440101200042202),(21,.ds 0xab [(30,.dc 0x63d1b3d82f)])]),(0,.ds 0x5 [(58,.ds 0x1d66dce5 [(49,.dc 0x1b663d1e2b88f2106d0bc1e),(21,.c 0 0x20648100a40020020 0xa0228000050210c08 0x80460001a10012801)]),(54,.c 0 0x10240101000022220 0xa0228000050052c00 0x92062001010250a01),(21,.ds 0x830ab [(30,.dc 0x63d1b3d82f)])]),(21,.ds 0x830ab [(30,.dc 0x63d1b3d82f)])]
private def c9b_64 : Cert := .ds 0x1452b43a [(53,.s 1 0x2204201020240b 0x5001402002404a8 0x502102240072023 [(15,.c 0 0x26000220080a080 0x20e00142040042428 0x4421402100480ab),(23,.c 0 0x460040000850028 0x20b20000240030480 0x74204220006208b),(54,.c 1 0x822042010202403 0x8401400002704a0 0x20242002040052083)]),(35,.s 0 0x3000120008220a2 0x2080600204020a403 0x306010810a58021 [(58,.s 0 0x200842050032080 0x20200280020a003 0x502940050818023 [(10,.c 0 0x500100800038080 0x840810a10400 0x50290201082a003),(65,.c 0 0x10210200002a0a0 0x20400002800a02000 0x502840810a18081)]),(60,.ds 0x79d66 [(42,.c 0 0x1000002810852082 0x20200042040002422 0x3060408100780a0),(50,.c 0 0x1000100810852082 0x20200000040202422 0x3040008102780a0),(47,.s 0 0x110210200082a082 0x200002800202422 0x3028000500784a0 [(65,.c 0 0x20000900010072020 0x21000002800a02000 0x1102802010a58080)])]),(47,.s 0 0x102810852082 0x2080200204020a403 0x2028008102780a1 [(56,.c 0 0x100100810850080 0x20800800840210400 0x20102802050042083)]),(42,.c 0 0x2030001000082a0a0 0x20a00040850052400 0x106002810078083),(44,.c 0 0x420304110040028020 0x420a00000850250480 0x10401281005a083)]),(60,.s 0 0x100200620022a082 0x2000884205005240a 0x1302940210a58028 [(50,.c 0 0x21100104010842022 0x2020004024023248a 0x3440042500780a0),(54,.ds 0x1b7 [(28,.c 0 0x1000942010002022 0x20308006000022482 0x3408440102280a0)])]),(23,.c 0 0x240846000072088 0x20f0c012040802420 0x54685020085802b),(0,.ds 0x7407 [(18,.ds 0x2588a [(49,.c 0 0x20240844000042080 0x20300010000022428 0x142850000268021)])]),(1,.c 0 0x208906010072022 0xe4c056040202408 0x54681021025808a)]
private def c9b_65 : Cert := .ds 0x142474ba [(11,.ds 0x1ed1f85f [(21,.s 1 0x20842000a40200800 0x20800010050070002 0x248006a10252002 [(0,.ds 0x16738807 [(18,.ds 0x94 [(65,.c 0 0x40106800042800 0x20100016000022000 0x142010a00260001)])]),(44,.ds 0x59ce2 [(1,.c 0 0x10040102800002802 0xa08012040232002 0x10340014850070000)])]),(1,.c 0 0x208116010812802 0x12a48046840042000 0x12142010a10038002),(0,.ds 0x5 [(35,.ds 0x811ef635625192d470f71b45a [(57,.dc 0x7b5cf54ce524c6f)]),(54,.s 0 0x2024811000081a800 0x30308044040062000 0x12142014010038001 [(37,.c 1 0x42050040801 0x100150040868000 0x2010010200002a001)])])]),(67,.ds 0x87d9c54cad [(3,.dc 0x869472f4931f805),(0,.ds 0x5 [(35,.s 0 0x80200012010072020 0x200042840a02600 0x80002100810a58201 [(56,.dc 0x871c62106d)]),(54,.ds 0x6d98d594ae1382a [(17,.dc 0x63cbd2ac962284d),(56,.dc 0x871c766d562106d)])])]),(21,.ds 0xad [(64,.s 0 0x208116040072020 0x20a00601020240b 0x10042100a50050003 [(59,.c 0 0x10040006a00022022 0x902102000202002 0x10142110a10010008),(56,.c 1 0xa100250200401 0x48010800250408 0x42102a0005200b)]),(1,.ds 0xf [(3,.dc 0x18d1381d)]),(0,.ds 0x47c05 [(54,.c 0 0x240012000230200 0x20308006050050420 0x142104010242221)])]),(1,.ds 0xc [(57,.dc 0x7b9cf59d53434e624c1b),(38,.c 1 0x842050050058008 0x400800144240840600 0x40004011020001a60a)]),(0,.ds 0x5 [(35,.ds 0x11f [(42,.dc 0x83206635534b47e1382a)]),(54,.ds 0x1b7 [(28,.dc 0x7b9c76d962559472282f)])])]
private def c9b_66 : Cert := .ds 0x21c831ee75d322b80c [(63,.s 1 0x800084100400c005 0x82200040200204cb0 0xa228005200208435 [(1,.ds 0x1aa4ccd71780d [(51,.ds 0x19a [(47,.c 0 0x8000000048b0 0x408000200204002 0x8500800200008036)])])]),(47,.s 0 0xa05000040008008a2 0xa000a100200208403 0x50290420080c071 [(57,.c 0 0x80400100200a08802 0x80200800000004042 0x602800210208085),(28,.ds 0x588e70fc17 [(15,.ds 0x10e1f82a [(38,.c 0 0x80400104200008880 0x20000804000004450 0x40090021000c017)]),(33,.ds 0x10e [(38,.c 0 0x80400004200200880 0x20000804000004450 0x400800210204017)])]),(2,.c 0 0xa0500004200808022 0xa0008800000204452 0x50290020000c055)]),(49,.ds 0x635270b826 [(42,.s 0 0xa0520004000800822 0x20000040004004452 0x5020040048084f5 [(57,.dc 0x21c73d562e833)]),(0,.dc 0x13716805)]),(42,.s 0 0xa0228000204000c50 0x2020804000000c007 0x500004204808477 [(7,.c 1 0x2004021400c003 0x440008044b0 0x20208000204808433),(28,.ds 0xe7 [(15,.ds 0x7e [(4,.c 0 0x80420004200008800 0x20008044000004010 0x40004021000c017)])])]),(4,.ds 0x3947f09806 [(51,.s 0 0x8050010000000c880 0x8001010a04004 0x500101214808017 [(61,.dc 0x1ed2e80f)])]),(28,.ds 0xe5 [(15,.ds 0x21a7319c4d8e61683e03405 [(10,.dc 0x87def759664c90e39c7414c3f)]),(0,.c 0 0x80520100200004820 0x22208004004204440 0x27081052142000a5)]),(0,.ds 0x5 [(11,.dc 0x4d85a)])]
private def c9b_67 : Cert := .s 0 0x4004200804670 0x880e10800420c001 0x88002101214048651 [(57,.ds 0x1ce508d627817 [(29,.s 0 0x80002010220808000 0x8000809020204040 0x8820294120000c044 [(0,.s 0 0x8200910000804040 0x80202008200208000 0x8800285122000c041 [(2,.s 0 0x80200010020a00000 0x849020004000 0x8202951000a08005 [(33,.dc 0x87d7d559424950f2e87f0d416),(6,.c 0 0x80002108000a08004 0x80200810000004040 0x202859020208005)])])]),(47,.s 0 0x202108000288004 0x80200000200044040 0x88002808210a48005 [(9,.ds 0x4ec4e [(49,.dc 0x1ce63d7e2f8ad24c7d1d04d)])]),(42,.ds 0x153 [(39,.ds 0x21a7315535c9f1f87305405 [(23,.dc 0x871cf358bf2684d)]),(9,.c 0 0x8202010004880000 0x80200040010044000 0x880020002140c8201),(6,.c 0 0x204010000884004 0x80006040010044000 0x80202000214808045)]),(9,.c 0 0x8202110004880000 0x80200009010044000 0x880021012142c8201),(6,.ds 0x1662bc33 [(39,.dc 0x871cf588bd2687e1cc3605405)])]),(29,.s 0 0x145020800025 0x8080a00c020208400 0x8000285900000c055 [(56,.s 0 0x80000810020000450 0x808048020a04004 0x90a918200a00454 [(63,.s 0 0x80000018020004000 0x808840020200411 0x8100858000004015 [(33,.ds 0x7f9c75f93f4342505c05 [(42,.c 1 0x808048000004405 0x80000018200004010 0x80800040220000015)])]),(0,.s 0 0x80100110220800000 0x8000a048000204004 0x10a908220200055 [(10,.c 0 0x80102008000004004 0x850000a04400 0x102918220800005)])]),(63,.ds 0x869fd7793b43c570bc27 [(15,.ds 0x7e [(42,.ds 0x157 [(33,.ds 0x10e [(2,.dc 0x17)])])])]),(33,.ds 0x10f [(39,.ds 0x13b [(10,.c 0 0x80000004220208400 0x84d020004000 0x841200a08405)])])]),(56,.s 0 0x8000c810000004050 0x80c008000a40205 0x102910200a84255 [(10,.s 0 0x88004000010804005 0x6048004204400 0x81021082148c0005 [(40,.dc 0x5190f05407),(47,.dc 0x5f817)]),(63,.s 1 0x80808008204040010 0x8000580002c0205 0x80004040200204215 [(47,.c 0 0x801000000000c0004 0x88808808000204000 0x8100800200044215)]),(28,.ds 0x15739cab [(9,.c 0 0x80100110200080200 0x80808008004204000 0x908948214200201),(26,.dc 0x1df71967398d51cc3509405)]),(42,.c 1 0x80a040204040251 0x9000580008c0004 0x104008200804255),(26,.dc 0x63d0f35cbd13415)]),(47,.ds 0x5f817 [(9,.ds 0x1fe43cbe2684f [(49,.dc 0x18d2bc93)]),(33,.ds 0x10d [(28,.dc 0xe72687d),(19,.dc 0xbf2687d)]),(19,.c 0 0x904000084070 0x8080a00c000208400 0x8800280801080c055)]),(19,.ds 0x26817 [(23,.dc 0x871dd67d9754d3f2f47305405),(42,.s 0 0x8000e00c000088020 0x88000040010004005 0x800e008210008655 [(59,.c 0 0x4004200084270 0x80804040010004000 0x88002000210008254)])]),(40,.ds 0x19c54d424d10f1d853 [(63,.c 0 0x80008004204200430 0x8808054000044000 0x800001120420c635),(2,.c 0 0x80000045010840024 0x80808010000204450 0x215121404c055)]),(42,.ds 0x67d534fc5305c06 [(63,.s 1 0x808040204040611 0x8080004c000048020 0x8000400820000c211 [(2,.c 0 0x80008004204000430 0x80c04c000044000 0x800400820400c435)]),(26,.c 1 0x80a048014040005 0x80000c200840670 0x4040210004655)]),(2,.dc 0x35817)]
private def c9b_68 : Cert := .ds 0x8c5cf5f93b4d05a0d805 [(61,.ds 0x1ee0980d [(65,.ds 0x830ef [(38,.ds 0x4d8e6 [(4,.c 0 0x21000104020088004 0xc030804800 0x22000000210808815)]),(28,.c 0 0x20100101000088224 0x21020008010004800 0x3120001210008a15)]),(63,.dc 0x2347f9ef71936278570b827),(6,.c 1 0x40102000820000c841 0x10010d010884024 0x1100005230808047),(28,.ds 0x7bdac5990e3949a1f85e13827 [(56,.dc 0x7b5c66a96743c9f168570580c)])]),(63,.s 0 0x132000c000008884 0x200044200200613 0x810080920000c297 [(5,.ds 0x13b498ef35c9f1d04e0b406 [(42,.c 0 0x2240800a2 0x902000800000c002 0x9020040224088225)]),(26,.ds 0xd7 [(9,.dc 0x1fe55d3b4990d3547303405)]),(29,.ds 0xec [(57,.dc 0x7397f55d3b4387d1dc1503005)]),(19,.ds 0x9a [(11,.c 0 0x8100005000084800 0x200848000204010 0x8300845200088013),(53,.ds 0x1ac [(57,.c 0 0x220040000200084 0x8020009000084000 0x8200041200288207)])])]),(42,.ds 0x5547e [(4,.ds 0x8d137438e72743f0941703806 [(65,.ds 0x20c [(29,.dc 0x20f719534f9344343e05805)])]),(7,.s 0 0x1000040030000083 0x2000000822400c402 0x21300044214088421 [(53,.c 0 0x20320008000808080 0x20200040204084420 0x1000082340884a3),(23,.c 0 0x421300004020880020 0x420200048000004480 0x10000c22408c0a3)]),(1,.s 0 0x11120000220808a42 0x48030004006 0x10300044214088264 [(10,.dc 0x204714e5358bd27c570540e)]),(28,.ds 0xe5 [(9,.dc 0x20f795c66b132438d71382a)])]),(4,.s 1 0x20808214004013 0x110010900080c884 0x10100005224008097 [(19,.ds 0x9e [(21,.s 0 0x430020100000280800 0x3010000d010004084 0x400120005210200897 [(47,.dc 0x5f50e)]),(0,.ds 0x7 [(56,.dc 0x235835c1)])]),(21,.dc 0x805372b80d)]),(21,.ds 0x498ad [(7,.ds 0x795320e80c [(53,.c 0 0x20320100200080020 0x20200008000204480 0x1001092300840a3),(28,.c 0 0x421300104000080080 0x420200008200204420 0x1008052102004a3)]),(1,.ds 0x4d40c [(64,.c 0 0x11220100200084c20 0x10000808000204002 0x300905210080426),(28,.ds 0x714e52ac7615c4e [(47,.ds 0 [(9,.dc 0x59537434e6268741340e)])])]),(28,.s 1 0x20808210280440 0x10010d000200a24 0x10100005200084644 [(60,.ds 0x1e3 [(5,.c 0 0x31000100200000060 0x30000809010004000 0x1000801210200244)]),(0,.ds 0x6 [(10,.c 0 0x1012000c000004004 0x10000100200284400 0x100909210080005),(19,.ds 0x9b [(11,.c 0 0x10100104000084840 0x30200008200204000 0x20300805210080041)])])])]),(28,.ds 0xe5 [(9,.c 0 0x21320100200008200 0x2020000c004084020 0x100905214088223),(15,.ds 0x20c4f5323985d15c3303806 [(60,.dc 0x8197f5893b4d50e3947e0d80c)]),(1,.c 0 0x11220104204080c20 0x10000805010004042 0x3009092140804a6)]),(1,.ds 0xd [(7,.dc 0x739c56b1623bcd72f89a0b80f)])]
private def c9b_69 : Cert := .ds 0x2317b80c [(65,.s 0 0x100401100008ca04 0x20104004030044020 0x2100005230048a35 [(53,.s 0 0x120001030844000 0x2000210000000c005 0x2102101230048035 [(9,.c 0 0x20120001000808200 0x200001002000c4020 0x21021012100c8221),(19,.c 0 0x122100200088020 0x22020000000004010 0x210210121080c015)]),(49,.ds 0x18d2e89f [(4,.c 0 0x211000150208c0000 0x2000200000000c804 0x21020050200c8815)]),(44,.ds 0x162 [(40,.c 0 0x20100015030040020 0x2000010000000ca04 0x2100105030048a15)]),(23,.dc 0x2e89f)]),(63,.ds 0x7f497 [(9,.c 0 0x9328014000080020 0x2a08004200044000 0xa9000012000c8223),(38,.s 0 0x900401000008c804 0x804000220004403 0xa000004220048807 [(4,.ds 0x27 [(29,.c 0 0x3000004220000810 0x8800014020004000 0xa00001020000c017)])]),(4,.s 0 0x40912c011000088004 0x40082c000220040003 0xa10000122000c017 [(11,.dc 0x19b519274349f25c7416805)]),(0,.c 1 0x40800000100000cc05 0x1000102200c4020 0x812c001220048005)]),(38,.s 1 0x400000004010044e44 0x100211020008c041 0x6104230048007 [(4,.s 0 0x1004014030880006 0x806100220048003 0x200210421080c015 [(11,.ds 0x5f [(0,.c 0 0x6010220088800 0x2004004030044000 0x2002104210848811)])]),(23,.ds 0xbb [(19,.c 0 0x6004200088802 0x2804000000004442 0x2802000200808e05)])]),(28,.s 0 0x40112c110200088200 0x40222c000000004470 0x2300101210008637 [(11,.s 0 0x2204100200004810 0x90c01000000c040 0x2300011210008053 [(19,.c 1 0x210004853 0x10010100008c040 0x10c001200008013)]),(59,.c 1 0x12000101000c244 0x110200084070 0x104101200008236)]),(4,.ds 0x9806 [(51,.ds 0x19c3bc97 [(1,.dc 0x66c76)]),(59,.dc 0x76c76),(18,.dc 0x2547f)]),(18,.ds 0x97 [(49,.s 0 0x3220000000804c20 0x10000100004c240 0x2302001000008667 [(40,.c 1 0x40000200000000ce47 0x100011000844060 0x102001000048007)]),(0,.c 1 0x40000000100000ce45 0x120110200844060 0x10c101200048025)]),(0,.ds 0x5 [(11,.c 0 0x308101020880800 0x20c01000000c040 0x2106011220088001)])]
private def c9b_70 : Cert := .s 0 0x421208900000800813 0x430a080000002046c0 0x101008040300442f3 [(49,.ds 0x6349d [(29,.c 0 0x3000040208008a6 0x20800800020004452 0x130280400020c0d5),(18,.s 0 0x1000200000020c885 0x30300004000804460 0x302804000a48027 [(9,.c 0 0x20300004000800220 0x20200800000044002 0x1102800000248203),(4,.c 0 0x431100004000840884 0x43000200000020c000 0x102804000248097),(60,.dc 0x789c56357e2bc961f43d0540e)]),(2,.c 0 0x431300004000880020 0x430800800000204450 0x30280400080c077),(38,.c 0 0x1002004000288802 0x308000000000046c2 0x11002800000a0cad1),(15,.c 0 0x1200800000804830 0x20802000000084402 0x102028000000882f3)]),(19,.s 0 0x30000100200808a83 0x20b08004000280422 0x1030080420008c2f1 [(2,.s 0 0x430200104200880430 0x430000800010004043 0xa08900210288417 [(56,.c 0 0x10100100010884004 0x30808800000204440 0x20100800210800057)]),(28,.s 1 0x8800010200c13 0x1080042002886e0 0x1010080020000c2d3 [(44,.ds 0x163 [(38,.ds 0x137 [(15,.c 0 0x10000904000084050 0x30800004010000c80 0x80001000cad3)])])])]),(2,.s 0 0x11000900000804013 0x30100004030044460 0xb08804030240037 [(15,.s 0 0x410000804020804070 0x431808100220008401 0x100090021004c057 [(57,.c 0 0x11200100220800000 0x10000800030044040 0x200800210048007)]),(33,.ds 0x10f [(38,.c 0 0x410000004030840006 0x430800800020004440 0x1000800210244057),(28,.c 0 0x431300000200000020 0x420a08800000204450 0x10100800210004077)])]),(33,.s 0 0x421308004030840820 0x420a08800000204410 0x1010080423004c2f1 [(1,.ds 0x23166c0c [(57,.dc 0x73d7e3b0bf2bc73)])]),(15,.s 0 0x1000900000804813 0x20808004030044420 0x100008040300482f3 [(57,.dc 0x1ce03c05)])]
private def c9b_71 : Cert := .ds 0x1653b00c [(5,.s 0 0x800a0101020800023 0x808aa048000208004 0x4a819020209047 [(60,.c 0 0x3000100220801022 0x40841020000042 0x204a849200209024),(33,.c 1 0x828808200208041 0x888059000a00024 0x80041220008047),(61,.c 0 0xe0011020808042 0x2808008020001022 0x20c2101000009065)]),(56,.s 0 0x810a0100220800803 0x828e8848000200008 0x214085022000104b [(49,.s 0 0x81060810020001842 0x800040020a0000b 0x942810000801045 [(55,.c 0 0x102010020800002 0x80040020200042 0x2982800000001041),(61,.dc 0x7bcba)]),(2,.s 0 0x81060000220001042 0x2808848020200003 0x2940940200801045 [(40,.c 1 0x808140020200005 0x908010200a01040 0x80100140200001047)])]),(57,.s 1 0x20841020000041 0x1082108000a0884c 0x8008204902020880f [(33,.ds 0x50d0e [(42,.c 0 0x12a005000080080c 0x80200008000008040 0x8008004822000880f),(36,.c 0 0x810a001800080080c 0x82280000200200040 0x220000922020080f)]),(40,.s 0 0x800c004102000080a 0x2100020008047 0x2c2151000a0800d [(61,.c 0 0x2240010000801000 0x28210000000884c 0x20c210102000980f),(12,.c 0 0x80200010020001802 0x8004102020804a 0x282111000009045)]),(54,.ds 0x1b6 [(0,.ds 0x16c07 [(39,.c 0 0x80060001020008840 0x2200848020200000 0x2240941000808045)])]),(12,.c 0 0x83220840020001802 0x8000902020804a 0x2282941000009045)]),(61,.dc 0x7b98f59d424950e2e835),(23,.ds 0xba [(67,.ds 0x21d [(0,.c 0 0x80040010220800000 0x8000a04800000800c 0x4a809220008045)])])]
private def c9b_72 : Cert := .s 0 0x80728100140800820 0x248040244208048 0x540901214809063 [(55,.s 1 0x82041004208040 0x940010a01023 0x288801050009043 [(61,.ds 0x1ef43ce2 [(1,.dc 0x73d9c3d00d)]),(33,.dc 0x5e90f388d7)]),(61,.ds 0x7bd8f438bd1f8330bc1f [(54,.c 1 0x22000110000847 0x500101000808060 0x70a001050008007),(2,.ds 0x15 [(12,.c 0 0x520101100001020 0x2228000140000040 0x270a001040009007),(1,.ds 0 [(23,.dc 0x7b9d771d8e2fc7d)])]),(1,.ds 0 [(23,.dc 0x7b9d771d8d49d0d2fc7d0b81e)])]),(49,.ds 0x18d5fc7d19815 [(36,.ds 0x126 [(5,.c 0 0x80060000104800060 0x80420001140001002 0x442001004201047)])]),(2,.ds 0x15 [(12,.ds 0x17f1f466 [(44,.ds 0x75dc55f965498af0cc2f03806 [(26,.c 0 0x80320100000000024 0x80428001040001002 0x700001004001047)])]),(47,.s 0 0x80000900110800023 0x80440000300208040 0x648800250208007 [(56,.c 0 0x80448000340200000 0x108100040800044 0x540900210a00007)])])]
private def c9b_73 : Cert := .s 0 0x4800e0100200880060 0x4808aa00804020880c 0x4284921028984d [(57,.ds 0x731bf54c0d [(67,.ds 0x868bd [(44,.dc 0x1674ecab)]),(61,.s 0 0xa2100000088003 0xa000101080084c 0x220200121080980f [(54,.c 1 0x20001010800845 0x2108000088042 0x202009010808007),(39,.ds 0x13e [(0,.dc 0x5e07807)])]),(53,.ds 0x1aa [(44,.dc 0x1674ecab)])]),(56,.ds 0x7b5c6 [(54,.ds 0x2316d4e72b45a03c07 [(39,.ds 0x4ecab [(30,.c 1 0x948040200005 0x120008000a80840 0x80100140000080047)]),(47,.c 1 0x80a800050200007 0x908100000a80840 0x480102000010080047)]),(1,.ds 0xd [(42,.dc 0x1bf67153),(61,.ds 0x7bc5a [(2,.dc 0x18d19c15)])])]),(61,.ds 0x1ed [(1,.ds 0x1680f [(3,.ds 0x1d [(12,.c 0 0x40002a108000088008 0x402828000040000040 0x280200904000900a),(36,.dc 0x1ee7799c3d8bd26833)]),(36,.ds 0x126 [(33,.dc 0x7bd3b494f70540d)])]),(36,.ds 0x126 [(33,.dc 0x7bddf67d3b494f72f45a06c15)])]),(1,.c 0 0x400028901010801822 0x400868040240080040 0xc280921028904e)]
private def d9b_0_ch0 : List (Nat × Nat × Cert) := [(43,0x280000000000,c9b_3),(37,0x2400000000,c9b_8),(60,0x1800000000000000,c9b_9)]
private def d9b_0_ch1 : List (Nat × Nat × Cert) := [(69,0x300000000000000000,c9b_10),(38,0x4800000000,c9b_11),(18,0xc0000,c9b_12),(6,0xc0,c9b_13),(13,0x12000,c9b_14),(56,0x140000000000000,c9b_15),(42,0x140000000000,.ds 0x8d2046fd945550e3b06509405 [(58,.ds 0x26 [(15,.s 0 0x608000202001020 0x820a04001000040d 0x84a2000210009825 [(4,.dc 0x1bf6b10d1f86517c2507c05)]),(0,.ds 0x530b406 [(57,.c 0 0x620000200001800 0x28004001200000c 0x848204021400100d)])]),(53,.ds 0 [(29,.dc 0x3b47f19826),(64,.dc 0x1aa4fce535ccb1fc6609815),(15,.c 0 0x220040002001430 0x20008200008208 0x8202040210009635)]),(15,.c 0 0x41808601003200080c 0x41020c048020001430 0x8282040210009e3d)]),(33,0x1200000000,.ds 0x6fd9449d0d [(15,.ds 0x7d [(29,.c 0 0x80a001000200880c 0x22a8808000000430 0xa200800220008c3d),(0,.ds 0x5 [(58,.s 0 0x4a0000202000800 0x20a8800010000428 0xa40080021200802d [(57,.dc 0x1ff7b5cc6fdaa5f4cb1f817),(4,.dc 0x7fded5f4ca1f85f09417)])])]),(0,.ds 0x5 [(58,.ds 0x7b5d66f17d438d514c25 [(57,.c 0 0x4a0000202000800 0x2280800004000008 0xa600801216000005)])])]),(12,0x9000,.ds 0x1fc65 [(29,.c 0 0x80a201000200880c 0x22a8808000001430 0xa202800020009c3d),(0,.ds 0x5 [(58,.ds 0x1ed7597d3546614c25 [(57,.dc 0x1cc6fdaa32c5a)])])]),(0,0x1,.ds 0x5 [(58,.ds 0x1fd75d8d39415 [(11,.dc 0x1fe7b5cc6397d398d517825)])])]
private def d9b_0 : D1Cert := .o 0 0x22a0810c06010430 0x88aa008c1001080c 0x1a646800034000e3c (d9b_0_ch0 ++ d9b_0_ch1)
private def d9b_1_ch0 : List (Nat × Cert) := [(38,c9b_19),(9,c9b_22),(54,c9b_25)]
private def d9b_1_ch1 : List (Nat × Cert) := [(56,c9b_26),(49,c9b_27),(2,c9b_30),(7,c9b_31),(42,c9b_32),(33,c9b_33),(36,c9b_34),(19,.s 0 0xa4b00c00401821 0x202aa8008c00404408 0x246a0ca02000081503 [(67,.s 0 0x200a0c1000000a4420 0x4800c00424019 0x280a0880a400001411 [(15,.c 0 0x8000410a00008c020 0xa0c002800405408 0x80a08808400009411)]),(17,.ds 0x8a10c25 [(11,.c 0 0x440043024000a0800 0x280c208c00420000 0x4680880a000081013)]),(4,.ds 0x25 [(8,.c 0 0x2008a8100c00488000 0xa4008c00404100 0x20280ca0000000d011),(15,.ds 0x7f [(61,.c 0 0x4080c108400088002 0xa4000c0040480a 0x28a8008000409811)])]),(15,.ds 0x7e [(47,.ds 0x2295fc67 [(51,.dc 0x67807)]),(12,.ds 0x67 [(69,.dc 0x8a627)])])])]
private def d9b_1_ch2 : List (Nat × Cert) := [(44,.ds 0x58866 [(53,.ds 0x6b48a0a825 [(0,.s 1 0x20000000a004007411 0x40010800002c128 0x42000200040b119 [(57,.c 0 0x4420008000007100 0x2200000000406008 0x6600108004009101)]),(15,.c 0 0xc2010000000e000 0x400000a00040610a 0x6e0010a000009532)]),(67,.s 0 0x80000902400020031 0x8040401a800405008 0x200e0c818404007411 [(15,.c 0 0x8060c01a000007000 0x208802c00402438 0xc0491840000d431)]),(4,.ds 0x6594609405 [(17,.ds 0x8a [(60,.c 0 0x100c108404022000 0x4004000c0042010a 0x6008808004003112),(11,.dc 0x7b594450d52306f)]),(15,.ds 0x7f [(61,.dc 0x8a5142d07e1cc6d1940d)])]),(0,.ds 0x519040a805 [(17,.ds 0x8a [(11,.dc 0x8a5ed6512f450d52306f)]),(15,.ds 0x7d [(47,.dc 0x2297cd3b478b51f86710c1e)])]),(15,.ds 0x7d [(5,.ds 0x4102a [(60,.dc 0x8a5f77b59e659171f8650b40f),(47,.dc 0x6757f)]),(47,.dc 0x6757f)])]),(4,.ds 0x6594609405 [(17,.ds 0x1ed4508c1bc65 [(55,.c 0 0x484210000421000 0x44888008000400102 0x46404800004001113)]),(15,.s 0 0x2818a8000500408800 0x44484018c0040410a 0x246c0ca18000009113 [(13,.c 0 0xc5424018000002902 0x20080800080040a008 0x246c0ca18000008113)]),(12,.dc 0x45065)]),(15,.ds 0x7e [(62,.s 0 0x12a0a12500006820 0x448400a800407008 0x604e0ca18400009420 [(0,.ds 0x51c06 [(57,.c 0 0x44a4018100007800 0x280a00c00406008 0x4604a18400009001),(5,.dc 0x8a5ad4102a)])]),(0,.ds 0x51805 [(5,.ds 0x19c2f [(51,.dc 0x87d9b5bd042d42a),(69,.dc 0x7b59645c7f1942e)]),(12,.ds 0x65 [(34,.dc 0x4b514)])]),(12,.ds 0x65 [(34,.c 0 0xc1600000500008902 0xa08000400400428 0x14240000a00040912a)])]),(12,.ds 0x66 [(66,.ds 0x8542e [(45,.c 1 0x1808000804401409 0x10008020a900420828 0x501a8000a100001801),(17,.s 1 0x50002c00a000001c08 0x2800810004020409 0x288c80ac04401001 [(60,.dc 0x1e6669924f057)]),(0,.ds 0x2165fd464b51c450650bc05 [(51,.dc 0x2177b59b5f4b40b81e)])]),(0,.ds 0x51805 [(5,.c 0 0x44a4218400401020 0x1800a8002d00400000 0x18640480a104001001),(17,.ds 0x8c [(55,.c 0 0x4484018000421100 0x88a00000400400 0x6404a1a004001101),(37,.c 0 0x4420210c00421000 0x180020002c00400d08 0x186400802004001801)])])]),(0,.ds 0x51805 [(5,.ds 0x2e [(62,.c 0 0x44a4218400400020 0xa8002d00406000 0x440480a104006001),(66,.c 0 0x404a4218400400020 0xa8002d00406000 0x4240480a104006001)]),(17,.s 1 0x60000800a004002409 0x80004a18000020908 0xa4a12c04422001 [(68,.c 0 0x404218c00420108 0x240008000c00400400 0x24040400a000002109),(61,.ds 0x1ee [(13,.c 0 0x40424018000020900 0x2008000800420408 0x4240c01a000002501)])])])]
private def d9b_1 : D1Cert := .plain (.s 0 0xc54a000a100006902 0x202a88002804406408 0x246e0ca18404020522 (d9b_1_ch0 ++ (d9b_1_ch1 ++ d9b_1_ch2)))
private def d9b_2 : D1Cert := .o 0 0x1010a0010160090110 0x10c44008060055200 0x1116ec006100007214 [(26,0x2800014000000,c9b_35),(34,0x2400012000,c9b_36),(17,0x4800024000,c9b_37),(15,0x1200009000,c9b_38),(56,0x140000000000000,.s 0 0x104e4010120080300 0x89a0108100840004 0x1a544140020a00215 [(60,.c 0 0x11044040020200210 0x21200c008060040100 0x20a148140040a00214),(51,.ds 0x19b [(18,.c 1 0x8100000840205 0x2040050000240110 0x20c0140100a00215)]),(30,.ds 0xf3 [(39,.c 1 0x108040800205 0x2040048000280110 0x20e0140000a00215)])]),(61,0xa000000000000000,.s 0 0x4014a4010120080200 0x80a0108100840105 0x60ae0c100060800205 [(4,.s 1 0x4010a4008120040110 0x80001180008c0105 0x90a8100140800015 [(58,.c 0 0x4a0000100000100 0x20a8000140000010 0xa400100000800015)])]),(21,0x140000a00000,.s 0 0x10a0110100080011 0x4104a4008120040300 0x610e0c100020200215 [(30,.c 0 0x10404018000280100 0x1110a4000040000010 0x1014a0108000200215)]),(0,0x1,.c 0 0x1060c010060080100 0x1002a8008140040010 0x1104a4000120000215)]
private def d9b_3_ch0 : List (Nat × Nat × Cert) := [(13,0x400002000,c9b_42),(16,0x2000010000,c9b_45),(28,0x2000010000000,c9b_46),(19,0x10000080000,c9b_47),(17,0x4000020000,c9b_48),(5,0x20,c9b_49)]
private def d9b_3_ch1 : List (Nat × Nat × Cert) := [(2,0x4,c9b_50),(63,0x8000000000000000,c9b_51),(26,0x800004000000,.s 0 0x10a0100a04804811 0x108c80018400056c0 0x144401092040412d1 [(50,.ds 0x195 [(3,.c 0 0x5204100040801000 0xa00001040040088 0x48040012040410d1),(57,.c 0 0x10c4100800805800 0x4280000a04040000 0x2440012040050c1),(18,.c 0 0x10c0101800844880 0x4084000800005440 0x4044001204041091)]),(57,.c 0 0x14e0001800844808 0x4280108804004000 0x106401012040412c9),(3,.ds 0x19c3d01b [(59,.dc 0x77825)])]),(7,0x80,c9b_52),(23,0x100000800000,.ds 0xba [(32,.ds 0x4107e [(35,.dc 0x229815f676d25408bf1f427),(36,.c 0 0x1064c000100000008 0x4208008200040650 0x10c44001200800659)]),(15,.ds 0x7d [(4,.dc 0x2318a5dd6fd9c47cf41dc27)]),(36,.ds 0x126 [(50,.ds 0x6f994 [(35,.dc 0x47406)])])]),(15,0x1000008000,.ds 0x7e [(29,.ds 0x6f8ec [(14,.dc 0x10e1d406)])])]
private def d9b_3 : D1Cert := .o 0 0x114e4000920004808 0x604a88008840044400 0x610e4c000260001659 (d9b_3_ch0 ++ d9b_3_ch1)
private def d9b_4 : D1Cert := .o 1 0x10000480082400420b 0x91520004900024828 0x10584004420022223 [(19,0x10000080000,c9b_53),(7,0x80,c9b_54),(2,0x4,c9b_55),(16,0x2000010000,c9b_56),(15,0x1000008000,c9b_57),(18,0x8000040000,c9b_58),(4,0x10,.s 0 0x11524004020820802 0x8414092020600a 0x192580144300027010 [(26,.s 0 0x810a4000c00820808 0x10504044400025000 0x10580004a0480101b [(44,.c 0 0x11504104400021800 0x800a4000c00024008 0x905a0004004001013)]),(34,.c 0 0x11500104120824800 0x182000040100225008 0x192500004420001013),(47,.ds 0x8697d2f405 [(33,.dc 0x1bc43d023bc741b00f)]),(0,.ds 0x5 [(67,.dc 0x8696655537438ee2fc8c1d06d),(68,.dc 0x89d554c90f1d86d)])]),(21,0x40000200000,.s 0 0x4100620220023 0x1810a400092000480a 0x1915a0004700201a01 [(13,.s 0 0x10500104200022220 0x480480020200b 0x191524800200020a03 [(6,.c 0 0x81520104200022820 0x100000004800202048 0x100504900200020063)]),(47,.c 0 0x91180004100024a40 0x480100a20204028 0x10500904220021263),(6,.ds 0x33 [(3,.dc 0x759c64d915435022ac660d405)])]),(12,0x200001000,.ds 0x8aa21865ad58c66 [(29,.s 0 0x100104020021060 0x800c2000000b 0x1811a0804400001843 [(61,.c 0 0x11a0104400001840 0x20a0000c00020028 0x2100004020021063)]),(6,.ds 0x34 [(3,.s 0 0x101024100500020042 0x200480040400000b 0x103520804104001041 [(67,.dc 0x8697e59c8c)])])]),(6,0x40,.ds 0x34 [(3,.s 0 0x81520004120022002 0x4000420802043 0x2504804404820009 [(68,.dc 0x226755654c88a),(44,.dc 0x1664d00f)]),(23,.ds 0xbf [(17,.dc 0x8aa21864bb)]),(44,.ds 0x167 [(38,.dc 0x8aa2186563)])]),(23,0x100000800000,.s 0 0x2000804024802023 0x1810a000092000680a 0x1935a4800104020a01 [(34,.ds 0x114 [(29,.dc 0x7bde2719364548e1682e03405)])])]
private def d9b_5 : D1Cert := .plain (.s 0 0x81322106200022820 0x22a08846050052408 0x12546940210078228 [(39,c9b_59),(6,c9b_60),(4,c9b_61),(63,c9b_62),(36,c9b_63),(7,c9b_64),(40,c9b_65),(35,.s 0 0x90504102000828a22 0x82000842850250002 0x32f0484005007a600 [(60,.ds 0x1e2 [(5,.c 0 0x22000940050852022 0x21002002800202002 0x13006842050058200),(49,.c 1 0x2000800248600 0x3200840840870000 0x2220284004023a002)]),(49,.s 0 0x4b0400000800808a20 0x4a2a00840040230400 0x1260280084003a203 [(18,.s 0 0x30100000000822a22 0x22200840800042402 0x12302840000228601 [(67,.dc 0x8698e2f47e1342f)]),(56,.ds 0x2317140c [(0,.c 0 0x90102000800002800 0x430400000840a00600 0x402502840000a12201)])]),(0,.ds 0x7 [(30,.dc 0x5),(18,.c 1 0x2000840800240401 0x104100800868a20 0x230404200022a201)])]),(23,.ds 0xba [(67,.ds 0x21e715b72342a [(0,.s 0 0x80208806000802428 0x70c046040062200 0x504800200838629 [(49,.ds 0x18d [(16,.c 0 0x80440004000810200 0x80102000000012428 0x542840000002221),(54,.s 1 0x840040840601 0x80002040040068020 0x8020280400080a001 [(56,.c 0 0x80040840000042000 0x500000040802600 0x542840000840201)])]),(54,.s 0 0x64800600002a220 0x80208046040052400 0x80444800000858201 [(56,.dc 0x21a75dc766d7e558962184d)])])]),(1,.ds 0xc [(57,.dc 0x7b9ce63d7e5590f24c1b),(38,.dc 0x1e64c85e)]),(0,.ds 0x6dc05 [(58,.dc 0x7598d)])]),(21,.ds 0xad [(64,.s 0 0x11020804050050800 0x10b08104200220420 0x302902250072023 [(3,.ds 0x1e [(30,.dc 0x7197f5990e3dc1b)]),(54,.c 1 0x82a802000202403 0x1908104010240c20 0x302006050072023)]),(1,.ds 0xf [(3,.c 0 0x1228806010012002 0xa0e006040242008 0x50690021023020a)]),(0,.ds 0x5 [(58,.c 0 0x80660006000202808 0x2030a106240022420 0x542900210230029),(54,.ds 0x1b7 [(28,.dc 0x71db66597d59ce52b88f1382f)])])]),(0,.ds 0x5 [(58,.c 0 0x8066000600000a808 0x2030a106240022420 0x2542940210038029),(54,.ds 0x1b7 [(28,.c 0 0x9026400600000aa00 0x20308106000022420 0x12144940010028221)])]),(1,.ds 0xc [(57,.c 1 0x402140210048208 0x102484000004080a 0x60490020000a202),(38,.dc 0x1e64c85e)])])
private def d9b_6 : D1Cert := .plain (.s 0 0x431a2c010024800400 0x410106100220084060 0x20b0a101204088ea4 [(58,c9b_66),(67,c9b_67),(39,c9b_68),(61,c9b_69),(63,.ds 0x8c5ff54d372b80c [(47,.s 0 0x3000042200c08a0 0xa08004000208607 0x81008002200cc227 [(60,.ds 0x1e2 [(4,.ds 0x10f3b03e09c16 [(15,.dc 0x19e24c7e)]),(7,.ds 0x3f [(1,.ds 0x13643c0c [(57,.c 0 0x200800020000082 0x8000000020044002 0x920080020020c000)])])]),(4,.dc 0x1ff4c87417c2503405)]),(4,.ds 0x10e09806 [(51,.s 1 0x8040204204011 0x100005100008c884 0x1220208897 [(18,.ds 0x97 [(15,.c 0 0x1008000200000890 0x8008050000044000 0x900001020000c017)])]),(59,.ds 0x1dd [(11,.c 0 0x8100005020008800 0x804054020204000 0x810401120408c012)]),(18,.c 0 0x8104005000004884 0x102405000024c000 0x9120015204208017)]),(18,.s 0 0x40112c005000040884 0x40020c040200204420 0x83000052042484a5 [(9,.ds 0x7f9cc50934494d724c761340d [(56,.dc 0x7f59b55d0e354ab2587713c0c)]),(40,.c 0 0x3080050000408a4 0x8208054000204400 0x810001120404c087),(1,.ds 0x8c40c [(51,.c 1 0x108041000044084 0x4020420c820 0x100001204248086)])]),(0,.s 1 0x40000404102000c285 0x200050204284420 0x2280052042086a5 [(11,.c 0 0x8308005000080800 0x20c05400020c000 0x8104011224288001)]),(33,.ds 0x10e [(51,.c 1 0x804100400ca84 0x1000050200284020 0x1000001220208a86)])]),(47,c9b_70),(18,.s 0 0x11120005000844884 0x3000c00000000c603 0x3040052042482b7 [(6,.s 0 0x102a014204a08001 0x28045000044844 0x302141204248825 [(50,.dc 0x651624d40c),(1,.ds 0xe [(21,.dc 0x1c7589452b45a)])]),(44,.ds 0x162 [(53,.c 0 0x20120100000040006 0x20200000004204432 0x103001010042486b5),(40,.ds 0x145 [(26,.ds 0xd7 [(9,.c 0 0x20308015000000220 0x20208100000044000 0x100105004004203)])])]),(49,.ds 0x18f514d7 [(9,.c 0 0x21320014000800022 0x20000041000044202 0x30204500420c221),(42,.c 0 0x431120004000840884 0x430200050000004430 0x3020140040484b7)]),(40,.ds 0x142 [(11,.ds 0x20c54d4543cd72f473 [(51,.c 0 0x1010001000080c800 0x10008041000244000 0x100051204048013)]),(42,.c 0 0x103000140008040a4 0x3000804000404c400 0x20308004204008697)]),(42,.ds 0x153 [(51,.dc 0x15725c7e1382f03405),(65,.dc 0x8319543cd71f4731342f09c05)])]),(38,.s 0 0x11000014224880450 0x10002044030004884 0x6000214088ed7 [(65,.ds 0x838ad [(44,.ds 0x20b589452b89a1fc7513c06 [(28,.c 0 0x100411000008ca04 0x20004004010004080 0x104014208a95)]),(4,.ds 0x25 [(50,.c 0 0x4004010080884 0x2000404020400c000 0x21000000214a08895),(15,.dc 0xbd2687e)])]),(59,.s 0 0x10004110000884850 0x1080604020420c002 0x20142040882d6 [(29,.c 0 0x104220800012 0x800050020204042 0x211020000c8d4),(28,.dc 0x16551d32438e73587d1743a)]),(21,.ds 0x1662b433 [(1,.c 0 0x11000104220280610 0x10004014020004042 0x6010210200e96)]),(44,.c 0 0x411004014030080084 0x41000410002000ce40 0x104014008e97)]),(4,.s 0 0x1102610020480c801 0x3090c001010004084 0x102111214088097 [(29,.s 0 0x20011020808886 0x2180a000220200003 0x100214120020c895 [(56,.ds 0x1c6 [(11,.dc 0x5185a)])]),(21,.c 0 0x10106100200084880 0x3182c010000204010 0x1122111210280017),(42,.ds 0x7958f5554217c0e [(56,.ds 0 [(11,.dc 0x18e51c5a)])])]),(21,.s 0 0x11024011020004203 0x1080e000010204c84 0x302101230080aa7 [(65,.c 1 0x2001010200a85 0x1120110220280020 0x1041012200842a5),(6,.s 0 0x401026110200080820 0x400024001030004043 0xa0a101230200827 [(56,.c 0 0x1124010000084840 0x40080c100220204000 0x400102110230080047)])]),(42,.ds 0x153 [(6,.ds 0x8c4d50d41603005 [(11,.c 1 0x204021400c841 0x808050000884000 0x80c000224808043),(28,.c 0 0x40112c010010080020 0x400a2c040000004044 0xb00040214008027)]),(0,.ds 0x5 [(11,.c 0 0x10304010000884800 0x3000c040030004000 0x302050234088001),(28,.c 0 0x1012401020000c280 0x3020c000004084420 0x3000402140882a5)]),(28,.s 0 0x11224010204084020 0x3090c00000000c680 0x300040214088aa4 [(1,.ds 0x2d05c0e [(57,.c 0 0x10204000204080880 0x11024050010004000 0x1220010214088206)])]),(1,.ds 0x8c40c [(64,.dc 0x76dcf66d8e5550e1f87414c0e)])]),(28,.s 0 0x1102401100000ca84 0x30b0c100200084420 0x300101210088aa7 [(6,.c 0 0x40132c010000080820 0x40080c10020400c040 0xb00111214088027),(26,.ds 0xd7 [(56,.dc 0x79dc66bd6651d0d39cd51683a)])]),(0,.ds 0x5 [(11,.c 0 0x10304110020880800 0x3000c001020004040 0x30201120408c041)]),(1,.ds 0x8c40c [(64,.dc 0x76dcf66d8e438bf2787414c0e)])])
private def d9b_7 : D1Cert := .o 0 0x481260810140001040 0x400a8804905024080c 0xc285121404984f [(29,0x4000020000000,c9b_71),(58,0x400000000000000,c9b_72),(19,0x10000080000,c9b_73),(61,0x2000000000000000,.s 0 0x401328001140008840 0x400a0a008050040007 0x2142001210009047 [(55,.ds 0x6f9622e82a [(56,.c 0 0x180100200801040 0x2888008040040000 0x210a008210001043)]),(3,.ds 0x7741b [(23,.dc 0x1ef77dcf67d8d410ba03405),(44,.dc 0x1ef77dcf6b1623dce503405)]),(5,.ds 0x6d82d [(23,.c 0 0x401060001140808040 0x402808008340040020 0x2042001200048067),(44,.c 0 0x401068101100008040 0x402828008040041020 0x2040009010009067)]),(44,.c 1 0x820009010048807 0x1900108100041040 0x400308001040009047),(23,.c 1 0x802009100048807 0x1920008200840040 0x400308001240008047)]),(56,0x100000000000000,.s 0 0x4811a0100300801840 0x4808e8808104200008 0x14084025404104c [(49,.ds 0x635533ccad24c1d03c07 [(54,.c 0 0x81060800104000842 0x902040040040002 0x142800004a00045)]),(0,.ds 0x5 [(30,.ds 0x3ccad [(39,.ds 0x13f [(47,.c 1 0x80804020000d 0x40108200a01848 0x800c0000200001045)])]),(18,.ds 0x97 [(26,.c 1 0x804000404000d 0x40140200841848 0x4800e0000200001045)])]),(1,.ds 0xd [(30,.c 1 0x94804420000c 0x1120008200a01848 0x100140240001046),(42,.dc 0x2316f5aa43d022f8370740c)])]),(23,0x100000800000,.s 0 0x4800a2000304808823 0x4800e0841100040048 0xa4a84124404800f [(60,.dc 0x1e27319c6353d3d07d0b80d),(39,.dc 0x73db64ed253dc7d0d81b03405)]),(5,0x20,.ds 0x21c6f1ac499043dc2a [(60,.ds 0x7940c [(26,.c 0 0x1048000200001040 0xa048044040020 0x42009214001066)])])]
private def d9b_8 : D1Cert := .plain (.s 0 0x491026000304208801 0x43030c010000801420 0x342851204a49029 [(55,.s 0 0x2828a110000808020 0x20208040200201611 0x8082901200049213 [(50,.s 0 0x28280101000808020 0x20204040000041003 0xa084001204209413 [(56,.c 1 0x2000040204240411 0x104140000841000 0x22104000204201013)]),(61,.ds 0x1ef [(56,.dc 0x82dc66f19b434971944d09405),(9,.dc 0x24c6513405)]),(64,.ds 0x207 [(56,.c 1 0xa840004201413 0x100150200a40400 0x10100900200041013),(26,.c 0 0x10200110000801030 0x10088041000040400 0x282051204041033),(4,.dc 0x8119b5fd5749d0d25c6509405)]),(26,.ds 0x835cd719bc674d524c550b80f [(36,.c 0 0x280011000840020 0x2820a100004000400 0x8082101204041213)]),(56,.ds 0x7140f [(47,.c 1 0x800200041613 0x82100000a40000 0x2008a000200201213)])]),(9,.s 0 0xa1022100304008003 0xa200884000024002a 0x2102941204849229 [(57,.s 0 0x83220010304a00000 0x88022140100048009 0xa242101204209201 [(47,.c 0 0x81040000300208202 0x20080000084100a 0x8242900200a09201),(1,.ds 0xd [(54,.dc 0x6a9071f40c)])]),(63,.s 0 0x89028810100000020 0x48040204248008 0x8040811204209223 [(61,.dc 0x7bdc61f467),(56,.c 1 0x84020404120b 0x81060050100240008 0x48010200201203)]),(40,.ds 0x1b75082a [(32,.s 0 0x2040050100840028 0x2010a100300008000 0x214214120004920b [(21,.dc 0x20c67146408ae24c2f)])]),(54,.ds 0x1b7 [(5,.c 0 0x83060940100840000 0xa002a000104200020 0x2042841004248223)])]),(61,.s 0 0x3224000300001832 0x2004c00100004040a 0xa34210120004903c [(23,.s 0 0x42132c010100800800 0x42020800100004800f 0x2104011200808437 [(49,.ds 0x18f [(36,.c 1 0x200110004000f 0x1020010000840c38 0x420200011000000437),(54,.ds 0x6d42e [(10,.c 0 0x3060010100840000 0x100000100008400 0x2142000000048007)])]),(54,.ds 0x6d42e [(10,.c 0 0x3060010100840000 0x104000100008400 0x2144001000048007)])]),(40,.ds 0x142 [(11,.s 0 0x28308110000008800 0x2020a000000040003 0xa142010200009013 [(36,.c 0 0x22248010200001010 0x2820a100000040800 0xa042101200001813)]),(32,.ds 0x104 [(1,.ds 0xf [(3,.c 0 0x8308101100008000 0x220a000200040008 0xa102011200009012),(54,.c 1 0x810a001000048004 0x200110100040430 0x8300011000008436)]),(0,.ds 0x5 [(56,.c 0 0x40010100040008 0x2810a100100000404 0xa14210020004101d)])]),(0,.dc 0x234831cc71db66702a06c05)]),(0,.ds 0x5 [(56,.c 0 0x400064000100040808 0x42810e100000000404 0xa14210020004101d)])]),(44,.s 0 0x491224810100001830 0x43010c100000040404 0x34091000424903c [(1,.ds 0x8c40c [(36,.c 1 0x110424040e 0x1200110000201c38 0x40022c011000041036),(64,.ds 0x814ab [(26,.c 1 0x30810000404040c 0x1020010000041838 0x300110000001036)])]),(36,.s 0 0x481220010104200030 0x4a0028100100040c0c 0x1024010100424183c [(50,.c 0 0xa1044100100001800 0xa0200000004240438 0x244001004201435),(0,.ds 0x5 [(54,.ds 0x6d82a [(57,.dc 0x86a0473daa5190235c9316815)])])]),(0,.ds 0x5 [(3,.c 0 0x4b0300110100001000 0x4b002c000000248008 0x32c810004209011),(54,.ds 0x1b6 [(57,.dc 0x1cf5fd6551cd62b8931f815),(5,.c 1 0x104248005 0x40910000040020 0x6c810000208005)])])]),(63,.s 0 0x481228000304200c30 0x40024c850000041008 0x8144811204209434 [(0,.ds 0x5 [(56,.ds 0x7f9c66510d354ad09416 [(10,.ds 0x57 [(54,.dc 0x7f5c76d9965f5462ac9714c17)])])]),(1,.ds 0xf [(54,.s 0 0x9124001100008806 0x20c040004240402 0x8348811004208414 [(5,.c 0 0x40106c000104200000 0x40800c850000040020 0x8040811004208026)])])]),(4,.ds 0x27 [(1,.ds 0x2ac0e [(2,.ds 0x5fc15 [(54,.s 0 0x1064810100000012 0xe040004248002 0x14a811004a08014 [(64,.s 1 0x10a041004048004 0x1020050100a40010 0x100011000a08016 [(47,.dc 0x705b76798e5fd022ecae)])]),(56,.ds 0x1c5 [(42,.dc 0x71d9d6355324c26)])]),(56,.c 1 0xe85000004101a 0x1060040204a40808 0x400040810304201012)]),(2,.ds 0x5fc15 [(54,.ds 0x1b7 [(56,.ds 0x831b6675976357e54cad24c26 [(0,.ds 0x5 [(51,.c 1 0x8000004a40005 0x40850000040010 0x80040840100a00015)])]),(23,.c 1 0x2041100048005 0x1060850004840010 0x4c801004008015)]),(56,.ds 0x1c5 [(42,.c 0 0x4b1124010100801000 0x43000a040000040004 0x10e010204801015)])]),(56,.s 0 0x4a1068840100000810 0x42010c010000841008 0x146850204a01011 [(64,.c 1 0x2840100841819 0x1060050204240008 0x48800204a01011)])]),(2,.s 0 0x4a1328001100040004 0x42020c850000a01420 0x106811204849027 [(64,.ds 0x811cf [(51,.ds 0x19b [(42,.c 1 0x40104048007 0x1100050200841020 0x108000200009027),(54,.c 1 0x8801004208007 0x1108010000a40020 0x100001100048027)]),(54,.ds 0x71db65f815 [(26,.c 1 0x41004040407 0x1122050000840020 0x302001000000027)])]),(54,.ds 0x1b7 [(5,.ds 0x8720b6d9ac66d7e559042bc15 [(26,.c 1 0x2000a000004000007 0x20040051000840020 0x64041000040007)]),(23,.s 0 0x481060851100040000 0x4a002a000104008403 0x342841004848007 [(50,.c 0 0x81044041100040000 0x20304000000800404 0x340041004848007)])])]),(1,.dc 0x2ac0e)])
private def d9b_9 : D1Cert := .plain (.s 0 0x4b166c000160000a00 0x42030a100240200428 0x10546901230001223 [(55,.s 1 0x80e801010201403 0x10d00100220200620 0x30700801270001203 [(4,.s 0 0x8086100030000002 0x30d0c001060001002 0x18582001210201011 [(47,.c 0 0x30500100260000000 0x2888a000050200000 0x18582800230001013)])]),(59,.s 0 0x9802400113000080c 0x10844800020201010 0x814290121000103c [(9,.dc 0x17e13c0c),(1,.ds 0xc [(64,.ds 0x205 [(49,.dc 0x81d7e49c660b82607c15),(44,.c 0 0x20900100001832 0x10860000100200008 0x1014080101000101e)])])]),(63,.s 1 0x2480020020161b 0x81440001120200c08 0x400648001260001213 [(5,.c 0 0x81464000320200202 0xc800060001022 0x8440801200201225),(2,.s 0 0x481464000320200000 0x40000c800060001413 0x8540801200201017 [(57,.dc 0x1cf2ac6603005)])]),(4,.s 0 0x491064000320200810 0x43000c801070001003 0x142901210201017 [(58,.s 0 0xa0028801150000803 0x20508100040200008 0x540901210001013 [(49,.dc 0x6397d49c16),(2,.dc 0x17d43c16)]),(3,.ds 0x1d [(56,.c 1 0x80007020101b 0x1122100300200008 0x10e900200001013)])]),(2,.ds 0x15 [(12,.dc 0x20775dc666d97639663bc16),(47,.c 1 0x2800050200407 0x81100100320200020 0x42030a100230000027)])])
private def d9b_10 : D1Cert := .o 0 0x1324000320001822 0x10c4c001060008602 0x187c200121000922c [(26,0x2800014000000,.ds 0xd619c26 [(56,.dc 0x71db6)]),(4,0x14,.dc 0x7b9c76d826),(61,0xa000000000000000,.ds 0x1ee [(56,.dc 0x71db6)])]
private def d9b_11 : D1Cert := .o 0 0x491464000320001a00 0x43280c800064000411 0xa542800214001215 [(55,0x80000000000000,.dc 0x7fded719bf63d7d39cd509405),(3,0x8,.dc 0x7fded7198f5f4e73542507c05)]
private def d9b_12 : D1Cert := .plain (.s 0 0x491424001120001a00 0x43888e00006000840c 0xa68280100400923c [(0,.ds 0x6 [(58,.s 0 0xa0628001140001800 0x22208800044000438 0xa402801004009035 [(55,.dc 0x20b73dbc66cf3)])])])
private def d9b_13 : D1Cert := .o 0 0x822a0800104000030 0xa80aa000150000c0c 0x1a206800034000a3d [(58,0x400000000000000,.c 0 0x804a0000100000828 0x22288800044000410 0xa60280001400003d)]
private def orbs_9b : List (Nat × Nat × D1Cert) := [(25,0x400002000000,d9b_0),(22,0x280001400000,d9b_1),(8,0x100,d9b_2),(62,0x44000000000000000,d9b_3),(69,0x300000000000000000,d9b_4),(13,0x2400012000,d9b_5),(14,0x4800024000,d9b_6),(6,0xc0,d9b_7),(18,0x180000c0000,d9b_8),(21,0x140000a00000,d9b_9),(1,0x2,d9b_10),(56,0x140000000000000,d9b_11),(12,0x1200009000,d9b_12),(0,0x1,d9b_13)]
set_option maxHeartbeats 8000000 in
private lemma modes_9b_ok : checkModesOk5 l4_9b cands_9b modes_9b badCols_9b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_9b_ok : checkVmCompatOk cands_9b 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0xc0000e0000700c 0x300007000038030 0x1c000380001c0001 0xfe0007c0003e001c2 0x10610184100c208000 0x638e0e08a070450650 0x248052100290801000 0x5934a4a10525082a84 0x7e5bf94249ca124d2b compat_9b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_9b_ok : checkCandsComplete l4_9b cands_9b = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_9b_ok : checkAutsOk5 l4_9b cands_9b auts_9b orbs_9b = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_9b_nodup : cands_9b.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_9b_ok : chkMode_9b 0 (0x7fffeefdff77efffff - (0x7fffeefdff77efffff &&& foldOrbsD1 orbs_9b 0)) 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c = true := by decide
set_option maxHeartbeats 8000000 in
private lemma init_inv_9b_ok : checkInitInv cands_9b auts_9b 0x7fffeefdff77efffff = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_0_ch0_ok : checkD1OrbsG chkMode_9b compat_9b 0 0x22a0810c06010430 0x88aa008c1001080c 0x1a646800034000e3c (1 <<< 25) 0x71bfeebdfe340dbefd d9b_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_0_ch1_ok : checkD1OrbsG chkMode_9b compat_9b 0 0x22a0810c06010430 0x88aa008c1001080c 0x1a646800034000e3c (1 <<< 25) 0x71a7ee95da340dbefd d9b_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb9b_0_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 25) 0x71bfeebdfe340dbefd d9b_0 = true := by
  unfold d9b_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb9b_0_ch0_ok ?_
  rw [show peelOrbsC 0x71bfeebdfe340dbefd d9b_0_ch0 = 0x71a7ee95da340dbefd by decide]
  exact orb9b_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb9b_1_ch0_ok : checkChG chkMode_9b compat_9b 0 0xc54a000a100006902 0x202a88002804406408 0x246e0ca18404020522 (1 <<< 22) 0x7c7feeb5ff040affbf 6 d9b_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_1_ch1_ok : checkChG chkMode_9b compat_9b 0 0xc54a000a100006902 0x202a88002804406408 0x246e0ca18404020522 (1 <<< 22) 0x7c7faeb5bf040afdbf 6 d9b_1_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_1_ch2_ok : checkChG chkMode_9b compat_9b 0 0xc54a000a100006902 0x202a88002804406408 0x246e0ca18404020522 (1 <<< 22) 0x7c7eacb1ad0402fd3b 6 d9b_1_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb9b_1_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 22) 0x7c7feeb5ff040affbf d9b_1 = true := by
  unfold d9b_1; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb9b_1_ch0_ok ?_
  rw [show peelCh 0x7c7feeb5ff040affbf d9b_1_ch0 = 0x7c7faeb5bf040afdbf by decide]
  refine checkChG_append_of orb9b_1_ch1_ok ?_
  rw [show peelCh 0x7c7faeb5bf040afdbf d9b_1_ch1 = 0x7c7eacb1ad0402fd3b by decide]
  exact orb9b_1_ch2_ok
set_option maxHeartbeats 12000000 in
private lemma orb9b_2_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 8) 0x71bfee95ff74aff215 d9b_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_3_ch0_ok : checkD1OrbsG chkMode_9b compat_9b 0 0x114e4000920004808 0x604a88008840044400 0x610e4c000260001659 (1 <<< 62) 0x619eee91ff748ffefd d9b_3_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_3_ch1_ok : checkD1OrbsG chkMode_9b compat_9b 0 0x114e4000920004808 0x604a88008840044400 0x610e4c000260001659 (1 <<< 62) 0x619eec909b6484dedd d9b_3_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb9b_3_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 62) 0x619eee91ff748ffefd d9b_3 = true := by
  unfold d9b_3; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb9b_3_ch0_ok ?_
  rw [show peelOrbsC 0x619eee91ff748ffefd d9b_3_ch0 = 0x619eec909b6484dedd by decide]
  exact orb9b_3_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb9b_4_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 69) 0x1935a495ff24affaff d9b_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_5_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 13) 0x4bbf6e95fa50a78efb d9b_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_6_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 14) 0x4bbf2e95d234ac8ef7 d9b_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_7_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 6) 0x483fee959374ac982f d9b_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_8_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 18) 0x4bb3ee951304a09e3f d9b_8 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_9_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 21) 0x4b9fee901370001e3f d9b_9 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_10_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 1) 0x41bfee801374009e3c d9b_10 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_11_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 56) 0x4bbcee800374001e1d d9b_11 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_12_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 12) 0x4bbeae801164008e3d d9b_12 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9b_13_ok : checkD1Cert chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c (1 <<< 0) 0x4ba6ae800174000e3c d9b_13 = true := by decide
private lemma orbs_9b_ok : checkOrbsG5 chkMode_9b compat_9b 0 0x832a0810104080030 0xa88aa000150000c0c 0x1a646800034000a3c 0x7fffeefdff77efffff orbs_9b = true := by
  unfold orbs_9b
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffeefdff77efffff - (1 <<< 25)) &&& compat_9b 25 = 0x71bfeebdfe340dbefd by decide]; exact orb9b_0_ok
  rw [show 0x7fffeefdff77efffff - (0x7fffeefdff77efffff &&& 0x400002000000) = 0x7fffeebdff75efffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffeebdff75efffff - (1 <<< 22)) &&& compat_9b 22 = 0x7c7feeb5ff040affbf by decide]; exact orb9b_1_ok
  rw [show 0x7fffeebdff75efffff - (0x7fffeebdff75efffff &&& 0x280001400000) = 0x7fffee95ff74afffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffee95ff74afffff - (1 <<< 8)) &&& compat_9b 8 = 0x71bfee95ff74aff215 by decide]; exact orb9b_2_ok
  rw [show 0x7fffee95ff74afffff - (0x7fffee95ff74afffff &&& 0x100) = 0x7fffee95ff74affeff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffee95ff74affeff - (1 <<< 62)) &&& compat_9b 62 = 0x619eee91ff748ffefd by decide]; exact orb9b_3_ok
  rw [show 0x7fffee95ff74affeff - (0x7fffee95ff74affeff &&& 0x44000000000000000) = 0x7bbfee95ff74affeff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7bbfee95ff74affeff - (1 <<< 69)) &&& compat_9b 69 = 0x1935a495ff24affaff by decide]; exact orb9b_4_ok
  rw [show 0x7bbfee95ff74affeff - (0x7bbfee95ff74affeff &&& 0x300000000000000000) = 0x4bbfee95ff74affeff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee95ff74affeff - (1 <<< 13)) &&& compat_9b 13 = 0x4bbf6e95fa50a78efb by decide]; exact orb9b_5_ok
  rw [show 0x4bbfee95ff74affeff - (0x4bbfee95ff74affeff &&& 0x2400012000) = 0x4bbfee95db74aedeff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee95db74aedeff - (1 <<< 14)) &&& compat_9b 14 = 0x4bbf2e95d234ac8ef7 by decide]; exact orb9b_6_ok
  rw [show 0x4bbfee95db74aedeff - (0x4bbfee95db74aedeff &&& 0x4800024000) = 0x4bbfee959374ac9eff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee959374ac9eff - (1 <<< 6)) &&& compat_9b 6 = 0x483fee959374ac982f by decide]; exact orb9b_7_ok
  rw [show 0x4bbfee959374ac9eff - (0x4bbfee959374ac9eff &&& 0xc0) = 0x4bbfee959374ac9e3f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee959374ac9e3f - (1 <<< 18)) &&& compat_9b 18 = 0x4bb3ee951304a09e3f by decide]; exact orb9b_8_ok
  rw [show 0x4bbfee959374ac9e3f - (0x4bbfee959374ac9e3f &&& 0x180000c0000) = 0x4bbfee941374a09e3f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee941374a09e3f - (1 <<< 21)) &&& compat_9b 21 = 0x4b9fee901370001e3f by decide]; exact orb9b_9_ok
  rw [show 0x4bbfee941374a09e3f - (0x4bbfee941374a09e3f &&& 0x140000a00000) = 0x4bbfee801374009e3f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee801374009e3f - (1 <<< 1)) &&& compat_9b 1 = 0x41bfee801374009e3c by decide]; exact orb9b_10_ok
  rw [show 0x4bbfee801374009e3f - (0x4bbfee801374009e3f &&& 0x2) = 0x4bbfee801374009e3d by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbfee801374009e3d - (1 <<< 56)) &&& compat_9b 56 = 0x4bbcee800374001e1d by decide]; exact orb9b_11_ok
  rw [show 0x4bbfee801374009e3d - (0x4bbfee801374009e3d &&& 0x140000000000000) = 0x4bbeae801374009e3d by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbeae801374009e3d - (1 <<< 12)) &&& compat_9b 12 = 0x4bbeae801164008e3d by decide]; exact orb9b_12_ok
  rw [show 0x4bbeae801374009e3d - (0x4bbeae801374009e3d &&& 0x1200009000) = 0x4bbeae800174000e3d by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x4bbeae800174000e3d - (1 <<< 0)) &&& compat_9b 0 = 0x4ba6ae800174000e3c by decide]; exact orb9b_13_ok
  rw [show 0x4bbeae800174000e3d - (0x4bbeae800174000e3d &&& 0x1) = 0x4bbeae800174000e3c by decide]
  rfl
private lemma solve_cls_9b {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_9b)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_init : ∀ u < cands_9b.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_9b.getD u 0) → (0x7fffeefdff77efffff).testBit u = true) : False :=
  solve_class_of_orbs5_gen modes_9b_ok vm_9b_ok comp_9b_ok auts_9b_ok cands_9b_nodup
    init_inv_9b_ok orbs_9b_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 hS_init (Or.inl root_9b_ok)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd2 ha2 hpm9
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero (by rw [hd2]; decide))
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw1
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd2
  have ha := (hasAll2_iff_of_masks hcid hL4_eq).mp ha2
  have hcase : cid = 9 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) == 2 && maskHasAll2 (n45TargetMasks c)) || c == 9) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hd, ha, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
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
  have hnd9 : (n45TargetMasks 9).Nodup := by decide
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
  have hdeg9 : ∀ v : Fin 13, ((mapFam σ L).filter fun a => a.card = 4 ∧ v ∈ a).card = maskDeg (n45TargetMasks 9) v.1 :=
    deg4_eq_maskDeg hnd9 hL4_eq
  have hblk_deg1 : ∀ b' ∈ (mapFam σ L).filter (fun b => b.card = 4),
      (b'.filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card =
      ((List.range 13).filter fun k => (blkMask b').testBit k && maskDeg (n45TargetMasks 9) k == 1).length := by
    intro b' _
    have himg : ((b'.filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).image Fin.val) =
        ((List.range 13).filter fun k => (blkMask b').testBit k && maskDeg (n45TargetMasks 9) k == 1).toFinset := by
      ext k; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨v, ⟨hvb, hv1⟩, rfl⟩; exact ⟨v.2, by rw [blkMask_testBit]; simp [v.2, hvb], (hdeg9 v).symm.trans hv1⟩
      · rintro ⟨hk, hbit, hd1⟩; rw [blkMask_testBit] at hbit; simp only [hk, exists_true_left, decide_eq_true_eq] at hbit
        exact ⟨⟨k, hk⟩, ⟨hbit, (hdeg9 ⟨k, hk⟩).trans hd1⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hpm9_iff : ∀ t ∈ L, t.card = 3 →
      (((∃ u ∈ t, d4 u = 0) ∧
        (∃ v ∈ t, d4 v = 1 ∧ ∃ b ∈ L, b.card = 4 ∧ v ∈ b ∧ (b.filter fun x => d4 x = 1).card = 2) ∧
        (∃ w ∈ t, ∃ b ∈ L, b.card = 4 ∧ w ∈ b ∧ ∀ x ∈ b, 2 ≤ d4 x)) ↔
       ((blkMask (mapBlk σ t) &&& 0x1000) ≠ 0 ∧ (blkMask (mapBlk σ t) &&& 0x000c) ≠ 0 ∧ (blkMask (mapBlk σ t) &&& 0x0542) ≠ 0)) := by
    intro t htL ht3
    have hbit_ne : ∀ (S : Block13) (sm : Nat), blkMask S = sm → ((blkMask (mapBlk σ t) &&& sm) ≠ 0 ↔ ∃ v ∈ t, σ v ∈ S) := by
      intro S sm hSm
      rw [← hSm, ← blkMask_inter]; constructor
      · intro hne
        have hne_s : (mapBlk σ t ∩ S).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          exact hne (by rw [hem]; decide)
        obtain ⟨y, hy⟩ := hne_s; obtain ⟨v, hv, rfl⟩ := mem_map.mp (mem_inter.mp hy).1
        exact ⟨v, hv, (mem_inter.mp hy).2⟩
      · rintro ⟨v, hv, hvS⟩ h0
        have := congrArg (fun n => n.testBit (σ v).1) h0
        rw [blkMask_testBit, Nat.zero_testBit] at this
        have hmem : σ v ∈ mapBlk σ t ∩ S := mem_inter.mpr ⟨mem_map.mpr ⟨v, hv, rfl⟩, hvS⟩
        simp [(σ v).2, hmem] at this
    rw [hbit_ne {12} 0x1000 (by decide), hbit_ne {2, 3} 0x000c (by decide), hbit_ne {1, 6, 8, 10} 0x0542 (by decide)]
    have h1 : (∃ u ∈ t, d4 u = 0) ↔ (∃ v ∈ t, σ v ∈ ({12} : Block13)) := by
      refine exists_congr fun u => and_congr_right fun _ => ?_
      change (L.filter fun a => a.card = 4 ∧ u ∈ a).card = 0 ↔ _
      rw [hdeg_map u, hdeg9 (σ u)]
      exact (by decide : ∀ y : Fin 13, maskDeg (n45TargetMasks 9) y.1 = 0 ↔ y ∈ ({12} : Block13)) (σ u)
    have h2 : (∃ v ∈ t, d4 v = 1 ∧ ∃ b ∈ L, b.card = 4 ∧ v ∈ b ∧ (b.filter fun x => d4 x = 1).card = 2) ↔
        (∃ v ∈ t, σ v ∈ ({2, 3} : Block13)) := by
      refine exists_congr fun v => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨hv1, b, hbL, hbc4, hvb, h2c⟩
        have hb'4 : mapBlk σ b ∈ (mapFam σ L).filter (fun b => b.card = 4) :=
          mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by rw [mapBlk_card]; exact hbc4⟩
        have hbm : blkMask (mapBlk σ b) ∈ n45TargetMasks 9 := (hL4_eq _).mp ⟨mapBlk σ b, hb'4, rfl⟩
        have h2c' : ((mapBlk σ b).filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card = 2 := by
          have hfeq : (mapBlk σ b).filter (fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1) =
              (b.filter fun x => d4 x = 1).map σ.toEmbedding := by
            ext y; obtain ⟨x, rfl⟩ := σ.surjective y
            simp only [mem_filter, mapBlk, mem_map, Equiv.toEmbedding_apply]
            constructor
            · rintro ⟨⟨x', hx', hxx⟩, hx1⟩; obtain rfl := (σ.injective hxx).symm
              exact ⟨x, ⟨hx', (hdeg_map x).trans hx1⟩, rfl⟩
            · rintro ⟨x', ⟨hx', hx1⟩, hxx⟩; obtain rfl := (σ.injective hxx).symm
              exact ⟨⟨x, hx', rfl⟩, (hdeg_map x).symm.trans hx1⟩
          rw [hfeq, Finset.card_map]; exact h2c
        rw [hblk_deg1 _ hb'4] at h2c'
        have hbm_eq : blkMask (mapBlk σ b) = 0xf := by
          have hall : (n45TargetMasks 9).all (fun m =>
            (((List.range 13).filter fun k => m.testBit k && maskDeg (n45TargetMasks 9) k == 1).length != 2) || m == 0xf) = true := by decide
          have := List.all_eq_true.mp hall _ hbm
          simp [h2c'] at this; exact this
        have hvb' : (blkMask (mapBlk σ b)).testBit (σ v).1 = true := by
          rw [blkMask_testBit]; simp [(σ v).2]; exact mem_map.mpr ⟨v, hvb, rfl⟩
        rw [hbm_eq] at hvb'
        have hv1' : maskDeg (n45TargetMasks 9) (σ v).1 = 1 := by
          rw [← hdeg9 (σ v), ← hdeg_map v]; exact hv1
        exact (by decide : ∀ y : Fin 13, (0xf : Nat).testBit y.1 = true → maskDeg (n45TargetMasks 9) y.1 = 1 → y ∈ ({2, 3} : Block13)) (σ v) hvb' hv1'
      · intro hv23
        have hv1 : d4 v = 1 := by
          change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1
          rw [hdeg_map v, hdeg9 (σ v)]
          exact (by decide : ∀ y : Fin 13, y ∈ ({2, 3} : Block13) → maskDeg (n45TargetMasks 9) y.1 = 1) (σ v) hv23
        obtain ⟨b', hb'4, hbm⟩ := (hL4_eq 0xf).mpr (by decide)
        obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4
        obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
        have hvb' : σ v ∈ mapBlk σ b := by
          have hbit : (blkMask (mapBlk σ b)).testBit (σ v).1 = true := by
            rw [hbm]; exact (by decide : ∀ y : Fin 13, y ∈ ({2, 3} : Block13) → (0xf : Nat).testBit y.1 = true) (σ v) hv23
          rw [blkMask_testBit] at hbit; simpa [(σ v).2] using hbit
        obtain ⟨u, hub, huv⟩ := mem_map.mp hvb'; obtain rfl := σ.injective huv
        refine ⟨hv1, b, hbL, by simpa [mapBlk_card] using hb'c4, hub, ?_⟩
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
    have h3 : (∃ w ∈ t, ∃ b ∈ L, b.card = 4 ∧ w ∈ b ∧ ∀ x ∈ b, 2 ≤ d4 x) ↔
        (∃ w ∈ t, σ w ∈ ({1, 6, 8, 10} : Block13)) := by
      refine exists_congr fun w => and_congr_right fun _ => ?_
      constructor
      · rintro ⟨b, hbL, hbc4, hwb, hall2⟩
        have hb'4 : mapBlk σ b ∈ (mapFam σ L).filter (fun b => b.card = 4) :=
          mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by rw [mapBlk_card]; exact hbc4⟩
        have hbm : blkMask (mapBlk σ b) ∈ n45TargetMasks 9 := (hL4_eq _).mp ⟨mapBlk σ b, hb'4, rfl⟩
        have hbm_all2 : (List.range 13).all (fun k => !(blkMask (mapBlk σ b)).testBit k || 2 ≤ maskDeg (n45TargetMasks 9) k) = true := by
          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          intro k hk; by_cases hb : (blkMask (mapBlk σ b)).testBit k = true
          · right; rw [blkMask_testBit] at hb; simp only [hk, exists_true_left, decide_eq_true_eq] at hb
            obtain ⟨x, hxb, hxk⟩ := mem_map.mp hb
            have := hall2 x hxb; change 2 ≤ (L.filter fun a => a.card = 4 ∧ x ∈ a).card at this
            rw [hdeg_map x, show σ x = ⟨k, hk⟩ from hxk, hdeg9 ⟨k, hk⟩] at this; exact this
          · left; exact Bool.eq_false_iff.mpr hb
        have hbm_eq : blkMask (mapBlk σ b) = 0x542 := by
          have hall : (n45TargetMasks 9).all (fun m =>
            !((List.range 13).all fun k => !m.testBit k || 2 ≤ maskDeg (n45TargetMasks 9) k) || m == 0x542) = true := by decide
          have := List.all_eq_true.mp hall _ hbm
          simp [hbm_all2] at this; exact this
        have hwb' : (blkMask (mapBlk σ b)).testBit (σ w).1 = true := by
          rw [blkMask_testBit]; simp [(σ w).2]; exact mem_map.mpr ⟨w, hwb, rfl⟩
        rw [hbm_eq] at hwb'
        exact (by decide : ∀ y : Fin 13, (0x542 : Nat).testBit y.1 = true → y ∈ ({1, 6, 8, 10} : Block13)) (σ w) hwb'
      · intro hw
        obtain ⟨b', hb'4, hbm⟩ := (hL4_eq 0x542).mpr (by decide)
        obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4
        obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
        have hwb' : σ w ∈ mapBlk σ b := by
          have hbit : (blkMask (mapBlk σ b)).testBit (σ w).1 = true := by
            rw [hbm]; exact (by decide : ∀ y : Fin 13, y ∈ ({1, 6, 8, 10} : Block13) → (0x542 : Nat).testBit y.1 = true) (σ w) hw
          rw [blkMask_testBit] at hbit; simpa [(σ w).2] using hbit
        obtain ⟨u, hub, huv⟩ := mem_map.mp hwb'; obtain rfl := σ.injective huv
        refine ⟨b, hbL, by simpa [mapBlk_card] using hb'c4, hub, fun x hx => ?_⟩
        change 2 ≤ (L.filter fun a => a.card = 4 ∧ x ∈ a).card
        rw [hdeg_map x, hdeg9 (σ x)]
        have hbit : (0x542 : Nat).testBit (σ x).1 = true := by
          rw [← hbm, blkMask_testBit]; simp [(σ x).2]; exact mem_map.mpr ⟨x, hx, rfl⟩
        exact (by decide : ∀ y : Fin 13, (0x542 : Nat).testBit y.1 = true → 2 ≤ maskDeg (n45TargetMasks 9) y.1) (σ x) hbit
    rw [h1, h2, h3]
  refine False.elim (solve_cls_9b hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7 fun u hul hu3 => ?_)
  obtain ⟨b', hb'3, hbm⟩ := hu3
  obtain ⟨hb'L, hb'c3⟩ := mem_filter.mp hb'3
  obtain ⟨t, htL, rfl⟩ := mem_image.mp hb'L
  have ht3 : t.card = 3 := by simpa [mapBlk_card] using hb'c3
  have hnot_bits : ¬ ((blkMask (mapBlk σ t) &&& 0x1000) ≠ 0 ∧ (blkMask (mapBlk σ t) &&& 0x000c) ≠ 0 ∧ (blkMask (mapBlk σ t) &&& 0x0542) ≠ 0) :=
    fun hb => hpm9 ⟨t, htL, ht3, (hpm9_iff t htL ht3).mpr hb⟩
  have hall2 : (List.range cands_9b.length).all (fun i =>
    let m := cands_9b.getD i 0
    ((m &&& 0x1000) != 0 && (m &&& 0x000c) != 0 && (m &&& 0x0542) != 0) ||
    (0x7fffeefdff77efffff : Nat).testBit i) = true := by decide
  have h := List.all_eq_true.mp hall2 u (List.mem_range.mpr hul)
  rw [← hbm] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | hok
  · exact absurd ⟨h1, h2, h3⟩ hnot_bits
  · exact hok

end
