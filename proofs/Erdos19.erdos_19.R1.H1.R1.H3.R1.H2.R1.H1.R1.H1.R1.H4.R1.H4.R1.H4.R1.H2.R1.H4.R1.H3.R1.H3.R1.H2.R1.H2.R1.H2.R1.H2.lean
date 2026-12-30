import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H2.R1.H2`
(isomorphism classes `['0']`) via finite orbit-reduced 7-coloring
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

private def l4_0 : List Nat := [0xf,0xf0,0x311,0xc21,0x1412]
private def cands_0 : List Nat := [0x1041,0x1081,0x122,0x222,0x142,0x242,0x842,0x182,0x282,0x882,0x902,0xa02,0x814,0x124,0x224,0x1024,0x144,0x244,0x444,0x844,0x1044,0x184,0x284,0x484,0x884,0x1084,0x504,0x904,0x1104,0x604,0xa04,0x1204,0x1804,0x818,0x128,0x228,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x508,0x908,0x1108,0x608,0xa08,0x1208,0x1808,0x1120,0x1220,0x540,0x940,0x1140,0x640,0xa40,0x1240,0x1840,0x580,0x980,0x1180,0x680,0xa80,0x1280,0x1880,0x1900,0x1a00]
private def compat_0 (i : Nat) : Nat := (if i < 36 then (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xff9bfffdffffeffffc else 0xcdffffbffffdfffffc) else (if i < 3 then 0xffffbffffbffffdb63 else 0xffff7ffff7ffffb6d3)) else (if i < 6 then (if i < 5 then 0xfff8ffffdffffefb0b else 0xffc7ffffbffffdf687) else (if i < 7 then 0xffadfffefffff7f18f else (if i < 8 then 0xfc7ffffbffffdff86b else 0xe3fffff7ffffbff457)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0xd6ffffdffffefff03f else 0xbefdfefffff7fff12b) else (if i < 12 then 0x77eff7ffffbffff097 else 0xfffffffffcb6f7efff)) else (if i < 15 then (if i < 14 then 0xffffbffffbe3de1ffb else 0xffff7ffff71fbd1ff7) else (if i < 16 then 0xffff3fffee6def1fff else (if i < 17 then 0xfff8ffffdfe3c0dfef else 0xffc7ffffbf1fa0bfdf))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0xfff6ffff7fdb60ffff else 0xffadfffefeb6e0efbf) else (if i < 21 then 0xff9bfffdfe6de07ffe else 0xfc7ffffbffe01edf7f)) else (if i < 24 then (if i < 23 then 0xe3fffff7ff1c1dbeff else 0xfb7fffefffd81bffff) else (if i < 25 then 0xd6ffffdffeb417edff else (if i < 26 then 0xcdffffbffe6c0f7ffd else 0xff7eff7fffc35adfff)))) else (if i < 31 then (if i < 29 then (if i < 28 then 0xbefdfefffea2d6cbff else 0xbdfbbdfffe61ce5fff) else (if i < 30 then 0xfbf7fbffff1b39bfff else 0x77eff7fffe16b5a7ff)) else (if i < 33 then (if i < 32 then 0x6fdf6ffffe0dad3fff else 0x1fbfdffffe24e76fff) else (if i < 34 then 0xffffd6defdffffefff else (if i < 35 then 0xffffbc7bc3ffffdffb else 0xffff63f7a3ffffbff7)))))) else (if i < 54 then (if i < 45 then (if i < 40 then (if i < 38 then (if i < 37 then 0xffff0dbde3ffff7fff else 0xfff8fc781bfffeffef) else (if i < 39 then 0xffc7e3f417fffdffdf else 0xfff6fb6c1ffffbffff)) else (if i < 42 then (if i < 41 then 0xffadd6dc1dfff7ffbf else 0xff9bcdbc0fffeffffe) else (if i < 43 then 0xfc7ffc03dbffdfff7f else (if i < 44 then 0xe3ffe383b7ffbffeff else 0xfb7ffb037fff7fffff)))) else (if i < 49 then (if i < 47 then (if i < 46 then 0xd6ffd682fdfefffdff else 0xcdffcd81effdfffffd) else (if i < 48 then 0xff7ef86b5bfbffffff else 0xbefdd45ad9f7fffbff)) else (if i < 51 then (if i < 50 then 0xbdfb8c39cbefffffff else 0xfbf7e36737dfffffff) else (if i < 52 then 0x77efc2d6b5bffff7ff else (if i < 53 then 0x6fdf41b5a77fffffff else 0x1fbfc49cecffffffff))))) else (if i < 63 then (if i < 58 then (if i < 56 then (if i < 55 then 0xbdfb3dffebefff5ffb else 0x6fdf2fffe77fff3ff7) else (if i < 57 then 0xff70ff7f5ffbfaffef else 0xbea8fefedff7f6fbaf)) else (if i < 60 then (if i < 59 then 0xbd98bdfddfefeeffee else 0xfbc6fbff3fdff9ffdf) else (if i < 61 then 0x7785f7febfbff5f79f else (if i < 62 then 0x6f836ffdbf7fedffde else 0x1f89dffcfeffe7ffbe)))) else (if i < 67 then (if i < 65 then (if i < 64 then 0xf87eff6bfffb5fff7f else 0x947dfedbfff6dff97f) else (if i < 66 then 0x8c7bbdbbffeddfff7d else 0xe377fbe7ffdf3ffeff)) else (if i < 69 then (if i < 68 then 0x42eff7d7ffbebff4ff else 0x41df6fb7ff7dbffefd) else (if i < 70 then 0x4bfdf9ffefcfffdfd else (if i < 71 then 0x1cb99cfffee7fffbff else 0x78f47fffe3ffff7ff)))))))
private def modes_0 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,4]]
private def badCols_0 : List (List Nat) := [[0x3fffffffffffffffff,0xdfbfdf8c6efc637dbf,0xeddbedb19f6d8cfe4f,0xf6edf6d293b6949fff,0x0,0x0,0x0],[0x3fffffffffffff,0x3fffc07ffe03fff3ff,0xdfbfdf8c6efc637dbf,0xeddbedb19f6d8cfe4f,0xf6edf6d293b6949fff,0x0,0x0]]
private def auts_0 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,9,8,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,9,8,10,11,12],[0,1,3,2,4,5,7,6,8,9,10,11,12],[0,1,3,2,4,5,7,6,9,8,10,11,12],[4,5,6,7,0,1,2,3,8,9,10,12,11],[4,5,6,7,0,1,2,3,9,8,10,12,11],[4,5,6,7,0,1,3,2,8,9,10,12,11],[4,5,6,7,0,1,3,2,9,8,10,12,11],[4,5,7,6,0,1,2,3,8,9,10,12,11],[4,5,7,6,0,1,2,3,9,8,10,12,11],[4,5,7,6,0,1,3,2,8,9,10,12,11]]
private def chkMode_0 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0x200001000 0xc0001c0000e00c 0x7f0003e0001f0071 0x3f80007c0003e00382 0x43874384241c212494 0x9c389c0848e0424928 0x48904908024840000 0xe95229210349081e40 0xf264f2421192108003 badCols_0 m U b0 b1 b2
private def c0_0 : Cert := .ds 0x1eb5dc670ec360980f [(66,.ds 0x22a859261281d [(18,.ds 0x92 [(24,.dc 0x5d52247ce7254370580d),(35,.dc 0x5d51f3d4e7198370580d)]),(35,.ds 0x855854e91c398c42705e13827 [(56,.c 0 0x240001000001081204 0x20010008100000c0 0x40100400850081846)]),(56,.dc 0x1c75d5273989d1945f0540d)]),(44,.s 0 0x200001001061404290 0x10100001044490a 0x210010106004189e [(67,.ds 0x21e719875891c3bc9a0f432 [(3,.dc 0x871eb71566488e60ec250780d)]),(19,.c 0 0x1100010484908 0x2101001800404280 0x200100001830000b1e),(6,.c 0 0x2001100001405044 0x1001070404180 0x20210000186104108e),(35,.ds 0x11f [(11,.c 0 0x1100010440800 0x2101000801401080 0x200100100831001816)])]),(29,.s 0 0x280101409001080240 0xa001080010001180 0x28a100008021001296 [(11,.ds 0x8b5753085e [(35,.dc 0x7f9eb4fd1e39c6617c3b)]),(3,.s 1 0x1488030000018 0xa0004810000012d0 0xa000008011081088 [(1,.dc 0x21f7e5e97195f39c660f00e)]),(35,.s 1 0x1008030001184 0x200100400010000352 0x200100408801081096 [(67,.c 0 0x8101000800081040 0x82001008010000080 0x88100408830001016)])]),(18,.ds 0x92 [(24,.c 1 0x40001004098e 0x40818010001d0 0x548080004405e),(3,.c 1 0x548001004001a 0xa0004810000012d0 0xa00100004044108a),(69,.c 0 0x208001001040444800 0x5080810404150 0xa0040018400018d4),(63,.ds 0x7f827 [(43,.dc 0x15d1784a),(50,.c 1 0x4400050401116 0x80000001000440b40 0x80001400040045816)])]),(63,.s 0 0x200001008011404b08 0x2001400040405016 0x800040185008195e [(67,.c 0 0x8001401800084048 0x82001008010000000 0x8800400881000501e),(43,.c 1 0x20000008801000081e 0x81041081250 0x20000100804108500e),(50,.c 1 0x40005008190e 0x200004001011000350 0x20000540000148501e)]),(3,.s 0 0x200005088011000240 0x82101001040400090 0x8010448105048105a [(23,.ds 0xba [(9,.c 0 0x4001050880200 0x2001480040080010 0x210500801000120a),(69,.c 0 0x40010400810d0 0x2001080050800000 0x202105008000801098),(39,.c 0 0x80000481050080040 0x82001000040800090 0x200108801080100a)])]),(69,.s 0 0x40090404850c4 0x200100080850404110 0x202105008800801094 [(11,.c 0 0x1009010c04800 0x202101000800404090 0x200104088810081814)]),(56,.c 0 0x80101001001c04b00 0x20050808104040c0 0x80104480850081b46)]
private def c0_1 : Cert := .s 0 0x40011000600a40d4 0x8001024010824829 0x10810002806084089d [(59,.ds 0x779261944e09415 [(24,.c 0 0x801021001000084 0x100001100010000850 0xc8001008100048cd),(30,.s 1 0x108000020050000091 0x10400010100080025c 0xc00112004080008d [(35,.c 0 0x4801100010800240 0x108001000800000010 0x8800020850000285)]),(35,.c 0 0x48011000000810c4 0x100001000810000210 0x8800020810801a85)]),(60,.s 1 0x1004100010800094 0x8000021801001299 0x900110080080500d [(39,.s 0 0x9000009801004280 0x1000830804001 0x109001001020801095 [(3,.dc 0x88dfd7913e488e60f42307805)]),(29,.c 0 0x8101021801001208 0x101001100010000010 0x910010083000108d),(18,.dc 0x2277e5e161d1d25c6607806)]),(50,.s 1 0x80040010500010b0 0x400002000188007d 0x800102104182508d [(11,.dc 0x7fdf765923318931683c05806),(9,.dc 0x7dc9e24c4b),(18,.c 0 0x40010410010d4 0x100001000051040020 0x10c00502000004509d)]),(35,.s 1 0x100001100030000870 0x100000028040041295 0x1208510818e5 [(17,.c 1 0x100010001895 0xc0000288018002d0 0xc001100800821045),(23,.c 1 0x10200400010b5 0x4000008010800a70 0x28850081a85),(62,.ds 0 [(56,.c 1 0x10000700010a4 0x4000100010000a20 0x841001a84)])]),(24,.s 0 0xc001121001024009 0x10040300240b4 0x10c10010802004009d [(6,.ds 0xd807 [(3,.s 0 0x1005021060040 0x108000024001000081 0x8001128030060089 [(56,.c 0 0x100101100000000040 0x1005030020080 0x100100021021020089)])]),(11,.ds 0x5e [(62,.c 1 0x10000000c011000814 0x104000101020040090 0x100d021064084)])]),(9,.ds 0x1f7488921944a [(19,.s 1 0x8001104030004029 0x2c010800234 0x800010000088401d [(36,.ds 0x123 [(39,.c 0 0x8001001000084028 0x100001008010004210 0x800000803080022d)])]),(44,.c 0 0x100101001000061210 0x1024070024020 0x10410012006000501d)]),(12,.ds 0x65 [(18,.dc 0x4989609415),(36,.ds 0x126 [(2,.dc 0x89dfe7193f3b4ba19c5e05405)])]),(36,.ds 0x126 [(2,.dc 0x89dfe7193f3b4bd25c5e05405)])]
private def c0_2 : Cert := .s 1 0x800190004851001830 0x142501000402b 0x11910008010a501b [(6,.s 0 0x914018000640c0 0x20010100c011024008 0x24019002980104108d [(30,.ds 0x3dc0f [(3,.c 0 0x20010040904004004a 0x10024050000080 0x24011102c00004008b),(69,.dc 0x8aa177193a3d4920f437)]),(1,.c 0 0x181001801025040 0x40011024010024080 0x4018000981104100e)]),(69,.ds 0x8ad3b49893 [(41,.ds 0x71dbf6154e47cf63883e09016 [(19,.c 0 0x200001000010000828 0x181020800004090 0x4018000081008483c),(60,.c 0 0x200181000800044008 0x1001000010000090 0x4118002081000500c)]),(2,.s 0 0x240001008000045001 0x191005810004020 0x411900018400a1005 [(11,.c 0 0x2000910018000e4000 0x10100c010024800 0x401900098000c1805)]),(7,.ds 0x3e [(56,.s 0 0x240001000040024001 0x900058500a50a0 0x40191001800081889 [(60,.dc 0x79075)])])]),(9,.s 0 0x11900298400e0200 0x10010040500a402b 0x4019100180004501f [(62,.c 1 0x140401000102e 0x19000d810040230 0x19040184002501e),(46,.dc 0x615772487619c2605c05)]),(39,.ds 0x4ed2630c3e [(2,.c 0 0x910098010a5000 0x1001400050024822 0x45090401841081807),(46,.ds 0x6197447cf53887619c3f0901e [(71,.c 0 0x400014000000a4010 0x10080100240a0 0x40000008801001099)])]),(18,.s 0 0x140104104400a 0x900048510010b0 0x4409102080000509f [(60,.ds 0x1e4 [(24,.ds 0xc7 [(7,.c 0 0x1080401801040008 0x41010020010000080 0x4008100081100400b)])]),(11,.c 0 0x91001801005090 0x1404010044802 0x44090421800041897)]),(2,.c 0 0x41910018010a4000 0x1001404050024822 0x41190421841001807),(7,.ds 0x3e [(24,.ds 0xc3 [(46,.c 0 0x181400801004008 0x10010040100248a0 0x45180000811000829),(56,.s 0 0x44001021001024001 0x910048100240a0 0x4419002080000088b [(60,.c 0 0x1180021801004008 0x41010000010000080 0x4018100081000400b)])]),(56,.s 1 0x11024010004883 0x190425800081088 0x118100084002500b [(71,.c 0 0x10140180008400a 0x40001004010020020 0x4010002081000508b),(5,.c 0 0x4091001800084080 0x101400050005022 0x40190421840001083)])])]
private def c0_3 : Cert := .s 0 0xd0005a5800080040 0x28010008c811000320 0x28d101108021080243 [(11,.s 0 0x4001500020080085 0x191084811001010 0xc190021821001895 [(39,.c 1 0x10480030000817 0x8090489801081090 0x8081001820081087),(69,.ds 0x22e49c3f09805 [(56,.c 1 0x100a4030000885 0x90185800081000 0x81021820081085)]),(1,.ds 0x7c80e [(7,.c 0 0x91101801081000 0x40010a4030000080 0x4190021821081882)])]),(52,.s 0 0x280010008001001294 0x8d000100010080160 0xd0111000200810d7 [(3,.ds 0x7901f [(6,.dc 0x8b9c669d624f8c419c3f0c81e),(56,.ds 0x1c6 [(7,.dc 0x22e7c9a7588c6268670fc1e)])]),(56,.c 0 0x285100100001080240 0x810100000100011a4 0x200111000021001287)]),(3,.s 0 0x1029021000290 0xd001184010080040 0x20d1005010200800da [(67,.s 0 0x84000501020080050 0x8000002c010001080 0x142d0200010db [(56,.dc 0x71d77539330f832),(63,.ds 0x1ff [(39,.dc 0x7f9733b4e71983208c1f)])]),(0,.ds 0x8a9fd5d9651943f0d805 [(56,.c 1 0x1084031001009 0x5850100802c0 0x1000001001001289)]),(12,.ds 0x65 [(69,.c 1 0x1188030000018 0x80000a10000010d0 0x900012d010001088)])]),(4,.s 0 0x81001028001000301 0x89080085810081000 0x208081401820081113 [(62,.c 0 0xc080105801001000 0x8000048c811000310 0x88081009030001302),(44,.ds 0x59d22 [(35,.c 0 0x200000100801081210 0x81000020810080100 0x81001100030001013)])]),(7,.s 0 0x81001500000080062 0x81180085811001000 0x41810218210010a3 [(69,.c 0 0x200180089800081000 0x10001a48100800e0 0x1181101030001061),(39,.ds 0x4fd22 [(35,.c 0 0x40000088010810c0 0x81000400811000020 0x81001008030001083)])]),(55,.s 1 0x102c031001124 0x200000580010080360 0x810005ac001081044 [(62,.dc 0x71dbf5cd63574c713c0e),(1,.dc 0x14b30c0e),(0,.c 1 0x1080030001125 0x280000508011080360 0x28100008c001001205)]),(2,.ds 0x16 [(6,.s 0 0x80001500021000043 0x88100081811000100 0x810102d820001007 [(69,.c 0 0x8101101800001040 0x20000108c010000100 0x20810002d820001005)]),(12,.s 1 0x1000030001127 0x280100429010000320 0x28010008c800001207 [(44,.dc 0x229865f779dc159c4b)]),(63,.c 1 0x80001020031000321 0x200000409010080126 0x2800000ac801000207)]),(12,.s 0 0x2000004ad800001200 0xd000184810000160 0xd001521020001043 [(67,.ds 0x871624cd1f [(56,.dc 0x87df5719845c94d49d1e0c80e)]),(56,.ds 0x1c6 [(41,.dc 0x8b5e671d845995f5291f19c36)])])]
private def c0_4 : Cert := .s 0 0x2841001080414a0240 0x40000504211b4 0x280185008001841294 [(60,.s 0 0x209001100001c00200 0x10a0010401185 0x9180128000841085 [(46,.ds 0x1975c8c52484d [(4,.c 1 0x4400010001111 0x81408000840210 0x81000001c01101)]),(4,.s 0 0x9000128001001201 0x201004080010000112 0x208085100000841013 [(22,.c 1 0x4020010401003 0x200080128000440210 0x81100000001013)]),(1,.ds 0x1975280f [(7,.c 0 0x181008001c41000 0x51a0010400080 0x1184188011001002)]),(50,.c 1 0x4020011001185 0x200001000000c40380 0x1001020001c01005)]),(38,.s 0 0x84000500041481056 0x80000004011400381 0x81400040841397 [(69,.s 0 0x2000010000004c0101 0x4050081094 0x8081100040c011d5 [(11,.dc 0x719be610b427c5d09805),(56,.c 1 0x50401185 0x81100000c80140 0x81004040801085)]),(11,.s 0 0x1814000014c1010 0x4001004010400084 0xc180100001801895 [(1,.c 0 0xc081100000c80080 0x1004011401014 0x81800000010c1896)]),(63,.s 0 0x80001000001440301 0x80000404051401016 0x8081400040081157 [(62,.c 1 0x1404010001016 0x4000004010040300 0x80000400041441316)]),(56,.c 1 0x1004010000381 0x4000504010881046 0x80000400041481387)]),(43,.s 0 0x2000000280410a1285 0x800100a0072 0x810200408410f7 [(62,.s 0 0x4001000001820022 0x80051001094 0x1810080400612b6 [(11,.dc 0x7f9be610c72305d0f80d),(63,.c 1 0x50021036 0x81008001060220 0x81080040041016)]),(56,.s 1 0x1080010000862 0x2000000a0011001285 0x200400a18e7 [(23,.ds 0xbe [(1,.c 0 0x181020000820200 0x10800500a1084 0x180000040081ae6)])]),(11,.c 0 0x200081008001001090 0x10800100e0006 0x80800200008e1897),(63,.c 0 0x2080810080000e0240 0x1080010020032 0x8080020041081077)]),(11,.s 1 0x4108010001894 0x40004200008c0091 0x4005128000c21005 [(24,.dc 0x7d97752d3b30c9703c06),(69,.dc 0x22b4ec9e),(1,.c 0 0xc081020000ca1080 0x5100010420014 0x81841080000c1896)]),(46,.s 1 0x44080100403b0 0x4000400041081075 0x1008041461385 [(67,.ds 0x8783f [(23,.c 1 0x54000000010b5 0x84000408010800070 0x800040080100a1085)]),(23,.c 1 0x54000000010b5 0x4000408010800370 0x40080500a1385)]),(41,.ds 0x7f5845954a3dcc22e89d25835 [(1,.ds 0xf [(7,.ds 0x1c56f9673d49e1943e0dc0d [(67,.c 1 0x40200100010a2 0x811200008400c0 0x810000000e1022)]),(50,.ds 0 [(30,.dc 0x7fdbe6554f0c8250540d)])]),(50,.ds 0 [(30,.dc 0x8b5ff6f99553c3209415)])]),(63,.s 0 0x280001008041460205 0x5000010420172 0x88084000041081057 [(62,.ds 0x7dc26 [(1,.ds 0x7fdbe655863d0c2258250540d [(67,.dc 0x87dfe7c9844fc97)])])]),(1,.c 0 0x4081108000c602c0 0x80101000051420130 0x801840080410c1296),(0,.ds 0x7 [(4,.c 0 0x200081108000c60210 0x50000104a1100 0x80084100041881011)])]
private def c0_5 : Cert := .s 0 0x150a5801c25000 0x10014000404a40b4 0x8101408c850081b84 [(61,c0_0),(68,c0_1),(66,c0_2),(59,.ds 0x1fe77dbe56c9e19c36 [(30,.s 0 0x8001021040000281 0x91080810800150 0x2088904008408000d7 [(3,.s 1 0x1148001000001b 0xc0105a1000800250 0xc00110004080004b [(7,.c 0 0x204800500040800040 0x100a1050000080 0x20081142100000008b)]),(44,.s 1 0x20050000196 0x40901218000003c0 0x91001840000216 [(0,.c 0 0x200091001800000250 0x801000010000180 0x890101850000055)]),(62,.dc 0x7c9df6f9a64991e3d4ba13c25)]),(69,.c 0 0x911018004850d0 0x200801080010404104 0x20889002180080189d),(62,.ds 0x1f2589260f80f [(3,.c 0 0xc001101001c00208 0x80011080010400090 0x8c80058001080100a),(24,.ds 0xc7 [(1,.s 0 0x4081101001004010 0x8011080810004180 0x8890001801000096 [(11,.c 1 0x811000010000892 0x4010181001000094 0x4801180800004006)])])]),(3,.s 0 0x80800580010480240 0x800100a1001401090 0x81102101100120b [(23,.dc 0x68d4b488bd09c0f),(63,.dc 0x1ff56cc4)]),(44,.s 0 0x80001100010484a40 0x91021801404190 0x80890001811001a16 [(0,.c 0 0x911018004840d0 0x801000011405004 0x80890001801001b95)]),(1,.ds 0xf [(7,.ds 0x3b [(43,.dc 0xe31983e0d40d)])]),(0,.ds 0x68cbe26806 [(55,.s 1 0x1480010c00811 0x8004800000012d4 0x801000001c81085 [(8,.dc 0x2ec46),(67,.dc 0x8749b)]),(6,.c 0 0x801001001c05044 0x80011480010404100 0x88800000811001185)])]),(29,c0_3),(55,c0_4),(62,.s 0 0x4001100040c2402a 0x14084050425094 0x80115008000041bbe [(35,.s 0 0x1400041c21016 0x80101008010460b20 0x8c100408840041a96 [(44,.ds 0x162 [(24,.dc 0x3180f)])]),(24,.ds 0x61137498c610c260740d [(46,.c 0 0x101408000064908 0xc0010040100240a0 0xc10400800104099c),(63,.s 0 0x15085001024004 0x100801006492a 0xc01408c00004080e [(4,.c 1 0x1508001000401a 0x10089001040910 0x100c00006490a)])]),(46,.s 0 0x80101408000464b00 0x10040504250b4 0x8c100008040841b9c [(50,.ds 0x197 [(30,.c 0 0x101400040040200 0xc001000010800128 0xc10440004080009c)])]),(63,.s 0 0x15088000461214 0x80001005010420920 0x8c01408100000591c [(30,.c 1 0x1408c010000016 0x11081000040338 0x500c04000012e),(1,.ds 0xe [(43,.dc 0x56c2f),(52,.dc 0x7f9f24f4e72547413c230540d)])]),(36,.ds 0x125 [(39,.ds 0x13f [(4,.c 0 0x84001000010824b00 0x1081040424010 0x80000009050001b0a)])])]),(69,.s 0 0x80010210404a40c1 0x15084810421120 0x2080140ac84004508d [(60,.s 1 0x1140a0810001190 0x20000012800084018d 0x111180800c0501d [(36,.ds 0x126 [(43,.c 0 0x200101009000045010 0x9001080010004080 0x910000100080109d)])]),(11,.ds 0x15b4ccbe1d05e0fc27 [(44,.c 0 0x2001010018004e4010 0x11124010424800 0x200100100810001895),(56,.dc 0x1c547417)]),(44,.ds 0x1c558927474741983709c16 [(38,.c 0 0x101101040485050 0x20000100401044400c 0x20010000104004119d)]),(4,.s 0 0x2080010090404e5000 0x110a0000424119 0x8004025850081109 [(23,.c 0 0x20000402d0408a0000 0x100808500a1110 0x20001500c800005019)]),(56,.ds 0x1c51d016 [(23,.ds 0xba [(19,.c 0 0x2001000a1800880000 0x140848100801a4 0x20011500400000408d)])]),(23,.ds 0xba [(19,.c 0 0x20001508c800004000 0x10010100841a0 0x140a580088008d)])]),(44,.s 0 0x11200004a43c1 0x111005811425030 0x881110021841001b91 [(3,.s 0 0x801011000414a0050 0x11025010420280 0x8011002104100129b [(60,.c 0 0x101021001440200 0x1011100010400090 0x110010001004100b),(18,.c 0 0x80000101051440240 0x80010024041401090 0x1112401000104b)]),(2,.ds 0x17815 [(18,.s 0 0x80001101000444840 0x11004810404320 0x80010025841041a05 [(60,.dc 0x1e76991e1380f),(1,.ds 0x31c0d [(41,.dc 0x59d4e474f63189217c4a0dc16)])]),(1,.dc 0x2398780d)]),(18,.s 0 0x80010005841441200 0x80001020040404183 0x1011104811005863 [(4,.ds 0x26 [(38,.c 0 0x80000005011040b00 0x104041401010 0x80001100050005b03)])]),(1,.ds 0x8e40d [(67,.dc 0x21e7143f)])]),(6,.s 0 0x140100042504f 0x150a4810424080 0x8010408885100100f [(8,.s 0 0x101409000064042 0x1020050024105 0x11402c841041007 [(23,.dc 0x69d975353747cf62f46605405),(63,.dc 0x7fc16)]),(18,.s 0 0x80014210404040c1 0x15084811401000 0x801402484104508f [(67,.c 1 0x1402401000108f 0x80104258000400c0 0x800100080000504f)]),(23,.ds 0xba [(46,.c 0 0x880101408040024040 0x1004810824008 0x88010400884080108d)]),(63,.c 1 0x1408481000100b 0x800104ad041000044 0x8000102884142500f)]),(18,.s 1 0x140001000483b 0x14485800041230 0x8001508484140500b [(8,.c 0 0x1001405000044006 0x15000811004110 0x9014024841001017),(7,.c 0 0x80004481841441000 0x810100240514008a0 0x100508081000582b),(41,.ds 0x53027 [(5,.c 0 0x8001020041405200 0x80001080010444024 0x88004080840041006),(2,.c 0 0x809001000040444a00 0x800010a0011404004 0x889004020841001806)]),(2,.ds 0x17 [(35,.c 0 0x1400001440206 0x881001000050400820 0x889000400840041807)])]),(3,.ds 0x7fda356d3e398651381d03405 [(67,.c 1 0x8010020010800099 0x1440d000081092 0x800502c00082100b),(56,.c 0 0x11004210410a120a 0x10140840500a0080 0x115400000c0108b)]),(63,.ds 0x1ff [(0,.ds 0x6 [(38,.c 0 0x80001001011484b00 0x8001404000404010 0x88000004050001b05),(52,.c 0 0x800010080114a4b00 0x9011000000424030 0x89000008050001b25),(2,.ds 0x16 [(35,.c 0 0x1001408001420a00 0x80010008104a1120 0x89000400840081805)])]),(1,.s 0 0x8001029041485200 0x15080810404130 0x90140858400a1016 [(67,.dc 0x21f699954788c),(11,.dc 0x4cc9d19c5e)]),(2,.ds 0x16 [(35,.dc 0x7991f3d867)])]),(56,.ds 0x1c6 [(38,.c 0 0x80101001001c04b00 0x1404010484002 0x80100400040081b87),(50,.c 0 0x80101021001c24a00 0x10014000504a4122 0x81104400040081a87),(0,.s 0 0x11481001ca1004 0x880101000050420920 0x880110480840085a85 [(60,.dc 0x799a756c67)]),(1,.ds 0xf [(7,.dc 0x8fe1f795c756ce32783e0b40d)])]),(0,.ds 0x6 [(38,.c 0 0x80001401010484b00 0x1004000c04090 0x80000004051801b05),(52,.c 0 0x800010080114a4b00 0x1011000000c240b0 0x81000008050801b25)]),(1,.ds 0xf [(7,.c 0 0x15021801ca5080 0x88000108c050424000 0x8810140088400818a2)])]
private def c0_6 : Cert := .s 0 0x40200051060c84450 0x2000040051005004 0xc2300009021c41f14 [(51,.s 0 0x2001080480010c0202 0x40200041030c80550 0x42308001020c41456 [(3,.c 0 0x240200009021cc0650 0x2008040011080000 0x40308001030c0145a),(14,.ds 0x74 [(19,.dc 0x859ef7159d4989e1182505c0d)])]),(35,.s 1 0x40200040030c00c50 0x2000048200041204 0x42200000a21c81454 [(30,.s 0 0x200200008840040652 0x40020010250800104 0x42220050a00800456 [(56,.c 0 0x40020050240800240 0x2000040050000504 0x242120010a00800406)]),(40,.s 0 0x280100010801840200 0xc0000000031400514 0x242100040820441614 [(11,.c 0 0x240000010021c40004 0x2000040011400800 0x40100010830801816),(1,.c 0 0xc0000000021c40604 0x82000050011400100 0x40100010830801516)]),(8,.s 0 0x2002200408000c0452 0x100048011081100 0x2300008a01801456 [(29,.c 1 0x20000830000552 0x202000008211001104 0x2000040a00081456)]),(53,.ds 0x7b1c96b85f15c370580f [(67,.dc 0x735ab4f8ef2ec6609c0e),(12,.c 0 0x40220000820c40414 0x2200040810000a40 0x40100008030401e56)]),(1,.c 1 0x2000040210001816 0x42200048020c40640 0x40200000a21c81456)]),(50,.s 1 0x2004040010000e40 0x20200410418c1004 0x200010041485e44 [(4,.s 0 0x200000010251404308 0x2000041040c44800 0x401121084191a [(67,.c 0 0x240110008c1010 0x82000050010080000 0x8000400021000501a),(19,.dc 0x8b5ae488e72f89a13c47),(53,.dc 0x6bc5e)]),(8,.ds 0x43846 [(6,.c 0 0x120041240844040 0x2000040051005100 0x202124000201041006),(10,.c 1 0x4010210004502 0x2020041010841100 0x2000050241085002),(1,.c 0 0x320011201844100 0x2204050010004000 0x1240002500c1106)]),(3,.s 0 0x2240410408c0442 0x282100040041080200 0x28030401021100064a [(12,.c 1 0x200404001000100a 0x2020041000840640 0x20001000040164a),(22,.dc 0x22a6bd272dc4a)]),(33,.ds 0x43cc325c0f [(30,.c 0 0x2000041240800244 0x200100040050040000 0x202304000200840406),(19,.ds 0x9b [(23,.c 1 0x4000010080c06 0x2000001210800200 0x2004040200884006)])]),(1,.ds 0xe [(9,.c 0 0x320011000c44200 0x2204050010404000 0x104000050081206)])]),(3,.s 0 0x40220041060cc0450 0x282100048041080200 0x2c0300019231400658 [(12,.dc 0x8a9cc715535113d39cbe1940d),(1,.dc 0x71553508e7310be2540d)]),(53,.ds 0x6a836 [(19,.c 0 0x40020000020c80404 0x82000048010080b00 0xc0100008030c04f16),(1,.ds 0x10c0d [(67,.c 0 0x2020040000841004 0x80100048010000000 0x82300008020005456),(9,.c 0 0x40220008020c44204 0x2200040010404000 0x42120040060801016)])]),(69,.ds 0x22d43c43 [(11,.c 1 0x2000048010001804 0x420000412208c0010 0x40200018220c05014)]),(33,.ds 0x10f30836 [(1,.ds 0x10c0d [(67,.c 0 0x300001200884050 0x82200048010080000 0x80100008230044416),(9,.dc 0x731574890e3d49c2487512816)])]),(1,.ds 0x10c0d [(67,.c 0 0x2000110208c4444 0x82200058010004000 0x80100008030841416),(9,.dc 0x73157511223d49c2487512816)])]
private def c0_7 : Cert := .s 0 0x290000102c414c0240 0x80200002471404512 0x212200000a20045696 [(11,.s 1 0x20000230040894 0x101c01081090 0x220013e21445004 [(56,.ds 0x2057b1462d89f [(1,.s 1 0x2000000410081886 0x2020110220404080 0x10020010e21485006 [(36,.c 0 0x10000011021484004 0x12000100010004880 0x100110230401806)])]),(69,.c 0 0x200200112010444800 0x2200013c00485000 0x101e30081894),(1,.ds 0xe [(53,.c 0 0x10020100811040800 0x12200002821404090 0x200102430485816)])]),(40,.s 0 0x280000010461444202 0x80000001c51400590 0x2000111820005496 [(64,.s 0 0x10000011860404010 0x1010000081004410a 0x210010106044101e [(34,.ds 0x116 [(4,.c 0 0x10000010010044108 0x12000100000405010 0x200011047000110a)])]),(3,.ds 0x3bc1e [(56,.c 0 0x80000011461400680 0x82000100451401000 0x20210010102000168a)]),(56,.c 0 0x82000110441401004 0x80000001471400780 0x202100101820005686)]),(51,.ds 0x7199e [(9,.c 1 0x2008000030004012 0x20001010000c120c 0x10242048501e),(64,.ds 0x20749d1525c740980e [(3,.c 1 0x10800201040101a 0x1034204c0050 0x10000142004100a)]),(69,.ds 0x671654b9222dc920dc1e [(7,.c 1 0x2008000010001088 0x20001014200c00c0 0x200003420445008),(34,.c 0 0x208100020484450 0x2008000410001100 0x202300000420445418)]),(3,.c 1 0x20080000300004d2 0x20001010000c1088 0x10242140145a),(36,.c 0 0x2200102001485044 0x200003030444580 0x2108001021041496)]),(3,.s 1 0x2120000210040088 0x22001010200804d0 0x320003661440418 [(9,.c 0 0x200016604c0210 0x2000100450081000 0x232010222040101a),(12,.s 0 0x280020100410440040 0x82200001420400490 0x30010303000145a [(64,.dc 0x204489172dc370941e)]),(1,.ds 0xe [(53,.c 0 0x801201024414c0048 0x92000002451400480 0x1232000002004049a)])]),(53,.ds 0x815c76b91f3b85513416 [(12,.ds 0x67 [(57,.dc 0x7bdcd59d1d1d44a0f80d),(14,.ds 0x74 [(67,.dc 0x7bdc6254760fc260540d),(34,.c 0 0x12020000400040680 0x100410004140 0x121001000000056d2)])])]),(56,.c 0 0x820001006414810c4 0x90000001471400700 0x212100001a20005686),(36,.ds 0x126 [(69,.c 0 0x200103040484450 0x2000002250405180 0x202200100220041494)])]
private def c0_8 : Cert := .s 1 0x202821021000088c 0x2020000088000446d2 0x20212e4100445e [(19,.ds 0x1774749d [(37,.s 1 0x200840001008080e 0x212020201800000680 0x1000040380008468e [(33,.s 0 0x10000401810084a00 0x21200000280000408a 0x240000002210000a0e [(10,.c 0 0x40000403000080400 0x2000002210000000 0x242000000a0000440a)])]),(64,.c 1 0x10880801000480a 0x40020401200080014 0x40120808e0000401e),(47,.ds 0x22f5fd230981f [(10,.c 0 0x240020601800004400 0x2008000a10004000 0x4000880121008040a),(46,.c 0 0x8400810080808 0x2008800800004280 0x40000800210004a1c)]),(56,.ds 0x1c61d817 [(36,.ds 0x123 [(69,.dc 0x8a6177049b1d416)])]),(36,.ds 0x123 [(69,.ds 0x8b93e [(33,.dc 0x85de943ce726c7514824)]),(39,.c 0 0x40008201000080414 0x2008208010000a80 0x40000008210004e1e)])]),(64,.s 0 0x12020401c00045004 0x1010080a840004812 0x4210081a650001806 [(51,.s 1 0x2008802410001002 0x2100409000040048 0x1010080a40004500a [(4,.dc 0x85e017a5744ed2745c930901e),(2,.dc 0x71817)]),(3,.ds 0x859eb19c360981d [(34,.dc 0x81dc5519143d0e61942507c0d)]),(6,.c 0 0x50020401c00044040 0x12000000a10004004 0x4210080a640001046)]),(56,.ds 0x2165acc3 [(46,.ds 0x177474f2398c519c3307c17 [(10,.s 0 0x100400441001008 0x42000010650000000 0x40100010a11005408 [(51,.dc 0x859ef7159c45ce331c671581d)]),(14,.dc 0x17351517388c71d46613c16)]),(36,.s 0 0x240000211001004640 0x2000210210005084 0x42108001240001cc6 [(3,.dc 0x7ad9c5a947434f439c650ec1d)]),(3,.s 0 0x240000000441000640 0x2008210650000080 0x4010821021000144a [(53,.dc 0x1aa3104f)]),(12,.ds 0x14545866 [(53,.ds 0x1ab [(9,.c 0 0x40020000800004200 0x2000000c10004004 0x42120000400001006)])])]),(46,.ds 0x177 [(35,.ds 0x7b9cf5e91d3c8e41983e [(37,.c 0 0x402041040e40 0x2000002851000080 0x40000000a10001e44),(40,.s 0 0x400800040614 0x2000800841001080 0x40000c10051001414 [(11,.c 0 0xc00801040800 0x42000010811000000 0x40000810010001894)])]),(12,.s 1 0x2008c00410001810 0x4080000406d4 0x220081a400045484 [(3,.s 0 0x40008002400041200 0x22084000000004d0 0x4020041a410001458 [(47,.c 0 0x40208410000040450 0x2008010010000280 0x422008000000016d8)])]),(47,.s 0 0x40200400040044450 0x8010250004084 0x422088102010006d4 [(11,.c 0 0x200410010044800 0x2200810001004090 0x42000800211000804),(3,.c 0 0x40208400040040440 0x2008800041000290 0x42200810211000648)])]),(47,.s 0 0x240200201040044650 0x28010250004084 0x422288112010014d4 [(11,.s 1 0x2000800210001884 0x200020001810044012 0x202000210a00005096 [(24,.c 0 0x40220011a10044000 0x2200000801004094 0x42000810211000806)]),(3,.ds 0x1eb6a8e73103b0740d [(9,.dc 0x7bdcd6b99c5fd454890e38c67)]),(35,.s 0 0x240020210241040204 0x200000851000452 0x42220810a00001456 [(7,.c 0 0x240220210810040040 0x2200800841000080 0x40000810251001042)]),(1,.ds 0xf [(53,.ds 0x1aa19c4d [(7,.dc 0x7adcc3d4e631c650ec0d)]),(7,.c 0 0x40200011011004040 0x2208210200044080 0x40008a00250041042)])]),(36,.s 0 0x202000202241005284 0xa05004480a 0x42200009200041cde [(40,.ds 0x144 [(30,.c 0 0x40000001040040610 0x2000010050000080 0x24000001001000041e)]),(51,.ds 0x22f6712f488c624877 [(7,.c 0 0x240008008010040040 0x2008001001001080 0x4020000301100504a)])]),(12,.ds 0x16b4f866 [(40,.c 0 0x240000010400041204 0x2000010010000888 0x40000000c10005c1e),(53,.ds 0x1ab [(9,.c 0 0x40220008800044214 0x2200000c10004000 0x4202000240000101e)])])]
private def c0_9 : Cert := .s 1 0x2008800051081880 0x2020401020840496 0x200c10061485416 [(45,.s 0 0x2000200040445084 0x200001070c04550 0x2200801020801cde [(19,.ds 0x11c2dc9d [(11,.dc 0x7ad6f488ee39cbe2d89a0ec26)]),(35,.dc 0x11c3d4b7)]),(9,.s 1 0x8c8001008101a 0x20491220840214 0x20810260c8500e [(35,.dc 0x7351d3d8b7),(57,.c 0 0x28001260c40204 0x2008880050001000 0x2220c00220c0500e)]),(6,.s 0 0x292020400201041084 0x90000081031c00140 0x2000801260c050c6 [(51,.c 1 0x200008400030040186 0x8010018011c8 0x200000c0002144500e),(35,.ds 0x11c [(67,.dc 0x87d7f5d4ed2e835)]),(3,.ds 0x1d [(30,.dc 0x8b6077bdae488f42f8960fc32)])]),(43,.s 1 0x2000880210001884 0x220081030844412 0x2200000261085496 [(40,.s 1 0x880070000c94 0x20000008101184000a 0x20000001002004449e [(12,.s 1 0x88001000180a 0x81020840494 0x81002000549e [(69,.c 0 0x200000810000044808 0x91030804410 0x2000801020801c9c)])]),(3,.s 0 0x2200010618c0410 0x2000080251081080 0x20220080022000149a [(64,.dc 0x810f627465)])]),(8,.s 0 0x102004018600c4012 0x10228010a10804104 0x2028810261801016 [(69,.ds 0x22e [(30,.c 0 0x202000800040040000 0x200001850000510 0x2200811a00800414),(10,.c 0 0x2008010a00081000 0x200008800810004100 0x202000801220845400)]),(10,.c 0 0x2028401800840400 0x8800851081100 0x2000810261885402)]),(35,.ds 0x11d [(22,.ds 0x2057bd732d03f0900e [(40,.c 1 0x800010000c16 0x200000400810041080 0x10800401496),(33,.c 0 0x200200400a004c0014 0x12200000810080480 0x12000800200400c96)]),(40,.ds 0x143 [(18,.ds 0x97 [(4,.c 0 0x290000400801041010 0x92000010011000000 0x810850001812)])]),(33,.c 1 0x200c00070000c12 0x2000000210840084 0x2200400a21080496)]),(3,.s 0 0x280028410251440000 0x82200001061c00490 0x20881123088141a [(64,.c 1 0x8c0001000101a 0x20411220c40010 0x81026048100a)]),(33,.s 1 0x2000800250000884 0x2004010300c4412 0x2200000221404496 [(23,.c 1 0xc00050004c12 0x2000001210800084 0x2200400200084496)])]
private def c0_10 : Cert := .s 0 0x280028208641400204 0x9a000080450400180 0x1a2286002200044d6 [(11,.s 1 0x2020000230800894 0x202000009c01081080 0x220001e20c85014 [(45,.s 1 0x410081896 0x200009020c00090 0x200201420c85006 [(35,.c 0 0xa200200800081080 0x200000830c80014 0xa000008020c01896)]),(46,.c 0 0x10200008811084800 0x1a200400a00005090 0xa000008630c01884),(43,.ds 0x15d [(1,.s 1 0x88010001806 0x20081220804090 0x20008621085096 [(57,.ds 0x734c3 [(34,.dc 0x117)])]),(14,.s 0 0x21a200008001005000 0x10220080210004094 0xa020001600801894 [(19,.c 1 0x80210000894 0x200020089000804000 0x200000008600084094)])]),(1,.ds 0xf [(36,.c 0 0x1a200001201085080 0x10200000030c04014 0xa000008220c01896)])]),(35,.s 0 0x20a200200a01081280 0x80200008850480104 0x8a0004082604014d6 [(64,.c 0 0x10020400a20c80050 0x12000000810000100 0x2020008260c01016),(53,.ds 0x1aa31cba [(9,.dc 0x1af4e8f53bcbe19415)]),(23,.c 0 0x200200600840880440 0x82000008050080380 0x80200008a10801756)]),(19,.s 0 0x28002060040048000e 0x90000088410404780 0x1a00040820088468e [(51,.s 1 0x8000030c00594 0x20000040800000438a 0x400420c8441e [(36,.dc 0x49cef2fcb52787515c270780e)]),(29,.s 0 0x200020208600080208 0x1a000080410080180 0x1a02060022000049e [(67,.dc 0x21c7f9eb5c93f488e72683b),(36,.c 0 0x21a000208200000280 0x10000281030000510 0xa00000122008049e)]),(36,.s 0 0x90000201200c80014 0x29000028801000410a 0x202000008200c0469e [(63,.ds 0x1fd43456 [(9,.c 0 0xa000008200404200 0x81010404010 0xa00000120008001e)])]),(4,.s 0 0x21a020200200804000 0x1000048000048401a 0x8a00040821088030a [(34,.ds 0x114 [(64,.c 0 0x20400600c80010 0x12000080410400100 0x1202000820080401a),(14,.c 0 0x20a020600400880000 0x80000088410080300 0x8a000008200804212)])])]),(3,.s 0 0x280008288451400200 0x822004014604004d0 0x8228681230800458 [(64,.c 1 0x848801000101a 0x20481220800050 0x2000866040100a),(12,.ds 0x5d4bf1940d [(53,.c 0 0x88020008400c00208 0x82000080410401080 0xa2200000208014da),(63,.c 1 0x848801000101a 0x200200681020000650 0x8020000942040144a)]),(1,.ds 0xf [(36,.c 0 0x8a008200241000280 0x80208081070c00450 0xa200009220c004da)])]),(23,.s 0 0x82028201200801084 0x80208680010000552 0x2122004082000056d6 [(30,.ds 0x450f4 [(45,.dc 0x5b83d)]),(34,.ds 0x114 [(45,.dc 0x5b8771943d),(51,.s 1 0x210008008010004380 0x2004000008005d2 0x210200408400004652 [(12,.s 0 0x100080080008006c0 0x200008400010004112 0x212000408400005692 [(57,.dc 0x1cf)])])])]),(12,.ds 0x67 [(64,.c 1 0x8088010401106 0x20481020404150 0x20008420005016),(36,.c 0 0x8a0082010000012c0 0x80208280030404510 0x20a200008020405496)]),(36,.ds 0x125 [(14,.dc 0x819fe6716c4990f0f817),(1,.c 0 0x9a000208201000280 0x90200281030400540 0xa2080012604004d6)])]
private def c0_11 : Cert := .s 1 0xc080030000d94 0x120681210084108 0x8012420262040449c [(9,.c 1 0x10c48201000400a 0x20481220c00214 0x120002e20c8401e),(35,.s 0 0x280020602800480002 0x80000002030400594 0xa000000a20880496 [(64,.c 0 0x10020400a20c80014 0x12000000810000100 0x2120002220c00816),(56,.c 0 0x200020600820c80404 0x82000000810080980 0x80100000230c00d06),(11,.c 0 0x20a020600a00080080 0x830c80014 0xa000002220c00896)]),(69,.ds 0x22f [(23,.s 1 0x200108082010004908 0x4081000800594 0x20010400240008449c [(33,.ds 0x10f [(10,.c 0 0x4081400880400 0x202100002400084000 0x200104082210004508),(50,.ds 0x192 [(11,.c 0 0x200000000210080000 0x2004000000080000 0x4000210800800)])])]),(33,.ds 0x43852 [(50,.ds 0x192 [(11,.c 0 0x3410480800 0xa100002600404080 0x208104000210004814)])])]),(23,.ds 0xbe [(7,.s 0 0x80000403400880002 0x82120202600004088 0x12c68021008400a [(11,.ds 0x5d [(43,.dc 0x1aa5780f),(50,.c 1 0x2004002410000882 0x2020401200880080 0x20202600804802)])]),(50,.ds 0x192 [(11,.dc 0x6ad965d0e22ec9e09c0e),(1,.dc 0x1ab2ec9e148270780e)]),(1,.s 1 0x100082010004d0a 0x28281210800114 0x10820260008401e [(67,.c 0 0x80120003600084008 0x82000002410800000 0x212000020080441e)])]),(1,.ds 0xe [(7,.c 0 0x80020203620484000 0x8200c082410400080 0x12c28023000480a)])]
private def c0_12 : Cert := .s 0 0x80028213640800004 0x80300082c50004112 0x12328210a00004696 [(11,.s 0 0x12220210a00001084 0x210300082810004012 0x202100003600805896 [(46,.c 1 0x2004400210001094 0x412400800810 0x12000002e00005884),(50,.s 1 0x2004000010001896 0x2120201200800080 0x324212200005016 [(34,.c 1 0x104000210001092 0x200020200400800890 0x300010600805802)])]),(69,.s 1 0x20c081810000510 0x2000090200801184 0x2200003a40005494 [(3,.ds 0x14648d150901e [(10,.dc 0x1ec6755d4bd17438f739852)]),(34,.dc 0x45476)]),(46,.s 1 0x200c400210001014 0x10000410800804690 0x92000002e40005684 [(3,.dc 0x7bc1e),(8,.s 1 0x4400050001514 0x108010810800100 0x308402840005014 [(33,.c 0 0x100402640004010 0x10204002c50000100 0x12304000a00804414),(34,.c 0 0x2008010440801000 0x108400050004110 0x12304400400005410)])]),(3,.s 0 0x80028213650800000 0x82204082440000490 0x30c29021000141a [(64,.c 1 0x10c08021000101a 0x20091000800010 0x10001264000100a),(9,.s 0 0x2008001440001200 0x308082050000012 0x232001260080101a [(50,.c 0 0x24012450800200 0x2300003440000010 0x30400121000121a)])]),(50,.s 0 0x80020213640804000 0x92000002450000780 0x12024210200005696 [(57,.dc 0x7b9cd6a96f1dc660f816),(56,.ds 0x1c6 [(40,.c 1 0x4000450001186 0x12000001000800780 0x12000010440005606)])]),(12,.c 0 0x82028210400801004 0x90008281810000780 0x12300003c00005696)]
private def c0_13 : Cert := .s 1 0x280108280051000b00 0x24481030040594 0x280304212021404694 [(42,c0_6),(44,c0_7),(66,c0_8),(47,c0_9),(39,c0_10),(6,.s 1 0x202c000230840084 0x21004018010010c8 0x120002a61c4500c [(45,.ds 0x16e2ec0f [(34,.c 0 0xa000000440c41080 0x100200450404108 0xa1042000200050ca),(8,.c 0 0x8100003840845000 0x2000202050004104 0xa104201820001046)]),(43,.s 0 0x20000036418010c4 0x200000082471040002 0x21a00000022004508e [(53,.ds 0x715ad [(64,.c 0 0x10120002000845008 0x12000080010004040 0x10008247000104e)]),(56,.dc 0x2077140d)]),(8,.ds 0x8bde94b115314771100f [(12,.ds 0 [(69,.dc 0x8b9162ec75),(14,.dc 0x1af5dd27458bb25c751980e)])]),(34,.c 1 0x200c4000300040c2 0xa120000200841088 0x810040066140504a),(63,.s 0 0x8000c403851400040 0x282000002061440006 0x20802c000a3004400e [(12,.s 1 0xa00c000810001008 0x2000401020040046 0x800000282044500e [(53,.c 0 0x88020002800444008 0x82000002010401004 0xa00400082000504e)])]),(1,.ds 0xf [(24,.dc 0x31477)])]),(19,c0_11),(23,c0_12),(35,.s 0 0x90320212841400010 0x1a200000a10001180 0x8a100402261441496 [(9,.c 0 0xa220412200441000 0x300012810400200 0xa100000a60001216),(69,.s 1 0x100002050001990 0x200000010220440184 0x300012a60401014 [(10,.c 0 0xa000012240401000 0x200100002850400100 0x20a100000a20041400)]),(11,.c 1 0x2000000210001896 0x2220612020440080 0x10200012a21401016)]),(34,.s 1 0x28090210000d80 0x200300680010044312 0x80328410641404092 [(29,.ds 0xea [(11,.c 1 0x200000480430000812 0xa020690200001090 0x21a000000621001082),(3,.ds 0x1f [(4,.c 1 0x848021000101a 0x200020690021000210 0x8002001062000100a),(12,.ds 0x67 [(57,.c 0 0x28a028680000001080 0x80008080430000200 0xa20000042000128a)])]),(12,.ds 0x67 [(57,.c 0 0x28a000200400001280 0x80028080410000100 0xa228400020001082)])]),(12,.ds 0x67 [(57,.ds 0x7399a65d761d83f0780e [(53,.ds 0x1aa [(11,.c 0 0xa220000000445080 0x204080010404000 0xa004080400001882)])]),(3,.ds 0x6481f [(4,.dc 0x1af6697451ce2198240780e)]),(50,.ds 0x64876 [(11,.c 1 0x4000410001092 0x200120600000040890 0x100010400405802)]),(14,.ds 0x76 [(51,.dc 0x66856)])]),(3,.ds 0x6481f [(4,.c 0 0x288020610641440008 0x92000080451400200 0x1a00c01020000021a)]),(50,.ds 0x192 [(11,.s 1 0x2204000010000892 0x202020610200044080 0x224210601404012 [(64,.c 1 0x104400210040012 0x20410400000810 0x100000600444802)])])]),(33,.s 1 0x80230000d94 0x20030048001004430a 0x8030040226140409e [(50,.ds 0x192 [(11,.c 1 0x2000000210000896 0x212004401001040080 0x210204002201404016),(36,.ds 0x123 [(69,.c 0 0x208300003040444000 0x2200002210404108 0x810400125000059c)])]),(36,.ds 0x123 [(69,.c 0 0x208100002040444808 0x200083070404510 0xa300001220000c9c)])]),(3,.s 1 0x32848001000000a 0x200004280030040690 0x8030440206140049a [(40,.ds 0x8b99250d273a89619c52 [(9,.c 0 0x8100011000441208 0x2004090010400000 0x810448007000101a)]),(36,.ds 0x64927 [(12,.dc 0x1cf5752e388660f024)]),(12,.ds 0x66 [(57,.ds 0x1cd [(67,.c 0 0x8a020400000040080 0x80204000030000000 0xa20400002000108a)])])]),(12,.s 0 0x20a220612000445080 0x204092030404416 0x8a104001020001f96 [(64,.c 1 0xc080030400916 0x120481000441100 0x104012020005016),(51,.c 1 0x8400030000596 0xa000001000041380 0xa200402020405416)]),(1,.ds 0xf [(7,.c 0 0x8002c290051400000 0x82100001041440880 0x30c083030044802)])]
private def c0_14 : Cert := .s 0 0x200820202221464084 0x14082810485000 0x8834180a208e1885 [(46,.s 1 0x40000000230c20885 0x44008010e1080 0x40004002a21c85005 [(59,.dc 0x7d9df5d11e43cc32d49b0fc17),(62,.ds 0x1f6 [(33,.s 1 0x2230424880 0x44000402000c40004 0x54000000a21824084 [(50,.c 1 0x400210860804 0x4004400001020080 0x4004002200c44084)])])]),(66,.s 1 0x2210060806 0x2040b0003800081080 0x10090201a010e1086 [(14,.ds 0x7c5af5acc325c7519806 [(19,.dc 0x1ab)]),(0,.dc 0x8a6168056b4b493230660f006)]),(64,.s 0 0x100340818008e5000 0x10000002220424007 0x14180a30081807 [(55,.c 1 0x4002010401807 0x4820102220c60000 0x8240802200e1007),(59,.s 1 0x30003010c00800 0x4000102200481007 0x10030001a00805007 [(43,.c 0 0x14820001000084000 0x10000082010804800 0x820003200801807)]),(62,.ds 0x7c897 [(36,.c 1 0x2230400806 0x4183000c41000 0x10004180220025006)])]),(36,.ds 0x15b4880f [(45,.ds 0x7c96e4949a05c07 [(7,.c 0 0x8042010000e5080 0x202010024802 0x4804002020c01883)]),(69,.ds 0x8b83f [(33,.dc 0x8bc9a2483e)]),(62,.c 1 0x800000230060886 0x4181001801080 0x804182220465006)]),(55,.s 0 0x2040a0002001481080 0x800082231460006 0x88801002208e1887 [(45,.ds 0x7f96f2e80d [(50,.c 1 0x4002010400807 0x8080002000cc1080 0x80842000000a1087)]),(50,.ds 0x1974389f25867 [(17,.dc 0x7f99539cbe22c6517c3b0540d)])]),(62,.ds 0x1f256cc7 [(45,.c 1 0x804002030400806 0x8010002800c41080 0x8814200820025086),(1,.ds 0xe [(7,.dc 0x1624b4ba2300d)])]),(1,.ds 0x15b0fc0e [(53,.c 0 0x8000102001c84800 0x820082030464084 0x8824100820861886)])]
private def c0_15 : Cert := .s 0 0x50020241221ca4014 0x100802c8010025080 0x400a0008620c01897 [(46,.s 1 0x400030424801 0x408200021094 0xe21485095 [(23,.c 0 0x14280000c008a4000 0x4084100a0810 0x10280008a10005885),(63,.ds 0x1f6 [(57,.dc 0x73807)]),(64,.c 0 0x10080400a00085010 0x10000008810424800 0x44080008630001815),(55,.dc 0x6fc16)]),(69,.s 1 0x10001c10081890 0x240010008220c00095 0x40000041e20ca5005 [(43,.ds 0x15c [(7,.c 0 0x200280009000081080 0x2000802300a4000 0x80001620825881),(57,.c 0 0x208280009000005000 0x200080230024004 0x8080001620821805)]),(57,.ds 0 [(63,.c 0 0x208290009800405000 0x200000230424004 0x8090001e20021805)])]),(52,.s 0 0x100002484010a5006 0x50010240220c24091 0x40000000630c81807 [(63,.s 1 0x10000230424810 0x10008401001017 0x2000006204a5007 [(45,.c 1 0x430400817 0x8010008000481010 0x80102004200a5007)]),(57,.c 1 0x10000210001887 0x40010008421c00080 0x40000240620c25007),(62,.dc 0x1f745d0e)]),(35,.s 1 0x40020040230c20890 0x248001021086 0x40220008a20c81016 [(62,.dc 0x205),(0,.ds 0x1ab31c06 [(4,.c 0 0x20008811880800 0x100002408214a0010 0x58000248230021801)])]),(63,.s 0 0x80800090014a5000 0x20280230424014 0x80a0201620081817 [(62,.s 1 0x81430400800 0x88201401016 0x201620025016 [(55,.c 0 0xc080200201001000 0x288011400810 0x8080008630021806)]),(57,.dc 0x7308f)]),(62,.c 0 0x10080241201825090 0x540002c0430424004 0x44080008620401896),(57,.s 0 0x200081401c01007 0x2202c0220424080 0x20208630025807 [(66,.ds 0x216 [(55,.c 1 0x40210021887 0xa0248000020080 0x80008601001007),(1,.c 1 0x48010001886 0x20241201024080 0x20208600025006)]),(55,.c 1 0x40410021887 0x20048221c20080 0x20280620c01007)])]
private def c0_16 : Cert := .s 1 0x10024230424880 0x30125000041094 0x100e214a5014 [(40,.s 1 0x190001811001890 0x10100420060096 0x180011c21465006 [(0,.s 1 0x430420885 0x190101801021090 0x190011c21405015 [(18,.dc 0xc62d49719824)])]),(62,.s 1 0x10001c11001890 0x4810100220040096 0x800001e21465006 [(38,.ds 0x134 [(4,.c 0 0x14080101001001010 0x10000004231404000 0x80001620445812),(64,.c 0 0x14180101000005000 0x10000004230404004 0x180001620441806)]),(64,.ds 0 [(56,.c 0 0x14190101800025000 0x10000000230424004 0x190001e20401806)])]),(59,.ds 0x6 [(55,.dc 0x1cf6fd4b2d49f198240580e),(57,.s 1 0x10021c11001880 0x10120200000087 0x200001e01405007 [(53,.c 0 0x820000401401084 0x200000c11404002 0xa00100800005887)]),(1,.c 0 0x10000101811084800 0x10030020a00404090 0x820100610401816)]),(69,.ds 0x22b [(36,.c 1 0x104010021805 0x52200e0090 0x200100220405095),(0,.ds 0x6 [(17,.c 0 0x200390000c00020000 0x100410020890 0x390100a10001805)])]),(64,.s 0 0x100201002204a4014 0x10190005810064000 0x1b0001e20440817 [(41,.c 0 0x10180000a000c5010 0x10000120810404800 0x180100630021816),(12,.ds 0x67 [(18,.c 0 0x100b0001800444000 0x104010405014 0x10090100c00001817)])]),(0,.c 0 0x390101801485010 0x220004230464084 0x1b0001e21061895),(1,.ds 0xe [(22,.ds 0xb527c26 [(35,.c 0 0x2001008100c0800 0x320020800400080 0x120100210401816)])])]
private def c0_17 : Cert := .s 0 0x54220631020c24000 0x10080a840110a5000 0x44280810021c81803 [(52,.s 0 0x54000010020ce4004 0x10810200210024090 0x44800a10230c00807 [(24,.c 1 0x10800010000893 0x810000221060094 0x800810220064007),(57,.ds 0x8bdde7310e3bce62e8b423c17 [(12,.c 1 0x10800010001883 0x200810200020840084 0x200800a00020425007)]),(69,.c 1 0x10800010001891 0x400100102208c0094 0x40000810220c25005),(12,.c 1 0x10800010001893 0x44010210020840094 0x44000810020c25007)]),(69,.s 0 0x200a00031020c64004 0x280094210405090 0x200880800220061895 [(19,.c 1 0x40000820030c00805 0x80001210084090 0x400800a4a20c04095),(35,.ds 0x11f [(66,.ds 0x22a859464710e3989222c17 [(41,.dc 0x8557f52d0d23c651783b09415)]),(33,.dc 0x22f4383e)]),(66,.s 1 0x80804210001890 0x200000025010060004 0x200080010200065094 [(0,.c 1 0x40000000210001895 0x200000801000064090 0x240000814200025005)])]),(35,.ds 0x7316a5391c24816 [(17,.s 1 0x200210020894 0x20830000801093 0x10000a00a01021007 [(46,.dc 0x5d03e)]),(33,.ds 0x1df5f54b438e73109a0ec26 [(57,.dc 0x217779cf528e32fcb72583e),(62,.dc 0x43c23)]),(59,.s 1 0x800010001893 0x4220610000c00090 0x4200810801c81003 [(41,.c 0 0x10200020801881084 0x10a00200810400010 0x800a00010081886),(2,.dc 0x17a39016)]),(7,.dc 0x1ce5f54b39cc42706517c3b),(4,.dc 0x1ae5f56c47cc426827)]),(59,.s 1 0x80880210004890 0x8204a1010801006 0x10880600201005096 [(40,.c 1 0xc80010001813 0x800481001800094 0x800810000405087),(19,.ds 0x201764b527c75 [(45,.s 0 0x800201010084000 0x220000c04094 0x800820010c00807 [(55,.ds 0x1df6f96f528e32e8b42783e [(4,.dc 0x5f96c3949a)])]),(0,.dc 0x1bf5fd743882405806)]),(22,.c 1 0x4000800010400891 0x820421200001096 0x4800a00200401007),(0,.c 0 0x10280001201805090 0x10a20680010004004 0x8a0e00200001895)]),(18,.s 0 0x10020601201041094 0x14200294011404000 0x4200810200405897 [(41,.ds 0x1cc6f96a53cc71d017 [(66,.c 1 0x20210001896 0x80820001040080 0x10080a00201005016)]),(55,.ds 0x85dbe [(2,.c 1 0x884210001807 0x44020694010040000 0x44000010201401007)]),(66,.ds 0x216 [(7,.c 1 0x4210001883 0x20c05001040080 0xa10201005003)])]),(33,.ds 0x10e09816 [(57,.ds 0x7317d2fcb42383e [(66,.c 1 0x4210020887 0x80c25001020080 0x80800201004007)]),(62,.ds 0x85df76f97d3bcc22e8b70f817 [(46,.c 1 0x40000004230c20894 0x80c04001020080 0x50080800221c04014)]),(7,.ds 0x17d2d03f [(24,.c 1 0x4230024883 0x80c25001020080 0x80880221004003)])]),(4,.c 0 0x100806010010a5010 0x540202b4030c24000 0x440a0830021c01813),(7,.ds 0x5f43f [(24,.ds 0x7ddcf579473bce63108b1dc3b [(55,.s 1 0x804010020883 0x44020034021020080 0x440208b0020000003 [(46,.c 0 0x280c10001000000 0x200014010020880 0x44080800031000801)])])]),(2,.ds 0x16 [(57,.s 0 0x220021000c04803 0x280884011405000 0x80e00021021807 [(66,.c 1 0x4010021807 0xa0c25001020000 0x80a00001005007)])])]
private def c0_18 : Cert := .s 0 0x141902508010a5000 0x500202c4230c24004 0x401b0421a21c01804 [(69,.s 1 0x84230404801 0x900b5810801080 0x90041e204a5081 [(50,.c 1 0x4000010421885 0x80031200c24000 0x84050600085085),(66,.ds 0x85816 [(14,.dc 0x2176914c45ce226c751983e)]),(2,.dc 0x9f1d416)]),(50,.s 0 0x24021401ca1004 0x80210610424000 0x184610201085806 [(42,.s 1 0x40400110a1804 0x20061200820003 0x4010201485007 [(62,.dc 0x7dd97438c32340e)]),(62,.ds 0x1f63083e [(64,.ds 0x81df24940e [(33,.c 1 0x100400210004802 0x4004401000800004 0x4104000600424006)]),(12,.c 1 0x4000010001886 0x4000401400c00080 0x4004200400c25006)]),(64,.s 1 0x4400010001807 0x120421200c04000 0x1040006004a5007 [(40,.c 0 0x10080010400c24000 0x100401410420800 0x10184401000005807)]),(7,.ds 0x3e [(24,.c 0 0xa0431600024080 0x100000410020802 0x184010201004883),(0,.ds 0x6 [(19,.c 0 0x1a0601200404000 0x4000010484080 0x184200600880881)])]),(0,.ds 0x6 [(19,.c 0 0x1a0601200404000 0x4000010484004 0x184200600880805)])]),(34,.ds 0x7ddc56a94a45c9e03407 [(33,.ds 0x10e3083e [(52,.c 0 0x101000000010a4802 0x10010000210024080 0x44100000630c00803),(19,.c 0 0x10080420400084080 0x100084410080802 0x50180000220c04883)]),(7,.ds 0x3e [(24,.c 1 0x40010084010000881 0x4030434020024082 0x40000480421024003)])]),(0,.s 0 0x100b02508010a5000 0x101004c5010024800 0x40190401a21c81805 [(7,.ds 0x3e [(24,.c 1 0x400230024881 0x1b0411001020000 0x190085a21004081)])]),(1,.s 0 0x54020270220c24004 0x100902c58110a5000 0x401b0001a21481806 [(7,.ds 0x3f [(24,.c 1 0x14230024882 0x1b0025001020080 0x190090a21004002)])]),(7,.s 0 0x4020030221c24080 0x90084811481000 0x190401a200a5880 [(45,.c 0 0x4190201800085000 0x40000224020c24080 0x40190021830c01800),(66,.c 0 0x40b0030801085000 0x40000004a10024080 0x40190401211081800)])]
private def c0_19 : Cert := .s 1 0x8004c0210001884 0x2b06d1800800010 0xa90001e01c01094 [(41,.ds 0x1b952cbb1dc0f [(45,.c 1 0x800000410400816 0x8080020800c81090 0x8880200c00085086),(69,.s 0 0x200800040600081084 0x2800c0c10084010 0x8a80020a00805894 [(22,.c 1 0x800020210401884 0x200280020800400010 0xa80040e00081094)]),(19,.dc 0x1552d09d)]),(64,.s 0 0x14020010a00c84014 0x10800481810005000 0x820401600c01817 [(52,.dc 0x779a7398ba2cc9f08c17),(55,.c 1 0x80210401817 0x4820490000c00010 0x800400600081007)]),(69,.s 0 0x200800010200405084 0x290091810c04010 0xa90041e00801895 [(19,.c 1 0x10080210c00815 0x80900c1000084090 0x8080040e00c04085),(63,.ds 0x1fd [(34,.dc 0x1fe77dcc6f9a643ce72cc23)])]),(19,.s 0 0x820200210c04000 0x80904c1800484080 0x8890201e10080883 [(2,.s 0 0x640000084803 0x80902c1810804000 0x88b0001a00800807 [(22,.c 0 0xb0601800480000 0x800000210400006 0x8890041a00080807)]),(4,.c 1 0x80210404813 0x80b0681800c00010 0x8090041e00884003)]),(1,.ds 0xe [(7,.s 0 0x4a20210210c04000 0x290001801405080 0x880201e11001802 [(43,.dc 0x1df6f95b45ce31983e)]),(14,.c 1 0x810080410001816 0x8030091201800010 0x8820250600005006)]),(14,.s 1 0x830480210000894 0x104c1401801011 0x820250600005085 [(63,.dc 0x7356e)]),(0,.s 0 0x820210601401084 0x290081c11c00010 0x8a90041a00801895 [(46,.c 1 0x400411400815 0x800410200801090 0xa00000e01401085)])]
private def c0_20 : Cert := .ds 0x7fd5b4ccbf1985f0f826 [(37,c0_14),(39,c0_15),(44,c0_16),(47,c0_17),(56,c0_18),(59,c0_19),(66,.s 1 0x10025c11081880 0x240030624200040094 0x40220011e01085014 [(62,.ds 0x2055548d [(55,.c 0 0x10080240201021090 0x54000044410020004 0x44080400600041896),(1,.dc 0x8456d49d1f45d0e31c260580e)]),(42,.ds 0x1c95548d [(40,.c 0 0x200090041801065010 0x40000050010024004 0x40090011801001817),(1,.c 1 0x10024210001816 0xb00258010c0000 0x80040a010a5016),(0,.ds 0x22f8592347d0e31c9b05806 [(53,.dc 0x55135474c523077)])]),(17,.s 1 0x10000210001897 0x210030621000020090 0x210000200e01021007 [(40,.s 0 0x50000411811000000 0x10010000801021094 0x40010010410001897 [(69,.c 0 0x200090011800000090 0x10010020800 0x40090001c10001895),(55,.c 1 0x400410001817 0x80410001000090 0x10080010400021087)]),(55,.dc 0x2168056d45c0f)]),(1,.ds 0x725ab5b54b48c9619c0e [(24,.dc 0x6bcc3)]),(0,.ds 0x6 [(36,.dc 0x2295b92326c67),(19,.dc 0x11527476)])]),(64,.s 0 0x100144018000e5010 0x10000084410024803 0x4034030c20c01817 [(55,.ds 0x6f90e [(50,.c 1 0x4000210401017 0x4020430000c40810 0x4006000e1807)]),(33,.ds 0x10d [(41,.dc 0x5289e25c25),(62,.ds 0x7d825 [(52,.dc 0x2077c9a7458be2d0961780d)])])]),(24,.s 0 0x4290031801004010 0x220084a30064084 0xb0001621060897 [(46,.s 1 0x4004030020894 0x8080414200064000 0x8084010e21004094 [(0,.ds 0x6 [(4,.ds 0x7e5b951535479163bcc623c24 [(50,.c 0 0x80410600064000 0x4000411020010 0x8084010201004811)])])]),(42,.ds 0x1aa5540f [(50,.ds 0x196 [(36,.c 1 0x40210020807 0x4041001060010 0x4010201004017),(55,.c 1 0x4000011000815 0x4020030200060012 0x4040201060007)])]),(50,.s 1 0x4000010000813 0x20021201060094 0x224010200064087 [(34,.ds 0x1ff7cdc950d1531477 [(18,.dc 0x7f9ab6490e1d85f0f00f)]),(55,.dc 0x1f36ad433183c0580f)]),(63,.ds 0x1fd6a80f [(34,.c 1 0x8010080210004811 0x40300b0420060012 0x8000004621064003)])]),(33,.ds 0x43405 [(62,.s 1 0x4c0230000816 0x144c5800840080 0x14004a20424096 [(34,.c 1 0x14484010040802 0x4010084220804090 0x400620464892),(55,.c 0 0xc080000200c20080 0x4c4010460800 0x8084440220040896)]),(55,.s 1 0x24210c00881 0x200004424020040096 0x200004040620ca0017 [(43,.c 0 0x280000200080090 0x2002000804300e0006 0x208080020620860897),(63,.dc 0x8adcf3b816)]),(1,.s 0 0x200021a20ca4000 0x214084810080094 0x14000620464896 [(42,.c 0 0x61000c64800 0x2140048104a4000 0x214040a200c0816),(63,.s 0 0x80000210004e4800 0x214084810424000 0x8214021a20000816 [(34,.dc 0x45075)])]),(57,.ds 0x1ce [(7,.dc 0x2d03d),(2,.dc 0x1d015)]),(2,.dc 0x9e1d015)]),(55,.ds 0x6f807 [(1,.s 0 0xc0a0070400ca1080 0x204084430420010 0x82840400200c1892 [(45,.c 1 0x4024010001896 0x4200224020c40080 0x4204000420ca1016),(2,.c 1 0x4084010401806 0x40200f0020c60000 0x2040440200e1006)]),(2,.c 1 0x40a4010001805 0x204220634020c40000 0x42040d0020ca1005),(50,.c 1 0x4000010401891 0x20c020630000c40010 0xc0040704008a1081)]),(2,.ds 0x16 [(35,.c 0 0x4220030800c81002 0x200200600030460004 0x2080006408200e1807),(1,.c 1 0x14084010081806 0x302e5020860000 0x2042500204e5006),(0,.c 0 0x234011000cc1004 0x200200694030424000 0x2080146400200a5805)]),(0,.ds 0x7 [(36,.ds 0x126 [(50,.s 0 0x200204210000405090 0x2000110104e4000 0x80040410000e1891 [(23,.dc 0x8bd6f488ba27077)])])]),(1,.ds 0xd [(22,.s 0 0xc220071000480080 0x214014810401010 0xc014040c000c1892 [(45,.c 1 0x14024810081882 0x210225000040090 0x204001c00481012)]),(62,.dc 0x1fe7c9955b12645c971d025)])]
private def c0_21 : Cert := .s 0 0x4028032250c04000 0x8090dc2040485018 0x8888951610081208 [(35,.s 0 0x4220030a00880007 0x200542840481010 0x800540250001207 [(47,.c 0 0x4a20030810880200 0x200c00840480010 0x800800250401207),(63,.dc 0x1fd7790d398651381703c05)]),(57,.s 0 0x82a0d61000405008 0x208080050404007 0x888894044000120f [(52,.c 0 0x800000640401206 0x210000450c00000 0x8a1094020080500f),(33,.ds 0x5fd7354d17434e52f84a [(2,.dc 0x7f5df5f57759555438f538c05)]),(23,.ds 0xba [(46,.dc 0x1df7399c5f5773d07619c05)])]),(0,.ds 0x77944488f52d44e05405 [(51,.c 1 0x8400410800015 0x8080d41000081218 0x8080942400c8500d),(33,.c 0 0x8080d43440484000 0x810082450400210 0x888094021080420d)]),(2,.s 0 0x800423040405202 0x80809c2050484000 0x88a8d50200881006 [(52,.c 0 0xc000952040c84000 0x10002050404200 0x8810940200081206),(62,.ds 0x1f7 [(55,.c 0 0xc080902040c01000 0x8004c2050400200 0x8888800210001206)])]),(1,.ds 0x1221280d [(53,.c 0 0x80a0940040c85008 0x800080450404200 0x888094240008121a),(62,.s 1 0x818080210001012 0x40109c1000004218 0x480094264040500a [(23,.s 0 0x18043440800210 0x40008c2450004008 0x481880020080501a [(55,.dc 0x1be671574b917)])]),(23,.s 0 0x80073000804208 0x8100c0210004010 0x88081265088100a [(51,.dc 0x1dd67d7e450e32fc9c1d827)])])]
private def c0_22 : Cert := .s 0 0x80028712641480044 0x90800082451400580 0x188a8a50200001484 [(69,.ds 0x8bcba2743e [(4,.c 1 0x8080210401111 0x8080990000c00010 0x8080940640081101),(10,.c 1 0x8008080210800501 0x809d0010081100 0x8088942640c01001),(0,.dc 0x16550806)]),(62,.ds 0x1f22e826 [(46,.s 1 0x808400050000504 0x4000000210801190 0x80800402601401494 [(47,.ds 0x17a [(51,.dc 0x765bf5fce20f026)])]),(1,.ds 0xe [(45,.c 0 0xc080802440c01000 0x800202450400180 0x8880a00010001416)])]),(4,.s 0 0x80820650441c00000 0x80008080651400112 0x8888f40200081012 [(64,.c 1 0x28880450001103 0x80580210880110 0x80810640c01013),(0,.s 0 0x80a0150041881000 0x800680251080010 0x88880b40610401101 [(51,.dc 0x19c3089e)])]),(23,.ds 0xbe [(45,.c 0 0x80802440881040 0x800200450080180 0x880a02010001407),(1,.s 0 0x80080852440881040 0x80028082650000180 0x8a8840200081486 [(64,.c 1 0x828080210001106 0x892010800140 0x800802640081006)]),(0,.ds 0x6 [(40,.c 0 0x80080850440801000 0x80800480450000104 0x10880c40000001485),(53,.dc 0x6f9aa5f9562e89e0f43605405)])]),(1,.ds 0xe [(45,.dc 0x5a89d19835),(53,.c 0 0x900a0002441400480 0x880009c2451480140 0x188809400000814c6)]),(0,.ds 0x6 [(40,.c 0 0x8080d50000001000 0x10800090010000580 0x98880840441401485),(53,.dc 0x819af15817)])]
private def c0_23 : Cert := .s 1 0x800038080010000594 0x40007d0010084148 0x8001074244140449c [(9,c0_21),(35,.s 0 0x94000210801800443 0x90000740051081100 0x820540a40081487 [(69,.ds 0x22d7fdcc5fd2c2d03e [(4,.c 0 0x200800030800880000 0xa10480110 0x208800940250001101),(41,.ds 0x8a94e470be2d83d [(6,.c 0 0x8000960040c00040 0x200000000850400100 0x208800940a000010c4)]),(33,.s 1 0x2210400185 0x8000942040c00140 0x8200840a40080085 [(10,.c 0 0x200800000250080000 0x2840c80500 0x8800940a10800401)])]),(57,.s 0 0x220420801c00005 0x8200940840001180 0x8800b60251c01005 [(67,.ds 0x21e6b573528e62e83d05407 [(1,.dc 0x1aa0ec0d)]),(1,.s 0 0xa20300a00000084 0x200020811c00100 0x820820241c01086 [(42,.c 0 0x220020841c00000 0x40051400100 0xa00040a00001006),(63,.dc 0x7f9dd6a91e434f72d015)])]),(41,.ds 0x1ff5fd4a0d826 [(22,.ds 0x5b56252d1c394b32683f0c816 [(47,.dc 0xf80f)])]),(4,.s 0 0x1c020150841881000 0x90000c00801400111 0x88800b40250481101 [(1,.c 0 0x9c020b50041881000 0x90800200211400100 0x8800940a50081012)]),(63,.c 0 0x84820612041480044 0x88000002251401100 0x8820600a00001407),(37,.c 0 0x84820302241c00044 0x80000402051481102 0x10820600a00081487),(22,.c 0 0x820610200401006 0x4000950010480040 0x14800940a000814c7),(47,.ds 0x17f [(46,.c 1 0x800000800250001185 0x4800410010800540 0x800400a01081485)])]),(41,.s 0 0x90000a60441881000 0x90200280011404550 0xa008406404854d4 [(44,.s 1 0x802001100118c 0x2001000000845d2 0x8020002044140541e [(71,.c 0 0x10000100211080048 0x10200020001404590 0xa0000061040541e),(55,.dc 0x6fd4c438c50980e),(33,.dc 0x5310e3140e)]),(51,.s 1 0x8020010000596 0x80808600008811c8 0x808084040148141e [(57,.c 0 0x8280860001c05008 0x208000010404180 0x20888884040000108e),(14,.ds 0x76 [(2,.c 0 0x8008860001804040 0x210808000010000100 0x218800840000085046)])]),(63,.ds 0x8b5fe6f96d450f4314b40780f [(33,.ds 0x10e [(19,.ds 0xb72700d [(67,.dc 0x21f1d855)])])]),(69,.s 0 0x200060440c84450 0x2000008c0450080108 0x200a008002004054dc [(55,.ds 0x1be [(22,.s 0 0x200a00000210400000 0x200860400481080 0x880840610081450 [(2,.dc 0x17d55417)])])]),(3,.s 0 0x80800220651c00000 0x802000c04404004d0 0xa00a8021008145a [(64,.dc 0x20756d4f2cc9c0c823)]),(55,.ds 0x1bf [(22,.s 0 0x10800240210080040 0x10000a60400401002 0x880800610001492 [(57,.c 0 0x280820000400000 0x200240210400080 0x880a00610001006),(2,.dc 0x5f417)]),(1,.ds 0xd [(7,.c 0 0x802802a0001800040 0x80800280210000080 0xa808006400810c2)])]),(1,.ds 0xd [(7,.c 0 0x80200280010c04040 0x200820441484080 0x80800a80651081002)])]),(57,.s 1 0x800838080210000184 0x208000fc0010001109 0x8882094064140108d [(36,.ds 0x48cbb1dc66 [(45,.c 0 0xa00201000c04004 0x8200000050405180 0x8800a0004000108f),(69,.c 0 0x200808000240001084 0x208081050c00100 0x8a00941200c0508d),(1,.ds 0xe [(7,.ds 0x239865cd574e230c3c [(30,.c 0 0x800100240800080 0x200081050000000 0xa0080120000008a)])])]),(23,.s 0 0x2802b8600040800000 0x800088c0050004109 0xa9084020080508d [(1,.ds 0xd [(7,.c 0 0x802a8280000804008 0x80818280210000080 0xa8080065000500a),(34,.dc 0x1df45c7519c1d)]),(34,.ds 0x114 [(51,.dc 0x77dcc675171d06707805)])]),(14,.ds 0x1aa1dc66 [(1,.ds 0xe [(7,.c 0 0x800238300000004080 0x80200880411004000 0x880838800601001082)])]),(1,.ds 0x6a80e [(7,.dc 0x1df5f96343c660fc1e)])]),(36,.s 0 0x94000211001c80450 0x980002c0051004181 0x8800041240c05497 [(51,.s 1 0x8100010800594 0xc0008410000841c9 0xc000942001c0441d [(1,.ds 0x59c0e [(23,.c 0 0x4000842000885148 0x10800043010004480 0x1080880100008159e),(12,.c 0 0xc000942000405048 0x10800003010404580 0x1880894100000149e)]),(12,.ds 0x2ec66 [(10,.c 0 0x204800003000404400 0x8002010c04100 0x8808941000801409)])]),(69,.s 0 0x200000003040c04450 0x80009c2050405109 0x88009412008014dd [(19,.ds 0x9f [(0,.s 1 0x80210000585 0x80009c1010880108 0x800094220048408d [(4,.c 0 0x200800001000880000 0x80210480110 0x208800940210004109)])]),(40,.c 0 0x800011040c04480 0x200000080050404114 0x20880094100000149d)]),(44,.c 0 0x94800013041480480 0x80000102051404150 0x108001012000054df),(37,.ds 0x2074b0f4 [(45,.c 0 0x4800002040c04442 0x8000003050485180 0x880020100008148f),(3,.dc 0x819de2e8b427c3e07405)]),(47,.ds 0x17f0f40f [(3,.ds 0x1f [(30,.c 0 0x148000110408004c0 0x280250000010 0x10800a0121000048b)])]),(3,.ds 0x1f [(30,.dc 0x1fd7795449cbd09c1d03805),(7,.dc 0xf40f)])]),(55,c0_22),(63,.ds 0x7fda25d90f03807 [(45,.s 0 0xc010002440481040 0x202450404109 0x881020000008540f [(4,.s 0 0xc000200040084001 0x10200010000118 0x880000045000510b [(22,.dc 0x8fdff779a75b914398b307405)])]),(12,.ds 0x66 [(10,.dc 0x7f97715c1e03c06)])]),(47,.s 1 0x80003888001000110b 0x284000290011080154 0x280000a0004140501f [(46,.s 0 0x108004000404844c0 0x8010250c04104 0x1080881020180148d [(67,.ds 0x21c7d50e1d46615c27 [(40,.c 0 0x800410000804404 0x80000000010004090 0x80800c0001000140d)]),(62,.ds 0x7d4c41d427 [(12,.c 1 0x8400010000494 0x4000c00000801108 0x80000040559c)]),(4,.c 1 0x800000800051001109 0x8400210880110 0x8010201c05019)]),(10,.s 1 0x10880051081500 0x402009021080410b 0x80008a0024108500b [(22,.c 0 0x204828210210000000 0x18a1000008100a 0x80080021048140b),(71,.c 0 0x800210001084400 0x290210804100 0x80080020080140b)]),(33,.ds 0x8a61d43cc51d83f [(23,.ds 0xbb [(19,.ds 0x9d [(67,.c 0 0x800000210880000 0x80010000000080094 0x8080080021000400f)])])]),(7,.s 0 0x204800210041c04040 0x38080050404080 0x200838a0000108108a [(67,.dc 0x21c6b89f1d4670f805),(0,.ds 0x5 [(19,.c 1 0x800038800000404081 0x200010800088 0xa80010484009)])]),(23,.ds 0xbb [(19,.dc 0x27476)])]),(33,.s 0 0x294800102441480040 0x80010082450400594 0x21081000020100449f [(42,.ds 0x1dd558c42fc7607806 [(69,.c 0 0x200800040040084040 0x10040250004118 0x200800000210c0050d)]),(46,.dc 0x5dcc42f4771583e0dc15),(23,.ds 0xba [(19,.s 1 0x80001008021000410b 0x80010880514 0x8000000260080441f [(7,.c 0 0x800080010880000 0xa80010082400080080 0xa8080000261000400b)])])]),(12,.ds 0x2ec66 [(10,.ds 0x1ab6885203806 [(51,.dc 0x58d55388b415c1e),(71,.c 0 0x800610000404402 0x82410c04100 0x80054240080140b)]),(1,.ds 0x6880e [(7,.c 0 0x4020312000c04048 0x80018092010404080 0x8082828041000100a)]),(0,.ds 0x7 [(46,.c 0 0x80800412400c01040 0x880008002410400194 0x81080840000000509d)])]),(23,.ds 0xbb [(19,.s 0 0x800038442400880014 0xc2410004581 0xa10838200000804495 [(67,.ds 0x871571540d [(3,.c 0 0x80820002410800000 0x80010442400080098 0x80044001008040b)]),(3,.ds 0x7c0f [(7,.c 0 0x820200410880000 0x20001048240008000a 0x20080820201000008b),(10,.c 1 0x800038080010000403 0x200000682010800008 0x4240088040b)]),(1,.c 0 0x10820242000004480 0x8000180c2010804110 0x810818000400880496)]),(1,.c 0 0x94000252440804048 0x880038082450000190 0x81083824000000449e),(0,.ds 0x7 [(46,.c 0 0x80800412440800444 0x880008002450000190 0x81080840000000449d)])]),(1,.ds 0x6880e [(7,.c 0 0x848201024414800c0 0x80018292451400000 0x82821001000408a)]),(0,.ds 0x7 [(46,.c 0 0x80800412441480444 0x880008002451400190 0x81080840000000449d)])]
private def c0_24 : Cert := .s 0 0x28001c282841440200 0x8d000102051480160 0xd01c5808200a4442 [(53,.s 0 0x10004102040c046c1 0x80002851485128 0x100a40008210e168d [(67,.ds 0x871ff0f40e [(14,.c 0 0x880200020008c1080 0x80000102010004060 0x80041000000854c7)]),(60,.s 0 0x180a0002801c44008 0x4082031400781 0x1908400082000468f [(44,.ds 0x2075991f1dc66 [(29,.c 1 0x2000003000110f 0x10080100810000780 0x1008000280100168f)]),(12,.dc 0x2071d066)]),(43,.ds 0x7fdaa574ee310922387615405 [(6,.dc 0x7f9be6bd5b3bc9723c650740d),(1,.s 0 0x180a0002041844080 0x82071020600 0x180800000200a568e [(5,.s 0 0x200820418c1000 0x180800020510040a0 0x18080080020085486 [(9,.dc 0x7f9be5712f3d44f)])])]),(63,.ds 0x1ff1280e [(24,.c 0 0xa0002001064008 0x8000000810024160 0x808400282100044f)]),(1,.s 0 0x100001020614246c0 0x20002051c4012c 0x100240008208e568e [(55,.dc 0x6f8ef2e88f)])]),(64,.s 0 0x140001030604e4040 0x225040512f 0x1001c081a2006100f [(60,.ds 0x795a6659755955b4891e2e892 [(29,.c 0 0x1080502000001008 0x11010081810000100 0x10090003a2000100f),(55,.c 1 0x4002210401107 0x582000c40100 0x1000580200001007)]),(55,.s 1 0xc000230060126 0x4000580000881160 0x5822604e1006 [(0,.c 1 0xc080010021121 0x5002208e0064 0x82260c41105)]),(46,.ds 0x81d975d51f438ba2746507415 [(51,.dc 0x5d8ef2f49a25c8f1982e07805)]),(23,.ds 0xba [(19,.c 0 0x1001c081800084000 0x10000002810804120 0x1c08220080000f)])]),(23,.s 1 0xc202210004109 0x40900038008007c0 0x1090201a400a4689 [(43,.s 0 0x50000800408a1045 0x10800010500a06a0 0x20008008300000568f [(33,.ds 0x8b95b4b90d1d84e05405 [(5,.c 0 0x204080081000080680 0x82050084022 0x80003240804687)])]),(46,.s 0 0x85088002040804040 0x8100c0008500007a1 0x8440280008568d [(17,.ds 0x234661541e [(33,.c 0 0x80080002800800640 0x80000402210020108 0x4084000a1080058d)]),(33,.c 0 0x80080402240084048 0x885000002050800124 0x805084000a0080468d)]),(5,.ds 0x1f14b523390751982c0580e [(67,.dc 0x7cd2727c52),(45,.c 0 0x4090003840885080 0x202050004020 0x94201800081487),(19,.c 0 0x200090003800084280 0x8002210804020 0x9c001a00880487)]),(12,.ds 0x7856d1d4660580e [(69,.ds 0 [(60,.c 0 0x201080002000004008 0x1010001810800500 0x9400380080548d)])]),(2,.ds 0x16 [(14,.s 1 0x1c000210000107 0x280000003010800340 0x280008202200004207 [(19,.c 0 0x14003000884000 0x280000202010004300 0x28001c200200080207)]),(1,.ds 0xe [(45,.dc 0x7856d3d89e)])]),(1,.ds 0xe [(45,.c 0 0x10902018408a0440 0x50040000500a0180 0x40940038008044ca)])]),(3,.s 1 0x1c08021000100b 0x200000681030060680 0x8000000326142168b [(19,.ds 0x58c9b [(45,.c 0 0x8000003000480008 0x10202010400080 0x800420003000040b),(69,.dc 0x8a5fe)]),(6,.ds 0x229865a458ce225c33 [(45,.c 0 0x20204046100a 0x8010001050420040 0x80140030200010cb),(63,.dc 0x1fe48c0f)]),(44,.ds 0x58c97 [(69,.ds 0x229 [(60,.c 0 0x200000003020440480 0x1010102010400000 0x1000101230041489)])])]),(55,.ds 0x1bf05406 [(60,.dc 0x1fe6f9955dd5b438660f805),(7,.s 0 0x2840005020614e0042 0x80008282051400021 0x200088680220061083 [(50,.dc 0x1975b80f)]),(62,.ds 0x7d96643c67 [(51,.c 1 0x8400030060526 0x8080100001001320 0x8080502020461406)]),(12,.ds 0x66 [(51,.ds 0x7f5bd5c9653bc6515c4f0580e [(17,.c 1 0x8002010001107 0x200000502000000740 0x500000021447)])]),(33,.ds 0x43456 [(46,.dc 0x5c84e)])]),(7,.ds 0x1724343e [(43,.ds 0x15b19806 [(5,.dc 0x7d9273b8761942d),(36,.dc 0x22d4890e)]),(12,.s 0 0x840181028004400c0 0x280000602030424020 0x20001c600820065083 [(60,.dc 0x1e668d7259922474e62483b),(36,.ds 0x126 [(51,.dc 0x674971d066)])]),(36,.ds 0x48806 [(45,.dc 0x1f65b40f),(69,.c 0 0x10001030504c4040 0x200004002060424020 0x20100c1002300000c1)]),(0,.ds 0x5 [(17,.c 0 0x280000702001020040 0x14200810020000 0x28001c002a01000081)])]),(36,.ds 0x12205806 [(45,.c 0 0xd000202040484040 0x3070464520 0xd0040010200e1447),(69,.ds 0x22d [(12,.s 0 0x209000003000404040 0x2030464520 0x9004181020061445 [(51,.c 1 0x8008100010001121 0x1020060564 0x8000102020465405)]),(10,.c 1 0xc080230000501 0x90001810100e0120 0x9008102240424021),(33,.c 0 0x2090000030404c4040 0x2270424120 0x90041812200a0045)]),(12,.ds 0x66 [(51,.c 0 0xc008102000404040 0x3030464720 0x8008001020061607)]),(33,.dc 0x43456)]),(12,.ds 0x66 [(51,.c 1 0x8008100010001121 0x400020060766 0x8000502020465407),(0,.ds 0x6 [(52,.c 1 0x8010100010001521 0x200000200030060364 0x208000302020465005),(2,.ds 0x15 [(14,.dc 0x7f9955dd655747619405)])]),(2,.ds 0x15 [(14,.dc 0x7f9f6795a765d6657c7619c36)])]),(33,.s 1 0x14000230060126 0x500810084761 0x80000002a61464607 [(43,.c 0 0x200000002261064202 0xd000002050084060 0xd0000802200e0447),(69,.c 0 0x2090001020404e4000 0x14002850404560 0x9014100a200a0445)]),(2,.ds 0x15 [(14,.c 0 0x2810006020010c0242 0x8001c082011000124 0xd01c580000084047),(0,.ds 0x6 [(52,.dc 0x1fe2788f0d805)])]),(0,.ds 0x6 [(52,.dc 0x23c560d805)])]
private def c0_25 : Cert := .s 1 0x100084000300044b1 0x20000040800108123e 0x100000004204a548f [(6,.ds 0x805761103c0d807 [(23,.ds 0x499162f875 [(46,.c 0 0x804084000210c0 0x10000000410024108 0x1008800800080508d)]),(36,.dc 0x49875)]),(8,.s 0 0x100800094018a4400 0x80080004100a0101 0x218088408020004417 [(57,.c 0 0x208080009401021000 0x200400430024102 0x8288401020805007),(62,.s 0 0x10008008001024016 0x18080001010025100 0xc088001420801016 [(10,.c 0 0x8088009001001000 0x4008000410800100 0xc080401420825402),(46,.c 1 0x8400010001114 0x4000008421800100 0x4000400420825014)]),(12,.s 1 0x8000410001107 0x200000009020800510 0x1420825417 [(46,.dc 0x5d1173b8be19c5611c24)])]),(23,.ds 0x6f99f4f9232ec9d13807 [(69,.s 0 0x80014008a0081 0x2800004100a4430 0x20028800800000449d [(12,.ds 0x7519c16 [(10,.dc 0x8bdbe6713e45c8f1985507805),(57,.c 0 0x200280008000824008 0x1410025020 0x28800140080108d)])]),(3,.dc 0x81d9a4fc6615c4f0fc1e03806),(12,.c 1 0x8400410001037 0x100804090008006b0 0x10080008400025687)]),(36,.ds 0x49875 [(0,.c 0 0x2180000080010a5208 0x10200001030424430 0x820800102048149d),(63,.dc 0x1ce)]),(55,.ds 0 [(62,.c 1 0x8408010001036 0x40004000200206b0 0x8421421686),(63,.c 0 0x2080800084014a1200 0x200400430420430 0x8288400020081417)]),(63,.dc 0x73cef2dc9d1dc6615c1e0580e)]
private def c0_26 : Cert := .s 0 0x2012004084610a4642 0x10100006500a01b8 0x420048023040456f [(67,.s 0 0x80280401c00084450 0x800200006300200a4 0x2a0008a200254de [(52,.ds 0x1f2698be1dc15 [(0,.ds 0x7 [(17,.c 0 0x88000008400020080 0x80210000410800450 0x82100002008214dd),(63,.dc 0x7f9cf4e90d2785709c05)]),(63,.ds 0x1ff [(29,.s 0 0x8c000000600081068 0x80010008410000000 0x800000823000143e [(57,.dc 0x1cf69d3a454e3)])])]),(62,.ds 0x7f9f25dd262e875198570f827 [(17,.ds 0 [(4,.dc 0x21f5cd3f434e72f88c19423),(33,.c 0 0x80080409400000480 0x8c000000c10800008 0xc080008a0082048e)]),(33,.c 0 0x80080409400004480 0x8c000000c10800028 0xc080008a2080449e)]),(0,.ds 0x7 [(17,.s 0 0x80020408400020004 0x280001c10820450 0x88280009a008014d5 [(3,.c 0 0x220401400820440 0x80000008410020090 0x88200408210001449)]),(53,.ds 0x7f53e474bf0f83209c05 [(57,.dc 0x4e91e0f41e)]),(23,.dc 0xbe1d467),(63,.c 0 0x88080009c00080040 0x80200400430004430 0x8280401a2008545d)]),(23,.dc 0xbe1dc15),(63,.ds 0x7fc15 [(29,.c 0 0x80a0401e00081008 0x80000008c10080024 0x8828000822000145e)])]),(51,c0_25),(45,.s 0 0x40002004604a4045 0x902018100245b0 0x90009c6040149f [(60,.s 0 0x1000008420000494 0x9090001c10800100 0x809020182080449d [(22,.c 0 0x9090009c00001080 0x1000200410400018 0x809020181000148f),(1,.c 0 0x9090201c00800000 0x1000000430004590 0x809000982080549e),(12,.dc 0xbe19c3f)]),(57,.ds 0x73cba [(7,.c 0 0x290201c40c20000 0x845042102a 0x29000982080508b),(63,.c 0 0x8290201800405000 0x200008010424128 0x8090009c7000110f)]),(23,.c 0 0x4090001c408a10d0 0x84500a4522 0x9020980000549f),(63,.ds 0x1ff [(4,.c 0 0xc0902018000a5000 0x208010424118 0x8090009c7000110b),(10,.ds 0x19c55 [(3,.c 1 0x10200030000401 0x901008100a 0x20846042100b)])])]),(64,.s 0 0x50000084408a104e 0x11090001c500a0120 0x10090009a2040500f [(53,.s 0 0x110800088400a4008 0x10000004500a1127 0x100a0000c20c0501f [(6,.c 0 0x100a0008000825008 0x10000080810424140 0x80008c7000104f),(43,.dc 0x1aa57d3e454ba09c1503405)]),(46,.s 0 0x1000400c400a1049 0x1000000670c20134 0x10080008a20c0501d [(62,.c 0 0x14080008c00804008 0x400c50001130 0x1008040826042501c)]),(43,.dc 0x2066f95b1d8670bc270540d),(4,.ds 0x25 [(0,.c 0 0x10900094400a1010 0x1000000670ca0100 0x10090001a20c05019)])]),(53,.s 0 0x10800084410a1048 0x1020000470c20134 0xa0008821c0569d [(57,.c 0 0x8280088801c00208 0x2200800304241a0 0x80a0000c6082508f),(43,.s 0 0x1080008441880650 0x100008045008100f 0xa00000208254df [(5,.c 0 0xa0008441884280 0x8000080451081020 0x80800080200056a7),(63,.c 1 0x2008001000100f 0x88031004650 0x10000004600a545f)]),(63,.s 0 0x1020008461420214 0x1000000450024523 0x80a000082048541f [(6,.c 0 0xa0008041425008 0x8000000850424140 0x8080008c2100104f)]),(1,.ds 0x9c1280d [(7,.ds 0xf81d [(24,.dc 0x13a478ed308350bc1f)])])]),(35,.s 0 0x200000408061420616 0x80000002504211a1 0xc200400a200814d7 [(60,.dc 0x7f5e43bcbf2dc650f405),(23,.dc 0x2f49c)]),(36,.s 0 0x200000009061424690 0x25042512f 0x52000012200814df [(23,.ds 0xbd [(19,.dc 0x5709c1dc15),(43,.ds 0x15b [(5,.c 0 0x200000008240005222 0x200081050804400 0x42000012008014a7)])]),(43,.ds 0x15b [(5,.c 1 0x80000002300044a1 0x9051001226 0x8200088240085087),(63,.dc 0x7f5ce)]),(63,.dc 0x7f5ce)]),(55,.s 0 0x200000408461420616 0x52000004504a0160 0xd2804002200814d6 [(23,.ds 0x2fc9c [(0,.dc 0x1e4739be5dd5f2f83605405),(43,.c 0 0x2012800084408a0640 0x50000804500a0084 0x42800002008014f6)]),(43,.c 0 0x2090800086410a1280 0x12000004700a0472 0xc2800802200014d7),(0,.c 0 0x2090800086410a1280 0x12004004500a0170 0x82804002204014d5)]),(12,.s 0 0x200200488020424602 0x5200080410c00160 0x50104004208254d6 [(3,.s 1 0x1008001000140b 0x200200088030800250 0x200000420c2105b [(7,.s 0 0x201000408410020000 0x5210000420c200c0 0x4200008030c0104b [(43,.dc 0x1e756d3a3b8e32383e)]),(46,.c 0 0x200408420420650 0x80d000000410c20000 0x80d200400020801459)]),(0,.c 0 0x201010488400021214 0x1200000430c20560 0x8210480020c054d5),(63,.c 0 0xa0d000008400420200 0x10080410421134 0x80d210480020005456)]),(23,.ds 0xbd [(43,.dc 0x15b38cbf0f426)]),(63,.ds 0x7f55b [(22,.c 0 0x20d000008400480240 0x210400410400430 0xd21040020008045f),(2,.c 0 0x20d0000080410a4240 0x210480050024120 0xd210480220080047)])]
private def c0_27 : Cert := .ds 0x19c [(10,.s 0 0x80c210014a5008 0x8000010424123 0x888000218c140b [(62,.dc 0x7c975494ba),(69,.dc 0x8a94d49492)]),(19,.s 0 0x10000421020484281 0x8000010c04134 0x21000882002080029f [(55,.ds 0x22f6f59c5dcba2740f [(22,.c 0 0x200080c00000480000 0x8000010400036 0x10088820000080297)])]),(4,.s 1 0x210008400030040210 0xc2100180101b 0x21000080002046520b [(8,.ds 0x20111c0e [(62,.c 0 0x4088800001801000 0x10008001010060100 0x10080c01021065012)]),(62,.ds 0 [(55,.dc 0x81df35f8ef3149723c6613c0e)])]),(17,.ds 0xbe23c3f [(24,.c 1 0x802001000018f 0x80c210010001c0 0x8080000102000f),(41,.c 1 0x802001000118e 0x2000008200008003c0 0x20000080000002120e),(2,.s 0 0x204008800000820240 0x10288001010000100 0x210280c01000021206 [(0,.c 0 0x210080800000021200 0x10200401010020140 0x288c01000801045)]),(55,.ds 0x1be [(62,.dc 0x2067c97f5d4ba1383e)])]),(7,.ds 0x1cf6f54e314bf2dc3e0dc06 [(1,.dc 0x7ddbe529223bcc22e8961dc2d)]),(2,.s 0 0x10208001000044242 0x10280800011005120 0x4088820021c41007 [(69,.c 0 0x200088800000044000 0x208001030c00160 0x280821020c05045),(46,.ds 0x172 [(9,.dc 0x73dbe6717e5dc921dc66)])]),(23,.s 1 0x88800010004360 0x2100080112b 0x1028080000000524b [(46,.dc 0x5d047)]),(55,.ds 0x1bf [(41,.c 1 0x8820010401122 0x200000020020440340 0x200000800021041022)])]
private def c0_28 : Cert := .ds 0x133 [(10,.s 0 0x280020601040c40008 0x80080804051481000 0x200080e0002108540b [(62,.ds 0x1f65f9755bd0f308951dc46 [(12,.dc 0x7ddbe5b0b72487519847)]),(33,.c 0 0x280080401041c40400 0x80000804051480108 0x808012208c450b),(8,.c 0 0x2000a0e04001081000 0x5010840500 0x808010618c5403)]),(7,.ds 0x21c6fcc427c3f [(23,.ds 0xbe1d467 [(33,.ds 0x10f [(19,.dc 0x8b52226806),(36,.dc 0x22d48807)])]),(33,.s 0 0x80000c010410c000b 0x84200004071400040 0x42808002204040cb [(69,.c 0 0x2800012004c4048 0x200200804010404000 0x200080800260040089)])]),(8,.s 0 0x210220600220844014 0x10200005051085000 0x4000801261881115 [(6,.c 0 0x10080205201804040 0x210020404031040104 0x2000a0e00260045007),(1,.ds 0xe [(23,.c 0 0x102a0201200804000 0x14200804010080100 0x4080a00240085116),(55,.c 0 0x14280004001080010 0x10020204231040104 0x2a0a00260041016)]),(55,.ds 0x1bf [(30,.dc 0x20773cf4)])]),(4,.s 0 0x90020601221cc0010 0x294000204011004008 0x204020800260c0501b [(9,.ds 0x2704a [(55,.c 0 0xa0c000400c0200 0x4250081012 0x4080800220c01213),(46,.c 0 0x4000000260cc4000 0x404050404210 0x804230841209)]),(55,.c 0 0x2900a0600201041010 0x90000804051080002 0x4080800260c81013)]),(2,.s 0 0x200c01040485043 0x290200204011404200 0x290020a00261841207 [(62,.s 0 0x90080e01001044200 0x94000204031c00000 0x4080800060c05206 [(33,.dc 0x17f5d50e3b4c22f8961dc4a)]),(55,.ds 0x1bf [(69,.dc 0x22a27c37),(67,.dc 0x871cf)])]),(23,.ds 0xbe [(55,.ds 0x1be [(62,.dc 0x872047c97e5dd6c434f72e84e),(33,.dc 0x22f7310e3d432)]),(33,.c 0 0x294200800000800240 0x10200405050080000 0x280000c0124008420b),(14,.dc 0x8fa2f811cc6b96f4889a1d032)]),(55,.ds 0x1bf [(67,.dc 0x871f773dbe5f90d3b49e19837),(33,.ds 0x1f773dbe5f90d3bcc42dc4e [(64,.dc 0x8197f3b4b426837)])]),(33,.c 1 0x80000080425000400b 0x2100004050300c0240 0x29000000022144420b)]
private def c0_29 : Cert := .s 1 0x800000880250001016 0x100200a1030824680 0x112000102200a5696 [(6,.s 0 0x1000002100180104d 0x10020080231040080 0x2082026006508f [(69,.ds 0x8b4f4 [(55,.c 0 0x200080000240061080 0x880050020040 0x808202208010c5)]),(55,.dc 0x1be5f94a3088f1943605405)]),(24,.s 0 0x4220011020004490 0x2000a001100400d 0x10008210210204bf [(55,.s 0 0x52200b0000020410 0x1000000230020027 0x280880221000417 [(7,.c 0 0x12a0810001040000 0x1200090210020022 0x40808202210200a3),(18,.ds 0x97 [(0,.c 0 0x12a0010200040010 0x1200810011000020 0x80880201000415)])]),(33,.c 0 0x1200021201000032 0x1200080030060484 0x40008002200644bf),(18,.dc 0x7914a49c961d42f09c1d05805)]),(5,.ds 0x53c930b807 [(55,.s 0 0x142800b0000080680 0x2200802308c0024 0x100a0800260841687 [(69,.c 0 0x2002800902000c0080 0x200880050081020 0x80830260801485)]),(2,.ds 0x2017dc17 [(9,.c 0 0x2008810400c4200 0x42200b0030880020 0x4020830260805007),(14,.c 0 0x2102008010000c4020 0x142200b0010804000 0x204020830200801027)])]),(18,.ds 0x14f24c07 [(55,.ds 0x22b [(62,.c 0 0x10080000040040680 0x4000880050000000 0x14080800200001696)]),(3,.ds 0x1e [(4,.s 0 0x1020821040001003 0x211000080000040210 0x21000081025004120b [(62,.dc 0x7c927)])])]),(3,.ds 0x7806 [(4,.s 0 0x10208210408a1003 0x2110000800200a0210 0x21000081027000120b [(62,.dc 0x7c927)])]),(55,.ds 0x1f3 [(69,.c 0 0x201280010200081090 0x12008900500a0000 0x80820260821495),(0,.c 1 0x880030000681 0x20090210801014 0x10000002600a1695)]),(0,.ds 0x6 [(4,.c 0 0x10200112508a0000 0x2110000800600a4210 0x210000810230005201)])]
private def c0_30 : Cert := .s 0 0x2052206100604e4040 0x910000210510a0320 0x9420083102140524b [(51,c0_27),(52,.s 0 0x200010200041424694 0x52000100504a4160 0x52108100000814df [(67,.s 0 0x840000102200840d0 0x80010000010840424 0x1080022084549f [(57,.c 1 0x1080001000102b 0x2308600a4 0x20080022002508f),(17,.dc 0x23827)]),(64,.s 0 0x140100100404e4040 0x270c24134 0x1001080022084101f [(60,.c 1 0x1080001000110b 0x230c40114 0x1000080022040501f)]),(29,.ds 0x1e43bc9c [(33,.c 0 0x205200800001080240 0x12100002100001b8 0x20000080023100072f)]),(23,.ds 0xbe [(7,.c 0 0x5200210210880068 0x2012100000000a4080 0x200000a0025002502b),(33,.dc 0x1f5791ce43c9c1d43605c0f)]),(18,.ds 0x92 [(24,.c 0 0x5200010200004052 0x12100000100405a4 0x1080020104449f),(33,.s 0 0x205000800040444240 0x10000040404497 0x500080021000056f [(57,.dc 0x730f6)])]),(33,.ds 0x7d5e543c9d0d41f03c07 [(57,.dc 0x1cc3d48d)])]),(38,c0_28),(43,c0_29),(35,.ds 0x47cbe [(67,.s 0 0x84220030810880000 0x2004008200e04b4 0x80000800030061487 [(6,.dc 0x6bd4b43c32),(33,.dc 0x8757643ce3158260580e)]),(10,.ds 0x538c515c0f [(33,.c 1 0x820070c00521 0x200000400210060122 0x20a21ce0403)]),(4,.ds 0x43826 [(62,.s 0 0x10000200a11040300 0x14000400821c00010 0x4000800270c20102 [(12,.c 0 0x4000800800c40000 0x10000200830020300 0x14000e00020421212)]),(40,.c 0 0x10000010811800300 0x210000400821460010 0x200000c00070061303),(41,.c 0 0x211000a008410e0200 0x10000020831c00100 0x1000820260ca1012)]),(7,.s 0 0x200020600801441081 0x4200010031c00060 0x52008108608a10c3 [(41,.s 0 0x200200200a214a0000 0x12000208100800e0 0x1000800270421062 [(18,.dc 0x7997f434f7398c72dc920d82e),(23,.dc 0x791cf47cf4398bf2302d)]),(33,.c 0 0x201000c000414e0002 0x4200000851c00060 0x5200800a208a00c3)]),(41,.s 0 0x211200200811000260 0x10200020a20c40104 0x10008002708c1066 [(17,.dc 0x8bd7e5bd4a434e32e88f13815)]),(33,.s 1 0x800000800270c00125 0x200000400010060362 0x200000400a21ce0007 [(64,.dc 0x8149b)]),(2,.ds 0x16 [(6,.c 0 0x10000800801c40040 0x210020600831020100 0x200020e00060421047),(57,.c 0 0x200020e00801060200 0x200000831c00120 0x200800060c21207)])]),(10,.ds 0x56 [(62,.c 0 0x84080200241c04008 0x80000401071460520 0x80e0122006540a),(40,.c 0 0x80080011041c40400 0x280000400071424120 0x200080c0102086540b),(23,.ds 0x6f8be [(14,.dc 0x8717f539264349f1d467),(33,.dc 0x8fe2f5fd4a4890e1541e)]),(55,.c 0 0x2810a0e00041081000 0x81000000250060122 0x808202214e1403),(33,.dc 0x8754e4990f3147707c0f)]),(4,.ds 0x43826 [(62,.s 0 0x94000201021c40200 0x90000600211000118 0x4000800270c2410a [(12,.s 0 0x90000601020044212 0x94000200010c00100 0x4080c00020c0501a [(17,.c 0 0x14080a00000820200 0x90000201010020110 0x80080c0100000121a)]),(55,.c 0 0x90080200201840210 0x94000800011400100 0x4080c00260c20012)]),(40,.s 0 0x11010c64108 0x290000400001424210 0x29000081005100130b [(29,.c 0 0x290080010001000208 0x90000401030000110 0x80c1102000101b),(55,.c 0 0x210080010000860200 0x10000400010021112 0x80080c10041c01013)]),(55,.ds 0x1bd2f807 [(1,.c 0 0x800a0020241c01010 0x90000200071440300 0x11080a002200e1212)]),(23,.ds 0xbe [(14,.ds 0x75 [(12,.c 0 0x81020021010800300 0x291000600000004010 0x210000a00010005303)])])]),(7,.ds 0x3f [(24,.s 0 0x5220431000040081 0x1200010230024022 0x408082022102408b [(6,.c 0 0xa0c21001000040 0x31060080 0x808002200640cb)]),(67,.s 0 0x80020421220024080 0x84200010010080060 0x42008102200a50cb [(18,.dc 0x1be25877),(55,.c 0 0x40a00302008a1080 0x2004000300a0062 0x80280c002200010c3),(23,.dc 0x1f25dd4249cba)]),(33,.ds 0x6fd0f2f875 [(41,.dc 0x22d52897),(36,.dc 0x22d48807)]),(55,.ds 0x6fcbe [(41,.c 1 0x8200100010a2 0x200200220020c400c0 0x1200800060ca1062)]),(23,.dc 0xbe1d467)]),(55,.ds 0x1bd2f807 [(33,.ds 0x10e0d416 [(62,.c 0 0x90080000201840200 0x94000800010400120 0x4080c00260c60006),(57,.c 0 0x280020201c00200 0x200200400030460126 0x280080c00260860007),(1,.c 0 0x90080020041c00200 0x81000800050480160 0x110808002200e0246)]),(1,.s 0 0x940802100010c0240 0x90020220031c00124 0x10a0820060c60206 [(57,.c 0 0x2a0820001c01000 0x80200200010440320 0x80080a00061061206),(12,.ds 0x65 [(60,.dc 0x2067916a),(17,.dc 0x87e076a97e5bd4a2e88c0d815)])]),(2,.ds 0x16 [(6,.c 0 0x10080a00000821040 0x210020600030060100 0x2800a0c20061441005),(57,.c 0 0x80280020041c00200 0x280020600070460124 0x2002a0e00020861005)])]),(33,.ds 0x438be1d416 [(62,.c 0 0x94000801001044208 0x90000000211c00120 0x4000c00260c2400e),(6,.c 0 0x290000401021860044 0x90000020211400108 0x200000c0027006400f),(57,.c 0 0x200200421021464202 0x880200800050404120 0xa80000c0026086000f)]),(23,.ds 0xbe [(14,.c 0 0x294020a30000804200 0x11200601010084160 0x281200c01000081247),(2,.c 0 0x294020a30000820200 0x112006010100a0160 0x281200c01040081247)]),(2,.s 0 0x290020e01001064200 0x152002100100a4160 0x285200830061480245 [(1,.ds 0xf [(62,.dc 0x1f53dc67),(12,.s 0 0x90020221000041004 0x90200210030404140 0x1200830020425066 [(9,.dc 0x1cc6bc4a)])]),(12,.ds 0x65 [(22,.dc 0x8be077d9e67316f510b413c36),(29,.c 0 0x5220431020000044 0x291200210010000320 0x294020a20020001205)])])]
private def c0_31 : Cert := .ds 0x1c753456 [(51,.ds 0x7fd9f310bd2387603805 [(3,.s 0 0x4000421421c60400 0x8000411400003 0x80084010200e140b [(69,.c 0 0x81080010000c1008 0x200008000410020000 0x208100020420c21409),(56,.c 0 0x4100420401881008 0x14314a0400 0x10840102042140b)]),(36,.ds 0x122 [(69,.dc 0x7f9c6498bf2307519855),(12,.c 0 0xc100001000425000 0x8000010c64120 0x8108001020841403)]),(55,.s 0 0x41800204018a1000 0x80080004100a0121 0x8188400021041403 [(22,.c 1 0x4000020010400421 0x2000004004100c1022 0x4008020400481003),(69,.dc 0x8a94d2f492)]),(12,.s 0 0x20c008420000840001 0x8000410001122 0xc000020420c25423 [(56,.c 0 0x204100400400421002 0x8000410c20120 0x108420020805403)])]),(55,.ds 0x1bf2f467 [(67,.c 0 0x8c1a0030600801000 0x800004044100e0020 0x81844002200e1403),(33,.ds 0x1ff43c05 [(24,.s 0 0x180420601040000 0x9000084411020120 0x9184004220060423 [(62,.dc 0x7f9f265d7557c952342b)]),(1,.c 1 0x4080220440502 0x40000a4010c00120 0x10000046500e0022)]),(0,.ds 0x5 [(40,.c 0 0x8180010441c01000 0x200000400471460120 0x208184480020061401),(63,.c 0 0x2000a06004414e1000 0x9000084450420120 0x9084004021081421)]),(1,.ds 0xe [(43,.c 0 0x51a00304418a1000 0x90000804500a0020 0x8180000021041422),(63,.ds 0x1ff [(24,.dc 0x7f9f26f997529424dc951540d)])]),(63,.c 1 0x4084031001520 0x2040206b0010440100 0x50000344414a1020)]),(33,.ds 0x434b703405 [(41,.s 0 0x88100020641c04008 0x80004080c50480120 0x8104080a200e440a [(60,.c 1 0x10408023004050a 0x2000000a0c11800100 0x200100000e0044400a),(69,.c 0 0x200000020460ce0400 0x4080c500a0120 0x81040a0a20c04408)]),(62,.s 0 0x80000401661464002 0x8c000000451c00128 0xc014084a2082440a [(56,.c 0 0x84000401461c20400 0x80014084c51400120 0x114485a2002440a)]),(23,.ds 0x8bd222e81d [(46,.c 1 0x4000210004529 0x404810800120 0x1000004e408a4009)]),(3,.s 1 0x1408421000040b 0x2801004850110c0000 0x28010000064142000b [(29,.c 0 0x289100000601000008 0x81010485410080000 0x811040122008040b)]),(63,.c 0 0x2890004014414e0000 0x80014084c51400520 0x9014085a200a4403)]),(3,.ds 0x7f4bd2dc1d [(29,.ds 0x15b4ccee03806 [(52,.dc 0x871a727467),(12,.dc 0x87067)]),(1,.ds 0x56c0e [(52,.s 0 0x85100210441800008 0x89010000450081000 0x81102000010e140a [(22,.dc 0x7f9a65bce72cc9a1981f)]),(12,.ds 0x67 [(67,.c 0 0x8c120030400801008 0x80000001410060000 0x810400500006140a),(22,.c 1 0x10402400000140a 0x20235010040000 0x10021041040100a)])]),(12,.s 1 0x140a4010001409 0xd020495010840000 0xd000030400c21009 [(45,.dc 0x7e5f1785c75bcbb)]),(0,.ds 0x5 [(40,.c 1 0x14080011800409 0x8000491010040000 0x8000010441c20009)])]),(23,.s 0 0x51204314408a0000 0x1014084c500a1120 0x134485800005403 [(67,.c 1 0x14004c10001423 0x4020435010880020 0x4020030c00825003),(69,.c 1 0x14084010001521 0x10000354508a0020 0x1000081c400a5101),(45,.dc 0x6996d4786615c0f)]),(12,.ds 0x7fc67 [(67,.ds 0x21c69d3303806 [(17,.dc 0x1f25d54a5088d)]),(1,.ds 0x69c0e [(43,.c 0 0xd120031400021000 0x1000080410060020 0x8100081020045402)]),(0,.ds 0x5 [(40,.c 0 0x208110401400461000 0x10430424120 0x8114091820005401)])]),(0,.ds 0x5 [(40,.s 0 0x200110411801444000 0x10470424120 0x114081c61020401 [(67,.c 1 0x8014000810004421 0x401430060020 0x8000010c20024001),(63,.ds 0x1fe [(24,.c 0 0x14090c01000400 0x401c31060120 0x8014481020064401)])]),(63,.dc 0x871ff79cc42d09f23c55)]),(1,.ds 0xe [(43,.c 0 0xd020031441080020 0x1000804510c0000 0x9100001020064422),(52,.c 0 0x8d000210441480000 0x80110000450440120 0xd1100100200e4402),(63,.c 0 0x890202014414e0000 0x84000030471404120 0xd0040358200a4402)]),(63,.c 0 0x2890206014414e0000 0x84000030471404120 0xd0140b58200a4400)]
private def c0_32 : Cert := .s 0 0x280120621041424200 0x50000100504a4160 0x285104210001081247 [(64,.s 0 0x5120010640ca4040 0x110000214500a0120 0x10124021200405007 [(46,.ds 0x815f779dbe5c9472fcb426817 [(12,.c 1 0x4000410401105 0x5000410000c00160 0x11000400400025025)]),(55,.ds 0x1bf [(41,.c 1 0x10040204504a0006 0x20200c01160 0x110000006400a1126)])]),(33,.s 0 0x80004021451c00240 0x810004004404a0186 0x11844002100a4246 [(62,.ds 0x1f63dce31dc3e0ac16 [(9,.c 0 0x80001640c20200 0x4004000450420024 0x4184400200804006)]),(69,.c 1 0x4020010c00125 0x800012000841e0 0x1080020640c24085),(5,.dc 0x719be6550e38c761343d0ac05),(0,.c 0 0x80180001641c04040 0x810004004514a0104 0x11844002000a4285)]),(7,.ds 0x3d [(1,.s 0 0x4024030040ca5080 0x80100200051424000 0x811042004010810e2 [(36,.c 0 0x5000210010824060 0x80100201041424080 0x81104001051481022),(55,.c 0 0x841a0230441c00000 0x810000004514200e0 0x1184200010081062)]),(55,.s 0 0x40a0030440ca1080 0x280100600441420020 0x2801842000110810c0 [(60,.c 0 0x2011a0600400000000 0x1000020411c00000 0x184020001c01081),(0,.c 0 0x2000a06104408a0040 0x801000004514a0020 0x80184010001c010c1)]),(23,.c 0 0x2051206104408a4040 0x810000214500a0020 0x280124621000005081),(34,.dc 0x791af53d142dc9a1dc32)]),(55,.ds 0x6f914 [(67,.c 1 0x4400410021027 0x40204300008a0060 0x80020020400801007),(69,.dc 0x8bde465d4d508bd2d49a19832),(23,.dc 0x1f2791c75dd6f508ba27036)]),(23,.c 0 0x2051206104408a4040 0x810000214500a0320 0x280124621000005207),(34,.dc 0x791af53d142dc9a1dc32)]
private def c0_33 : Cert := .ds 0x1c6 [(38,.ds 0x133438660780e [(8,.s 0 0x14000004220800047 0x10000005451081100 0x200120601661085007 [(55,.s 0 0x214120604000800040 0x10000004470000107 0x2001a0600461081007 [(33,.dc 0x434c42f49a)])]),(7,.c 0 0x84080001441c810c0 0x280120604451400008 0x2001a060122008508b),(55,.ds 0x1be2f407 [(1,.c 0 0x90180200201000240 0x94020204031c00000 0x41a0000660c81006),(2,.ds 0x15 [(6,.c 0 0x90180200201801040 0x290020604011000000 0x2001a0400260401005)])]),(23,.c 0 0x204120600440884040 0x90000005450080200 0x29012060120000520f),(2,.c 0 0x84120401041480040 0x290000204071404200 0x210120601220005207),(0,.c 0 0x80100401641481048 0xa80020004451400000 0xa10120200220005209)]),(3,.s 1 0x1c48021000100b 0x2801306a1001800200 0x28010020064142120b [(40,.dc 0x8a61981dc150d273bcc523c3f),(19,.ds 0x8a61981dc15ad4f49cef2743f [(22,.dc 0x1a75ccb4),(23,.ds 0 [(45,.c 0 0x10020040008000a 0x10021410880000 0x11402100080008b)])]),(64,.ds 0x205719173dcef2dc07 [(6,.ds 0x81dc153d153d4b50cc06 [(53,.c 0 0x100000440c2104a 0x20080450420000 0x1012400002000100b)])]),(6,.s 0 0x8000c081451c00040 0x80030220661420080 0x12c68023002100a [(69,.c 1 0x1c020210001089 0x100214608200c0 0x81660421009),(0,.ds 0x7 [(53,.dc 0x719ae6555b38c3d07805),(17,.c 0 0x80110401401801040 0x8000c080411020080 0x11c681210001009)])]),(29,.s 0 0x281130601401000200 0x850000a0430000081 0x413042122000108b [(51,.c 0 0x20010840000100120a 0x8001410000000 0x410042142000108b)]),(7,.ds 0x3c [(46,.c 0 0x84100000641c01008 0x81000400451420000 0x110c400200021089),(43,.c 0 0x20110002144182000a 0x805020080450020000 0xa0412000020000108b)])]),(50,c0_32),(55,.ds 0x1be438bd19807 [(51,.s 1 0x4008020030c00185 0x2000004000010003e2 0x4000420420ca0067 [(64,.dc 0x8154c4589b19c33),(12,.ds 0x67 [(6,.dc 0x22f531163bcbb2d4660cc0e)])]),(43,.ds 0x1f76f55b3bcc21283f05c0e [(53,.s 0 0x10020000060820085 0x110000804100a0042 0x11800004610810c7 [(9,.dc 0x1e4270671342f),(5,.c 0 0x100a0000001881080 0x10100080011000020 0x180080460081087)]),(64,.c 0 0x4180090200801040 0x10000804500a0026 0x111800206600a1007),(5,.c 0 0x40800b0200881080 0x200100080011080220 0x200180000661001287)]),(7,.s 0 0x85000030441ca0041 0x2011206004500a0020 0x2801a0620201401081 [(29,.c 0 0x2801a0600601001000 0x81000010411080062 0x51800302200810c3),(1,.c 0 0x40a0030640c21080 0x80100200451420020 0x811802002010810c2)]),(1,.c 0 0x90180200201001240 0x94020230031c00120 0x51a0030660ca1006),(2,.ds 0x15 [(6,.c 0 0x10180200200821040 0x210020600030020100 0x2801a0420261401005)])]),(33,.ds 0x43405 [(62,.ds 0x871f25d91f310ba2d08d0fc0d [(2,.dc 0x69d5c3d8c71d815)]),(6,.s 0 0x80000081451c00140 0x200110420c41404002 0x280100080a30024186 [(64,.c 0 0x100401c40424042 0x100100a0450420100 0x10110020a20804007),(0,.c 0 0x80110001c41c00040 0x280000480471424100 0x200110401a20024085)]),(7,.ds 0x2dc3d [(1,.c 0 0x81000021441c80080 0x80110080c50400020 0x1110080a200a4082),(23,.c 0 0xa811000214408a0000 0x10104806500a0020 0xa80100000a100040a1)]),(23,.s 0 0x290100021800804200 0x11010480c400a4006 0x2811000006500a0326 [(0,.c 0 0x81110481c40080000 0x291000000450024320 0x210110080a00824205)]),(1,.c 0 0x901100a1801000200 0x90000000230424120 0x1110080e604a4006),(2,.ds 0x15 [(14,.dc 0x21d69d5d43876)])]),(7,.s 0 0x4030031840ca5080 0x1000080450424062 0x281110201c010810e2 [(51,.c 1 0x40080200300240a1 0x4010008a1062 0x4000420421485083),(46,.c 0 0x85100010441ca0040 0x10004004700a4020 0x80100400821405081),(29,.ds 0x790ef [(0,.c 0 0x81110011c01081040 0x281020280410000020 0x2001302018210010a1),(5,.dc 0x5702b)]),(0,.ds 0x49c06 [(19,.c 0 0x280120201400c00000 0x80010080410480020 0x200110280800084081),(52,.c 0 0x281100210441820040 0x10100004500210a0 0x280110200001405081)])]),(12,.ds 0x66 [(51,.c 1 0x4008020430c00105 0x421000401362 0x14000400420825027),(1,.s 0 0x15020230010824060 0x10110281800424300 0x1110001c10001266 [(67,.c 0 0x84110011800801040 0x80020020010004020 0x130021c20025006),(29,.c 0 0x10110281800001240 0x14020230030000120 0x51300b0c20001006)]),(0,.s 0 0x130411c00801000 0x210000200c30024320 0x290110681020425205 [(60,.dc 0x7917256d22479153b4bd),(6,.dc 0x811af5dd6c56d1e4548c1d032)]),(23,.c 0 0x81110481c00001040 0x291000200410024320 0x2141302b0800825204),(2,.dc 0x8be1c6b56f5352223c770c815)]),(0,.ds 0x7 [(36,.c 0 0x1100011041ca0040 0x2110000000700a4320 0x290108281021404205),(23,.c 0 0x11304104408a0040 0x211000000c500a4320 0x290138680800004205),(2,.s 0 0x2000204100604a4044 0x118080850424120 0x290138680821000205 [(60,.c 0 0x210130600801004200 0x11000080810004100 0x1130400020400005)])]),(1,.s 0 0x94118290801800040 0x90020220031404120 0x11380a0c604a4006 [(9,.dc 0x6715c4984e),(36,.dc 0x87a076756f57126318b62708f)]),(2,.ds 0x2f415 [(6,.dc 0x22f6b56f56d4d488b41d032),(14,.c 0 0x294120230001804200 0x11000601010084120 0x281118481001080204)]),(23,.c 0 0x950000314408a0240 0x2010206004500a4120 0x2901386a1800004200)]
private def c0_34 : Cert := .s 0 0x80020011651c40108 0x290010680461424210 0x21000c214a3002430a [(60,.ds 0x1e419405 [(24,.c 0 0x10a0421c00040008 0x1014080411000110 0x94000a2104401b),(22,.s 1 0x34421010400010 0x20000020020044121b 0x103042160000100b [(35,.c 0 0x211000200810040200 0x10020420800400010 0x1020420210001003)]),(41,.dc 0x6f94a38cbe2584a10c25),(55,.dc 0x22a6f9725a8e32f89710c26)]),(41,.s 0 0x2900002204418e0200 0xc080c500a0102 0x29000c200a20444212 [(3,.c 1 0xc08021040101a 0x100002a0021c40210 0x100002006600e120a),(12,.s 1 0x8c080810401110 0xa0420c40300 0x10080200c20865010 [(1,.ds 0xe [(55,.c 0 0x80080020400c01000 0x90000280430460300 0x1008c200020061212)])]),(55,.c 1 0xc080230400112 0x2900002a0001c40300 0x2900002006600e0212)]),(19,.ds 0x9a [(53,.s 0 0x100a0000c00884008 0x4080c20480013 0x9008400003000430b [(38,.ds 0x8113427877 [(34,.ds 0x117 [(14,.c 0 0x80020000410880300 0x10000004400080010 0x90000004010004303)])])]),(55,.s 0 0x8000c400400480003 0x290000284430400200 0x21008c200220800213 [(8,.c 0 0x88600200880010 0x21000c204010000100 0x210084004620800013)]),(23,.s 0 0x290000201c00880200 0x10480e0008401b 0x29000c20421000420b [(8,.c 0 0x200000601c00884010 0x10014004c10080100 0x21001c604200004013)]),(0,.c 0 0x290000601420484200 0x8001c084c10400010 0x21001c200a20004319)]),(62,.ds 0x1f2 [(36,.ds 0x49c97 [(45,.c 0 0x4000201060c24010 0x4204010025100 0x400506044101a),(14,.c 0 0x9000c005001840200 0x84008080010004100 0x14004004201005212),(12,.dc 0x19c2cc65)]),(55,.s 0 0x8400c084451c00000 0x80000400661420012 0x1008c284230060202 [(8,.s 0 0x1000c604001040002 0x14000200431800100 0x408c004620801012 [(30,.c 0 0x4080200640840000 0x10004004450000100 0x10084604200040012),(17,.c 1 0xc000210001112 0x4000600000820100 0x600601021012)]),(12,.c 1 0xc404010021012 0x4000204420860200 0x84000480420c01012)]),(12,.ds 0x65 [(51,.c 0 0x14000000420c64200 0x10008000010024110 0x4008400420c0101a),(18,.c 0 0x90014200800041210 0x94000084410400100 0x4014400c0040511a)]),(18,.c 0 0x84000600c41444008 0x90014084451400300 0x1401c004a0000421a)]),(55,.s 0 0x210080600441460200 0xc080450420112 0x100ac210221800212 [(67,.c 0 0x800a0010600801010 0x80000404410060000 0x84400220061013),(38,.c 0 0x2100a0604001040200 0x4230c00110 0x10080000661c01213),(12,.s 0 0x200020610420c20010 0x10080080410460300 0x210084600020041213 [(51,.c 1 0x8000030c00101 0x200000400000441312 0x400420821013)]),(0,.dc 0x815aa6556a51d0f2f84d09805)]),(12,.ds 0x65 [(51,.c 0 0x210000401420464200 0x8000410c00110 0x21000800002082521b),(0,.ds 0x5 [(38,.dc 0x1361141d)])]),(0,.ds 0x5 [(38,.dc 0x4d90d1141d)])]
private def c0_35 : Cert := .ds 0x1bf2f416 [(67,.ds 0x8714a4cc9f25c6603806 [(17,.c 0 0x842a0030400800040 0x80004400410020000 0x284000210001047),(33,.c 0 0x80080420400840000 0x84204004410080060 0x42840002208c0047)]),(41,.s 1 0xc020230c40104 0x200000220001400362 0x10000006608e0066 [(43,.s 0 0x2000a0041081240 0x2002000804300e0026 0x200080020661861006 [(60,.c 0 0x10080020201001200 0x11000080010800000 0x201080000620841006),(64,.c 0 0x100800004400e0040 0xa0470820004 0x10080020220841026)]),(12,.ds 0x67 [(6,.dc 0x22e5b5162ec33)])]),(33,.ds 0x8bdce6f9974dd0d2783605405 [(62,.s 0 0x14080000441c00200 0x4484451420020 0x10084084230040206 [(8,.c 0 0x10080404201840000 0x14004004011000100 0x4084000660860006)]),(43,.dc 0x22a56cbe2704a0bc0d),(1,.c 1 0x4000230440106 0x4001c00360 0x10000046618e0026)]),(12,.ds 0x66 [(51,.ds 0x6711603806 [(17,.ds 0x8b5f25d4ba23432 [(57,.dc 0x1cf2fc4a)])]),(1,.ds 0xe [(43,.c 0 0x150a0010400860200 0x1000080410021024 0x10280080020041246)]),(0,.ds 0x6 [(38,.dc 0x811cc6f937454671383605405)])]),(0,.ds 0x6 [(38,.dc 0x739be4dd15310b42783605405)]),(1,.ds 0xe [(43,.c 0 0x100a0080001840200 0x5200090010080060 0x152800104610a0246)])]
private def c0_36 : Cert := .ds 0x8a9f66fc5d0d406 [(32,.s 0 0x20000504100202862 0x40401084000602111 0x60081400000440be3 [(63,.s 1 0x400420100400172 0x4040a4000442304 0x5484000002076 [(11,.dc 0x1925cd5c53c5e09006),(0,.c 0 0x8081400000440040 0x5084100400034 0x8084084100002345)]),(50,.s 0 0x81000000242200 0x20400420000602962 0x200854001000008f6 [(0,.c 0 0x81400000440040 0x200050001006000b4 0x84000100042b95)]),(41,.ds 0x15c52cab [(4,.c 0 0x81020000202200 0x40000180100602110 0x60081100100040812),(2,.c 0 0x81020000640200 0x40000180100600124 0x60081180100040846)]),(2,.s 0 0x81100100000240 0x60401084000600121 0x40480480000440347 [(11,.c 0 0x81104100240000 0x20400404000200802 0x40081480000440807)])]),(30,.s 1 0x200014000420000b4 0x264400420002040321 0x44400024040202195 [(43,.ds 0x574ac [(1,.s 0 0x81000040040200 0xc4000a0040200090 0xc0810200002020e2 [(2,.dc 0x1f26114a3d496138370bc15)]),(6,.c 0 0x200081000002242000 0x28400080000202040 0x280810200400400c5)]),(1,.ds 0x65d67530440f00e [(5,.c 0 0x8080000040240280 0x44404120040002004 0x4c0851000002020a6),(6,.ds 0x37 [(58,.ds 0x1d4 [(7,.c 0 0x800000400000c0 0x400000040000000 0x81000000040082)])])]),(44,.ds 0x7c5d16f9664d0f72b03f0d817 [(8,.ds 0x1352b444 [(65,.c 0 0x80100040040050 0x20001004040000100 0x4081120000002155),(25,.c 0 0x4081104000042000 0x400024002002150 0x81000042040055)])]),(6,.s 0 0x40400420042000141 0x220004004040202084 0x240485024000042105 [(63,.dc 0x1fe74c43)]),(50,.ds 0x197 [(41,.c 0 0x81020000242200 0x280000000402021a0 0x228085000042040094),(8,.s 0 0x200081400042040000 0x28400000040200100 0x2c085000000242005 [(4,.c 1 0x4000000040002111 0x220004400002240010 0x24005000002202101)])])]),(44,.ds 0x59816 [(8,.s 0 0x224000104002202042 0x400024001203114 0x220081000003041016 [(0,.c 0 0x200080100000042050 0x20001004002202100 0x81100001001155)]),(58,.s 0 0x200000104001242a60 0x401004003600002 0x811000020038e2 [(2,.c 0 0x81000001401240 0x401104002600820 0x200480100001041806)])]),(58,.s 0 0x200000400003202a62 0x404084000603184 0x854040020418e6 [(66,.ds 0x85d34 [(7,.c 0 0x200081000003042000 0x40400004000003080 0x40481400000041862)]),(63,.c 0 0x208081000000041200 0x405084003400104 0x8084404003003866)]),(63,.s 1 0x5484002001034 0x204000420002042331 0x40040a4001403105 [(6,.c 0 0x208080484000042040 0x10a4002402102 0x8085000003001047),(1,.ds 0x65d5f531352d0440b82605c0e [(11,.c 1 0x4080000401816 0x810a0001440000 0x85004000043016)]),(11,.c 0 0x200081400001441010 0x8001024002400800 0xc0840a0001003815)]),(50,.ds 0x65816 [(8,.ds 0x43 [(21,.c 0 0x200081400000040050 0x4001020000200100 0x4084020000201057)])]),(2,.ds 0x16 [(8,.c 0 0x4081004001240040 0x220000424003200100 0x220081400002041007)])]
private def c0_37 : Cert := .s 0 0x44005101000046204 0x128001084800604180 0x6c0045048022028ae [(24,.s 0 0x40580104c090 0x120001004801000128 0x4400518000000e1bc [(54,.ds 0x1b61dc5e1182e08c0f [(7,.ds 0x3b [(68,.c 0 0x4005000800044080 0x100041004001004000 0x40441048010008a8)]),(63,.c 1 0x10000548000000401a 0x100040480000040930 0x4100480100492a)]),(63,.s 0 0x1001001048120 0x100004484001002016 0xc00500480000e12e [(11,.dc 0x7f9f7615344991c1780d)]),(1,.c 0 0x44004184801042004 0x58010089b0 0x4400518100000e92e),(11,.c 1 0x44004180000002894 0x140100004c090 0x4400518480100e004)]),(15,.s 1 0x12000148000044090a 0x100000080040409394 0x2000040484024189e [(5,.c 0 0xc000000840608280 0x60004580040401024 0x14c005180800241086),(44,.ds 0x163 [(9,.c 0 0x4001000800408208 0x20001104040601010 0x10400010084004101e)]),(50,.ds 0x197 [(30,.c 0 0xc000000040208280 0x120001400040040108 0xc00500000024019e)])]),(30,.s 0 0x44004181040042204 0x100001400042000138 0x6c0051848002021ac [(1,.s 1 0x10000400001aa 0x44181000042384 0x4518480020202e [(4,.ds 0x24 [(8,.dc 0x65982478f71b426)])]),(54,.s 1 0x10c000400042200090 0x100001400002040338 0xc0010848002001a8 [(44,.c 0 0x40104840040200 0x104000004802200090 0x40411000402001a8),(50,.c 0 0x44000040040200 0x10c000400042200090 0xc0450000002001a8)])]),(54,.s 0 0xc001000800644280 0x100001400002404938 0x4c0441808002019a8 [(38,.s 0 0x104001500002404012 0x8001004000605088 0x108040400002041b1a [(66,.dc 0x21709c1e)]),(1,.ds 0xf [(8,.dc 0x10c27)])]),(4,.ds 0x23 [(8,.c 0 0xc000101000206000 0x1400002046110 0x28005005800241102),(12,.c 0 0x8001001000644a08 0x144001580002406010 0x6c00418480020380a)]),(12,.ds 0x67 [(21,.ds 0x2b40f [(46,.c 0 0x1400000044b00 0x4001004800204028 0x44004000800001b0c)])])]
private def c0_38 : Cert := .s 0 0x220000400803240a62 0x2400020941201094 0x1600014001424019f6 [(54,.s 0 0x208000020841241281 0x140001400803600130 0x1480411200404019c1 [(32,.s 0 0x8001100900600081 0x2001420000400072 0x8040400800240bf3 [(68,.c 0 0x40100900000a40 0x100001000800040030 0x108041020000240ac1),(66,.dc 0x855b66151c2ac961784e0ec05)]),(1,.ds 0x7ad4b0ec2d0980e [(63,.c 0 0x41020001440b00 0xa001000040401020 0x8040000840041952)]),(61,.ds 0x1ee [(30,.c 1 0x202000000842200090 0x20405000002403c0 0x200041000802040310)])]),(63,.s 0 0x300001400000448246 0x2401020901401010 0x308000400941041817 [(25,.s 0 0x1000802040250 0x2401000000002920 0x8000020842003971 [(2,.c 1 0x401020040001105 0x400020002040b60 0x842001865)]),(8,.ds 0x43 [(61,.s 1 0x1000141001114 0x200000400000042142 0x400941003056 [(15,.dc 0x5ccc51fc0e)]),(13,.dc 0x8a9fe61572478f72486c0d80d)]),(5,.s 0 0x200401000801441201 0x100001420000402006 0x10840000090100b027 [(30,.c 0 0x300000400800042206 0x401020800008020 0x10800140004000a027)]),(13,.dc 0x8a8921b836)]),(15,.s 0 0x40001000801608341 0x2400020841201094 0x360001400040441197 [(11,.ds 0x5885d [(68,.c 0 0x400100801208800 0x100001000801240090 0x100401020000041805),(69,.c 0 0x200000100800248800 0x40401000800600010 0x42001120000409885)]),(5,.s 0 0x300001500000408006 0x20401020041601021 0x300400420841041287 [(66,.c 0 0x220000400801240222 0x40401020801208000 0x600014000400090a7)]),(44,.ds 0x162 [(9,.c 0 0x20001000800048202 0x102001020000600014 0x120400100840441017)])]),(0,.c 0 0x200000000941241294 0x120000500803202860 0x400011001404039f5),(13,.ds 0x6e [(25,.ds 0x598cd [(8,.c 0 0x802042040 0x2401020000002100 0x2001100840041010),(66,.ds 0x8582d [(11,.dc 0x1d66111f33c6d1985d0ec26)])]),(65,.ds 0x82d66 [(61,.ds 0x1ee [(11,.c 0 0x40001100101401010 0x22001000800440000 0x60000100800043810),(6,.c 0 0x20000100800042040 0x42001000000402100 0x60001000941441100)]),(41,.ds 0x14f [(32,.c 0 0x40000100900400050 0x20001000800040020 0x40001020000442b50),(4,.c 0 0x1000801441210 0x60001020000402100 0x840000120841003910)])]),(44,.ds 0x166 [(1,.ds 0x5891f3d0b4254460c80d [(9,.dc 0x184599063d8921b4660b426)])])]),(44,.ds 0x167 [(7,.c 0 0x200400000943401000 0x20001200404008e0 0x100401100800041862)])]
private def c0_39 : Cert := .ds 0x22a6d85d [(68,.s 0 0x100001000101004050 0x80011240002050a8 0x108040100000041a78 [(30,.c 0 0x44104000240240 0x100001004000200038 0x80451200400000e9),(50,.s 0 0x8001020000244809 0x100001000101005030 0x8044020101201a69 [(7,.dc 0x6d997534c51943f0d82e07405)]),(0,.c 0 0x40104001240a60 0x108000004101201090 0x80411001000058e9)]),(44,.s 0 0x200001100103404070 0x200102400060508b 0x40100000041b7b [(30,.c 0 0x200040000042040300 0x20001240402000f0 0x4110000004037b)]),(50,.ds 0x65836 [(8,.s 0 0x200041400041045000 0xa001020000204101 0xa044020043201053 [(32,.c 0 0x41000100044100 0x5400000004052 0xa044020000240143)]),(0,.s 0 0x200044000001640240 0x80004001436010b0 0x80450001400052c9 [(11,.dc 0x65584408ca308af258741945e)]),(63,.s 0 0x20000100014144400a 0xa000420042405030 0xa04502000004124a [(11,.dc 0x1b6659845d4ca254661740d)])]),(63,.s 0 0x208001020000444a09 0x2001404002404072 0x804042004300185b [(8,.dc 0x1fd6d94b408ca3089611805),(32,.s 0 0xa0000a4100400000 0x148000040403b 0xa041024000044a0b [(6,.c 0 0x40480000440040 0xa0000a4100400000 0x804100010000404b)]),(43,.ds 0x56c2f [(61,.c 0 0x200040000043004a40 0xa000080040005010 0xa041000000041a4a)])]),(6,.s 0 0x20000140000204404a 0x2001024041604081 0x24004048004144110b [(32,.dc 0x85db65c95f41cb411c1d03405)]),(0,.s 0 0x200000004141241290 0x40040484003600120 0x40041080140405199 [(11,.c 0 0x200041000103444800 0x1484000604090 0x40040004000241881)])]
private def c0_40 : Cert := .s 0 0x1001141045200 0x4040518000040e140 0x34000450014300b046 [(21,.ds 0xae0b81e [(32,.c 0 0x40005181100004240 0x401004000204128 0x14040458010004010e),(30,.c 0 0x140001001040008340 0x404184040200020 0x34040558000004010e),(38,.c 0 0x40000105000209244 0x100401004000240100 0x34000150000004500e),(12,.c 0 0x40404181000209240 0x300000400000240124 0x34040558000004500e)]),(7,.s 0 0x100001401042444002 0x4000418404040e0c0 0x14040518000300b04a [(32,.c 0 0x40405581000444000 0x10041004040a8 0x14040418010000206a),(69,.c 0 0x4040418104040d040 0x2000000040404060a0 0x240405184000043028),(5,.ds 0x2e [(68,.dc 0x75d62494f531c961e86c0f42b)])]),(3,.ds 0x1d [(68,.c 0 0x400504100a240 0x100401000041040000 0x108005104100043008),(63,.ds 0x1fe [(24,.dc 0x1724d8c51f80f),(38,.dc 0x61d3425c7a1b032)]),(38,.ds 0x136 [(30,.c 0 0x40400101040008240 0x200000404042002000 0x24040150000004200a)])]),(5,.ds 0x2e [(30,.s 0 0x8001001040040200 0x300001400002002026 0x348404181040002006 [(15,.c 0 0x208001100000048220 0x140405480000000000 0x48404100040008026)]),(63,.dc 0x8a9fe49902328c22544f)]),(63,.s 0 0x300001400103044006 0x40508000040e340 0x30800440104004b246 [(38,.ds 0x137 [(6,.s 0 0x100001405002042002 0x400004141403104 0x10800100014300d046 [(69,.dc 0x22a49476)])])]),(38,.ds 0x136 [(30,.c 0 0x40400101040008240 0x1004042040100 0x340401500000042106)])]
private def c0_41 : Cert := .s 0 0x140001081000446300 0x2001024141605094 0x36000048014300313e [(55,c0_36),(62,c0_37),(35,c0_38),(54,c0_39),(11,.s 0 0x320001401002444002 0x420050a4100605094 0x360404180102001817 [(24,.s 0 0x2001021001004085 0x14000558000000e010 0x6200410000004a887 [(58,.ds 0x1fe74d7557d361f817 [(68,.dc 0x895d75993331c921b45e0ec15)]),(38,.c 0 0x20001001001044802 0x10800140400000c090 0x6800010400004a887),(63,.c 0 0x800100100004c800 0x1020014a0001004010 0xa00402100100a807)]),(15,.ds 0x1765894d2587a [(63,.dc 0x1fd75c16)]),(63,.s 0 0x20a001020102405001 0x405084000406016 0xa004425000043807 [(68,.c 0 0x401021000044800 0x108001004100005010 0x8404024100003805)]),(13,.ds 0x6d [(58,.c 0 0x240405180102401000 0x1005000440880 0x140404581000043802)])]),(58,c0_40),(15,.s 0 0x40004180041409254 0x322000404041640022 0x36000558000004111f [(7,.dc 0x52c3b0b406),(63,.s 0 0x200001000041440309 0x102000424041401016 0x10800140000000917f [(43,.dc 0x57c0e),(50,.s 0 0xa000020041409241 0x1400041440138 0x20a00502000004110f [(68,.c 0 0x8001000000040228 0x100005000000008050 0x800402004100906d)])]),(41,.dc 0x52c2d)]),(6,.ds 0x36 [(8,.s 0 0x220005500002004042 0x2001024141205004 0x220004001143041106 [(0,.c 0 0x200004405101006044 0x20001000002246100 0x208005104141041105),(13,.ds 0x1854886c [(44,.c 0 0x200001001103040100 0x2001124000002040 0x20000101040043142),(63,.ds 0x1ff [(24,.c 0 0x80a000405001040000 0x1024001000100 0x80a005000000002042)])]),(63,.c 0 0xa000425040005040 0x200004000143004104 0x20a005024103041006)]),(44,.ds 0x166 [(68,.dc 0x186594961b03205405),(0,.dc 0x20b41407)]),(63,.s 0 0x100104044404a 0x300004484143404004 0x20a00502410304100f [(13,.ds 0x1722cc6c [(30,.dc 0x1eb570f5)])]),(50,.s 0 0x20000100014144400a 0x122000420042405085 0x20050200002430cf [(36,.ds 0x122 [(69,.c 0 0x200005000000446040 0x2001001040604080 0x400104000304d),(32,.c 0 0x1001100404048 0x122001000000644080 0x12000400010004200f)])]),(0,.c 0 0x200001401101444008 0x160001084002606040 0x3400000801410030cd)]),(0,.ds 0x8be0b7f5975c9653d4cf19405 [(3,.ds 0 [(30,.c 0 0x240004184000242210 0x128000405042202080 0x48005181040000099),(9,.c 0 0x40004085100243210 0x120001404002602000 0x48005180100401019)]),(5,.c 0 0x208001000140445280 0x120001401003604020 0x480041811412030a5),(9,.c 0 0x8001001140445200 0x120001404002604010 0x68004184140203005)]),(44,.ds 0x167 [(24,.c 0 0x1021001046108 0x220001040000060a0 0x10200110000004013e)]),(50,.ds 0x197 [(30,.s 0 0x8000021040242280 0x120001400002202128 0x2080050200400001be [(61,.s 0 0x1401040040108 0x22000000040202280 0x20200500000200231e [(63,.dc 0x7f9ee61d7332c6d1284708c1f)])]),(63,.ds 0x2237f9ee53843 [(13,.ds 0xcf1b466 [(3,.dc 0x7ac1e)])])]),(63,.ds 0x88dfe7b95b539362cc43 [(13,.s 0 0x10a1001042308 0x302000484002002032 0x30800140014204111a [(22,.c 0 0x8000001100043208 0x2001024000402000 0x20800140010040103a)])])]
private def c0_42 : Cert := .s 0 0x300100408806088002 0x420441a4800082080 0x340145580024406003 [(55,.s 1 0x40001020024400881 0x200804528002080082 0x24080508c022402003 [(5,.s 0 0x200101428004400002 0x40005180002402021 0x240184580004082083 [(29,.c 1 0x4011a0020000081 0x2000004280020020a2 0x400580000082023),(58,.dc 0x75c6e)]),(58,.ds 0x75985579373a86f [(25,.s 1 0x40805004020002080 0x40010c002000880 0x40c04180000082800 [(26,.dc 0x845d9759bf61566578d227c5a)]),(11,.ds 0 [(29,.c 0 0x200080484000082080 0x40018c000002800 0x81108020080882)])])]),(59,.s 0 0x3000004a1804082002 0x400180800080889 0x300c0110000600a80b [(14,.c 1 0x8004001a0004000881 0x300000421002080082 0x300401180002004003),(22,.c 0 0x84140100048a000 0x200001020804400082 0x200c4010080400a80b),(54,.c 1 0x80000102000400088b 0x300000520002080080 0x30000108080200000b)]),(36,.s 1 0x20000040260008aa 0x42004185000082081 0x4000518000240682b [(39,.ds 0x13e [(5,.c 0 0x200001008006006022 0x100001081000484080 0x404000010240820a3),(58,.ds 0x1d7 [(13,.c 0 0x40001081020482000 0x400080000002888 0x34040100802240080a)])]),(58,.ds 0x1d7 [(13,.s 1 0x40405100020000080 0x10020808aa 0x4040418400200282a [(22,.c 0 0x405101000480000 0xa00001004000402080 0xa0040410000000282a)])])]),(5,.ds 0x1d71b82e [(68,.ds 0x6114d4fc9a1fc6f0f42b [(58,.c 0 0x510880008c080 0x401000020004020 0x100404000824082080),(35,.c 0 0x4012880008a020 0x100100000804080080 0x10014110002400a021)]),(56,.c 0 0x4004558000048e000 0x200101000802404022 0x2401441a082200a083)]),(58,.ds 0x75c6e [(3,.s 0 0x40005188002488000 0x300001404004402082 0x34040458000408200a [(29,.dc 0x759855895c3b8cd2700d)]),(11,.ds 0x5e [(68,.c 1 0x10c02400a880 0x404004800080080 0x40510880000e800),(69,.c 1 0x1004024404880 0x20000410c00000a080 0x518882048e000)])]),(3,.ds 0x1e [(68,.c 0 0x4510c00008a000 0x100101000004000008 0x14402c02400a089)]),(11,.ds 0x22a1fc5e [(68,.c 1 0x1024024004881 0x4412c00000a080 0x45108820086001)])]
private def c0_43 : Cert := .s 0 0x4112000000ea20 0x320805080002404102 0x2288c410080208a82a [(66,.s 0 0x18100080000c210 0x22000102000220002a 0x2601c000080208403e [(13,.c 1 0x2000100000200083a 0x240000020000002230 0x6000002080208280a),(11,.s 1 0x60000020006200804 0x220100000802284012 0x240101020800004016 [(15,.c 0 0x40001020800088000 0x220000000800280014 0x240101000004008816)]),(26,.c 0 0x40041020000080204 0x2008100000200c030 0x2400c000080408c01e)]),(29,.ds 0xef [(25,.c 1 0x110002200003c 0x40020002002b30 0x40180800082b0c),(21,.s 0 0x1180800080128 0xc00a0800208200 0x2000c100002000833e [(68,.c 1 0x110002008003c 0x40020000008a30 0x4010080028880c),(11,.c 1 0x200001020020200016 0x100120000208800 0x200100080800080816),(56,.c 1 0x20000102002000012a 0x401a0000088304 0x20004018080028002e)]),(2,.c 1 0x320001000020000026 0x20000120000008b20 0x3000000a0800080b06),(4,.ds 0x23 [(8,.c 1 0x200001020820000112 0x20040120000088100 0x220040000800082012)]),(56,.c 1 0x2000102002000092a 0x20004012000000a300 0x2004018080008a82a)]),(21,.ds 0xaf [(69,.s 0 0x41000000088920 0x51a0000200014 0x20014418080000c93c [(55,.s 1 0x1020000200920 0x2000041a0000200014 0x4180000080934 [(59,.c 0 0x120000280900 0x81080000200010 0x200881020000000904)]),(59,.ds 0x1de [(8,.dc 0x1621fc4709416),(11,.c 0 0x200000020800204800 0x80100080000c010 0x8411a0000288804)])]),(4,.ds 0x23 [(8,.dc 0x1be6556252c9a0940d),(1,.ds 0xd [(55,.dc 0x1be2785d)])]),(2,.s 1 0x805000000200026 0x120000208b20 0x8040a0800080b06 [(14,.c 0 0x1120000084b00 0x100101080000204020 0x1009040a0000000b06)]),(56,.s 1 0x502000020002a 0x40120000288b00 0x41080800008b2a [(14,.c 0 0x41020000004b20 0x5180000284000 0x100144180000080922)]),(1,.ds 0xd [(55,.dc 0x6f89e1742d)])]),(26,.s 0 0x22000500080240c202 0x100041180000484014 0x22004412080608090e [(55,.s 0 0x220801100002080022 0x50a0000400114 0x220884080006000236 [(11,.c 1 0x4020006000816 0x81120000080000 0x85080002400016)]),(5,.c 0 0x451a0000484204 0x12000100000240c020 0x200044180804088026),(59,.ds 0x1de [(35,.ds 0x20f5891f13416 [(54,.c 0 0x841100000080000 0x100001020002400b10 0x200840020804000b02)])])]),(56,.s 1 0x2000102000240092a 0x4412000040a304 0x2004418080208282e [(14,.c 0 0x451a0000084204 0x320001000000004120 0x320144180002080806),(69,.c 0 0x20000100000000a920 0x181020800400008 0x1c418080008a92c)]),(2,.ds 0x17 [(65,.ds 0x20d [(55,.dc 0x20e775bf6556727c15)])]),(4,.ds 0x23 [(8,.ds 0x46 [(44,.c 0 0x20840100000086000 0x8102000000e100 0x2208c1000802008012)])])]
private def c0_44 : Cert := .ds 0x754cb1b816 [(68,.s 1 0x401104020200828 0x80400d00028a220 0xc0410880000ea08 [(26,.s 0 0x10000110800008c004 0x405004800004200 0x100004004804080a2c [(59,.c 1 0x10000010000408080c 0x100801001000008200 0x80110080008400c),(36,.c 1 0x10c00400082c 0x404005000080220 0x40510800000420c)]),(63,.s 0 0x100001001000084204 0xc0500c00000e000 0x10880400c00008a82c [(35,.c 0 0x8000008800088a20 0xc01000820080000 0x108801000020002824),(29,.c 1 0x10000100002008000c 0x108000009000008a20 0x800000500008a82c)]),(2,.ds 0x17 [(15,.c 0 0x400108800088a00 0x100001004800280020 0x100c05000020000a04),(9,.c 0 0x405100800084200 0x801005020204020 0x100c04009820000204)])]),(29,.s 1 0x40108002000a920 0x20040058800208000e 0x20000000c80220a92e [(36,.ds 0x16648c44 [(9,.c 1 0x100c022202026 0x400105002200228 0x40018800008200e)]),(9,.c 1 0x140402228002e 0x40010c802208220 0x40048080008220e)]),(11,.s 1 0x48108000440c800 0x200c04489002480006 0x20088500c80220c006 [(44,.c 0 0x81101804684000 0x40100000240c800 0x20088000580620a806),(13,.c 1 0x80408c000402802 0x208080481802480000 0x888500d800082002)]),(15,.s 1 0x40405180000480104 0x20040040800440832a 0x24000458480428002e [(59,.c 0 0x8001000804208208 0x401180000480100 0x20880050080428000e)]),(36,.ds 0x122 [(44,.dc 0x5944f11c1d),(9,.ds 0x4d [(66,.c 0 0x40001001000084200 0x401004004206020 0x4000000c00628202e),(43,.c 0 0x8000009004206200 0xc01080002006020 0x880100100628002e)])]),(9,.ds 0x4d [(43,.c 0 0x808080008004206200 0xc01080002006020 0x80888100000628002e),(66,.c 1 0x800000404006202026 0x8100c002204228 0x8140080008600e)])]
private def c0_45 : Cert := .s 0 0x220805508002484002 0xa181004804604028 0x36898408880600210a [(7,c0_42),(41,c0_43),(54,.ds 0x899dd719b5654ed17c4709807 [(43,.ds 0x8a9de2bc9d12823 [(61,.ds 0x4e826 [(29,.c 1 0x10108802200081a 0x200040080000080210 0x14000800228080a)]),(29,.dc 0x71db66155e4e8cb2b09e03405)]),(39,.ds 0x5d93d2bc5d13445 [(66,.c 1 0x80000140000200483b 0x202000408006200230 0x200100080428400b),(29,.s 0 0x200040008000080b20 0x108000400802280018 0x804100082020092b [(61,.dc 0x7ad845d4ca2ac9f13825)])]),(35,.ds 0x4784f [(68,.c 1 0x8000000804200831 0x840100020080230 0x8841000824200201),(63,.ds 0x4d [(8,.dc 0x7bc43)])]),(63,.ds 0x4d [(8,.ds 0x7bc43 [(38,.c 0 0x200040404002080100 0x8000004000000010 0x8041000020084103)])]),(9,.ds 0x4d [(66,.c 0 0x40041000000084200 0x2101404002204030 0x4014040000608001b)])]),(58,c0_44),(15,.ds 0x615765713a470ee2d49c1e85f [(50,.s 0 0x1000004408b09 0x302001400000600034 0x32000440000408091f [(63,.ds 0x1fe [(8,.dc 0x7b843)]),(56,.ds 0x1c6 [(0,.dc 0x8ba2682d975d89f1744507405)])]),(9,.ds 0x4a [(44,.ds 0x89d86594b709c1d05405 [(26,.ds 0x82ded588d51341e05c06 [(59,.c 0 0x20801000000008200 0x100001100000480014 0x2080010080408000f)]),(65,.ds 0x20b [(61,.c 0 0x101100000008200 0x22001000800080008 0x2010000082048021c)])]),(4,.c 0 0x4080100c820008200 0x12000048480048001a 0x6a80140002428000b),(0,.ds 0x20b05805 [(68,.c 1 0x10000100002000000d 0x10800000c004208220 0x800000480428002d)]),(2,.c 0 0x8101008804408200 0x142001084000680024 0x168900480824080006)]),(4,.ds 0x9807 [(65,.c 0 0x2801188800088000 0x60000084820480010 0x42801000024400919),(59,.dc 0x226774b32bc43)]),(2,.ds 0x16 [(65,.c 0 0x100188804088900 0x22801084800080020 0x42901000024400905),(0,.ds 0x5 [(68,.c 1 0x8001004024200821 0x10000010c000008024 0x108000000804280805)])]),(0,.ds 0x5 [(68,.dc 0x899fd77dc661cef354ad1741d)])]),(29,.s 0 0x8081108800080008 0x20001004002202b21 0x208080400820082b1f [(68,.s 1 0x110802000003c 0x1000082a31 0x10c800202a0d [(63,.c 0 0xd800082204 0x108000000800080838 0x800100c02000282d)]),(61,.s 1 0x22000108082200001a 0x100588000080b10 0x220100008802202b0a [(2,.dc 0x8315d4f927474cc2b016),(36,.dc 0x4f927)]),(43,.s 1 0x1000020002037 0x20000009002280838 0x2000008800220280f [(69,.dc 0x22e4f807),(9,.dc 0x2744b)]),(36,.ds 0x126 [(3,.c 0 0x200100009000002210 0x28000104002282008 0x810110102008001b),(56,.dc 0x8fe2f7189a1784e11805)]),(56,.c 0 0x181500800080008 0x220001004022200026 0x200180000820002b0f)]),(36,.s 0 0x1001004086b01 0x142001084000604034 0x360804088006402b17 [(63,.s 0 0x2801005000086020 0x300005088002404106 0x20a80400c00200282f [(9,.c 0 0x80408d000082204 0x10a000080002480030 0xa80500c00000602f),(4,.c 1 0x100001080000400919 0x30080408d002480012 0x20080400c00200690b)]),(44,.s 0 0x1001004406b01 0x320101004002604032 0x30010010000408291f [(61,.ds 0x7accf [(65,.dc 0x20f7b5c627c6d08c1e)]),(59,.s 1 0x900000100006480814 0x10000100100240421b 0x110000028600f [(8,.c 0 0x220801001002084002 0x1100000004114 0x220800100006202017)])]),(56,.ds 0x7141d [(65,.dc 0x21583dc6574b41b41f05405),(50,.dc 0x22f718cf2d06d1341e03c05)]),(3,.s 0 0x220805009002080002 0x102001084000402210 0x22280400c00620220b [(66,.c 0 0x240000009000080210 0x22000004006282000 0x4200100500400201b)])]),(4,.s 0 0x81504800284008 0x32080408c802600012 0x220885008006006b0b [(66,.s 1 0x800080400806080818 0x200001408002004213 0x8100480028600b [(65,.s 0 0x81008800084008 0x20001004004006a01 0x40080000804082a19 [(61,.dc 0x85a0d7ad1d2744a0981d)]),(61,.dc 0x1ef6191d35caf274761bc0e)]),(61,.s 0 0x22000150080208400a 0x1088000406b10 0x22a000008806202b0a [(50,.c 0 0x28001400000284808 0x2001000004406300 0x22a004000006202a1a)]),(63,.dc 0x7f9844dd1e)]),(2,.ds 0x15 [(8,.ds 0x7b53610c05 [(21,.c 0 0x180500800284000 0x20080400c000200106 0x20298500c800004007)]),(11,.ds 0x5f [(35,.s 1 0x320800408006000806 0x160001500002480001 0x240801008800600007 [(56,.c 0 0x200100400802080802 0x160001000800680000 0x142101100000400807)]),(55,.c 1 0x40004080006600805 0x22080050c002680002 0x26080508c000000007),(0,.ds 0x5 [(68,.dc 0x2234d8ae)])]),(9,.ds 0x4f [(63,.s 0 0x8081008800484200 0x2005084000404021 0x108084480802080007 [(59,.dc 0x88ddd)]),(0,.ds 0x5 [(68,.dc 0x899df719974fd1d3587513417)])]),(0,.ds 0x5 [(68,.dc 0x899fd77dc665d3f474d61d417)])]),(11,.ds 0x5f [(35,.s 0 0x8101500800480000 0x322801008002400002 0x228900008806202803 [(66,.c 0 0x200100408802080802 0x60001000800280000 0x42101008004002803)]),(55,.c 1 0x40004080006602801 0x22080050c002680002 0x26080508c000002003),(0,.ds 0x5 [(68,.dc 0x2234d8ad)])]),(9,.ds 0x4f [(63,.s 0 0x100001408002404202 0x2005084000406021 0x10808448080208200b [(59,.dc 0x88dde)]),(3,.s 0 0x40005188000480200 0x122801404002602000 0x4280418400428200b [(56,.c 0 0x10140000240020a 0x122001004000680000 0x16010458000208200b)]),(0,.ds 0x5 [(68,.dc 0x899df719954fd1d358af1bc4d)])]),(0,.ds 0x5 [(68,.c 0 0x100101100004080000 0x80500c000202020 0x108904008804206009)])]
private def c0_46 : Cert := .s 0 0x84100100040e244 0x320001480802414012 0x224c4002080210210f [(21,.s 0 0x440112010010c109 0x100081081800204050 0x204c8042180020014f [(11,.ds 0x5e [(62,.dc 0x7c9b61f865),(54,.c 0 0x841100100101000 0x300001480800004012 0x200840020800205803),(12,.ds 0x65 [(69,.c 0 0x8110180010d000 0x200c01080000004014 0x200880021800201805)])]),(30,.s 0 0x41101040008244 0x1044014a0000100119 0x4c4012004030010d [(55,.s 0 0x200801000040000202 0x4005a0040100114 0x881580000200056 [(62,.c 0 0x4080100000200200 0x801080000200100 0x881400040000216),(0,.ds 0x8bddf6f985598ab1143209805 [(43,.dc 0x6195b3d4ac08c15)])]),(69,.c 1 0x4010a0000100119 0x440181040008054 0x4012084030010d),(1,.dc 0x1d36151c2b00d),(35,.dc 0x7d5df755875351c2b0a511405)]),(54,.ds 0x1f26d5731984d [(69,.c 0 0x200840000800005000 0x1a0800204050 0x841180000101159),(1,.c 0 0x4840100000200240 0xa0900301110 0x84108090000521a)]),(9,.ds 0x1944a [(32,.ds 0x5cd6652905 [(1,.dc 0x1d36f96253d26479021381f)]),(44,.c 0 0x8102180020c200 0x100800000800201016 0x4c8110000010d00f)]),(12,.ds 0x65 [(69,.c 0 0x8110180030c040 0x200c01080000004014 0x20088002180020114d)])]),(32,.ds 0x1061743e [(54,.s 0 0x15009004040d0 0x10000108000441490b 0x840000904000a9b [(63,.ds 0x1fe5dd4e4085e0dc2707806 [(35,.ds 0x11f [(46,.dc 0x7fdde6d9731744508c05)])]),(41,.ds 0x14f [(1,.c 0 0x841100100404200 0x10a08004041d0 0x840080804010a5a)])]),(55,.s 0 0x801420100400084 0x401080004412b11 0x8880100104002bc5 [(65,.ds 0x82c25 [(16,.c 1 0xa0000010905 0x80180100010340 0x81020000400245),(43,.c 1 0xa0004002815 0x80080100000250 0x81020000002245)]),(1,.ds 0x1280f [(8,.c 0 0x8080100104012040 0xc01020000012100 0x8881000004000056)])]),(13,.ds 0x1b41f [(58,.dc 0x7f9dd75d7559d1e2cc5f10c0d),(44,.ds 0x5884d [(36,.dc 0x185499022cc6c17c4e0dc1d)]),(63,.dc 0x1ff5d9072cc6e0740e)]),(63,.dc 0x1ff41c0e),(44,.ds 0x1621341f [(36,.s 0 0x1100104404909 0x120401000000414052 0x120800001004000bcb [(2,.s 0 0x20801001000404242 0x401000004414901 0x20800100104000907 [(68,.dc 0x88dd759d063545d05805)])]),(26,.ds 0xd5 [(58,.dc 0x1d759d1d2cc5f128430740d)])]),(26,.ds 0xd5 [(58,.dc 0x89dd361d75470b310c0d)])]),(55,.s 0 0x224801500002400042 0x4010a0004512b01 0x220880420006003b93 [(63,.ds 0x7f416 [(4,.ds 0x28823 [(30,.c 1 0x480040002311 0x2048004a0002100012 0x200801000002002303)]),(30,.c 1 0x44000a0040112105 0x200c00480002110342 0x204801420002002007)]),(30,.ds 0xf710c17 [(9,.ds 0x354a213423 [(13,.c 0 0x81020040100200 0x20c00400042000012 0x24881580002002003)]),(13,.ds 0x1d76155c1b03b [(4,.c 0 0x4081100040100000 0x220800480042000012 0x220881020002002103)]),(26,.ds 0x3543f [(4,.c 0 0x4081100040100000 0x220800480042000012 0x220881020006000103)])]),(2,.ds 0x16 [(65,.c 1 0x40000a0004110905 0x80180000111340 0x4081120000401005)])]),(7,.s 0 0x440110080050c049 0x1000010a1040415080 0x204c0042184210108b [(13,.ds 0x6d [(25,.c 0 0x4801180002002040 0xa1040002880 0xc01021842001809),(11,.dc 0x7c94e47c5e)]),(11,.ds 0x14e47c5e [(62,.ds 0x1f26d87e [(26,.ds 0x77973498d532c5d [(43,.dc 0x7dd5f3287a1983b)])]),(54,.c 1 0x1000004a0004011881 0x300000580802110002 0x200001020802405083),(26,.ds 0x358a2 [(58,.c 0 0x80100100240d080 0x100401580000404800 0x200c00101804001882)])]),(54,.s 0 0x4001120040505081 0x30000140080641400a 0x20084002084401108b [(43,.c 1 0x8000000a0044111081 0x20400008000211004a 0x20000102004200508b),(6,.ds 0x32 [(20,.c 0 0x840500040405040 0x100001000040504080 0x30084100080400100a)])]),(26,.ds 0xd6 [(20,.c 0 0x8005010404050c0 0x100001080040504000 0x30080100180400108a),(58,.c 0 0x80100100240d0c0 0x100401580040404000 0x200c0010184400108a)])]),(11,.s 0 0x112000450e801 0x8401081800415010 0x228800421806003803 [(68,.ds 0x2236d415 [(58,.dc 0x7f9d74986d),(62,.dc 0x7c8d71f865)]),(54,.c 0 0x4841100000505000 0x200001480802414012 0x208840020806001803),(62,.s 1 0x4000580004012814 0x8000481802019010 0xc001101800407004 [(1,.c 0 0xc001101804404000 0x108000041e810 0x880000180400b806)]),(2,.ds 0x15 [(65,.c 0 0x800180800119004 0x200000a1804010800 0x801021004405805)])]),(30,.s 1 0x300401480002110116 0xc4000a1004118349 0x30c00042004600001f [(13,.s 1 0x100801400042000012 0x104400421000100359 0x4c010a000210210b [(69,.c 0 0x200800180800002040 0x84000a1840000010 0x208801021040102109),(44,.s 0 0x4000121040002240 0x401000040100119 0x2480110000210214b [(68,.c 0 0x4801100000002240 0x100001021040000010 0xc00021840102209),(35,.c 0 0x4801100040100000 0x20400000842000052 0x20801020802002343)]),(35,.ds 0x11f [(41,.dc 0x52c440dc27),(8,.c 1 0xc401000800100101 0x400400042100152 0xc000000840002013)])]),(35,.ds 0x11f [(41,.ds 0x14c [(16,.dc 0x59d1d3dc85),(44,.dc 0x58c4f)]),(44,.ds 0x163 [(9,.ds 0x4f [(62,.c 0 0x4841100000008200 0x120001000042000014 0x840000844018216)])])]),(44,.s 0 0x41101040008244 0x104401020000110119 0x224c4012004210010f [(26,.s 1 0x100040100046000014 0x104400021002108359 0x444112004010010d [(1,.c 0 0x4841101000008240 0x401020040100114 0x84000104400821e)])])]),(63,.s 0 0x800100180040d240 0x1044010a0000514119 0x20cc0042180210110f [(13,.ds 0x6d [(25,.dc 0x3284d)]),(54,.s 0 0xc001020000504249 0x300001480002414112 0x30c84042000210101b [(35,.ds 0x11e [(41,.dc 0x52836)])])]),(26,.ds 0x35466 [(58,.c 0 0x100180400c248 0x100401180000405100 0x200c0050080600100e),(20,.ds 0x162494a21341f [(6,.dc 0x17510c35)]),(44,.ds 0x22e839b759cce2cc6705c0e [(35,.ds 0x8be0f6d96233c660580f [(9,.c 0 0x4841020000408200 0x120001100002401014 0x840100804009217)])])]),(44,.s 0 0x4110100040e244 0x104401020000514119 0x224c4012000210210f [(35,.ds 0x22e839b55891e3386d0540e [(9,.s 0 0x4000120800111005 0x100401000802410012 0x10084102000200b207 [(65,.dc 0x20e7d5de5954a1fc4a05405)]),(12,.ds 0x65 [(13,.c 0 0x204801100000002042 0x120001000802401010 0x220c00020800103103)])]),(12,.ds 0x66 [(13,.dc 0x82ccb1b426)])]),(12,.ds 0x66 [(13,.dc 0x22e82d5f32c6709c0e)])]
private def c0_47 : Cert := .ds 0x7f51d [(13,.s 0 0x4100100800003012 0x120000408002002380 0x101008820421392 [(30,.ds 0x7f9f6715874e8f50f82f0940d [(9,.dc 0x611671bc4a)]),(11,.c 0 0x2c000100800003080 0x100001400022422010 0x28101008820421882),(5,.dc 0x2257f9844f4ef2d06d0ac0d),(63,.dc 0x1fe611752cc6f08c0d)]),(56,.s 0 0x4041100060420004 0x120001400002008380 0x140000860429386 [(11,.s 0 0x4101100800421002 0x120001400022420084 0x140000820009886 [(21,.c 0 0x4040100800201004 0x100100400800208800 0x141000020029806)]),(21,.c 1 0x1400060021026 0x4040100000028320 0x40400840209306),(5,.ds 0x2b [(68,.c 1 0x40010000200000a4 0x40100040009220 0x4040100840001084)])]),(54,.s 0 0x100001500004430002 0xc0010008026200b0 0x10c040008804210b82 [(30,.ds 0x7c9865cd1c3dcce2b084 [(26,.s 0 0x4041108040000000 0x10008020002b0 0x100040508844000282 [(8,.dc 0xcf10c27)])]),(29,.s 1 0x41008022000b30 0x100000500002001032 0x100040008800211b02 [(7,.dc 0x1664fccb0f02e)]),(12,.s 0 0x104001500004430002 0x41008002620b20 0x100040408804011b92 [(63,.dc 0x7f423)])]),(44,.ds 0x162 [(9,.c 1 0x120000000062201036 0x20000100806218220 0x100001000804431216),(12,.ds 0x67 [(29,.c 0 0x4001100020008084 0x120001000002210920 0x240000008222018b6)])]),(12,.ds 0x67 [(29,.c 1 0x100001400020001196 0x20000008002008ba0 0x120000400802211836)])]
private def c0_48 : Cert := .s 0 0x2000140800242ca2a 0x100001080060434194 0x240004000662028be [(35,c0_47),(55,.s 1 0x20004004026212b20 0x24000504042201036 0x1400044433b16 [(7,.s 1 0x4005184020000080 0x40c006012882 0x4004580044432802 [(5,.ds 0x1f358d5d4f8f6330660f82c [(50,.dc 0xf5)]),(12,.s 0 0x4005580002420000 0x1004004432882 0x4184188004013802 [(29,.c 0 0x4080188000013000 0x1084020012080 0x181508022001802)])]),(43,.ds 0x6095e3d4d721c6f1985f09816 [(9,.dc 0x1f757d3b3d88512c0e),(39,.ds 0x13f [(16,.dc 0x3dc85),(26,.c 0 0x4081000004020000 0x20001080002020830 0x20080008046001826)])]),(39,.ds 0x4f8d2 [(16,.dc 0x609743d4871985f13c470580e)])]),(50,.ds 0x19548867 [(26,.s 0 0x4005000000425094 0x12004140100242c300 0x44001004009bbe [(30,.s 0 0x4001040008294 0x120001400042000022 0x10400500000600019e [(54,.ds 0x6d823 [(7,.dc 0x7c9855dcd73343b0b40d)])])]),(54,.ds 0x6dc3d [(4,.s 0 0x4041000000424300 0x108001400002624818 0x8044000000201b0a [(30,.dc 0x1f7659723d4ca10c25)]),(56,.ds 0x1c6 [(5,.dc 0x8982b)]),(63,.c 0 0x4045000000424200 0x108001000040435100 0x8044400042001a2a)]),(63,.ds 0x7fc15 [(4,.c 1 0x100004400042002812 0x100000401002009318 0x500000042710a)]),(56,.ds 0x1c6 [(65,.dc 0x20b1182b),(5,.dc 0x8982b)])]),(54,.s 0 0xc001100004624828 0x100101480002434112 0x814040c00620183a [(30,.s 0 0x400110004200002a 0x108000484044210010 0x804100c00620032a [(7,.c 0 0x404010c040000000 0x100100480044010080 0x10014148c00601002a),(56,.c 0 0x4040100040000300 0x100100484042200000 0x10014148000000032a)]),(29,.s 0 0x4001104000200120 0x10010048c00221081a 0x141008022000b2a [(7,.c 0 0x4110c000001020 0x104001480020010080 0x41400040220018aa),(63,.c 1 0x10000148002001103a 0x100040488002010b10 0x40004000001b2a),(12,.s 1 0x100001580020011130 0x10410008800201090a 0x10050c00220183a [(9,.c 0 0x4040104020200200 0x100001484002210030 0x14100802200122a)])]),(7,.c 0 0x404110c000425000 0x100101080004434080 0x10014048c00601182a),(9,.c 0 0x41188000425200 0xc001004006624028 0x10c14058000401101a)]),(38,.s 0 0x10000140000240d016 0x2c001104000604088 0x10c100501004011b1e [(13,.s 1 0x12000140002240081a 0x104000101000400390 0x20000405002002b8a [(30,.c 0 0x2c000104040002080 0x100100405002002310 0x2810100104000038a),(12,.ds 0x67 [(9,.dc 0x825c65dd263304e07c0f)])]),(30,.ds 0xf6 [(68,.dc 0x2254884a)]),(29,.ds 0xee [(68,.s 1 0x100101004020201090 0x8000105000208a88 0x108100100000011818 [(2,.dc 0x891f971d664d4ad21c16)]),(12,.s 1 0x20001104020001094 0x20100405002008a8a 0x10050000221181e [(8,.dc 0x719634984609c17)])])]),(63,.ds 0x7f5f7494f51bc65 [(29,.c 1 0x10000140802200101e 0x100000401002008b30 0x8800001392e),(4,.dc 0x11c23)]),(36,.ds 0x122 [(56,.s 0 0x4001101000426204 0x200010000026248aa 0x12410018000200392e [(30,.c 0 0x104000180040002004 0x20100001040200380 0x10010108100200232e),(29,.s 1 0x4001180020000184 0x20000001002000baa 0x2400018000220282e [(12,.ds 0x67 [(11,.s 0 0x104001180000001004 0x20001001020200080 0x100100081022001806 [(13,.dc 0x1874946c)]),(25,.c 0 0x101001000001308 0x1180002002020 0x410018002000318c)])])]),(44,.ds 0x165 [(21,.dc 0x7c96249cf52b86513c250540d),(26,.c 0 0x4000101044424b00 0x200010000424240a8 0x100001001006001b3e),(12,.ds 0x67 [(29,.s 0 0x4000101020012280 0x120001000002012128 0x10010200013be [(11,.dc 0x1f761166488ef2186e1783f)])])]),(39,.ds 0x13e [(5,.c 0 0x104001080004416000 0x200010010226042a0 0x100000089064013286),(12,.ds 0x67 [(29,.c 1 0x100001000020001196 0x20000009002200b88 0x12000008800221381e)])]),(12,.ds 0x67 [(29,.c 1 0x100001000020001196 0x20000001002200ba8 0x12000008000221383e)])]),(56,.s 0 0x400110004242402a 0x2000000004062eb80 0x10010148000200bb2a [(29,.s 1 0x4001180020000184 0x20000400002008baa 0x2400058000220282e [(12,.ds 0x67 [(25,.s 0 0x1000022000280 0x4001180000002024 0x410018002000338c [(11,.c 0 0x4100180000002800 0x1080022002000 0x101000020001884)]),(11,.c 0 0x410018000000a800 0x20001080020202080 0x100101400020009806)])]),(2,.c 0 0x24001100002224820 0x10010108000042c300 0x20100400042209a26)]),(44,.ds 0x162 [(9,.s 0 0x10000100000443e202 0x20001000042625030 0x10400010004401301e [(29,.c 0 0x400010000001a208 0x20001000022212020 0x10400110002000101e)]),(12,.ds 0x67 [(29,.c 1 0x100001000020001196 0x200001000020089a8 0x12000000000221383e)])]),(12,.ds 0x67 [(29,.c 1 0x100001400020001196 0x20000008002208ba8 0x12000048000221383e)])]
private def c0_49 : Cert := .s 0 0x800110010242d068 0x1020004636b80 0x8000100164013b3e [(68,.s 0 0x1020140025284 0x10004510000003e050 0x804410014420b8ec [(29,.s 1 0x10004110002000a870 0x10000002010000121c 0x4010090021b86c [(7,.c 0 0x1020020000080 0x10004110000001a860 0x14010092000b8e8)]),(56,.s 1 0x4410000020a860 0x201402012a4 0x4110014002f8c4 [(3,.dc 0x658f20f01f),(35,.c 1 0x10200400210a4 0x4010010002aa60 0x40020840203ac4)]),(35,.dc 0x11d17c2f)]),(65,.s 0 0x508090000d250 0x20101000004034928 0x1040a096441191c [(13,.ds 0x1621bc4f [(3,.c 0 0x20001020060020200 0x5180000402050 0x20104100160023048),(55,.c 1 0x20004180160021030 0x20000020000022b60 0x51a0100403910),(56,.c 1 0x20004080960021020 0x20000120000022b60 0x50a0900403b00)]),(55,.s 1 0x20000080060010960 0x41a0100011314 0x20005100100421874 [(26,.c 0 0x20001020040420800 0x81000004420360 0x20084180144001a54)]),(44,.ds 0x162 [(9,.dc 0x1655391f414ee358b419425)])]),(55,.s 1 0x51a0120001194 0x20004212bc0 0x4180144633814 [(5,.ds 0xac0bc0f [(16,.s 0 0x51a0000410200 0x1000062400026 0x8084180060011086 [(32,.c 0 0x81020000400280 0x8001180100410020 0x80841001200002a6)]),(25,.dc 0x65d8559d5f52cf6348cc0f82c)]),(25,.dc 0x32c4f),(1,.ds 0xf [(21,.c 1 0x1020060020902 0x41a0100001354 0x5180120221016)])]),(43,.ds 0x15f [(11,.s 0 0x4100012202c004 0x1010a0000225090 0x140080024013816 [(63,.dc 0x1ff56d4f20c23)]),(56,.c 0 0x4000006002e244 0x1000a0100207080 0x14108016202102e),(54,.s 0 0x8001020140025280 0x1080002234038 0x80400001622010e8 [(26,.c 0 0x41000102024240 0x10a0040025090 0x400200440012ea),(1,.ds 0xf [(21,.c 0 0x40000060024240 0xa0140225010 0x4108012000103a)])]),(9,.c 0 0x80000a000421a208 0x80142013034 0x800102016422500e)]),(54,.ds 0x71db5 [(4,.s 0 0x5100900005012 0x1020006204908 0x4402086442191a [(63,.ds 0x1ff32843 [(9,.c 0 0x44020060424200 0x8000000940425010 0x804500092200100a)]),(9,.c 0 0x41020060024200 0x5100102625010 0x4410096400101a)]),(35,.ds 0x11e [(5,.c 0 0x41100120400200 0x80010200426010a0 0x8140020864011282),(1,.ds 0x5880e [(63,.c 0 0x41020060420200 0x8001000900011100 0x8040000960421842),(32,.dc 0x40835)]),(44,.ds 0x162 [(25,.c 0 0x40100842001040 0x1020820020180 0x141100064031a00)])]),(50,.s 0 0x101020004434908 0x80010001426250a0 0x8144000144011bc8 [(1,.ds 0xe [(8,.c 0 0x45000100024040 0x8001020004234100 0x8144020044201042)])]),(1,.ds 0x1280f [(8,.c 0 0x41100120024040 0x8001020004234100 0x8140020064201042)])]),(35,.ds 0x7191e [(5,.s 0 0x1020060400284 0x8001100102608020 0x8100100964018086 [(13,.ds 0x6196253d023dcb61b0671343f [(1,.c 0 0x8100020940401200 0x1000404020a0 0x8101100920003022)]),(12,.c 0 0x8001120000409080 0x101000806610220 0x8100020824011286)]),(44,.ds 0x162 [(25,.c 0 0x1100004032b40 0x101000802021010 0x100020864013b94)])]),(50,.ds 0x195 [(30,.ds 0x719873d8cd2b0841b04a0bc1f [(26,.dc 0xf4358430b81e)]),(56,.dc 0x1c741cce2b86d19c5e12843)]),(56,.ds 0x1c7 [(13,.s 0 0x1000020422240 0x120140003180 0x10110016242180a [(5,.c 0 0x1100102402020 0x1020020400280 0x100100060003222)])])]
private def c0_50 : Cert := .ds 0x1ec4b [(4,.ds 0x2403807 [(8,.c 0 0x1108060028012 0x20005004800021100 0x2a004004864201013),(44,.ds 0x163 [(9,.dc 0x20c59d343dcd22b02707806)])]),(56,.s 0 0x1100060420047 0x20005084800621080 0x104084860009b07 [(5,.c 0 0x100101180000409000 0x200050008006002a0 0x100104080860001287),(68,.s 1 0x110402002108d 0x4040028ac0 0x10084020180d [(50,.c 0 0x101000000028a48 0x100005000000220000 0x10400004020188d)]),(61,.ds 0x1eb [(3,.dc 0x20e59c7a1944a0740d),(65,.ds 0x20e [(2,.ds 0x17 [(35,.dc 0x478f73bc66)])])]),(3,.c 0 0x100000040429248 0x20004184040620080 0x10518002000100b)]),(44,.s 0 0x2401100000409241 0x20001004060620086 0x240010006402192f [(68,.ds 0x88cad20c3f [(38,.c 1 0x4064201085 0x400104000218a48 0x40110004001188d),(35,.s 1 0x1000024020a60 0x1000400290a5 0x844211ac5 [(58,.ds 0x75833 [(26,.c 0 0x1100004028860 0x100401000800020200 0x400000844001ae4)])])]),(16,.c 0 0x2000110080040904a 0x2001004000410b20 0x20000000860011b8f),(35,.s 0 0x1100004408b41 0x2001000060620026 0x20000000864021b87 [(58,.ds 0x1d5 [(7,.dc 0xec2e)])])]),(6,.ds 0x4f91f0cc07 [(1,.ds 0x580e [(7,.dc 0x65d3f4dd1e358b4218670fc1e)]),(2,.ds 0x16 [(65,.s 1 0x2000000c064021004 0x20001004000428141 0x1088840411105 [(50,.c 0 0x802001000004428040 0x20005000000430100 0x822004000044001005)])])]),(1,.ds 0xe [(7,.c 0 0x1008060408080 0x2405084800421020 0x40408086401188a),(2,.ds 0x16 [(35,.s 0 0x1008820638200 0x2400000804210920 0x1000064421926 [(63,.c 0 0x8001008800409000 0x2401000000430b20 0x8400000860011b06)])])]),(2,.ds 0x16 [(65,.s 0 0x508c800009200 0x20001000004030920 0x4084864411905 [(61,.c 1 0x80064410904 0x20004088800019300 0x20005000860401004)]),(35,.ds 0x47c06 [(11,.c 0 0x102000008800009004 0x401000820430000 0x10a001000024621805),(5,.c 0 0x8001008004208220 0x100401000800011000 0x8400000864601025)]),(0,.c 0 0x8001000004628a20 0x10000508c000431100 0x800400c064201825)]),(0,.c 0 0x8001008004628a28 0x120005084800431100 0x280040048642018a9)]
private def c0_51 : Cert := .s 1 0x20101084922201020 0x20000005002300b69 0x100080940525909 [(7,.s 0 0x1000162524003 0x20401040404268e0 0x1c110082000386b [(68,.ds 0x88d84489053d8760f832 [(38,.s 1 0x41004060001080 0x1050001008c9 0x40100040107809 [(32,.dc 0x6dd6349d031783707806)]),(50,.ds 0x19629874 [(30,.c 1 0x5000000100089 0x400010000020e0 0x41000040102069)]),(20,.dc 0x1261d037)]),(43,.s 1 0x200100006002408b 0x20400011021208e0 0x4108100000686b [(12,.c 0 0x40081002102860 0x2180080000023088 0x1c100102000586b)]),(50,.ds 0x1974941e [(5,.c 1 0x5000000002083 0x400011021010a0 0x44001040407023),(11,.c 0 0x41001102404800 0x2181000000525080 0x1c4001000003803)]),(36,.ds 0x125 [(3,.c 0 0x10000500200204a 0x2000104140123080 0x10110016240100b)])]),(50,.s 1 0x20004000102300928 0x20000001042201267 0x100004052590f [(61,.s 0 0x101001100405348 0x22001000002604802 0x2014400010200390e [(30,.ds 0xf7 [(25,.dc 0x61cf4)])]),(54,.s 0 0x100100000142525002 0x1000040624129 0x10014500000000134b [(11,.dc 0x22771db6659842cc5d03405)]),(13,.ds 0x6e [(3,.c 0 0x100001140421248 0x120001000042520000 0x10500010010300b),(20,.dc 0x839973c8a41bc66168440b80e)])]),(54,.s 1 0x2041004020200a60 0x200000490230102b 0x40000840425a4b [(8,.c 0 0x40104842201040 0x2100004900320100 0x141100160005103),(43,.s 0 0x101080102121000 0x2001000060224023 0x140080160005a43 [(3,.c 0 0x40000162120240 0x2100080040221000 0x14108002000124b)]),(44,.ds 0x163 [(25,.c 0 0x40100840005240 0x2100004802024828 0x141100062001809)])]),(13,.ds 0x6f [(3,.s 0 0x1085020422240 0x120100084042003002 0x10110016052100a [(61,.s 0 0x181140003240 0x2001080020402000 0x10110016240100a [(65,.dc 0x20e6116757d053b8b41bc65)]),(0,.dc 0x41c05)]),(20,.c 1 0x20000084860101102 0x181000102b60 0x20001104800403822),(1,.ds 0xf [(8,.c 1 0x1000160020102 0x100101800001140 0x101005820023002),(44,.c 0 0x180101940401000 0x2000004040422a60 0x181001820003a42)]),(44,.ds 0x167 [(8,.ds 0x46 [(35,.c 0 0x101000902001040 0x20001000060020100 0x22100100960023001)])])]),(2,.ds 0x59c17 [(8,.s 0 0x101101100121100 0x20081004802224040 0x180001860005147 [(61,.dc 0x83deb33c74)]),(11,.s 1 0x20000004022200807 0x20180105902301000 0x181001820425007 [(43,.s 0 0x20001000102324800 0x181081000025000 0x20180001020201807 [(61,.dc 0x7ad5f48907338ab)])]),(1,.dc 0x15f41c0e)]),(1,.s 0 0x1101100504a40 0x2181004800605028 0x180001860021a4a [(8,.c 0 0x2080105800201040 0x800100004940300100 0x802181100160025002),(43,.s 0 0x101081100001240 0x2001000000300828 0x10008016022582a [(55,.c 1 0x1080060120802 0x80100101260 0x1000120221022)])]),(44,.ds 0x167 [(8,.ds 0x46 [(35,.c 0 0x101100100001140 0x22001000802320000 0x20100000962201101)])])]
private def c0_52 : Cert := .s 0 0x45188102425000 0x200100400463482a 0x44180004111b8b [(30,.ds 0x4f91f3d832 [(43,.s 0 0x20010000021002c1 0x1080004210038 0x20400080443002a9 [(1,.ds 0xf [(21,.c 0 0x40008040200240 0x2000080000300010 0x204100804010002a)])]),(50,.ds 0x195 [(8,.dc 0x1ed65cd52b4a310c27),(4,.c 0 0x44000040100200 0x102000000046200010 0x204500000420000b),(68,.dc 0x2232bc831282f)]),(68,.s 0 0x1004800300209 0x100000004804210070 0x41108044100069 [(7,.s 0 0x100000108044010000 0x1004040100089 0x100041000004110069 [(35,.c 0 0x41100000100060 0x100001008040010080 0x400088440000e1)])]),(4,.dc 0x59d1d3dcd52884e118270740d)]),(68,.s 0 0x1000804324209 0x10000500c100035090 0x4410c9042018e9 [(29,.s 0 0x40104800300a60 0x10000000c900211090 0x411081200018e1 [(3,.dc 0x1624dcee2944e0c81d)])]),(29,.s 0 0x88922010052 0x2001084800310189 0x4110002010097b [(9,.s 0 0x100090210100b 0x2001184000210030 0x4018082001121b [(39,.c 0 0x40088922010200 0x2000080800211032 0x4100002010121b)]),(12,.ds 0x65 [(11,.c 0 0x4010c802300800 0x2000084800211090 0x2041108020001883)])]),(35,.s 0 0x1100904730000 0x20010000024200f2 0x40008806210b72 [(0,.c 0 0x41108100420a40 0x1000806630030 0x40000804211bc1),(12,.ds 0xab1944e [(11,.dc 0x1b65993e47cd5328851980d)])]),(4,.c 0 0x41008102524300 0x2005184000625010 0x44188004001b1b),(6,.ds 0x36 [(12,.c 0 0x41008002425140 0x2005184000734080 0x4418800411110b)])]
private def c0_53 : Cert := .s 1 0x20004084926201010 0x2000110c002300109 0x5080940525119 [(11,.ds 0x18235c6f17c0f [(20,.s 0 0x20005104800105002 0x100001081024404010 0x2000400d824203802 [(55,.c 1 0x2000408c004401812 0x1180020500010 0x2000500c020203002)]),(36,.ds 0x59923 [(39,.s 0 0x2001001004626001 0x100001080100425010 0x22000008106203803 [(29,.c 0 0x81100203010 0x122000008002202800 0x20001088122001813)])])]),(1,.s 0 0x1109160424000 0x2001084004306100 0x2004005864623012 [(55,.s 1 0x1084024102102 0x4188100101310 0x4104144423012 [(21,.dc 0x4d4f62b48e)]),(3,.s 0 0x5060322200 0x418c100603010 0x510916002100a [(61,.ds 0x7b9223d0d62b86e [(29,.dc 0x7bd875893a499022b06c1944e)]),(26,.c 0 0x5108100521200 0x1085040420010 0x410914400101a)]),(9,.ds 0x4f [(21,.c 0 0x410d900201200 0x2001084800320000 0x2005108160025012)])]),(13,.ds 0x8395d4d9033c8b41b424 [(17,.c 0 0x81109900021010 0x120001080002020108 0x20084001802003219),(36,.s 1 0x1000062500119 0x4109102401210 0x518c100103109 [(65,.ds 0 [(61,.ds 0x1ee [(8,.c 0 0x20004108120002000 0x2001000000002100 0x22005001060001010),(3,.ds 0x1f [(50,.dc 0x192)])]),(71,.c 0 0x85020402210 0x2000418c000003000 0x5108020501119)])]),(9,.ds 0x83d824d4f72986713806 [(3,.ds 0 [(30,.c 0 0x2000400c042000200 0x102000180040002010 0x2200510c002102009)])])]),(9,.ds 0x4b [(44,.dc 0x6156748d073dca619c2707806),(36,.ds 0x123 [(39,.s 0 0x2001001000524201 0x120001080002624018 0x22000008142301009 [(29,.c 0 0x20001008102300008 0x100001081020000210 0x22000009020201209),(26,.dc 0x7b53f418f7354ce2cc6707805)])])]),(36,.ds 0x59923 [(39,.c 0 0x20001008102125008 0x100001081060424110 0x22000009064201019)])]
private def c0_54 : Cert := .ds 0x59c6f0dc0e [(3,.s 0 0x418d100003240 0x2400084060522000 0x510816042100b [(68,.ds 0x88ca5 [(58,.c 0 0x401001060020240 0x100005004000022000 0x40410c160003008)]),(25,.c 0 0x1081002002248 0x200418c000023000 0x405108062001009),(65,.ds 0x20f [(22,.dc 0x23f82def611654d8b42946f)])]),(0,.s 1 0x20005084822001021 0x2000000d002002b60 0x4088840423901 [(32,.s 1 0x20001000000022b21 0x20000109120420060 0x85820402b41 [(50,.c 0 0x100081001000400240 0x20005000100420020 0x100084000100002901)]),(44,.dc 0x6156349d1f3c86e19c5e13846)]),(9,.s 1 0x20405000802100220 0x20000109162420020 0x404085860522200 [(1,.s 0 0x18d940001200 0x2401084820520000 0x1108160423022 [(50,.c 0 0x81001100500200 0x2401000040421020 0x484001040003202),(55,.c 1 0x401080060420022 0x400188100501200 0x110c100023022)]),(12,.s 1 0x20405084822001020 0x2000010c002102220 0x404188800423000 [(36,.ds 0x123 [(20,.c 0 0x1084020502200 0x120000085000002020 0x5109020401020)])])]),(36,.ds 0x4f923 [(25,.c 0 0x405180002001040 0x2001005060020020 0x404189060003900),(32,.ds 0x102 [(29,.c 0 0x10200110c100002000 0x400085020002100 0x122001001020000862)])])]
private def c0_55 : Cert := .s 0 0x40040201522c18040 0x8080220800014188 0x488c400dc20c0444e [(5,.ds 0x4e83f0ac05 [(62,.ds 0x1f7 [(55,.c 1 0x48004200014a2 0x44000008002c00084 0x44000a00400c11026),(47,.ds 0x1f65f52232c6515c16 [(54,.dc 0x1f2)]),(12,.ds 0x65 [(10,.s 1 0x4000c20001422 0x40009002c08020 0x40201c00c11002 [(14,.dc 0x1b64fd23330bb1dc0f)])])]),(47,.ds 0x17d19457 [(2,.dc 0x85dbe53d1e3bcbf2dc861d017),(41,.dc 0xec2d)]),(41,.s 1 0x4000040201220044a0 0x40040200402c08024 0x40040020c20c14484 [(1,.s 0 0x8080220800814080 0x40000200500011020 0x48084000d20005486 [(54,.ds 0x859ff6d99647c751983f [(22,.dc 0x1952d867)]),(22,.dc 0x1ff5a94b450b42187a0ec2f),(15,.dc 0x5a94e470bf1e866)]),(12,.ds 0x7f8ea19852 [(14,.c 0 0x48000220002805000 0x40200400014020 0x480440204000014a4)])]),(12,.ds 0x65 [(10,.ds 0x57 [(63,.dc 0xed2cc661542e)])])]),(11,.ds 0x2cc651783f [(29,.ds 0x5f56e4e93349d1519c5d05805 [(62,.ds 0x7c96c4f5163347d [(1,.ds 0 [(15,.c 0 0x8000a00800018800 0x4000000c20010080 0xc00080c420001806)])])]),(66,.s 0 0x4004020810200d004 0x80225800014080 0x400c0801c00011807 [(62,.ds 0x1f66dd6a4f51c458cd21067 [(14,.dc 0x2177c9b65b13e4d91521c66)])]),(62,.ds 0x1f7 [(55,.dc 0x1fe7c9be5fd1732cba17c3e),(47,.ds 0x17f2dc3b [(35,.dc 0x1de5f56a470cd2fc6617416)])]),(47,.s 0 0x800204102811084 0xc0221000418000 0x8c0805100009887 [(14,.dc 0x1b653d022fc7517c3b),(35,.dc 0x6d96e471071f8670fc17)]),(0,.ds 0x7 [(55,.c 0 0x80200400401080 0x80400c502410004 0x888400c102801885)])]),(62,.ds 0x1f7 [(55,.c 0 0x8080a00000011000 0x44000000420c10180 0x4c88480c422c01406),(47,.ds 0x17f [(35,.s 1 0x4000800020c00180 0x200002008586 0x4000000822c10406 [(12,.s 0 0x44000200820c18000 0x800000802010586 0x44800800022c01406 [(54,.c 1 0x820001582 0x4000800002c00180 0x4000a00800411002)])]),(12,.ds 0x65 [(10,.dc 0x7c9df5f53733c831fc7415c1d)])]),(12,.ds 0x65 [(10,.ds 0x56 [(34,.c 0 0x800020000040d008 0x44000000420c14100 0x4c80400c42280140a),(54,.dc 0x7c8cd20c7419c55)])])]),(47,.ds 0x17f [(35,.c 0 0x840200922018004 0x40000020800c105c0 0x40840a00020c01447),(0,.s 0 0x80020410200c484 0x40040201020c14040 0x40840805020c015cd [(55,.c 0 0x80a00002810040 0x800204100011180 0x40880804120401405)]),(12,.ds 0x65 [(10,.ds 0x56 [(54,.dc 0x6d40f)])])]),(0,.ds 0x7 [(55,.c 1 0x440000000420400585 0x80400c1028011c0 0x4080420c520411005),(12,.c 0 0x40040201422c0c040 0x80420c000014584 0x4884400dc20c0148d)]),(12,.ds 0x65 [(10,.ds 0x56 [(54,.dc 0x5a94f470cd20c7419c55),(34,.ds 0x4e915 [(50,.dc 0x658ba2cc7e),(38,.c 0 0x808020000040d008 0x40000000420c14100 0x4808000442280140a)])])])]
private def c0_56 : Cert := .s 0 0x200080848903014008 0x25800018ec0 0x400a085120000ce4c [(62,.s 0 0x4000841801010208 0x8000c80201c4a0 0x440c084840000d48c [(11,.s 0 0x44040004c01001004 0x80004a0101c080 0x400c080860200d886 [(36,.dc 0x7dd574cd22438c22103b),(42,.dc 0x55d0e)]),(1,.s 0 0x44040004c01001004 0x8004c80100c6a0 0x400c000860001d68e [(36,.c 1 0x80020001102a 0xd001010684 0x4c2000054ae),(47,.dc 0x5f50e20c2d)]),(33,.ds 0x10d [(34,.c 0 0x408000840100c680 0x40000004403010000 0x4008000820001c6a8)])]),(54,.ds 0x6d406 [(53,.s 1 0x2080400200102b 0xc0020046e0 0x80880001548b [(11,.c 0 0x4000c803005000 0x40020040800014080 0x4006080c000011803),(24,.ds 0xc3 [(6,.dc 0x1564ec3c0d81f03c07),(42,.dc 0x1544dc76)]),(42,.dc 0x5580f)]),(5,.dc 0x15353c771983f0ac0e),(12,.ds 0x65 [(40,.dc 0x22e54d4203807),(1,.c 0 0x40040000800011240 0x864800014088 0x40040848000005c0a)]),(1,.ds 0xe [(42,.c 0 0x40040058301000000 0x64800004640 0x40040010a00014e4a)])]),(34,.ds 0x6fd444d115218771945e03805 [(53,.s 0 0x20000401018248 0x8000c4030044a0 0x400a0008000015489 [(11,.c 0 0x8000800300d000 0x40020004000014080 0x400a0000401011803),(1,.c 0 0x8000840100c640 0x40020004401010080 0x400a000800001d42a)]),(5,.ds 0x10e0fc2b [(41,.c 0 0x20008000050300c680 0x40000020400001020 0x4008002020001d682)]),(33,.c 0 0x20008000850300c640 0x40000024600010080 0x4008000020001ce4b)]),(5,.ds 0x6fd530fc2b03806 [(41,.dc 0x85dbe53c7e1944e0ec2d05c0d),(12,.ds 0x66 [(14,.ds 0x77 [(36,.dc 0x22e5087619405)])])]),(1,.ds 0xe [(55,.ds 0x6fc5e [(12,.c 0 0x80840000011240 0x40020034000010084 0x400a0858000001c06),(42,.c 0 0x8003c201010200 0x40020054100000004 0x400a0000300010c46)]),(12,.s 0 0x40020030800011004 0x41800018ec0 0x4000080900000de4e [(38,.ds 0x133 [(42,.dc 0x6b954488861e8741944a0c815)])]),(42,.c 0 0x40020058301004004 0x6500000ce40 0x40020011a00018e4e)]),(0,.ds 0x6 [(55,.ds 0x6fc5e [(12,.ds 0x66 [(11,.c 0 0x2000a0014000010000 0x85c002000880 0x40080808002011805)])]),(12,.ds 0x66 [(14,.ds 0x23e8b9ae551422187419405 [(47,.ds 0x2398a97f51126 [(10,.dc 0x22f6a97e4dd2233c8319855)])])])]),(12,.ds 0x66 [(14,.s 0 0x200000041002004e40 0x40020050000014000 0x4002003d000001ec4 [(47,.ds 0x17e51127 [(10,.dc 0x1aa33857)])])])]
private def c0_57 : Cert := .s 0 0x200800081d03018220 0x80809c0800014188 0x2088c0950523c0402c [(11,.ds 0x17c07 [(14,.ds 0x2e8750580d [(54,.s 0 0x208000950101005001 0x800090002014002 0x8840940002801803 [(7,.dc 0x6d97d328be19c3f03405)]),(12,.c 0 0x800011000805084 0x200000090402014002 0x208800940402001887)]),(55,.s 0 0x8080050003c01080 0x200800080101410004 0x208880840500001887 [(44,.dc 0x22a59944408ef3083f),(29,.dc 0x8a97f511023b4c217c15)]),(1,.ds 0x3087f1980e [(32,.ds 0x102 [(36,.c 0 0x8000951000c00800 0x90100410080 0x8800940120000886)])]),(12,.ds 0x12632866 [(69,.ds 0x22a [(15,.dc 0x8b95b508ee2e8b31fc650f405)])])]),(10,.s 0 0x40011c03818020 0x80809c0800411108 0x80c094142180542b [(32,.ds 0x1de41cba [(55,.dc 0x7f9df6f97e59956450b420c2f)]),(69,.ds 0x8b9de [(36,.c 0 0x800011020c04400 0x200000090000414120 0x208800940020001429),(23,.ds 0xba [(15,.dc 0x1f407),(54,.c 0 0x200840010000004020 0x90800814500 0x840840800801429)]),(54,.dc 0x8a944474ee2d0831d02f)]),(59,.dc 0x7791d450c42e8b420c7e)]),(1,.ds 0x1980e [(24,.dc 0x775b6509264540d),(32,.ds 0x102 [(36,.c 0 0x8000951100c04020 0x800090020414380 0x88009401200002ae),(9,.s 0 0x8000940900004208 0x40090820c14004 0x8840950520c0002e [(55,.dc 0x1bf3b4b40b815)])])]),(12,.ds 0x67 [(14,.c 0 0x200840081400011220 0x90002810184 0x8840951402805025),(0,.ds 0x7 [(55,.s 0 0x80010002c00280 0x200800090420410104 0x208880940420001285 [(5,.c 0 0x2080809c0000011200 0x900020100a0 0x8080950420c01085)])])]),(0,.ds 0x7 [(55,.s 0 0x8080950403c00000 0x200800080501410120 0x2088809401200002a1 [(2,.dc 0x8a94433cc22f4b512815)])])]
private def c0_58 : Cert := .ds 0x14d2d437 [(34,.s 0 0x20402002c500400680 0x60041100b 0x800012c200009eeb [(55,.ds 0x1bd [(5,.ds 0x2f [(0,.dc 0x1ff4f406)]),(11,.dc 0x1df6f94b4fd33438860ec05),(59,.dc 0x7f9df6f966534551343d0d805)]),(59,.ds 0x1de [(41,.s 0 0x20400400e42 0x8000100500411008 0x8800100300009cca [(69,.dc 0x8a9fd77d665350f1f8650fc1d)])])]),(7,.ds 0x14b4f90d0ec2f [(59,.s 0 0x2040e0001900018040 0x82080041080b 0x8c08012000098cb [(44,.ds 0x166 [(36,.dc 0x12543c5e)])]),(1,.ds 0x1ad5880e [(55,.c 0 0x8010c300001080 0x4020024000410000 0x40a08202004018e2)])]),(39,.ds 0x1534f50e [(0,.ds 0x6 [(55,.c 0 0x2000a0008100400600 0x8000040000410860 0x8080048200001e65)]),(1,.ds 0xe [(55,.c 0 0x40a0008100400600 0x8000040000410860 0x8080048200001e66),(63,.c 0 0x4060001900018a40 0x8000000a00411028 0x8040009200009e6e)])]),(59,.ds 0x1dd6d54b434b319457 [(0,.dc 0x1bf17806),(1,.ds 0 [(54,.ds 0x1b7 [(10,.dc 0x10f19855)])])]),(33,.ds 0x10d [(10,.s 0 0x204000000b00010003 0x8000960800410028 0x808094120000842b [(38,.ds 0x6f9b64d4b420c7e03407 [(36,.c 0 0x20c000944100000000 0x5000410400 0x800094120040040b)]),(54,.dc 0x1b603405)]),(41,.c 0 0x2000c0000900018240 0x8000960800410820 0x80c0940200008a6e),(1,.s 0 0x40c0001900018240 0x8000940800410820 0x80c0941200008a6e [(38,.ds 0x4d837 [(55,.dc 0x4d086),(36,.c 0 0xc000945100000240 0x4000410800 0xc00094030001080e)])])]),(1,.s 0 0x4020001900018e40 0x8080960800410008 0x8080945000009e6a [(54,.dc 0x1b64d867174550d42f),(2,.dc 0x6f85f0bc15)])]
private def c0_59 : Cert := .s 0 0x4060021c01008860 0x80809c0c01014108 0x88c094900000ccec [(0,.ds 0x7 [(55,.ds 0x1be5f9664f8ed17c370bc05 [(59,.dc 0x1fe77daf5590f1743f0c817),(33,.dc 0x17f43456)]),(29,.ds 0xed [(39,.s 0 0x8020008e01000028 0x40081c00018940 0x8060001220008ced [(42,.c 0 0x40009801008940 0x20040a01010028 0x60008220010d0d)]),(33,.c 0 0x40001e01008060 0x80c21010584 0x8040940220000cad)]),(33,.ds 0x4e90d [(10,.dc 0x1b51582d)])]),(29,.ds 0xed [(39,.ds 0x13a [(53,.ds 0x1ad [(10,.dc 0x1be6a93e0bc0d),(1,.ds 0x1e80e [(54,.dc 0x6a95c4f8c62105f0ec350bc0d)])]),(62,.ds 0x1f5 [(10,.s 1 0xc0081020018500 0x8820101012a 0xc0001e0000802a [(42,.ds 0x155 [(35,.dc 0x11e)])]),(1,.s 0 0xc0000c8800018008 0x40081c010101a0 0xc04004162100002e [(55,.c 0 0x4080008401000080 0x80000c0401010920 0x80800482200008a6),(11,.c 0 0x40001e21008004 0xc0000c0c01010080 0xc040048220000886)]),(33,.dc 0x571534550f308841183b)]),(33,.ds 0x10d [(10,.c 1 0xc022001040a 0x400c9001008120 0x40001e0001812a),(1,.ds 0xd [(7,.c 0 0x40089c21010040 0x80080a00018080 0xc000162000886a)])]),(1,.ds 0xd [(7,.dc 0x571163b8c22107f1743b0b41d)])]),(33,.ds 0x10d [(10,.ds 0x6f8560bc0d [(54,.dc 0x6d40e)]),(1,.ds 0xd [(7,.c 0 0x40c0100e01008040 0xa1c21010080 0xc08212200088aa)])]),(1,.ds 0xd [(7,.c 0 0x40c0101c01008040 0x200a0c21010080 0xe08210200088aa)])]),(1,.ds 0xd [(7,.s 0 0x840189c01018000 0x4040200a0800014088 0x40486080140100486a [(55,.c 0 0x40a0928401000000 0x800080601010080 0x8809082000008e2),(33,.dc 0x8c5f24f50f1fc320b81d)]),(33,.ds 0x10d [(10,.ds 0x1de4890e [(62,.ds 0 [(36,.dc 0x1fe7dddd570c2210760ac1e)])]),(39,.ds 0x13a [(62,.ds 0x1f7 [(55,.dc 0x1f26f93e17c2f)])])])]),(33,.ds 0x10d [(10,.c 0 0x80029c01008400 0x840080e00010120 0xc8c094820000c428),(39,.c 0 0x4040081c00010960 0x80800c0a0001c080 0x80c000960100c92c)])]
private def c0_60 : Cert := .ds 0x1af [(47,.s 0 0x40820000021006204 0x800008009065d0 0x408a0800820800c7e [(54,.ds 0x85db66bd1c3bcc619832 [(10,.dc 0x77daa2f865)]),(12,.ds 0x65 [(11,.c 0 0xa0000800807090 0x40800000020106004 0x40880800820001896)])]),(11,.s 1 0x60108024102880 0x4000001901096 0x44108800007816 [(66,.ds 0x2174ed16 [(1,.ds 0xe [(54,.dc 0x719b1)])]),(59,.ds 0x77d17 [(4,.s 0 0x840100801105000 0x8020000804804010 0x8860000405803802 [(55,.dc 0x775be6a966310a317c26)])]),(34,.dc 0x6bd9658d153bcc51dc661680e)]),(56,.s 0 0x40064100401802004 0x80000c011047c0 0x401c410080000764e [(29,.s 0 0x1a0000c01001008 0x401004001021e0 0x1c010082100346e [(9,.c 0 0xc0100400102200 0x20000420002024 0x1e010082000100e)]),(5,.s 0 0x24000000106680 0x40040100000806024 0x401c4100801901684 [(34,.dc 0x6f997450c42e8a71d80d),(1,.s 0 0x1a0000801806200 0x40004100000106484 0x40184100801001626 [(54,.c 0 0x40064100001801000 0x11006a0 0x40144100800105682)])])]),(59,.s 0 0x20000000006452 0x8080000804906188 0x88c0000c0580145e [(9,.c 0 0xc0100800105200 0x8020000804804018 0x88e010040480300e),(44,.dc 0x1be5980f)]),(35,.ds 0x11c2fc6e [(12,.ds 0x65 [(10,.c 1 0x820101502 0x8020108004900120 0x8020000804803022),(29,.c 1 0x20000020101196 0x401080001023e0 0x40100800003076)])]),(34,.s 0 0x40004108401100200 0x4210045d2 0x4802410002490447a [(55,.ds 0x85dbd6b997594d62f8a31942e [(1,.ds 0 [(66,.dc 0x6f9aa4f8d519c56138350b40d)])]),(12,.c 0 0x8020008404800228 0x40004100400101180 0x4802410002480547a)]),(55,.ds 0x1be [(66,.c 0 0xa0008001000600 0x40000000001101094 0x40080008004003676),(12,.dc 0x4f8bf19832)]),(12,.dc 0x2fc660d416)]
private def c0_61 : Cert := .s 0 0x8100810004806848 0x40840410220006034 0x48944800a24100e8c [(8,.s 0 0x840010e01802004 0x8180800c05100100 0x89c0c00224006454 [(39,.c 0 0x8080008c05802000 0x400420106550 0x80c0400a24805454),(50,.c 0 0x8180010604802000 0x400400106550 0x81c4400205005454),(12,.ds 0x66 [(13,.c 0 0x8180010800803040 0xc00000102110 0x8980800820101500)])]),(34,.s 0 0x40800010621800040 0x180408401004038 0x40984008220104688 [(11,.ds 0x715965d50f354a319c5d0fc27 [(63,.c 0 0x8080018201005000 0x804410020004010 0x8884000620101800),(39,.c 0 0x80008201005090 0x40000000420904000 0x40080400624801890),(14,.dc 0x66)]),(63,.c 0 0x804008401100600 0x410421004070 0x8884018220005648),(26,.s 0 0x80018401104208 0x40804000401001090 0x40884418004005068 [(10,.c 0 0x40004018000104400 0x800400401005020 0x40884000605101408),(33,.ds 0x10e [(39,.dc 0x859bf4e90f308a31dc360981d)])]),(12,.c 0 0x8040100208046c0 0x40000400400104030 0x40984008420101688)]),(39,.s 0 0x408805006a60 0x8080000a00105088 0x48080400224803c7c [(54,.dc 0x85dfd6dcee3545d1582d0981d)]),(55,.ds 0x1be [(11,.s 1 0xc00004101894 0x440804000021900080 0x440804410020003014 [(33,.dc 0x174438a60f824)]),(24,.ds 0xc2 [(6,.dc 0x855dd65d72434ed31ca30ec15)]),(12,.dc 0x774bf2886515c4a0dc15)]),(24,.ds 0xc2 [(6,.c 0 0x8100c00004006048 0x4000801106080 0x48944800a2500000c)]),(12,.ds 0x67 [(29,.ds 0x1ff71db65fcee07c16 [(11,.dc 0x1fe6d57e5c91f3b4a60ec15)])])]
private def d0_0_ch0 : List (Nat × Nat × Cert) := [(48,0x1000000000000,c0_5)]
private def d0_0_ch1 : List (Nat × Nat × Cert) := [(61,0x102000000000000000,c0_13)]
private def d0_0_ch2 : List (Nat × Nat × Cert) := [(11,0x800,c0_20),(59,0x40800000000000000,c0_23)]
private def d0_0_ch3 : List (Nat × Nat × Cert) := [(37,0x42000000000,c0_24),(39,0x108000000000,c0_26),(47,0x800000000000,c0_30),(10,0x400,c0_31)]
private def d0_0_ch4 : List (Nat × Nat × Cert) := [(56,0x8100000000000000,c0_33),(4,0x90,c0_34),(55,0x80000000000000,c0_35),(3,0x8,.s 0 0x205220610460ce0040 0x910000a54510a0200 0x94200031221c0124b [(51,.ds 0x19c [(19,.dc 0x8b51626806),(17,.c 1 0x842001000100b 0x210000421001800240 0x21000000040102120b),(34,.c 1 0x842001000100b 0x210000420020840240 0x21000000042144120b)]),(52,.ds 0x1a7 [(67,.dc 0x21c7c9cf508bf2689623832)]),(50,.ds 0x196 [(40,.dc 0x514bd2d06603806),(22,.ds 0x2d09e [(60,.dc 0x8bd6f52d22398b3)]),(23,.ds 0x8bd6f529222e89e [(46,.dc 0x819f25cce727032)])])]),(23,0x840000,.s 0 0x1403c2b4800824000 0x112006010100a4160 0x121c485c40081047 [(67,.s 0 0x84020010400824005 0x2040048100a4062 0x80214421c00081047 [(33,.c 0 0x800004016000a4042 0x80214004c10000020 0x4214020a00824007)]),(69,.ds 0x8b4f4 [(12,.dc 0x8bde47399c511344888f1dc36),(33,.c 0 0x2010040254408a0004 0x1210080c500a0160 0x200214084a00004045),(0,.dc 0x8bde473144488f52708f1dc32)]),(9,.ds 0x4e [(51,.dc 0x19c23876),(43,.c 0 0x52000b1000880200 0x2200802100a4020 0x5020010640825007),(33,.ds 0x434f4 [(34,.dc 0x45075)])]),(33,.ds 0x10d [(30,.c 0 0x10000025a10800120 0x14214484800000040 0x4204000650000167),(34,.dc 0x819e457d1427075)])]),(33,0x200000000,.ds 0x43405 [(62,.c 0 0x84004481441400004 0x90010004c51400320 0x14014084a20024206),(6,.s 0 0x280000401441424040 0x10014084850424100 0x290014004e21000007 [(41,.dc 0x22f8714e450c423476)]),(57,.ds 0x22f7394a489172d0740540d [(38,.dc 0x4cc46)]),(1,.c 0 0x900140a5801400200 0x80000080230424120 0x11014004e600a4006),(2,.ds 0x15 [(14,.dc 0x8bd4a48816)])]),(2,0x4,.ds 0x16 [(35,.ds 0x47c6603806 [(67,.c 0 0x84200030800080040 0x220400830020020 0x80020420020021007),(41,.c 0 0x210200200821400240 0x10200020810001120 0x10000200604a1046)]),(1,.ds 0xd [(22,.c 0 0x11038231000000200 0x5208004010400060 0x14214021000481246),(62,.c 0 0x94018281001000200 0x80008280070024120 0x10014005061025206),(12,.c 0 0x8003c2a5000001004 0x90008280030024320 0x11214014020025246)]),(12,.ds 0x66 [(51,.dc 0x6714e23c06),(0,.ds 0x7 [(36,.c 0 0x291000205000020240 0x1200014030424120 0x290204290020405005)])]),(0,.c 0 0x123c495000080040 0x211008214030024320 0x2902142800614a4245)]),(0,0x3,.s 0 0x123c495800080040 0x211008214030024320 0x290214280c614a4241 [(12,.ds 0x65 [(67,.dc 0x1cf5dd424cd272307419837),(22,.dc 0x8aa0673d6a4cd27474b713837)])]),(12,0x1000,.ds 0x66 [(51,.c 0 0x210008421020024200 0x4208000010400160 0x214200000420425240)])]
private def d0_0 : D1Cert := .o 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (d0_0_ch0 ++ (d0_0_ch1 ++ (d0_0_ch2 ++ (d0_0_ch3 ++ d0_0_ch4))))
private def d0_1_ch0 : List (Nat × Nat × Cert) := [(18,0x840000,c0_41),(19,0x1080000,c0_45)]
private def d0_1_ch1 : List (Nat × Nat × Cert) := [(59,0x40800000000000000,c0_46),(62,0x204000000000000000,c0_48),(41,0x420000000000,c0_49),(15,0x8000,c0_50),(56,0x8100000000000000,c0_51),(54,0x40000000000000,c0_52),(4,0x90,c0_53),(13,0x2000,c0_54),(44,0x108000000000,.s 1 0x20400004026300929 0x20000105142201264 0x40110014052590d [(16,.ds 0x86 [(35,.s 0 0x100940001244 0x120000000802010922 0x20001100162401827 [(61,.c 1 0x20001000022400902 0x100140401344 0x20000100942011806)]),(1,.ds 0xe [(8,.c 0 0x2081101000005040 0x1004100014100 0x2080104160001006)]),(0,.ds 0x7 [(32,.ds 0x102 [(29,.dc 0x6090721406)])])]),(35,.ds 0x11e [(11,.c 1 0x120000000006001807 0x120001100122520000 0x1000820621007),(8,.c 0 0x20001000162120002 0x401000804220140 0x22000100864201047),(1,.c 0 0x1100124520240 0x2401000800620020 0x400000864001246)]),(1,.s 0 0x1101140425244 0x2401004000724928 0x40010016410190e [(55,.ds 0x6f962408f5358a22344e0d815 [(12,.c 1 0x4024201026 0x400104000300b60 0x401000000521b06)])])]),(0,0x3,.s 0 0x1001060424245 0x20001004006234928 0x408096441190d [(68,.c 0 0x1001004224a68 0x100005004900035000 0x400496420182d),(55,.s 1 0x20004084062201025 0x20000004006210b60 0x5080004431905 [(32,.ds 0x102 [(29,.dc 0x182575072145e11817)])])]),(6,0x240,.ds 0x12341cf7348ce2b8670cc17 [(3,.ds 0 [(30,.dc 0x3c8d7)])]),(36,0x1000000000,.ds 0x127 [(3,.s 1 0x20401000022310008 0x404085100111000 0x20004084142621008 [(26,.c 0 0x4085140421000 0x922400000044420000 0x902005084106101008)]),(2,.ds 0x16 [(65,.c 0 0x1001104510900 0x22001004060424020 0x20004081064015904)])]),(2,0x4,.ds 0x16 [(35,.s 0 0x1000906730000 0x20401000060420120 0x122400000864211004 [(11,.dc 0x20b74d87470b723c5e)]),(65,.dc 0x8315e4d0a32308711c2c)])]
private def d0_1 : D1Cert := .o 1 0x20404084860111180 0x208400088107b10928 0x28005004804e258a8 (d0_1_ch0 ++ d0_1_ch1)
private def d0_2 : D1Cert := .o 0 0x20c0a09c0900011008 0x40085802018b20 0x80c4941020009f0f [(45,0x600000000000,c0_55),(66,0x40004000000000000,c0_56),(40,0x10002000000,c0_57),(22,0x4000400000,c0_58),(24,0x20001000000,c0_59),(23,0x8000800000,.s 0 0x204060001d00804860 0x80a0001510f 0xc0009600809eef [(42,.ds 0x154 [(35,.ds 0x1df47405 [(15,.c 0 0x204820008800810006 0x40800018e60 0x200800008200009f47),(39,.c 0 0x204060008900010b00 0x40800810460 0x40008200801f47)]),(59,.ds 0x1dd [(55,.dc 0x77dbe1745611405)])]),(47,.ds 0x17d [(10,.c 0 0x204860000b0000c020 0x80081800814500 0x8c080120080942b),(7,.s 0 0x2040a0000b0000c080 0x40081800814860 0xc08012008098eb [(59,.ds 0x1de [(55,.dc 0x1bf1985d)])]),(59,.ds 0x1df [(3,.c 1 0x80000088030001100b 0x4060081000818240 0x4000120000924b),(0,.ds 0x1be17405 [(15,.c 0 0x200820080800800040 0x880800018b00 0x200820800200009b05)])])]),(59,.ds 0x1dd [(55,.dc 0x1df6f95c45484174560ec05)])]),(6,0x8040,.c 0 0x200860081d20010000 0x80809c080001c1c0 0x88c094162000d04f),(7,0x400000080,.ds 0x117434750ec2f [(59,.ds 0x1df [(11,.ds 0x7619c5d [(33,.ds 0x5f50e [(44,.ds 0x162 [(69,.dc 0x779bf6d9654991643c77)])])])])]),(59,0x800000020000000,.s 0 0x204860040300005004 0x8c000001490b 0x8c0801a00001e0f [(44,.ds 0x167 [(1,.ds 0xe [(54,.dc 0x77d664710d1945e15c4f0740d)])]),(63,.ds 0x1ff [(1,.dc 0x775bf4991c43c671784e0540d)])]),(14,0x4020,.s 0 0x204020000300005007 0x80009c0000014120 0x8000941200001e27 [(54,.ds 0x1b5 [(10,.dc 0x10d19456)])]),(33,0x200000002,.ds 0x10d [(10,.ds 0x15c43 [(54,.dc 0x1b503c06)])])]
private def d0_3 : D1Cert := .o 0 0x240040318001806240 0x8000a100041069a8 0x48044900024800c7e [(53,0x20000000000000,c0_60),(36,0x1000000000,.s 0 0x208000211005806a60 0x40004010020106594 0x48104809024801c7e [(44,.ds 0x59d0d [(29,.s 1 0x40000000022010158e 0x1010011003f0 0x11020000307e [(11,.dc 0x17c26)]),(59,.c 1 0x80000000020410198e 0x1010011007d0 0x11020000745e)]),(59,.dc 0x7757e49d0d2fc3707815),(33,.ds 0x4e90d [(47,.dc 0x2155fced1582f0941f0540f)])]),(46,0x400000000000,c0_61),(34,0xc00000000,.s 0 0x200000218401004a62 0x8180210200105188 0x48180100600801c7a [(29,.ds 0xed [(44,.ds 0x167 [(33,.dc 0x1c66f9144385f0d42f0780d),(56,.c 1 0x400000000420100dc2 0x2000001000011013a8 0x11040000186a)])]),(59,.ds 0x778d719835 [(11,.c 0 0x208080210205804000 0x100000104890 0x8880110604901802)]),(50,.ds 0x1952f80d [(26,.ds 0xd7 [(12,.ds 0x65 [(10,.dc 0x1be5a917358670bc1e)])])]),(26,.ds 0xd7 [(12,.c 0 0x200080318000004650 0x40000210400101180 0x40080100404005c7a)])]),(55,0xc0000000000000,.s 0 0x200000a18005002a62 0x40004210020102594 0x48184800224001c76 [(44,.ds 0x1de59cee17c560dc2f09416 [(26,.dc 0x775be598d70d8260540d)]),(23,.ds 0x77d6a4fcbe0940f [(47,.dc 0x1dd6f97f17c560bc260540d)]),(59,.c 0 0x200080210201003210 0x80008100041029c0 0x8880800204001c56)]),(56,0x900000000000000,.c 0 0x240004210021006604 0x1100009069e0 0x40104100220801c6e),(33,0x200000000,.ds 0x43456 [(50,.dc 0x658bf)]),(12,0x1000,.ds 0x19456 [(29,.dc 0x59cee)])]
private def d0_4 : D1Cert := .o 0 0x204860000d00006004 0x8000180000c7c0 0x88c010140080ae4d [(4,0x10,.ds 0x1b708c0e [(26,.ds 0xd519845 [(33,.ds 0x22e5890d [(11,.c 1 0x204004813 0x40c0101100008010 0xc0001e0000c003)]),(44,.ds 0x6d967499141f8771384309c0d [(12,.ds 0x67 [(14,.dc 0x45874)])])]),(47,.ds 0x17d43845 [(12,.ds 0x22e2e865 [(11,.c 1 0x800800001813 0x40e0001000808010 0xc000180000f003)]),(23,.ds 0x6d92647cbf1f86c1384309c0d [(33,.ds 0x10f [(35,.dc 0x4706e)])])]),(8,.ds 0x47 [(55,.dc 0x6f50f19c07),(33,.dc 0x22e5890d),(12,.dc 0x22e2e865)]),(33,.ds 0x10e [(34,.dc 0x45077)]),(12,.ds 0x66 [(13,.dc 0x47c6c)])]),(26,0x800004000000,.ds 0xd51980d [(33,.ds 0x10d [(11,.s 0 0x4000100a04004003 0x200800000d00004084 0x200840001704008807 [(55,.dc 0x1be03405)]),(44,.ds 0x162 [(69,.ds 0x22e [(54,.dc 0x8a967)])])]),(44,.ds 0x162 [(69,.ds 0x22d59d221e85f0c807 [(55,.c 0 0x200080100400000440 0x800000400001084 0x880100004001dc5)]),(53,.s 1 0x820000404001186 0x100000008fc1 0x800000c00005e07 [(3,.dc 0x765674544b07806)])])]),(12,0x200001000,.ds 0x66 [(13,.dc 0x11f1b00e),(1,.ds 0xe [(54,.dc 0x1ff59cba19c551383507c0d)])]),(1,0x2,.ds 0xe [(54,.dc 0x6dc56)])]
private def d0_5 : D1Cert := .o 0 0x204060001500046b00 0x8010800000e010 0xc0109c00049b0b [(23,0x100000800000,.ds 0x11543cbf1f81f [(39,.ds 0x13e [(36,.dc 0x23f8de2f7dd22435072e81d)])]),(33,0x200001000,.dc 0x13e49d1c4510d25c7e1d46e)]
private def d0_6 : D1Cert := .plain (.c 0 0x204060001100040a00 0x80100000008440 0xc0101200049e4f)
private def d0_7 : D1Cert := .plain (.dc 0x10d19437)
private def d0_8 : D1Cert := .plain (.dc 0x66)
private def orbs_0 : List (Nat × Nat × D1Cert) := [(28,0x91212000090000000,d0_0),(48,0x122409000048000000,d0_1),(16,0xc6000630000,d0_2),(20,0x630003180000,d0_3),(59,0x48904800024000000,d0_4),(4,0xc000061b0,d0_5),(18,0x108000840000,d0_6),(6,0x1000008240,d0_7),(12,0x200001003,d0_8)]
set_option maxHeartbeats 8000000 in
private lemma modes_0_ok : checkModesOk5 l4_0 cands_0 modes_0 badCols_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_0_ok : checkVmCompatOk cands_0 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0x200001000 0xc0001c0000e00c 0x7f0003e0001f0071 0x3f80007c0003e00382 0x43874384241c212494 0x9c389c0848e0424928 0x48904908024840000 0xe95229210349081e40 0xf264f2421192108003 compat_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_0_ok : checkCandsComplete l4_0 cands_0 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_0_ok : checkAutsOk5 l4_0 cands_0 auts_0 orbs_0 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_0_nodup : cands_0.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_0_ok : chkMode_0 0 (0xffffffffffffffffff - (0xffffffffffffffffff &&& foldOrbsD1 orbs_0 0)) 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_0_ch0_ok : checkD1OrbsG chkMode_0 compat_0 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (1 <<< 28) 0xbdfbbdfffe61ce5fff d0_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_0_ch1_ok : checkD1OrbsG chkMode_0 compat_0 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (1 <<< 28) 0xbdfbbcfffe61ce5fff d0_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_0_ch2_ok : checkD1OrbsG chkMode_0 compat_0 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (1 <<< 28) 0xaddbbcfffe61ce5fff d0_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_0_ch3_ok : checkD1OrbsG chkMode_0 compat_0 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (1 <<< 28) 0xa9d3bcfffe61ce57ff d0_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_0_ch4_ok : checkD1OrbsG chkMode_0 compat_0 0 0x20103c6c4c400e0000 0x910000614510a0320 0x9421c0b5821404240 (1 <<< 28) 0xa9d3bc6b5e61ce53ff d0_0_ch4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb0_0_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 28) 0xbdfbbdfffe61ce5fff d0_0 = true := by
  unfold d0_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb0_0_ch0_ok ?_
  rw [show peelOrbsC 0xbdfbbdfffe61ce5fff d0_0_ch0 = 0xbdfbbcfffe61ce5fff by decide]
  refine checkD1OrbsG_append_of orb0_0_ch1_ok ?_
  rw [show peelOrbsC 0xbdfbbcfffe61ce5fff d0_0_ch1 = 0xaddbbcfffe61ce5fff by decide]
  refine checkD1OrbsG_append_of orb0_0_ch2_ok ?_
  rw [show peelOrbsC 0xaddbbcfffe61ce5fff d0_0_ch2 = 0xa9d3bcfffe61ce57ff by decide]
  refine checkD1OrbsG_append_of orb0_0_ch3_ok ?_
  rw [show peelOrbsC 0xa9d3bcfffe61ce57ff d0_0_ch3 = 0xa9d3bc6b5e61ce53ff by decide]
  exact orb0_0_ch4_ok
set_option maxHeartbeats 12000000 in
private lemma orb0_1_ch0_ok : checkD1OrbsG chkMode_0 compat_0 1 0x20404084860111180 0x208400088107b10928 0x28005004804e258a8 (1 <<< 48) 0xb6edc45ad967fffbff d0_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_1_ch1_ok : checkD1OrbsG chkMode_0 compat_0 1 0x20404084860111180 0x208400088107b10928 0x28005004804e258a8 (1 <<< 48) 0xb6edc45ad96673fbff d0_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb0_1_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 48) 0xb6edc45ad967fffbff d0_1 = true := by
  unfold d0_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb0_1_ch0_ok ?_
  rw [show peelOrbsC 0xb6edc45ad967fffbff d0_1_ch0 = 0xb6edc45ad96673fbff by decide]
  exact orb0_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb0_2_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 16) 0xe4c8e4ffdf23c0dfef d0_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_3_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 20) 0xe489e4f19e25807ffe d0_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_4_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 59) 0xe0c0e0901f0480ffdf d0_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_5_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 4) 0xe040e0109f0084fb0b d0_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_6_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 18) 0xe040e0101300009e4f d0_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_7_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 6) 0xe000e000130000900f d0_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb0_8_ok : checkD1Cert chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f (1 <<< 12) 0xe040e0000000000c0f d0_8 = true := by decide
private lemma orbs_0_ok : checkOrbsG5 chkMode_0 compat_0 0 0x20c1a080014d080008 0x820400050490a8b20 0x881c4801024008f0f 0xffffffffffffffffff orbs_0 = true := by
  unfold orbs_0
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffffff - (1 <<< 28)) &&& compat_0 28 = 0xbdfbbdfffe61ce5fff by decide]; exact orb0_0_ok
  rw [show 0xffffffffffffffffff - (0xffffffffffffffffff &&& 0x91212000090000000) = 0xf6ededffff6fffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf6ededffff6fffffff - (1 <<< 48)) &&& compat_0 48 = 0xb6edc45ad967fffbff by decide]; exact orb0_1_ok
  rw [show 0xf6ededffff6fffffff - (0xf6ededffff6fffffff &&& 0x122409000048000000) = 0xe4c9e4ffff27ffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe4c9e4ffff27ffffff - (1 <<< 16)) &&& compat_0 16 = 0xe4c8e4ffdf23c0dfef by decide]; exact orb0_2_ok
  rw [show 0xe4c9e4ffff27ffffff - (0xe4c9e4ffff27ffffff &&& 0xc6000630000) = 0xe4c9e4f39f279cffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe4c9e4f39f279cffff - (1 <<< 20)) &&& compat_0 20 = 0xe489e4f19e25807ffe by decide]; exact orb0_3_ok
  rw [show 0xe4c9e4f39f279cffff - (0xe4c9e4f39f279cffff &&& 0x630003180000) = 0xe4c9e4909f2484ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe4c9e4909f2484ffff - (1 <<< 59)) &&& compat_0 59 = 0xe0c0e0901f0480ffdf by decide]; exact orb0_4_ok
  rw [show 0xe4c9e4909f2484ffff - (0xe4c9e4909f2484ffff &&& 0x48904800024000000) = 0xe040e0109f0084ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe040e0109f0084ffff - (1 <<< 4)) &&& compat_0 4 = 0xe040e0109f0084fb0b by decide]; exact orb0_5_ok
  rw [show 0xe040e0109f0084ffff - (0xe040e0109f0084ffff &&& 0xc000061b0) = 0xe040e0109300849e4f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe040e0109300849e4f - (1 <<< 18)) &&& compat_0 18 = 0xe040e0101300009e4f by decide]; exact orb0_6_ok
  rw [show 0xe040e0109300849e4f - (0xe040e0109300849e4f &&& 0x108000840000) = 0xe040e0001300009e4f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe040e0001300009e4f - (1 <<< 6)) &&& compat_0 6 = 0xe000e000130000900f by decide]; exact orb0_7_ok
  rw [show 0xe040e0001300009e4f - (0xe040e0001300009e4f &&& 0x1000008240) = 0xe040e0000300001c0f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xe040e0000300001c0f - (1 <<< 12)) &&& compat_0 12 = 0xe040e0000000000c0f by decide]; exact orb0_8_ok
  rw [show 0xe040e0000300001c0f - (0xe040e0000300001c0f &&& 0x200001003) = 0xe040e0000100000c0c by decide]
  rfl
private lemma solve_cls_0 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_0)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_0_ok vm_0_ok comp_0_ok auts_0_ok cands_0_nodup
    root_0_ok orbs_0_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw0 hd2
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero (by rw [hd2]; decide))
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw0
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd2
  have hcase : cid = 0 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) == 2) || c == 0) = true := by decide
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
  exact False.elim (solve_cls_0 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
