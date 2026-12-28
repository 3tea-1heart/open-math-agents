import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H3.R1.H1`
(isomorphism classes `['9a']`) via finite orbit-reduced 7-coloring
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

private def l4_9a : List Nat := [0xf,0xf0,0x311,0xc21,0x542]
private def cands_9a : List Nat := [0x1041,0x1081,0x812,0x1012,0x222,0x1022,0x282,0x882,0x1082,0xa02,0x1202,0x1802,0x414,0x814,0x1014,0x124,0x224,0x1024,0x244,0x844,0x1044,0x184,0x284,0x484,0x884,0x1084,0x904,0x1104,0x604,0xa04,0x1204,0x1404,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0x1408,0x1808,0x1410,0x1810,0x1120,0x1220,0xa40,0x1240,0x1840,0x980,0x1180,0x680,0xa80,0x1280,0x1480,0x1880,0x1900,0x1600,0x1a00]
private def compat_9a (i : Nat) : Nat := (if i < 35 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7fe7fffdffffeffffc else 0x71bfffbffffdfffefc) else (if i < 3 then 0x7fff7ffffbffffd573 else 0x7fff3ffff7ffffb2d3)) else (if i < 6 then (if i < 5 then 0x7ffdffffdffffef98f else 0x7ffcffffbffffdf2c7) else (if i < 7 then 0x7c7ffff7ffffbff82f else 0x76dfffdffffefff43b))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x71bfffbffffdfff215 else 0x3efbfbffffdffff12b) else (if i < 11 then 0x1df5f7ffffbffff087 else 0x27ef5ffffefffff053)) else (if i < 14 then (if i < 13 then 0x7fffbffffd6f7f8fff else 0x7fff7ffffadaf78ffb) else (if i < 15 then 0x7fff3ffff635ed8ff7 else (if i < 16 then 0x7ffeffffeff3dc7fff else 0x7ffdffffdf8fb87fef))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then 0x7ffcffffbe35ec3fdf else 0x7ff3ffff7f8fa2ffff) else (if i < 20 then 0x7febfffefedae3dfff else 0x7fe7fffdfe35e1bffe)) else (if i < 23 then (if i < 22 then 0x7f9ffffbfff01f7fff else 0x7c7ffff7ff8c1affbf) else (if i < 24 then 0x7b7fffefff6c1fefff else (if i < 25 then 0x76dfffdffed817df7f else 0x71bfffbffe340dbefd)))) else (if i < 30 then (if i < 28 then (if i < 27 then 0x6fdfff7ffed2d75fff else 0x6fbefefffe31cd3fff) else (if i < 29 then 0x5f7ffdffff0f3aefff else 0x3efbfbfffe8ab2ddff)) else (if i < 32 then (if i < 31 then 0x1df5f7fffe05a8bbff else 0x5bffaffffe256dafff) else (if i < 33 then 0x27ef5ffffe10e597ff else (if i < 34 then 0x7fffadeff1ffffefff else 0x7fff5b5ef1ffffdffb)))))) else (if i < 53 then (if i < 44 then (if i < 39 then (if i < 37 then (if i < 36 then 0x7fff06bdb1ffffbff7 else 0x7ffefe7b8fffff7fff) else (if i < 38 then 0x7ffdf1f70ffffeffef else 0x7ffcc6bd87fffdffdf)) else (if i < 41 then (if i < 40 then 0x7ff3f1f45ffffbffff else 0x7febdb5c7bfff7ffff) else (if i < 42 then 0x7fe7c6bc37ffeffffe else (if i < 43 then 0x7f9ffe03efffdfffff else 0x7c7ff1835fffbfffbf)))) else (if i < 48 then (if i < 46 then (if i < 45 then 0x7b7fed83fdff7fffff else 0x76dfdb02fbfeffff7f) else (if i < 47 then 0x71bfc681b7fdfffefd else 0x6fdfda5aebfbffffff)) else (if i < 50 then (if i < 49 then 0x6fbec639a7f7ffffff else 0x5f7fe1e75defffffff) else (if i < 51 then 0x3efbd1565bdffffdff else (if i < 52 then 0x1df5c0b517bffffbff else 0x5bff84adb57fffffff))))) else (if i < 62 then (if i < 57 then (if i < 55 then (if i < 54 then 0x27ef421cb2fffff7ff else 0x5bff2ffff57fffaff7) else (if i < 56 then 0x27ef1ffff2ffff97f3 else 0x6fbcfeffaff7fd7fdf)) else (if i < 59 then (if i < 58 then 0x1df4f7ff9fbffcfbcf else 0x3ee3fbfe7fdff3fdff) else (if i < 60 then 0x1de1f7fd7fbfebfbfe else (if i < 61 then 0x27e35ffcfeffe7f7fe else 0x669fff5bfffadfff7f)))) else (if i < 66 then (if i < 64 then (if i < 63 then 0x619efebbfff5dffefd else 0x587ffde7ffef3fffbf) else (if i < 65 then 0x345bfbd7ffdebffd3f else 0x1035f7b7ffbdbffabd)) else (if i < 68 then (if i < 67 then 0x513fafafff7d7ffefd else 0x208f5f9ffefcfff67d) else (if i < 69 then 0x278e5e7ffef3fff7ff else (if i < 70 then 0x1975a5ffff2ffffbff else 0x4e153fffe9ffff1ff)))))))
private def modes_9a : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,4]]
private def badCols_9a : List (List Nat) := [[0xfffffffffffffffff,0x73efcf8cbe7c65f65f,0x7db7f6b177b58bbab7,0x34fd5397929cbc9ffd,0x0,0x0,0x0],[0x3fffffffffffff,0xfffc07ffe03fff1ff,0x73efcf8cbe7c65f65f,0x7db7f6b177b58bbab7,0x34fd5397929cbc9ffd,0x0,0x0]]
private def auts_9a : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,1,3,2,5,4,6,7,10,11,8,9,12]]
private def chkMode_9a (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0xc0000e0000700c 0x300007000038030 0x1c000380001c0001 0xfe0007c0003e001c2 0x10610184100c208000 0x638e0e08a070450650 0x248052100290801000 0x5934a4a10525082a84 0x7e5bf94249ca124d2b badCols_9a m U b0 b1 b2
private def c9a_0 : Cert := .s 0 0x20044b10400803800 0x2201002cc09002000 0x2054a74831051000 [(33,.s 1 0x4000082380c0800 0x2000a6c009810011 0x2404a422200d0011 [(40,.c 0 0x47031842800 0x20000016009002000 0x22000051230050011),(36,.s 0 0x20000021011802800 0x22000208008012011 0x24002012300d0811 [(50,.dc 0x20f7b59427c962146f09405)]),(13,.ds 0x6d [(50,.c 0 0x20000064010842800 0x20004000008002000 0x2004040210050811)])]),(37,.s 0 0x4501028218c2800 0x2000022019003001 0x22450830c300c1001 [(45,.dc 0x82d6f534e537cbd19405),(42,.dc 0x83157529424b514314bd17c05)]),(49,.s 1 0x2005029082800 0x2000a70008810011 0x22000a45421092011 [(18,.c 1 0x2841800041801 0x234809840010 0x20000a51408003011),(35,.ds 0x8391d3b4c321467 [(40,.c 0 0x20000011821803000 0x2000829000800 0x22002041000013811)]),(12,.ds 0x67 [(16,.ds 0x539464ccc326c86 [(36,.dc 0x83dee5b54349cc621406)])])]),(19,.ds 0x6d49d09406 [(28,.ds 0xe6 [(50,.c 1 0x4160808000011 0x10025810080800 0x20000141010000811),(36,.dc 0x49427)]),(36,.dc 0x12521c27),(16,.ds 0x87 [(38,.dc 0x1b755d35)])]),(58,.ds 0x1d56d5252186509806 [(28,.ds 0xe6 [(4,.ds 0x27 [(38,.dc 0x1b755935)])])]),(36,.ds 0x49427 [(16,.dc 0xc521c05),(0,.ds 0x5 [(18,.c 0 0x22050100801800810 0x20004210408040000 0x2054211c09003011)])]),(4,.ds 0x26 [(50,.c 1 0x4100808840011 0x10064811041800 0x20000140010803811),(0,.ds 0x5 [(18,.c 0 0x50104801842800 0x20000014409002000 0x22050a50c00041011)])]),(0,.ds 0x5 [(18,.c 0 0x50104801842800 0x20004014409002000 0x2054a50c08041001)])]
private def c9a_1 : Cert := .s 0 0x1400e029082002 0x208e30c20012012 0x8204a1b408010810 [(58,.s 0 0x8218427001002800 0x2208a42009012011 0xa440a41200011811 [(35,.c 0 0x600003001003802 0x8200002809002000 0xa400a41800011013),(34,.ds 0x15545c0f [(61,.s 1 0x2200002008001810 0x8010425008000001 0xa200003400011013 [(51,.c 0 0x2048000000010810 0x408001008001002 0xa440001400011013)])]),(1,.dc 0x6dc0d)]),(59,.ds 0x1db5d153 [(35,.ds 0x5b9464bd1c2106f19c0f [(47,.dc 0x1fe77d2d36c6d1945e0940d),(61,.c 1 0x4002808003010 0x8000011800080800 0x8000003020013812)]),(33,.s 0 0x8000405020092802 0x804650028010002 0xa004215209082010 [(47,.dc 0x17e4dd2f374c727c6f),(37,.dc 0x1ef77d735192c3b4de2746c)]),(54,.s 0 0x8000414429082002 0x800403020002802 0xa040a53408010810 [(50,.dc 0x7fdde65172498db3186e)]),(61,.ds 0x7bd464bd16 [(12,.dc 0x21067)]),(12,.c 1 0x804a50408010010 0x810047001081800 0xe13420011812)]),(18,.s 0 0x2258026201003010 0x20c652409042000 0xa044211608001810 [(35,.c 0 0x2204a42000001812 0x8004012808040002 0xa200a51009003011),(47,.c 0 0x250006201042800 0x8208426009002000 0x8050800208041013),(0,.ds 0x6 [(54,.dc 0x5b93416805)]),(1,.ds 0xe [(54,.s 1 0x8004041008040800 0x200274401040010 0x8200213400002812 [(51,.c 0 0x8001001042802 0x8008010409002000 0xa040251400040012)]),(61,.ds 0x1fe7b5cd4990d1945e0940c [(51,.dc 0x6754243c27)])])]),(33,.s 0 0x800c427000000800 0x200ca4a008010011 0xa000a41221090811 [(40,.c 0 0x208007021002802 0x8208456009002000 0xa000011228010013),(57,.ds 0x730c41b00d [(50,.dc 0x7f5cf5594d43cc72686d03005)]),(13,.ds 0x1b00d [(50,.dc 0x7fded558851bc2503005)]),(1,.c 0 0x800c027001000800 0xc00a228080002 0xa000a41220090812)]),(42,.ds 0x157 [(40,.c 0 0x258006821012800 0x8208056009002000 0x8050010828011013),(34,.ds 0x11421067 [(29,.ds 0x6dd4a454db17805 [(51,.dc 0x7fdb66715645cee1945a0940d),(57,.dc 0x1b66994d4ed143b85a)]),(0,.c 0 0x240042000011810 0x21800e009090000 0x8058044401081011),(54,.c 0 0x8000024401000802 0x20800a408080002 0x8248042000090810)]),(54,.c 0 0x44040020010812 0x20c00e029082002 0x8248066001092011),(12,.ds 0x21067 [(0,.c 1 0xc048008001011 0x1800c821080800 0x210046821091011)]),(0,.c 0 0x20c042000010810 0x1c00e829080000 0x8210044821092011)]),(54,.s 1 0x800c029008000800 0x208a3c401090010 0x8200e11420012812 [(37,.c 0 0x40002021082802 0x8000430428002002 0xa040a12409080001),(0,.ds 0x7 [(40,.c 0 0x40414020012810 0x2208404029002000 0xa248011001010011),(57,.c 1 0x4a08428000001 0x8000409008080800 0x8200a01401002801)])]),(61,.ds 0x1ef5192f [(34,.s 0 0x8210407000090800 0x200002408010013 0xa008029400001813 [(29,.dc 0x1cd5293b4b4ec)]),(0,.ds 0x7 [(57,.c 1 0x8000001008002801 0x14418008081000 0x8004019820003001),(12,.dc 0x21067)]),(12,.dc 0x21067)]),(12,.ds 0x21067 [(34,.ds 0x7f9745293b4b51636c9f19406 [(51,.c 0 0x8000001021080800 0x8000029001000 0x8008001400091013)]),(0,.ds 0x7 [(40,.c 0 0x8208017001000800 0x218406829010000 0x8010401820011811),(57,.c 0 0x210600821080800 0x8200209009000000 0x8014c01820081001)])]),(0,.ds 0x7 [(40,.c 0 0x8208017001002800 0x218406829002000 0x8010401820010811),(57,.c 0 0x14600c20080800 0x204208409002000 0x8210c01821082001)])]
private def c9a_2 : Cert := .s 0 0x10010210021482050 0x10800889029c01001 0x8108410108d3851 [(50,.c 1 0x4040008043051 0x10041011cc0800 0x1010c13853),(58,.s 0 0x210002011c02800 0x2200ac2008012051 0x2400a41010c11813 [(34,.ds 0x114 [(37,.dc 0x1554bc0c)])]),(37,.s 0 0x12408802842 0x2000a42010443003 0x2010a50439081041 [(64,.c 1 0x800840010841801 0x8100504080c0000 0x812418803003),(59,.c 0 0x10810431482002 0x2800240028002042 0x2800a52410c01800)]),(34,.s 1 0x9038440800 0x10010088009081041 0x10000081430451043 [(23,.s 0 0x200001420810803 0x2a000c8408050000 0x28100410200c0053 [(64,.c 0 0x100100410000c0800 0x10a00008008800000 0xa00041400850813)]),(4,.c 0 0x10010041031481800 0x12800088028440000 0x2800041410041813),(42,.c 0 0x100100080214c0800 0x10a00040028401040 0xa00048410051803)]),(61,.ds 0x7bd252e8b52100c [(57,.ds 0x1cf [(0,.c 0 0x200018000883800 0x2210080008042040 0x2010009030c41801)])]),(57,.s 0 0x10210000001c02840 0x200ac8019003001 0x10010a410304c1043 [(40,.c 0 0x10010041031440800 0x10200090029c00040 0x200051010843803)]),(1,.ds 0xf [(23,.s 0 0x800841020850802 0x298028010002 0x810a510000c2050 [(64,.dc 0x811a75f54527c851bc0d)]),(59,.s 1 0x10080019082850 0x800ad1008001040 0x810841021093012 [(22,.c 0 0x800841000001802 0x10000000482002 0x810a51008083010)])])]
private def c9a_3 : Cert := .s 0 0x40004110c20c10802 0x87829492040 0x42804a57401083002 [(46,.s 1 0x802001018003840 0x4c10408880040 0x804811420c13000 [(24,.s 1 0x6810418000800 0x40000209001050 0x44c10600011050 [(37,.c 0 0x800002601000800 0x40812009000040 0x840c10610001000),(36,.ds 0x127 [(33,.c 0 0x401011010800 0x804410000010000 0x4011218000850),(4,.c 0 0x6400410000800 0x804001409000000 0x842011011001810)])]),(37,.ds 0x4b50e2dc6d [(29,.c 0 0x800400620800800 0xc10028000040 0x2840812600001000)]),(33,.s 0 0x10004400020882810 0x10004810038410040 0x2800c10210492010 [(36,.ds 0x5c926398be2d89a17827 [(13,.ds 0x6c [(64,.dc 0x207),(50,.dc 0x197)])])]),(4,.ds 0x27 [(50,.c 0 0x4401010c80800 0x804000008002000 0x2840001010c03810)])]),(64,.s 1 0x2810418010812 0x800141008083000 0x10800855c00013012 [(33,.c 0 0x10000814010810800 0x50800047000082002 0x40000813218092012),(37,.c 0 0x50040102800880800 0x10000810c18000002 0x40840852410083002),(23,.dc 0x805dc368bb27c5b)]),(28,.s 0 0x40106a01082850 0x804256409002000 0x44a11e18080052 [(43,.s 0 0x42800810400082002 0x40080e09002012 0x2840801a11000810 [(38,.c 0 0x4411082802 0x2800080608002002 0x42840810210000810)]),(61,.s 1 0x40000a18000850 0x40000107008082000 0x44007e00082052 [(40,.ds 0x143 [(44,.c 0 0x107010002802 0x800012008002042 0x2040015818000050)])]),(66,.s 0 0x40004216409082000 0x800006a01002050 0x4251e18000850 [(47,.dc 0x1df5fd1d434e636c5e0d425)])]),(49,.s 1 0x2005029082840 0x40040a50008801050 0x40a45c21493010 [(1,.ds 0x51d1c368b416c0d [(42,.ds 0 [(40,.c 0 0x2004821c00802 0x800044829403040 0x842050000013012)])])]),(33,.ds 0x5f90d [(45,.c 0 0x40000203000892802 0x800204020410000 0x40000007228482052),(42,.c 0 0x6021c92800 0x40804050020410002 0x40004016209082052),(4,.c 1 0x4880208000012 0x40000091008c80800 0x5221c02812)]),(54,.s 0 0x4314429802800 0x8008c5021402040 0x2844a53408010010 [(19,.c 1 0x2040ac0008410050 0x187000c80840 0x2044a47400090012),(1,.ds 0xc [(24,.c 0 0x804141400000802 0x4086409000042 0x840857001010010),(38,.dc 0x17d5b55536cb41bc0e)])]),(4,.ds 0x26 [(50,.dc 0x1db65d34498df3109e1b825)])]
private def c9a_4 : Cert := .ds 0x1ee5090e [(45,.s 0 0x208206010850800 0x4020802f020082002 0x400002012380d2052 [(22,.c 0 0x40208207000082002 0x20800e208400800 0x40000021200482813),(0,.dc 0x24c06)]),(47,.s 0 0x208826001800013 0x40208482029082040 0x40000c002204d2813 [(28,.s 0 0x10200006209002840 0x4020848e001082010 0x50000c00218080053 [(41,.c 1 0x200880219080050 0x100000a0008000840 0x10200022201082012)]),(39,.c 0 0x50000404021c82802 0x1020080c029410000 0x40200c00200092053),(64,.c 0 0x402000060008c2800 0x10208426208002000 0x500008002080d0013)]),(19,.s 1 0x80218010853 0x4000c48a008880040 0x1000c00e200c10013 [(41,.s 0 0x50004083000880802 0x120040e0010410000 0x42000043218090052 [(57,.c 1 0x20208480042 0x40000061010c00840 0x100040c1210080802)]),(42,.s 0 0x4020c00e008080000 0x208044010c00800 0x400a218c10813 [(6,.c 0 0x208006200880800 0x4020c00e008000042 0x40004048210090003),(64,.dc 0x811cf67d564ed374bce636c5e)]),(36,.s 0 0x1000c081000c00841 0x4000c488008080002 0x52200401200490053 [(28,.c 1 0x88218000813 0x50000489008080040 0x1000c001200000053)])]),(6,.s 0 0x208467011042800 0x4020c01a009802040 0x40004059230850803 [(61,.ds 0x1ed [(29,.c 1 0x802b000000803 0x40008038208800040 0x407228000043),(1,.dc 0x2e80f)])]),(13,.ds 0x1cc1b006 [(22,.ds 0xb7 [(1,.s 0 0x7000402802 0xc03a008002002 0x220401d208400010 [(42,.dc 0x1cc67153539464d00d)]),(42,.c 0 0x4020c01e000002800 0x208026208402000 0x40004058208000011)]),(64,.c 0 0x40208436000812012 0x20804f018042800 0x50000441210050813),(1,.c 0 0x67010842802 0xc09a008002002 0x2204051218050810)]),(1,.ds 0xe [(57,.c 0 0x10004030221c00002 0x2204088028000002 0x12200041211440800),(61,.c 0 0x8037010c40800 0xc08e028000002 0x2004001230450812)]),(0,.ds 0x6 [(57,.c 1 0x10004008229440001 0x40000059010840800 0x100004c1231400801)])]
private def c9a_5 : Cert := .s 0 0x50200b14421c10010 0x10008465831440800 0x206adb418050810 [(65,c9a_0),(63,c9a_1),(52,c9a_2),(59,c9a_3),(58,.s 0 0x40208507011803800 0x2248a66801412050 0x2440a41218811810 [(43,.s 1 0x881018001803 0x20000a4a09810010 0x2200801e00013013 [(69,.c 0 0x400024e01802002 0x81408003802 0x2400801a00011811)]),(49,.s 1 0x2002860808410051 0x621800c01840 0x2200845001813811 [(34,.c 1 0x2001009c00841 0x2200464008001050 0x2200041401c11013),(1,.c 0 0x600005001803802 0x202024809402040 0x2442a41008011012)]),(34,.ds 0x11703c07 [(42,.c 0 0x648046001801800 0x40208006409000052 0x40440060410411013),(54,.s 0 0x8504410810803 0x2208406009000050 0x2640003411010013 [(22,.ds 0xb6 [(41,.c 0 0x440101400000802 0x20408400002 0x2640023000400010),(1,.dc 0x1ed7599f4dd2d499142d025)]),(41,.dc 0x1cc53d2c)]),(61,.s 0 0x2208506000801810 0x8404418410041 0x42600003410411013 [(41,.dc 0x1cc5392c)])]),(1,.c 0 0x208107011803802 0x608026a09402040 0x2440a41218011012),(0,.ds 0x7 [(54,.c 0 0x2248246001012810 0x608506009002040 0x2440f41010c10011)])]),(33,c9a_4),(19,.s 0 0x5000c5a6800480040 0x200caca008010011 0x12000a65810c11851 [(49,.s 1 0x2021808c01840 0xc64800480051 0x200a41400811811 [(66,.c 1 0x2a20c08410051 0x40000061800481840 0x200a45400011811),(1,.dc 0x1ce5f96e559272fc5f0980d)]),(57,.ds 0x73d5b4500c [(54,.ds 0x1b6 [(41,.c 1 0x40861010480040 0x100003a0008c00840 0x100442c1408080002),(0,.c 1 0x48c1018400041 0x588000c80840 0x200a49410800801)]),(0,.ds 0x6 [(35,.c 1 0x841818401041 0x40000108800c80840 0x10004ac9010801801)])]),(54,.ds 0x1b7 [(34,.ds 0x15b4500c [(37,.c 1 0x60010c00801 0x540408080040 0x22418c00043),(51,.c 1 0x8140008010051 0x1018c80840 0x141410c10813),(0,.c 0 0x12040544000490000 0x1000008d018c00800 0x2040041410810851)]),(1,.ds 0x56c0c [(51,.c 0 0x10000101010c00802 0x10008000008480040 0x2048a41010090012)]),(0,.ds 0x6 [(38,.c 0 0x10040104000c80850 0x1000408c008400000 0x2044ac8010090051)])]),(34,.ds 0x45c0f [(42,.ds 0x155 [(23,.c 0 0x8006400880802 0x10000028408000042 0x10008066000090051)]),(61,.c 0 0x40000501410c90802 0x200808e408010002 0x2008027010c01851)]),(1,.ds 0x56c0c [(51,.c 0 0x10000101010c01802 0x10008000008480040 0x2008a41010091012)])]),(54,.s 1 0x206ed0408010010 0x5c1030c40800 0x208a17431452010 [(39,.s 1 0x748008010810 0xd039c00001 0x741430412013 [(47,.dc 0x7397f5d4ed38837),(6,.s 0 0x200740400812800 0x200001438002043 0x2040749031010003 [(38,.dc 0x13445cec)]),(57,.c 0 0x10040501021802802 0x2200648028002002 0x12240241411400001)]),(41,.ds 0x530b40d00f [(43,.c 0 0x200021411842800 0x200080428002002 0x2040801030050812),(42,.dc 0x1cd55c0e)]),(6,.s 0 0x20c316409802800 0x208446031052003 0x44a11438010043 [(49,.s 1 0x202a10408010840 0x45029802041 0x200e51420012003 [(18,.s 1 0x2640008040840 0x810408800043 0x200e44401042003 [(36,.c 0 0x40401000842802 0x200610408002042 0x2242211401040001)])]),(61,.ds 0x7b59b49c9521436 [(50,.c 0 0x2240504000052000 0x200005018802840 0x2044001010850803)])]),(1,.ds 0xf [(22,.dc 0x7356b55cb417c0e)]),(0,.ds 0x7 [(18,.ds 0x94 [(43,.c 0 0x240005001842800 0x200094409002000 0x2040811400040011)])])]),(6,.ds 0x1b033 [(51,.c 0 0x40008110401812802 0x8001029042040 0x42000a51430051003),(46,.s 1 0x6810418000840 0x3009803041 0x4c13420013001 [(39,.c 0 0x2000408021010800 0x200200400428012040 0x202200809411803001),(18,.c 0 0x204012409802800 0x202202402001042000 0x202006811408001041)]),(61,.s 0 0x40200100420852802 0x20600ac08002040 0x4200602e038051002 [(40,.c 1 0x2003018003843 0x40000110028850040 0x107820053003),(36,.ds 0x49805 [(16,.dc 0x2106e)]),(0,.ds 0x5 [(38,.dc 0x134458ec)])]),(12,.ds 0x67 [(18,.s 1 0x6821808001043 0x370800040840 0x200947001041803 [(34,.dc 0x4cd2e454c3)]),(1,.ds 0xc [(38,.c 0 0x200c401010802 0x140428010042 0x6b58020001800),(24,.c 0 0x20610a009000800 0x200032c01010042 0x6859408011002)]),(0,.s 0 0x610e821000800 0x200214c29010040 0x206a5b400011001 [(66,.ds 0x216 [(49,.dc 0x8485e)])])]),(1,.s 0 0x602e029802002 0x200a10c20012042 0x206a5b418050800 [(44,.dc 0x17d5894b4d0c41680d)]),(0,.ds 0x6 [(40,.dc 0x73166508ee),(57,.ds 0x1cc [(29,.c 0 0x40200b00400800800 0x202208c08000040 0x40002849028800001)])])]),(61,.s 0 0x2208506000803810 0x4000c49c408002002 0x42204012c30451012 [(49,.s 1 0x2001008003803 0x40000434408800010 0x40000011c20c13013 [(18,.s 1 0x2401808841800 0x430c00040013 0x5400803813 [(66,.c 1 0x2020008003811 0x40000015008040000 0x25c00043011)])]),(41,.s 0 0x4101420c40802 0x204082408003012 0x2200023030453010 [(66,.c 0 0x4020410450800 0x40004081428002000 0x42200003030453810)]),(0,.ds 0x6 [(57,.s 1 0x89018003801 0x40004598408800000 0x4011c20c03001 [(18,.dc 0x217655745751c368bb2505b)]),(36,.ds 0x125 [(16,.dc 0x470861b465),(35,.ds 0x11c [(13,.c 0 0x40004011010c40800 0x2004088808000000 0x2000101810442811)])])]),(36,.ds 0x125 [(16,.dc 0x11e21865),(35,.ds 0x11c [(13,.c 0 0x40004011010c40802 0x2004088808000002 0x2200101810442810)])])]),(12,.ds 0x67 [(18,.s 0 0x1000e186801000800 0x10000654c09040010 0xea93408001013 [(41,.s 0 0x50000a20401000012 0x100062c2009040000 0x40006883408001812 [(44,.c 0 0x4901400040802 0x10004020409000002 0x10200823001041010),(57,.c 1 0x60c0008041800 0x40000821001040002 0x40200ac1400001802)]),(57,.ds 0x1cf5fcde [(66,.s 1 0x6841808041001 0x200010c00040800 0x10200a51401001001 [(43,.c 0 0x200010409000800 0x40200801801040000 0x40000891408001001)])]),(66,.ds 0x2178199c5fd6e4b4de [(49,.c 0 0x50000055801001800 0x10002004809040000 0x2a41408001811)])]),(1,.ds 0x5a80e [(57,.s 0 0x10004120c21400802 0x40c9408000002 0x10200a71821401000 [(49,.c 0 0x10002030821400002 0x10200a00c29400000 0x202a41400001802)])]),(0,.ds 0x6 [(57,.c 0 0x50000541821401800 0x10200a98c29400000 0x206a51400001801),(40,.dc 0x59942)])]),(13,.ds 0x6c [(22,.ds 0x19c5fd74599562cc5a03c07 [(40,.dc 0x5091c36cb71b45f03405),(66,.dc 0x21773006)]),(64,.ds 0x815cc4b00e [(39,.c 0 0x50000505810800800 0x1020084c808010000 0x200841010812813),(49,.c 1 0x2c20808010013 0x40000471800840800 0x200845000052813),(0,.c 0 0x40208116000812810 0x10208406808042000 0x50000851018010011)]),(1,.ds 0xc [(38,.c 0 0x200000344010802800 0x608c008042000 0x200006ad0018010012)]),(0,.ds 0x73006 [(40,.dc 0x59942)])]),(1,.ds 0xe [(45,.c 0 0x5030c40802 0xa02a808000002 0x20220f038450010),(57,.s 0 0x10004120c21400802 0x48c9418040002 0x10200871831c40000 [(49,.c 0 0x10002020821c00002 0x10200810c28400000 0x202851400040802)])]),(0,.ds 0x6 [(57,.ds 0x15b4ed1c36c05 [(46,.dc 0x5c8be)]),(40,.dc 0x59942)])]
private def c9a_6 : Cert := .ds 0x5a9342782a [(52,.s 1 0x9080008018c40308 0x1000b0000c310b 0x9080203010c13003 [(5,.s 1 0x90008018450200 0x1800209008801021 0x1880003010c53003 [(19,.c 1 0x1000b008001203 0x8080008018c80020 0x8080203010c11003)])]),(59,.s 1 0x8880000818c00208 0x800007000083120 0x8080207810c13008 [(33,.c 0 0x8080204010c10028 0x40800203000092102 0x48080003218c8230a),(49,.s 1 0x200000808230a 0x800201000801128 0x882001800c93002 [(38,.dc 0x1de63d6e4ccbb27c6f1980f)]),(1,.dc 0x4cc0f)]),(41,.ds 0x53cbf [(63,.s 1 0x40000208041308 0x230000c210a 0x240203200093002 [(5,.c 0 0x8080222000012020 0xc00030080d0000 0x80400212000c3202)]),(54,.s 1 0x200000010084c2302 0x2020010c40020 0x20202201010092122 [(37,.dc 0x20c4b897)]),(49,.c 1 0x2020008c41208 0x600000010004c212a 0x60200221000893202),(33,.s 0 0x280220010c50008 0x60200203000082102 0x400800032184d230a [(5,.dc 0x83dbc5b94b4b0b31b02a)])]),(49,.s 1 0x1002000808440209 0x200000058004c312a 0x21202201000013103 [(66,.dc 0x6f807),(23,.dc 0x2ec9f)]),(63,.s 0 0x9208207000082020 0x2c800e808052008 0x90c0001a000d120b [(8,.s 1 0x800f008003200 0x48008a000d0100 0x240207a00053000 [(0,.ds 0x6 [(38,.c 0 0x402040000d2100 0x808000c008002000 0x80c0200200051201)])])]),(60,.s 1 0x40008a08450308 0x1000208010801128 0x248206a10453020 [(1,.c 0 0x1208207010803020 0x24800e808452008 0x1040001a10c5120a),(36,.c 1 0x1000009018841308 0x208a00450128 0x21208001a10c13000)]),(23,.c 0 0x2c8206800052028 0x2020800e208082102 0x200c0001a008d030b),(0,.ds 0x7 [(54,.c 1 0x208018050201 0x200000090004c0120 0x20208207010412001)])]
private def c9a_7 : Cert := .ds 0x789675093419807 [(59,.s 1 0x81041801030a 0x107001082128 0xa0817c11492002 [(67,.ds 0x21d470b426c67 [(54,.c 0 0x80000816410490020 0x80800102008012000 0x840911410402200)]),(54,.c 1 0x800007009082200 0x800910010000122 0x20817411492102),(12,.dc 0x11521466)]),(34,.s 0 0x21000024411490023 0x2220800a40004110a 0x3208122018411201 [(67,.ds 0x21f73127 [(51,.c 0 0x80048001000001200 0x81000080c0028 0x401014104d1229),(54,.c 1 0x28418410201 0x401290000c0020 0x2400074104d0001)]),(54,.ds 0x1b7 [(51,.c 1 0x1000001018440301 0x20081000010c0120 0x3008001411410003),(57,.c 1 0x9018040303 0x10001280014c0100 0x200021411400003),(36,.c 1 0x1000028018450301 0x1090010c0120 0x21000021411410003)]),(36,.s 1 0x901804130b 0x30081280010c0108 0x2008021411411003 [(5,.dc 0x1e64fcb40ac0d)])]),(47,.s 0 0x12881068114d2008 0x2020880e009002102 0x2008082081045130b [(67,.c 1 0x200000828018001201 0x401088084d0028 0x248026800453209),(54,.c 1 0x1000028018450201 0x200009080000c0122 0x21208826011412103),(5,.ds 0x2a [(60,.c 1 0x800818441220 0x1008108801442000 0x880a011013022)])]),(54,.s 0 0x22481060010d2020 0x122803e019402000 0x3060031010450203 [(67,.dc 0x87d4d519272d897),(65,.ds 0x20c [(38,.dc 0x1654c8c2),(37,.c 0 0x21060032001082000 0x22000000018042020 0x20401020110c0221),(24,.dc 0x5952630887)]),(8,.c 1 0x9018440301 0x10201380000d0100 0x228037011412001)]),(19,.s 1 0x80028018410208 0xa0000129000081122 0xa00a800581041110a [(37,.c 1 0x2000020018001309 0xa0100800480128 0x820a0022810401003),(0,.ds 0x7006 [(55,.dc 0x825ef6f59f4dd262d48519844)])]),(5,.ds 0x6b42a [(41,.c 0 0x82080002011052020 0x20080023000403002 0xa2000101018051202),(60,.s 0 0x1008102001402020 0x200800a819052000 0x3000001810451202 [(65,.c 0 0x22000000811052020 0x2100000b008003000 0x3000103810051200)]),(61,.s 0 0x20a0010810450020 0xa800b800403003 0x2000103018053203 [(65,.ds 0x20b [(39,.c 0 0x200a0100810012020 0x22000008008002000 0x20a0001810011201)])])]),(61,.ds 0x1ed [(55,.s 0 0x2288036000411000 0x80009018450102 0x2208107010041303 [(65,.dc 0x20f4b0e625867)]),(22,.c 0 0x1020134808400200 0x20220800c800400108 0x202208103008003203)])]
private def c9a_8 : Cert := .s 0 0x10a2010c01c92020 0xe00a0001c08410102 0xe0002425001083322 [(47,.s 1 0x20008084c2328 0x20a00824801c41008 0xa0a02c00000093122 [(66,.ds 0x1bd [(60,.dc 0x2177358a314871b4661382b),(0,.dc 0x1cd6fd8f5f89b1bc660ac06)]),(60,.ds 0 [(54,.c 1 0x40c00008450300 0x1002404001800120 0x1042800000452002)]),(0,.s 1 0x2400808801201 0x40c008004d0128 0x240804001c53209 [(55,.dc 0x20c)])]),(59,.s 0 0xc00a2400801492120 0x8a0050c08410000 0x2015409883220 [(3,.s 1 0x244000800120a 0x40000055001c80008 0x20405401c11202 [(67,.dc 0x778b51b84f),(13,.dc 0x85dab5dd36498bb2d46e13c0f)]),(54,.s 1 0x800045009c00200 0x802050000082122 0x80022405001c12002 [(34,.c 1 0x40441008080300 0x80002404001800122 0x80042041400490002)]),(1,.c 1 0x2041008001202 0x20054001882020 0x80005c01493222),(61,.c 1 0x405008003300 0x40002410000880120 0xa2005c00493020)]),(54,.s 1 0xa0000441008040302 0x10024700018c2020 0xa0022001401492122 [(38,.s 1 0x20002000008002303 0x200400440018c0100 0x420404004d2003 [(60,.dc 0x1ef),(40,.dc 0x2097bd434d4c525087)]),(57,.ds 0x735ab [(0,.s 1 0x2041008440201 0x80020410400c40100 0x220051401802201 [(19,.c 1 0x2000408c00001 0x40441000080300 0x80060041400c00201)]),(22,.dc 0x865b62d86d11c0f)]),(0,.c 1 0x20002400009002301 0x200404510008c0120 0x620414014d2001)]),(57,.s 1 0x1000060008841209 0xc00024400010c2108 0x10a2020c01c83001 [(1,.dc 0x78dab52d43498bb1b80e),(40,.c 1 0x2441008841201 0x40080450800440108 0x280001801c03209),(36,.ds 0x126 [(41,.c 0 0xc2202000401082100 0x280001408442008 0x82082021001c41208)])]),(3,.s 1 0x2464008040208 0x10000510000c300b 0x20425400413203 [(24,.c 1 0x204100804120b 0x60000074401040008 0x60020411400011203),(23,.c 1 0x2041008840209 0x10204740000d0008 0x21020031400812203),(61,.ds 0 [(65,.c 1 0x2001008041209 0x10200340000d0008 0x21020031400013201),(66,.ds 0x213 [(60,.dc 0x1e763d262d06e1984a)])])]),(18,.s 1 0x441008043203 0x2022464001840020 0x2082001c01003023 [(8,.c 0 0x10a2030408802000 0x2080004c01042100 0x2002045809001201),(60,.c 1 0x1002441808041000 0x40000404801840220 0x61000041400003202),(40,.dc 0x18a50d3747c6d1382b)]),(42,.ds 0x15552805 [(38,.s 1 0x2040008002302 0x1000044001881001 0x1082000400c13103 [(40,.c 1 0x20002040008401201 0x60000014001c10102 0x40000050000013303)])]),(0,.c 1 0x20002401008801201 0x60000414001082120 0xa0005c01c13221),(61,.dc 0x1ee27c6f)]
private def c9a_9 : Cert := .s 1 0xc04c0808010208 0xc8020cd0410c00100 0x80e0816c11c12008 [(52,.c 1 0xc100800330a 0x80108d0411c80028 0x88080813410c13122),(33,.ds 0x879734389b0700e [(36,.s 0 0x80820411001092120 0x880a0480018c10008 0x8880001211c0220a [(66,.dc 0x2127bdbc2d02f),(61,.ds 0x7b9bc5d527438b4 [(13,.s 1 0x80208000328 0x8020091010c00008 0x8000401210c02122 [(16,.dc 0x86)])])]),(55,.ds 0x6f42f [(24,.c 0 0x8080896011000020 0x408804c2000010102 0x48000c10218010302),(38,.c 0 0x48080014010c90100 0x28808c0008410000 0xa800844210800202)]),(5,.ds 0x2f [(53,.s 1 0x28000c0208000200 0xc2001882022 0x2820002200492002 [(28,.c 1 0x200c0218000200 0x400000c0001080020 0x40000002208002202)])])]),(12,.s 1 0x800004c000800130a 0x80208d4401480028 0x880a0c12400411102 [(35,.dc 0x2174b926474b5),(66,.dc 0x85dad4b926454b5),(36,.c 0 0x828a0400401410100 0x80a0090408490028 0xa80001100108122a)]),(36,.s 0 0x880a0410c10c90122 0x80800480009012002 0x488e0001c11c02200 [(3,.c 1 0x81009482208 0xc8020490410c00008 0x8020011411892002),(61,.ds 0x1ef [(13,.ds 0x6c [(16,.c 1 0x40800001008002302 0x8800090000800020 0x48020481800012102)])])]),(1,.dc 0x13330c9b0ac0d),(19,.s 1 0x8000cc0418c00220 0x400c04c2000090108 0x80e0806c10c10028 [(67,.dc 0x875334b51f)]),(5,.ds 0x2f [(53,.dc 0x859ab)])]
private def c9a_10 : Cert := .s 0 0x2f8426801052008 0x820801a409002100 0x80c0010e0805120b [(67,.s 0 0x88010836400010020 0x8004004b0080d0008 0x80408516000c1229 [(35,.ds 0x869cc5552547c9e21c6c [(47,.c 1 0x8000800808040201 0x88000c3020 0x820080a000013001)]),(51,.ds 0x19b5fcde2682a [(13,.c 0 0x80040850000050028 0x80008000208000200 0x8040841208052209)]),(57,.ds 0x21a7306c [(41,.c 1 0x80000020208001200 0x408610000c0008 0x80240841600043008),(52,.dc 0x21f5553f495142681e)]),(13,.ds 0x5fc6e [(40,.c 0 0x80050006200010220 0x88000012008050008 0x8050051208002201)])]),(60,.s 1 0x8e08050308 0x50c4d000041108 0x248843e01013000 [(5,.s 1 0xb008043202 0x2040848001050020 0x2048c43800013002 [(33,.s 0 0x9008003001002020 0x200884a009052000 0xb000841200050202 [(46,.ds 0x5d0c2 [(37,.dc 0x12f)])]),(52,.dc 0x68915370972140d),(34,.dc 0x6d99f5d1544fd152140d)]),(61,.ds 0x1ee6d80f [(34,.dc 0x1ef73d9f4b926454851980d)]),(1,.ds 0xe [(35,.c 0 0x1200842001052000 0x820000a809002000 0x8000841800051202)])]),(47,.s 1 0x80800804130b 0x1842c8010c0128 0x218c26800011003 [(54,.c 0 0x2488060010d2120 0x20840e009002202 0x8040c20000050203),(33,.dc 0x6757352d3343cc527c861b42f),(13,.dc 0x2186d)]),(19,.s 0 0x8238426000080028 0x20800a608010003 0x804004160009122b [(35,.dc 0x7fdee5591f268841082a03405),(55,.s 0 0x8090407000090001 0x228806a000011020 0xa200041208001221 [(1,.dc 0x1ff7b9ce6fd5649c660b80c),(8,.c 1 0x8069008001201 0x2018028200090100 0x2210047200011001)]),(8,.ds 0x47 [(0,.c 0 0x2258006200090100 0x822800e408000000 0xa070041600011201),(61,.c 1 0x2048008208001200 0x3802f000080100 0x2240003600091100)]),(61,.ds 0x1ef [(1,.c 1 0x2208008208001220 0x7802f000080008 0x224000360009102a),(34,.c 1 0x802b008001201 0x801842c000080028 0x8200003400011029)])]),(5,.s 0 0x8038432401002020 0x204800aa09052000 0xa040011e00051223 [(55,.s 1 0x8423008001203 0x2018430200050020 0x2010003201051003 [(39,.dc 0x1755593c30c0d),(42,.c 0 0x98022001010020 0x8080052008050000 0x8018030208001203)]),(42,.ds 0x155 [(1,.ds 0x6d5a766d4b378c20a80c [(53,.dc 0x54d3f434c724c841bc2f)])])]),(36,.s 0 0x8238430409002000 0x2248008a01052108 0xa040011e08011203 [(55,.ds 0x1bf [(33,.s 1 0x2008420209000201 0x8431000040102 0x2200001201050103 [(39,.dc 0x5cd3c)]),(61,.dc 0x7fdee739bc6794737c84)])]),(61,.ds 0x1ee [(55,.dc 0x1ce6f19e24c84)]),(42,.ds 0x156 [(35,.c 0 0x8200012009010000 0x20000a800052102 0x8000058008003303)])]
private def c9a_11 : Cert := .ds 0x7897e4d0ba [(46,.s 0 0x1200802011c02028 0x224000a209052000 0x2040c00210c51228 [(34,.c 1 0x1000401018041200 0x4040a001840028 0x104000b410411008),(36,.dc 0x1cf6d574494c72e8962182f)]),(52,.s 1 0x100000b008801308 0x10808411450108 0x21000803410c53002 [(43,.c 1 0x88101800130a 0x2010080001850028 0x2210801410053102),(42,.ds 0x154 [(8,.c 0 0x210002411052100 0x120000a009c02000 0x1000040410c51300),(5,.c 1 0x1000a008003202 0x40019850020 0x2000004a410453002),(39,.dc 0x13f454e62fcb621867)]),(5,.dc 0x7bde168915370bb2d46e0ac0e)]),(42,.ds 0x55d16 [(5,.s 1 0x1008048018001200 0x8008e01c50020 0x1000042e10453002 [(65,.c 0 0x21000040411812020 0x2000000ac08042000 0x104004a218011200)]),(33,.c 0 0x1208046011852008 0x6020800e001402102 0x4000004821805030a)]),(34,.ds 0x115 [(5,.s 0 0x21000000411c10022 0x2200808a408001002 0x4304800b010411200 [(18,.c 0 0x3008002001840020 0x60008082409000002 0x62040001400041222)]),(3,.s 1 0x8041845020a 0x300808a000c01008 0x220800e411051002 [(36,.ds 0x67527 [(39,.c 0 0x61200000410c10000 0x22200008409000008 0x300000101141120a),(61,.dc 0x85a0d7a4e7)])]),(61,.c 0 0x21000000410c50102 0x2220808e408401000 0x42248007010051302)]),(5,.ds 0x2d [(16,.s 0 0x21008001001803020 0x60008888008012002 0x41040801a00011202 [(61,.c 0 0x22048000a00012020 0x21008088008803000 0x43040001a00811202)]),(35,.c 1 0x801818441202 0x3000008801c40020 0x200088b011003022),(61,.ds 0x1ed [(22,.c 0 0x200800a000003022 0x1000000208402002 0x4304800b200401200)])]),(61,.ds 0x1ed [(22,.c 0 0x324800e000003000 0x4020800780040210a 0x42040009208001302)])]
private def c9a_12 : Cert := .ds 0x55d15 [(23,.ds 0x495142f49f25c841342f07c05 [(51,.c 0 0x820400400000d012a 0x80008000408000002 0x2040041408850209),(37,.c 1 0x20000000408800301 0x200104600000c0128 0x800000424008c002b),(54,.s 0 0x2400454008d0020 0xa0200488408010102 0xa00404610000c0303 [(61,.dc 0x831ed27c972144e)]),(61,.dc 0x7bc9e)]),(5,.ds 0x2d [(16,.s 0 0x2018020401090020 0xe0000488408010002 0xe2058461000001202 [(0,.c 1 0x180c9008001201 0xe0000488009080020 0xe0000441400011201)]),(61,.c 1 0x802b008001203 0x400184284100c0020 0x20000083410441023),(19,.ds 0x9a [(41,.c 0 0x80000022010480022 0x2e0000082408000002 0x260040061410401200),(0,.ds 0x7 [(54,.dc 0x87e0f6d9775584e0a805)])]),(0,.ds 0x7 [(54,.c 0 0xa004848a001000000 0x20008480418440020 0x4004b410440221)])]),(3,.s 1 0x80ca008041208 0x10064411450009 0xa000848a410411003 [(66,.c 0 0x400000414104d0008 0x220808e409410000 0x2208067011041209),(36,.s 1 0x8900800120b 0x800104a8011050008 0xa0000401410451203 [(51,.c 0 0x8000409080000 0x82008000010450008 0x82000001418011203),(19,.dc 0x20f5cd4e49ce626c851280f)]),(19,.c 1 0xc0418400209 0x20184ec000081008 0x8200802a410411003)]),(61,.s 0 0x42218426000090100 0x20008a418450000 0x2018025410441203 [(65,.c 0 0x20050007400081000 0x22000008418050000 0x2040023010051201),(54,.c 1 0x8088418400201 0x84ad0000c0102 0x2000034104d0103)]),(0,.ds 0x26805 [(18,.c 0 0xc0258406001040100 0x220208086409000000 0x220050041400041201)]),(19,.ds 0x9a [(41,.c 0 0xc0000022010490102 0x2a0200082408010002 0x220240061410401200)])]
private def c9a_13 : Cert := .ds 0x157 [(23,.ds 0x6d50e2e807 [(52,.s 1 0x100480080c0228 0x20000008008802102 0x202000420000d212a [(0,.c 1 0x48008040309 0x100080008c2128 0x80090042000092001)]),(5,.s 0 0x800a000a008810020 0x800e80608000d0000 0x4004a2080c0203 [(65,.s 1 0x400680080c0200 0x2a000802021 0xe00428000d2001 [(33,.c 0 0xa00620008d0020 0x2008000a008012000 0x200000402000c2221)]),(13,.s 0 0x40042000852020 0x2802a808002000 0x68060a00050203 [(67,.dc 0x21c5553f4790e2106f)])]),(19,.ds 0x9e [(67,.c 0 0x80240042000090008 0x20802e808810000 0x48064a00880209)])]),(5,.ds 0x1ad2682a [(52,.c 0 0x800900020114d0020 0xa008000a008013002 0x20000040010443223),(41,.c 1 0xa0000020208401202 0x600114d0020 0xa0080042210053002),(33,.ds 0x43807 [(66,.c 0 0x400a0040010450020 0xa800a009492000 0x80422110c2221)]),(0,.ds 0x7 [(54,.c 1 0x20048018000201 0x400080094d0020 0x48042000452201)])]),(33,.ds 0x43807 [(66,.c 0 0x402880460110d2008 0x22802e009402000 0xa0060210450209),(19,.ds 0x9e [(67,.dc 0x87d535353f4d0de2684e06c05)])]),(19,.ds 0x9e [(67,.c 1 0x8068018001201 0x5802c800480008 0x80040042810411009),(0,.ds 0x7 [(54,.c 0 0x20248002000090100 0x2022800c018400000 0x60046010410201)])]),(0,.ds 0x7 [(54,.c 1 0x8018450301 0x6004c000040100 0x248042011412001)])]
private def c9a_14 : Cert := .s 0 0xe0238427001002102 0x24808a209003200 0xe00c0001a1045130a [(45,c9a_6),(44,c9a_7),(49,c9a_8),(59,c9a_9),(63,c9a_10),(40,.s 1 0xe00004c1008000302 0x804d0810c50028 0xe028800781145210a [(52,.s 1 0x90080018450208 0xa0000091008801122 0xa028000301145310a [(42,.ds 0x156 [(22,.c 1 0x4000800320b 0x10050000400128 0x210002000403003),(0,.c 1 0x40018841209 0x10050001042128 0x80090002011813001)]),(0,.s 1 0x10083008801201 0x80090018450128 0x20280003010c53009 [(24,.dc 0x824c5)])]),(12,.s 0 0xe0208416001000122 0x288086809450008 0xe008044180045130b [(61,.ds 0x1ef [(22,.c 0 0x40080410800400128 0x2288006808400000 0x220801700000122b),(55,.c 1 0x20008481008001203 0x60008494000040120 0x80007000051023)])]),(33,.s 0 0xe0208017001802122 0x2884c6011452008 0xe008000121845030a [(61,.ds 0x855ee5d527438db2184203406 [(65,.c 0 0x80017000842028 0x20000006208002200 0x2080001218050209),(23,.ds 0 [(8,.dc 0x494bd25805)])]),(0,.ds 0x1554950e36c05 [(46,.dc 0x6f90f398df2d8962181e),(66,.dc 0x8482e)])]),(0,.s 0 0xc0208416011802128 0x2c8086809452000 0xc0051810c50229 [(65,.c 1 0x2000040818050209 0xc0013800840028 0x20c0047011012001),(61,.ds 0x7bcb6 [(55,.c 1 0x8481018c00201 0x40008494000040120 0x80007010c50021)])])]),(60,c9a_11),(34,c9a_12),(42,c9a_13),(47,.ds 0x17e [(67,.s 0 0x80258006a00452000 0x20888e018802028 0x50820a10c51229 [(19,.ds 0x2dc9e [(16,.s 0 0x80010804000080028 0x80040088a08010000 0x40820a00811229 [(51,.dc 0x1b667d0d2e89f2102a)])])]),(23,.ds 0x6fd4d47cbd2689721c4d07c05 [(5,.s 1 0x8c20808010203 0x58420a008c0020 0xd08822000d2003 [(39,.c 0 0x20050400a00082222 0x20080408008802002 0xd0800a00810201)]),(33,.s 0 0x200826000850108 0x2020848a008092000 0x20008c002000c230b [(55,.c 1 0x8888008800201 0x84ac2000c0102 0x808022008d0103)])]),(5,.s 1 0x8420a08001203 0x8c208114d0020 0x80882210453203 [(52,.c 0 0x908020114d0020 0x2008008a008013000 0x20000800010443223),(65,.dc 0x1b75f93c47d0f3984a),(39,.c 0 0xc0000a01490220 0x40080408808412000 0x40040c00210003203)]),(19,.ds 0x9a [(41,.c 1 0x88001840130a 0x202000a0200480008 0x20280802210091102),(0,.ds 0x7 [(54,.dc 0x20f6d97d4d04e10805)])]),(0,.ds 0x7 [(54,.dc 0x82db65f53e4d0df2cc9610805)])]),(23,.s 0 0x2f8426800052008 0xa020808a208002102 0xa00c0001a0085030b [(5,.s 0 0xa000008a008080022 0xa2058420a00050002 0x205008b208850201 [(53,.c 0 0x22060002000812002 0x200000882080c2022 0x20400032000d0221),(55,.ds 0x1bc [(65,.c 0 0x220100002000d0020 0x2008000b008000000 0x2090023200850201),(1,.dc 0x7b9a66795b5393b4b0db2100f)]),(13,.c 0 0x22058400a00852020 0xa000848b008002002 0x82050023a00050203)]),(19,.ds 0x9f [(67,.dc 0x27887),(61,.ds 0x1ee [(55,.dc 0x739bc67884)])]),(61,.ds 0x1ee [(55,.c 1 0x8208050303 0x9042f000840100 0x20088083200810003)])]),(61,.ds 0x7b49e [(22,.s 0 0x42218426800082100 0x2c000b008402008 0x20d8025a0040120b [(53,.c 1 0xb00800320b 0x2200008200080128 0x2220003200403003),(5,.c 1 0x802b008003203 0x40018428200080020 0x80003a00403023)]),(55,.ds 0x6f0840b407 [(51,.c 0 0x40008001000080322 0x88000018050000 0x42080001210051203),(57,.c 0 0x402804010100c0100 0x22100a8008000000 0x2090021210041203)]),(5,.s 1 0x8421818001203 0x2058420a000d0020 0x2050083210053003 [(39,.c 0 0x70400a00010220 0x60020409808092002 0x62050001210083203),(53,.dc 0x6a8e23704e)]),(0,.ds 0x7 [(54,.c 0 0x22248402000092100 0x2022808c018042000 0x2060007010050201)])]),(19,.ds 0x9e [(67,.s 0 0x80208007000081020 0x2080ac018410001 0x80050023a10411201 [(3,.c 0 0x218006208080200 0x8020808b000001008 0x80000021218411201)]),(5,.s 1 0x20000081018401203 0x200384a0800480020 0xb8423810011003 [(33,.s 0 0x20028420010490020 0x6000848b008000000 0x40020023210410203 [(55,.ds 0x1be [(41,.dc 0x15c52d26374b421c0f)])]),(39,.c 0 0x60050400000080222 0x200a0408808410002 0x400f0001810411201)]),(0,.ds 0x7 [(54,.c 0 0x20248402000090100 0x2022808c018400000 0x60007010410201)])]),(5,.ds 0x2d [(35,.c 0 0xe0000002001002020 0x8a819452000 0xe0000001810451203),(55,.ds 0x1bc21007 [(51,.c 0 0x40008000001050020 0x88001018400000 0x40080001210451203),(24,.ds 0xc2 [(46,.dc 0x5dd0d398961944d0a805)])]),(16,.ds 0x20c49d0d31486 [(0,.dc 0x869b66992543cc71944d0bc05)]),(0,.ds 0x7 [(54,.c 0 0xa0068403001002000 0x20008088018442020 0x40003011440221)])]),(0,.ds 0x7 [(54,.c 1 0x20089018000201 0x80040488008450100 0x48007001452201)])]
private def c9a_15 : Cert := .s 0 0x4904262200d0102 0x2a8020a009010080 0xae00a012210c0183 [(51,.ds 0x67d6a5082a [(42,.s 0 0x880000010910a0 0x480040220050102 0x8408010228041182 [(4,.c 0 0x4800002210c0182 0x8088010008000000 0x84000502280c1113),(0,.c 0 0x4800002210d01a0 0x8088010008010000 0x84000502280c1121)]),(4,.s 0 0x8080210009000080 0x4880010200c0102 0xa4000112280c1113 [(47,.dc 0x5f50f)]),(12,.ds 0x67 [(24,.dc 0x7fd9b51cdf308650b80d)])]),(50,.s 1 0x84041008040500 0x22100242010015b0 0x2280441200051032 [(59,.c 1 0x2804040208001030 0x810045001080180 0x2000401200091132),(0,.s 1 0x2004000209040181 0x2104440000c1530 0x22800402010114b1 [(36,.dc 0x1ef4990f)]),(19,.c 1 0x2204400208001530 0x10465000080180 0x2200041200091432)]),(40,.s 1 0x440208041013 0x22004520000501a0 0x2200006221011093 [(10,.c 0 0x2090006201011480 0x8080452008050000 0xa000011228001403),(59,.dc 0x7b9dc699754dd273188519c0d),(52,.c 0 0x22900420010110b0 0x8080012008050100 0xa200051028001033),(36,.c 0 0x22800002010110b0 0x8080410008050100 0xa200011228001033)]),(10,.s 0 0x2090a62001011480 0x48040a028050002 0xa400e450200c1402 [(0,.ds 0x13227c05 [(33,.c 1 0x2000808208010481 0x4006490280c0000 0x24000472210d0081)]),(33,.ds 0x10f [(46,.dc 0x7f9ed4990d27c55)])]),(42,.s 1 0x800040208041013 0xc100640210c01a0 0x600002220091133 [(39,.c 0 0x2900440010110b0 0x80008228090102 0x8200040220081133)]),(4,.s 0 0x8090425021000082 0xc00408228040002 0xac80a01200041011 [(19,.ds 0x27c47 [(59,.s 1 0x800000208080012 0x810805000001180 0xe01200081112 [(61,.c 0 0x90405000080102 0x8880000008000000 0xa000001208001112)])]),(8,.ds 0x47 [(59,.dc 0x1ef6957f5bd34434c419c42)])]),(5,.ds 0x2e [(1,.c 0 0x8090023001010082 0x40000a2280d0022 0xac80a012200c1020),(12,.dc 0x699765a94f4fcc219c2a)]),(12,.dc 0x17630867)]
private def c9a_16 : Cert := .s 0 0x52014700021080083 0x204898028801002 0x12280a11011c41081 [(42,.s 0 0x50204010220081180 0x10004028029c00001 0x280060211c41081 [(58,.s 0 0x280020201c01080 0x80040018400041 0x40600040210001183 [(52,.dc 0x1a22f83a),(49,.dc 0x216759cf634671183d03805)]),(49,.s 1 0x82040008c40000 0x400000700000c11c1 0x10080020021c010c1 [(1,.c 0 0x10002020021480082 0x10080040028440040 0x2820500008c1002)]),(52,.s 0 0x290010001c00080 0x800000284c0142 0x2000500308c1103 [(64,.ds 0x206731bd51d3b2689519806 [(23,.ds 0xbf [(1,.dc 0x207739a72e80c),(8,.dc 0x815cf6f1a555cde2e843)])]),(50,.dc 0x73d9555ce62f4961180e),(39,.ds 0x13b [(6,.dc 0x73dbe55d3e3b0bd2680c)])]),(6,.c 0 0x40084050030840002 0x204008229080002 0x2800602110c1041),(1,.ds 0xc [(64,.c 0 0x10080030208800000 0x2800480000c0000 0x10200040218081002)])]),(49,.s 0 0x280a30000c01000 0x404804000284c0142 0x42602e100210c1183 [(64,.ds 0x819cc6f54249806 [(47,.c 1 0x10002020008041001 0x40200c000008c0100 0x10200820000801003)]),(36,.ds 0x127 [(46,.dc 0x5c8be)])]),(58,.s 0 0x40290701001c00000 0x22002a00190000c1 0x2480021210c01183 [(47,.c 0 0x40490420001400182 0x280180208400040 0x40600d00210801103)]),(6,.ds 0x33 [(41,.ds 0x1ef7396f5994a438c22e89e [(66,.c 1 0x2200800218001040 0x400000210290c0040 0x422042012200c1000)]),(39,.s 0 0x40200f01010001003 0x210200229080040 0x90809231881003 [(61,.c 0 0x42210500220080002 0x80008028000042 0x2280001210801041)]),(33,.ds 0x10e [(45,.dc 0x1cc6fd6c3b4de24c3603405)])]),(8,.s 0 0x12200230001081101 0x280289019c00000 0x12090121230c41001 [(50,.c 1 0x4001018041101 0x101202018c0100 0x90101210481001),(47,.s 0 0x290120201400000 0x800880284c0100 0x2009002308c1101 [(64,.dc 0x20673d7f5894d3789a24c43)])]),(41,.ds 0x14e [(45,.c 0 0x400802010204c0002 0x280000208400000 0x402000212308c1002),(33,.ds 0x10f2e89f [(47,.c 0 0x10200020221480080 0x50000880028440002 0x402808002108c0002)])]),(33,.ds 0x10e [(45,.c 0 0x40200208008080000 0x280201010c40000 0x80009238800003)])]
private def c9a_17 : Cert := .ds 0x5894f2682a [(58,.s 0 0x20880260010101a0 0x20080803010411043 0x2408925019001083 [(10,.c 0 0x480124008410000 0x2080002001410480 0x2400903019001083),(4,.c 0 0x480124009400080 0x20088001010401102 0x2400901018001113)]),(6,.s 0 0x280c02e001081022 0x84003018040042 0x2888129030051001 [(40,.c 0 0x88116001050020 0x8007039000042 0x2880101030051003),(47,.c 0 0x801060210d0020 0x88802a008010040 0x808928030041003)]),(40,.ds 0x51826 [(37,.ds 0x12c [(22,.c 0 0x80012000400122 0x800102008000402 0x2080100008401081),(12,.ds 0x67 [(24,.dc 0x1de5994737cc22586510c05)])]),(38,.ds 0x137 [(0,.c 0 0x10000114029000010 0x30080004021450500 0x2080100018451091),(12,.c 1 0x20000010008001412 0x20080100000050580 0x10080114021451012)]),(12,.ds 0x67 [(24,.c 0 0x220808011001000520 0x88100009050000 0x220880101000051413)])]),(4,.s 1 0x80c828008001013 0x8881290100c0000 0x10080805031441013 [(7,.ds 0x6f97f5994b4cc9419c3b03c07 [(51,.c 0 0x801010304c0000 0x88000008000080 0x8801030441093),(19,.c 0 0x80124000480090 0x20884008008400000 0x4909018081013)]),(61,.ds 0 [(65,.c 0 0x801050300c0000 0x20084008008000000 0x200402d038041011),(8,.c 0 0x8c100000080110 0xc00d038440000 0x2880125030441011)]),(8,.c 0 0x10000104029480110 0x1088802d031440000 0x84901018041011)]),(38,.s 0 0x20880900000491400 0x80008038450102 0x32800804031041582 [(50,.c 0 0x840040114d0002 0x20004100008000502 0x2880100018451081),(0,.c 0 0x100801040214d0000 0x3000000c029000580 0x2080808018451081)]),(47,.ds 0x17d3bc3e [(12,.ds 0x65 [(18,.c 0 0x80902000040122 0x20088002008001400 0x30008820001041583)])]),(12,.ds 0x67 [(24,.s 0 0x88100001050120 0x220808009009000400 0x220884103000051403 [(41,.c 0 0x84022009010000 0x80102000050420 0x20004101008001522)])])]
private def c9a_18 : Cert := .s 0 0x14e34021011022 0x80441038050042 0x208ea5b010041020 [(58,.s 0 0x2080a42011811021 0x98426008010040 0x42418e65010001003 [(49,.c 1 0x2002a20008001041 0x80065001800060 0x2080e41000011003),(33,.c 0 0x40480007001810022 0x88422208010040 0x42400a41218000043)]),(59,.s 0 0x84007011880022 0x40014402028010042 0x42890e41030811000 [(49,.s 0 0x42800e50020011002 0x80401028810042 0x2882a41001881020 [(38,.c 0 0x82004021810000 0x40000010028090042 0x42882a50000081002)]),(40,.s 0 0x80450030810022 0x407028001042 0x2880047211011000 [(52,.c 0 0x2810040021010002 0x80003028010042 0x2880053010801020),(66,.c 0 0x40080016001010020 0x80043038010040 0x42800051230001000)]),(33,.ds 0x10f [(46,.c 0 0x2880402201090000 0x84002028010060 0x2804801231800020),(66,.s 0 0x40880a42000090000 0x80007038010040 0x2800a45231000020 [(50,.c 0 0x2804004201080020 0x40004000008010040 0x42880041210010000)])])]),(19,.s 0 0x90405010890002 0x2000a40008011043 0x208ea4b010801001 [(41,.ds 0x8494b3742f [(33,.ds 0x4b10d [(50,.c 0 0x40004000200880022 0x2004020008010042 0x2080061210090020)])]),(66,.s 0 0x8e00e000090020 0x2080242018011041 0x4200ea49010001001 [(33,.ds 0x2127b57f4b9274342d [(38,.c 0 0x80004200080040 0x40084008008000000 0x42004a40210010041),(45,.c 0 0x40008203000080020 0x8800a018010000 0x40080001210090041)])]),(33,.ds 0x1745590f2f42a [(45,.dc 0x5b00f),(47,.c 0 0x80006208090060 0x8840a000010002 0xc00218800043)]),(5,.ds 0x2f [(0,.c 0 0x2090642000090020 0x8e00a008010040 0x200ea49010801021)])]),(66,.s 1 0x40006020028050040 0xa71010001061 0x40008847031051001 [(39,.c 0 0x40080005021010020 0x80008208010040 0x42000a41230001041),(61,.ds 0x1ef [(33,.ds 0x12643c87 [(28,.dc 0x845ee6fd2743806)]),(36,.c 0 0x40080011020050020 0x8e000008010040 0x4200e021030041001)]),(33,.ds 0x84d6f438970bc06 [(36,.dc 0x845bf5ac2b)])]),(23,.ds 0xba [(52,.c 0 0x2014210020050022 0x8400a028800042 0x209084b000850001),(33,.ds 0x43405 [(51,.c 0 0x88051000840020 0x2008a00008000040 0x2080a41220050003),(39,.dc 0x1ef6f97f5bd564ed260d42a),(37,.c 0 0x2080a52000840020 0x80422008000040 0x2000e60220040003)]),(0,.c 0 0x80415020840020 0xe40e028000040 0x208ea4b000050001)]),(33,.ds 0x43405 [(51,.c 0 0x88251011040020 0x2008800009000040 0x2080841230050003),(39,.dc 0x5f56d5553b438e50d82a),(37,.c 0 0x2080a42011040020 0x80432008000040 0x2000850238040043)]),(0,.ds 0x5 [(51,.c 0 0x80201021050020 0x8010028010040 0x2080851018041041),(39,.dc 0x17d5b53e)])]
private def c9a_19 : Cert := .ds 0x215754c227467 [(40,.s 0 0x42008016200001430 0x88086018450000 0x120800012114514b1 [(29,.ds 0x18f554ed [(59,.c 0 0x40080097020000000 0x8820c2008000080 0x20020052280010b0),(7,.s 0 0x800c7020000081 0x80082208001430 0x40000051220001431 [(51,.dc 0x8599b5554237c650fc2a09405),(49,.c 0 0x40000054020000430 0x82004028000000 0x820410000014b1)])]),(49,.s 0 0x50080011001410081 0x2880040000451430 0x120020410090014b1 [(38,.c 0 0x50002014009400080 0x10880004001450400 0x2082040008051091)]),(59,.c 0 0x10080055011400020 0x12800084209401080 0x42880043210011090),(42,.dc 0x5590d)]),(28,.ds 0x5fd5739c3a [(64,.ds 0x2064b12743825 [(39,.c 0 0x50080045010080000 0x1000080c008000420 0x80841210000431),(5,.dc 0x52c2a)]),(5,.ds 0x2f [(0,.s 1 0xc8c9018000001 0x20082880010800a0 0x2080a43010000081 [(33,.ds 0x10f [(45,.dc 0x16b)])]),(33,.ds 0x5713b4b10e [(50,.c 0 0x42004000201080020 0x804020008000080 0x28800612110000a0)])]),(4,.ds 0x1d657025 [(36,.s 0 0x40084201010080000 0x280c2a8001000081 0x2880021219000091 [(58,.c 0 0x40480080208000000 0x880a1010000080 0x2400201219000091)]),(33,.c 1 0x280ca48018000001 0x80802c201080090 0x2080ac0210080011)]),(33,.ds 0x15c4b10e [(39,.c 0 0x80004201080480 0x40080009008000000 0x42000a41210080401),(50,.s 0 0x42880000201080081 0x84040008000400 0x2804005219000081 [(41,.dc 0x1bd6515553cdb1583f)])])]),(47,.ds 0x17f0e827 [(64,.ds 0x2064b10e [(39,.dc 0x85a075f50f37c9a1942a09405),(49,.c 1 0x802020008001411 0x408008040000c0420 0x40080820000051011),(5,.dc 0x52c2a)]),(5,.s 0 0x404800002204d0020 0x8a08a009410080 0xc0a8022210c10a1 [(41,.c 0 0x82022209010080 0x404800820204d0000 0x404028002280c1020)]),(33,.s 0 0x808a6001410081 0x40c880820200c0400 0x404008002284d0011 [(39,.dc 0x17d4ed0e36cb42788415805)])]),(42,.ds 0x54d0f [(51,.c 0 0x404800000214d0020 0x10088000208410080 0x50400040228041091),(4,.ds 0xe827 [(64,.c 0 0x50002004208080000 0x1088004c000040000 0x82060208001011)]),(5,.c 0 0x4048400a000091020 0x882042208050080 0x104060282294010a1)]),(4,.s 1 0x280e028208001011 0x80822d0210c0080 0x20800852204c1011 [(64,.c 0 0x500800050000c0000 0x1080a02c008000000 0x82001208041011)]),(5,.dc 0x5a94b43c2a),(33,.ds 0x10f [(45,.s 0 0x880226000010400 0x4048000b0280d0000 0x40c002012204c0401 [(51,.c 0 0x404800002204d0000 0x88200008410000 0x4002012280c0001)])])]
private def c9a_20 : Cert := .ds 0x54d0f30867 [(51,.s 0 0x100080102010811a1 0x8000039450000 0x10080040230451091 [(23,.dc 0xba27c8511c0f),(1,.c 0 0x100800500314d0020 0x10008000029400080 0x80040218051092)]),(65,.s 0 0x20016026001000081 0x20000018008801030 0x86052010851031 [(29,.ds 0x20e6f12c438ed19805 [(49,.c 0 0x20140280000a0 0x20080044020000000 0x82060008801091)]),(19,.s 1 0x6060018801001 0x10044200080030 0x80022210811031 [(39,.c 0 0x20080044010090020 0x20010008208000080 0x90040210811091),(7,.dc 0x14b27c3b)]),(33,.ds 0x19743826 [(37,.c 0 0x80002209800020 0x20080052000040000 0x20000030218000081)])]),(19,.ds 0x9a [(41,.ds 0x53c2a [(4,.c 0 0x10084020010c00080 0x10006000208080102 0x82040210c81112),(23,.c 0 0x6022000880022 0x84042000010502 0x100820402080900a0),(33,.dc 0x819bd6512c438b5214420f80c)]),(5,.ds 0x2a [(23,.dc 0x18d4b10d37cbe0b805),(52,.dc 0x205694e70f40f)]),(4,.s 0 0x10016004200080180 0x10084008018c00000 0x82040210c01191 [(59,.ds 0x76dbe54d0d374be2d86711c3f [(49,.dc 0x1bf4d0de2fcb4194420f80d),(1,.dc 0x2073980c)]),(1,.c 0 0x10094004010c80000 0x10006048008000080 0x82008218c01092)]),(23,.c 0 0x10090006208090080 0x88604a000010502 0x10006008208800183)]),(23,.ds 0xba [(52,.ds 0x1a75082a [(4,.c 1 0x800040008840011 0x810058000040182 0x10004018020800113),(0,.c 0 0x100140100200005a0 0x10084048028050000 0x80052000850521)]),(5,.dc 0x53d424342a),(4,.s 0 0x10800034220840080 0x1000600c028000102 0x886048200040192 [(0,.c 0 0x10004014028800010 0x10084048020040100 0x82050208000091)]),(40,.ds 0x142 [(38,.s 1 0x802040208000403 0x800050000850580 0x10002004220050183 [(69,.c 0 0x10080004008800080 0x80050000040100 0x10000010228010183)])])]),(40,.s 0 0x10012004221400083 0x10000010029401520 0x82050210051523 [(4,.s 1 0x800040208041013 0x200802050010040180 0x210002004231401093 [(52,.c 0 0x80010008000190 0x10890040021440000 0x10010010039401013)]),(37,.s 0 0x100120000015a2 0x10000002229400003 0x10080050231441521 [(59,.c 0 0x100900022214000a0 0x80012018000102 0x10800050230401122)]),(59,.c 0 0x820102084101a0 0x10890044021410000 0x10012004239001082)]),(4,.c 1 0x6008208041113 0x9006c011040180 0x10080040230401013),(5,.c 0 0x100900202214100a0 0x88604a008450000 0x1000600a238001023)]
private def c9a_21 : Cert := .ds 0x2e89d [(46,.ds 0x5d54243c2a [(4,.ds 0x811be6518f4ed263b0db25825 [(47,.c 0 0x10002400228080080 0x10880008020040000 0x82800208800091),(59,.dc 0x172514dd2f89a)]),(47,.c 0 0x8200a0080900a0 0x880c02000850400 0x10802808228800481),(36,.c 1 0x12806008208040081 0x2008000190008c0420 0x212000401220090481)]),(52,.ds 0x1a75082a [(45,.ds 0x16e4b026 [(39,.dc 0x1a24fcbf268430bc05),(0,.dc 0x27c9710c05)]),(47,.s 0 0x900020200d0182 0x1008008a008010001 0x100008800208c0533 [(65,.dc 0x20f0b805),(59,.dc 0x76cdf)]),(4,.s 0 0x12014010020840080 0x30004089028080102 0x220900010000c0192 [(59,.dc 0x81def779a7498bd268420fc0c),(0,.ds 0x2066f0ef25c05 [(50,.c 1 0x20004000008800111 0x200100010000c0180 0x800010008c0011),(65,.dc 0x831ef6f9a7494ed2f89a0fc26)])]),(0,.c 0 0x20900120008500a0 0x2008008b008090500 0x320140010200c0581)]),(40,.ds 0x14243c2a [(4,.ds 0x57026 [(49,.ds 0x18f [(64,.dc 0x811be4d12637cbe24c4209405),(38,.dc 0x1ed635463bc9711c3d03c05)]),(38,.dc 0x815ed5190d3bc9711c3d03c05)]),(38,.s 1 0x12002004008000580 0x10220850502 0x12080084220050082 [(0,.c 0 0x10080014020850000 0x30000084028000500 0x2082080208050081)])]),(47,.s 1 0x20080a82a008000480 0x80802c220850122 0x30002082228050182 [(4,.ds 0x27c26 [(49,.dc 0x8318a5f94b368be0ec06),(0,.c 0 0x10000004228080180 0x3008808c020040000 0x80808208840091),(7,.c 0 0x800242200c0082 0x220888088008000000 0x2208088002208c0012)]),(0,.ds 0x826016f55c4b50e3709f21406 [(51,.c 0 0x100000002280901a0 0x88000020050000 0x10080800208840081)]),(19,.c 1 0x200002888208080502 0x8080ac0088000a0 0x88a022200090182)]),(4,.ds 0x27 [(64,.ds 0x2064ed0e [(49,.dc 0x8158f27c9311c2603c05)]),(7,.ds 0x15c43c3e [(50,.c 0 0x840050000c0002 0x20804000208000082 0x80021208840091)]),(33,.ds 0x10d [(36,.s 1 0x200c088208000011 0x80a90208c0102 0x20800012200c0113 [(45,.s 0 0x800210208c0100 0x888208008000000 0x2012280c0113 [(65,.dc 0x20b)])])])]),(5,.ds 0x2a [(41,.ds 0x14b [(65,.c 1 0x200060002280c0020 0x20080023000800080 0x802032208d0020),(33,.c 0 0x10084283000880020 0x120042a0008000080 0x2080023220850082)]),(33,.ds 0x10d [(36,.ds 0x127 [(45,.dc 0x831bf6716e4ecbf2689321405),(61,.c 0 0x800010208d0022 0x2008c088008010000 0x28040092280c0003)])])]),(33,.ds 0x10d [(36,.ds 0x127 [(45,.ds 0x16e [(39,.dc 0x20d4ecef1540f)]),(61,.c 0 0x800210208d0102 0x2088c088008010400 0x20040892280c0103)])])]
private def c9a_22 : Cert := .s 0 0x964ae008410000 0x32888200001410481 0x1200628b039040183 [(63,c9a_15),(57,c9a_16),(44,c9a_17),(6,c9a_18),(66,c9a_19),(58,.ds 0x75465 [(28,.s 0 0x204184a42010001a0 0x20088482008000010 0x2480a42210000131 [(10,.c 0 0x4904a6208000000 0x20802c2001000480 0x2400a01219000083),(1,.c 0 0x2090a660110000a0 0x488083000000002 0x2400a41218000032),(36,.dc 0x12739c25)]),(42,.s 0 0x900640014110b0 0x2008a002000410403 0x402042208001033 [(8,.ds 0x19f10c06 [(23,.dc 0x1a74b0ba)]),(23,.ds 0x18e5552c438de2e83e0b427 [(52,.c 1 0x42008010413 0x4100400008004a0 0x20400002000810033)])]),(23,.ds 0x5f95c4b10d36cbe21c560b826 [(51,.c 0 0x480001000800122 0x88000208000080 0x2400a01208010193),(65,.ds 0x5fd35438de2f4840e827 [(5,.ds 0x2d [(36,.ds 0x127 [(45,.dc 0x16a),(61,.dc 0x83dee494db2e82a)])])]),(49,.ds 0x63c84 [(45,.dc 0x1d6635262e8571182f09c05)]),(36,.ds 0 [(33,.ds 0x10f [(45,.c 0 0x400200208000022 0x80001000800502 0x480021208810011)])])]),(4,.dc 0x17f5cd5b438c20e827),(5,.s 0 0x2090a200014100a0 0x20088483000411003 0x2400a03208001023 [(49,.c 0 0x480200009410020 0x20080c21000411002 0x22402801008001083)]),(47,.c 0 0x4904a6001001182 0x2008a082208000400 0x402c00208411103),(33,.ds 0x10d [(36,.dc 0x7b5d657d2637cc51183d03805)])]),(42,c9a_20),(23,c9a_21),(40,.ds 0x14243c2a [(46,.ds 0x175 [(4,.s 0 0x10080011030440000 0x12002000229000081 0x2082401211441091 [(59,.ds 0x1df [(49,.c 1 0x2410008001010 0x80401001000080 0x10080011020401010)])]),(12,.dc 0x20577d733149319c570f805),(36,.c 0 0x80411030450020 0x10800400028010400 0x12082001219440081)]),(38,.s 1 0x20082000018050500 0x20000010200001513 0x10080004231451013 [(7,.s 1 0x90038001410 0x2084208000083 0x82010200411413 [(18,.c 0 0x82090008000080 0x20080084000040400 0x2004208041093)]),(43,.c 0 0x80084031050102 0x880090008000400 0x2000010238051113)]),(52,.ds 0x1a7 [(4,.c 0 0x90090009400090 0x20880081030440102 0x12000011038041113),(0,.c 0 0x20900020110500a0 0x20080092008011500 0x32000011030441521),(12,.s 0 0x120900100014101a0 0x80081028450002 0x32810001021041482 [(37,.c 1 0x20800010008001502 0x208100000214404a0 0x80012020441122)])]),(4,.s 1 0x2000a080208001013 0x20088091010440100 0x10080001231441013 [(7,.c 0 0x80091030440000 0x2088a080008400080 0x2001238041093)]),(12,.ds 0x67 [(24,.c 0 0x80010001050120 0x2080a080009000400 0x82083008051003)])]),(4,.s 0 0x12090684001480081 0x8880a9030440102 0x12000201239040193 [(65,.s 0 0x20014024221080080 0x84009038040000 0x22080a012100c1011 [(49,.dc 0x20c63d263b896)]),(50,.c 0 0x14004209080012 0x84401010440102 0x2880021218401091),(49,.s 0 0x10002404029080180 0x10880025021440000 0x2082a01008441091 [(1,.c 1 0x802820008001012 0x8002250210c0080 0x808050204c1012)]),(47,.c 0 0x904840314c0100 0x108880a8208400080 0x10000c00238041193),(12,.ds 0x66 [(24,.dc 0x177498c2)])]),(47,.ds 0x17d43cef27c97194470bc05 [(64,.ds 0x8192c [(49,.c 1 0x10802020008041001 0x8008040000c0520 0x10000c20000011503),(39,.dc 0x4ec57)]),(24,.ds 0xc2 [(46,.dc 0x1df5cc9315c2a)]),(7,.ds 0x3a [(46,.c 0 0x804022204d0020 0x88080a008011400 0x8028002304414a1)])]),(19,.ds 0x26865 [(41,.ds 0x53c2a [(45,.dc 0x22f83d6a52d2c438b327c57),(33,.c 0 0x120040222000000a2 0x20004083008080502 0x32080001210490520)]),(33,.ds 0x10f [(45,.ds 0x5b92c2dc2a [(39,.dc 0x1bf5b127434e710c05)]),(5,.c 0 0x80401010490022 0x2080c48a008010002 0x1208408b218400081)]),(5,.s 0 0x80401010490022 0x32808600000011083 0x1208628b018401081 [(52,.s 0 0x8408a008490020 0x20880001010411003 0x1201408b018001083 [(45,.c 0 0x90200000490020 0x2088000a008410000 0x1000b018081003)])])]),(5,.s 0 0x80201031450022 0x12088420200411081 0x1200608b238041083 [(65,.s 1 0x6029038040000 0x20002282010010a1 0x2080003230051081 [(52,.c 0 0x20902020110500a0 0x2008000b008011000 0x22004201030041021)]),(59,.ds 0x1db [(46,.c 0 0x6402029010020 0x880401030410000 0x12086003218401080),(52,.c 0 0x90003011410082 0x10004082028010022 0x12884201030401020)]),(52,.c 0 0x120142000210500a0 0x10084088038400000 0x2090003010451083)]),(33,.ds 0x10f [(45,.ds 0x5b93f4bd0d398df21406 [(36,.s 0 0x220880201000400400 0x80028018400001 0x220800021230050503 [(51,.dc 0x19f39806)])])]),(12,.ds 0x67 [(24,.dc 0x17549cc2)])]
private def c9a_23 : Cert := .s 0 0x82038624801010090 0x8028444c0800040c 0x8a400200608011134 [(57,.s 0 0x88200200409002084 0x240c61c00002008 0x844084120800110e [(53,.s 0 0x8220000008002004 0x2200000201002189 0xa440041209001085 [(1,.dc 0x1b754c0d)]),(52,.c 0 0x8041000100100018a 0x82200a40008001002 0xa600a4140000310d),(61,.c 0 0x2240420c00002008 0x600000608003102 0xa440001a0000110f),(0,.s 0 0x80640200a01002080 0x820000040900210c 0x8440841e08001005 [(46,.ds 0x172 [(7,.dc 0x17f49d14434db0f41e)])])]),(47,.s 0 0x80410006209010082 0x88008422800012007 0x840082020800252d [(54,.ds 0x869b5671764d0db214460940e [(5,.c 1 0x8000820008002005 0x80020090000a0 0x88008422001012087),(10,.c 1 0x8000820008002405 0x80000404009000080 0x8000426000012007)]),(4,.s 0 0x80400004209002180 0x800842480100200c 0x840080020800101f [(52,.c 0 0x80410000009000082 0x8000080000000111a 0x8400800008003015)]),(12,.ds 0x65 [(3,.dc 0x1fd67d775286706c05)])]),(37,.s 0 0x88000202409002086 0x3046280000240a 0x8430420e08001124 [(54,.s 0 0x8020422408002006 0x400042000002522 0xa4402404090000a4 [(67,.c 0 0x80440002000000020 0x80000042408000400 0x8440020408002005),(0,.c 0 0x20606020010001a0 0x420640008000400 0xa440002409002085)]),(61,.ds 0x1ef6a972 [(0,.ds 0x68807 [(35,.dc 0x7f5d64bd1c1b4671082a05405)])]),(0,.s 0 0x80430402201001120 0x80000242009000488 0x84002006080031a5 [(35,.dc 0x21a7fd6a5592d470c210c3a)])]),(54,.s 0 0x8028424401002085 0x428404008000120 0xa440240400012135 [(67,.c 0 0x80440045000010020 0x80008000408010410 0x8440061408002015),(10,.c 0 0x2060624401010082 0x400040408010402 0xa440201009002085),(1,.c 1 0x8028001008002004 0x20002640090000b0 0xa000241400012036),(36,.c 1 0x8008421008002005 0x20084200010001b0 0xa020201401012035)]),(13,.s 0 0x88030205000012081 0x80028620a08010010 0x8400001208002139 [(10,.c 0 0x80420600208010002 0x2010064800010482 0xa410025a08002081),(1,.ds 0x1ef6a96f55d36434dd0bc0c [(3,.s 1 0x438040208000008 0x2000264000010098 0x2400200208012012 [(36,.s 0 0x8030020000002082 0x2000200008012012 0xa420221000010018 [(51,.dc 0x19f),(33,.dc 0x10f)])]),(7,.c 0 0x438065800000080 0x8028000808002020 0x8400041200012032)]),(42,.c 0 0x804280448000001a8 0x38004a08010010 0x8410060200012039),(61,.c 0 0x438424800000128 0x8008001808002000 0xa400001200012139)]),(36,.ds 0x4940d [(5,.c 0 0x80420600600011022 0x2018020c09010082 0xa418021a010010a5),(33,.s 0 0x8802860100100008c 0x2028420008010011 0xa40002120001011f [(10,.c 0 0x80420420208010002 0x82000200001010482 0xa400201209000085)]),(0,.ds 0x6 [(67,.ds 0x21a [(52,.dc 0x871fd75926454841982705405)])])]),(1,.ds 0xd [(5,.c 0 0x420200200011022 0x2018060801010082 0xa418020e090010a4)]),(0,.ds 0x6 [(67,.ds 0x21a [(52,.dc 0x871fd75915210660b82705405)])])]
private def c9a_24 : Cert := .ds 0x594660981d [(2,.s 0 0x80420126000010022 0x82200802008011452 0x2600901010401435 [(51,.ds 0x87d9c5892631c85198460a80e [(47,.ds 0x6dcc4 [(67,.dc 0x871d76d99b5f8df0d826)]),(54,.ds 0x1b7 [(67,.dc 0x21c75db666d2537c840d826)])]),(8,.s 0 0x460005000401100 0x2020006009400011 0x2640103001011015 [(28,.c 0 0x2260826001000010 0x600102009000100 0x2440901018000015),(41,.c 0 0x2240822001011010 0x600102008010100 0x2440901008401014),(47,.c 0 0x240806001011010 0x600102008010100 0x440900008401015)]),(24,.s 1 0x200000803018000047 0x200124009000470 0x220103000010437 [(12,.c 0 0x420124009010000 0x220800000011470 0x600903008001037)]),(54,.s 1 0x20801018400045 0x200124008000470 0x80200103000410437 [(61,.s 1 0x1018000447 0x2200102000010470 0x2220007010410017 [(41,.c 0 0x2200102000010432 0x440003008010042 0x2640021010400434)])])]),(22,.s 0 0x822008004000025b2 0x2802440040300a 0x2628924008001430 [(37,.ds 0x87def6a94a4b1161183f [(54,.ds 0x21a6dd4b [(0,.c 1 0x900008002401 0x820000020080001a0 0x82020102400402081)]),(0,.dc 0x86807)]),(36,.ds 0x1ef6d5ac5992536cb41b81d [(1,.ds 0xd [(3,.c 0 0x420021400003002 0x20220800040040208a 0x202608101008001090),(54,.c 1 0x208100008002430 0x408021000000482 0x620101400402032)]),(0,.ds 0x7 [(51,.ds 0x759b7670b51b02707805 [(34,.dc 0x117)])])]),(54,.s 0 0x2201244004024b0 0x420000408400102 0x2640900000002532 [(51,.c 1 0x800408400013 0x804001000004001a0 0x408900400002033),(67,.c 0 0x80440024000000000 0x80200100008002430 0x640900400402431),(0,.c 1 0x900008002411 0x22000040080001a0 0x2220104400402091)]),(0,.c 0 0x80428104008000180 0x228004400402428 0x2600900408003431)]),(34,.ds 0x7392e49d14308840b40c [(10,.s 0 0x80000024411010083 0x80040003000001400 0x440103418011003 [(61,.c 0 0x2040026400010000 0x400100408000400 0x2440103018011003)]),(51,.ds 0x19e [(4,.s 0 0x8040000140100010a 0x2008000410001083 0x2400101018001199 [(54,.c 0 0x82040000401000190 0x408100408000000 0x2440101019000013)]),(54,.c 1 0x20080000090000c1 0x80000101018000160 0x82000001411010183),(0,.c 0 0x804001004000101a8 0x2008000409010040 0x2408101011001029)]),(54,.ds 0x1b6 [(57,.dc 0x7b5d673162535263143d03c05),(0,.s 0 0x440107001000020 0x820000060190000c0 0x82440001410010091 [(8,.dc 0x1ed45c47)])]),(0,.dc 0x73006)]),(1,.ds 0xf [(7,.ds 0x739af67d66494841b8670e80c [(28,.c 1 0x228100008000430 0x825018000088 0x20090301000243a),(47,.dc 0x759cf5f4851b0570941e)]),(36,.ds 0x127 [(16,.dc 0x1ef6dd66494650780d),(54,.c 1 0x100018000470 0x420021008000042 0x608101001002432)]),(54,.c 1 0x2220800019000470 0x8124008002040 0x2208026001012432)]),(36,.s 0 0x820201200100110a1 0x280228000009012440 0x202608021011003589 [(4,.c 0 0x80468001001002000 0x8100009002118 0x2440121018001091),(54,.ds 0x1b5 [(8,.c 0 0x668021001002000 0x208100009002100 0x2440101018010001)])]),(54,.c 1 0x2020820018010051 0x800001000080005e0 0x2208126001012431),(0,.ds 0xb406 [(10,.dc 0x8697f4d0e62186715c3e)])]
private def c9a_25 : Cert := .s 0 0x2238e66001002428 0x802080820190121c0 0x82440a402100115a8 [(65,.s 0 0x20030024c01812030 0x22000240410003089 0x2430320a18011091 [(47,.s 0 0x450106a01802020 0x26019012085 0x20450820a10011085 [(49,.c 1 0x202080801008d 0x40804801801038 0x20040820000013095),(3,.c 0 0x20410124209002080 0x20000800010803008 0x400902218811011),(4,.c 0 0x20050824001003090 0x20400100a08002000 0x440900218801015)]),(37,.s 0 0x30022c0180008c 0x22020240c10001001 0x240034221880100d [(54,.c 0 0x22060202401002080 0x20400140408002020 0x24401620118000a5),(13,.ds 0x7b9aa5b92c2fc6c0f82f07c06 [(35,.c 0 0x400102008802020 0x20000002800002080 0x2400240818000081),(42,.c 0 0x20430020200002020 0x20000042008002088 0x4000022188000a1)]),(5,.dc 0xbc06)]),(49,.s 0 0x20440005401802028 0x22000260c00003011 0x244224100800109d [(53,.ds 0x82dac2106f [(61,.c 1 0x2002000008001019 0x2000000100080202c 0x22020001000013015)]),(16,.ds 0x87 [(12,.ds 0x66 [(3,.dc 0x5281b)])])]),(54,.s 1 0x20000140008002030 0x20000025011800085 0x203414100120b5 [(61,.c 0 0x22060024400012010 0x20400100408002020 0x2440101010810035)]),(2,.c 0 0x430124a09010000 0x22020240800011030 0x2400341218801035),(36,.ds 0x127 [(45,.dc 0x5a8bf),(61,.c 0 0x20430120400002028 0x22000000e08012010 0x2400101a10811039)])]),(66,.ds 0x8552505c07 [(34,.s 1 0x220a080008001470 0xe50190000c8 0x2200041410411438 [(37,.dc 0x4b8520bc06),(0,.ds 0x7 [(3,.dc 0x735562dc06)])]),(35,.c 1 0x2083018002045 0x2200ac00090014f0 0x2200843800413435),(4,.s 0 0x428024209000080 0x4002808500040200c 0x42400a41208003015 [(49,.dc 0x2166a98f4c92637cc41b03f),(28,.s 1 0x20208a0018000011 0x2c100900008c 0x200806500000201d [(33,.ds 0x10e [(41,.ds 0x14b [(45,.dc 0x16d)])])])]),(22,.s 1 0x2002a40008401428 0x2002500040008d 0x2208a430000034a5 [(33,.ds 0x10f [(36,.ds 0x739ad5b50e1bc3b [(51,.dc 0x16b)]),(2,.c 0 0x40428004208000000 0x2228a64000400420 0x2600a42208000425)])]),(49,.ds 0x18f [(12,.s 0 0x2222400101008c 0x40420201008010040 0x4260284100000142c [(0,.ds 0x6 [(3,.c 1 0x2841008001049 0x40400044001000088 0x40420a01000011041)])]),(16,.dc 0x1ac308841bc3a)]),(33,.ds 0x10f [(2,.s 1 0x208c1018000045 0x20000a4209000460 0x2200043201010425 [(51,.c 0 0x40408000201000020 0x2008a00019010040 0x2400a41210010025),(45,.dc 0x5b52e)]),(28,.ds 0xe6 [(10,.ds 0x15c06 [(7,.c 0 0x4200a6208002000 0x400008c2000002400 0x40400801218000081)])])]),(12,.ds 0x66 [(3,.c 0 0x40608047001000008 0x228a86009010040 0x2420a61000011089)])]),(63,c9a_23),(35,.s 0 0x82200a420010114b2 0x2182008012047 0x26029c0800803435 [(8,.s 0 0x200102811c12000 0x2200ac2009002011 0x2400a41810411111 [(49,.c 0 0x400001801c01100 0x2200a40809410010 0x2602a41000813015),(2,.s 0 0x600003001801100 0x2200a42801410011 0x2400bc1008811015 [(28,.ds 0xe7 [(4,.dc 0x5995b55525470e536c05)])])]),(22,.s 0 0x80202302008002084 0x2200842800402430 0x2402941008001436 [(0,.s 0 0x804003408004000a0 0x2200800808401410 0x2600943000003435 [(49,.dc 0x18d4982f)])]),(28,.c 0 0x80400382009002080 0x22008c2800002470 0x2600941018000437),(36,.ds 0x5995b4951c1940f [(61,.dc 0x162)])]),(44,c9a_24),(49,.s 0 0x220464400413430 0x400001408410148 0x826020410010035b8 [(45,.s 1 0x202200008001570 0x25000802547 0x200201000413037 [(3,.c 0 0x600225000810008 0x202200008410040 0x40200100800301b)]),(47,.s 0 0x80002424001810087 0x8040040000801016a 0x6028000000015bd [(22,.ds 0x869cc5c94b4d0de2cc6c03405 [(10,.c 1 0x2020008400405 0x80000800000001482 0xc24000403007),(54,.c 1 0x2020008402007 0x802008200004001b0 0x200c04000002037)]),(13,.c 1 0x2000008002559 0x2008240008005a8 0x80200c00000812073),(54,.c 1 0x2000008000547 0x2008240018005f0 0x80200c00000810037)]),(1,.ds 0x1b72e80c [(2,.dc 0x1ee55cdd318b319c15),(22,.c 0 0x460025400400088 0x22000408402002 0x264204100000343a)]),(2,.c 1 0x2001008400545 0x2200064001801570 0x82220441000411035),(23,.s 0 0x80460465000010088 0x80220400408810450 0x642041400802538 [(61,.s 1 0x402001008000548 0x20424000810470 0x620421400012118 [(0,.c 1 0x2000408002559 0x440005000800528 0x460401400012051)]),(0,.ds 0xbc05 [(8,.dc 0x1cc6a98f454ba11c25)])]),(0,.ds 0x5 [(67,.ds 0x869b7 [(38,.c 1 0x2040008003459 0x80000044000000408 0x80000000400413051)]),(54,.c 1 0x2401008002141 0x22004440010005b0 0x2220041400412471)]),(54,.ds 0x1b7 [(8,.dc 0x1ee6b0c21b445)])]),(22,.ds 0x45cb705c07 [(8,.ds 0x1b611426 [(36,.ds 0x125 [(33,.dc 0x16a53d0e)])]),(67,.s 0 0x80208006608002010 0x208866000402428 0x440841608001438 [(52,.s 0 0x80210842000001430 0x8000000240040200d 0x600840408003435 [(36,.c 0 0x80410001000000008 0x80200000008003430 0x60000140040343d)]),(2,.ds 0x759cf6d94d36cb51982705405 [(36,.dc 0x1cc4990f)]),(0,.c 0 0x80648047000002008 0x208806008003430 0x440841600401439)]),(7,.s 0 0x218827000402081 0x208042608002418 0x400c01608401013 [(53,.c 0 0x460041000400088 0x220000208400420 0x64004320000343b),(5,.ds 0x66d735554b0b40c [(54,.c 0 0x448441000002020 0x8422008402080 0x440843408000083)]),(54,.c 1 0x8403008002003 0x208c64000000490 0x200843400402413)]),(4,.s 0 0x430424608002002 0x4140040200f 0x2440a01208401015 [(51,.ds 0x66d55 [(3,.dc 0x7c05)])]),(36,.ds 0x125 [(33,.c 0 0x628420208000000 0x2208200000400428 0x240020120800242f),(1,.c 1 0x20000800100840040c 0x2230220008001020 0x220020140040302e)]),(1,.ds 0xd [(54,.c 1 0x28022008400004 0x2200a64000400420 0x2200a42408002406)])]),(23,.ds 0x7bdce5bd25458be114260740c [(51,.ds 0x5a90f0a806 [(2,.s 0 0x80400200208810020 0x82048a40000010010 0x2440841208000017 [(8,.c 0 0x2048a00000810010 0x408000208000100 0x2440a41208010015),(6,.ds 0x8699c5a8db2f4870cc0e [(5,.ds 0 [(67,.dc 0x21f)])])]),(42,.dc 0x759b6454ba1b4470941e03405),(1,.c 0 0x44000140080202a 0x80006080020c2 0x2440a012080100d8),(54,.dc 0x5bc42)]),(42,.ds 0x15543c47 [(2,.s 0 0x80470026200810002 0x80200042000010572 0x650040208000034 [(0,.ds 0x6895536cbf15c05 [(8,.dc 0x75dcc698df2e826)])]),(0,.ds 0x7 [(8,.c 0 0x650006200002100 0x220006408802000 0x470040600810011),(67,.c 1 0x40408002459 0x450044200800428 0x80450002600012051)])]),(2,.s 0 0x80430424200010122 0x82200a80008010452 0x2600a03200800535 [(54,.ds 0x6d82f [(8,.dc 0x1ee75dcc5f96e4b0ba11c26)])]),(54,.ds 0 [(8,.c 0 0x260027400802000 0x600080408002100 0x2440a03000010111),(0,.dc 0x21a4d007)]),(33,.ds 0x10f [(45,.c 0 0x600204208810020 0x20020300001050a 0x400023208002053),(0,.dc 0x21a4d007)]),(0,.ds 0x7 [(67,.dc 0x21c2106f)])]),(34,.ds 0x12545c0f [(4,.s 0 0x80448445000001180 0x8484418000003 0x2450061411001013 [(3,.c 0 0x4184e5001000088 0x82008480018001000 0x8240004141000101b)]),(67,.s 1 0x280008083008001440 0x100e4018000068 0x80200043410011028 [(0,.s 0 0x80648007000001000 0x2080c6008000468 0x440041410011429 [(52,.dc 0x871cf6895549517210650b81e)])]),(7,.ds 0xe807 [(46,.dc 0x759b63948415c3d0bc05)]),(0,.ds 0x7 [(8,.dc 0x6d845)])]),(4,.ds 0x12709806 [(1,.ds 0x1b605c0d [(3,.ds 0x1f [(7,.dc 0x1ae55c3a)])]),(2,.s 0 0x80430624201001100 0x82040a80009000010 0x2440841210001115 [(51,.dc 0x21a6716a)]),(3,.c 0 0x438424209002000 0x800080c1011003088 0x82400a01218001091)]),(1,.ds 0x5c0d [(54,.s 1 0x288a4018002044 0x22002c00090004e0 0x2208066000012426 [(36,.ds 0x16f52d26 [(51,.dc 0x668e7)])]),(36,.ds 0x125 [(33,.ds 0x16a53d0e [(3,.dc 0x5bd4a0f81f)])])]),(36,.ds 0x125 [(2,.s 0 0x282238620001010400 0x80440680208011040 0x202648001211001405 [(8,.c 0 0x2278200201000000 0x608081008001100 0x2450021211011105),(5,.c 0 0x80460600200011020 0x820386a0009010040 0x2458021211001005)]),(33,.c 0 0x80628600201002120 0x208081009002448 0x24000212100105a9),(0,.s 0 0x238400001002528 0x648081009003040 0x24402010100115a9 [(67,.ds 0x21a [(52,.dc 0x871d673d252106f19457)])])]),(2,.ds 0x5c07 [(67,.c 0 0x80658006200000000 0x2088c6008001460 0x450860210011425),(8,.dc 0x6d845)]),(0,.ds 0x7 [(8,.dc 0x6d845),(67,.ds 0x86934 [(52,.dc 0x871d673d7d554e52106f15c05)])])]
private def c9a_26 : Cert := .s 0 0x2218e448010014a0 0x100840e800050118 0xb200a42408011434 [(50,.s 1 0x2054000a08050588 0x1000045001001528 0x3050441a00053082 [(57,.ds 0x1cd5ccc5 [(2,.s 1 0x4041008040006 0x2050440a00040100 0x2250001a01000006 [(12,.dc 0x73da35d157474c319c44)]),(1,.dc 0x1e1739b768d1c30c941983b)]),(4,.ds 0x1a3318940ec26 [(2,.c 0 0x2054404a01000012 0x1004041000041102 0xb040041a09001014)]),(2,.s 1 0x8004001008000504 0x2050004a01040520 0xa050401a00050006 [(42,.c 0 0x1004044001001022 0x54000a00050502 0x9050040a08051004),(12,.dc 0x1f968d1d258670bc0e)])]),(29,.ds 0x1273b026 [(51,.ds 0x19b1080c [(3,.s 0 0x1000000628000012 0x2008200020001082 0xa000a01608001098 [(42,.dc 0x1fe7959f54d0d1943a0941b)]),(33,.ds 0x10f [(36,.ds 0x5a9261183e0a827 [(61,.dc 0x1ff7b5e26710d3b8db)])]),(54,.ds 0x1b6 [(5,.dc 0x1e26dc3f)])]),(33,.s 0 0x9000405020000006 0x2200e4802000053a 0xa200a452080004b4 [(37,.ds 0x17354d2c3b4de1141f [(7,.dc 0x5f9773bcdd14c2e06c0f)])]),(54,.ds 0x1b64c80c [(5,.c 0 0x9000c00420000022 0x2040648028000002 0xa040a434000000a4),(57,.dc 0x7fdcd36c42),(10,.ds 0x53 [(39,.s 0 0x9000404428000004 0xc45020000402 0xa040809408000086 [(45,.dc 0x16f)])])]),(1,.ds 0x4c80c [(35,.dc 0x7fd6a4b52536c0d)])]),(33,.ds 0x43c6c [(37,.dc 0x5cd2c0780c),(36,.s 0 0x9008401000002180 0x2008608008052008 0xb200201201050438 [(2,.c 0 0x3200600201010430 0x8609000050102 0xa200001209040536),(1,.ds 0xc [(51,.dc 0x16a308850bc0d)])]),(1,.ds 0x4c80c [(51,.dc 0x19b2581e)])]),(13,.s 1 0x1840c808040108 0x2200a480000405b8 0x2218c46800002432 [(16,.ds 0x1b65d56f4cc86 [(51,.c 0 0x2040a4000001212a 0x8000008002082 0xb048a41000010088),(36,.dc 0x1ee5ad270f82b)]),(36,.ds 0x1b668d755bd26 [(51,.dc 0x7b9b76716e49c9710c2e0981f),(35,.c 0 0x1000001000042182 0x8000008808002002 0xa2002018000405b0)]),(54,.ds 0x1b65cd6e4cc3e [(51,.dc 0x7b9b76717e5589710c3b0b826)])]),(54,.s 0 0x9008605001000020 0x840e008000584 0xb04084b008050084 [(57,.c 0 0x1040c41000000002 0x2200608001040182 0xa240a41409000084),(4,.ds 0x13b45cdb25c3a0940f [(8,.c 0 0x3048a44001000010 0x800c409040100 0xa040a41400040114)]),(34,.s 1 0x9008401000040500 0x40e0090401a0 0x900000b408010082 [(42,.dc 0x7e5e16dd574f12e3783e)]),(1,.dc 0x66d6d4c80c)]),(36,.ds 0x49c26 [(16,.ds 0x84 [(51,.dc 0x66cc619c420780c),(1,.dc 0x789a74951f450db31c3f0740c)]),(1,.s 0 0x3200200400001432 0x18008c09000082 0xa2182018010014bc [(18,.c 1 0x800180804000c 0x22182008010014b0 0x220020140004143e)])]),(1,.c 0 0x3200a42000011432 0x1800e80105008a 0xa218a44c090014b4)]
private def c9a_27 : Cert := .s 1 0x4a08408040538 0x1010009011841188 0x31000a81410c01430 [(6,.s 0 0x14a00421002022 0x4003805204e 0x1004a4341085102c [(61,.s 0 0x1210003010811000 0x200002408012046 0x300000941084302e [(29,.dc 0x73d2e3b00c),(50,.c 0 0x1204000000803022 0x2014000008010042 0x221000101005302c)]),(57,.ds 0x73d9455917394961bc1e [(39,.c 0 0x1010001021003042 0xa4803800200a 0x1200a4141080104c)]),(39,.s 0 0x10200421012022 0x1000041418011042 0x101004903180300c [(47,.dc 0x789a75f8ec398c72f86f1982e)])]),(29,.c 1 0x1008b02880000c 0x2200ac80080015b0 0x22200a4340080143e),(16,.s 1 0x1004009008801108 0x2010a480010005a8 0x3000a41400811422 [(43,.c 0 0x1000801400803102 0x2000080409002428 0x20108010010115ae),(13,.c 0 0x13004a40000800428 0x10014208008010080 0x220108410000125aa),(2,.s 0 0x13004200001800022 0x20004809008001502 0x32010a01001011524 [(42,.c 1 0x10040008010404 0x4048001801522 0x30014008000011106)])]),(37,.ds 0x785544b5172dc6d1984605c0d [(45,.c 0 0x20010200000003422 0x21000000010c4210a 0x1000202018c01424),(61,.c 0 0x23000000410803022 0x2001000040044250a 0x2010002018441024),(64,.s 1 0x1004040804000c 0x1000840000841528 0x802408003526 [(28,.dc 0x39c54)]),(65,.c 0 0x21000800410803020 0x20010040401042008 0x108020198010a4)]),(13,.c 0 0x21010001010c02082 0x3000408800804210a 0x13204ac1018c00430),(42,.ds 0x785ce551172f8971985405c0f [(8,.c 0 0x1210040001001010 0x10204008008040100 0x11004040418c01014),(39,.c 0 0x21200040400001432 0x30010008409000082 0x10210040011c014bc)]),(2,.s 0 0x13204200001800430 0x10004a89018001102 0x2210801011441536 [(65,.dc 0x835ef799a2494c22f8971982f)]),(1,.c 0 0x1004001410c4000a 0x10014088409000082 0x12210a010114414b8)]
private def c9a_28 : Cert := .s 0 0x4020ca06401002080 0x20808e838452008 0x41004800e30451058 [(64,.s 0 0x1000a00e800002024 0x50000804c08050000 0x4100a84b410053004 [(57,.s 1 0x4000200840804200c 0x1000849010041008 0x50000841c10003004 [(33,.c 0 0x11200000208000000 0x200849010040008 0x50000841218042004)]),(10,.s 0 0x11000804c10050000 0x50000047800002404 0x4000280b418052004 [(33,.c 0 0x11000004200000400 0x1000084c018050000 0x40000843210052404),(12,.dc 0x4b52645c9721c66)]),(4,.s 0 0x50000845810040008 0x1000a00c808002004 0x100a84921004301c [(34,.dc 0x1e64ed15374931981b)]),(33,.c 0 0x11008006200000020 0x884e018050008 0x5000084121005202c),(3,.c 1 0x2849018041008 0x41000008400050008 0x40008847410013000)]),(49,.s 0 0x40000004c21412084 0x2200a40828411470 0x43202a40400003434 [(3,.s 1 0x40002041028042008 0x2200a44001041098 0x42200a01420413010 [(6,.c 1 0x1002041008001048 0x40000a40400050008 0x1000a05421053040)]),(18,.c 1 0x40002001808040044 0x2200a448010014f0 0x42200a41400043434),(36,.ds 0x126 [(34,.dc 0x450ee)])]),(61,.s 0 0x320c002200001430 0xc08a838450008 0x42200000e3045343c [(38,.s 0 0x41000004420402004 0x8c228401450 0x4200000061005345c [(50,.c 0 0x3000004200003410 0x40004004008002040 0x4200400021045141c)]),(6,.ds 0x33 [(39,.dc 0x13d49d1c45084),(36,.ds 0x125 [(34,.c 0 0x1200000430050028 0x40200001408010040 0x42008001030041028)])]),(36,.ds 0x125 [(34,.c 0 0x1208001030440008 0x40208088408010000 0x42000001430451438)])]),(10,.s 0 0x428e829400080 0x1000045831401400 0x410040cb418051004 [(13,.s 1 0x10008c9018000400 0x288a08450080 0x1000047a10452000 [(50,.c 0 0x40000004a00052080 0x4044008002400 0x1004001a18450080)]),(47,.ds 0x5f416 [(33,.c 1 0x88a018000404 0x40000000200050480 0x8e229450084)]),(33,.ds 0x54d2543c87 [(28,.c 0 0x41000200201000000 0x42ca009000400 0x100408f218000084)])]),(42,.ds 0x155 [(2,.ds 0x4f8330a816 [(50,.c 0 0x1200004a01401030 0x40004004809400040 0x40204040210051034),(33,.c 0 0x41208006201000050 0x20804e029000020 0x1000040230450074)]),(5,.ds 0x10f3942a [(6,.ds 0x33 [(39,.dc 0x4f914)]),(7,.ds 0x3f [(29,.c 0 0x40000000e20000020 0x1000040828000000 0x100804a6000010a0),(22,.c 0 0x4000400a408000080 0x100c000e00400000 0x100004a2084030a0)])]),(6,.s 0 0x4020c00e009002000 0x1208004a01003040 0x100404a238051008 [(34,.c 0 0x40000000428010040 0x20800e021050008 0x1208046419001040)]),(33,.s 0 0x1208004031452000 0x4020c04e001002008 0x4000400a238450010 [(7,.ds 0x3d [(4,.c 0 0xc044030040088 0x100c008208400000 0x41000040230442018)])])]),(5,.ds 0x2a [(7,.ds 0x3f [(29,.c 0 0x1000000e20000020 0x40000889828000000 0x400088036000010a0),(22,.c 0 0x1000000e08400080 0x4000800bc00402000 0x400048032080030a0),(36,.dc 0x12543ce5)]),(2,.ds 0x19449816 [(47,.c 0 0x1008802011001020 0x8082a29410040 0x40000808a30451024)]),(36,.dc 0x21765127478e62d8962186f)]),(2,.ds 0x49816 [(50,.c 1 0x4005818440004 0x1000000a01001050 0x1200005210451054),(47,.c 0 0x41000004a21401050 0x88c839450000 0x1208802210051054)]),(36,.ds 0x125 [(4,.ds 0x1941b826 [(33,.c 0 0x1008281011402080 0x4000c088020042008 0x41004001238400010)]),(33,.c 0 0x1208200201012080 0x4020c088008002040 0x41004009230450008)])]
private def c9a_29 : Cert := .s 0 0x3208b44801801020 0xe00e809000048 0x2206e4a03005102a [(34,.s 0 0x1200405410811000 0x200140428050068 0x300a14b031841028 [(54,.s 0 0x300a10a401810002 0x404418010042 0x204a44f031040000 [(57,.dc 0x7300f),(5,.c 0 0x1040541020810002 0x200a40a029010042 0x204a04b411040020)]),(1,.c 0 0x300210840181002a 0x41438050042 0x220a04f031041028)]),(33,.ds 0x7310d3986c [(46,.s 0 0x100440a020810000 0x40103805004c 0x220400b21104002c [(13,.ds 0x5fc6c [(16,.dc 0x2142e)]),(47,.dc 0x5fc16)]),(36,.ds 0x49c17 [(50,.dc 0x1ce4950e394860bc15),(39,.c 0 0x2200200221012022 0x1000008028002042 0x320000121081004c)]),(2,.c 0 0x1004004221800062 0x2004a48038050002 0x3208a42210050044)]),(13,.s 0 0x1008505010802020 0xe40e008002042 0x3046a4b01005000a [(57,.ds 0x1cc5c8be [(35,.c 0 0x1006108008802002 0x2200200800002042 0x2206a49018040000)]),(35,.c 0 0x610a008802022 0x2000a00800052042 0x3006a4b018050000)]),(54,.ds 0x1b7 [(49,.s 0 0x1040c41020850002 0x200404028010046 0x2242845001040024 [(45,.dc 0x79dcd63d6a4d4bd0a815)]),(36,.s 0 0x320c300001800020 0xc408038050002 0x2240601031050062 [(2,.ds 0x17 [(29,.dc 0x19f3b00c)])]),(2,.ds 0x15 [(29,.c 0 0x2040f40020800022 0x1000408028000042 0x3248a46000000044)])]),(36,.s 1 0x1006001818801040 0x30880004006c 0x100040903085100e [(51,.c 0 0x3000300020811022 0x8000029010042 0x200820101104102c),(24,.c 0 0x1200101001001060 0x206008809000008 0x1006409018051046)]),(2,.dc 0x19f3b015)]
private def c9a_30 : Cert := .ds 0x10d [(45,.s 0 0x21208201010c02020 0x2020800a00800200c 0x1000003230c5010e [(38,.c 0 0x1000204028802010 0x2000000c220042102 0x2000020021841011e),(4,.c 0 0x1000200028802010 0x20008008220002102 0x2000020121844011e)]),(42,.s 0 0x120804401185200c 0x20c00e009002102 0x1000404a23045012e [(65,.s 0 0x400e0298000a0 0x2000404002004200c 0x2100000a208012094 [(28,.c 0 0x21000000201002030 0x2000404a008002008 0x400e2190000b4)]),(7,.s 0 0x1000004030412082 0xc04a02084200a 0x100c00a218c10010 [(57,.dc 0x1e57390e394df2f4b5),(5,.dc 0x79555438e5378ba2cc850f82a)]),(4,.ds 0x13b3bc25 [(22,.dc 0x651534fd35438de1bc2606c15),(64,.c 0 0x1008004200802012 0x1000800c008042108 0x210000040218000016)])]),(5,.s 0 0x100c082030c50000 0x2000c48a008002006 0x32000400231452026 [(7,.s 0 0x1000401030c02022 0x2000c48a028002002 0x100408b218c50080 [(47,.c 0 0x1000002220812002 0x2000848a008002082 0x8082384500a0)]),(47,.dc 0x5f8ed),(36,.ds 0x126 [(16,.dc 0x20e21c6e)])]),(47,.ds 0x5fc16 [(29,.c 0 0x1000400228800012 0x20000c8802000010a 0x20208806208000194),(4,.s 0 0x20008c04011042182 0x20008488008c0200c 0x1000800210c4011e [(64,.c 0 0x1008c04000802010 0x1000840c208042108 0x10000800218000016)]),(1,.c 0 0x11208006209800080 0x208886011450008 0x10000808218052086)]),(36,.s 0 0x21208001000c0200c 0x20208488038052102 0x1200040123145018e [(50,.c 1 0x4401018c4010c 0x1000400201050190 0x21000001210c1201e),(4,.ds 0x25 [(64,.c 0 0x1008400208802010 0x10008408000042108 0x10000001218000016),(7,.c 0 0x1000401030c02082 0x2000848802004200a 0x21008081218c00010)])]),(4,.s 0 0x31000404021802102 0x1000008c03944000c 0x2200040021044211e [(51,.s 0 0x1000000030c4200e 0x12008000021002082 0x1200000021944009c [(8,.c 0 0x11000000229c00010 0x12000000031440100 0x2008000218042014)]),(50,.c 1 0x4400018c4010c 0x1000404201040190 0x21000000210c0201e),(7,.c 0 0x1000404030c02082 0x2000048802004200a 0x21000080218c00010)]),(1,.c 0 0x13208006201802080 0x20c08e029002002 0x1200400023045008e),(2,.ds 0x16 [(50,.c 0 0x1004000208800000 0x22204404001000100 0x2200004219450004)])]
private def c9a_31 : Cert := .s 0 0x120e18e009802000 0x20208404831452108 0x1204628a838451088 [(63,c9a_26),(52,c9a_27),(66,c9a_28),(10,.s 0 0x13040500a21810082 0x48d038450006 0x12040a45a11441484 [(50,.ds 0x6506d [(46,.ds 0x17749487 [(22,.dc 0x65d7437cb51b06614c15)]),(16,.ds 0x86 [(24,.c 0 0x1004045001001002 0x44000a00010402 0x1040141a08011004)])]),(37,.ds 0x12c45c6c [(29,.c 0 0x3040f40020801002 0x400e20000402 0x2040a42e08001084),(46,.ds 0x17f4b4dd14c15 [(12,.dc 0x2045f973310b424c661583d)])]),(49,.s 1 0x2841808441400 0x1000400800c50006 0xc45021013406 [(45,.c 0 0x1000005820c03002 0x40204820450400 0x42201008053006),(34,.dc 0x799754cd1730cbf214570ec0d),(7,.c 0 0x1002404828800080 0x40c44820450400 0x42801008453082)]),(34,.ds 0x450ef [(46,.dc 0x177494b4)]),(13,.ds 0x6c [(16,.dc 0x81c86)])]),(6,c9a_29),(33,c9a_30),(34,.ds 0x8395b4ed2c458db1180e [(46,.s 0 0x200400430450028 0x12240008409010080 0x13040003031c410a8 [(4,.ds 0x49825 [(49,.dc 0x819ed789b563d7337cc62e893)]),(49,.c 0 0x1002000408c10080 0x10040401421450008 0x122420010290010a8)]),(49,.s 1 0x20042001028440108 0x21000044001801130 0x104004142045101a [(57,.c 0 0x1002000408800082 0x1004000142144010a 0x12242041029401080),(7,.c 0 0x4004542005002a 0x20002000408410082 0x1042041028841098)]),(5,.s 0 0x21000141410801022 0x20040080428450002 0x304804b031451080 [(64,.dc 0x20778927258841942e)]),(42,.ds 0x157 [(22,.dc 0x5553e45cde2cc470f82506c0f),(4,.s 0 0x2100000043084010a 0x3000000c409000082 0x10040044031041198 [(51,.dc 0x1b767153454dd3106706c0e)])]),(4,.ds 0x49c25 [(64,.dc 0x2076dd26454e6258670780d),(7,.c 0 0x21000101430c4000a 0x2000808c408000082 0x48005030441098)]),(36,.c 0 0x2100010043085010a 0x30040089409400002 0x12248001031451188)]),(42,.s 0 0x1208044001803030 0x20e00e009000102 0x604a83045313a [(65,.s 0 0x21000006001803090 0x20006008008002028 0x100604a030851038 [(2,.s 1 0x20002040008040004 0x4404e001841020 0x2004400a820011004 [(28,.c 0 0x44006801000030 0x100404a018000000 0x21040040810000014),(4,.c 0 0x1004044021801010 0x20044000820040000 0x1042048808041014)]),(35,.c 0 0x1000000831852080 0x2000600a029002000 0x604a8180510b0),(54,.ds 0x1b5 [(28,.dc 0x795b75593b4b4e60b825)])]),(64,.ds 0x811ce47015 [(51,.c 1 0x804001805000c 0x1008000000801130 0x100004001085301e),(54,.c 1 0x200c018840104 0x1200048000042130 0x200046010812036)]),(7,.s 0 0x20c0460000020b0 0x4c00a828450008 0x1240040830c53038 [(49,.c 0 0x1002000028810082 0x20000482045202a 0x2420440080030b0),(1,.ds 0xc [(51,.c 0 0x1000000030c4202a 0x8000028003082 0x480400104510b8)])]),(54,.s 0 0x120e00e001802102 0x208004039442020 0x4604a030450132 [(2,.ds 0x16 [(50,.c 1 0x4000018050106 0x1200040000800130 0x200044011450036),(8,.dc 0x6d98d5593d4b0dd2184309815)])]),(2,.ds 0x1ce47015 [(29,.dc 0x674ec)])]),(5,.s 0 0x610a828c10020 0x32048680821410080 0x1304620b019001080 [(18,.s 1 0x20006c01808041002 0x120407008018400a0 0x32048a83001003082 [(69,.ds 0x22f [(64,.c 0 0x11000900800801020 0x10000400808040002 0xc03000043026),(2,.c 0 0x3000b00001801020 0x4680809040000 0x2004883008001026)]),(2,.ds 0x16 [(47,.s 0 0x11000900801840020 0x30000400809001002 0x2000ac82000041026 [(54,.dc 0x832076dd7431c0c)]),(12,.c 0 0x2100c083000001002 0x1200c682801040020 0x32002301009001026)])]),(13,.s 0 0x220487808000120a0 0x2000e48a008002002 0x304600b810c10082 [(64,.c 1 0x200008c01818000000 0x100a508800802020 0x20000280b010012022),(47,.dc 0x1e267d7d57cba0b40c)]),(47,.c 0 0x1000900030811022 0x30048480821410002 0x1004280a8194010a4),(2,.ds 0x16 [(50,.c 1 0x4100808410004 0x1000001811c01020 0x21000501010011006),(1,.c 0 0x3000300030811022 0x10048001821410002 0x1204228b019401024)]),(1,.ds 0x15e46c0c [(22,.dc 0x1ee679945a92c47cdb2dc3e)])]),(4,.ds 0x5f425 [(64,.s 0 0x1100a10c800800004 0x10000805818040108 0xac0901004311e [(54,.c 1 0x2009018040106 0x1000908000840110 0x8c05010002016)]),(7,.ds 0x66d7f5d15b49d1c3b06d0f80d [(50,.c 0 0x21000405010803082 0x2004440080044200a 0x1044101018801010),(54,.c 0 0x21000505030c42002 0x2000a488008002082 0x4a805030440090)]),(1,.ds 0x66d2746cec05c0c [(24,.c 0 0x1048904801001010 0xe08c809000002 0x4680101004101e),(38,.dc 0x4dc1b)]),(2,.ds 0x12747016 [(50,.c 0 0x3040104801c01010 0x20004404809400100 0x2044001018041014)]),(36,.ds 0x127 [(35,.ds 0x11c [(13,.c 0 0x21000181010842100 0x20006088808402000 0x2006209018040110)])])]),(47,.ds 0x8359b5f55b1143e0580d [(64,.s 0 0x11048504800801000 0xa40e808002006 0x1004280a01005310e [(57,.c 0 0x1200900010803002 0x10240400800042108 0x1004280881800100e)]),(54,.dc 0x20b6dce5)]),(36,.ds 0x125 [(45,.s 0 0x221208200000802004 0x40208828450008 0x22024800183045310e [(49,.dc 0x20d7318e)]),(61,.s 1 0xe08901804000c 0x21008588000803102 0x2000040183045310e [(54,.c 1 0x6009018040106 0x1040108020c50100 0x20048481030412006)]),(1,.ds 0x2076dd5b394db31c950540e [(16,.c 0 0x11048101001803080 0xe088809002008 0x10046089008011086),(12,.c 0 0x11004101020001082 0x20020c00082144000a 0x21020a089009001084)]),(2,.ds 0x16 [(50,.c 1 0x4400018050104 0x1040501000801100 0x40001811451004)])]),(1,.ds 0x46cb306c0f [(2,.ds 0x16 [(50,.c 0 0x1044104801c01000 0x202200004809400000 0x202244000010051006)])]),(2,.ds 0x16 [(50,.c 1 0x20004400018050104 0x21200500000801100 0x200004811c51004)])]
private def c9a_32 : Cert := .s 1 0xa0c818408000430 0x85806d0200c0008 0x802408534200d0438 [(35,.s 0 0x800000128200d0020 0x80a0084a008001400 0x8a00841820053405 [(4,.c 1 0x8804009008042005 0x8008580000c1010 0x8000841820003015),(50,.dc 0x779ce65d5646cdf24c8419856)]),(33,.ds 0x10e [(40,.s 0 0x8200016008002024 0xa08047020042408 0x8800004122805001c [(0,.ds 0x19c06c07 [(18,.c 0 0x80208006200000430 0x8208016008040008 0x8000051208002435)])]),(47,.s 0 0x88208806000002028 0x20802e008012011 0x80008202200d0039 [(59,.c 0 0x80000004220092010 0x8800800020002028 0x8800080220801003c),(10,.c 0 0x800000262200d0000 0x8000080a008010400 0x80008002200c2405),(2,.c 0 0x80208806000010010 0x20800e2280c0020 0x80008202200d0035)]),(13,.ds 0x1bc07 [(18,.c 1 0x8004041008040009 0x64200040438 0x8208003200002431),(3,.c 1 0x804049008000009 0x8000002c200010018 0x80a08043200012011)]),(2,.ds 0x27817 [(29,.c 0 0x88200006008000004 0xa0802e200000430 0x8000041228000435),(0,.c 0 0x20c046000080430 0x8000c00a208050000 0x88200041200050415)]),(0,.ds 0xac06 [(57,.c 0 0x80004000228000000 0x2040480200c0008 0x8200041208080001),(10,.c 0 0x800000062200d0000 0x8000404a008010400 0x80040092280c0001)])]),(13,.ds 0x5fc6e [(40,.s 1 0x8000041008000409 0x50050000010438 0x8258007000012011 [(59,.dc 0x7701e),(18,.ds 0x94 [(10,.c 0 0x80050006000042000 0x8000016008002400 0x8050051008040001)])]),(0,.s 0 0x80208046000002428 0x25800e008052000 0x8050841000050429 [(4,.dc 0x87db6689945f932498961b427),(50,.c 1 0x8004041008000409 0x50044000050428 0x8250001000052001)])]),(12,.ds 0x66 [(34,.s 0 0x88010026400010001 0x8000004a0280d0028 0x8a080404200c1429 [(4,.c 0 0x800100650200c0008 0x88808008408000000 0x80000414280c1019),(36,.ds 0x127 [(5,.c 0 0x800100000200d0020 0x88808028408000000 0x8010001428051001)])]),(2,.ds 0x14c26c17 [(29,.c 0 0x88010026008000004 0x80a0881a000001430 0x8200851028001435),(0,.ds 0x7 [(18,.c 1 0x8000041008040005 0x210854000041430 0x820c813000001435)])]),(0,.ds 0x26c07 [(18,.c 1 0x8000841008040009 0x210054000041438 0x820c813000001431),(3,.ds 0x1c [(51,.c 0 0x80000011020090008 0x88008000008010000 0x8000841028001019)])])]),(2,.ds 0x14c26c17 [(29,.s 1 0x8010028028000005 0x800859008000420 0x8a08867000000405 [(4,.c 0 0x80050834000000010 0x88808008008000004 0x8040851028000015),(54,.s 0 0x80248047020000000 0x20881e008000420 0x8040871020000425 [(59,.dc 0x7fddb5f92d3b0dd)])]),(0,.ds 0x7 [(18,.s 1 0x8004041008040005 0x210854000040430 0x88200813000000435 [(51,.c 0 0x48850000000030 0x80008000008040000 0x88040841000040015)]),(54,.s 0 0x80040846000090030 0x8000c01a008010400 0x8044859008000015 [(57,.dc 0x73d9655d424ecdb)])]),(54,.s 0 0x80040847000050020 0x80a0803a000090410 0x82408510080c0414 [(50,.c 1 0x8804041008040004 0xa000640000c0430 0x88200001000090434)])]),(0,.s 1 0x4049028040009 0x21081c4000c0438 0x80200853420010431 [(51,.c 0 0x480510200c0028 0x80008000008010010 0x88040841420050019),(54,.s 0 0x80200016000010430 0x8004004b0280d0000 0x82408514200c0411 [(50,.c 1 0x8004041008040001 0x2000440000c0430 0x88200001000010431)])])]
private def c9a_33 : Cert := .s 0 0x74424a20050082 0xa0c008028003402 0x8a48010a000d34a8 [(34,.s 0 0x104640200900b2 0x400a0840802005140a 0x408a08040408081430 [(0,.s 0 0x80184040000800a8 0x4844d028040000 0x80400414200d0039 [(57,.c 0 0x2504414200c0008 0x8200008408000000 0x80400410200c1089),(10,.c 0 0x5040c0200d0000 0x8000040428010400 0x8040009408041081),(12,.s 0 0x8010404428010080 0x4080200d0038 0x8000041408081031 [(51,.dc 0x7f59f54c9a19c3f0a826)])]),(54,.c 0 0x404650200d0082 0x8808408028010002 0x82400414080c0430),(36,.c 0 0x104210200d008a 0x8808408428010002 0x82000014080c1438)]),(4,.ds 0x15709c07 [(51,.c 0 0x480410200c2088 0x8008010008002000 0x80400512200c101b),(59,.s 0 0x8030414028002002 0x80004102000308a 0x8840011a08081090 [(50,.c 1 0x44000a08080018 0x810045800003088 0x840441200083012)]),(36,.ds 0x125 [(40,.dc 0x1a65d142)])]),(0,.s 0 0x408034414020080028 0x400044008a28050080 0x8040051a000d30a9 [(51,.c 0 0x480500200d2028 0x8008001008002000 0x8040041220051089),(57,.ds 0x1cc [(29,.ds 0xed [(12,.dc 0x1cf55d1c3b0de0f41b)]),(50,.c 1 0x4000a08041089 0x504418000c0008 0x240041200003081)]),(10,.s 0 0x3441c808010080 0x60440a200d0400 0x80440192280c2001 [(12,.ds 0x1ff6bd724dd1f3b09a1943d [(18,.c 0 0x30445800040080 0x8020410808000400 0x8004051008041001)])])]),(36,.ds 0x125 [(40,.dc 0x699745082a),(5,.ds 0x2f [(51,.c 0 0x8000001020090022 0x40000228050082 0x8048001200043080),(59,.c 0 0x8034400020082022 0x44000a28010002 0x8840001a000930a0)])]),(42,.ds 0x157 [(51,.c 0 0x8000010028090022 0x4004022005008a 0x8048000208003080)])]
private def c9a_34 : Cert := .s 0 0x34634c29000000 0x800000982104210d 0xaa0c211408003405 [(67,c9a_32),(47,.ds 0x17d53d0e26826 [(51,.s 0 0x8008000009082024 0x48000200043188 0x8040800208011097 [(29,.ds 0x3bc65 [(7,.dc 0x1ff6d97f434ee36c3a0bc1e)])]),(37,.s 0 0x8010022008002086 0x40402a210c2002 0x804080022908052c [(59,.ds 0x7f5de69d7247cdb1083e [(12,.c 0 0x10c00021081122 0x880040082000000a 0x80008028080011ac)]),(12,.c 0 0x10c00021081522 0x40282804008a 0x80008220080015a5),(0,.c 0 0x50400a210c2020 0x40202800258c 0x8050802a08040085)]),(5,.c 0 0x50400a210d20a2 0x800c08028003002 0x8850820a00051085),(16,.ds 0x5d0c22103e [(54,.ds 0x6d53e14c0c [(59,.dc 0x6d97e5ccdf2186c0f415)]),(1,.ds 0xc [(35,.dc 0x4f91b)])]),(54,.s 0 0x8000424028002086 0x404080210c2112 0x8a40800009080414 [(0,.c 0 0x40c04020042180 0x20040c029082410 0x82408000010c0415)]),(1,.c 0 0x10024a21082092 0xa0080802004340a 0x8a00800a08081414),(7,.ds 0x3e [(4,.dc 0x1745291f27c6c0e805)])]),(37,.s 0 0x2070422a01042080 0x12009082528 0xa040010e000c05ad [(45,.c 0 0x50202a200c0022 0x800000200800050e 0x8850020a280c3005),(29,.s 0 0x30422820000007 0x2040400a20001588 0xa040012608001087 [(5,.ds 0x1db54c2f [(54,.c 0 0x2060432020000082 0x8000400428000022 0xa8400424000000a5),(7,.c 0 0x30420a200000a0 0x8820450c08000000 0x8000012628001023)]),(59,.ds 0x1df [(54,.dc 0x6d9575083e0540c),(42,.ds 0x153 [(8,.dc 0x1ff76d474b5174386611815)])]),(42,.ds 0x153 [(8,.c 0 0x70032a20000000 0x8000002408000104 0x8050040e28001005)])]),(59,.s 0 0x30412001082128 0x2840042201003080 0xa0400106080811ac [(35,.dc 0x11f3089a1980c),(1,.ds 0xc [(24,.ds 0xc2 [(53,.dc 0x6d90e31c660bc1f)])])]),(42,.s 0 0x3003200008252a 0x40042a01042082 0x8040010e090805ac [(12,.c 0 0x8030020c09000084 0x20050c000c0528 0x800001200808152f),(0,.c 0 0x70010e000c01a0 0x8020040c0800040c 0x8050002209042085)]),(12,.s 0 0x8030422408000006 0x200000280104008b 0xa0000104090015a5 [(19,.c 0 0x8020400c08080124 0x2030420800000488 0xa010022408001087)]),(1,.dc 0x1a6508c71b40c)]),(7,c9a_33),(5,.s 0 0x742006210d0020 0x2c621c00003003 0x8050001228053007 [(40,.ds 0x7b9423b0c4 [(59,.c 0 0x800451020011022 0x2050400a29010002 0xa850041a01003004),(42,.c 0 0x58010821052020 0x8008040009002004 0x8050000a28051007)]),(39,.c 0 0x70600e21090002 0x2000048408011022 0xa050041a21083025),(59,.ds 0x77d57 [(61,.s 0 0x8004000428080026 0x804401820003002 0xa850001608013004 [(53,.c 0 0x2040000220091022 0x8020000028010002 0xa860001200003004)]),(1,.c 0 0x24201401083022 0x874240e20010000 0x8050001a28013006)]),(42,.ds 0x157 [(1,.ds 0xc [(53,.dc 0x1ff6bd553b0db254851b066)])]),(61,.ds 0x1ee [(29,.ds 0xef [(12,.c 0 0x2038420820001000 0x8000000c28000020 0xa008001400001027)])])]),(33,.ds 0x194434c50980c [(51,.c 0 0x800801100108200c 0x8000229042102 0xa00024122005011f),(19,.s 0 0x802460500008000c 0x2a24248008000400 0xaa0004120001041f [(41,.c 0 0x2204220200010010 0x424100008050a 0xa200001208090116),(8,.dc 0x4d842)]),(42,.s 1 0x400820805011b 0x400a20078000040508 0x400a00044221012413 [(2,.s 0 0x20034221010013 0x400a0004c021040500 0x408a00040208010417 [(50,.dc 0x1944c8c2)])]),(16,.dc 0x65884)]),(4,.ds 0x26 [(50,.s 0 0x8014424008000006 0x80404100004310b 0x8840041809083015 [(61,.ds 0x1ed [(19,.ds 0x9a [(41,.dc 0x6dd4d)])])]),(19,.ds 0x1ac5349a [(42,.s 0 0x8038004c08080004 0x828048800000108 0x800000840800111f [(41,.dc 0x6dd4d1080c),(54,.dc 0x1b74d042)]),(54,.c 0 0x2060604000080110 0x882802c408000000 0xa040201408000017),(1,.ds 0x13d46c0c [(53,.dc 0x7f5ef77dae4fd2536c6607415)])]),(42,.ds 0x7f9db66d5725c6d0941f03405 [(54,.ds 0x1df6d4c524c6c03007 [(51,.c 0 0x48050001002010 0x8000029042102 0x8040040420040117)]),(8,.dc 0x6bda767d5553d424d09310816)]),(54,.ds 0x1b53140c [(51,.c 0 0x2048210001000010 0x8001028040102 0xa040001421042117),(59,.dc 0x1ee6d9474951737cc61b015)]),(1,.ds 0x13d46c0c [(24,.c 0 0x38034801001012 0x828008c08040000 0x880001140004101e)])]),(42,.s 0 0x7c024821050008 0x400a2c048008001400 0x408a40040c2005340d [(40,.ds 0x5093431042 [(52,.c 0 0x400a10040021011400 0x8000010028050108 0x408a00050008003407),(1,.c 0 0x208014001003002 0xa48044821050408 0x804000082805300e)]),(19,.s 0 0x40023c02c000001102 0x400a48040800080408 0x8044008c0808110e [(0,.s 0 0x8038004c08080004 0x6c008800001508 0x8044048408011005 [(57,.c 1 0x800400800800010d 0x50048000081108 0x8060040c00001005)]),(16,.dc 0x8c59b55d1c45084)]),(8,.ds 0x46 [(35,.c 0 0x400a00040821011000 0x4008828050100 0x408a04040008003005),(54,.c 1 0x8000008408042105 0x4006c021050100 0x806c040420012005)]),(1,.c 0 0x23c02c001003002 0xa48040821052408 0x8044008c2805100e)]),(16,.ds 0x84 [(24,.s 0 0x3c42c801011000 0x2040180001050f 0x800c019408001007 [(59,.dc 0x1db6dd9751d261181f0540e),(54,.c 1 0x40802c009008000005 0x3c409000500 0x8000411400010507)]),(54,.s 0 0x2c434400080102 0x8004009408002007 0xa068625000012005 [(59,.c 1 0x8804005008002004 0x820610000080100 0x8020605400012006),(10,.dc 0x1aa5c94a5193227856)]),(1,.ds 0xc [(35,.dc 0x5b53e46c9a),(19,.c 0 0x283c224400001400 0x8004209408080008 0xa80800100009140e)]),(19,.c 0 0x283842cc00091000 0x24200c08010508 0xa80c229008001005)]),(54,.s 0 0x8024624400002005 0x2a0c208009000400 0xaa480014210c2405 [(40,.ds 0x5d1421080c [(38,.c 0 0x2040014021042100 0x8800004029002400 0xa040000008040007)]),(8,.ds 0x6b14e45042 [(38,.dc 0x4d807)]),(1,.c 0 0x642014200c0002 0x2a0c008409000402 0xaa480250210c2404)]),(19,.s 0 0x2a3c624400001400 0x4209408000007 0xaa0800180008140f [(8,.dc 0x6b1a753d374951f2684205405)]),(1,.s 0 0x824211020003402 0x201c02c82104000a 0xa818025c09003404 [(57,.ds 0x1ce [(36,.ds 0x1ee5b94a49c6f [(35,.dc 0x1975a9474fd2546cdf3086c),(52,.dc 0x1a265d474951737cc21b01d)])])])]
private def c9a_35 : Cert := .s 0 0x40024210c304d0008 0x2a2cac8400001400 0x12a00840a384514c8 [(37,.ds 0x16f52d2c46cc41b02e [(34,.dc 0x7b5db54d4d45cdf194530dc05),(53,.ds 0x6b85306c07 [(29,.c 0 0x42820000200001400 0x20040028000068 0x28000422200014ad),(2,.ds 0x2077755543cdb0cc2f05405 [(10,.c 0 0x40000002009080004 0x20042011440400 0x12020000218441005)]),(5,.c 0 0x40020002001482020 0x10820040208440040 0x520000022180030c1)]),(2,.s 0 0x10000a70831440020 0x12800000a29401041 0x42800a42210041025 [(10,.ds 0x8597f5bd5339cdd27853 [(33,.ds 0x2125b157438ee2d89a [(41,.dc 0x5bd4b3b0b425c56)])]),(19,.c 0 0x42000a42010081020 0x10000002a08400040 0x12800a60a10401065)]),(0,.c 0 0x50000010a294800c0 0x12000a40831440428 0x2000a422180430e1)]),(24,.s 0 0x400a2c024201001400 0x2c0c901804000c 0x440a0085161005141c [(35,.s 0 0x40000050810050004 0x200888808001430 0xa00841011051435 [(50,.s 0 0x40200000801010430 0x800041808050044 0xa04041001041435 [(28,.dc 0x1dd651554951f39c15)]),(49,.dc 0x1de6352621033),(6,.c 0 0x40200018001040024 0x200000819010040 0x40800849810051005)]),(49,.s 1 0x4000204100804040c 0x20874001001458 0x40020811400051054 [(5,.c 0 0x40020030400050004 0x2000009010060 0x40802841401041025),(0,.ds 0x6b407 [(40,.c 0 0x40202014009000004 0x200045001041448 0x2001008011455)])]),(5,.ds 0x2310a806 [(41,.c 0 0x20201011020 0x40004880408010040 0x40004841610041024),(6,.ds 0x33 [(39,.dc 0x85d7f55525450e52103605405)])]),(6,.ds 0x33 [(39,.c 0 0x40220004401010004 0x200849019000008 0x4000084161001104d),(0,.c 0 0x4020804501104000c 0x22c814009001040 0x2485161005100d)]),(0,.ds 0x7 [(18,.ds 0x23125426 [(40,.c 0 0x40208014201001410 0x208084009040008 0xc1208001415),(3,.c 0 0x228004609000010 0x40208841001040008 0x40004881608001011)]),(3,.c 0 0x40208845011000008 0x22c09c009001000 0x24851610011019)])]),(38,.s 0 0x50004a14420480001 0x1000008c028403450 0x4a4041005345d [(7,.ds 0x55c3d [(49,.c 0 0x40002014028082080 0x400800044020443408 0x400802840408011491),(59,.s 0 0x4228410090 0x8000c0020413008 0x40804810608003010 [(28,.c 0 0x40000094010082080 0x8048c0000002008 0x4804618000098),(19,.dc 0x85dde65d7f45cdd268660f825)]),(33,.ds 0x5fd0d3b8e62d8962186c07805 [(50,.c 1 0x4040018450009 0x42004c0498 0x40210092411)]),(3,.c 0 0x4814410410088 0x400040884280c0000 0x400008500304d3019)]),(49,.s 0 0x50000014428480050 0x12800a44020450408 0x2002a0040805205d [(12,.ds 0x1df24c6715c1b [(16,.c 0 0x52800a54000081400 0x10002004008000048 0x2802a4040001140d)])]),(59,.s 0 0x50000014420482010 0x100000c403841004c 0x42800a4041001301c [(50,.c 1 0x404001841000c 0x40000040200081050 0x421041305c),(33,.c 0 0x50000014228080050 0x12000ac4030410008 0x2800a40218012054)]),(61,.s 0 0x40000014420482450 0x8c03845000c 0x200000061005345d [(50,.dc 0x1962dc6c1543309406)]),(33,.ds 0x10f [(13,.ds 0x2065f46c [(22,.dc 0x16d5193e378b714c2506c05)])])]),(41,.s 0 0x2204a604000014b0 0x428041845004c 0x422008410304d343c [(64,.s 1 0x2860008001430 0x400000200100d000c 0x20084041005343c [(33,.c 0 0x10200020200080430 0x10000840018050008 0x402008412100d243c),(36,.dc 0x1272146e)]),(49,.ds 0x63d6e2d084 [(18,.dc 0x2546c)]),(33,.ds 0x10e [(42,.c 0 0x440004000228000050 0x4002040400204c2428 0x2000602180924f4),(47,.dc 0x8497f534ec3949a2146c0f415)])]),(49,.s 0 0x40020211c204d0020 0x2820840c00411441 0x428028410280c1085 [(64,.c 1 0x80204180804200d 0x402008108000c1438 0xa20841400013435),(57,.s 0 0x42220a50c00081000 0x20001c28440048 0x2202a4102044108d [(13,.c 0 0x40022210008000080 0x2220a40800440008 0x22028410080020c1)]),(4,.ds 0x24c6e09c1b [(59,.ds 0x1db [(3,.c 1 0x2850008001018 0x40000241020082088 0x40020811420483010)])]),(13,.c 0 0x42020a50800410428 0x8200018084500c0 0x2802a410000424a9),(3,.c 0 0x400202104204d0008 0x20222004080000c0 0x2802841020451089)]),(13,.ds 0x6f [(47,.s 0 0x40a08000800012400 0x10000088a080100c1 0x10a088002104424e9 [(4,.c 0 0x40008080810402008 0x10808088208042080 0x10000800a18400099)]),(4,.ds 0x9c07 [(59,.s 0 0x40000081010402008 0x128000c0a00002080 0x12000211a18400098 [(50,.c 0 0x42004000010000080 0x804041800402008 0x2800041218002090),(53,.dc 0x8560477daa558db2d06d)]),(61,.dc 0x23485ded6a99c49cdb09405),(36,.ds 0x126 [(35,.dc 0x8115c4f51b)])]),(61,.s 0 0x40020011800412041 0x400a28088808410400 0x402a08001010042469 [(50,.c 0 0x40004000810450008 0x2204000208000460 0x2a00001a10452429),(33,.ds 0x10f [(51,.dc 0x19c2dc87)])]),(5,.ds 0x1db57c2f [(0,.s 0 0x44002c211000002020 0x40002c088818050080 0x50000001a104520c1 [(42,.c 0 0x44002c018000002020 0x41002c000a084400c0 0x500000482180120c1)]),(36,.c 0 0x1000c2902080000e0 0x4080c089000042000 0x50020001a184120c0)]),(36,.ds 0x127 [(57,.ds 0x731ae06c07 [(50,.c 0 0x402000002080020c0 0x204000800442008 0x40012180000c1)]),(0,.ds 0x7 [(10,.dc 0x4991f39cdb2dc9721c6e15805)])]),(0,.ds 0x7 [(10,.dc 0x5591f39cdb2dc9721c6e15805),(57,.dc 0x36c05)])]),(4,.ds 0x9c07 [(59,.s 0 0x52800000a20481080 0x100000c183840000c 0x2820a5161000109c [(50,.c 0 0x40004000008080010 0x2804000a00401080 0x280004121800109c)]),(2,.c 0 0x44002c0110104c0004 0x41002c088a28000000 0x12000a41a30441015),(36,.c 0 0x44002c0110304c0008 0x40002c088e08000010 0x12000201e30441099)]),(5,.ds 0x2f [(59,.ds 0x1db [(43,.c 0 0x2800010a200910a0 0x20880c38010000 0x42820801610001084),(36,.c 0 0x52024210600081020 0x24200c38410040 0x12800001a304110a4),(2,.s 1 0x24000018410044 0x2800a50008081060 0x12800a40830411004 [(33,.c 0 0x50024210220080020 0x2824a40008000040 0x12800840230410024)])]),(36,.s 0 0x120242106000810a1 0x24288c38450000 0x52000001a30451085 [(51,.c 0 0x120082102000010a0 0x400080010280c0040 0x520000016304d1085),(6,.dc 0x2124f90f394330b805)]),(2,.ds 0x16 [(29,.c 0 0x40028218800000024 0x28080a28000040 0x42000848220001005),(35,.c 0 0x50004018800481020 0x12000ac0818450040 0x2004a48010051025),(0,.c 0 0x45002c010200081040 0x40202cac8008040020 0x12000a40210451065)]),(0,.s 0 0x420008408304d0020 0xc298c28410000 0x12004a506180410e1 [(53,.dc 0x859ed6b1574f8ef39cdb0cc2a)])]),(2,.ds 0x67d554950e394db05405 [(64,.ds 0x2046b97e470e6 [(33,.ds 0x10f [(51,.dc 0x19d5592621c07)])]),(47,.ds 0x19c [(6,.c 0 0x40a08000820090004 0x808838050000 0xa08800210041045)]),(6,.ds 0x33 [(39,.dc 0x13e46d0f3b4de21016)])]),(36,.ds 0x19f494db19405 [(33,.ds 0x10f [(51,.c 0 0x500002102080900c0 0x2008200000450008 0x120080012380000c1)])]),(0,.ds 0x7 [(10,.c 0 0x50020a10c304d0000 0x100040c8828400400 0x2024a88618051081),(57,.dc 0xdb19405)])]
private def c9a_36 : Cert := .s 0 0x8001a0ae000010000 0x80000001038450048 0x20a08b430c40438 [(44,.ds 0x1625392c26866 [(38,.ds 0x1b74ed3639835 [(0,.ds 0x5 [(10,.ds 0xee2d49619c57 [(54,.dc 0x1b659d3237c53)])])]),(54,.ds 0x1b7 [(28,.ds 0x4ece60dc06 [(51,.dc 0x87db6670e50d82a09805)]),(0,.c 0 0x800401030204d0020 0x8020800a008010400 0x248001420440451)]),(0,.c 0 0x80000102408090070 0x8020800a000051408 0x208001438401451)]),(54,.s 0 0x8020202e400810000 0x2000c0408090470 0x8004204b0204c0430 [(51,.c 0 0x480410208c0020 0x80008000008000050 0x800400414304d0011),(28,.c 0 0x80040027000080040 0x802000ca008000430 0x240041410080471),(0,.s 0 0x80040007020c50020 0x802000ca008090400 0x2400414204c0451 [(49,.ds 0x8698d559142fcb4278330bc27 [(38,.c 1 0x2000408000451 0x400440008c0440 0x400404204d0011)])])]),(12,.ds 0x66 [(49,.c 1 0x2060008001459 0x450204c0428 0x200021420451051),(42,.ds 0x1554ed2c458b627c650d806 [(51,.c 0 0x80000000408090070 0x80008000000451008 0x8040428001051)]),(19,.ds 0x9a [(41,.dc 0x15b5392c),(0,.ds 0x7 [(3,.c 0 0x80010006408090010 0x8020808a000011008 0x208001408401051)])]),(0,.s 0 0x80210006400010410 0x8000008a028450028 0x200001420441479 [(51,.dc 0x19f3b4de2cc9319c360a81b)])]),(42,.ds 0x157 [(22,.s 0 0x80208006400400001 0x21802e008000010 0x10060400480439 [(49,.c 0 0x202004408080020 0x80200040400000418 0x80002020008400011)]),(19,.ds 0x9a [(41,.c 0 0x80002022010810020 0x280200042000090408 0x200202000418080070),(0,.ds 0x7 [(3,.c 0 0x218046010090008 0x8020a00a008000040 0x80002048410810019)])]),(0,.ds 0x6 [(51,.c 0 0x8000408800070 0x80008040000040008 0x80000000438010051),(39,.dc 0x4ec36)])]),(19,.ds 0x9a [(41,.c 0 0x21410c10008 0x80002082408410040 0x80202003010880438),(0,.ds 0x7 [(3,.c 0 0x218007010c80008 0x8020a08a008000040 0x80002009410c10019)])]),(0,.ds 0x6 [(51,.c 0 0x80000000408810070 0x80008000000450008 0x8001438000051),(39,.dc 0x4ec36)])]
private def c9a_37 : Cert := .s 0 0x4202081240000804b0 0x430248001029400048 0x100401014314d053a [(37,.s 0 0x200001204014804a8 0x20000000438440142 0x20001020300c152b [(64,.c 1 0x200000020010041509 0x1020080c0128 0x22418001003),(54,.ds 0x1b5 [(0,.c 0 0x20401000214c00a0 0x20000002029400540 0x2040002418040081)])]),(39,.ds 0x13b [(6,.c 0 0x224000c401010028 0x200100428090040 0x204010903108100b),(61,.s 0 0x20000100430490023 0x2000000940800050a 0x2040001030411519 [(57,.dc 0x73db659d263944207805),(38,.c 0 0x2204000c400481000 0x20000100408400518 0x2040108038011013)]),(12,.ds 0x2314dd14210651082507805 [(65,.c 0 0x104029090030 0x20000008420010008 0x20000101408001091)]),(0,.ds 0x5 [(8,.dc 0x2314d042)])]),(61,.s 0 0x20000120430490023 0x2000000140804014a 0x2208021030451509 [(4,.ds 0x6d425 [(51,.dc 0x1b66712645ce72581e03c05),(38,.dc 0x7bdb65953739c9619c4207805)]),(38,.c 0 0x20401040204d0008 0x20000004428400540 0x204000041805100b),(54,.c 1 0x400008020038410441 0x1010080c0162 0x202000214304d0103)]),(12,.s 0 0x100001050214c0128 0x10000004409410053 0x42020800142005151b [(7,.s 0 0x1244000904b2 0x142845000a 0x4202081010204c1438 [(0,.c 0 0x2000044204d0028 0x20208100408010410 0x1010284410b9)]),(41,.s 0 0x10000120421410022 0x14080d014a 0x102000210214c1518 [(65,.c 0 0x20000001401091020 0x20420050008 0x20000121028001010)])]),(0,.ds 0x5 [(8,.c 0 0x10248005021480100 0x208004418040000 0x10040101431450011),(18,.c 0 0x240005401040028 0x302080004080004c0 0x100401010080400d9)])]
private def c9a_38 : Cert := .ds 0x156 [(8,.s 0 0x2180060214d0100 0x20800e419800001 0x50040430c51011 [(49,.s 0 0x200064401801011 0x240000428450000 0x420400204d1111 [(64,.dc 0x815b663cdf278932106510c05)]),(41,.c 0 0x10000020431c50100 0x10200040028480000 0x2400424100d1110),(64,.ds 0x81db7458e52f8952146709806 [(52,.c 0 0x2000404100d0100 0x10210008408010000 0x10010042010841011)])]),(54,.s 0 0x20200064400880432 0x2000a00a4090000c2 0x24a04a0214d04b0 [(64,.c 1 0x2008418050003 0x6c0008c0430 0x208042410090433),(28,.c 0 0x42024802e001000080 0x420208040008080470 0x4004a410080433),(0,.s 0 0x40044421cd0020 0x2000a00a408410480 0x4204a0280c00d1 [(57,.dc 0x730b3)])]),(12,.s 0 0x2001002442145008a 0x20200048408080432 0x102000400204d1479 [(51,.c 0 0x100000000294900e0 0x8040020451008 0x100080004080010d3),(37,.c 0 0x20000002409080022 0x2001004042044040a 0x100100220284410c1),(49,.s 0 0x2024401410083 0x4284d0068 0x2020400200c143b [(64,.c 0 0x2004408090022 0x20004040005041a 0x10202020008001411),(65,.c 0 0x20040290900a0 0x20000040420050008 0x20002020408001091)])]),(19,.s 0 0x20208004400090033 0x30218060000400448 0x1001202a4084100d3 [(28,.ds 0xe6 [(4,.c 0 0x430010004008080010 0x430008068000000088 0x8028418000093)]),(23,.ds 0xbe [(16,.c 1 0x20001a0280080000c1 0x4c008880428 0x604000904cb),(1,.c 1 0x20021a040008080470 0x2e0088000c8 0x20004a40088043a)])]),(1,.ds 0xc [(22,.c 0 0x200a408000082 0x1802440040000a 0x21a06e008000430),(64,.c 1 0x20021a008408000430 0x6c018840008 0x20004241005043a)]),(0,.ds 0x6 [(18,.c 0 0x2021a006009000080 0x20208040400840438 0x10002002408800471),(3,.ds 0xe81f [(51,.dc 0x207670b7)])])]
private def c9a_39 : Cert := .s 0 0x300104a4030450108 0x3200a08a0094000c0 0x220a00a4318505b8 [(59,.s 0 0x80010406410c90022 0x920400820090100c2 0x12840041411c010a0 [(8,.s 0 0x10010104430490100 0x12040086028401010 0x2840003411811110 [(49,.c 1 0x802040008801010 0x800045021080100 0x5421c91010),(42,.c 0 0x4410c91100 0x10850040421410000 0x10050006039801010)]),(29,.ds 0x21f63d665592f450ee2f41e [(4,.s 0 0x810501020801002 0x820020c002000008a 0x82802001408801090 [(38,.ds 0x76d8e5995e4c8ba19c1e [(54,.c 1 0x800040420800010 0x8021c4008000080 0x80002180408800012)]),(54,.c 1 0x25c0008800010 0x800404c1020000080 0x40101420800012)]),(54,.ds 0x1b659526 [(5,.c 0 0x820025020208000a2 0x800480428000042 0x82842043400000080)])]),(44,.c 0 0x820001060100910a2 0x9084000300141000a 0x120400054194010d8),(49,.s 1 0x8420410080010c0 0x800444001880032 0x404014004910d2 [(3,.ds 0xbe0ec1e [(6,.dc 0x5ccc626c670dc0d),(12,.dc 0x27867)])]),(4,.ds 0x26 [(22,.dc 0x7b5de6d52645cdf2cc3e0941b),(28,.c 1 0xc0418000018 0x8100c5001080088 0x80800401408000092),(3,.c 0 0x810405400881002 0x100000c040800008a 0x92800001009801090)]),(3,.ds 0x1f [(7,.dc 0x55c3d)])]),(67,c9a_36),(44,c9a_37),(42,c9a_38),(1,.s 0 0x100260314500aa 0x20008a408810412 0x10240001430c41478 [(51,.ds 0x7b5b767526450ba27c3d0cc2a [(64,.c 0 0x80004100d0002 0x10048001008000008 0x1004000141085103a)]),(49,.s 0 0x40025421c50002 0x2200000408011452 0x22420010204c1438 [(64,.dc 0x2067358f37c93198550941b),(7,.dc 0x2fc3a)]),(19,.s 0 0x210006400890432 0x20000aa018011082 0x12240021410c014f0 [(3,.c 0 0x1410c9000a 0x100100ac4080100c2 0x12210027010c010d8)]),(61,.dc 0x1ed4f5260cc2f)]),(54,.ds 0x1b6 [(8,.s 0 0x10208027021c00001 0x20808a418050100 0x100400014314d0111 [(49,.c 1 0x2000408450011 0x25021cc0100 0x400200001420090111),(61,.c 0 0x2480070200c0100 0x20808e418c00000 0x2040021430cd0011)]),(28,.s 0 0x420208424400000450 0x42024808b009080000 0x20400034110804d1 [(64,.dc 0x819b65352c49917268570bc27),(5,.c 0 0x20048403001080020 0x20008488408000040 0x20400234100000c1)]),(19,.s 0 0x430208424000480041 0x420208088408800430 0x12040022400c104f1 [(49,.ds 0x8c60473d8e2d033 [(41,.c 1 0x20002000008480470 0x420000021000c000c0 0x400200001400890430),(36,.ds 0x7b925 [(16,.c 1 0x200024010080000c1 0x420000400000880420 0x4000000014008104c1)])]),(36,.dc 0x8c5cf6d974535260a805)]),(36,.ds 0x126 [(16,.s 0 0x2008408810020 0x320084a0401010081 0x120420290090000c1 [(10,.c 0 0x12040420400010080 0x2088408010400 0x12042089009800081)]),(0,.ds 0x7 [(51,.dc 0x207670b6),(39,.c 0 0x220404080018000a0 0x20200400408000450 0x12240009420400491)])]),(0,.ds 0x7 [(51,.dc 0x207670b6),(39,.c 0 0x3204040c001400080 0x30200000408c00470 0x22400084218104b1)])]),(12,.ds 0x2358359d56d14278841942e [(64,.s 0 0x21242e408010000 0x2000004000d0538 0x1000200b008081431 [(51,.dc 0x19f0a826)]),(4,.dc 0x2318319f49805),(36,.ds 0x126 [(5,.ds 0x8c59f4943d0d405 [(65,.dc 0x20f7b58d4ed2731467)]),(0,.ds 0x7 [(39,.c 0 0x22200400401080508 0x20210008428410000 0x20100010214114c9)])]),(0,.ds 0x7 [(39,.c 0 0x210404421490028 0x20200008408010540 0x220000000214015e9)])]),(19,.ds 0x9a [(41,.ds 0x538420f81f [(36,.ds 0x7b927 [(49,.s 0 0x20020204004100a8 0x200000408c10450 0x22202001000880538 [(64,.c 0 0x10000001000880528 0x10002020008000000 0x202001408810418)])])]),(36,.ds 0x126 [(16,.s 1 0x1001a0890080000c1 0x488008880528 0x100000014008104e9 [(61,.ds 0x1ef [(23,.ds 0xbe [(6,.dc 0x34)])])]),(0,.ds 0x6 [(8,.dc 0x1a74ec42),(3,.ds 0xf81f [(51,.c 0 0x8000408080050 0x12008000000000088 0x12000001418c000d1)])])]),(0,.ds 0x6 [(8,.c 0 0x10200006000c80110 0x1201a08c008400000 0x221a002410810011),(3,.ds 0xf81f [(51,.dc 0x81dee670b7)])])]),(36,.ds 0x126 [(16,.s 0 0x10420401810428 0x200a088408010080 0x2200a0010018005e8 [(64,.c 0 0x2008408810020 0x18420400010508 0x1001a429008000001),(0,.ds 0x7 [(51,.dc 0x678330a81d)])]),(0,.ds 0x7 [(51,.dc 0x81d9c2d842),(39,.ds 0x13b [(6,.c 0 0x10400429000040 0x2200008021000028 0x2200001418800061)])])]),(0,.ds 0x7 [(51,.dc 0x81d9c2d842),(39,.ds 0x13b [(6,.dc 0x7b8ec31037)])])]
private def c9a_40 : Cert := .ds 0x2045c9625553447015 [(51,.s 0 0x805001005212c 0x8000208002013 0x1004004121005101f [(23,.c 0 0x48050000810030 0x10008000208040108 0x10040041208012017),(44,.c 0 0x10048011000003120 0x8100008042018 0x10040101018011017)]),(37,.ds 0x4b86e [(54,.c 1 0x440018040007 0x800550000840520 0x800102010802407),(33,.c 0 0x10000012208800020 0x40201004050a 0x10800440218042007),(59,.dc 0x774e71981f),(0,.ds 0x6 [(8,.dc 0x5192f398df2f8931b46610c05)])]),(54,.s 1 0x2441008042007 0x550000840530 0x200101000812417 [(28,.dc 0x1dc73d7555d353986d1502f),(38,.dc 0x771352186d),(59,.dc 0x77175)]),(59,.ds 0x1dd4946d [(3,.s 1 0x10002045008001008 0x10150200810018 0x10010505200013012 [(28,.c 0 0x45101000200a 0x10810404000002002 0x10010145218000018)]),(28,.c 0 0x510208002132 0x10810440800002002 0x10010105a18000014),(16,.c 0 0x10000015800803122 0x10802144a08000000 0x12501208013106)]),(36,.ds 0x125 [(16,.c 0 0x2510008810026 0x10010400a0001050a 0x10012101a08003005),(13,.ds 0x6e11406 [(33,.c 0 0x200010208802030 0x20040001004250a 0x10000401218040013)]),(0,.c 0 0x10210510800001430 0x10002000a08040108 0x202011218801435)]),(13,.ds 0x6e [(33,.c 0 0x10200014008802020 0x200444010042508 0x10000440218050013),(0,.ds 0x6 [(8,.c 1 0x12140008002011 0x10018850100 0x10000144810052111)])]),(0,.c 0 0x10210414800801430 0x10002100a08040108 0x202150218811435)]
private def c9a_41 : Cert := .s 0 0x820020168214001a0 0x8000c5828403040 0x82812143201013090 [(46,.s 0 0x2040400221803030 0x410038412048 0x284001121041109c [(37,.c 0 0x800410220003020 0x20404020290020c0 0x2840002211c0108c),(49,.s 0 0x800411020813020 0x2040400021410050 0x2842001009003094 [(3,.dc 0x63d7536cc62d06d1943e0941f)])]),(28,.s 0 0x80810146000002086 0x82040082a09000052 0x2840150a1100213c [(36,.ds 0x126 [(44,.ds 0x162 [(7,.dc 0x1b03e)])])]),(3,.ds 0x2e81e [(7,.s 0 0x800051020803002 0x1018022041001a 0x812143208013090 [(38,.c 0 0x2104228010082 0x8000c002041200a 0x802150208803010)]),(67,.s 0 0x80800047000813000 0x80012182200410008 0x812151208003050 [(29,.ds 0xef [(49,.dc 0x875424d0ec36c650cc1f)])]),(1,.ds 0xc [(22,.c 1 0x12140208000018 0x5300000300a 0x10107200403012),(38,.c 0 0x2104021812002 0x28000c022001100a 0x2802110208003050)])]),(23,.ds 0x1ed6d4ba11817 [(1,.c 0 0x2050010a20812032 0x8000450200020c2 0x2052087a080100d4)]),(54,.ds 0x6d417 [(44,.ds 0x1ed59d26 [(1,.c 0 0x40114021410030 0x28000040294000c0 0x2840013000012096)]),(1,.c 0 0x2040054021410030 0x2086029402042 0x2842043000012096)]),(2,.ds 0x17 [(1,.ds 0xd [(44,.c 0 0x110820411032 0x2800000829410040 0x2800017001001016),(52,.dc 0x6992d21065),(12,.c 0 0x14820411032 0x2002082829410040 0x2802053001001016)]),(12,.dc 0x18d3108609815)]),(1,.ds 0xd [(44,.dc 0x1ef589454d9262106e1943f),(52,.dc 0x6992d)])]
private def c9a_42 : Cert := .s 0 0xa001a404201002182 0x20208490008803470 0x80202010a30c5153a [(64,c9a_40),(59,c9a_41),(37,.s 0 0x8001000283144008a 0x80000542008002046 0x55083044352c [(65,.s 0 0x142031842028 0x2050002a09002080 0x22050050a300410a8 [(2,.c 0 0x50012a21840020 0x20000102009000004 0x2050140a38041005),(0,.ds 0x970a806 [(3,.c 1 0x2000040018041089 0x10150220840008 0x2010102231003081)])]),(54,.s 0 0x10030c02127 0x540028042042 0x2040542011c40085 [(67,.c 0 0x80040012020040020 0x80000142008002440 0x40140030c42405),(10,.ds 0x5d057 [(18,.dc 0x6d95337cba2585305c05)])]),(23,.s 0 0x80000410a20840180 0x2000440828000468 0x820000422000425af [(52,.s 0 0x8000001200080052a 0x80000042028002043 0x100400200425ad [(61,.c 0 0x201000002004202a 0x10028002542 0x200001200884002d)])]),(33,.s 0 0x200001200100252a 0x442030442003 0x20000002394004e9 [(67,.c 0 0x80000012208000060 0x80000042030440408 0x238442045),(2,.c 0 0x2000012201000522 0x442028040042 0x2000440231440405)]),(61,.c 0 0x10510020401520 0x2000000838440048 0x200001281004352f),(0,.ds 0x7 [(46,.dc 0x5c8c41b03f)])]),(44,.ds 0x20e58934498c4 [(7,.ds 0x6d4e60f806 [(65,.c 0 0x20040010820042028 0x20000005018003080 0x40105830051099),(1,.ds 0x4d80c [(51,.dc 0x19f514ec2d8960fc2a0941e)])]),(54,.s 0 0x208114009002070 0xa2208004011012500 0x82040011038450050 [(1,.c 0 0x40110020012032 0x2208000029002442 0x2248015011450414),(0,.ds 0x7 [(67,.s 0 0x80248005020442000 0x208014008002470 0x40111020450435 [(28,.dc 0x59d46494e50d826)]),(2,.ds 0x17 [(61,.ds 0x7b5272dc85 [(29,.dc 0xec)])])]),(2,.ds 0x17 [(67,.ds 0x8719b4dc84 [(57,.dc 0x73db651cee394db0cc15)]),(61,.c 0 0x2248014000010130 0x20208005030440440 0x2040101038450014)])]),(2,.s 0 0x420208014821401520 0x104829410051 0x420208101010051417 [(67,.dc 0x21a671463bcb525c2e09805),(61,.ds 0x8c5ee [(65,.c 0 0x105830050024 0x20000010828010000 0x22000015010041015)])]),(61,.s 0 0x208114008000130 0x20208005000403043 0x200010181805301b [(10,.dc 0xec2d053),(29,.ds 0xef [(12,.ds 0x1cd47065 [(3,.c 0 0x20000110008000052 0x2220800400000100a 0x2208015028001051)])])]),(0,.s 0 0x20208014821403420 0x5839440148 0x20208101010053519 [(67,.ds 0x21f [(3,.dc 0x7319c3b8b62586c19c1e)])])]),(54,.ds 0x6d4e6 [(42,.ds 0x155 [(22,.c 0 0x80248014000400180 0x208044008000430 0x42050000402437),(2,.s 1 0x2000018000547 0x40050020850560 0x24a044031050007 [(4,.ds 0x25027 [(29,.ds 0xed [(51,.dc 0x19c)])])]),(0,.s 1 0x2040038010541 0x400100008405e0 0x248044031052081 [(4,.ds 0x87e0c6c59c3b4e711c26 [(70,.c 0 0x40054001042100 0x2004019002080 0x42040010840091)])])]),(61,.s 0 0x420208015030440120 0x42020a080008002047 0x2042005030452017 [(10,.c 1 0x2080008002405 0x15018c40000 0x2485030452007),(46,.c 0 0x40411020c42020 0x2200400028012050 0x2242001010450015),(23,.ds 0xba [(8,.dc 0x2314d046)])]),(2,.s 0 0x248015021c40020 0xa0208404011010542 0x80042481038450106 [(4,.ds 0x19b5cd273b0b425c26 [(0,.s 0 0x80040414021400110 0x2000a084029400000 0x42011018800015 [(18,.c 0 0x20048494001800010 0xa0008481008040100 0x80042011000040115)])]),(0,.ds 0x10c07 [(46,.dc 0x73d7451cec394db3088415c05),(67,.ds 0x18f56ce536cb521405 [(10,.dc 0x21c635474c8b621057)])])]),(36,.ds 0x125 [(16,.c 1 0x40000a0800090004c1 0x20000091008802160 0xa0002401001012183),(0,.ds 0x86806 [(8,.dc 0x31042)])]),(0,.ds 0x6 [(8,.dc 0x13431042),(67,.dc 0x86934)])]),(61,.ds 0x1ed [(22,.s 0 0xa414808000104 0x840580040300b 0x2202001208003437 [(52,.c 0 0x2210000000401030 0x10008400508 0x2200011008003037)]),(29,.s 1 0x1a080208001053 0x9100880016c 0x405a2080101f [(10,.c 0 0x2000414a20801400 0x12484828000000 0x2012001200001407),(65,.dc 0x7b8bb)]),(2,.ds 0x434e605806 [(8,.c 0 0x20a094008000104 0x2218004a00050010 0x2012081a18811015),(36,.ds 0x126 [(49,.c 1 0x2002000008001451 0x11000840466 0x2000401800051017)])]),(0,.ds 0x6 [(8,.c 0 0x2218014a00012110 0x20a084008042000 0x2012081a18811011),(36,.ds 0x126 [(49,.c 1 0x2000808043059 0x420000011800840428 0x420000401000013451),(33,.c 0 0x20208011000802428 0x20208480018042040 0x2000401210050419)])]),(36,.ds 0x126 [(49,.c 0 0x20000411000812142 0x240080805000a 0x22202001008003570),(33,.c 0 0x2000041101004212a 0x20008480008802442 0x2208001210850418)])]),(42,.ds 0x155 [(22,.s 1 0x20020a04000800240c 0x5020000153b 0x200208004a00403017 [(52,.c 0 0x802100400000030b2 0x8000001000800050a 0x200050008403035),(7,.c 0 0x2014a084000a0 0x600208044800400408 0x60020a000208003093)]),(35,.ds 0x21a470ec1b815 [(65,.c 0 0x10829810030 0x20000040820053000 0x20002010018003095),(0,.c 0 0x802000108218015b0 0x40839050040 0x202050010853435)]),(2,.ds 0x15 [(29,.s 0 0xa0000014220801122 0x200044028000450 0xa021a040200001516 [(0,.s 1 0x20001a040008000045 0x200010008801570 0x200044020801415 [(33,.c 0 0x80000004228000150 0x20208014020800420 0x200050208800075)])]),(0,.ds 0x5 [(18,.ds 0x96 [(49,.c 0 0x4a0200044001801430 0x4a0000010008040140 0x202050008001455)])])]),(0,.ds 0x5 [(3,.ds 0x73153378ba24c3e0dc1b [(52,.c 0 0xa02000100090020d0 0x20210040020052008 0x10010038851051),(67,.c 0 0x208054030850008 0x8020a004208000000 0x80002040230053059)]),(18,.ds 0x96 [(49,.c 0 0x202014009802020 0xa02000040010425c0 0x80002040008041091)])])]),(36,.ds 0x125 [(16,.ds 0x8391c2106d1981f05405 [(51,.c 0 0x800080110018030a0 0x8000209002148 0x800000012080110c7),(49,.c 0 0xa0000401001813562 0x8000041080801000a 0x200020110080035c5)]),(35,.s 0 0x20108298000a4 0x20200080821403450 0x80202001018043596 [(0,.s 0 0x802000108018015b0 0x81839440040 0x202011030c43435 [(65,.c 0 0x10029802030 0x20000001820043000 0x20002011018001095)])]),(2,.ds 0x15 [(29,.c 1 0x20001a081008800045 0x200090208001570 0x200401220801417),(0,.ds 0x5 [(18,.ds 0x96 [(49,.c 0 0xa0200410001801430 0xa0000401008040140 0x202011000041535)])])]),(0,.s 0 0xa02084100008035b0 0x20008481038442048 0x202011231c41439 [(52,.ds 0x1a22d447 [(67,.dc 0x21c2dc6d)])])]),(2,.ds 0x15 [(29,.ds 0x20e6351c3b005 [(51,.dc 0x19f508bd198420a826)]),(35,.s 0 0x80000010811c50020 0xa0000000001001553 0x2080818451017 [(57,.c 0 0x80200010001801100 0x80000080809440040 0x202080018801047)]),(0,.ds 0x5 [(18,.dc 0x63496)])]),(0,.ds 0x6 [(8,.c 0 0x208014831452100 0x21a084209002000 0x12000a30c51011),(67,.ds 0x86934 [(52,.c 0 0x80010000030450028 0x80200090008810440 0x200010030c43439)])])]
private def c9a_43 : Cert := .s 0 0x200000314501a8 0x20003008412047 0x2001030300c253f [(59,.ds 0x7b5dd589263149a19c3d0a827 [(64,.s 1 0x800001018000108 0x800102000083032 0x2000301001311a [(2,.ds 0x16 [(8,.ds 0x47 [(4,.c 0 0x10020000000000110 0x10000000008000000 0x820100000000014)])])]),(2,.c 0 0x2060002001491030 0x20001038410142 0x2840103030001116),(54,.c 1 0x20100018082070 0x400010294001c0 0x40103021492032)]),(64,.ds 0x2066d93b1082a [(18,.s 0 0x220100000003430 0x2000300004010f 0x10200003008003417 [(54,.c 1 0x3008042007 0x200100000040530 0x220103000002437)]),(28,.c 1 0x901800010f 0x20108000082538 0x200103010082437),(12,.c 0 0x220100000091430 0x10020008008010108 0x10200003008001437)]),(54,.s 0 0x220100020492430 0x1038410047 0x224010b0110824b7 [(18,.ds 0x1ac5892f318951bc2a [(8,.c 0 0x2260002001000010 0x200102008040100 0x2040101009002015)]),(8,.c 0 0x2060002001490110 0x220108008412004 0x2240103031002015)]),(12,.ds 0x67 [(2,.s 0 0x2220102000491030 0x20001021410541 0x220000b029001015 [(18,.c 0 0x2220002001001430 0x200003009040142 0x2000101000041537),(1,.c 0 0x20100020491050 0x2200008029410420 0x2220003001001476)]),(39,.s 0 0x2220100001490430 0x20001028410043 0x2200009021001593 [(3,.s 1 0x20008008001058 0x109001080089 0x200010214110d1 [(1,.c 0 0x10102148000a 0x2200008008010082 0x22200010214110d8)])]),(61,.c 0 0x201010204d0108 0x2220000008410460 0x22000030200c153b)]),(61,.ds 0x7b842 [(29,.ds 0x4f92e3bc2a [(2,.c 0 0x2010a008000004 0x2220000000000570 0x220000b028000037)]),(39,.c 0 0x220100000492530 0x2020008008410048 0x220010901008241f)]),(39,.ds 0x13b [(6,.c 0 0x20008021010028 0x200100028092040 0x20010901108202f)])]
private def c9a_44 : Cert := .ds 0x1b7 [(28,.s 0 0x122400060010821a0 0xa08106008002404 0x12040901019000087 [(67,.s 0 0x24c904000082020 0x8020800f008002000 0x80044823010000005 [(59,.dc 0x77594595324b0e71b426),(10,.dc 0x21c59d4a4c92c4949f1bc57),(4,.c 1 0xc029018000005 0x48928000080010 0x40805010002015)]),(50,.c 1 0x804021018000007 0x8001200000805b0 0x200105011082437),(39,.c 0 0x12040804001000190 0x1020010c009082420 0x2240901010082437),(41,.ds 0x73d4a36c9f15c450e82f09c0c [(2,.s 1 0x803018000006 0x120009080430 0x400200103000080436 [(8,.s 0 0x12040900001080010 0x10000003009000100 0x2040823010000114 [(57,.dc 0x1cc)])])]),(4,.ds 0x27 [(2,.dc 0x2045f8c409815)])]),(1,.ds 0x1944c8c20580c [(64,.ds 0x2064ed2c49c84 [(2,.c 1 0x80802d008040004 0xa08928000080430 0x200807000050436)]),(22,.ds 0x49cb7 [(61,.s 0 0x4107000480026 0xa0c00a008002402 0x2a48005000402414 [(41,.dc 0x7b9b659d4a494b527c2f09815)])]),(36,.c 1 0x40080c009008040004 0x2001280090824b0 0xa001010200d2436)]),(0,.s 1 0x400004009028000085 0x409080084d0020 0x248807001452085 [(10,.ds 0x12e3b452 [(50,.c 1 0x4001008440085 0x1040014c2400 0x80000101000012485)]),(4,.s 0 0x80048805001440180 0x810c009082010 0x100449010204c2011 [(61,.c 0 0x40204c000000080110 0x40000c00d028440000 0x2040105020442015),(2,.s 0 0x410044804021080010 0x410004108028040100 0x40901008400015 [(51,.c 0 0x900400010214c0100 0x90008100009000004 0x40901028440015),(67,.dc 0x21f5952636cb625827)])]),(8,.dc 0x1b12d847)]),(36,.s 0 0x90004100008000184 0x10a0c028001082430 0x2401010294c2434 [(16,.s 0 0x80004108008090020 0x80808020000012504 0x1084c029009002084 [(61,.c 0 0x40204c100000090020 0x40000c001008000500 0x2840029000012504)]),(61,.c 1 0x808029008440004 0xa08128000082530 0x4002041010204c2434)]),(2,.ds 0x16 [(50,.c 1 0x804020008050004 0x80a001000000c0530 0x200124001490434)])]
private def c9a_45 : Cert := .s 0 0x9000400e829400180 0x12808824831450008 0x220490a0180d2438 [(65,.s 1 0x24808838050008 0x2000128008081031 0x2000026831053019 [(2,.ds 0x11d3b416 [(37,.ds 0x12f [(41,.c 0 0x120031081020 0x22040800021040000 0x2040822018041004),(54,.dc 0x835e959d2e3bce230c9f25c06)]),(36,.ds 0x126 [(16,.c 0 0x2064100801080020 0x20024009008001000 0x22040021801011005),(54,.s 0 0x641000200c0020 0x2024028009000011 0x220400210210c0015 [(28,.dc 0xe731826)])]),(54,.ds 0x1b7 [(41,.c 0 0x4100029080030 0x22044800020040000 0x2040920018050014),(0,.ds 0x6 [(18,.c 0 0x2064804001040020 0x20024000008000010 0x2040900008040015)])])]),(7,.ds 0x1b639c3f [(4,.s 0 0x20024825000001080 0x640088280c0008 0x200409018200c3019 [(28,.s 1 0x908018002011 0x40029008080088 0x60105800082019 [(50,.c 0 0x20044004000082008 0x20000120808002010 0x44101018000099)])]),(36,.c 0 0x64100820050028 0x20024009008082000 0x200400218300d3089)]),(36,.s 0 0x241008300d0028 0x2064008009000010 0x22040001831053018 [(41,.ds 0x14f [(54,.c 1 0x20004100008082030 0x20000021011040000 0x1010300d2030)]),(0,.ds 0x7 [(54,.c 1 0x24108008010011 0x90390c0020 0x20000101030052011)])]),(54,.ds 0x1b6 [(28,.dc 0x658e2)])]),(53,c9a_43),(6,.s 0 0x907011083023 0x200a08006009002044 0x200a4880183005100f [(39,.s 0 0x200104821092024 0x801838011043 0x224090901000300f [(67,.ds 0x21c [(29,.c 0 0x80040004820000028 0x80200108008000004 0x24090182000104d),(35,.c 0 0x80000801800001040 0x200108808082020 0x200901010093065)])]),(41,.s 0 0x82000022011091022 0x8004000302805004a 0x224012103004300c [(50,.c 1 0x412000805004c 0x80000021011081062 0x8020010101005300e),(47,.dc 0x5f94a27c2e)]),(50,.ds 0x7b5cc65927 [(28,.s 0 0xa04104001082024 0x2044000808000048 0x2a4010181000200f [(67,.ds 0x21d [(0,.c 0 0x80044004800000008 0x200104808082060 0x24410101008202d)])]),(67,.c 1 0x410080804200d 0x400058000c1068 0x80040101000013045)]),(67,.ds 0x8706f [(38,.c 0 0x80040804000081000 0x80000000038050048 0x84090003005300d)]),(61,.c 0 0x2481068200d2028 0x2a08006008003040 0x284000183005100f)]),(54,c9a_44),(1,.s 0 0x1010304d002e 0xa08008028013402 0x12a0802581144348c [(37,.ds 0x17f4b06c [(29,.c 0 0x2800900020001022 0x2082000040a 0x2800822808001084)]),(50,.ds 0x194 [(16,.dc 0x49c86),(4,.c 0 0x4100009080012 0x200402481044108a 0x202800125018003094)]),(4,.ds 0x17f1b027 [(51,.ds 0x19d [(64,.c 0 0x8900000083012 0x10008000008002000 0x1000080101004101e)]),(59,.c 0 0x10000104821483012 0x12000804839400008 0x280080101000309e)]),(47,.ds 0x17e [(2,.c 0 0x10200904821481420 0x1080802c829400000 0xa08828010051426)])]),(36,.ds 0x49c17 [(16,.s 1 0x600804009008000508 0x1280000901ad 0x600808021001012485 [(35,.s 0 0x80800100801010085 0x10004008808011020 0x10804101000083525 [(61,.c 0 0x2000100800091420 0x4008808010100 0x2804009000003525)]),(12,.ds 0x66 [(69,.dc 0x22987605)])]),(61,.s 0 0xa0c100000082124 0x200c028008001011 0x2a0012103044301d [(10,.dc 0x5894d4991f3b0971985605405),(35,.ds 0x11c [(50,.c 1 0x4001018440105 0x1000000c3130 0x1810403035)])]),(0,.s 0 0x490004008029000084 0x4102041008204c2438 0x2001090180834b5 [(51,.s 0 0x900001010314c0028 0x90008000009000084 0x800103044309d [(8,.dc 0x2d046)]),(8,.c 0 0x10200100821483010 0x10004008829440100 0x204001018003015)]),(12,.ds 0x67 [(3,.c 0 0x90004001021440088 0x1080c028028001000 0xa081210004c1018),(18,.c 0 0x902040000010014b0 0x1000c021800040100 0x200101008041534),(2,.ds 0x16 [(50,.c 0 0x80204000001080530 0x804021800401000 0xa00101009081434)])])]),(2,.ds 0x16 [(50,.s 1 0x4000018050504 0x120000081531 0x24811451015 [(67,.ds 0x87d4e470b425006 [(10,.dc 0x21947457)])]),(0,.ds 0x7 [(18,.c 0 0x82208806001001530 0x10208006809040000 0x12000900008001435),(12,.c 0 0x92200804821401530 0x1000800e829480000 0x2208902000091435)]),(12,.c 0 0x12200904821481430 0x9080802c821450100 0x82200802008051534)]),(0,.ds 0x7 [(18,.c 0 0x80208106009002180 0x2208806801042438 0x12004900008001431),(3,.s 0 0x490004800031410088 0x41220c00e028001000 0x2208906010413019 [(19,.ds 0x2683f [(67,.c 0 0x20c10e008080000 0x80208006000410018 0x80004808018011011)])]),(12,.c 0 0x902001048214805a0 0x1000c00e829401000 0x220c90a000091431)]),(12,.ds 0x67 [(16,.c 0 0x90004100008090020 0x8000802c801010188 0x1280c824809001480),(18,.c 0 0x8000c102008000180 0x1000c026801040008 0x12200924009001430),(3,.dc 0x1cf09c1d)])]
private def c9a_46 : Cert := .s 0 0x220a18424020012482 0xc01830c5100b 0x220a0e88b018803401 [(53,.s 0 0x20a20000200411480 0x2208a008412003 0x20a0204223004342b [(4,.s 0 0x20020000010c02082 0x200400c90280c200a 0x60041230cc1019 [(49,.c 0 0x20060041020c80008 0x20802000008440080 0x4204102808309b),(59,.c 0 0x20001030c0200a 0x800080228003082 0x840041210c81098)]),(54,.s 0 0x22002000c100a1 0x20a20088008412400 0x20a420430200c2481 [(28,.c 1 0x2008b018000081 0xa000c8008080420 0x20a00043000002483),(1,.ds 0x1de7398f4bc0f [(10,.c 0 0x22082020892002 0x48028010482 0x4208b0084c2080)])]),(23,.ds 0x2f89d [(65,.c 0 0x220020088100a0 0x200200082000d0008 0x20002043228082081),(36,.s 0 0x2000002085200a 0x200088208082422 0xa000012200d04a9 [(49,.c 0 0x220000080900a0 0xa20000000850408 0xa02001028802483)]),(33,.c 0 0x20082028810002 0x2000480200d242a 0xa000c22080824a1)]),(19,.c 0 0x2200a0084900a0 0x20a200c0200410408 0x20a0200b218001483),(36,.ds 0x125 [(5,.c 0 0x20000030452022 0x20800089028003002 0x20822001210451081)])]),(54,.s 0 0x4e4020892022 0x2080a40a028010482 0x428cb0084c20a0 [(57,.c 1 0x6809018c40001 0x400e80000c0080 0x40cc1030c82003),(50,.s 1 0x8040400080c2430 0x800024010450081 0x20000440010492433 [(23,.ds 0x49cbf [(16,.dc 0x83085)]),(36,.ds 0x127 [(16,.dc 0x83085)])]),(28,.s 0 0x420008464000082430 0x42004808b008000080 0x408430100824b3 [(59,.c 0 0x4050100820a2 0x800cc0008002002 0x840843010000090)]),(4,.ds 0x26 [(43,.c 0 0x400250200c2080 0x400800080028802000 0x4008408010008c0013),(0,.c 0 0x20048445020082000 0x2000a008008442080 0x42849028800091)]),(0,.c 0 0x200484840200d2020 0x2000a4ca008002480 0x4280b028c50081)]),(33,.ds 0x8a553438b7 [(51,.c 0 0x80400200c20a8 0x8801018c02000 0x841230cd003b),(5,.ds 0x1db2782e [(65,.ds 0x82c96 [(13,.c 0 0x20000841010842020 0x2000402a008002000 0x4843218050081),(42,.c 0 0x2000400a008800020 0x200000402200c0000 0x402a238090081)]),(13,.c 0 0x4c22010c00022 0x408a208050082 0x800841210c520a1)]),(4,.ds 0x9e1b026 [(59,.dc 0x76c1f),(65,.c 0 0x20000065030042088 0x20000008208082010 0x48412308c0019)]),(19,.ds 0x9e [(59,.dc 0x76c1f)]),(13,.ds 0x6c [(16,.c 0 0x200044ac008002082 0x2000044020001240a 0x804889208810001)])]),(4,.s 0 0x1c0a4830440088 0x80c8c9008001001 0x800c418304c301b [(65,.c 1 0x6809018841009 0x1006c0000c2098 0x841830883011),(49,.c 0 0x2404028082082 0x80084182044200a 0x802861008801091),(23,.ds 0xbf [(42,.c 0 0x14004028080082 0x80c02882084000a 0x808068008802091)])]),(5,.s 0 0x200104008204d2022 0x2080e4aa008002002 0x1608b838451081 [(42,.ds 0x54d4d [(51,.dc 0x679573b0db2f4b525c871983e),(23,.dc 0xba27885)]),(23,.s 0 0x800801020882023 0xe4aa828002002 0x81688b008850081 [(65,.ds 0x20c [(29,.c 0 0x20010020820800020 0x2000200a008000080 0x12823820000081)])]),(47,.dc 0x6717d5714e4ec930fc0d)]),(42,.s 0 0x20010064030012083 0x420a08000800c4340a 0x400a0e04a038811401 [(19,.s 0 0x10064010011083 0x600a80841000a 0x22020e04a018081401 [(59,.c 0 0x16006008090002 0x42810c1000a 0x806000818c01080),(23,.c 0 0x20208064000880408 0x20218008808010080 0x1604280009048b)])]),(19,.ds 0x9e [(59,.c 0 0x16486008090002 0x80000280041008a 0x806881018801080)])]
private def c9a_47 : Cert := .s 0 0x90060e45021440000 0x3080e08e029400400 0x468eb018050005 [(57,.ds 0x730bd2d46c10c33 [(64,.s 1 0x20849018000005 0x4280088c0102 0x2004410100c2107 [(49,.ds 0x6ad8a [(47,.dc 0x73d7f5cd4e368be26c9410c0d)])]),(29,.s 0 0x224a0020800007 0x2200e48028000002 0x2242ac1000000045 [(67,.c 0 0x80240040020000000 0x2020a8008000044 0x428c9028800005),(8,.c 0 0x2260a60000800000 0x200089028000100 0x2042a41020000105)]),(61,.c 1 0x6009018c40105 0x604a80000c0140 0x40081010c82047),(19,.ds 0x9e [(47,.dc 0x87d5b36c9a1080f),(1,.dc 0x16c52cba2cc0d)]),(1,.dc 0x5b95b529252e8b32540d)]),(8,.ds 0x26842 [(45,.ds 0x16e52d252f4b52186c [(4,.ds 0x26 [(18,.dc 0x8d19c529322e8931b443)])]),(53,.s 0 0x10022082021c02005 0x100000090294c0100 0x20420c30000d2115 [(28,.c 0 0x12040002001080110 0x10020088019000000 0x2860043010002015),(59,.dc 0x1de63d5b4bd26)]),(61,.s 0 0x80c0a2000082105 0xc08f038440000 0x2840025030452015 [(49,.s 0 0x2040024020c10010 0x10284c0100 0x20420010000d2115 [(59,.dc 0x7758f49484)]),(23,.c 0 0x204c026000810010 0xc08a0280c0100 0x28400010200d2115)]),(13,.s 0 0x80c067000802001 0xe08a018000100 0x842841010452101 [(64,.c 1 0x802848008050011 0x80002d010840100 0x8843010012111),(4,.c 1 0x6809018c40101 0x4006c000040110 0x488c1010c02011)]),(23,.s 0 0x4100040250208c0100 0x41080e08a028000004 0x428c30080d0114 [(0,.s 0 0x410044844020810010 0x4100040090280c0100 0x428c30000d0115 [(51,.dc 0x66d2537cbd2689610827)])]),(4,.ds 0x25 [(28,.dc 0x15552d3b49426),(2,.ds 0x17 [(50,.dc 0x77555529324949e24c4309815)])])]),(6,.s 1 0x40004c0610200c0040 0x202e009800064 0x8006264b0280d0004 [(47,.s 0 0x80040424021890002 0x8000a40a008012046 0x4a80a0310c2024 [(59,.c 1 0x2002038002044 0x800804009880060 0x80802c02000812006),(0,.dc 0x308960a805)]),(28,.s 0 0x80060647001082000 0x80802e009002040 0x40041018080047 [(50,.c 0 0x80044404001080022 0x82000420018000042 0x2844061010002005),(61,.c 0 0x206840e000080020 0x828420008002040 0x284002b010002007),(5,.s 0 0x80060603001080020 0x80828428008002044 0x84802b010082007 [(42,.c 1 0x400028040018000045 0x800028009082060 0x8080006a010002007)])]),(13,.s 0 0x2642e008802002 0x808401000002043 0x204624b008050041 [(67,.c 0 0x80040047000850020 0x8000e00a008010040 0x84e069000042001),(5,.ds 0x52c2a [(53,.c 0 0x60041000850020 0x2820008008010040 0x284204b000042003)])]),(1,.ds 0x6a80d [(45,.c 0 0x402050208d0020 0x808228008010040 0x420030280c0046)]),(0,.ds 0x1b16a974550940d806 [(29,.c 0 0x80060645020800020 0x82028608008000040 0x204a04b020000005),(19,.c 0 0x82060644000090020 0x8002e608008010040 0x204e04b000800005)])]),(4,.s 1 0x204eac8008000010 0x284ad010440004 0x2040a41031442014 [(59,.ds 0x771755513730cbf26c0d [(43,.c 0 0x80060000021082012 0x2800880028002002 0x2840805011880014),(53,.dc 0x1e93189e)]),(19,.ds 0x2fc9b03407 [(53,.c 0 0x300600c0000c80010 0x32002088008400000 0x2042049010080017),(41,.ds 0x14c [(43,.c 0 0x82040800000080012 0x800000a0008000002 0x2040821010800014)])]),(1,.ds 0x2ec0d [(24,.c 0 0x64824000000012 0xe088009000002 0x4a849011040014)]),(23,.ds 0x5d4bb [(0,.ds 0x7 [(18,.dc 0x19d57494)])]),(0,.ds 0x7 [(18,.ds 0x67494 [(43,.c 0 0x82060804001000010 0x20084008040000 0x2040881008002015)])])]),(61,.s 0 0x2002648e008802002 0x22808420010012403 0x20460ab038450001 [(19,.ds 0x9d [(22,.s 1 0x400808021000400405 0x602e008480020 0x80640b008000007 [(53,.c 0 0x2060000000480020 0x822008008400400 0x204200b008000007)]),(5,.s 1 0x42082e08a008000000 0x20808020010880025 0x64aa018810007 [(36,.ds 0x127 [(41,.c 0 0x22040000000090022 0x200060a0008000002 0x2046081018810004)])]),(2,.ds 0x16 [(50,.c 0 0x2044404000090002 0x20804001008000402 0x22840021010810405)])]),(5,.ds 0x2a [(53,.ds 0x20b7b5ac49cef2d0850580f [(13,.c 1 0x80200b008040003 0x820008010c50020 0x20020083010412003)]),(2,.ds 0x16 [(50,.c 0 0x22040400000050022 0x20804420008000002 0x2044001018c50005)])]),(2,.c 0 0x206042c020050002 0x2080e082028010402 0x204608b018c40005)]),(1,.s 0 0x100262ae009800000 0x10808201021082402 0x4688b0284d2002 [(28,.s 1 0x1002caa8018000000 0x40080806d001080420 0x4108042c3008002402 [(2,.ds 0x20165416 [(45,.c 0 0x40201000080022 0x808024010000402 0x4002f018080004)])]),(42,.ds 0x815574ecec31493210570bc0c [(51,.c 0 0x10040000021482022 0x40028052002 0x10048040000c50004),(2,.ds 0x16 [(50,.dc 0x19430885)])]),(5,.s 0 0x24201021882022 0x82e2aa008000004 0x4288b0284d2006 [(64,.c 1 0x80a02b008800004 0x8288280000d0020 0x20803000852006)]),(2,.ds 0x16 [(50,.dc 0x650c2)])]),(5,.s 0 0x8002e682001082020 0xc0aa038410001 0x428610314d2021 [(64,.s 1 0xa849018040000 0x800028008082025 0x820c61010052005 [(37,.dc 0x6a97a5d92d2fc6d),(23,.dc 0x1de67d745513f368be25006)]),(65,.ds 0x82dac5b13e4b8de308ba0a816 [(13,.ds 0x1962106f [(28,.dc 0x831b66bd6a394db1b005)]),(19,.c 0 0x60a41000090020 0x2002620a008010000 0x4686b018800005)]),(59,.s 0 0x80026682008800020 0x80820641021082000 0x46883029492000 [(28,.c 0 0x448c3001080020 0x80024682018000000 0x80860e41010002004),(2,.c 0 0x80020e01001c90020 0x80864640020010000 0x46883028c00004)]),(23,.s 0 0x80024e20000810020 0x8000a28a008012004 0x4e8cb0208c2024 [(0,.c 0 0x800606410208d0020 0x8002a68a008012004 0x4e8cb0200c2005)]),(2,.ds 0x17 [(29,.c 0 0x80060e41000000020 0x8002a68a008000004 0x4a8eb020000005)])]),(13,.ds 0x2d46c [(64,.c 1 0x802848018050001 0x82042d000840400 0x8843010812401),(23,.dc 0x871745b14a4c92d494ba2186d)]),(19,.ds 0x9e [(47,.dc 0x234871322f4b526886),(23,.c 0 0x80060665000890000 0xa080a60a008010404 0x100460cb008080005)]),(23,.c 0 0x80060e65000850000 0xa080a68a008010404 0x100468cb028040005)]
private def c9a_48 : Cert := .ds 0x5f86d [(51,.s 0 0x8000221882120 0x800001945204c 0x8002304d113f [(64,.c 0 0x8800000883030 0x10008000208042108 0x10000800218811037),(67,.dc 0x868bd)]),(5,.s 0 0x9001242a001002006 0x90000080a29450040 0x280aa30c53026 [(65,.dc 0x831a752d1b378c22686c0a805),(59,.s 0 0x810400a21490000 0x2082828412046 0x802802211803026 [(64,.c 0 0x10c00810891020 0x10800000a08010000 0x10002802218803026),(67,.ds 0x871a74b11f43cef2dc6e0a816 [(49,.c 0 0x800800020883020 0x80000000820412040 0x80802800008811004)])]),(19,.c 0 0x8000248a008090026 0x90010420a00410042 0x1001288a218801005),(0,.ds 0x6 [(39,.c 0 0x80000c00021803020 0x10010408a28002040 0x10010800a10c11065)])]),(4,.ds 0x13b2f89d09806 [(65,.c 0 0x2000202401180200c 0x20010008a280c2000 0x12800a300c101d),(59,.s 0 0x90800c04820c01100 0x1000208483840000c 0x81280001188301c [(33,.dc 0x879dd5fd0e310bf268260540e),(1,.c 0 0x10010004821483012 0x10800880828c00000 0x80280001080301e)]),(33,.ds 0x10d3b417 [(13,.c 0 0x100004a4008002002 0x8000000820004211a 0x90000880218c00011)]),(2,.c 0 0x1001208c029480004 0x90000420830440102 0x80002888018841117)]),(23,.ds 0x830be [(0,.ds 0x9a05405 [(8,.dc 0x4ed1c43c47),(39,.ds 0x13b [(6,.c 0 0x8020040c00080200c 0x210004a28082040 0x10808a2089000d),(33,.dc 0x8d22e5fd0d3b4bf2146e15c16)]),(33,.ds 0x10f [(3,.c 0 0xa0000c00000850008 0xa0200486008082040 0x102008062200d2009)])]),(19,.s 0 0x8001248e008090006 0xb000000220001054a 0x30a02888208800044 [(35,.dc 0x82d1f),(41,.c 0 0x4b0002020200880102 0x6b0200880008000440 0x20020280220009050e)]),(33,.ds 0x10f11c15 [(3,.ds 0x740f [(13,.c 0 0x20a008a6000802000 0x8000048a00005200a 0xb0a00c00208010042)])]),(2,.dc 0x87e0b5751c3b0dd14c430540f)]),(33,.s 0 0x220a00c06001082400 0x2a031452109 0x230a00820238410441 [(43,.s 0 0x800024021092005 0x880028010408 0x8080082020004250f [(57,.c 0 0x802000002210c0102 0x200880018000008 0x8202300c210f),(28,.c 0 0x80000004201080502 0x8000088001800000a 0x80082021000250d)]),(67,.ds 0x21c [(13,.c 0 0x80200006208002040 0x200a0080e000042408 0x200800820218410441),(2,.ds 0x17 [(29,.c 0 0x80000004228000040 0x200a0082c020000400 0x200200802208000445)])]),(1,.ds 0x3080c [(2,.c 0 0x10a00004221080400 0x10000820030450042 0xa0080a218050406)]),(2,.ds 0x17 [(29,.dc 0x14a4bcec)])]),(19,.s 0 0x90010424800490102 0x8000208a00801004e 0x30a128ae80040140c [(28,.s 0 0x90010486008080042 0xa0a0080a00000050a 0x30a008a0018000445 [(35,.c 0 0x30a00800800080400 0x9000008a808000140 0xa0a0080a010000507)]),(0,.ds 0x13b0d807 [(3,.c 0 0x21240e008090000 0xb0200082000410008 0xb0002808008001041)])]),(0,.ds 0x13b1183605405 [(57,.s 0 0x8020240800100210c 0x210080829442040 0x1280883044100d [(64,.c 0 0x10210c00800001000 0x10000008818040108 0x20280001004310d)])]),(2,.c 0 0x10a10c24821401000 0xb0000000831450542 0x80a0288a018051006)]
private def c9a_49 : Cert := .s 1 0xe088208001013 0x384ad000080108 0x10000001a0048111b [(45,.ds 0x16d5311c2fcb726c17 [(39,.c 0 0x10204808080010 0x20000008a0000110a 0x20000201208c01017),(8,.ds 0x4dc43 [(52,.c 0 0x200000481110 0x10000008400000 0x810201000801015)])]),(42,.ds 0x157 [(8,.s 0 0x2e00c808080100 0x10838044a00400000 0x10016028208c01011 [(2,.ds 0x16 [(50,.dc 0x1a265d32438b519c4709815)])]),(23,.ds 0x1ad6755453d3f2fc9b07017 [(64,.ds 0x805df [(69,.c 0 0x10020024a08800010 0x10000048800080008 0x40208080017)])]),(2,.dc 0x22f805dc6b54c26c17)]),(61,.ds 0x1ee [(1,.s 0 0x3e004800080002 0x28089808c0000c 0x2006001200c0101e [(41,.dc 0x1945350e),(59,.c 1 0x6081008c0000c 0x10084200481012 0x20001a0080101e)]),(23,.s 0 0x3e4a4000080108 0x80c089008800005 0x2802001a0088011d [(65,.c 1 0x600900800000d 0x3002ca00880018 0x20010001a00080015)]),(2,.s 0 0x2020000a00481111 0x20826088808400000 0x201e4ac208001015 [(36,.ds 0x20d66d7252d25 [(52,.dc 0x1dd68843)])])]),(23,.s 0 0x30810085000880005 0x3000e4a8800000108 0x80600920880011d [(53,.c 0 0x30020080008800010 0x3000208820008010a 0x802001208080017),(1,.c 0 0x10010004a00080012 0x1080e0a8808000000 0x608120880001e)]),(2,.s 0 0x10030424a00401013 0x30808009800480100 0x20002081208081117 [(50,.c 0 0x14404008080010 0x20004020a00401102 0x20800001208001117)])]
private def c9a_50 : Cert := .s 0 0x10030624800090160 0x2082e688008010400 0x100160aca08001043 [(42,.s 0 0x38024800090124 0x30820040a00011440 0x3001e02c208001044 [(0,.ds 0x7 [(65,.c 0 0x3400c800891020 0x20022000a08010000 0x6048208801025),(23,.ds 0xbe [(52,.c 0 0x410014000000880020 0x410004008008000540 0x10048008090005)])]),(1,.ds 0x6b9a76594f4dd1f2f8660540c [(33,.c 0 0x1002c004208080060 0x82c068000800400 0x10000028208810046)]),(23,.ds 0xbe [(52,.c 0 0x430800040000080520 0x430004008008800040 0x814048000810404)])]),(61,.ds 0x1ed6b80c [(23,.s 0 0x820401000890125 0x20026488008010440 0x281e0ad808800005 [(1,.ds 0xc [(53,.c 0 0x20000200890442 0x2002088008010022 0x202802001200080464),(33,.c 0 0x2004004200090022 0x600004081008000442 0x602808029200810404)]),(33,.c 0 0x2c424000810024 0x2002c089008080540 0x22800421200090545)]),(36,.s 0 0x203c4a0200001420 0xc088008010007 0x22000001200091567 [(59,.c 0 0x2830400a00091000 0x26080808010160 0x2806001200001126),(49,.c 0 0x20020401800091560 0x2020420808010000 0x22002021000001447),(35,.c 0 0x20004001000081560 0x2004088808000000 0x22000001800011447)]),(2,.ds 0x17 [(50,.c 0 0x4004008080026 0x20014420800010542 0x2810420a08011005)])]),(36,.ds 0x125 [(33,.dc 0x83a0752d3b438ba2785611815),(23,.ds 0x2f415 [(1,.ds 0xc [(53,.dc 0x1dd578de0cc0f),(45,.c 0 0x400800201000810422 0x200018020800090042 0x60081a009008880404)])]),(2,.ds 0x15 [(12,.ds 0x66 [(52,.c 0 0x20010000000091542 0x10004288008010022 0x30804201000001565),(35,.dc 0x83a076356f4ed2647056)])])]),(23,.ds 0x2f415 [(1,.c 0 0x30024a00890042 0x1080c200000010422 0x10016288a08080064),(33,.dc 0x5353543806)]),(2,.ds 0x17 [(50,.c 0 0x20804000200081520 0x14424808000040 0x20810424a00011407)])]
private def c9a_51 : Cert := .s 0 0x3000608a000480122 0x32a002c0008401440 0x2a3e66e800001402 [(67,.s 0 0x80a10044000091400 0x80008021810c1000c 0xa060cb018c0140c [(4,.ds 0x9806 [(59,.c 0 0x80010004a00081010 0x8060c0808000000 0x80006081218c0101c),(33,.c 0 0x8000c004200080010 0xc0c9008000008 0x80000061210c0001d)]),(5,.s 0 0x80000003010891021 0x8081802aa00410040 0x16081a18c01041 [(42,.ds 0x156 [(23,.c 0 0x80010002a00890060 0x8080e02a008010000 0x16040a08080045),(2,.ds 0x15 [(50,.c 1 0x4060818410045 0x10020a00481060 0x80000040210011025)])]),(2,.ds 0x15 [(50,.dc 0x21e77594534db2f4870cc05)])]),(6,.ds 0x33 [(51,.c 0 0x80008000000091000 0x80000040208010048 0x8001218801045),(33,.c 1 0x404901800000d 0x2c200880048 0x80000043210090045),(0,.c 1 0x6041818001041 0x1000c80088004c 0x8000004b01081100d)]),(33,.ds 0x10e [(0,.c 0 0x80208006200090000 0x20c0ce008000408 0x80004089218c10005),(42,.ds 0x15353c1b [(51,.dc 0x19f394de2f4b507415)])]),(0,.c 0 0x80218006000891400 0x8000608a808410008 0x20e0c9018801405)]),(28,.s 0 0x420238425010000007 0x432208288008000028 0x1200020121008056f [(35,.s 0 0x43000408a008080120 0x432200240800000450 0x22042cb018000417 [(59,.dc 0x1df6516c57026)]),(37,.ds 0x231835564b00c [(59,.ds 0x77c330b41e [(64,.dc 0x76d53438e537c9e1182e07415)])]),(50,.s 0 0x2001440400008012a 0x22a00400208000442 0x2a0404121000052d [(41,.c 0 0x2204020200000432 0x20004000008080142 0x2220004121008053c),(4,.dc 0x82ddd65172438e7378430981f)]),(59,.s 0 0x10030604200080012 0x108002c1008000044 0x80004121008013e [(61,.c 1 0x3008101800004c 0x80208080172 0x40521000001e)]),(4,.ds 0x1560940d [(8,.c 0 0x12010200200080110 0x100282ac008000000 0x2038065210000015)]),(42,.c 0 0x430238024208000040 0x420208048000080528 0x10000040218080467)]),(4,c9a_49),(3,.s 0 0x81c426000881001 0x3000c08a208400040 0x32800260200c11049 [(49,.c 1 0x12002200008401041 0x20065000c80048 0x1200064100009100b),(53,.s 0 0x2a20042000811001 0x2020008300049000a 0x32800041208081043 [(39,.ds 0x13b [(22,.c 0 0x20000208480000 0x202220048000400008 0x202200041208001003)])]),(57,.s 1 0x100040c0208400049 0x104e8000881008 0x10200228200c01041 [(1,.c 0 0x402100088000a 0x10014088208400042 0x12210241200481048),(36,.c 0 0x10014601000c80008 0x12204288208000000 0x2200021200c01049)]),(36,.ds 0x126 [(41,.c 0 0x4220008810002 0x2000008100049004a 0x32004201208081040),(1,.c 0 0x10014201000c80008 0x10004280208010042 0x2808009200c1100a)]),(1,.dc 0x6780c)]),(16,c9a_50),(33,.s 0 0x620a2c200000080520 0x2428f008800004 0x630a08007200c00445 [(46,.c 0 0x10004402208080040 0x2a0400a000000420 0x12200001208c00465),(41,.ds 0x8c60d7b96e5594f4b00c [(36,.dc 0x2298116c4950e2dc330540d)]),(42,.s 1 0x10004040208400441 0x804a000880524 0x1002800e200c00045 [(1,.c 0 0x10024006200c00022 0x204042008080442 0x10a08048200480424)]),(1,.ds 0x8c6297b99b5b9324b0dd2dc0c [(53,.c 0 0x10220000200c80420 0x12800088008400040 0x2a0000b200080426)]),(61,.c 0 0x2a28004200080120 0x2002c08e008000440 0x2a0408b208c00005)]),(23,.s 0 0x202a28644800080520 0x2002e48e808000040 0x202a0626a008800405 [(52,.dc 0x8d20c811dd6892536c470b80f),(64,.s 0 0x240a008080126 0x10800441000000403 0x1002a02f808800005 [(57,.c 0 0x10022420800080102 0x10200048808000000 0x202041000880107)]),(1,.c 0 0x602a2c244000800420 0x40002c021800080042 0x202a022cb008080406),(36,.ds 0x125 [(41,.dc 0x20c5714b)])]),(36,.s 0 0x12a3c620000001400 0x10006288808400044 0x22a0a089008081506 [(0,.s 0 0x2e488808080120 0x22228600800401440 0x2206289008001405 [(64,.c 0 0x10238400800001400 0x10002008808080120 0x20a001000081525),(52,.dc 0x688b410c2f)]),(5,.ds 0x2e [(51,.dc 0x20667d6e36cb52682a0540c),(59,.c 0 0x12030600800481020 0x26080808400042 0x12806201000001026)])]),(0,.ds 0x6 [(39,.c 0 0x32200640000481520 0x3003000c808400040 0x2230244800001465),(2,.ds 0x16 [(50,.c 0 0x2210444800481020 0x20004000808400540 0x2204040008001025)])]),(2,.ds 0x16 [(50,.dc 0x839945d8b5)])]
private def c9a_52 : Cert := .s 0 0x9000428a008800020 0xb0a00240000002544 0xa140ca028052004 [(4,.s 0 0x410014000020802004 0x4b0004089028000102 0xa2010241000002117 [(59,.c 0 0x82010000020002112 0x100042c002800200a 0x12814201008800014),(18,.c 0 0xa2010000000800012 0xb000428000804010a 0x120142c1008002015),(3,.c 0 0xb0004200008800002 0xa201008800000001a 0x12014241028002011)]),(3,.s 0 0x2021408a008002000 0xb2200240000042008 0x9280428b008800001 [(29,.c 0 0xa001000a00080000a 0xa2a00280008000042 0x2a0024b020800009),(16,.s 1 0x14088008002048 0x28002c8000800009 0x2810240000012043 [(36,.c 0 0x8001400800081000a 0xa0800081008012042 0x32804209000802009)]),(1,.s 0 0x10010000000802042 0x2a0024000004200a 0x12a1428a008000040 [(36,.c 0 0x12014208000040008 0x410a04280008800040 0x402a0000900084200a)]),(6,.dc 0x1554b0db2f8970cc1e)]),(1,.ds 0x7bd6f3b0db1b0570540c [(64,.dc 0x8193b4b126),(36,.dc 0x6515b4ed261b836)]),(61,.s 1 0x400014088028040004 0x20000089008802560 0x20010003000052544 [(0,.s 0 0x400014000020840024 0x420004089028002540 0x22010003000052545 [(57,.c 0 0x2210008000042000 0x204080028002140 0x2004009020840105)])]),(36,.ds 0x49c07 [(57,.c 0 0x10214200000800004 0x90004288008040140 0x80200009020842105)]),(0,.ds 0x7 [(57,.c 0 0x10214200000800004 0x90004288008040140 0x80200048020842105)])]
private def c9a_53 : Cert := .s 0 0x2020664020810432 0x648a02805010a 0x22a0e2c2008002434 [(52,c9a_52),(64,.s 1 0x10008008208040508 0x2202e00084210f 0x10002402a08012007 [(5,.c 0 0x10020400a08810020 0x828469800050000 0x10002043208042007),(4,.c 1 0x200820804011b 0x20082006d00084210c 0x200808441a00002017),(36,.ds 0x127 [(49,.c 1 0x200100804210f 0xa20020000840508 0xa00401800012407)]),(42,.ds 0x154 [(39,.c 0 0x10020004a08810000 0x200200048800010508 0x210200040208002407),(8,.c 0 0x10200002208010100 0xa28066800850000 0x1002a024a08802005)])]),(67,.s 0 0x8000608e008810020 0x8000006380005004c 0x200a0e0c900804240c [(4,.s 0 0x80c0a4000802005 0xc0c9028040008 0x8080004122004201d [(49,.c 0 0x24028802010 0x80002000820042008 0x80802041008000015),(35,.c 0 0x80000000820800010 0x804088828040000 0x800040c1008002015)]),(29,.ds 0x3bc16 [(0,.ds 0x7 [(3,.c 0 0x208006208800040 0x8020a08e000000008 0x80002041228000041),(33,.c 0 0x80208006200000440 0x2080ce028000020 0x41220800465)]),(33,.dc 0x2297395b5353d438db15815)]),(0,.s 0 0x20e00e000800028 0x80208080208050040 0x8000604b20005200d [(10,.c 0 0x80000006a00850000 0x8000608a008010400 0x60c9a08042005),(35,.dc 0x21e65d8f57d2c46cdf25884)]),(33,.s 0 0x20c0ae000802028 0x200a08043008002440 0x2808040c9200050428 [(2,.c 0 0x80200026200810420 0x8000c08a008010040 0xa0c049200040424)])]),(35,.s 0 0x608a828810020 0x20000001820012547 0x202a062cb008002007 [(4,.ds 0x22f83ddf56cdb1182503805 [(18,.c 0 0x22000240000002112 0x20006080808042002 0x20062c1008800015)]),(18,.ds 0x8a495 [(57,.c 0 0x2200200800840000 0x206280008000142 0x2006041800042107)])]),(6,.ds 0x4fc960cc1e [(0,.s 0 0x228644020052000 0x20e00c008002068 0x604b02085002d [(61,.ds 0x7b90e [(29,.dc 0x1ef4c92c)]),(33,.dc 0x1554b10e2fc6d)]),(36,.s 0 0x228600220052002 0x20e008008002068 0x80600922085002e [(41,.c 1 0x602100880004c 0x2000220200050060 0x200000122085200e),(61,.ds 0x1ef [(50,.dc 0x7b9ce5d0ba2540c)])]),(33,.s 1 0x40002c028208000040 0x26c000850028 0x64022805204a [(37,.c 0 0x2020420220802022 0x800640028042042 0x280024220004002c),(2,.c 0 0x2224024220800022 0x4640028050042 0x2a08648200050024)])]),(33,.ds 0x10e [(45,.s 0 0x200224020850128 0x20a08203000012407 0x322804213f [(39,.c 0 0x204028810030 0x20200008220010508 0x20200201208002417)]),(42,.s 1 0x822805010b 0x2006c000842538 0xc042220012433 [(2,.s 0 0x24024220850102 0x20a0c040000000430 0x20004a228050136 [(0,.ds 0x19c10c06 [(18,.c 0 0x20228004200800430 0x2020c002008040100 0x4042208000435)])])]),(0,.s 0 0x2c486020850100 0x220c08a208000430 0x2200401220052535 [(65,.c 0 0x20024007000802004 0x400a028040028 0x2200000122005203d),(3,.c 0 0x2c486008800000 0x222840c200050018 0x2204083228012011)]),(36,.ds 0x73925 [(51,.dc 0x7bd9b378bd25c871b0420a81d)])]),(0,.ds 0x6 [(10,.c 0 0x2024644020050000 0x4089028800400 0x2002243000852405),(5,.dc 0x20b66d7356d3f4b52525805),(36,.ds 0x125 [(51,.dc 0x670ed21817),(57,.dc 0x1ce1b005)])]),(36,.ds 0x73925 [(51,.c 0 0x28002132 0x2008200020052002 0x200020100885001c)])]
private def c9a_54 : Cert := .s 0 0x90020624031440028 0x2b0a08288009002400 0x220a0800023045243b [(37,.s 0 0x90020622001002007 0x90000200039440068 0x2000000223044252f [(59,.c 1 0x4001800014c 0x90020600221400160 0x1000004223140202e),(61,.dc 0x831ed2d047),(42,.ds 0x157 [(22,.dc 0x21d2d057)])]),(50,.s 1 0x20004000208010553 0x2000046501004054c 0x4121145001f [(5,.c 1 0x4061018400045 0x82000020201450060 0x82000441210052007),(67,.s 0 0x200a04064000002400 0x400101844004c 0x280a0004121045241c [(0,.s 0 0x8000404101004000c 0x204000008002450 0x20004121045241d [(38,.c 0 0x80000004200002450 0x4004008442008 0x4040218010455)])]),(13,.ds 0x6d [(22,.dc 0x1bc1c)])]),(8,.ds 0x7b52611817 [(22,.c 0 0x20004208400110 0x2a2822c000400000 0x2200241208002015),(42,.dc 0x8a555438ec394de24c4309815)]),(6,.ds 0x1ee558ed0cc17 [(39,.c 0 0x80220604221012002 0x220000c009002068 0x200004923001002f),(36,.ds 0x126 [(61,.c 0 0x228420220050002 0x2208000018000068 0x280000123005202f),(5,.dc 0x8a5ac5d14f3082a)])]),(42,.ds 0x156 [(22,.ds 0xb415817 [(67,.c 0 0x80200004208002010 0xa0806c000002428 0x4020840043d)]),(2,.ds 0x17 [(10,.dc 0x2185503c07)])]),(61,.ds 0x7b40c [(2,.s 0 0x20228424030450000 0x22208088208000430 0x2000001230450437 [(59,.dc 0x7740c)]),(36,.ds 0x126 [(5,.dc 0x254840b406)])]),(36,.ds 0x126 [(5,.ds 0x8a4ed2d4950b41603806 [(16,.dc 0x20531484)]),(2,.ds 0x16 [(29,.c 0 0xa0228600200000410 0x20208089028000002 0x800021220000417)])]),(2,.ds 0x17 [(10,.dc 0x2185503c07)])]
private def c9a_55 : Cert := .s 0 0x90030624031050102 0xb2a08280001401440 0x2a0a00a038051506 [(50,.s 1 0x20004040018050544 0x20010425000001543 0x41811451007 [(67,.ds 0x21d55d26470b6214570bc27 [(0,.ds 0x6 [(18,.c 0 0x80204000000001430 0x14004808040040 0x210045800041435)])]),(5,.c 1 0x4061818401041 0x10020801450064 0x20010441010051007),(4,.dc 0x49827)]),(35,.ds 0x5755746c2a [(65,.c 0 0x241831050024 0x20002008828010000 0x200204b018041015),(4,.c 0 0x92000240821401110 0x10802088829440000 0x20022c1018001017),(36,.ds 0x126 [(16,.c 0 0x80002288009010026 0x92000000800010542 0x12802089808001005),(0,.ds 0x10806 [(18,.dc 0x24c36)])]),(0,.ds 0x10806 [(18,.dc 0x24c36)])]),(4,.c 0 0x100324ac029400004 0xb0808001031440102 0x820022c9018041117),(42,.s 0 0x30a38024021401400 0x9000200a029400142 0xa0a0a04a010051506 [(5,.s 0 0x80030020001410062 0xa0808040030050002 0x3206a038440044 [(64,.c 0 0x10038022000001020 0x80a04a008040000 0x10002008018011027),(0,.s 0 0xa0030000020440020 0xa000a00a009000040 0xa04a031450025 [(12,.ds 0x67 [(49,.c 0 0x4a0020000001401020 0x20000040028450040 0x480022040020051005),(24,.dc 0x6bda76713e4b8c225c871982a)])]),(12,.ds 0x20c69d9e54cb721c66 [(6,.dc 0x779ac68957528db210330bc0d)])]),(0,.ds 0x5 [(18,.s 0 0x90030004009000040 0xb0208040001041400 0x2020a002008001445 [(8,.dc 0x819cc67047)])])]),(5,.s 0 0xa0000600031450022 0xb0808421000001043 0x1000208b038451045 [(53,.ds 0x20b6b8ec [(61,.c 0 0x2200a008010024 0x20020081030450042 0x280200b038041007)]),(52,.s 0 0xb200028a001401020 0x30000081038400043 0x8201000b030051007 [(59,.c 0 0x12010200031401020 0x90000082029410042 0x82800203010011026)]),(61,.s 0 0x2800420020011023 0x20000481030450042 0x280202b018041005 [(51,.dc 0x67925394df24c3703405)])]),(0,.s 0 0x12238606001001001 0x20208002031450540 0x12002288038451005 [(67,.dc 0x21a69d34498e6),(36,.ds 0x127 [(16,.c 0 0x430020601000001540 0x63201a088009000000 0x20201a001001011545)])]),(36,.ds 0x126 [(16,.c 0 0x80030421000011142 0xb2808200001010402 0x12002289009001144)])]
private def c9a_56 : Cert := .s 0 0x380704000401020 0x44484050000500102 0x4670e01e0000011a2 [(10,.s 1 0x500d40204008400 0x400664a000100082 0x450610e200408002 [(36,.s 0 0x4404618000101082 0x2700204000400 0x4486119204401002 [(61,.c 0 0x42082500200500000 0x484018000400002 0x2406011200101402),(66,.c 0 0x82200204500080 0x40484018000400000 0x40406011204001400)]),(61,.s 0 0x40584518000408000 0x80000200401402 0x250601a200109002 [(38,.c 0 0x40082104000408000 0x2000004200500400 0x2486018200109002)]),(40,.s 0 0x180006000500080 0x40080542004008400 0x44100514004409002 [(33,.dc 0x1f751932434d528c7d1540f),(49,.dc 0x859c56fd8f5d934358b41f80e)]),(66,.ds 0x1d171dbd6593e4b90f1fc66 [(38,.c 0 0x82004204408080 0x40484008000500000 0x40406a48204009400)]),(12,.c 1 0x4c4a004001402 0x82740000108080 0x8610e000409002)]),(47,.s 0 0x182100200508080 0x44488408000400102 0x44702d00200009132 [(37,.dc 0x759734bc4e),(38,.c 0 0x40480004000408282 0x4082108200500100 0x40402900200109212),(9,.ds 0x4e [(49,.c 0 0x40280c00000400120 0x182000000508000 0x4302800000009222)])]),(36,.s 0 0x2082300204500020 0x4448c418000400102 0x464060192040013a2 [(57,.ds 0x1ce [(49,.dc 0x855f3755cf19c430e80d)]),(4,.ds 0x26 [(49,.c 0 0x40480201000500080 0x6082400004400100 0x42402011004001012)])]),(9,.s 0 0x208a30a004500000 0x44080450000408102 0x4210a01a204009302 [(38,.dc 0x13f4d50e),(57,.c 0 0x40082018004408102 0x6280640000401000 0x2202308204109202),(5,.c 0 0x40080710004408020 0x208a04a000500000 0x4600a50a204009202)]),(4,.ds 0x7b90e1f426 [(38,.dc 0x16e5953f4c90d3543a),(56,.s 1 0x20200a440204001010 0x40404758000100102 0x42484018200401112 [(7,.c 0 0x4008a508000400080 0x584050000501000 0x50e018204001092)]),(26,.c 0 0x82300204500080 0x4048c018000400102 0x44406550204001112)]),(33,.c 0 0x2288206004500080 0x4180440200400020 0x4270c01e204008122),(15,.c 0 0x40484218000408122 0x4082540000500000 0x4260e10e000109182),(26,.ds 0xd5 [(7,.ds 0x3e [(5,.dc 0x1f36558e5cd66358a21943a)])])]
private def c9a_57 : Cert := .s 0 0x4020e50e00000a102 0x208216800403438 0x62190001097b6 [(34,.ds 0x117 [(69,.s 0 0x544400100212 0x40000840040112a 0x2004001490001093b0 [(37,.c 0 0x400500400408122 0x100000042400401008 0x100400402000109382)]),(54,.s 0 0xa00a400500080 0x200540400400530 0x64a14b000008630 [(38,.c 0 0x200c400408182 0x440000400500000 0x442148000008712),(1,.dc 0x66c0e)]),(42,.s 0 0x2000044005010a0 0x4040004040040850a 0x4060a00e000009122 [(4,.c 0 0xa00c000108180 0x408044000401008 0x40402048400009112),(9,.c 0 0x4020a00e000008108 0x208046400500020 0x200840040922a)]),(58,.ds 0x1d663526 [(12,.ds 0x66 [(15,.s 0 0x40600500400108102 0x20a002400400088 0x4040a4020000095b2 [(38,.dc 0x135)])])]),(12,.ds 0x66 [(49,.c 0 0x40000405400408202 0x2000400500588 0x402020010001092b2),(15,.c 0 0x40000500400508202 0x800e400400188 0x402084060000096b2)])]),(33,.ds 0x759575190d [(2,.s 0 0x208606200000430 0x4060c01e000408102 0x40404059200108536 [(69,.dc 0x2265cd535092d2d02a)]),(36,.s 0 0x40408601000102282 0xc418000402128 0x4060401920000073a [(69,.dc 0x8b9d71340c)]),(69,.s 0 0x40421a00010a18a 0x446000402022 0x10040401c200408138 [(9,.c 0 0x654000102120 0x10000040e000402008 0x10000024a200108202)])]),(54,.s 0 0x2080170001023a4 0x208746000402010 0x444749000108294 [(10,.c 0 0x40705000502000 0x40445400000a402 0x44601b000408086),(49,.ds 0x18e4944d [(1,.c 0 0x2002140005000b0 0x440045000408200 0x64201100000a236)]),(1,.c 0 0x248346000002030 0x60c01e00040a002 0x444059000108296)]),(69,.ds 0x22d7596a55d4629c7d1984f [(5,.dc 0x22f5d56549ca21343a0b80c)]),(58,.dc 0x7598d55d26),(42,.c 0 0x40208056000003530 0x20e00e80040800a 0x604800010b6b6)]
private def c9a_58 : Cert := .s 0 0xc0220e14c00400120 0x2a04e804502000 0x420aa1a604003222 [(36,.s 0 0xc4020700c00500102 0x202a008c04400028 0xc604240100400132a [(33,.c 0 0x2228610204002020 0xc400840800040210a 0xc6200009204100322),(40,.s 0 0x20a110000102020 0xc420840080040210a 0xc4042501000101302 [(61,.dc 0x855ef73d9f5d0671080c),(26,.s 1 0x2001804500208 0x8400041080040112a 0x84208401000101302 [(44,.s 0 0x208110004000028 0x84208000800401102 0x8400010100410132a [(54,.dc 0x1b7)])])]),(13,.ds 0x855cf6718e5d13e46cb31b01b [(53,.dc 0xb41b843)]),(57,.c 1 0x42009004001308 0xc400070800010010a 0xc4060401c00401202)]),(44,.s 0 0x228914400102000 0x8420800e00040310a 0x8406081ac00009302 [(5,.ds 0x2e [(53,.dc 0x7b9ac3586f),(26,.c 0 0x8004010a004100002 0x80008012c00400022 0x4040018404401220),(61,.dc 0x1ef67c0c)]),(56,.ds 0x7151b [(54,.s 1 0x100010400400300 0x810a004102100 0x8010801a404402002 [(47,.c 0 0x40902000502002 0x8000800a000002102 0x80140800000400300),(53,.dc 0x6b40f)]),(26,.c 0 0x80008102804100002 0x8002001a40040010a 0x128010c04401200),(61,.c 0 0x2008102800102002 0x2001a40040210a 0x2128010c00401200)]),(26,.ds 0x1ce6b19e4d92e450d6 [(40,.dc 0x87147)]),(61,.c 0 0x2208106400103002 0x2001840040210a 0x2268016800409200)]),(54,.s 0 0x82228e46000102000 0x430801e400402120 0x2140850400508220 [(1,.s 0 0x120214400402022 0x200a04a404102002 0x214a00e004408220 [(47,.c 0 0x248806000102000 0x30a00e000402020 0x142808000008222),(57,.dc 0x73d8e55d3e358b41b80e)]),(26,.c 1 0x410a018404400120 0x84020648000100300 0x300056400500220),(49,.s 0 0x84122404000402100 0x220a54400500020 0x4342a1040000a220 [(61,.c 0 0x2222010400102000 0x300404400402120 0x2142004000508220)])]),(56,.ds 0x1c54501e [(61,.ds 0x1ee67174508b32984706c0f [(34,.dc 0x67d8e5c92e1080c)]),(1,.c 0 0x2a21a404002002 0x840c0050200a 0x10a84a204101200)]),(61,.c 0 0x2022010e00500120 0x22800ec00403008 0x4220a40620010b202),(3,.ds 0x1e [(34,.dc 0x1cf6393e4dd143587e),(57,.ds 0x1cf [(39,.c 0 0xc022060800400a000 0x200840000502008 0x4400080820440920a),(49,.s 0 0x20200000410a000 0x220a10000403008 0x44022e10004009202 [(67,.dc 0x869532dca31941e),(42,.dc 0x859aa63d55508a71940e)]),(15,.c 0 0x220a10000502000 0x84200040200003008 0xc4020c10200409202)]),(15,.ds 0x7e [(47,.dc 0x19c4b0b32987f1b01b)])]),(15,.ds 0x7d [(62,.s 0 0x402200e400402020 0x220a10400501000 0x4202a1aa0000b200 [(51,.c 0 0x8a10000103020 0x4008000600402000 0x4000a10600009220)]),(12,.ds 0x66 [(34,.dc 0x4d914)])])]
private def c9a_59 : Cert := .s 0 0x80220a14c00400cb0 0x44020444800502006 0x44202e1040400a53e [(61,.ds 0x7b442 [(56,.s 0 0x42020400c00500010 0x420010c0040150a 0x2502010000103016 [(11,.c 1 0x42010800401810 0x42000400800500000 0x2040010400103012),(54,.ds 0x1b7 [(1,.dc 0x71db62880d)])]),(54,.s 0 0x46041440000a002 0x1400402d06 0x2442011000508804 [(5,.c 0 0x460011400408020 0x2020400400500000 0x244200100010a006),(57,.c 1 0x2401000002906 0x440410000108100 0x46001140040a006),(4,.ds 0x26 [(58,.ds 0x75db5638b32987f11c250580f [(11,.dc 0x5a)]),(15,.c 0 0x2040404000002910 0x20414400502000 0x2062010400408016)])]),(36,.ds 0x12745066 [(46,.s 0 0x2002400400102000 0x200010400403430 0x2202011000101c3c [(58,.c 1 0x240100040080c 0x2200400000101430 0x2200001400403c3c)]),(58,.dc 0x7b9d76a91b2cca51b04706c15)]),(15,.ds 0x1ee75d421985d0a815 [(34,.dc 0x13245045),(13,.c 0 0x40420414000008922 0x2022404800500008 0x4260201000010a412)]),(12,.c 0 0x2220404c00401430 0x40400010c00500102 0x42602010000001d3e),(58,.ds 0x75c6e [(2,.dc 0x7b9742cca50a815)])]),(56,.ds 0x7151435c6610815 [(3,.c 1 0x2440004403018 0x40000a1040050008a 0x4c0020c50400003012),(54,.ds 0x1b6 [(10,.c 1 0x100840404500404 0x80022250000100080 0x80102400400402086),(58,.c 1 0x102040404500004 0x80020a40000100990 0x120e00400402016)]),(58,.c 1 0x40002400004102006 0x80000a40000101d90 0x40020e40c00403416)]),(36,.ds 0x12745066 [(46,.s 0 0x2400000102884 0x200410400402438 0x642011400001cb4 [(26,.s 1 0x240100440080c 0x4100001014b0 0x200011400401c3c [(54,.dc 0x8d517)])]),(62,.ds 0x7d5d76dc6d07c15 [(26,.s 0 0x20001c00500884 0x4220210c00401410 0x202211004001cbc [(54,.c 1 0x4002001004400804 0x42002104001004b0 0x400220011400400c34),(58,.c 0 0x220200c045004b0 0x4420001c00401000 0x602001004001c3c)])]),(54,.s 0 0x80022200400100984 0x220200404402430 0x6420010041024b4 [(40,.c 0 0x80200010004002532 0x80040001000500002 0x242001004402cb4),(1,.ds 0x6a80c [(45,.c 0 0x200200004102432 0x440001000400002 0x642001004002c34)])]),(58,.s 0 0x80022200400100984 0x220200c00403438 0x406020010001034b6 [(26,.ds 0xd7 [(12,.ds 0x65 [(66,.dc 0x212)])])])]),(54,.s 0 0x80060004004408980 0x220a54400500430 0x4242a1040400a436 [(46,.s 0 0x40810400502000 0x200400404002430 0x242810004408cb4 [(58,.c 1 0x2800004408884 0x200000400500430 0x20240040000acb4)]),(58,.ds 0x1d6 [(26,.c 1 0x4002000404100006 0x80200240000100db0 0x4220244400400436)])]),(58,.ds 0x1d7 [(2,.c 1 0x2800004108006 0x80200640000101530 0x222244800409436),(13,.c 1 0x220840800400c38 0x8000220080050818a 0x80202c4400000a532),(12,.ds 0x66 [(34,.ds 0x114 [(38,.c 1 0x80002040004101012 0x44000108d88 0x80000000400409d1a)])])]),(12,.ds 0x66 [(34,.ds 0x114 [(38,.dc 0x87d3217827)])])]
private def c9a_60 : Cert := .s 1 0x40422cc10400000530 0x4100705000500104 0x80300817400400436 [(11,.s 0 0x2208346000102810 0x460c41e00000a002 0x2444a59000508012 [(34,.ds 0x54d16 [(56,.dc 0x7b5c65d12d354b628c25),(61,.ds 0x7559e5dd3e4b9142d0a31f427 [(38,.dc 0x4f536),(57,.dc 0x6d9732dca217c0d)]),(26,.ds 0xd7 [(58,.c 0 0x440141400400800 0x208006404500000 0x4648447004000012)])]),(56,.ds 0x1c766c0c [(26,.s 0 0x10c102000400800 0x44c05a000100000 0x540418004400012 [(45,.dc 0x759b566d6a4ed2d2dca217c0c)])]),(26,.dc 0x6dd6a54d26354b62885e0940d)]),(42,.s 0 0x228016400502080 0x60c04e00000a502 0x464018404408112 [(5,.s 0 0x280104004080a4 0x20042404502002 0x44c00a00400a086 [(67,.c 0 0x8000800a004002020 0x80444052000108000 0x44c01840440a004)]),(67,.c 0 0x80208006004002410 0x64c05e000108000 0x54401840440a414),(56,.ds 0x1c651c16 [(53,.c 0 0x20002004502012 0x460040000400500 0x54004a004002096)]),(2,.dc 0x735b66b19d51d2d358b409815)]),(7,.ds 0x1b43b [(39,.s 0 0x120404400108080 0x422050c004002430 0x34090140440a430 [(1,.c 0 0x12000c40000a082 0x40801400502002 0x3409090044084b0)]),(26,.ds 0x598d6 [(40,.s 0 0x4000016000100082 0x48407000400000 0x4240111004400432 [(56,.dc 0x7180c)]),(34,.ds 0x115 [(37,.c 0 0x5001004005000a0 0x4000400400400402 0x4540502004000022)])]),(15,.s 0 0x28806400502080 0x4208506000002430 0x664910400408430 [(1,.ds 0x66c0c [(38,.c 0 0x44400440000a082 0x100400502002 0x444910000108410)])]),(44,.ds 0x166 [(34,.c 0 0x240007000500080 0x708106000000420 0x4540101400400032),(40,.c 0 0x240007000502080 0x308106000002420 0x4140111000400032),(47,.c 0 0x7001060001020a0 0x248806000402400 0x4540900000400032)])]),(39,.s 0 0x120305400502004 0x6220c00400400530 0x234080d00400a434 [(67,.c 0 0x80200900400100430 0x80040008004408000 0x34080d40400a434),(1,.ds 0xb31b00c [(53,.ds 0x6a9672d8a3 [(61,.ds 0x1ed [(15,.dc 0x7f)])])])]),(26,.ds 0xd6 [(34,.ds 0x115 [(37,.c 0 0x80100102400500022 0x84400402000000502 0x4540400404400020),(67,.c 0 0x80648005000000000 0x308004400500000 0x540101404400430)]),(40,.s 0 0x80000510000100126 0x80108405000400402 0x140107004500014 [(57,.dc 0x1f3739b75cd25358a510c15),(62,.c 0 0x8116004000430 0x4048006000400000 0x40101004500434)])]),(58,.ds 0 [(61,.ds 0x7b86d [(34,.ds 0x115 [(37,.c 0 0x2040502000100002 0x400400400522 0x2540002400008520),(15,.c 0 0x400500400508102 0x208004400400420 0x2640404000008132)]),(15,.s 0 0x2060102000500010 0x228004000402404 0x264840600000a116 [(5,.dc 0x7bdd64bca31f86d0a815)])]),(15,.s 0 0x20306000502006 0x4220c04400400530 0x64080240000a436 [(51,.ds 0x21e7d99c5bcb31b046 [(2,.ds 0x871f3759b66756a2dc430540c [(4,.dc 0x75d9c2cc26)])]),(67,.c 0 0x80000900400100430 0x80440000000408000 0x64080640000a434)]),(13,.ds 0x6d [(67,.c 0 0x80708007000002000 0x248806000502000 0x540901000400430)])]),(13,.ds 0x6d [(67,.c 0 0x8030c01600000a000 0x248807000502000 0x144911000408430),(15,.c 0 0x6c714000108000 0x4028406000402102 0x624481200000a532)]),(15,.s 0 0x84028706000100102 0x2228c04000400430 0x86244812000008532 [(34,.ds 0x117 [(61,.dc 0x1ed4b5161f825)]),(2,.ds 0x16 [(67,.dc 0x21c67936),(8,.dc 0x7b9ce6dd9d65d472d04309815)])])]
private def c9a_61 : Cert := .s 0 0x82228404a00001db0 0x4402840e80040200e 0x46204a0a600103436 [(55,c9a_56),(68,c9a_57),(9,c9a_58),(49,c9a_59),(54,c9a_60),(40,.s 0 0xc4008414200003112 0x8544800402c28 0x84000143200101cbe [(57,.s 0 0x40000011800408984 0x84000440800501002 0x8420050100400b886 [(61,.c 0 0x2200500200103002 0x4000041080040210a 0x42200011200009904),(3,.s 0 0x80200440000103080 0x80000500204408008 0x4420015020400b002 [(36,.dc 0x59927438d61bc67)]),(33,.c 0 0x200010204400000 0x80000041000508980 0xc420040120400a986)]),(56,.s 0 0x40008510800100012 0x80008442800001d88 0xc0100012200401992 [(2,.ds 0x849ef59942438d628c5610815 [(1,.dc 0x1625192c47d0f35ca219853)]),(61,.s 0 0x2008102200103410 0x4000840280040210a 0x42100410200001512 [(11,.c 0 0x108510800400800 0x40008402800102002 0x42100012200403012)]),(13,.c 0 0x80108410800400980 0x4000844280000240a 0x40100112200502012),(26,.dc 0x855c64b50f354b60940d)]),(61,.c 0 0x2008504200103430 0x4000841480040a10a 0x42000013200009d36),(26,.s 0 0x4000841580040090c 0x84008446800101012 0x84000103204401c3e [(7,.s 0 0x44008414000100082 0x8407800401008 0x44000113204001432 [(42,.dc 0x55d2c)])]),(15,.ds 0x7f [(5,.ds 0x85c2a [(42,.dc 0x5552c0f80f)]),(42,.dc 0x86a17555474b05a1583a06c0f)])]),(56,.ds 0x759c6 [(10,.s 1 0x40004c4a004000402 0x82000740200101080 0xc202400ae00401082 [(13,.ds 0x6e [(50,.c 0 0xc0104400000002002 0x140800402402 0x2104140200100480)]),(2,.ds 0x16 [(50,.c 0 0xc0104400200001002 0x2004000804400402 0x2100140204101404)])]),(61,.ds 0x7b59643425 [(34,.dc 0x1624f92d45c47),(44,.c 0 0x202c002000100910 0x42c00880040100a 0x250010a000103016)]),(44,.ds 0x166 [(26,.s 0 0x12c108000100084 0x8002c000800401908 0x8010000a004001996 [(34,.c 0 0x80500008400001982 0x800240440000a 0x50810a004101010),(58,.c 0 0x80028002004000992 0x528000800401008 0x500102004101016)]),(12,.ds 0x19719c25 [(2,.c 0 0x80020902000101012 0x8040c00a800000102 0x524808000401114)]),(4,.dc 0x19446c25)]),(42,.ds 0x6515546c25 [(34,.c 1 0x2c000800a00400011a 0x400000048000101988 0x4c0000042400401812),(26,.ds 0xd7 [(2,.c 0 0xc0020000a04400112 0x524040800501000 0x50c00a204001016)])]),(26,.ds 0xd7 [(2,.s 0 0x4002420a004100102 0x8002c600a00001010 0xc010000a204401116 [(58,.dc 0x871d711c26)]),(4,.ds 0x25 [(50,.dc 0x6590d)])]),(4,.ds 0x25 [(50,.dc 0x6590d)])]),(42,.s 0 0xc0020004c00402986 0x220044a04500430 0x4020c00a604003436 [(3,.c 0 0x40424008400508080 0x228046404402008 0xc060c00e20400b012),(58,.ds 0x1d5 [(51,.dc 0x75d143587d19c3d09815),(37,.dc 0x4b9141fc2d),(15,.dc 0x1f467)]),(15,.c 0 0x80020000e00401db0 0x40024048c00508002 0x4020c00e20000b436)]),(44,.ds 0x598d6 [(61,.s 0 0x28107800100824 0x42c00c80040810a 0x260400b000109516 [(34,.s 0 0x400101400508002 0x8008400400d28 0x2600007000009d2a [(4,.c 0 0x408105000008902 0x200800c000401008 0x2400009400109112)]),(13,.ds 0x46c6c [(53,.c 0 0x420101000508000 0x2220008000400528 0x260000300000a432)])]),(36,.ds 0x1d76512546c6e19c15 [(34,.ds 0x114 [(51,.c 1 0x8100004400038 0x80000001000501988 0x80000101400001932)])]),(58,.ds 0x1d71b867 [(2,.ds 0x4b415 [(47,.s 0 0x200906000101430 0x4600006800400102 0x204408800000009536 [(67,.dc 0x21c73937)]),(15,.s 0 0x420004800501120 0x84028006800400412 0x84400102000009136 [(57,.dc 0x1f6731af5891b2cc0e)])]),(37,.c 0 0x80420100c00408980 0x20800c04500428 0x440090200400b42a),(15,.ds 0x7f [(62,.s 0 0x20804c00500890 0x4220004800403420 0x60090040010b438 [(51,.c 0 0x408100000008888 0x8800400500020 0x440090040040b038)]),(12,.c 0 0x80028104000108980 0x42800480040100a 0x80600800400009db2)])]),(15,.s 0 0x402c10e800101102 0x228804c00400438 0x420480a400009db6 [(67,.c 0 0x4900400101430 0x80004008c00408008 0x8020880e00000b434),(13,.ds 0x6e [(50,.dc 0x7d5cc59d1b1f86c17c3a0940d)])]),(12,.ds 0x67 [(2,.dc 0x1975f96546c15)])]),(36,.ds 0x127 [(62,.s 0 0x20200e005014b0 0x204228008c04402000 0x200208001204003c3c [(50,.c 0 0x4004000000103010 0x204000a04400428 0x4200001204003cb4),(58,.dc 0x8a5f775dce66d0f3586e19c53)]),(58,.ds 0x1d7 [(2,.ds 0x16a11c15 [(26,.ds 0xd6 [(12,.c 1 0x200008001004100406 0xc0200600000101130 0x220201800401036)])]),(13,.c 0 0x40408601000102182 0x80028400800402808 0xc2620001200000d32),(26,.ds 0xd6 [(12,.ds 0x67 [(66,.c 1 0x208000804401438 0x1800500888 0x220201400101030)])])]),(39,.c 0 0x2220200e04500430 0x80020009c00401988 0xc2200401204003cb6),(26,.ds 0xd6 [(12,.s 0 0x2242004041004b0 0x2c400c0040080c 0x80200001004401d3e [(66,.dc 0x21735cb51985d07415)])])]),(58,.ds 0x1d7 [(2,.s 0 0x428604a00108100 0x2228c04800401430 0x46600802200009536 [(67,.ds 0x8719d4d51b [(26,.dc 0x35c66)]),(26,.dc 0x35c66)]),(13,.ds 0x5dd2c46c6c [(53,.c 0 0x40420000000508082 0x4020002000402508 0x4660000220000a032),(15,.c 0 0x8020800620010a980 0x4460840680040200a 0xc6400e00200008db2)]),(26,.s 0 0xc4020600c00500092 0x420000e00401528 0xc4608406204001032 [(11,.c 0 0x4608006200001800 0x208206c00500000 0x44400600604101012)]),(37,.ds 0x1774b11b [(53,.c 0 0x40420000000508082 0x4020002000400508 0x46400002200009022),(15,.ds 0x7f [(62,.c 0 0x400200e00508080 0x4000002c00400808 0x400802200009c28)])]),(15,.ds 0x7f [(62,.c 0 0x28004000108880 0x4428004a00401008 0x4600a00600009cb0)])]),(26,.ds 0xd6 [(12,.ds 0x67 [(66,.ds 0x21217c3f [(2,.c 0 0x40002c200000101430 0x44002c008804400000 0x4020000e004001434)]),(2,.dc 0x65d6a11c15)])]),(15,.ds 0x7f [(37,.ds 0x5dd2c46c6c [(53,.dc 0x12f2887d1bc4707415),(62,.c 0 0x4000002200103000 0xa02c00402428 0x4000a00600009ca4)]),(62,.s 0 0x28204e00500080 0x422800c800003430 0x20000060040bc3c [(50,.c 0 0x200004200103430 0x4204004800402008 0x4004000200009cb4),(47,.c 0 0x4208004200103010 0x208804800402428 0x4000808200009cb4)]),(13,.c 0 0xc002c40c00000a902 0x8404a00502088 0x42204a082001085b2)])]
private def c9a_62 : Cert := .s 1 0x24400a408010200102 0x208918000b01430 0x44280c12000811532 [(38,.s 0 0x44080118000110102 0x82040204218400 0x5400201c204209102 [(23,.c 0 0x10002004204108002 0x1408004c000010100 0x82850204818412),(28,.c 0 0x10000104204308400 0x1408004c010000100 0x40080850214208412),(47,.c 0 0x5008210c000208000 0x14000004200110102 0x4082808200219512),(4,.c 0 0x5000201c004208100 0x10080144000100000 0x4082148204209012)]),(36,.s 1 0x20408a009014800100 0x4200108200101530 0x280401210811432 [(66,.s 0 0x4008a018004210000 0x280000200110430 0x1020a009204201430 [(28,.c 0 0x10080001010100000 0x50008018000000000 0x40280011214200430)]),(21,.ds 0xac [(8,.c 0 0x282010010010100 0x10208009000211000 0x10082101210101010),(40,.ds 0x147 [(33,.c 0 0x80411010010002 0x10008400000310002 0x10280001210100430)])]),(40,.ds 0x147 [(33,.c 0 0x10080001010900000 0x14008410000010102 0x4280011214810532)])]),(42,.ds 0x5513e3587e [(51,.s 0 0x10108010200801020 0x40008040004108102 0x50180000204019132 [(28,.dc 0x855bf39cd51f8420a80d)]),(33,.c 1 0x200200040210100430 0x40000058004908102 0x28000a204018532)]),(15,.ds 0x7e [(62,.c 0 0x10080102200108000 0x408a00a010000000 0x14202810210809430),(33,.s 0 0x40080402000100102 0x28881a000800430 0x50200c10200808532 [(28,.c 1 0x208c00210000430 0x40008418000108102 0x4028001a200008532)])]),(33,.s 0 0x40180412010810120 0x28880a004210410 0x10300810214900430 [(62,.c 0 0x4080012010810000 0x1008800a200110000 0x14200800214100430),(1,.c 1 0x200008808214000012 0x208018000b00420 0x280012204a10432)]),(26,.ds 0xd2 [(28,.c 1 0x208400014000430 0x44008518000100102 0x4428001a004000532)])]
private def c9a_63 : Cert := .s 1 0x4004c50000001702 0x62006440043000a0 0x2284816004211122 [(51,.s 0 0x2080a400001110b0 0x4488000220210202 0xe500841220009232 [(26,.ds 0x7f9c651d26434d519c470b425 [(9,.c 1 0x4008000204101202 0x80051000100120 0x4080241200011202),(42,.c 1 0x8040204101030 0x500050000100180 0x500010200011032)]),(8,.c 0 0x8080011020018100 0x508000220211200 0xa580a41200109210),(40,.ds 0x145 [(36,.dc 0x7d9274382d)])]),(36,.s 1 0x4404009020201300 0x62002082043004b0 0x2600401204011532 [(40,.c 1 0x6200000224201410 0x40000110003003a0 0x2200401200111692)]),(4,.s 0 0x8080604020108080 0x440445c020201102 0xa484818004009112 [(56,.ds 0x71c0c [(8,.c 1 0x2000848024300010 0x500018200201100 0x2504a40200101010),(33,.c 1 0x2000840204200010 0x504258000300080 0x2504418220000012)]),(33,.c 1 0x6000840204200010 0x4404258000308182 0x240441c220008112)]),(15,.s 1 0x4404418020008302 0x6000e400001015a0 0x260085e000009422 [(33,.ds 0x10e [(40,.c 0 0x22000162001001a0 0x8280046000008400 0xe080400220108282),(39,.dc 0x1cf5d53c)])]),(39,.s 0 0x2280a40000111480 0x4080408024210102 0xa300c44024001522 [(9,.s 0 0x8180404000010120 0x2080a48000310000 0xe100a44200101222 [(57,.c 1 0x6200848000201200 0x4000008204300102 0x2200e40204001102),(26,.c 0 0x80208004110102 0xc080444000010020 0x810000c204001322)]),(33,.ds 0x10f [(46,.c 0 0x100400220110080 0x8080408020210000 0xa380800204000420)])]),(29,.ds 0xea [(10,.s 1 0x6000840200300400 0x256000101080 0x6000406220201082 [(56,.dc 0x1c74b90f)]),(33,.ds 0x10f [(38,.c 0 0x2080a04000100080 0xc080050000200000 0xa000a10220100102)])]),(58,.dc 0x1d65e90e),(33,.ds 0x10f [(38,.c 1 0x6004040204200600 0x4000a50000310182 0x2000814204010502)])]
private def c9a_64 : Cert := .ds 0x5583a [(4,.s 0 0x6000c010204808102 0x10c044010101080 0x20180004214009192 [(49,.s 1 0x2050000901010 0x60000044004108182 0x60080010004809112 [(29,.c 0 0x40102014020008180 0x20000044020101002 0x20182000000809092)]),(39,.s 0 0x100004030901082 0x20000008224008102 0x20180044214809110 [(66,.c 0 0x40080008020008000 0x100044030101080 0x18000c214009090)]),(29,.ds 0xec [(51,.dc 0x6790f2f4420f80c)]),(58,.ds 0x831d6 [(26,.s 0 0x20508004000901080 0x20088040010000100 0x40580044014801012 [(33,.ds 0x10d [(66,.dc 0x216)])])])]),(28,.s 0 0x4060c01e000100002 0x203080062000087c0 0x40584058210008282 [(5,.ds 0x3a0b80f [(66,.s 1 0x4000004a014100000 0x502001082e0 0x4000c00a2040082c0 [(58,.c 0 0x88042010100080 0x408002200000060 0x40480040214008020)]),(26,.ds 0xd7 [(9,.c 0 0x20080012004000022 0x8804a010000000 0x20000040214100202)])]),(26,.ds 0x1d73583a [(50,.c 0 0x40084000010000102 0x304044000100082 0x203800042140004c0),(40,.s 0 0x40180016010000100 0x800422001002c0 0x203080042140006c0 [(1,.c 0 0x288006004000400 0x80052010100002 0x3080102140006c2)])])]),(66,.s 0 0x8a00e004018020 0x1800422001110c0 0x4050e0082240092c0 [(57,.ds 0x73d42 [(6,.dc 0x849be651553b0d719433)]),(10,.ds 0x1474fd0e1583a [(49,.c 1 0x502050004001400 0x40000040000118480 0x40500014020019000)]),(40,.dc 0x21250937434ef1943d0d42f)]),(40,.s 0 0x1800160008112e0 0x82042204118102 0x22030a0042040097c2 [(29,.ds 0xef [(49,.c 0 0x82000020108082 0x20000050020000542 0x20382014000809160),(15,.c 0 0x20000010220008562 0x80040020900002 0x202880062008094c0)])]),(1,.ds 0xd [(51,.c 0 0x88000004818020 0x480040020110002 0x5080002240092c2),(33,.s 0 0x8000e004818022 0x584042020010600 0x5040082241082c2 [(57,.c 0 0x2000002041080c0 0x280048000800000 0x484008224808242)]),(26,.c 0 0x8200e004010082 0x280042000110460 0x706048004801622)]),(26,.s 0 0x8600e000810120 0x1800402001112c0 0x22030e00a2040017c0 [(58,.c 0 0x20a006204100080 0x20288046000010540 0x582040204811020)]),(33,.s 0 0x220288006000810420 0x584042020110200 0x22070c0002200087c0 [(39,.c 0 0x3000042208100a0 0x20080008020018540 0x380048200108280)])]
private def c9a_65 : Cert := .ds 0x1ef [(4,.s 0 0x186188000108000 0x60488401020000102 0x42506089220009112 [(28,.dc 0x216759c756d464dce71180e),(23,.c 0 0x86018020008102 0x2050c485020800002 0x258200d200908010),(38,.dc 0x6f99751d343b043),(40,.c 0 0x40082110020008102 0x20108481020001002 0x2182101200109010)]),(28,.ds 0xe7 [(57,.s 0 0x42200500200100000 0x604098000008142 0x2484019210108102 [(9,.c 1 0x80089010008000 0x40000198200100300 0x80501200108202)]),(56,.ds 0x1c557145 [(51,.c 0 0x40080010010000102 0x2008000000100042 0x2588100210000200),(33,.s 0 0x42080482200100100 0x20484082000000642 0x2504010210100202 [(39,.ds 0x13f [(9,.dc 0x13b434e62884d)])])]),(36,.s 0 0x200c090200100120 0x6040c480000000642 0x42480401210100202 [(39,.c 0 0x40080501010000002 0x22000008000000522 0x2080009210100260),(44,.dc 0x6f19b65d6251ce62944d11c35)]),(40,.c 0 0x2080106010100020 0x60088492000000102 0x42000014210008762),(33,.c 0 0x2080006010100020 0x6048c48a000000102 0x4240400c210008762)]),(56,.s 0 0x2082102200910000 0x60480402020010742 0x42506488220101202 [(51,.c 0 0x42008010020011102 0x80000020910042 0x2588100200801200),(40,.c 0 0x42002412020910002 0x20080580020010542 0x2182182200101200)]),(36,.ds 0x4990f [(46,.s 0 0x2082400200110000 0x84018000811460 0x2406019220901220 [(57,.ds 0x1cf [(50,.dc 0x1ed735be65126434be28c65),(39,.dc 0x1ce6fd744ecec2e8a519835)])]),(40,.s 0 0x2288010000811420 0x20082180200110040 0x4220a101220101502 [(9,.c 0 0x42082010200110100 0x20288180000810020 0x2202101200901222)]),(23,.s 0 0x2080000200910020 0x2008e088000010540 0x240e089220100202 [(57,.dc 0x7bdcf6598e56d3e43ca31180e)])]),(23,.s 0 0x480404000818222 0x2008e08a000010540 0x240e48a200108202 [(57,.c 0 0x82418020008102 0x2200480220100042 0x2686008200808200),(29,.c 0 0x2008416020800022 0x82488020100002 0x2208a08e200008540),(40,.dc 0x1ef6f98e5d15e509371340c)]),(40,.s 0 0x82590020018122 0x20000400220110642 0x228a186200109240 [(66,.c 0 0x4008a012000018000 0x2280082200111460 0x220a004220009620)]),(33,.ds 0x10f [(38,.c 0 0x2000004220110002 0x20080088020010542 0x42484088200108200)])]
private def c9a_66 : Cert := .ds 0x15c39cad [(57,.s 0 0x40604718000008102 0x42000002003002c0 0x404840192101083c2 [(43,.c 0 0x280080204300080 0x4080890010000100 0x40600811214208202),(47,.c 1 0x40008082102082c0 0x44400508000300102 0x406004002000083c2),(26,.s 0 0x80601010100080 0x44404618000000142 0x44684119214000102 [(9,.c 0 0x40200610004000002 0x4280009010000100 0x40080501214100202)])]),(4,.ds 0x1f35f97349cd60fc26 [(40,.s 0 0x180185010100080 0x24080480204208100 0x40100015214208092 [(51,.c 0 0x80100204108100 0x188001010200080 0x44100011214008192)]),(58,.ds 0x7550d [(51,.c 1 0x8900214200010 0x40008201000308182 0x40080101204008112)]),(33,.ds 0x10e [(66,.ds 0x21566cab [(47,.dc 0x17d56d3b2b87e0e825)]),(47,.c 1 0x8808210300010 0x2000840c000208182 0x20080480200108112)])]),(40,.s 0 0x1800030001082c0 0x20088582204000420 0x4100111214008762 [(38,.ds 0x4d8ae1fc33 [(66,.c 0 0x40080090004208000 0x80084010000440 0x4214308280)]),(66,.c 0 0x40080092004008020 0x188083010200400 0x401000012141082c0),(21,.dc 0x1622bc3e)]),(47,.s 1 0x88082103002c0 0x6000840c000208122 0x600804822001083c2 [(10,.ds 0x1734fc54 [(44,.c 0 0x806010100082 0x450000e000200400 0x4580908010008002)]),(44,.ds 0x163 [(38,.c 0 0x80104010100080 0x24080808000200140 0x204008040100083c2)])]),(36,.ds 0x6f59c6513f494e535caf [(7,.c 0 0x20080481010100080 0x6440c488000200402 0x44484109214000022),(33,.ds 0x10f [(39,.ds 0x5d13e [(9,.c 0 0x60000608004000122 0x20080401010100002 0x44080009214200300)])])]),(7,.ds 0x3a [(44,.s 0 0x448410a000000022 0x88002004308400 0x450c00c014208482 [(65,.dc 0x83cae)]),(26,.c 0 0x180006010100080 0x6448c48a000000002 0x4450400c214000422),(33,.c 0 0x1800060101000a0 0x6448c48a000000002 0x4450400c210208422)]),(26,.ds 0x8359b4ed0d3545511435 [(50,.dc 0x65973)]),(33,.ds 0x10e [(46,.dc 0x7557315836),(66,.c 0 0x180286010100020 0x4048c08a000200000 0x40504004210008660)])]
private def c9a_67 : Cert := .s 0 0x44480702020110202 0x20380006000811560 0x4470e48c020809222 [(64,c9a_62),(63,c9a_63),(42,c9a_64),(61,c9a_65),(28,c9a_66),(4,.ds 0x1f375d7e5cd5c49cd62b426 [(40,.s 0 0x24008a090004a08000 0x24180485000001180 0x20010a105204309090 [(1,.ds 0x8a59b2ac0e [(29,.dc 0x1be56cec2b80c)]),(29,.ds 0xef [(12,.s 0 0x60000405020100180 0x8a484020208000 0x64082011000209110 [(44,.dc 0x7ddc76f56551cab1f867),(56,.c 0 0x40102010020000180 0x20008480020101000 0x2018a480000201090)]),(7,.ds 0x3e [(21,.c 0 0x40000015020100080 0x2010a584220000000 0x182101200300090)])])]),(33,.ds 0x4383a [(66,.ds 0x8559b3bcab [(47,.dc 0x759c66fd7d57d3b4d0ec1f825)]),(47,.c 1 0x200088888000a00010 0x20008088200108182 0x20080404220a08112),(29,.c 0 0x100605020108080 0x2400848c220000102 0x24180001200a08112)]),(29,.s 0 0x40100505020801082 0x24082488020008102 0x182a8d000109090 [(51,.c 0 0x180301000108080 0x44088000020200102 0x44100801020809192),(21,.ds 0xaf [(43,.dc 0x56c42)])]),(7,.ds 0x3a [(44,.s 0 0x504005000101082 0x2400c008004208002 0x58810d004209010 [(47,.dc 0x6fd9c5f5664d07e1940d)])])]),(47,.ds 0x17f [(38,.s 0 0x40082100200910080 0x448000c020210200 0x204028042201017c0 [(43,.c 0 0x80804000811080 0x44480080020110102 0x44400800220a09702),(1,.c 0 0x804020811482 0x82008020318042 0x482908200a09600),(15,.s 1 0x2000028080001085c0 0x44400100200901240 0x440200c220009380 [(65,.c 0 0x804020901080 0x2008200c020000000 0x482908200809200)])]),(56,.s 0 0x40500500220810202 0x8248a000310002 0x2058280a220201740 [(51,.c 0 0x40080900000811102 0x880000003100c0 0x5008002201013c2),(7,.ds 0x3b03e [(58,.s 0 0x580502000811000 0x82002200310480 0x60502800200901082 [(43,.dc 0x57085)])])]),(33,.ds 0x8359b5713b434ab15c450e835 [(16,.c 1 0x220008c802001006c0 0x20088488000a00120 0x80008200b102c2)]),(7,.ds 0x3a [(44,.s 0 0x4801020201000a0 0x8800a000218002 0x20600900020019422 [(62,.dc 0x1f367c84)]),(21,.c 0 0x8200a020310080 0x60408480020010002 0x4068280a000201422)]),(21,.ds 0xad [(43,.c 0 0x280800000011520 0x80080000310000 0x40600880020101602)])]),(36,.s 1 0x22400a401004001740 0x24404718000b00120 0x404019020a11662 [(43,.c 0 0x40280010204a10420 0x4480080020110102 0x46000012242017a2),(66,.ds 0x745cf6f5924f10f35c3b [(29,.c 0 0x40002000220100080 0x88009020200040 0x2822112001014e0),(40,.c 0 0x40280010204210420 0x8a000000110000 0x20a0012042016e0)]),(57,.ds 0x7343e [(29,.c 0 0x2700220100182 0x4080409020200042 0x2820112008011c0),(1,.ds 0xd00e [(7,.c 0 0x202100204100080 0x280001000a00000 0x486119204801002),(33,.c 0 0x280200204300000 0x84018000800040 0x604019204a00202)]),(33,.c 0 0x280600204200000 0x4484018000800100 0x604011204b002c0)]),(7,.ds 0x3b [(44,.c 0 0x801000241100a0 0x448c018000210402 0x24404119024001022),(33,.c 0 0x80401020910080 0x2440c418020010402 0x4484019204a00022)]),(33,.s 0 0x80201000110640 0x2008c418000a10020 0x4404019220a00762 [(26,.ds 0x75cd5 [(62,.ds 0x1f3 [(51,.c 0 0x88210004010020 0x4080000200110040 0x4408001204800200)])])])]),(21,.ds 0xad [(43,.c 0 0x40480010020010122 0x280080200310400 0x40700004220201682),(40,.ds 0x147 [(38,.c 0 0x40002110220110102 0x20080000020210442 0x82104200301280),(33,.c 0 0x280012000310020 0x60088402020010502 0x403004102202003e2),(7,.c 0 0x82402020310082 0x60008500020010402 0x40382112000201020)]),(7,.ds 0x3a [(44,.c 0 0x404108020310022 0x20088002020010402 0x78400e0002010a0),(33,.c 0 0x580006020110080 0x6008c40a000010002 0x4070400c220200422)]),(33,.ds 0x10f [(38,.dc 0x1bf6596c4fd32434af2944d)])]),(7,.ds 0x3a [(44,.ds 0x7559b599453580d [(62,.dc 0x1f5731be4d0ef35c861f865)]),(40,.s 0 0x44080482020110082 0x2008a082204008400 0x44302410224819022 [(38,.s 0 0x20080004204018080 0x44080080020110002 0x64000010224809402 [(49,.c 1 0x2010004901400 0x80004000118080 0x80010020819402)])]),(33,.ds 0x20d66d5b4ed0d35455 [(50,.dc 0x65973)]),(26,.c 1 0x220308484004801420 0x20006488000100082 0x38600e000811022)]),(40,.ds 0x51cd5 [(38,.c 0 0x82104204818000 0x20080090000111540 0x64002110224009702),(33,.c 0 0x60080412004018122 0x288082000910440 0x64308400224808602)]),(26,.ds 0xd5 [(50,.c 0 0x280504204010400 0x64080000000110142 0x64304100204801522),(33,.c 0 0x20080202204110540 0x38808e000810020 0x64700404204800762)]),(33,.ds 0x10e [(46,.c 0 0x8040a020810020 0x200400220110440 0x78400a200008600),(66,.c 0 0x380206000110020 0x4048c08a020010000 0x40704004220008660)])]
private def c9a_68 : Cert := .s 0 0x4042c504800108202 0x22028484a00000470 0x42404001210008e3e [(8,.s 0 0x124011400008304 0x2c188600100010 0x2100105a10108214 [(37,.ds 0x1d771dae4b11e458a31b04f [(2,.dc 0x7bdd6719b76b1664bd1c43815),(54,.c 0 0x20112410102000 0x2040002000002100 0x2560010410008200)]),(58,.s 0 0x420105800108100 0x2068084a00000010 0x2540001610008114 [(13,.c 0 0x50818100010a000 0x28084010002100 0x2560005a10008010)]),(54,.s 0 0x2048180000102010 0x2c09840000a100 0x2164015410008014 [(9,.c 1 0x128089010008200 0x8198400100100 0x10001540000a300)]),(13,.s 0 0x28190200102210 0x10808900000a100 0x2100105a10108210 [(50,.dc 0x1c6659624dd0d39ca21f825)])]),(34,.s 0 0x40008506400000450 0x508087000108200 0x2500001410008678 [(65,.c 0 0x20440101400008a20 0x2010000c410000008 0x2540007010108210),(11,.s 1 0x808a010100840 0x40500501000108040 0x50808b400008002 [(38,.c 0 0x40400108400008802 0x2000084410100000 0x4244000c010008052),(4,.c 0 0x40440108400008802 0x108481410000002 0x42540009010108010)]),(39,.ds 0x13b4d5142984e06c0c [(10,.dc 0x7bdc66d53d4d926398a71f453),(54,.dc 0x6d937498e72947e0bc25)]),(1,.ds 0xf [(56,.s 0 0x204010200010000a 0x8082000000652 0x2140000410000658 [(58,.c 1 0x8080010000450 0x2048182000100008 0x204000240000045a)]),(54,.c 0 0x440103000108202 0x2008086010000022 0x2440005410008670)]),(54,.dc 0x759b64991739c7e1544e0cc25)]),(37,.s 0 0x20502000102206 0x6044001200000a442 0x4244011001010822c [(11,.c 1 0x100100a10008840 0x2000012800100040 0x2210050220010a002),(35,.c 0 0x500112000102020 0x22000002810002440 0x42500010810008226),(33,.ds 0x10e [(2,.ds 0x83dee71577508a31582e0540f [(58,.c 0 0x520400200108000 0x22020400010000460 0x42500002210008026)]),(56,.c 1 0x120000210000648 0x42000012000100408 0x22100402200102242)]),(56,.ds 0x1c7 [(66,.dc 0x2167bdd67154228c5707c15),(54,.s 1 0x20520010010000440 0x20000500000100644 0x500012000102206 [(70,.c 0 0x40512000002002 0x2000002000102042 0x2140010010000004)])])]),(39,.ds 0x13e [(9,.s 0 0x2020504810100028 0x6002040d800002002 0x6210000121000a22a [(54,.c 0 0x20020504010002022 0x22040408000102002 0x216000d010008200)]),(54,.ds 0x831ee6d9aa5c9674c8a31b00c [(56,.dc 0x1c55d05a),(15,.c 1 0x20008010108846 0x504000102470 0x42000010800000a436)]),(56,.ds 0x7146e [(11,.c 0 0x20100500010002802 0x60000408000102042 0x42100008a10000010),(3,.c 0 0x60020500010002002 0x2010000800000204a 0x2120000210100050)]),(13,.ds 0x6e [(15,.c 0 0x6000050800000a80a 0x20020004810102042 0x202000ca10008c38)])]),(40,.s 0 0x62048410a00002010 0x20008580000102c68 0x2140105a10000c3c [(9,.s 0 0x2008414810000028 0x60008485800102002 0x6210010121000a22a [(54,.c 0 0x100110010102022 0x22008484000002002 0x2140015010008220)]),(1,.ds 0x7f0a80c [(51,.s 0 0x40110000102052 0x10800100000a006 0x214001101000807c [(11,.c 0 0x810100000a802 0x108010010102040 0x2140011210008012),(33,.c 0 0x10200102052 0x200800001000202a 0x210000121010807c)])]),(15,.ds 0x7f [(5,.dc 0x85c2a)])]),(54,.ds 0x1b6 [(56,.s 1 0x20020400010000e52 0x20100180000102444 0x40010c480000002216 [(58,.dc 0x7bdc16dd9e5d55e1b8270580d)]),(1,.ds 0xd [(11,.dc 0x1ed6d52739ca31b05a0940e),(13,.c 1 0x180010102450 0x400085000108262 0x40042c10100000a612)]),(13,.ds 0x6c [(53,.dc 0x6b526)])]),(56,.s 0 0x52c180200000a00 0x6000c480000102046 0x62500500a1000220e [(10,.c 1 0x40020400010002406 0x2000100a00100400 0x42004480a00002006),(4,.c 1 0x40002c08001010080c 0x42000580a00100010 0x22000000a1000281e)]),(13,.ds 0x6c [(53,.c 0 0x4042008100000a002 0x22000080010002468 0x4240010121010823a),(35,.dc 0x20c5711b)])]
private def c9a_69 : Cert := .s 0 0x28108580400808860 0x6040848102000070a 0x4a502003420108242 [(4,.ds 0x4ec25 [(49,.s 0 0x6000240040000890a 0x20500005400900002 0x2542005000809818 [(29,.ds 0xef [(23,.ds 0x2e846 [(46,.dc 0x177)])])]),(38,.s 0 0x60400104420800002 0x2000008840010890a 0x244000c020009918 [(63,.c 0 0x40000c020008902 0x8000004420100008 0xa440008400109012)]),(54,.ds 0x1b7 [(1,.dc 0x19b56c0c)]),(12,.ds 0x67 [(66,.ds 0x212 [(11,.dc 0x855ef7599f56d3f499153b0a3),(29,.dc 0x85d5b28865)]),(29,.ds 0x83d5b3b047 [(51,.dc 0x66ca21945f07c0c)])])]),(38,.s 1 0x420400004020801740 0x20002188000108d48 0x40208c40081980a [(63,.c 0 0x2040008400111002 0x8000000400018d0a 0xa44000c020009a00),(66,.c 0 0x2088400118808 0x2000004400011440 0x4240208c020009a08)]),(39,.ds 0x1b74ec0c [(10,.dc 0x2127bd3f494ec28c8419455),(12,.c 0 0x2000500020110822 0x6800040842001810a 0x6a100001400109240),(16,.ds 0x84 [(65,.dc 0x83dee715b64f925450a31341e)])]),(16,.s 0 0x28002180400100922 0x20500001400801642 0xa542181000911208 [(66,.c 0 0x40002000400010828 0x2008080400110440 0x250a001000001e28),(51,.c 1 0x508001000001308 0x8000100000900968 0x8500001400111242),(46,.c 0 0x2002400000910820 0x8100400400010448 0xa542001400101240)]),(54,.ds 0x1b7 [(1,.c 0 0x2002102400900822 0x8108080400008442 0xa542083020108240)]),(12,.ds 0x67 [(66,.s 0 0x40400001420000a20 0x102080400108040 0x4250a003020009200 [(10,.dc 0x849ef755c54bd25458ec1f856),(3,.c 0 0x40002000400008008 0x2008082400101040 0x250a003020009208)]),(29,.s 0 0x8100500420108042 0x2200848002000042a 0xa100003400009d68 [(49,.dc 0x63c53)])])]
private def c9a_70 : Cert := .s 1 0x402004080220100670 0x9a00090094c 0x202840e200800c3c [(58,.s 0 0x40428486000802102 0x800808300010a84c 0x4a400401200008d3e [(65,.c 0 0x22020004200802030 0x2050000100010a000 0x250000320001883c),(56,.s 1 0x202008080200110450 0x4800048000090094c 0xa00000220081281e [(53,.ds 0x1aa [(10,.c 0 0x520002200810002 0x2000082000110402 0x4a500000200002404),(69,.c 0 0x2020002200910012 0x40000200001014a 0x250008020010201c)])]),(16,.s 0 0x2028404000810828 0x48028485000102044 0x4a40000120001210e [(10,.c 0 0x420404200810002 0x2000480000110402 0x4a400001200002404)])]),(16,.s 0 0x68028415000002120 0x2848c00090084c 0x6a00000920081280c [(10,.c 0 0x2020404200810402 0x40004498000110002 0x4a104019200002404),(50,.ds 0x1ff71d945d93749c5a0580e [(3,.c 0 0x48104005000802042 0x2000440000001000a 0xa100005200112048)]),(9,.s 0 0x2020410200110120 0x68028488000012000 0x6a100005200902200 [(1,.dc 0x71daa4dd27434ba2942e0780c),(3,.c 0 0x42020018000810008 0x28128485000012000 0xa10000d200102208)]),(1,.s 0 0x2009800081082a 0x8100005000012046 0xa10008d20010282c [(51,.dc 0x7b99b4950e2985d0dc2a07415)]),(56,.c 0 0x42020010200110100 0x28128480000012040 0xa10000820090284c)]),(36,.ds 0x127 [(1,.s 1 0x40002c088200100250 0x800809900080082c 0x8000001220902a5e [(10,.c 0 0x2020010220802402 0x4088020002002 0xa004001200100404)]),(39,.c 0 0x20400220902a50 0x2000408020002528 0x6a000001200100674),(13,.dc 0x6acbb1b447)]),(56,.ds 0x2138346d [(53,.s 0 0x202000a02080200a 0x28000080020102506 0xa10008a20010024c [(66,.s 1 0x2020000200100450 0x4000008a00010004c 0x200008a22000241c [(9,.c 0 0x2020002000102000 0x4000008a000002008 0x42100000200100200)]),(4,.dc 0x83dfd5753b438a60981b0540f)]),(69,.c 0 0x2000410220902012 0x104400020002342 0x210408a200100a1c),(1,.ds 0xd [(51,.c 0 0x2000010220102012 0x108000020002242 0xa100000200900a5c)])]),(1,.s 0 0x802001402080a80c 0x408e020102042 0xa00400a200008c3e [(51,.dc 0x19c3bc4f),(9,.c 0 0x2000006000102022 0x802009a00080200a 0xa020014200808220)]),(15,.s 1 0x400004088020108b48 0x2020090200900470 0x200840c20000ad38 [(37,.s 1 0x400020000200008f48 0x2000012000900528 0x200040222010a240 [(2,.c 0 0x2020410220800020 0x20000402020100540 0x4a000002200108024)]),(2,.dc 0x1ad578a7150440ac16)]),(13,.dc 0x1ab65cbb1b45a14847)]
private def c9a_71 : Cert := .ds 0x86 [(39,.ds 0x13d49c6d [(9,.s 1 0x6000000900000230a 0x10010c000901028 0x60120405800813122 [(63,.dc 0x7fc66)]),(12,.ds 0x65 [(66,.c 0 0x42020000800011420 0x120005800110040 0x210000d000001c2c),(56,.c 0 0x120408000011802 0x2200040080001054a 0xa10010880010100c)]),(56,.c 1 0x400120008000800d44 0x2040100800110548 0x214040880081200e)]),(40,.s 0 0x40008415000802226 0x2800a584000102540 0x4a04218180011020e [(11,.s 1 0x800a580800100800 0x40108415800803040 0x8100185000113042 [(65,.dc 0x8311d)]),(12,.s 0 0x42000410800010528 0x2800a580800110004 0xa10210500010166c [(1,.dc 0x15f46c0c)]),(56,.ds 0x849c6 [(1,.c 0 0x204001080081000a 0x8000000110642 0xa14218080010224c)])]),(12,.ds 0x65 [(66,.s 0 0x40424004800010220 0x2008180011084c 0x4240c001000001e0c [(49,.c 0 0x40520005800011200 0x2020000800110460 0x2502005000001e2c),(56,.dc 0x2127bdc667c661745707415)]),(56,.ds 0x1c5 [(1,.ds 0x6a9674780c [(51,.c 0 0x500000000111202 0x2008000000010042 0xa508100000001a0c)])]),(36,.ds 0x125 [(50,.c 0 0x2004100000101022 0x20004400800010542 0xa00040180001182c)])]),(56,.ds 0x1c5 [(66,.c 1 0x400102080000002e44 0x2000080800110048 0x212e00080001200c),(1,.ds 0x1aa59d1e1b00c [(51,.dc 0x7f5d7588a31b44f0540f)]),(13,.dc 0x6a9674786c)]),(36,.ds 0x125 [(50,.dc 0x85dfd65d1e2946c0540c),(13,.ds 0x4786c [(53,.ds 0x6a967 [(5,.dc 0x7f9ef6d58e5995b2106e0b80c)])])]),(13,.ds 0x4786c [(53,.ds 0x6a967 [(5,.dc 0x7f9ef6d58e5995b2106e0b80c)])])]
private def c9a_72 : Cert := .s 0 0x206850e800800828 0x2802a484800100544 0x4a44608a02010020e [(28,c9a_68),(34,c9a_69),(33,c9a_70),(4,.s 0 0x12e58c800108000 0x6002840580000210e 0x6214608900000b016 [(63,.ds 0x1ff759c75180e [(11,.ds 0x19b46cec1b05f [(56,.dc 0x7180c)]),(29,.c 1 0x810000902000810c 0x1800010111a 0x8128415800009016)]),(58,.s 0 0x128105800802804 0x40428484800108102 0x4254040100000b116 [(65,.c 0 0x22060004800002010 0x20500001000903000 0x254210180080981c),(3,.dc 0x2127bdd663d741f86d07c0d),(49,.dc 0x18e5d127)]),(11,.ds 0x19e3b0ba28c5a [(56,.c 1 0x204a088800000810 0x10c198000901000 0x2144410820803012),(40,.ds 0x1471fc6e [(36,.dc 0x8be16839ef67d8f56d454980e)])]),(40,.s 0 0x4010219402080a004 0x20008405820003102 0x22102181000109116 [(54,.ds 0x1b52987f [(56,.dc 0x20b71cbf1080c)]),(3,.dc 0x82dc756d370780c)]),(23,.s 0 0x20026484000902002 0x2010040900000a10e 0x2146081800108014 [(51,.c 0 0x2040000020102012 0x800002080210a 0x2148001000808014),(29,.c 0 0x22060404800800012 0x2000040102010010a 0x214208982000811c)]),(29,.ds 0xec [(51,.c 0 0x2048100000101010 0x108000020000108 0x42140001020009016),(53,.ds 0x1aa5993b2987f11c16 [(56,.c 1 0x12208800000010c 0x2040100000101118 0x2142088020001016)])])]),(16,c9a_71),(12,.ds 0x66 [(3,.s 0 0x4042c504020100202 0x812848d000008048 0x4a504003020009242 [(65,.c 0 0x200610a020100008 0x20024010020008000 0x252201f000009208),(49,.c 0 0x2022414020100000 0x4040040502000800a 0x42502001000109242),(40,.dc 0x51d26)]),(36,.ds 0x125 [(50,.dc 0x85dfd65ca50540f),(40,.ds 0x59d42 [(11,.c 0 0x48002510020100002 0x22008480820000042 0xa00a101800101800)])]),(40,.s 0 0x8102504820008824 0x60000494820100142 0x6a10a010000009506 [(9,.c 0 0x68102590000000122 0x22008406000101002 0xa10a186800009220),(37,.ds 0x12d [(10,.c 0 0x2000502820101000 0x8100410820000400 0x4a100012000009006)])]),(56,.ds 0x1c5 [(66,.c 0 0x42028000800001400 0x52c080820100240 0x250600a020001e04),(1,.ds 0x6a99e59c0c [(35,.ds 0x11b [(10,.c 0 0x404008820101002 0x2000002820000400 0xa50618a000001006)])])]),(15,.ds 0x7d [(29,.ds 0x678ec [(53,.dc 0x1fd7bdaa5955e4bc2e0540c)])])]),(40,.ds 0x16750925 [(11,.s 0 0x60000514820808802 0x8100485820102040 0x6a10a01300000a002 [(54,.c 0 0x2002102020902802 0x28108485020002042 0xa142017000108040)]),(56,.ds 0x849c5 [(1,.ds 0x4b11e1b00c [(51,.dc 0x19b3b035)]),(13,.c 0 0x6200a492000102100 0x28108580000802408 0xa142102800900240)]),(15,.ds 0x7d [(29,.ds 0xec [(51,.dc 0x217674bf28c420540c)]),(13,.c 0 0x800a196000902020 0x22048006800002548 0x4a04258080010820a)]),(13,.ds 0x6c [(35,.dc 0x4b11e)])]),(36,.ds 0x125 [(50,.dc 0x85dfd65d1e2946c0540c),(13,.ds 0x6c [(35,.ds 0x11e [(39,.c 0 0x62000008000002122 0x28000001800102042 0xa000109000900e60)]),(53,.c 0 0x8022180000902002 0x2200000800000256a 0x4a442189000100228)])]),(13,.ds 0x1f46c [(53,.s 0 0x8022182000902002 0x6044000200000a742 0x4a442188000108228 [(56,.ds 0x71db5 [(66,.c 0 0x202200a000100008 0x120080000002440 0x4250208a000002208)])]),(35,.ds 0x4b11e [(39,.c 1 0x440000008800008f40 0x8100100800900060 0x6810010800080a122),(56,.dc 0x71d8e4b91c2986f)]),(56,.ds 0x1c5 [(66,.dc 0x849ef6395c4b05e),(1,.c 1 0x400444088000100e48 0x20200a180000900040 0x20244e00a00000200a)])]),(56,.ds 0x1c5 [(66,.c 0 0x4052c000820000200 0x2028000800100440 0x250608a020100a0c),(1,.ds 0x7f5d765d8d574ef28c4f0540f [(10,.c 1 0x8002180800100404 0x206000a800800000 0xa04618a020100006)])]),(15,.ds 0x7d [(29,.ds 0xec [(51,.dc 0x85d9d59cbf28c420540c),(53,.ds 0x6a967 [(5,.dc 0x8b60d7f55b28c2f0540c)])])])]
private def c9a_73 : Cert := .s 0 0xc0000402020a0290e 0x10040040a2010a2c2 0x10060a12e10a08acc [(65,.ds 0x20c589141942a [(26,.s 0 0x20302c00100884 0x120050c10801028 0x201000122148018a4 [(9,.s 0 0x60002c04800028 0x20120210c10001000 0x140352014101208 [(33,.dc 0x839aa5a9535092c434bf0bc1b)]),(54,.c 0 0x20060212404000000 0x20500140400900020 0x5401020148008a4),(58,.ds 0x1d7 [(28,.dc 0x82d675550f394d61743a07415)])]),(29,.ds 0xef [(7,.ds 0x3a [(44,.s 0 0x20000812000101080 0x20002c00208008 0x20120910c20209020 [(54,.dc 0x82dc76d5ae59d163bcad1f42f)]),(56,.c 0 0x20020850400900000 0x20100000e20200008 0x140842220101080),(5,.c 1 0x100060842000101080 0x50e00b08020 0x40002e20209080),(15,.dc 0x8392f47116438ec2f4a21f81b)]),(56,.ds 0x1c5 [(53,.c 0 0x20020000220001000 0x40042020300008 0x20140102200a0100c),(47,.c 0 0x100100a20101000 0x20040800820000000 0x140802200a0180c)]),(15,.s 0 0x10282080082c 0x20a50820101000 0x20020a1260000900c [(54,.dc 0x6d815)])]),(56,.ds 0x1c5 [(53,.c 1 0x20042010a0000c 0x40140200301280 0x2004000220080328c),(47,.c 1 0x802810a0080c 0x40100a00101280 0x20040002200a03a8c),(58,.dc 0x75c3d)]),(58,.c 0 0x20020b00410803820 0x20440040e0020a008 0x460a02a10109084)]),(62,.s 0 0x10440102820802828 0x40000022001022c0 0x10460a10e301002c8 [(10,.s 0 0x20a10430900080 0x10440000a20008400 0x14460812e1080b000 [(26,.s 0 0x20212400900084 0x14460200600001000 0x10440102204101484 [(35,.c 1 0x2804000484 0x310810901000 0x10000012010801084),(28,.c 1 0x4000002010100084 0x4020310204000400 0x102604100484)]),(2,.dc 0x16219815),(44,.ds 0x162 [(7,.c 1 0x60802810001080 0x110c00108400 0x4001242000b480)])]),(2,.s 0 0x20b12010801020 0x10440002a20100040 0x14460a10a30001004 [(26,.s 0 0x410040300a04000060 0x414020010010801000 0x60012a14901044 [(58,.c 0 0x4420300a00001020 0x60002804100040 0x4440002214801004)]),(15,.dc 0x8112d3b07f)]),(12,.ds 0x65 [(34,.c 0 0x1004240008a8 0x4000002400101040 0x14400102024009228),(26,.c 0 0x10020310804000028 0x100000028001008c0 0x4400102004001aa8),(15,.ds 0x7e [(29,.c 0 0x20300820108040 0x4000810020000028 0x208128000098e8)])]),(26,.ds 0x81cd6 [(58,.c 0 0x200020300c108008a0 0x4420000e00100040 0x204440202214000088)]),(15,.ds 0x7e [(29,.ds 0x4b91c3b07d [(47,.dc 0x17f4343d)])])]),(10,.s 0 0xc0000702024102002 0x90040042200201482 0x50060c10634803080 [(35,.ds 0x11f1fc65 [(58,.s 1 0x940804202404 0x100100200810b01080 0x180100142010803006 [(15,.c 0 0x180000a02010901082 0x80400042800008402 0x14040090081080b004)]),(56,.s 0 0x90000340820100084 0x50000002824202402 0x40100152014903006 [(47,.dc 0x21f5f965398be2886d19815)]),(2,.ds 0xef1f816 [(26,.dc 0x856045192d398d72f8660540d)])]),(15,.ds 0x7f [(12,.ds 0x75d6d598ef1f8650e816 [(34,.dc 0x21d8117759d574b5163b00d)]),(2,.c 0 0x90440302220100002 0x80020852010800402 0x50460c10230808004),(58,.c 0 0x80020a02410900082 0xc0000542000002402 0x40460d0061080a000)]),(2,.ds 0x75cef19416 [(26,.s 1 0x40000540004100404 0x80120250010901000 0x40100512010801006 [(33,.c 1 0x42010100006 0x40000050204900400 0x80020602204000406)]),(56,.ds 0x1c7 [(54,.ds 0x206759c56d9af5fd473b815 [(46,.c 1 0x802010300404 0x100010000a00400 0x100402020100004)])])]),(58,.ds 0x1d75983a [(56,.ds 0x1c7 [(54,.c 1 0x120840410a00400 0x740004302480 0x80100502414802002)])]),(56,.ds 0x1c7 [(54,.c 1 0x120850410a00400 0x740024302480 0x80100512434802002)])]),(68,.ds 0x2d [(44,.s 0 0x20000010240030a006 0x1201000216a 0x210440010c3020822c [(7,.dc 0x75db75191f3bce528c650f42a),(12,.ds 0x67 [(3,.dc 0xdc1b)])]),(12,.ds 0x65 [(34,.c 0 0x4040040202000012a 0x200000042400308002 0x2104000004202092e8),(58,.c 0 0x400602000101182 0x4280020006a 0x24040044000020912c),(69,.c 0 0x612820001122 0x10000440820300248 0x2100000020001093c6)]),(58,.s 0 0x240000202400102086 0x201080016a 0x240440000e10a0a02c [(46,.c 0 0x4040220000a080 0x400002000b02068 0x200440000610a080ac),(42,.c 0 0x40040002a0000a1c2 0x40004200090202a 0x200440000e108080ec)]),(69,.dc 0x22d5d02a)]),(44,.s 0 0x800001020240029aa 0x20812410102042 0x10460910c34008228 [(2,.ds 0x21c718ed1f8670a816 [(26,.ds 0xd5 [(64,.c 1 0x200000002004000106 0x100110010101120 0x120012810001026),(58,.c 1 0x200100000014100044 0x80000102000101162 0x80120002810001106)]),(21,.ds 0xad [(64,.c 1 0x20900810300004 0x10100010800201120 0x10100102000101006),(29,.ds 0x6ddad508ef [(47,.c 0 0x80040800020001142 0x100100820200022 0x140902000101064),(12,.c 0 0x80000012020001122 0x20000820300040 0x80120102800201006)])])]),(12,.s 0 0x10500100020108202 0x20810c2020004a 0x90520812400009bc0 [(5,.s 0 0x80020912400000022 0x80000002804308042 0x410420810c04209200 [(29,.dc 0x21d5fd474b51e3b0ae1f83d),(7,.c 0 0x102004108082 0x20802c00200002 0x420910404009020)]),(26,.ds 0x450d7 [(53,.dc 0x205755c55992c3584d10c3a),(40,.c 0 0x8000001280400010a 0x80000102000100802 0x10100100804001ac8)])]),(21,.ds 0xad [(64,.c 0 0x10060002800200808 0x10100100800102020 0x14091241020212a),(56,.dc 0x1c61381d)]),(56,.s 0 0x80020812410002982 0x4000280410204a 0x560910c34000208 [(64,.c 0 0x10020810c10000902 0x10100100800102000 0x14091241400210a)])]),(26,.ds 0x11435865 [(11,.ds 0x859c52e85a [(46,.dc 0x1d75d11519c33),(58,.c 1 0x200100240014101000 0x40e00900840 0x100202e10001042)]),(2,.s 0 0xc0060600a04000140 0x120650010901020 0x140012a14801066 [(64,.c 0 0x10060410a00001120 0x40020442804100002 0x50140002214801006),(58,.ds 0x1d7 [(28,.c 1 0x40000042010100006 0x40040a04100160 0xc0060602a04000046)])]),(5,.ds 0x2166a96a2f42d [(58,.ds 0x1d5 [(28,.c 1 0x440214000020 0x20640c001000c0 0x80020002e04000062)])]),(58,.ds 0x1d6719b56b16c4b4d51981d [(1,.c 0 0x40202a041000c2 0x2004241000000a 0x560000e14801040),(28,.c 1 0x40040a14000048 0xc0000442000100188 0x60202e041000c0)]),(23,.dc 0x1c56a96a2f446),(56,.c 0 0xc004040280400010a 0x20252410100002 0x10160210e140012c8)]),(5,.ds 0x2d [(53,.ds 0x6a865 [(66,.s 1 0x20040030308000 0x100000402001012e0 0x1002000220020b2c0 [(2,.c 0 0x10020040030001020 0x10400000220308040 0x40400042210209024)]),(58,.c 0 0x20042010803022 0x440002200302042 0x4400402102090a4)]),(12,.ds 0x65 [(34,.c 0 0xc0400402020000022 0x80000042400308002 0x504004004202092c0),(58,.c 0 0xc0000e42000001022 0x400002800300042 0x400a408002090a4)]),(58,.ds 0x1d7 [(7,.dc 0x859742bc3a),(6,.dc 0x15545033)])]),(12,.ds 0x65 [(34,.c 0 0x40400400420100102 0x80000042400201808 0xd0500402020009bc2),(58,.ds 0x1d571dac5d16a470450e80d [(66,.s 1 0x20800800201848 0x10020080030808c 0x1208020000090c4 [(42,.c 0 0x40420040800001000 0x20002800100848 0x50004200000988c)]),(47,.c 0 0x800008020001011c2 0x80500402800000002 0x50080000020994c)]),(56,.c 0 0x901206008200012c0 0x50000850820100102 0x40100812000201bce)]),(58,.ds 0x1d7 [(7,.c 0 0x40020c02410802002 0x44004280030200a 0x560800e10a08088),(6,.ds 0x33 [(42,.s 0 0x80020002e0000a802 0x100002010902046 0x540040e1080800c [(66,.dc 0x212759c66bd1f45ce517415)]),(56,.ds 0x1c5 [(53,.dc 0x85daa4b10e2f4ab2983606c15),(47,.c 1 0x200000800010b0084c 0xc0040400a00100040 0x40002a00a0280e)])]),(56,.ds 0x1c5 [(53,.c 0 0x460000200100000 0x4002004200020210a 0x40540002210802106),(47,.c 1 0x20000080001090080c 0xc0040400a00300100 0x40002a10a0280e)])]),(56,.ds 0x1c5 [(53,.c 1 0x20042010b0000c 0x101000402001003c0 0x10100002220a022ce),(47,.s 0 0xd01004002200023c2 0x2820302006 0x101008022109002cc [(11,.c 1 0x200040800a10300040 0x40000400020900842 0x40040402a20202002),(54,.c 1 0x100800010900244 0x400020003001c0 0x140402020a02206)])])]
private def c9a_74 : Cert := .s 0 0x90500104820008a80 0x34008004820203502 0x2450090000010b352 [(5,.ds 0x21f819b65893b2102a [(7,.c 0 0x2004800080011a080 0x24408108020202020 0x440900830019022),(28,.c 1 0x4000808010102046 0x440100000308260 0x444800880020a206),(13,.dc 0x8711e),(2,.ds 0x17 [(67,.c 0 0x80040800820011000 0x400100820110060 0x448908000209024),(12,.c 0 0x20008900800101040 0x14408008820200020 0x30400800020019066)])]),(2,.s 0 0x10000904820101450 0xb4000004830010102 0x80008808010219456 [(58,.ds 0x7d5d76dd9c47ce52bc851fc0d [(67,.dc 0x21c7159b4d484),(56,.ds 0x20e7159b46cab210671180c [(4,.dc 0x20c6d847)])]),(56,.ds 0x1c56d99b14c47 [(21,.ds 0xab [(65,.dc 0x20c46cef)])]),(54,.dc 0x1f76d853)]),(16,.s 0 0x80008104000112880 0x1444800c800202200 0xb0440800800011fc0 [(1,.ds 0x71db666d37478a519c5a14c0c [(39,.ds 0 [(10,.c 0 0x900000110402 0x10040008800210082 0x10140804800003480)])]),(56,.ds 0x1c7 [(54,.c 1 0x420008808000200f40 0x108108000302080 0xa0100900000012140),(35,.ds 0x11b [(39,.c 0 0xa0000800800011d00 0x100108800212000 0x301009000001036c0)])])]),(28,.ds 0xe7 [(65,.dc 0x831c76d9624ed37478ae1b03f),(39,.s 0 0x80000104000102a10 0x1404000c80020a0c0 0x100409008101083d2 [(10,.c 1 0x80000808010208402 0x10040100800300480 0x9004000c80000a082),(56,.ds 0x23487204718a21b84f0e827 [(11,.dc 0x81d62398a51b0350940c)])]),(54,.s 0 0x48904000102050 0x1050800400020a600 0x94540800010008352 [(7,.c 0 0x50010400010a080 0x4008004010202402 0x4540900010008012),(11,.c 1 0x4000800010100052 0x40100000308840 0x404800400020a012)]),(13,.ds 0x6c [(64,.c 1 0x4008800810200012 0x8100800308d00 0x400000400000ad12),(35,.c 1 0x800810300250 0x480000100000108dc0 0x40000010080020a612)])]),(54,.ds 0x20b6dd3f2bc42 [(62,.dc 0x819d76d9621b03e),(1,.c 0 0x40000010002010ae82 0x1050800c020202002 0x410540904000008e50),(13,.c 0 0xa000010800010a980 0x30508004000202600 0x9054080c000008bd0)]),(39,.ds 0x13b [(10,.dc 0x87e065893f46ca21b0651543e)])]
private def c9a_75 : Cert := .ds 0x84 [(51,.s 0 0x84100000000012926 0x900080002003102c2 0x141008002009032c4 [(66,.c 0 0x105080002000038a0 0x40008800000112040 0x50500800200211224),(54,.s 1 0x8800000b00004 0x10040000000100be0 0x90048000000a102c6 [(13,.ds 0x6e [(21,.c 0 0x80040800000012982 0x508000000202022 0x10540800000110260),(23,.c 1 0x84000800000110102 0x100000000900ae0 0x841080000000123c2)])]),(58,.ds 0x759c7438ba294661183505c0e [(13,.c 0 0x80008800000012982 0x8000000b02060 0x4500800200a10022)])]),(38,.ds 0x137 [(54,.s 0 0x494000008000102182 0x4b0000084000a00244 0x404080c000a12306 [(11,.dc 0x20c81dd62e8ae28c6c1680c),(10,.c 1 0x4000800000300484 0x400008c000a02000 0x80000088000112086),(58,.c 0 0x80040800000010180 0x400084000b10040 0x24440804000a02006)]),(33,.s 0 0x30000884000900040 0x74000088000202406 0xc40008082001129c6 [(9,.dc 0x13b1b04f),(58,.c 1 0x200000884000b00444 0x800000802001109c0 0x20000004200a12006)]),(39,.s 0 0x10000004000900a84 0x3400000c000203440 0x60000800000813f46 [(67,.c 0 0x804000103440 0x8000000c000012000 0x80000800000a11644)]),(21,.c 0 0xb0400084000003b80 0x20000880000302440 0x50400804000111246)]),(39,.s 0 0xe0000400800012986 0x14000008a00310240 0x70000c00200903666 [(54,.s 0 0x80000400000910aa6 0xa4000408000212542 0x200408000001027c4 [(64,.c 1 0x4100808000102404 0xb00920 0x4100408000a12006),(56,.c 0 0x80040c00000110082 0xa0100408000012542 0x140808000a02a04)]),(56,.s 0 0x90100400a000112c0 0x408800b10804 0x70100808200a01bc6 [(10,.c 0 0x90100400200111082 0x80000c00800a10402 0x50100808200803404),(13,.c 0 0xe0000c00000012982 0x20100408800a02002 0x50100808200910240)])]),(56,.ds 0x1c7 [(54,.c 1 0x400000080000b00e44 0x800408800001101c0 0x20040c00000a12006),(21,.s 0 0xb0500400200003382 0x20000480000302846 0x50500800200211a04 [(10,.c 1 0x100880800202404 0x10000000a00301080 0x90100480200013086),(35,.dc 0x17f5711b2aca7168370540d)])]),(21,.ds 0xaf [(64,.dc 0x2066d97f5d10e2aca714c2a)])]
private def c9a_76 : Cert := .s 0 0x80008804800801db0 0x10448084a20100240 0x74440c00220803636 [(3,.s 0 0xe4008480000112092 0x30508088220202208 0xd4500c00230811212 [(49,.s 0 0x240402030a088 0x30500404020003240 0x5050280000021921a [(67,.dc 0x869372fca3),(62,.ds 0x1f3 [(6,.dc 0x1f77598f4c8bd28c841bc65),(23,.ds 0xbd [(16,.c 0 0x800000910080 0x4002000000012008 0x14402804000802200)])]),(23,.ds 0xbf [(64,.dc 0x4dcba28c0c)])]),(44,.ds 0x1624dce60d425 [(7,.s 0 0x500104020108080 0x2400800c020203002 0x2450090001001b00a [(4,.c 0 0x2040810000010a088 0x2410800c030202000 0x50090403000901a)]),(15,.s 1 0x200400808010008048 0x4000100000101252 0x440000c02000b21a [(51,.c 1 0x8800010001250 0x10408100000108008 0x1040000002000b25a)])]),(6,.ds 0x7dd341f835 [(28,.c 0 0xc4008404010002002 0x880c000302048 0x4500800210108042),(23,.dc 0x8757e5d10d2e8a62147d0d80d)]),(15,.ds 0x7f [(29,.c 0 0x220008404020108080 0x40000c8c020800008 0x2e4008800200809012),(38,.ds 0x56d34 [(65,.c 0 0x2040000c00000a080 0x20000800010803008 0x400808210909210)])]),(38,.ds 0x137 [(33,.ds 0x10e [(66,.dc 0x8de154d90f3b8e621425)])])]),(49,.ds 0x635743b07f [(65,.s 0 0x2000200000010a884 0x20500004800a03020 0x5428040008198b4 [(9,.c 0 0x20000804000811020 0x102000000112000 0x2014280080020b200),(29,.c 0 0x40804820101010 0x20000004820a00820 0x142800000a098b4)]),(66,.ds 0x217811c5 [(16,.s 0 0x40002000800010884 0x10500004800211600 0x10502804000101ac4 [(5,.ds 0x11b29c6e1943f0dc2d [(58,.c 0 0x4000000001030a0 0x40000800800012040 0x40402800000211024)]),(13,.c 1 0x400002000800200e40 0x400008008001100c0 0x40002804000212000)]),(21,.s 1 0x400000800800201e50 0x102000800302084 0x10102804020003454 [(5,.ds 0x2e [(6,.c 0 0x800020103020 0x40400000820002040 0x40402800000201024)])])]),(56,.ds 0x7151f2100c [(21,.ds 0xaf [(64,.s 0 0x102400800012904 0x10040400800211400 0x10142800000103014 [(1,.c 1 0x2000800202c04 0x40800800301010 0x42800000013016)])])]),(21,.ds 0xaf [(64,.dc 0x8117f5d8ab294871b8530a80e),(16,.ds 0x84 [(38,.ds 0x137 [(54,.dc 0x1b6294861b0530f40c)])])]),(16,.ds 0x84 [(38,.ds 0x137 [(54,.s 0 0x94002004000002986 0x410400004000900240 0x404442800000812206 [(10,.c 0 0x90040800000110080 0x90400004000800400 0x4442804000812006)])])])]),(44,c9a_74),(28,.ds 0x3987f [(10,.s 1 0x10440800210208400 0x100088000302484 0x1054048ca0000a004 [(1,.c 0 0x10440004a00308080 0x10000804810000402 0x54088821020a006)]),(4,.s 0 0x84108404010002884 0x60008c84000102102 0x64140800a10200116 [(64,.s 1 0x40800210300010 0x44000008000102906 0x4404840ca00202016 [(15,.c 0 0x40008c04000102012 0x1404840ca0000a100 0x50040800a10008816)]),(58,.c 1 0x60000880010108006 0x80040080a00300990 0x60048404a0020a016),(39,.ds 0x831f34ed362aca71080c [(66,.ds 0x8557d4d11f43caf2887f1783e [(56,.c 1 0x40000808010102004 0xa00300890 0x440000008a00202014)]),(15,.dc 0x6dd7e4d51f43ce52987f09815)]),(15,.ds 0x5f9771fc4605c0e [(62,.c 0 0x48004a00102090 0x4008804010002000 0x40880a10008814)])]),(56,.s 0 0xe0108408000002184 0x30448080a00102240 0x10540808a10000286 [(11,.c 1 0x48008a10200840 0x40008808000300002 0x60040c80a00002042),(21,.ds 0xaf [(64,.c 0 0x50040400a00002102 0x8808000302002 0x10140800a10100004)])]),(39,.ds 0x5d13d [(65,.c 0 0x20040004a00202220 0x20000800010102000 0x40808a10208a84),(21,.ds 0xaf [(64,.c 1 0x40000808010102006 0x40000200300920 0x4004040ca00202006)])]),(21,.ds 0xaf [(64,.c 0 0x10000400200102922 0x40048c00800202002 0x50040804210100004)])]),(16,c9a_75),(39,.ds 0x5d13d3b07f [(65,.c 0 0x40004a20a02a30 0x20000804020103000 0x20140808a00209294),(56,.ds 0x1c7 [(54,.dc 0x714bd2aca61b0530d80c),(21,.dc 0xab2986714c36)]),(21,.ds 0xaf [(64,.dc 0x1b62aca714c2a)])]),(56,.ds 0x1c7 [(54,.s 0 0xb0448480020002b80 0x20108480000a02404 0x10540800020900254 [(1,.c 1 0x400008080000a00e04 0x488800001000d0 0x40800020a02056)]),(21,.s 0 0xb0500400220002b82 0x20008480800302006 0x10500880220101654 [(66,.ds 0x2125703f [(11,.dc 0x85e043bca51bc66)])])]),(21,.ds 0xaf [(64,.dc 0x2046d99b5fd0e2aca714c2a),(29,.ds 0xec [(51,.dc 0x85d9d5fd0e2b40c)])]),(15,.ds 0x7f [(29,.ds 0xec [(51,.c 0 0x40040800020800830 0x84000000220101142 0xc4048800200009196)])])]
private def c9a_77 : Cert := .ds 0x87d62 [(53,.s 0 0x20100024110128 0x4020008000218006 0x1050000102400932e [(7,.c 0 0x520001000118080 0x4020108024210028 0x50010102400b03a),(13,.c 0 0x10520001000018320 0x20108000310008 0x1450010100010a212),(4,.ds 0x7d19c27 [(2,.ds 0x811f775dae4fcec1984709815 [(26,.dc 0x6a96628c67)])])]),(68,.s 0 0x10000104020103030 0x1040401c82020010a 0x20040401900000b1b6 [(9,.c 0 0x5800013022 0x200000018800218108 0x20000011100030b202),(16,.c 0 0x404118000111122 0x1000000580021008a 0x21040401d0000031a4)]),(3,.s 0 0x80000100004112092 0x8000401800021800a 0x1050411502420a210 [(62,.c 0 0x404018020118088 0x14000005020011200 0x1040411d00400b218),(12,.c 0 0x8040401802021808a 0x10100005020111202 0x1050411d004209218)]),(26,.s 1 0x200100005004100284 0x4404118000101922 0x450401d800011386 [(4,.c 0 0x90000104804000910 0x1440401c800101002 0x4504119004001096)]),(13,.ds 0x205714ae1b05a [(4,.c 0 0x90000105800108980 0x1450401c800200000 0x8050401100000a992),(35,.dc 0x7191b2aca51f82a)]),(21,.ds 0xad [(7,.c 0 0x104105020101082 0x404018020200022 0x5000158000110b0),(4,.c 0 0x90000104820100910 0x1050401c820201000 0x504119000101016),(36,.c 0 0x80404018020011922 0x10000001820210002 0x10404119000101224)]),(4,.c 0 0x90000104820101012 0x1450401c820000100 0x80504019000009896)]
private def c9a_78 : Cert := .s 0 0x9052461c820801020 0x140000c4a20110102 0x4504019200819ba6 [(6,.ds 0xcc1d [(42,.ds 0x554d72147f [(68,.c 0 0x4a20811022 0x404018820118048 0x20040405820000b00e),(13,.c 0 0x120004800812860 0x80020040a00110002 0x8050401c20000a04a)]),(68,.s 0 0x200000701020018006 0x4020113062 0x20040401d000a0b02c [(35,.dc 0x11c0a80f),(33,.c 0 0x604220118002 0x40441c020a00068 0x200404019200a1a02e)]),(21,.s 0 0x424710800011022 0x120405820112040 0x50401d02020380e [(67,.c 0 0x80000100220111000 0x404018820210068 0x8050401d20020302c),(33,.c 0 0x420600220010822 0x24618000310048 0x50401d22020200e)]),(44,.ds 0x1652146f [(26,.c 0 0x84424118000011822 0x80020000804110048 0x450401d80400100e),(36,.dc 0x7d9672105a0bc0e)]),(26,.ds 0xd7 [(62,.dc 0x7d9ac5b13247cba2102a),(16,.ds 0x84 [(38,.dc 0x21c5b132)])]),(13,.ds 0x6c [(35,.c 0 0x1000902822 0x4504018800002042 0x84504219000118000)])]),(44,c9a_77),(68,.s 0 0x10000204a20101212 0x104044dc820000128 0x2004040192000093be [(13,.ds 0x6c [(64,.c 0 0x10000414800818122 0x21000004d800202008 0x20000044120011a112),(35,.ds 0x478be2b80c [(16,.c 0 0x2000002118000100a0 0xc8800112102 0x200404009000a02382)]),(21,.s 0 0x4046980001021a8 0x481000202202 0x10040401920001033a [(38,.dc 0x65d474fd362b84e10c1b)]),(16,.c 0 0x404614000810122 0x2000006c9000012008 0x200404051200102382),(23,.ds 0xbf [(8,.c 0 0x40421800010a100 0xc5000802200 0x10040401d200808310)])]),(16,.s 0 0x4618000b100a2 0x1040040020001130a 0x210404059200a01224 [(43,.c 0 0x100000010200011122 0x400080800b1000a 0x100400005a00a0128c),(38,.c 0 0x1040421c000801102 0x110004240200210008 0x100400018200111386),(35,.c 0 0x404218000811122 0x10000201800110280 0x210404059000301386)]),(21,.ds 0xaf [(8,.c 0 0x110004290200001110 0x1040428c820200000 0x100400005a20101214)]),(23,.ds 0xbf [(8,.dc 0x229898bd1fc4d)])]),(26,.ds 0xd7 [(62,.ds 0x1f60bc27 [(3,.c 0 0x10020205000910280 0x4404298000011008 0x14404011204101290),(16,.s 0 0x4424210800111080 0x20089800810a04 0x4404011204801a24 [(64,.ds 0x819f34d926 [(40,.c 0 0x10000015800801820 0x10000004a04100000 0x4000001204811804)]),(38,.c 0 0x440421c000811000 0x280204110000 0x4404018204001a84)]),(23,.ds 0xba [(45,.dc 0x5b13247c2a)])]),(3,.c 0 0x90120605000111280 0x804246d8000810008 0x1050401d204801292),(4,.ds 0x27 [(8,.c 0 0x10024284a04000010 0x10504298000801100 0x500059a04901014)]),(16,.ds 0x84 [(64,.dc 0x819ac5d1424f536498bd1082a),(38,.dc 0x16c4d45a)])]),(3,.ds 0x8146c09c1d [(9,.c 0 0x2061800020a00a 0x840004c0200112002 0x8410000d200a19208),(7,.c 0 0x42441c020a0a00a 0x1004c1020103082 0x4504019200219098),(21,.c 0 0x10520615020003002 0x448802030200a 0x90504085200111010)]),(21,.ds 0xad [(7,.c 0 0x120405820112080 0x424498800011002 0x504015220203032),(4,.s 0 0x80024610000003902 0x10500485020102002 0x10524215a20201010 [(39,.ds 0x1aa5a93e17846 [(2,.c 0 0x90020604820101010 0x1000000ca20200102 0x80120601200001116)]),(2,.c 0 0x90024600a20200010 0x10404090020101102 0x500015a00201116)]),(13,.ds 0x6c [(64,.c 0 0x120405800012920 0x20418800210002 0x10100015200102002),(35,.c 0 0x80000201000012922 0x80104298000110000 0x504019800202202),(36,.c 0 0x80020601000012922 0x80024698000110000 0x404019200202202)]),(36,.ds 0x127 [(33,.c 0 0x80420610220010122 0x90004488000310002 0x10404081220100b24),(16,.c 0 0x90420601000011b20 0x80024618800210002 0x10404099000101206)])]),(4,.ds 0x27 [(8,.s 0 0x1040420c820108100 0x101000c5820002004 0x52401900080b114 [(33,.c 0 0x10024250020900010 0x10404088220008100 0x50024520010a114)]),(13,.ds 0x6f [(33,.ds 0x10d [(36,.s 0 0x10000481000902880 0x24698000002000 0x94024211200100092 [(58,.dc 0x21a7595b2f8a30e80c)])])])]),(13,.c 0 0x84424618000810922 0x801206c5000112000 0x1450401da0000a382)]
private def c9a_79 : Cert := .s 0 0x200200110b70 0x20108205010811400 0x140005a14901258 [(66,.s 0 0x40008005800100204 0x10820c810001028 0x40100201214001674 [(11,.c 1 0x8008a04000850 0x10820d010101000 0x100005a14011050),(58,.s 0 0x508204a00101020 0x800481001044c 0x4050000021401103c [(36,.c 1 0x800181400044c 0x200a00101070 0x121001103c)]),(16,.dc 0x855c65a90f35c85198570d815)]),(62,.s 0 0x8005800900a24 0x400820c810010008 0x20121411065c [(12,.ds 0x5a925358a21945f1342e09817 [(58,.c 1 0x8001004100c4c 0x204000101070 0x20180001181c)]),(54,.s 1 0x4008008004100650 0x400000d010800824 0x201010110a54 [(70,.c 0 0x40204004010070 0x4000208000110000 0x40001014900054)]),(58,.c 1 0x8001014900c0c 0x4a00100070 0x201a1081085c)]),(1,.s 0 0x201000110a06 0x10800c010811022 0x100005214801e74 [(3,.dc 0x1d76713449ce62184f06c0e),(35,.ds 0x11b [(58,.dc 0x75ce6),(39,.ds 0x13f [(28,.ds 0xe6 [(9,.dc 0x13b474e73584d)])])]),(54,.ds 0x1b5 [(10,.dc 0x7593d14c17),(58,.dc 0x75ce6)]),(58,.dc 0x75ce6)]),(2,.c 0 0x40200a04110050 0x20408008000011520 0x54000da14801174),(58,.c 0 0x200010110928 0x20508005000811400 0x540005a14801978),(39,.ds 0x13d [(35,.s 0 0x200810111920 0x100009800810200 0x100001014801f70 [(65,.c 1 0x8004000a30 0x100209010901000 0x100001814811030)])])]
private def c9a_80 : Cert := .ds 0x145 [(67,.s 0 0x80100015010811000 0x80040080a00110250 0x140105a14801638 [(51,.s 1 0x48000204101250 0x1101090002c 0x8004000121001125c [(44,.ds 0x167 [(28,.c 0 0x80040100004100050 0x80008010010000028 0x14001101400027c),(36,.c 0 0x80040110000011070 0x80008000004010008 0x48011004101254)])]),(2,.c 0 0x80000110000111430 0x80040080a04010040 0x140015a14801434)]),(33,.s 0 0x400080910009002c0 0x2400848001001090c 0x1214110efc [(1,.s 0 0x100109100aa 0x108085000010206 0x10001521480067c [(11,.dc 0x1c6671474d12628c871680f)]),(38,.ds 0x134 [(43,.c 0 0x44000014200800210 0x84004100508 0x4000000214010f9c)]),(56,.c 0 0x60008490204800450 0x20008480010110908 0x100000214010fdc)]),(56,.s 0 0x108500800900284 0x60008410800010552 0x4014019000481021e [(11,.c 0 0x20108590010801800 0x60008480000110002 0x40140010814011052),(12,.ds 0x59466 [(2,.dc 0x1c566d4635c8411c3609815)]),(28,.ds 0x1623983e [(9,.c 0 0x60048490804000108 0x20008480010100002 0x14010081400020a)])]),(12,.ds 0x65 [(66,.c 0 0x40008014804000430 0x80858001012c0 0x1004011ebc),(16,.s 0 0x8514804000528 0x4008484800110046 0x4000101004011e8e [(65,.dc 0x20c59d354785f)])]),(28,.ds 0xe5 [(66,.c 0 0x40008014804000450 0x8084810000828 0x1014100ef4),(4,.c 0 0x48504804100010 0x2400849480000010a 0x24040011014000996)])]
private def c9a_81 : Cert := .s 0 0x28505800900aa4 0x2006848c804000548 0xc404008900411029e [(45,c9a_79),(50,.s 0 0xa0104500000901022 0xa0000400010010d8e 0x144000a148118f4 [(66,.ds 0x212651534d927398a7 [(11,.dc 0x85d97498a32105a),(16,.ds 0x2176591c288841543a [(38,.dc 0x855944dd0e35c8514c3e0d815)])]),(62,.s 0 0x4004004010010084 0x4100000900c28 0x4040100a14810c7c [(12,.c 0 0x1048040104b0 0x4004000800111040 0x4004101004001c3c),(36,.c 0 0x44100a04800870 0x4001000100488 0x4040001a141100d4)]),(38,.ds 0x20b6516755d363983a0cc1f [(67,.c 0 0x80000104204810410 0x80044000000111040 0x4414021400141c)]),(42,.c 0 0x80040000a04100092 0xa0104000000801562 0x144040a1481183c),(36,.ds 0x127 [(16,.c 0 0x80044500000811822 0xa0000400a0401054a 0x200440012041015c4)])]),(64,.s 0 0x4002845481081080c 0x1402840d800100100 0x10000141214110c3c [(54,.s 1 0x4008049004100404 0x4000118010810922 0x20455010110106 [(56,.ds 0x1c65513f398be29085 [(4,.ds 0x27 [(8,.dc 0x19d59d434f8e235c43),(39,.dc 0x6ad6755d3c29c0d)])]),(4,.ds 0x19d5994349cbf17c4309817 [(1,.ds 0xbb [(11,.c 0 0x10000114010800802 0x1000804d000100000 0x40051014100012)])])]),(12,.s 1 0x8048004001d28 0x4400011800011011a 0x44020454800011832 [(36,.ds 0x126 [(5,.dc 0x8593f2908519c2b0580e),(2,.dc 0x859f4214670580e)]),(2,.ds 0x9817 [(40,.c 0 0x40008514804000530 0x10108444800101000 0x14100100004011436)])]),(1,.ds 0x811aa51d2639ca621c5a06c0f [(51,.c 1 0x804101490080c 0x150200100030 0x10121081083e),(56,.s 0 0x10100118800900000 0x10000040810010c0c 0x100018214810816 [(53,.dc 0x6bc16)])]),(56,.c 1 0x8048014010d0c 0x40000118200900110 0x20540a1011081c)]),(58,.s 1 0x1080c5014100484 0xa40001c0200901922 0xa4120405a10011186 [(3,.s 1 0x280c0204000058 0x5000c5000901088 0x500405204811052 [(44,.s 0 0x528005000101080 0xa4028000000010052 0x8450010500401101a [(28,.c 1 0x28000004000058 0x105010100088 0xa00200050100000d2)]),(28,.dc 0x8760d744e7)]),(6,.ds 0x34 [(42,.ds 0x1564cc5e [(56,.ds 0x84dc1 [(54,.dc 0x875b76ac0d)])])]),(4,.ds 0x27 [(8,.c 0 0x68104a04100010 0x4280c4800001100 0x540001214801114),(65,.s 0 0x520005800901080 0x20020044810000804 0x500141214801814 [(54,.dc 0x1b559927)])])]),(42,.s 0 0x80028004a00100bd0 0x128054810801428 0x60100010214901272 [(54,.ds 0x6d53d [(65,.ds 0x20c6a9424dca31783e09416 [(16,.c 0 0x20020000004810820 0x60058000110000 0x2014001c004000284),(39,.c 0 0x20044000900a30 0x2006000c004000000 0x140048014100294)]),(2,.ds 0x1b64fce5358a321415 [(10,.dc 0x871c56ddaa509352f4841580c)]),(1,.s 0 0x28014010810822 0x28044000100680 0x400100141102d2 [(39,.s 0 0x10ed2 0x100044010910022 0x14000c014800670 [(53,.c 0 0x1200000109100a0 0x20008004010442 0x140048014800232)]),(56,.ds 0x8d1c66a94739ca321c4e0f80f [(10,.dc 0x1c76b946398be288840e80c)])]),(16,.s 0 0x80020010000810d20 0x801200440001102c0 0x14000c004000fe0 [(51,.dc 0x67947358bf1684d1083d0d42a)])]),(2,.ds 0x8493f394d628c8515815 [(65,.dc 0x82d552882e)]),(39,.ds 0x13d4dc84 [(65,.c 0 0x1200048108118a0 0x20020008a04010008 0x20100044214101290)]),(16,.ds 0x84 [(51,.c 0 0xc0008010004010102 0x8000004000091082a 0x108000204801ae8),(38,.c 0 0xe0000010204810502 0x8000004000011080a 0x20000004204001fc8)])]),(40,c9a_80),(56,.s 0 0xe0020500004110102 0x80028088200011650 0x601004002140017d6 [(11,.c 0 0x20108500010801800 0x60008488004100042 0x40140008a14011012),(3,.s 0 0xc0000500200910252 0x8010048801001108a 0x201080002141012d0 [(53,.dc 0x6b00d)]),(35,.s 0 0x100800911610 0x201000808100100c4 0x40100008014801796 [(67,.dc 0x871c557d3f46ce535cbd0d815)]),(54,.ds 0x1b7 [(10,.dc 0x6d9af5d15e4f8bf14c0c),(23,.dc 0x2f43a)]),(23,.dc 0x2f43a)]),(12,.ds 0x65 [(66,.s 0 0x40028004804100010 0x2808c80001088c 0x40000001004011ed4 [(5,.c 0 0x28008800011020 0x40020080804110040 0x40008009004001284)]),(16,.s 0 0x84020508800011922 0x204858001102c4 0xa400800d004001786 [(3,.c 0 0x8000018800411000a 0x4a4028400000010002 0x40002808d0040012c8)])]),(33,.ds 0x10d [(66,.c 0 0x40020004204000430 0x2808d0001002c0 0x1214110efc),(28,.s 0 0x84028404010000922 0x2808d00010028c 0x840004012141007d6 [(65,.c 0 0x20000000204100030 0x2002000c010000008 0x20005214000ab4)])]),(28,.ds 0xe5 [(66,.c 0 0x40028004804000450 0x2808c810000828 0x1014100ef4),(4,.dc 0x21a7cd664943a09815)])]
private def c9a_82 : Cert := .s 0 0x10528705820100200 0x2006c49c800200048 0x10544019220201f28 [(67,.s 0 0x80104188000110020 0x80448001820210008 0x544089220001678 [(38,.c 0 0x80000004220003650 0x44409c020302000 0x44411820021165c),(13,.s 0 0x50c198000102020 0x8081800202648 0x80504019200010670 [(54,.dc 0x6dc53)]),(2,.s 0 0x80000000220011450 0x50c018820210020 0x504198200101474 [(54,.ds 0x6d853 [(36,.ds 0x126 [(4,.dc 0x759944ec27)])]),(36,.ds 0x125 [(43,.dc 0x15b470af28c2e),(44,.ds 0x59867 [(6,.c 0 0x404110820011020 0x80000001820110040 0x8040c019000201004)])])]),(40,.ds 0x146 [(43,.dc 0x56d424991f3b8af28c2a)])]),(7,.ds 0x75c6e0e825 [(66,.ds 0x216 [(56,.c 0 0x40012c088000103080 0x40042c000a20200408 0x40500098a20013010),(16,.c 0 0x4042c01c800200028 0x28084a00110080 0x4040192002134a8)]),(44,.ds 0x1d57159b594ed198530980e [(16,.c 0 0x68104800110080 0x2002800580020240a 0x205440190000130a2),(36,.c 0 0x40101020103082 0x2040c01802000242a 0x4640198002010b8)]),(1,.ds 0xe [(56,.c 0 0x40012c088000103080 0x40046c000a20200408 0x540098a20013012),(16,.ds 0x66c84 [(38,.dc 0x2364ed35438ae1b45606c0c)])]),(16,.dc 0x19b4d884)]),(66,.s 0 0x1052c214820000020 0x4002800580020240c 0x50504001220102254 [(11,.s 0 0x10004280820100800 0x1010800d820203040 0x40104295000113050 [(58,.c 0 0x508285000103000 0x8080a00202840 0x40500005200211810),(33,.c 0 0x50104295020002000 0x1000c288000210800 0x100005220112850)]),(43,.ds 0x8495d4d926210671382f09c15 [(33,.c 0 0x40020010200210610 0x420080020110028 0x50000522020263c)]),(39,.c 0 0x20200a00111650 0x1012000c820210028 0x50100005220003674),(12,.ds 0x66 [(29,.c 0 0x28214000101450 0x128004820200028 0x40100011020001474),(16,.dc 0x49487)]),(16,.c 1 0x40012c00500020240c 0x10000210200300668 0x10100005a00112244)]),(1,.s 1 0x40002c088200200c28 0x1010038d000101248 0x10100005220211e62 [(35,.s 0 0x100820012832 0x504018020203402 0x10504019800111250 [(43,.c 0 0x10020011c32 0x400080820310202 0x500011800203614),(45,.c 0 0x200020113452 0x500008820210022 0x500009000003e74),(2,.c 0 0x110820111450 0x10504008820210020 0x10504011000001476)]),(4,.ds 0x1b426 [(40,.s 0 0x18002010280e 0x10108005020202002 0x1014019500000181c [(33,.dc 0x57542438a61742607415)]),(11,.c 0 0x10500005020002802 0x4c288020203002 0x10544385200101010),(2,.c 0 0x64200200001012 0x1050c00d020200002 0x10540185220101014)]),(40,.s 0 0x10100000220003a62 0x8180020302406 0x1014019020011124c [(38,.c 0 0x10040004220103240 0x1402021240a 0x10040190200011a46),(36,.ds 0x126 [(33,.dc 0x15c509253bca621c5d0540f)])]),(2,.s 0 0x10040300220111042 0xc088020210422 0x1014408d200001064 [(53,.s 0 0x10460001020011002 0x180220110462 0x10440109200201424 [(56,.dc 0x75dc75955d4fd0e2aca514c36)]),(58,.dc 0x758a70dc2a)]),(13,.ds 0x6d [(16,.s 1 0x40012c08d000002040 0x8388000300c28 0x100005000212c6a [(9,.c 0 0x12838c000102020 0x68004200210008 0x140089200012222),(33,.dc 0x19a43c1c)])])]),(2,.ds 0x75c16 [(64,.s 1 0x10800d000200404 0x118200300130 0x120505a00110014 [(12,.c 0 0x20410800011530 0x1012840d800210000 0x10100105000101434)]),(29,.ds 0xec [(51,.c 0 0x40010220001170 0x108300020200000 0x140301200101054),(53,.ds 0x6bc27 [(54,.c 0 0x20100000300030 0x20060001020000540 0x140089020200034),(39,.c 0 0x20100200101030 0x20120001020000540 0x100009220201034)]),(4,.c 0 0x40714820300010 0x2000048ca20001100 0x20140011200201114)]),(4,.c 0 0x60304a00300010 0x2042c49c800001100 0x544019200201114),(16,.ds 0x4d884 [(51,.c 0 0x40210200011160 0x508300000210000 0x540101200101044)])]),(4,.ds 0x25 [(8,.dc 0x6d5af5713b4d91d2b46c19c43),(11,.ds 0x831b55bd36474ad28c6c19c5a [(39,.dc 0x16a4ecab2885f)]),(13,.dc 0x20c6d5af4ed36474ad1b01b)]),(13,.ds 0x6c [(53,.c 0 0x120188000112020 0x30020001000010548 0x30540089200202260),(35,.c 1 0x420000081000102f40 0x4398000300060 0x20004019800212100),(16,.ds 0x85 [(10,.dc 0x15c4d853),(5,.dc 0x6d42f)])]),(16,.c 0 0x464318800310008 0x20028480a00010d20 0x1054401d200201f68)]
private def c9a_83 : Cert := .ds 0x21066 [(51,.s 0 0x900403002000118e0 0xc4408210000010102 0x544400512001013c6 [(3,.c 0 0x44408310000102002 0x80008040200012008 0xd45000112000112c2),(56,.ds 0x1c6 [(54,.c 1 0x8140000100244 0x800402100001109c0 0x40350000012206),(13,.c 0 0x80008340000012980 0x40008010000102042 0x50500350200010202)]),(13,.c 0 0x44408310000002122 0x80008040200112800 0xd4440011200010bc2)]),(38,.s 0 0x80444318000010808 0xe40002c0000112102 0x7444401c0000033ca [(10,.s 0 0x90040204200011080 0xc4404218000010402 0x544441d8200101086 [(13,.c 0 0x4440431c000102002 0x100400c4000002400 0xd4444098200010082)]),(2,.c 0 0xb4000214200001102 0x5044408c000100040 0xe4444148200011106),(33,.c 0 0x64404218000102182 0xa00000c020001280a 0xd440401c200010b40)]),(40,.s 0 0x40100411800010284 0x5c0800110c68 0xa4100141200001fae [(64,.s 0 0x11800010d28 0x44000440800112006 0x54040401200003d0e [(44,.ds 0x16649442 [(56,.c 0 0x100110000103002 0x1004000080000250a 0x10140010800011804)]),(56,.c 0 0x40000410200011d02 0x1004044080011000a 0x10140000a00003c0c)]),(54,.c 0 0x80040501000010ae2 0xa00004d0000110502 0x241400110000027c4),(13,.ds 0x6d [(67,.dc 0x21c715254790e),(33,.c 0 0x24100480200002920 0x600004d000001240a 0x441000112001102c2)])]),(39,.ds 0x4f50e [(65,.c 0 0x60300a00111280 0x20120008800012020 0x140049200003aac),(56,.ds 0x1c6 [(54,.dc 0x1c56a8a714c430f80c)]),(36,.c 0 0x80020700200111d20 0x900604018000102c8 0x54040009200003fe6)]),(33,.ds 0x7190e [(50,.c 0 0x800004002001109e2 0x8410444000001040a 0x641040012001020c4),(36,.c 1 0x420000081000002e0e 0x100000802001001e8 0xb00206012001120c6)]),(56,.ds 0x1c6 [(54,.c 0 0x80060600000012882 0x30504400000002742 0x105443c0000110284)]),(36,.ds 0x125 [(62,.ds 0x815f6755b51b86513416 [(50,.c 0 0x401018000118e0 0x4000800110408 0x40440010001030c4)])])]
private def c9a_84 : Cert := .s 0 0x10128600a001010c0 0x6046c400820000700 0x505441c0220001acc [(67,.s 0 0x80000140820100004 0x8088a20001650 0x504150200101654 [(3,.c 0 0x50c100220100200 0x8000c0c8000000008 0x80500118220001250),(54,.c 0 0x80040110000100050 0x80504040020000600 0x54c098020000254)]),(39,.s 0 0x1000030882010080c 0x70000440820000502 0x60100408200001bce [(53,.ds 0x6d9ac4f50e1984e0d82606c15 [(64,.dc 0x21581dc75590f10c0d),(29,.ds 0xef [(65,.dc 0x20b55c1f)])]),(54,.c 0 0x40740020100212 0x30100400020000542 0x10140048000000a94),(4,.c 0 0x740820100990 0x10100408a20001008 0x70100340200101016)]),(40,.ds 0x14713827 [(1,.ds 0x19b3b00f [(54,.dc 0x81dc76d94613c3f0980c)]),(29,.ds 0xec [(51,.ds 0x19b [(8,.dc 0x71db6508a510826)])])]),(1,.s 0 0x28200a00101092 0x281c0800000c4c 0x105041c0220001a1e [(54,.c 1 0x40002c1c0000000c04 0x402000001006d0 0x401c0020000a56)]),(4,.s 0 0x68600a00101090 0x200285c080000090c 0x105441c022000181c [(66,.s 0 0x10128000a00001880 0x4042c080820000008 0x50504240220101010 [(2,.dc 0x8560771d6a54ca209815)])])]
private def d9a_0_ch0 : List (Nat × Cert) := [(11,c9a_5)]
private def d9a_0_ch1 : List (Nat × Cert) := [(9,c9a_14)]
private def d9a_0_ch2 : List (Nat × Cert) := [(55,c9a_22)]
private def d9a_0_ch3 : List (Nat × Cert) := [(58,c9a_25)]
private def d9a_0_ch4 : List (Nat × Cert) := [(60,c9a_31)]
private def d9a_0_ch5 : List (Nat × Cert) := [(63,c9a_34),(66,c9a_35)]
private def d9a_0_ch6 : List (Nat × Cert) := [(34,c9a_39),(40,c9a_42)]
private def d9a_0_ch7 : List (Nat × Cert) := [(44,c9a_45),(7,c9a_46),(54,c9a_47),(47,c9a_48)]
private def d9a_0_ch8 : List (Nat × Cert) := [(19,c9a_51),(23,c9a_53),(33,c9a_54),(2,c9a_55),(4,.s 0 0x900366ac009000000 0xb0808200831440008 0x608883844301b [(8,.s 1 0x200e2c8008001011 0x380ad030040100 0x12000241831441111 [(13,.ds 0x6e [(45,.c 0 0x18224808000010 0x80a008800042100 0x2201018402111),(61,.c 1 0x6009018440101 0x203002c800040110 0x2008081810402011)])]),(42,.ds 0x155 [(1,.c 0 0x10030064831440008 0x1080e008829400000 0x604001804301a)]),(61,.ds 0x1ed1b00c [(36,.ds 0x127 [(35,.ds 0x8311b [(59,.c 1 0x6000808003012 0x1830000000 0x81030403012)])])]),(36,.ds 0x127 [(35,.c 0 0x90000201831440000 0x30806088828400000 0x6089018043013)])]),(61,.ds 0x20c7b86c [(5,.s 1 0x200e088018040020 0x384ab000003003 0x2000003830453023 [(6,.s 0 0x830401020013003 0x602a828010042 0x280600b018043021 [(51,.c 0 0x2000000030050020 0x8000028010040 0x2008001010043003)])]),(0,.s 0 0x220238404820412400 0x608a828410148 0x22220e00a010003509 [(18,.c 0 0x2023e486008000000 0x22208000800040508 0x2006083808043041),(36,.s 0 0x203e400000000001 0xc088838410008 0x22002001830413549 [(57,.c 0 0x230401020002108 0x206088808402040 0x2006089038001109)])]),(36,.s 0 0x20036488008002002 0x2000002183044214a 0x2a0e089038041508 [(16,.c 0 0x36428800010008 0x2808080808010440 0x2280e00900000350a)])]),(42,.ds 0x156 [(51,.c 0 0x10008000009002160 0x8000800000144300a 0x90000040038011043),(65,.c 0 0x30024831050028 0x2002600a808010000 0x604a038043029),(5,.ds 0x2e [(59,.s 1 0x836040808000040 0x800042001003022 0x30002820413042 [(28,.c 0 0x80810042001002002 0x90004002008000062 0x10824040810002020)]),(0,.ds 0x5 [(39,.dc 0x4ec35)])]),(0,.s 0 0x9003600e009000000 0x90000000831450548 0x604a838453009 [(57,.c 1 0x6048018041109 0x80030008000042148 0x10010040831403041)])]),(5,.s 0 0x900366aa009000000 0xb0808201001003003 0x608b038443023 [(16,.c 0 0x90030620801010060 0xa082e488008010000 0x100160a9808003043),(35,.c 0 0xb000620a001000022 0xb0000080838440040 0x80600b830443003),(6,.ds 0x37 [(1,.c 0 0x3e02a001002020 0x8003039042042 0x806209030041022)])]),(36,.s 1 0xe088838450008 0x200384a9000003540 0xb0000201831453548 [(1,.ds 0xf [(10,.c 0 0x100360a8829400000 0x10000200831450400 0x6289018053002),(6,.s 1 0x6009008043048 0x38228801040008 0x38021820013042 [(28,.c 0 0x34220800000042 0xa0c008009002002 0xa18021811002048)])]),(0,.s 0 0x90036600001000001 0xb0000289009003540 0x20006001830453549 [(51,.dc 0x86a066716a),(57,.s 0 0x232408009002000 0x200001831442148 0x10006289038041109 [(67,.dc 0x869a76595b4951f394db2dc1e)])])]),(0,.ds 0x5 [(8,.c 0 0x23a00e009002000 0x208002831452100 0x10006288838451001),(39,.dc 0x4ec35)])]
private def d9a_0 : D1Cert := .plain (.s 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (d9a_0_ch0 ++ (d9a_0_ch1 ++ (d9a_0_ch2 ++ (d9a_0_ch3 ++ (d9a_0_ch4 ++ (d9a_0_ch5 ++ (d9a_0_ch6 ++ (d9a_0_ch7 ++ d9a_0_ch8)))))))))
private def d9a_1_ch0 : List (Nat × Nat × Cert) := [(22,0x1400000,c9a_61)]
private def d9a_1_ch1 : List (Nat × Nat × Cert) := [(55,0x280000000000000,c9a_67)]
private def d9a_1_ch2 : List (Nat × Nat × Cert) := [(61,0xa000000000000000,c9a_72),(37,0x2400000000,c9a_73)]
private def d9a_1_ch3 : List (Nat × Nat × Cert) := [(47,0x2800000000000,c9a_76),(69,0x300000000000000000,c9a_78),(26,0x14000000,c9a_81),(21,0xa00000,c9a_82),(16,0x12000,c9a_83)]
private def d9a_1_ch4 : List (Nat × Nat × Cert) := [(56,0x140000000000000,c9a_84),(39,0x18000000000,.s 0 0x10000304a20101650 0xf400044482000010a 0xe4000408200009fd6 [(53,.s 0 0x70020001020008006 0x14000148020000528 0x6000014120010867e [(7,.dc 0x1ac3bca2194550e82d),(12,.ds 0x1ad28865 [(9,.dc 0x8304e)])]),(5,.dc 0x83a065d13f494a31342a),(36,.dc 0x4ed2513443)]),(4,0x14,.s 0 0x41042c704820100000 0xe00284c580000810a 0x4f4404001220009112 [(11,.dc 0x85a0b8119b5cd573b07e17c0d),(7,.ds 0x3a [(44,.c 0 0x40410102010800a 0x2400c004820000082 0x428005800009098)]),(2,.ds 0x87417 [(8,.ds 0x8c5d765d25438ef1f46609815 [(64,.dc 0x2075952728c42)])])]),(33,0x1200000000,.s 0 0x80020245000000c28 0xe442c680020000102 0x54404041220100fca [(15,.c 0 0x286c4000100828 0xb00284042000085c0 0xd44040c0220008aaa)]),(12,0x9000,.ds 0x65 [(66,.c 0 0x282c48001018a0 0x4042c004820000408 0x504040c0020009a60),(15,.ds 0x7e [(29,.dc 0x1ae678ec)])])]
private def d9a_1 : D1Cert := .o 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (d9a_1_ch0 ++ (d9a_1_ch1 ++ (d9a_1_ch2 ++ (d9a_1_ch3 ++ d9a_1_ch4))))
private def orbs_9a : List (Nat × Nat × D1Cert) := [(27,0x11000088000000,d9a_0),(20,0x20000100000,d9a_1)]
set_option maxHeartbeats 8000000 in
private lemma modes_9a_ok : checkModesOk5 l4_9a cands_9a modes_9a badCols_9a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_9a_ok : checkVmCompatOk cands_9a 0x3 0xffc 0x1fffff000 0x3ffffe00000000 0xc0000e0000700c 0x300007000038030 0x1c000380001c0001 0xfe0007c0003e001c2 0x10610184100c208000 0x638e0e08a070450650 0x248052100290801000 0x5934a4a10525082a84 0x7e5bf94249ca124d2b compat_9a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_9a_ok : checkCandsComplete l4_9a cands_9a = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_9a_ok : checkAutsOk5 l4_9a cands_9a auts_9a orbs_9a = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_9a_nodup : cands_9a.Nodup := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch0_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6fbefefffe31cd3fff 6 d9a_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch1_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6fbefefffe31cd37ff 6 d9a_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch2_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6fbefefffe31cd35ff 6 d9a_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch3_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6fbe7efffe31cd35ff 6 d9a_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch4_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6fba7efffe31cd35ff 6 d9a_0_ch4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch5_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6faa7efffe31cd35ff 6 d9a_0_ch5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch6_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6b2a7efffe31cd35ff 6 d9a_0_ch6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch7_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6b2a7efefa31cd35ff 6 d9a_0_ch7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_0_ch8_ok : checkChG chkMode_9a compat_9a 0 0xb0a38624001003400 0x90000280839450048 0x20a0e00a83045350a (1 <<< 27) 0x6b2a3e6efa31cd357f 6 d9a_0_ch8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb9a_0_ok : checkD1Cert chkMode_9a compat_9a 0 0x0 0x0 0x0 (1 <<< 27) 0x6fbefefffe31cd3fff d9a_0 = true := by
  unfold d9a_0; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb9a_0_ch0_ok ?_
  rw [show peelCh 0x6fbefefffe31cd3fff d9a_0_ch0 = 0x6fbefefffe31cd37ff by decide]
  refine checkChG_append_of orb9a_0_ch1_ok ?_
  rw [show peelCh 0x6fbefefffe31cd37ff d9a_0_ch1 = 0x6fbefefffe31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch2_ok ?_
  rw [show peelCh 0x6fbefefffe31cd35ff d9a_0_ch2 = 0x6fbe7efffe31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch3_ok ?_
  rw [show peelCh 0x6fbe7efffe31cd35ff d9a_0_ch3 = 0x6fba7efffe31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch4_ok ?_
  rw [show peelCh 0x6fba7efffe31cd35ff d9a_0_ch4 = 0x6faa7efffe31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch5_ok ?_
  rw [show peelCh 0x6faa7efffe31cd35ff d9a_0_ch5 = 0x6b2a7efffe31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch6_ok ?_
  rw [show peelCh 0x6b2a7efffe31cd35ff d9a_0_ch6 = 0x6b2a7efefa31cd35ff by decide]
  refine checkChG_append_of orb9a_0_ch7_ok ?_
  rw [show peelCh 0x6b2a7efefa31cd35ff d9a_0_ch7 = 0x6b2a3e6efa31cd357f by decide]
  exact orb9a_0_ch8_ok
set_option maxHeartbeats 12000000 in
private lemma orb9a_1_ch0_ok : checkD1OrbsG chkMode_9a compat_9a 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (1 <<< 20) 0x7fe7eefdfe35e1bffe d9a_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_1_ch1_ok : checkD1OrbsG chkMode_9a compat_9a 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (1 <<< 20) 0x7fe7eefdfe34a1bffe d9a_1_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_1_ch2_ok : checkD1OrbsG chkMode_9a compat_9a 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (1 <<< 20) 0x7fe56efdfe34a1bffe d9a_1_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_1_ch3_ok : checkD1OrbsG chkMode_9a compat_9a 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (1 <<< 20) 0x7f456efdda34a1bffe d9a_1_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb9a_1_ch4_ok : checkD1OrbsG chkMode_9a compat_9a 0 0x9046c404820000b80 0x287c4800100468 0x7444434042000262e (1 <<< 20) 0x4f456c7dda20009ffe d9a_1_ch4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb9a_1_ok : checkD1Cert chkMode_9a compat_9a 0 0x0 0x0 0x0 (1 <<< 20) 0x7fe7eefdfe35e1bffe d9a_1 = true := by
  unfold d9a_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb9a_1_ch0_ok ?_
  rw [show peelOrbsC 0x7fe7eefdfe35e1bffe d9a_1_ch0 = 0x7fe7eefdfe34a1bffe by decide]
  refine checkD1OrbsG_append_of orb9a_1_ch1_ok ?_
  rw [show peelOrbsC 0x7fe7eefdfe34a1bffe d9a_1_ch1 = 0x7fe56efdfe34a1bffe by decide]
  refine checkD1OrbsG_append_of orb9a_1_ch2_ok ?_
  rw [show peelOrbsC 0x7fe56efdfe34a1bffe d9a_1_ch2 = 0x7f456efdda34a1bffe by decide]
  refine checkD1OrbsG_append_of orb9a_1_ch3_ok ?_
  rw [show peelOrbsC 0x7f456efdda34a1bffe d9a_1_ch3 = 0x4f456c7dda20009ffe by decide]
  exact orb9a_1_ch4_ok
private lemma orbs_9a_ok : checkOrbsG5 chkMode_9a compat_9a 0 0x0 0x0 0x0 0x7fffffffffffffffff orbs_9a = true := by
  unfold orbs_9a
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffffffffffffffff - (1 <<< 27)) &&& compat_9a 27 = 0x6fbefefffe31cd3fff by decide]; exact orb9a_0_ok
  rw [show 0x7fffffffffffffffff - (0x7fffffffffffffffff &&& 0x11000088000000) = 0x7fffeeffff77ffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffeeffff77ffffff - (1 <<< 20)) &&& compat_9a 20 = 0x7fe7eefdfe35e1bffe by decide]; exact orb9a_1_ok
  rw [show 0x7fffeeffff77ffffff - (0x7fffeeffff77ffffff &&& 0x20000100000) = 0x7fffeefdff77efffff by decide]
  rfl
private lemma solve_cls_9a {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_9a)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hhit : ∃ u < cands_9a.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_9a.getD u 0) ∧
      (foldOrbsD1 orbs_9a 0).testBit u = true) : False := by
  have hall_bit : ∀ i, i < cands_9a.length → (0x7fffffffffffffffff).testBit i = true := by
    have : 0x7fffffffffffffffff = 2 ^ cands_9a.length - 1 := by decide
    intro i hi; rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
  have hinv : checkInitInv cands_9a auts_9a 0x7fffffffffffffffff = true := by
    unfold checkInitInv; simp only [List.all_eq_true, List.mem_range]
    intro g _ i hi
    simp only [hall_bit i hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    intro j hj; split_ifs; exact hall_bit j hj; rfl
  obtain ⟨u, hul, hu3, hbit⟩ := hhit
  rw [foldOrbsD1_testBit] at hbit
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hbit
  obtain ⟨p, hp, hpu⟩ := hbit
  exact solve_class_of_orbs5_gen modes_9a_ok vm_9a_ok comp_9a_ok auts_9a_ok cands_9a_nodup
    hinv orbs_9a_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 (fun i hi _ => hall_bit i hi)
    (Or.inr ⟨p, hp, u, hul, hu3, hpu⟩)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  obtain ⟨t, htL, ht3, hpm⟩ := hpm9
  have hbits := (hpm9_iff t htL ht3).mp hpm
  obtain ⟨u, hul, hum⟩ := cands_mem_of_complete comp_9a_ok hL'_lin hL4_eq (mem_image.mpr ⟨t, htL, rfl⟩) (by rw [mapBlk_card]; exact ht3)
  have hhit_u : (foldOrbsD1 orbs_9a 0).testBit u = true := by
    have hall : (List.range cands_9a.length).all (fun i =>
      let m := cands_9a.getD i 0
      !((m &&& 0x1000) != 0 && (m &&& 0x000c) != 0 && (m &&& 0x0542) != 0) ||
      (foldOrbsD1 orbs_9a 0).testBit i) = true := by decide
    have h := List.all_eq_true.mp hall u (List.mem_range.mpr hul)
    rw [hum] at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hok
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hbad
      rcases hbad with (h1 | h2) | h3
      · exact absurd h1 hbits.1
      · exact absurd h2 hbits.2.1
      · exact absurd h3 hbits.2.2
    · exact hok
  exact False.elim (solve_cls_9a hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7
    ⟨u, hul, ⟨mapBlk σ t, mem_filter.mpr ⟨mem_image.mpr ⟨t, htL, rfl⟩, by rw [mapBlk_card]; exact ht3⟩, hum.symm⟩, hhit_u⟩)

end
