import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H2`
(isomorphism classes `['10']`) via finite orbit-reduced 7-coloring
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

private def l4_10 : List Nat := [0xf,0xf0,0x311,0x522,0x944]
private def cands_10 : List Nat := [0x821,0x1021,0x441,0x1041,0x481,0x881,0x1081,0xc01,0x1401,0x1801,0x812,0x1012,0x242,0x1042,0x282,0x882,0x1082,0xa02,0x1202,0x1802,0x414,0x1014,0x224,0x1024,0x284,0x484,0x1084,0x604,0x1204,0x1404,0x418,0x818,0x1018,0x228,0x828,0x1028,0x248,0x448,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0xc10,0x1410,0x1810,0xa20,0x1220,0x1820,0x640,0x1240,0x1440,0x1180,0x680,0xa80,0x1280,0xc80,0x1480,0x1880,0xe00,0x1600,0x1a00,0x1c00]
private def compat_10 (i : Nat) : Nat := (if i < 35 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7ffebffffbfffffd5c else 0x7ffe7ffff7ff7ffcb4) else (if i < 3 then 0x7ff5ffffdffffffe63 else 0x7ff3ffffbfffffdcb1)) else (if i < 6 then (if i < 5 then 0x7cdffffdfffdfffe0b else 0x7abffffbffffff7d0e) else (if i < 7 then 0x796ffff7fffbfefc85 else 0x36fff6fffffffffc4a))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x2df7edffffdffffc21 else 0x1bfedbfffffff7fc14) else (if i < 11 then 0x7fffd7ffff7ff573ff else 0x7fffcffffeffd2d3ff)) else (if i < 14 then (if i < 13 then 0x7ff9ffffeffff98fff else 0x7ff3ffffbffff2c7f7) else (if i < 15 then 0x7f1ffffefffef82fff else (if i < 16 then 0x7abffffbfffff43bdf else 0x796ffff7fffbf217bf))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then 0x57bfbfbffffff12bff else 0x4f7b7f7fffeff087ff) else (if i < 20 then 0x1bfedbfffffff051ff else 0x7fffe7ffff95cfffff)) else (if i < 23 then (if i < 22 then 0x7fffcffffecb4ff7ff else 0x7fff3ffffde63fffff) else (if i < 24 then 0x7ffe7ffff7cb1ffffd else (if i < 25 then 0x7f1ffffeffe0bfbfff else 0x7cdffffdffd0efffef)))) else (if i < 30 then (if i < 28 then (if i < 27 then 0x796ffff7ffc85effbf else 0x67ddffdfffc4afffff) else (if i < 29 then 0x4f7b7f7fffc21bffff else 0x2df7edffffc14ffeff)) else (if i < 32 then (if i < 31 then 0x7fffe4ddde3fefffff else 0x7fffd2bbfa3ffffbff) else (if i < 33 then 0x7fffc967b63fdff7ff else (if i < 34 then 0x7fff3f1ee1ffbfffff else 0x7ffebabbf17ffffffe)))))) else (if i < 53 then (if i < 44 then (if i < 39 then (if i < 37 then (if i < 36 then 0x7ffe7967b0ff7ffffd else 0x7ff9ff1e8dffffefff) else (if i < 38 then 0x7ff5fcdd8fbffffffb else 0x7ff3f96786ffffdff7)) else (if i < 41 then (if i < 40 then 0x7fefffe07fffffffff else 0x7f1fff106dfeffbfff) else (if i < 42 then 0x7cdffcd05fbdffffef else (if i < 43 then 0x7abffab07b7fff7fdf else 0x796ff96036fbfeffbf)))) else (if i < 48 then (if i < 46 then (if i < 45 then 0x7feff96736ffffffff else 0x67ddfc1ccdb7ffffff) else (if i < 47 then 0x57bfba1ae97ffdffff else 0x4f7b7906a4effbffff)) else (if i < 50 then (if i < 49 then 0x36fff099db3fffff7f else 0x2df7e845969ffffeff) else (if i < 51 then 0x1bfed823b27ff7fdff else (if i < 52 then 0x36ffc6ffff3feffb7f else 0x2df7c5fffe9fcff6ff))))) else (if i < 62 then (if i < 57 then (if i < 55 then (if i < 54 then 0x1bfec3fffe7fd7f1ff else 0x57be3fbff9ffbdfffe) else (if i < 56 then 0x4f7a3f7ff5ef3bfffd else 0x1bfe1bfff3ff77fdfc)) else (if i < 59 then (if i < 58 then 0x67d1ffdfcff7ffeffb else 0x4f717f7fafeffbcff7) else (if i < 60 then 0x2df1edff9fdfffdef3 else (if i < 61 then 0x796fffe77ffbfeffbf else 0x641dffdcfff4ffbfef)))) else (if i < 66 then (if i < 64 then (if i < 63 then 0x521fbfbafffefd3fdf else 0x490b7f76ffeafabfbf) else (if i < 65 then 0x309ff6f9fffdff7f4f else 0x2847edf5ffd9fefeaf)) else (if i < 68 then (if i < 67 then 0x182edbf3fffbf67d9f else 0x69db69ffff7fdff7f) else (if i < 69 then 0x5516d5fffc7fbfeff else (if i < 70 then 0x33a1b3fffeff1fdff else 0xf6c0ffffdff7fc7f)))))))
private def modes_10 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,4]]
private def badCols_10 : List (List Nat) := [[0x7ffffffffffffffff,0x38f6f8f193d9765fff,0x5b3bdb32ae6adffd97,0x6d5f6d54f4bffab6ad,0x0,0x0,0x0],[0x7ffffffffffff,0x7fff80fffc7f1fc7f,0x38f6f8f193d9765fff,0x5b3bdb32ae6adffd97,0x6d5f6d54f4bffab6ad,0x0,0x0]]
private def auts_10 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,6,5,7,8,9,11,10,12],[1,0,2,3,5,4,6,7,8,10,9,11,12],[1,2,0,3,5,6,4,7,8,10,11,9,12],[2,0,1,3,6,4,5,7,8,11,9,10,12],[2,1,0,3,6,5,4,7,8,11,10,9,12],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,6,5,7,0,2,1,3,8,9,11,10,12],[5,4,6,7,1,0,2,3,8,10,9,11,12],[5,6,4,7,1,2,0,3,8,10,11,9,12],[6,4,5,7,2,0,1,3,8,11,9,10,12],[6,5,4,7,2,1,0,3,8,11,10,9,12]]
private def chkMode_10 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0xffc00 0x3ff00000 0x7ffffc0000000 0x380001c0300c00 0x1c0000e00c00003 0xe0000700000300c 0x7f0000f800701c070 0x1000108000000000 0x38e6c0e11219465000 0x5b2a1b22206a100194 0x6d416d4404800a86a1 0x769db6984934ad2b4a badCols_10 m U b0 b1 b2
private def c10_0 : Cert := .s 1 0x4001226040800100 0x500018c408112001 0x1081baaa48900001 [(58,.s 0 0x12a2244810100 0x4400000602100101 0x42122a44ad00001 [(35,.s 0 0x400000802100101 0x5001202044010100 0x142122a046510001 [(27,.dc 0x538dd)]),(60,.dc 0x1e6528ba),(44,.s 0 0x21222604010100 0x4400000240800100 0x402032204a900001 [(22,.dc 0x755ab5b1675312a454f42d846)])]),(36,.ds 0x7d9835994d4911e3d4d429895 [(28,.s 1 0x210a9010000001 0x20001c42112000 0xa8040112101 [(44,.c 0 0x1020450012100 0x4020001000000100 0x4000120052100001),(60,.dc 0x1e653ca6)]),(23,.c 0 0x1001188408112100 0x4020001040800100 0x50001a804a940001),(25,.c 0 0x81000c42452000 0x40a0001000040100 0x5001188040412101),(22,.c 0 0x1001188404410100 0x4020001800100100 0x50001a8840542001)]),(28,.ds 0x39867 [(45,.c 1 0x1000188010101101 0x4000004c12002000 0x500038c000113001),(25,.ds 0xcb [(16,.dc 0x46c85)])]),(18,.ds 0xd332c95 [(35,.ds 0x14d46cd6 [(22,.s 1 0x4021028000440000 0x5000202846000001 0x102022a044400101 [(20,.c 0 0x102a000440100 0x4020000800140000 0x5200208804500101)])]),(33,.dc 0x1835352b438f5338bb),(22,.c 1 0x4000004402140101 0x500118e004400000 0x10003a8442540001)]),(26,.ds 0xd3 [(22,.ds 0x2d867 [(45,.c 0 0x208004400100 0x4020304800000000 0x400010cc00503101),(13,.ds 0x6e [(37,.c 0 0x2000a004400100 0x4000900800000100 0x20908c00502001)])]),(13,.ds 0x6e [(37,.dc 0x4ad16)]),(12,.ds 0x67 [(27,.dc 0x183588da11c06)])]),(12,.ds 0x67 [(22,.s 0 0x1001002c42410100 0x4000984000100101 0x10219ae040511001 [(45,.dc 0x795af5b165575332948411805)]),(27,.ds 0x18352d2b458de2ec86 [(30,.dc 0x1e65995e4f9133dcbf20c06)]),(25,.ds 0xcb [(16,.ds 0x86 [(23,.c 0 0x21008600011100 0x4000202240800100 0x20b0e042801001)])])]),(22,.ds 0xb6 [(45,.dc 0x16d46ccb2146e),(25,.dc 0x32c86)]),(25,.ds 0xcb [(16,.ds 0x86 [(23,.c 0 0x1202640810100 0x4220008200000100 0x220b0e042800001)])])]
private def c10_1 : Cert := .s 1 0x125000080038410048 0x440000a004843089 0x21480888a004530d1 [(1,.s 0 0x400802014050092 0x4000000622100002 0x42080863a540090 [(65,.s 1 0x4020808018440080 0x4400002400103000 0x420008408503002 [(33,.c 1 0x400108018043080 0x4400002010100002 0x24000008200143082),(44,.ds 0x58897 [(28,.c 0 0x24000100400100002 0x20002010000002 0x4020102000103080)])]),(43,.ds 0x1ae5750e37cb61943d [(28,.c 0 0x80602103000 0x4020002200000002 0x4000002412103092),(18,.c 0 0x8042a140000 0x4020002000040002 0x400000262a500092),(58,.ds 0x1d7 [(27,.dc 0x1f77555b4bd12430de0940f),(29,.dc 0x1f77555b4bd123a825)]),(13,.c 0 0x8242a100000 0x4020080000000002 0x400000062a502092)]),(60,.s 0 0x4000000422102002 0x420800010040092 0x5400802030540090 [(27,.c 0 0x1000800608000000 0x4020802200000002 0x5400002008043092),(12,.c 0 0x1000800622101000 0x4020802200000002 0x5000002010501092),(33,.ds 0x4b90d3a8a5 [(13,.ds 0 [(29,.dc 0xef)])])]),(13,.ds 0x6f [(29,.c 0 0x4000802420000002 0x20908000000000 0x400010a200402092),(44,.c 1 0x10400000061a102000 0x4000102004400090 0x100602502092)]),(44,.ds 0x59866 [(28,.c 0 0x4000000602110002 0x20002210010000 0x4020102000101092),(18,.c 0 0x10042e140000 0x4020002000040002 0x4000102208500092),(58,.c 1 0x400010042a100080 0x4020002204410010 0x2000062a500012)]),(12,.ds 0x67 [(33,.c 1 0x4000000002101082 0x10400000a03c010000 0x10000000823a101012)])]),(25,.s 1 0x4020802010440088 0x5000188c02001009 0x102018a200411041 [(13,.s 0 0x4080800e02802000 0x10809882000000c1 0x502010a800c00081 [(28,.dc 0x15f38c34)]),(23,.dc 0x889d66a52b458ce2ec660fc06)]),(44,.s 1 0x4000100400152089 0x402000200cc00008 0x20020000608552051 [(28,.c 0 0x20020002600012050 0x24000100200101058 0x20102010101081),(29,.dc 0x759bd6a52f44ceb21c660f837),(12,.ds 0x66 [(16,.c 0 0xa0002208c00010 0x4080000600110018 0x20100408511081)])]),(34,.ds 0x116 [(43,.dc 0x1d657cb7298951b866),(22,.c 0 0x21000800424150050 0x4020802000440018 0x142000a0005130c0),(20,.ds 0xa6 [(65,.c 0 0x20000002400902008 0x24020008000001000 0x4a0808410143088)])]),(20,.ds 0xa7 [(7,.ds 0x3a [(68,.c 0 0x1000082a04901040 0x4020008a00000008 0x10200880005130c0)])])]
private def c10_2 : Cert := .s 1 0x104400001038001089 0x5001200846010048 0x214012210440110d1 [(18,.s 1 0x4001008028140089 0x25000001806000048 0x2100022906c100041 [(4,.s 0 0x1820140011 0x5001200044040018 0x122120906c100001 [(22,.c 0 0x1001000864400010 0x4220201800000018 0x1221209040540001)]),(2,.s 1 0x21009004440044 0x182e100041 0x2022806a500005 [(65,.ds 0x1f66b13f [(22,.c 0 0x4001200840000004 0x20020201040400000 0x24000008800540005)]),(60,.dc 0x1e76b0ee378ce2dca605c06)]),(22,.ds 0x1e16b94e3bcb60d407 [(20,.ds 0xa7 [(65,.c 0 0x20001000800400080 0x24220201000000008 0x221209000540081),(26,.ds 0x1a953d3f4991d34cb729806 [(45,.c 0 0x20200800400000 0x4000200004000000 0x4020000000540000)])])])]),(13,.ds 0x4f86e [(20,.c 0 0x200010280104020d4 0x24020000800100050 0x5200209814500085),(2,.ds 0x1f1799ac52d24474b61ac16 [(65,.c 0 0x4001200840002004 0x20209058400000 0x24000008818400005),(0,.s 0 0x4000220802002044 0x1021201040400040 0x5001008878400005 [(26,.dc 0x895f76b98247cf434cb6)])]),(22,.ds 0xb6 [(36,.c 0 0x20001020066402050 0x4020001800000050 0x5001028840402081),(0,.c 0 0x21001000826400050 0x4220008800000010 0x1221228040402041)]),(36,.dc 0x1f16b124)]),(2,.s 0 0x2000022805a410040 0x420201040111041 0x4400009818501005 [(26,.dc 0x182530d2),(29,.c 0 0x4000220860000004 0x1021221040410040 0x5401008800411045),(60,.ds 0x1e6608cf [(28,.dc 0x7d9e56bd25478e32946505805)]),(48,.dc 0x20c608cf)]),(20,.ds 0x1824f9272983a [(68,.c 0 0x21028004410050 0x40000008000000d8 0x1020029800501081),(22,.s 0 0x20020028800400010 0x25001220004010058 0x1421209004511041 [(57,.ds 0x73d825391d0d007 [(7,.c 0 0x24000020804110000 0x220020000000048 0x5220008800500080)]),(7,.c 0 0x24000200804110040 0x420228000400048 0x5020029800501080)])]),(22,.s 0 0x21001200866010050 0x4600001800001019 0x1621229044411041 [(7,.ds 0x3f [(57,.dc 0x795ce6bd4f478f4348840f434)])]),(39,.ds 0x13e [(36,.c 0 0x24000000842000058 0x200210010040100d0 0x10400100807c010089)])]
private def c10_3 : Cert := .s 0 0x204010a0402953041 0x240009840000100dc 0x420b01602143095 [(49,.ds 0x79d8c21c25 [(57,.s 0 0x20002008100d0 0x4000000602152049 0x220008402942091 [(60,.c 1 0x4002000402142009 0x5000000000800088 0x1000000602142091)]),(6,.c 0 0x4002000200800044 0x2000160a100040 0x440000840a943085),(27,.ds 0x4f91737c3e [(2,.c 0 0x4002000200800004 0x1020001608010000 0x5400008408853005)]),(39,.c 0 0x2000400810094 0x4022001202000008 0x420009202943095)]),(57,.s 1 0x500098c000100089 0x4001024402842018 0x21000088602152051 [(30,.ds 0xf5 [(65,.dc 0x20e4fd1643807),(33,.dc 0x16643c92)])]),(60,.ds 0x1e75f024 [(27,.ds 0x430dd [(36,.c 0 0x1020440842094 0x4020021040040008 0x1020001008800095),(30,.ds 0xf6 [(34,.ds 0x117 [(7,.dc 0x6b9123d0de2f43d)])])]),(30,.c 0 0x100020800602042014 0x104400804040840008 0x5020001240801095)]),(30,.ds 0x15f3d025 [(65,.s 1 0x4020905200000088 0x4400004400803009 0x420001640043001 [(2,.s 0 0x20020001640040000 0x40090c048040001 0x4020109208800005 [(12,.c 0 0x20020800600000004 0x4000804240801000 0x20108048801005),(13,.c 0 0x24000800600800004 0x20801240002000 0x4000108048802005)]),(39,.c 0 0x20020808608000000 0x4000805200800088 0x420009048843081),(27,.c 1 0x4400104048043009 0x24000005400800088 0x400801240843081)]),(39,.ds 0x4f50f37427 [(36,.dc 0x1af4f927454cd1b43e05805)]),(27,.ds 0xdd [(36,.s 0 0x400000004081004c 0x200010400520d0 0x400018000804209d [(34,.c 0 0x408052058 0x4020001040840010 0x40001800488000cc)]),(33,.c 0 0x20000240810054 0x4000184048010048 0x420180208043095),(4,.dc 0x9807)])]),(27,.ds 0x4f4dd [(36,.ds 0x1f66ad6548c971bc1e05805 [(34,.c 1 0x20101400040094 0x20029008802008 0x2000008840805205c)]),(33,.c 0 0x20021020200810054 0x2400018c208010048 0x420188008043095)]),(39,.s 0 0x20021201600010050 0x24400004002143059 0x420209202943085 [(47,.c 0 0x200018000008100d4 0x24020008000010048 0x20808402103095)])]
private def c10_4 : Cert := .ds 0x4f90d29c2505406 [(13,.s 1 0x10400000007c100042 0x10011a80040020c1 0x25000188240100093 [(49,.s 1 0x4002000014000084 0x400000800a102003 0x821c1000d7 [(60,.c 1 0x400000001a100083 0x4020000200002014 0x2200020a100017)]),(25,.c 0 0x1201188040002046 0x4020000242000042 0x1220188212000085),(2,.ds 0x17 [(0,.ds 0x1f1799af5995c4f90f3d406 [(65,.c 0 0x24000000200002004 0x20021000250000000 0x4001108058100005)])])]),(44,.ds 0x6196703007 [(6,.ds 0x34 [(57,.c 1 0x4000100040100081 0x4001020032040000 0x1020250140041),(41,.c 1 0x104400000038141001 0x4000120000000084 0x4001002001410c5),(12,.c 1 0x10400010003a101001 0x4001000200000084 0x1002421010c5)]),(57,.s 1 0x4000120010040098 0x2400000006610000b 0x20250150013 [(48,.dc 0x60967388a62482703806)]),(16,.ds 0x33c82 [(29,.c 0 0x21020240010016 0x440002006000000a 0x4020100220001095),(12,.c 1 0x10400010001a101009 0x400100020001009c 0x120242101097)]),(12,.ds 0x66 [(28,.c 0 0x20001020210000094 0x2402000024000001a 0x400010005210108f)])]),(57,.ds 0x1cf [(48,.c 1 0x400100c01014000b 0x25000084026010008 0x1000088200110053),(20,.c 1 0x400000c01014008b 0x250020a4004010008 0x1000008204110053),(1,.c 0 0x212020a0064010002 0x4020024242000012 0x1220088216050090)]),(48,.ds 0x6183403007 [(12,.c 1 0x10400000403a10100b 0x500108c00401000c 0x21000088202101057),(39,.dc 0x13f2100f)]),(12,.ds 0x66 [(28,.s 0 0x200020882100100c4 0x2400000424011004b 0x20028052101097 [(60,.c 0 0x2024010000096 0x402002020200000a 0x1020000252101095)]),(1,.dc 0x795ae6293f354ce2143d0980c)]),(1,.ds 0xc [(49,.ds 0x18a [(25,.dc 0x33417),(26,.dc 0x7d9d36bd3f354a62503d0900e)])])]
private def c10_5 : Cert := .s 0 0x210002a046e410042 0x4022325040000002 0x5082984018450044 [(58,.ds 0x795d65753e2d4a621406 [(6,.c 0 0x23228040400044 0x4400300040000040 0x402010842a500005),(27,.c 0 0x200230a0404010004 0x244020a0040000002 0x5020108048000007),(48,.ds 0x609654f4ef33882 [(65,.dc 0x8300f)])]),(48,.s 0 0x20021088008412040 0x24000085022111041 0xa080903a541005 [(26,.c 0 0x104081900004040004 0x1000a0805008442000 0x400010c008503007),(60,.c 1 0x10400000503a101003 0x5001004000402004 0x1080801002541007),(44,.ds 0x167 [(29,.c 0 0x4080100020000006 0xa1001000410042 0x4001100000453045),(1,.s 0 0x1000002153002 0x20001018400002 0x400010001a543004 [(65,.ds 0x82986 [(20,.dc 0xa7)])]),(36,.c 1 0x10002010101a140001 0xa1001000412004 0x2008010000a500045)]),(1,.ds 0xf [(29,.c 0 0x881020001002 0x4001884000052000 0x21009000453006)])]),(13,.ds 0x29c6f [(49,.s 1 0xa2009010400004 0x102000140a102001 0x1080008418500047 [(26,.c 0 0x80008004400006 0x40a2001000000002 0x4002008408502005)]),(44,.c 0 0x24000300064000046 0xa0221050400042 0x408012041a502005),(39,.c 1 0x100020801418102001 0x200a0009026400004 0x80208448502047),(0,.ds 0x6 [(6,.c 0 0x80a20050002044 0x4020200048400040 0xa080103a500005),(22,.dc 0x1e55f8b5)])]),(39,.s 0 0x2000020846e110043 0x4020205040011040 0xa0809018141007 [(49,.ds 0x1ae6313d33cb629c8203c07 [(6,.c 1 0x141a101041 0x22009000400044 0xa0008402541005)]),(22,.c 0 0x20020208044410046 0x4000a05060000042 0x4020008422541005)]),(12,.ds 0x29866 [(27,.s 0 0x210820a4444001042 0xa0020048010003 0x2500010040c011045 [(47,.c 0 0x20020800404010004 0x5000800008000040 0x1020020048001047)]),(16,.ds 0x3b8ce20806 [(22,.dc 0x7cdae5fd153b4cd2946505805)]),(22,.c 0 0x20020220466400006 0x5000220040101042 0x1022984000501045),(0,.ds 0x6 [(6,.dc 0x14a3b834)])]),(20,.s 0 0x40023a4000100042 0x21020201404010043 0x25080904414150005 [(22,.s 1 0x105000984000440004 0x24000005404110003 0x10023a1000500007 [(6,.c 0 0x100022a20000400004 0x104000b05000000040 0x4020104400540005)])]),(0,.ds 0x6 [(6,.ds 0x14a3b834 [(22,.c 0 0x20020062440004 0x4000221040040040 0x22b05000400045)]),(22,.c 0 0x20020020066440004 0x40029a4040040000 0x1022b85000410005)])]
private def c10_6 : Cert := .ds 0xc [(49,.s 1 0x4022008008400000 0x4400000404053090 0x420008008443092 [(28,.dc 0x6bd8d49ce233ca61ac660e80e),(25,.ds 0xcb [(16,.c 0 0x602008402001000 0x4022001000000002 0x4600008000411082),(36,.c 0 0x1000008402400002 0x4022001000000002 0x5002008000442080)]),(36,.c 0 0x4002000404110002 0x1022009008400000 0x5000008008542092),(20,.ds 0x13f29c26 [(7,.dc 0x79dd66a4b7298961b866)])]),(48,.s 1 0x402100c018440000 0x24000085026111000 0x2000902a501002 [(47,.ds 0x20f60d7a35c6b [(20,.c 0 0x21001800004410010 0x4020800000102010 0x25200008000503002),(4,.s 0 0x21008008412002 0x5200000004001002 0x122080800c401010 [(29,.c 0 0x1800020412010 0x4020800000000012 0x5201008000413002)])]),(60,.ds 0x22260d2637c6b19826 [(58,.dc 0x1d73a8da),(22,.dc 0x49c67)]),(13,.s 1 0x4001001034100000 0x18900e402000 0x4000188028500002 [(65,.c 0 0x20001000018402000 0x20220109000000000 0x4200108018500002),(68,.c 0 0x21000000402012 0x4000001006000002 0x20189006500010),(4,.dc 0x1833a8da0940e)]),(44,.ds 0x167 [(29,.s 0 0x1000020050002 0x4220001000001002 0x221101000451010 [(58,.dc 0x7d9d76ad823b882)]),(36,.c 0 0x20001000014450010 0x4020101000040010 0x400110001a500002),(4,.c 0 0x2100000c450010 0x4400100010140010 0x4220100008501002)]),(4,.ds 0x13f498df19826 [(22,.ds 0x67 [(36,.c 0 0x1088004410002 0x20001000040012 0x4000088020540010)])])]),(44,.ds 0x167 [(13,.dc 0x7d9cf6ad23394b52986e0f425),(16,.c 1 0x10440000103a101000 0x4000100400410090 0x400321042501092),(20,.c 1 0x104400001010141000 0x24000100404400090 0x400321000501092)]),(13,.ds 0x4fcb629c6e [(28,.dc 0x7d9cf6ad23394a60f425),(47,.c 1 0x5000808008100000 0x24000000426402090 0x1000028048502092)]),(39,.ds 0x13d49cef374cf2d4a720867 [(57,.c 0 0x24000000466150002 0x220808010050000 0x422000c040500092)]),(20,.ds 0xa7 [(22,.s 0 0x210002a0404410082 0x4220225000001002 0x1620881000551080 [(4,.ds 0x27 [(57,.dc 0x1f579dae5ed5b250820900d)])])])]
private def c10_7 : Cert := .s 0 0x20482a20476040090 0x50022a4048410048 0x16a08810184510d0 [(59,.s 1 0x48008010140400c0 0x1000189c0e100041 0x58003a8048100003 [(55,.s 0 0x8801a8400001091 0x10a1221004010050 0x50013880441110c1 [(25,.c 0 0x81200442010040 0x4820201040010040 0x5881188000001081),(27,.c 1 0x1020189008001081 0xa1021444010000 0x10801a80400010d1)]),(33,.s 1 0x21020050841082 0x2018000e110001 0x112024a901053 [(60,.dc 0x79ccb),(39,.ds 0x13f [(25,.dc 0x32c85)])]),(23,.c 1 0x1020989008100081 0x21021402841010 0x100028844a151051),(22,.s 0 0x1801a80c44010040 0x4000881802101003 0x1021229046511043 [(44,.c 1 0x20101402141081 0x21001004410050 0x220442541053),(4,.s 1 0x1021289000400000 0x20001444111003 0x1000888840501013 [(18,.c 1 0x1001089004140001 0x20001c04400010 0x1020288040500013)]),(18,.c 1 0x10010890041400c1 0x20001c06400040 0x10202a8040500003),(7,.s 0 0x820220442011040 0x4000a01840110042 0x50200a8802501082 [(26,.dc 0x7d9af5313f478d52dca61940c)])]),(48,.c 1 0x1020989010041001 0x2100180e110002 0x100018880a101053),(16,.c 1 0x20809018100083 0x20101c02011010 0x32884a101013),(4,.c 1 0x1020909018140001 0x20081c04001010 0x1000308c48101013),(12,.c 1 0x10009880141010c1 0x20080c0e000040 0x102032804a101003)]),(8,c10_0),(37,c10_1),(35,c10_2),(23,c10_3),(33,c10_4),(2,c10_5),(1,c10_6),(44,.s 0 0x24000200466112048 0x4a1221050050040 0x4481120010143098 [(27,.c 1 0x400010100c001089 0x4481020440052008 0x204800210440410d1),(57,.c 1 0x4000100040152089 0x24081020436400008 0x81020050552051),(22,.ds 0x2d467 [(0,.ds 0x7 [(48,.ds 0x20c608cf [(29,.ds 0x3b86a [(3,.dc 0x1f36b9873a8b606c05)])])])]),(0,.ds 0x5 [(4,.ds 0x27 [(48,.c 0 0xa1001000053010 0x4480100000140018 0x4020101034101001)])])]),(48,.s 1 0x5001084018450048 0x24400005026101009 0x101480881008511041 [(13,.ds 0x4fc6f [(4,.c 0 0x81808018402010 0x40a0801020100010 0x520008803c500001),(36,.c 0 0x20081080036400040 0x4020081000002040 0x5081008018502001)]),(4,.c 1 0x104400005030101009 0x500108c00c410008 0x1480889008541011),(39,.ds 0x13f [(36,.c 0 0x2002000802e410040 0x4081000010050048 0xa1009018540001)])]),(13,.s 0 0x22220442402010 0x12022a904c000041 0x5220088028500011 [(65,.c 0 0x20080a08010400080 0x4020a01040102000 0x4280008458502081),(47,.c 1 0x5000808008100081 0x4000020466402000 0x1000028048502051),(28,.c 1 0x5000088010100081 0x4000001402002050 0x10022a9040100051),(55,.ds 0x1f6735bc6b56d3b8dd2983f [(49,.c 1 0x100000900c1000c1 0x4002001406002040 0x5082008008100011),(4,.c 0 0x80200464002010 0x42a0001000000010 0x1220289048102001)]),(7,.dc 0x738de2dc3f)]),(39,.ds 0x4f5273bcdd33cb529c8219c07 [(57,.c 1 0x4002804040150009 0x2408000c436400088 0x800080505500d1),(6,.ds 0x34 [(49,.c 1 0x4000014121410c1 0x22009008400040 0x4a000840a501001)])]),(20,.ds 0xa7 [(0,.ds 0x7 [(6,.c 0 0x82224010400040 0x4220201000001040 0x6a0821010541001),(22,.c 0 0x200228a0000440010 0x5200a04004050018 0x1620201004511001)]),(22,.s 1 0x50008840001410c8 0x24020004404410018 0x10222a0000501050 [(36,.dc 0x57526)])]),(0,.ds 0x6 [(55,.dc 0x1bc6396e3d824),(4,.ds 0x25 [(57,.dc 0x73cb5)])])]
private def c10_8 : Cert := .ds 0x20b [(52,.s 0 0x11028600402200 0x4010904a02000410 0x12009ac806410610 [(55,.c 0 0x4090024002002010 0x81020484010210 0x5211188484010400),(28,.ds 0x1654f5333fce733882 [(35,.dc 0x1f769d1c3ece315424)]),(18,.ds 0x5953345cff348ba25c55 [(35,.c 1 0x1001008084440400 0x200000886000200 0x1200028000400610)]),(23,.c 1 0x120098c000000600 0x18a4482802010 0x1200108682012410),(31,.c 1 0x928080400200 0x1200084086012000 0x12000a8a04410210)]),(31,.ds 0x3f826 [(41,.s 1 0x4000104894100200 0x2b4c12800 0x4080124a00552800 [(47,.c 0 0x820000c12800 0x1200800084000200 0x52000000a4712800),(21,.c 0 0x280124800042000 0x5080020080250000 0x1200100a80410200)]),(33,.s 0 0x24002084200102810 0x8230a00a10 0x520000c0b4b12000 [(25,.s 0 0x4000004202a12800 0x290050a00 0x5200188090a40000 [(49,.c 1 0x4000008010a00200 0x4002000082242000 0x8292852800)]),(44,.s 0 0x20200000220810200 0x20000000294052810 0x4200100000142a10 [(21,.dc 0x7d9cd3fcae2086a12c24)]),(18,.dc 0x7cde673933434fe358a52504d)]),(39,.ds 0x13f29c6f [(47,.c 0 0x20000800026412810 0x4200800080a00010 0x200008080d12a00),(35,.c 0 0x200000000a6452810 0x200008010240a10 0x4200008880512200),(49,.ds 0x18b [(26,.c 0 0x82008000440210 0x280000084040810 0x4200008000502a00),(25,.c 0 0x200008002052a00 0x4080000090a50800 0x282008090c00200)]),(38,.dc 0x4d0af)]),(13,.ds 0x8358d29c6b [(26,.c 0 0x82800800400210 0x280900084000010 0x4200100000502200),(29,.c 0 0x1280980820000010 0x4080800800000210 0x5200180080402000)]),(20,.c 1 0x4002904800100200 0x20080080094c10200 0x4080004890d40810)]),(51,.ds 0x6793e [(41,.ds 0x14d [(16,.c 0 0x200000620010200 0x4008904b00210000 0x288924810c00200),(33,.dc 0x7dd0e41ce42ec6e),(13,.s 0 0x1280900c00002000 0x4080820900600200 0x1208120014c00200 [(29,.dc 0xea2d46d)])]),(33,.ds 0x10d [(13,.s 1 0x4202108100000200 0x4000000136a02000 0x20200008234a00210 [(43,.c 0 0x200080202002010 0x4000000220200210 0x4208080030a00000)]),(18,.c 0 0x20002000222040210 0x4200004104a40010 0x1208188206a00200),(4,.c 0 0x1008080224810810 0x4002104310200810 0x520a18c100010200)]),(13,.ds 0x20d1ac25 [(26,.c 0 0x282800c04000010 0x4080900100000210 0x4208108504402000),(29,.dc 0x6f57d5995e474ef)]),(4,.ds 0x25 [(16,.ds 0x83 [(29,.dc 0x6f57d59934474ef)])])]),(20,.s 0 0x212829a0a00000410 0x4081804f00052810 0x1201188400152e00 [(26,.ds 0xd6 [(44,.c 0 0x4001120400142810 0x200020004040a10 0x4280100200500600),(22,.c 0 0x3808c04142000 0x4202804900000200 0x200028000542e10)]),(28,.s 0 0x24003124d00012010 0x212000a8010000410 0x520218cb00100600 [(11,.c 0 0x202020a8200000a10 0x1001000610000810 0x520110cc00100200)]),(23,.ds 0xba [(49,.c 0 0x2000600152810 0x4000000000840a10 0x5200008600912400),(65,.c 1 0x420090c100800400 0x4001004700102200 0x200008200940e00)]),(22,.s 1 0x200028a0100400600 0x4001984d00112000 0x24002124800540c10 [(39,.c 0 0x4001000c00152810 0x20080c100040a10 0x24202008800500600)])]),(33,.ds 0x10d [(13,.s 0 0x24003020340002010 0x20000000234a00210 0x5202188174a00400 [(25,.dc 0x61cca)]),(18,.ds 0x25825 [(39,.c 0 0x20200c000040210 0x4001000140a40010 0x20201008266800600),(23,.c 0 0x4003124140840000 0x1200080040040200 0x25202184302000410)]),(39,.c 0 0x20202008220010a00 0x4001000354a10800 0x20100c056800610),(4,.ds 0x25 [(16,.c 0 0x202000220010200 0x4001000350a10000 0x201104050800610)])]),(13,.ds 0x20d1ac25 [(26,.c 0 0x4083820940002010 0x280800c04000210 0x4202108544400400),(29,.c 0 0x4000800d20002010 0x81820940400210 0x52811a8040402400),(39,.c 0 0x203808c00002200 0x4082800950e00000 0x20280008052c00610)]),(39,.ds 0x13e [(30,.c 0 0x20200008426050a00 0x4080000050e50800 0x28080c850c00610),(48,.c 0 0x20200008026050a00 0x4081000110e50800 0x28180c810c00610),(4,.c 0 0x200008424050a00 0x4002804900250800 0x28280c810c00610)]),(4,.ds 0x25 [(16,.ds 0x83 [(29,.c 0 0x4080904d20000010 0x81800840410210 0x4201104140410400)])])]
private def c10_9 : Cert := .s 1 0x400000413ca00200 0x400b026140152000 0x8000274b52810 [(43,.s 1 0x90800c8043200 0x82032a00004 0x90022d0a43814 [(20,.ds 0x1834acff29857 [(68,.c 0 0x1082000901200 0x4000080200002800 0x280103e14)]),(68,.c 0 0x90800c2003000 0x4000082000a00200 0x40090022c0a03c14),(10,.ds 0x57 [(21,.c 0 0x801082040043000 0x400008000a200200 0x100024a043614)])]),(25,.s 0 0x81b0042c0052800 0x10100302001a00 0x40091021c2a53004 [(28,.s 0 0xc212012c04 0x10090002c0011a00 0x580b00a0d0001404 [(32,.c 1 0x4801002110000404 0x4000008102003200 0x80000a200011604),(52,.c 0 0x11000202013200 0x4010006290000000 0x500010e002001604),(44,.c 1 0x102010000604 0x90000c2003200 0x90022d0013c04)]),(10,.s 1 0x5000108100200604 0x4003006142202000 0x100310a240010404 [(18,.ds 0x97 [(49,.c 0 0x8002a40000 0x4002000000040200 0x5002008200a00404),(23,.c 0 0x1002242840200 0x4810004140040000 0x1810108202000604)]),(12,.ds 0x67 [(37,.c 0 0x2202811200 0x104010000300210000 0x101010108002001600),(23,.ds 0xbf [(49,.dc 0x18e)])]),(23,.ds 0xbf [(49,.dc 0x7858e4fc17)])]),(60,.s 0 0x812006202043800 0x4010000200a00a04 0x50090000c2a43004 [(32,.c 0 0x101809000000043000 0x104000000302040200 0x1009002202801204)]),(39,.c 0 0x812006202001a00 0x40190003c0252800 0x90080c2853204)]),(44,.ds 0x1673f8ac19c56 [(30,.s 1 0x4000100208200c14 0x4000000024a01200 0x240051e14 [(28,.c 0 0x20800000240013800 0x4000100200010a00 0x4000100050003414),(13,.c 0 0x2000010006c000400 0x240002210 0x4000100208a02414)]),(18,.ds 0xbb25816 [(29,.c 0 0x80002a0000410 0x1022200040210 0x4009122080040404),(26,.dc 0x1f15350e3f0d325426),(10,.dc 0xa615c17)]),(13,.ds 0x6b [(37,.ds 0x12e [(29,.c 0 0x4000102200000010 0x8000200002210 0x40081000a0002400),(31,.c 0 0x20010002284802010 0x24010100210200000 0x4000100088102210)]),(2,.ds 0x16 [(29,.c 0 0x90200a0002000 0x4000120000000200 0x4009100280002404)])]),(16,.ds 0x83 [(2,.s 0 0x19020200911000 0x1000000002b8010600 0x1040181000b8101404 [(21,.dc 0x885673f8ad)]),(41,.dc 0x85)]),(2,.ds 0x16 [(29,.c 0 0x90200a0001000 0x4000120000000200 0x4009100280001c04)])]),(60,.ds 0x79c67 [(13,.s 1 0x104002022160200200 0x4001000190a02414 0x100222d0800614 [(20,.c 0 0x4003022100102000 0x1000000300000200 0x5000000290902414),(27,.c 1 0x4000000188a00614 0x4003022140202000 0x130222c0800414)]),(18,.ds 0xfe25816 [(29,.c 0 0x10090260c0040010 0x20220040610 0x50090003e0000404),(21,.c 0 0x802026048040200 0x50090200c0240000 0x1009000288000614),(23,.dc 0x7c50f3d49515826),(10,.dc 0x3d8a615c17)]),(31,.ds 0xfe [(21,.c 0 0x802024200001210 0x1000000288000010 0x5000022008201204),(2,.c 0 0x12020220001a00 0x5010004208100800 0x1000020098901204)]),(10,.ds 0x56 [(21,.c 0 0x1803026040001000 0x4000020048200200 0x1001000208001614),(2,.c 0 0x13020040901200 0x104012004178000000 0x101000000238101604)]),(2,.dc 0x889e1695993a8e213c16)]),(31,.ds 0xfe [(21,.dc 0x14f4fd332b08619c16),(2,.ds 0x4fc8519c16 [(29,.dc 0x53ceb)]),(12,.s 1 0x1000000080ac101200 0x2026094800010 0x28210911a10 [(65,.c 0 0x2298800800 0x24000004200000800 0x20000008098101200)]),(39,.ds 0x13f [(16,.c 0 0x22b0810010 0x104812004200000010 0x1008120080b8900200)])]),(39,.s 0 0x20812002234a00804 0x4019004340052800 0x900a05cb52204 [(4,.ds 0x24 [(52,.c 0 0x1100a204053000 0x4010004208000200 0x8018843610),(12,.ds 0x4c92a3b8ab19456 [(27,.c 0 0x80b006244811000 0x4000008308210200 0x900804c801e10)]),(10,.c 0 0x80200e208100210 0x4001000340252010 0x100807c952600)]),(10,.ds 0x56 [(21,.dc 0x20c4c8ab21067),(12,.ds 0x65 [(27,.c 0 0x20013002044811000 0x2401200c108000200 0x800008248801604)])]),(12,.ds 0x65 [(27,.c 0 0x2081b006244801000 0x24010008308200200 0x900804c811a04)])]),(2,.ds 0x8519c16 [(29,.dc 0x19961d4f3ac56),(10,.ds 0x56 [(21,.c 0 0x20003024240053000 0x24000000208210200 0x1020048043604)])]),(10,.ds 0x56 [(21,.c 0 0x20802026240001210 0x24001000200252010 0x100001020048053600),(12,.ds 0x67 [(16,.dc 0x2227c4ea3888513c26)])]),(12,.ds 0x66 [(28,.dc 0x43d053d8e22984e)])]
private def c10_10 : Cert := .ds 0x1f7491073f85609816 [(43,.s 0 0x800800b2c00414 0x1081400042a00 0x40910004d0d42c14 [(21,.ds 0x6f19f579123fcf7378ad09015 [(59,.c 0 0x880001402040210 0x40890000c0240010 0x90810ca400600)]),(27,.c 1 0x81008000604 0x890014c0802000 0x880800c0840c14),(51,.dc 0x7759e09c15),(59,.c 0 0x800001402140a10 0x40810000d0840810 0x810810d2d00600)]),(41,.ds 0x19e53417 [(16,.ds 0x83 [(29,.c 0 0x880204a0400400 0x21000010200 0x4088100980410404),(20,.c 0 0x800020400110000 0x4000121900000200 0x4080100990d10404)]),(20,.s 0 0x1800021404042c00 0x80020090c40a04 0x5080101894d00404 [(32,.c 0 0x880021400142200 0x5080020104040000 0x1000001014d00604)]),(13,.ds 0x3506b [(29,.c 0 0x88020420002000 0x4080121900000200 0x5008100980402404),(60,.s 1 0x104010001108200200 0x1490c02604 0x4090020190e00404 [(35,.c 1 0x4000000098600604 0x5008021000202000 0x1008001890400404)])]),(60,.s 1 0x104010001128200a00 0x80001c90c00604 0x4090020190e40c04 [(59,.c 1 0x88000198e00600 0x1000001d00200000 0x1088021090c40c00)])]),(30,.ds 0xf5 [(11,.s 0 0x20880000c74800010 0x1080109808400210 0x500010805cc00804 [(25,.c 0 0x4800000c02000800 0x80001050800a00 0x5880108050c00004)]),(60,.s 0 0x80000472a40014 0x4880001040042200 0x5800000018e02414 [(35,.ds 0x11a [(29,.dc 0xef1b815)])]),(13,.c 0 0x20080108c2e400400 0x4080001840002200 0x4000108058e02414),(39,.dc 0x88a0b7c53f478e237cb72484f)]),(20,.s 0 0x24002100d04050810 0x80001090c40e14 0x5082108990d00404 [(59,.ds 0x1da21027 [(26,.dc 0x775824fd043f4b52989715424),(48,.s 1 0x1001001010150200 0x109800c00600 0x1000108100510c10 [(55,.dc 0x1bf59883)])]),(13,.ds 0x20c6086d [(60,.c 0 0x1003000d00102000 0x4002001900000200 0x5080000090d00414)]),(48,.c 1 0x100080009010c40604 0x4001101804110200 0x4080108900d00c14)]),(48,.s 1 0x80109018c00604 0x20001001026052a00 0x81008910c52c14 [(68,.c 0 0x4000000906a00010 0x1001900012a10 0x5001108000e12c04),(21,.dc 0x1e66f5662b04a),(60,.ds 0x798e2 [(23,.c 0 0x1011000108800c00 0x10001102042a10 0x580000000a042414),(55,.c 0 0x8100010a002810 0x4890001020000210 0x581000012a000c04)])]),(51,.ds 0x6793e [(60,.s 1 0x104000001038a00204 0x880001402042210 0x4082000902a40014 [(11,.dc 0x1f777dbe63d1b32cb617426),(22,.c 0 0x180a000d20400000 0x2001902042210 0x5008000002642014)]),(13,.s 0 0x24082100d22000010 0x80001014a00214 0x400a108914e02004 [(27,.c 1 0x8000900ca00204 0x4002101d04202000 0x24082108900800014)]),(4,.ds 0x25 [(16,.ds 0x83 [(29,.dc 0x1b95991d414ef)])]),(2,.ds 0x17 [(49,.c 0 0x200040e410800 0x8a009010040200 0x4088008018e50804)])]),(60,.s 1 0x1000800010b8c00614 0x4810001400202a00 0x4092000990e00c14 [(18,.c 1 0x1000001088600604 0x1422a40010 0x1002000d82440414),(25,.ds 0xcb [(59,.dc 0x1f179dd946cac1744a)])]),(39,.ds 0x13e [(13,.c 0 0x20002008d2e002000 0x4012001900200200 0x4090008098e02414),(4,.ds 0x25 [(16,.c 0 0x4812000920200010 0x1d88010210 0x4090008498e10400),(31,.c 0 0x100080000890840810 0x4812001024240810 0x1048920080b8400200)]),(31,.s 0 0x80000892850804 0x4812001024250800 0x48920080b8c00204 [(65,.dc 0x8291f)])]),(13,.ds 0x3506b [(29,.c 0 0x4000100d00002000 0x1020000200 0x40801009a0400414)])]
private def c10_11 : Cert := .ds 0xfe09816 [(41,.ds 0x14d [(13,.c 0 0x1080920808402000 0x4090800820200200 0x50101000bce00004),(16,.ds 0x83 [(29,.c 0 0x20020011200 0x4000904800010000 0x80924880401204),(12,.ds 0x67 [(47,.c 0 0x810020000001200 0x10800088410000 0x4000020088e11204),(38,.dc 0x4d0af)])]),(60,.s 1 0x1000000098400204 0x24890a01000 0x101080820000e41004 [(29,.c 0 0x20020041a00 0x4080824800040800 0x1080800880401204),(11,.s 0 0x4800024800800800 0x80820010000a04 0x5880804098400004 [(12,.ds 0x7cd33378b61944e [(59,.dc 0x1da)])])]),(12,.ds 0x67 [(47,.dc 0x1f1779a55f14b3bcd72fcaf),(38,.dc 0x4d0af)])]),(37,.ds 0x12b [(29,.s 0 0x4080902800050010 0x80808000442a10 0x40001088a0403800 [(43,.dc 0x15f1b85e),(60,.dc 0x7cde54b91c3a8b625c4e)]),(60,.s 0 0x104090802000a40800 0x100080800002043210 0x501000008a603810 [(28,.dc 0x79d2f470fb38cca1a86513424),(35,.c 0 0x1000002808400000 0x4010000800200a00 0x501000008a643810)]),(25,.s 0 0x80888810c12000 0x4000882800200a00 0x408000a092e41800 [(44,.s 0 0x104090002000a40800 0x100080000080452200 0x4010100082613800 [(28,.dc 0x690e72086e)]),(52,.dc 0x1a74a86d)]),(13,.c 1 0x18809c400200 0x4000002094a02000 0x408098a808e00010),(39,.s 0 0x104090802000250800 0x100080800894841010 0x4010008808e01a10 [(65,.c 0 0x80808808c40200 0x4080802090240800 0x2400000a008601a00)]),(12,.ds 0x67 [(47,.c 0 0x2000000200c410210 0x24010800000200810 0x4010000088e01a00)])]),(13,.ds 0x7dda76357d5751d3bcd42bc6b [(68,.c 0 0x1000188802402010 0x884000210 0x5000188084e00004),(44,.dc 0x1f46f5a1598ff39cd72fcac),(39,.c 1 0x4080208018600204 0x40000000a6a02010 0x82808892402014)]),(60,.ds 0x895f777dbd69d7d4cd1b3bce4 [(11,.ds 0x6f97c [(68,.c 0 0x802801a10 0x4000004000000810 0x1000000082401204),(12,.ds 0x66 [(55,.c 0 0x8820040a2001010 0x1080200008000210 0x50002000aa001804),(22,.c 0 0x802200020001a00 0x4000a04802000810 0x1000804882401214),(2,.dc 0x1f662cff33c67)])]),(12,.ds 0x66 [(22,.c 0 0x100802a04802001010 0x104010a00020200200 0x50100008a2601014),(2,.dc 0x7d1be634e62bc67)])]),(39,.ds 0x4fd342bc67 [(49,.c 0 0x2000006051800 0x4000008008650a00 0x82008098c01214),(47,.dc 0x20b7c57c),(35,.ds 0x46cef [(26,.dc 0x2227c4fc3504f)])]),(12,.ds 0x67 [(47,.dc 0x82df15f0af),(38,.dc 0x4d0af)])]
private def c10_12 : Cert := .ds 0x19f [(49,.ds 0x1bf6658e4fce72fcb719817 [(13,.c 0 0x200840a002200 0x500a000004200000 0x108800801cc00214),(4,.dc 0x20c25)]),(13,.s 0 0x20000aa2d26000200 0x4080880910a00014 0x8822a010c02214 [(27,.s 1 0x4008980908200200 0x4000002504a02004 0x889a2804800014 [(39,.dc 0x17d4f91d)]),(44,.ds 0x1f76f1655312f2bc6e12c24 [(28,.dc 0x20c7d59e5bce61a815)]),(60,.c 1 0x4000202110e00204 0x104000020522202000 0x100080802c30c00014)]),(60,.ds 0x14d09416 [(68,.c 0 0x20c02001a10 0x5008024100400810 0x1008002000e01204),(59,.ds 0x76dbd6657d53d1d33c9719c27 [(11,.c 1 0x1008a00018001200 0x80800c12c00000 0x1088020000c01810)]),(12,.s 1 0x4000224108a01210 0x4000006532400004 0x80822810e01014 [(11,.ds 0x5f [(28,.c 0 0x1008220c02001800 0x4000226000000a00 0x5008006010001014)])])]),(4,.ds 0x25 [(16,.s 1 0x400820c118c00200 0x4000006520211000 0x88808c30e01010 [(44,.s 0 0x4800202420210000 0x80200010c10210 0x4088102010e01010 [(27,.dc 0x7ddbc4a916378af21824)])]),(39,.ds 0x13e [(37,.s 0 0x88802014840810 0x4000000d00201810 0x88808c18441200 [(29,.dc 0x11e3bc94)]),(12,.ds 0x67 [(47,.dc 0x17d2fc5e),(38,.c 0 0x20842c400a00 0x4088204010000800 0x88008018e01210)])]),(12,.ds 0x67 [(47,.dc 0x17d2fc5e),(38,.c 0 0x20042c400a00 0x4088204010000800 0x88000018e01210)])]),(39,.ds 0x4f816 [(37,.s 0 0x88802010850800 0x24000000526211800 0x2008880843e441200 [(35,.c 0 0x2000000802e450a00 0x4000002010250800 0x400800a808401200)]),(12,.ds 0x67 [(47,.dc 0x20b7c57d4fcbf2185e),(38,.ds 0x134 [(21,.dc 0x22582dbd6653f2bc86)])])]),(2,.ds 0x16 [(41,.ds 0x14d [(16,.ds 0x83 [(29,.c 0 0x88900c20001000 0x4080824900000200 0x8120000411204),(12,.s 0 0x88120c00011000 0x4080024108400200 0x8100818e01204 [(47,.dc 0x17d)])]),(12,.ds 0x67 [(47,.c 0 0x8020424801800 0x4000020008600a00 0x8800008c01204),(38,.ds 0x134 [(21,.dc 0xae)])])]),(12,.s 0 0x20008b84c24010800 0x4000200102211a00 0x88984812c01204 [(27,.c 0 0x20088800c04811000 0x80984808000200 0x4008184108a01804)])]),(12,.ds 0x67 [(47,.ds 0x17d2fc5e [(16,.dc 0x7c54b4ad163b8ce2ecb721c66)]),(38,.c 0 0x2000020442e410800 0x4088200010a10800 0x88024018c01200)])]
private def c10_13 : Cert := .s 1 0x4081222158e00200 0x4002984d26200400 0x839a6850c50c00 [(57,c10_8),(33,c10_9),(36,c10_10),(20,.s 0 0x20002aa2c04010200 0x4082884990c00414 0x8022a090d43614 [(44,.s 1 0x300094101200 0x81002494c12404 0x80122000d41c14 [(65,.c 0 0x20001200480043800 0x4000300000100a00 0x4081102490d43404),(68,.c 0 0x1022004901a10 0x4000020480012810 0x100480513604)]),(59,.s 1 0x1a88100101200 0x808a0514c00410 0x80028010d51e10 [(35,.c 1 0x1000208090400600 0x1000894111000 0x1000028800541c10),(31,.dc 0x7995b534ff3908312825),(60,.c 1 0x80a00110c00600 0x1001800500101000 0x1080020010d41c10)]),(48,.s 0 0x81880914c00414 0x4000884900052800 0x80008010d53e14 [(65,.c 0 0x20080800800101200 0x4081804900042800 0x1008010d43e04),(60,.s 1 0x4001004110141200 0x4000004900c00c14 0x100080800000501e14 [(13,.c 0 0x1001800900102000 0x4000800900000200 0x5080000010d00414)])]),(60,.ds 0x7946a [(18,.dc 0x6291a45494),(11,.ds 0x6291a4545c [(47,.c 0 0x822000901210 0x4000800400000810 0x1000000480501a04)])]),(11,.c 0 0x20002888c04101200 0x4002aa6800000800 0x8022a090d01a14)]),(31,c10_11),(51,c10_12),(13,.ds 0x1ac25 [(29,.c 0 0x81222c40002210 0x4080880920000010 0x500032a060400604),(26,.s 1 0x8000800c400604 0x3222444002000 0x83a2a940400414 [(68,.c 0 0x4001000d04002010 0x22940000210 0x400012a040402404),(44,.dc 0x6f566)]),(60,.c 1 0x4080a00908200614 0x4001022552e02000 0x100093822850c00414),(39,.dc 0x1bd61d7d4f92f474f715816),(2,.dc 0x63417)]),(60,.ds 0x25 [(68,.c 0 0x24842001a10 0x5001020500200810 0x1001002440c01604),(52,.c 1 0xa02018c00604 0x1001804c12001000 0x1081022400c41414),(59,.ds 0x76ccf [(12,.s 1 0x5001000148201200 0x4080000d12e00410 0x1081220050c01c10 [(47,.ds 0x5f54f [(11,.dc 0x7c57c53425)])])]),(2,.ds 0x17 [(49,.c 0 0x2000002041a00 0x5000000408240800 0x108000041ac01604),(38,.ds 0x134 [(21,.c 0 0x81024442041000 0x4080220048200200 0x1001200408441604),(12,.dc 0x6fce72dc66)]),(12,.ds 0x1bd61d7d53d1d3dc6715816 [(11,.ds 0x2fc5e [(28,.c 0 0x1001220c42001800 0x4000220000000a00 0x5001000050001004)])])]),(12,.ds 0x67 [(47,.c 0 0x1820462801010 0x4000802000200a10 0x5001022048e01c00),(38,.ds 0x4d0af [(10,.dc 0x61cf515826)]),(10,.dc 0x61d1d3dc56)])]),(39,.ds 0x4f816 [(37,.s 1 0x8118e00600 0x20000002526250800 0x8080a810c50c10 [(68,.c 0 0x8404011a10 0x4000000902200810 0xa802c01600),(12,.s 0 0xa00cc10a00 0x4080800902210c10 0x20090808c2a401610 [(28,.dc 0x20a6912d449043948219855)])]),(30,.ds 0x3d427 [(11,.s 0 0x24880000460000804 0x80804856000010 0x400080c80a400a14 [(23,.c 0 0x20800800440001210 0x400080400a000810 0x804a801a04),(12,.c 1 0x10000080c038400804 0x20000804446001200 0x80008840401a14)]),(12,.ds 0x19c56 [(47,.dc 0x82df15f13f2bc26),(38,.dc 0x4d0af)])]),(48,.ds 0x18333c27 [(29,.c 0 0x80808820001200 0x4081804900050000 0x1008000451e14),(12,.ds 0x19c56 [(47,.ds 0x5f483 [(11,.dc 0x2ec5e)]),(38,.ds 0x134 [(21,.c 0 0x20001000000011210 0x2400000400a200010 0x8000c00a401604)])])]),(4,.ds 0x25 [(16,.c 1 0x4080204118c00610 0x400000c520211000 0x82808830e01410),(12,.ds 0x6f57d4d11d2dcae1985f [(28,.c 0 0x208c00001a00 0x4812204100000800 0x812008010001610),(49,.dc 0x6e45d)])]),(12,.ds 0x19c56 [(47,.dc 0x82df15f0bf2bc5e),(38,.dc 0x4d0af)])]),(12,.ds 0x67 [(47,.ds 0x835f15f14d4bcb71985f09417 [(21,.c 0 0x20001820440011010 0x400080000a200210 0x80102204a401604),(16,.c 1 0x800008c00614 0x1802422011000 0x20462c01414)]),(38,.ds 0x1bf4d0e72dc6609c17 [(21,.dc 0x3d4ae)]),(4,.ds 0x25 [(16,.ds 0x83 [(29,.c 0 0x1300d40011010 0x4000200060000200 0x4080102920401410),(10,.dc 0x18d60cf515827)]),(10,.ds 0x56 [(30,.c 0 0x880000c60001210 0x4080000814a00010 0x18005ce01600),(48,.c 1 0x100000180138600400 0x1000104a01200 0x80180800401610)])]),(2,.ds 0x15816 [(41,.ds 0x14d [(16,.ds 0x83 [(29,.c 0 0x20420011200 0x4000100900010000 0x80120900401604)])]),(30,.c 0 0x20000000466011a00 0x4000180808210800 0x80180858c01604),(48,.ds 0x183 [(29,.c 0 0x80000820001200 0x4081000900010800 0x1180000411e04),(25,.c 0 0x11000002011a00 0x4010180900200800 0x80180812c01604)])]),(10,.ds 0x3d456 [(48,.ds 0x183574cf [(29,.c 0 0x80000820001200 0x4081000900010000 0x1180000411600)])])]),(2,.ds 0x17 [(49,.c 0 0x40a050a00 0x4002000014250800 0x408200000ac00604),(38,.dc 0x61d4f4d0f52bc5f15816)]),(4,.ds 0x25 [(16,.ds 0x83 [(29,.c 0 0x4000b04d20000000 0x1a02040010200 0x4081106940410410)])])]
private def c10_14 : Cert := .s 1 0x4006184128001008 0x5200227006092009 0x21206383104011151 [(59,.s 0 0x88002040a080810 0x40801a8100201011 0x100818900e091841 [(50,.c 0 0x108c021006001050 0x4880028000200010 0x180820900c011841),(45,.ds 0x16e [(25,.c 0 0x888200400010040 0x4000200102290840 0x1088188002081801)])]),(2,.s 0 0x21088021426001040 0x4080220008292800 0x100c38110c093844 [(49,.c 0 0x82008000092004 0x500a001004201040 0x108800940e001845),(38,.c 1 0x2500000442c001001 0x400002c002280804 0x21000208404211845),(39,.c 1 0x4009008083041 0x24000001526200044 0x4000208100213805),(0,.ds 0x7 [(19,.c 1 0x281008281041 0x24000180126000044 0x4080121100201005)])]),(11,.s 0 0x2028022042a000811 0x40861a4000000018 0x120e38500c001841 [(8,.s 1 0x4000007004000100 0x1204189406001001 0x52003ae000001801 [(27,.ds 0xdf [(12,.c 0 0x108812a004001000 0x40840a4000000100 0x5008108408001901)])]),(37,.c 1 0x1004188008001049 0x24000002426000048 0x500008a000001811),(39,.c 1 0x4002205026001009 0x420400c408000808 0x2020000902e001851)]),(39,.ds 0x6493e44cee2b89a [(49,.ds 0x1ce628df34c9f1bc06 [(36,.s 0 0x4002000000092050 0x140e200051 0x408a00840a000001 [(3,.dc 0x7ddbc6798f4f915374cd07805)])]),(32,.ds 0x104 [(3,.c 0 0x20088008426001010 0x4080203000090018 0x20820b108091001)])]),(21,.ds 0xac [(38,.c 0 0x20088020002080150 0x24000004400201150 0x1288200408211001),(3,.c 1 0x5204303008010009 0x4000020402281018 0x21202283400211011),(34,.dc 0x18d5895d458460d826)]),(34,.ds 0x113 [(41,.c 0 0x280120108092000 0x4080024420000108 0x120810152c001140),(19,.dc 0x3ac9a)])]
private def c10_15 : Cert := .ds 0x1ce498f419c3f [(50,.s 0 0x2088402006a100000 0x5280223044010048 0x120420b00e1130c0 [(52,.ds 0x1be691925393e32856 [(27,.c 1 0x1004003008000448 0x80040130c8 0x108002b000003480)]),(21,.ds 0xab [(3,.c 0 0x21280223040010400 0x408402004a000008 0x120420b00a201480),(10,.ds 0x57 [(16,.ds 0x82 [(59,.dc 0x1df)])])]),(11,.ds 0x5d [(12,.ds 0x66 [(27,.dc 0x20f4a867)])]),(10,.ds 0x57 [(16,.ds 0x82 [(29,.dc 0x648ee21c56),(59,.c 0 0x880228040010400 0x400420004a110000 0x8402900a101480)])])]),(11,.s 0 0x2088202046a000800 0x4280227044000048 0x120038b40e0018c0 [(20,.s 0 0x8023ae000101800 0x25000220484000848 0x210801884841010c0 [(36,.c 0 0x210801a8404100000 0x4882020080000048 0x5802189000100880),(57,.dc 0x20a73d33)]),(31,.s 0 0x24882026026000000 0x280220088000848 0x5a0238e008001880 [(36,.dc 0x1f77698a48cfe378d33381e)])]),(21,.s 0 0x280223042282000 0x250800044c0010048 0x2120038b4802110c0 [(49,.dc 0x73dbe6313e494df2b456),(59,.ds 0x7694c448df338ab27856 [(45,.dc 0x1e56fd6c21034)]),(27,.ds 0xdf [(65,.s 0 0x20080004448002008 0x4080003040280400 0x10f008083488 [(31,.ds 0xfe [(38,.dc 0x135)])]),(10,.dc 0x5311220857)]),(10,.c 0 0x20280223440010440 0x4080024042202008 0x120038f0020034c8)]),(20,.s 0 0x24882024000102008 0x280223084080440 0x520038f000183488 [(16,.ds 0x40c87 [(10,.s 0 0xa02222400010400 0x408222c000100008 0xa8010a100101480 [(36,.dc 0x769bc63966495032141f)]),(34,.dc 0x1f36f98c5b13e4cd124141b)]),(32,.c 0 0x21a80223404000440 0x4080028000182008 0x120020b1041834c0),(34,.ds 0x112 [(49,.c 0 0x1202001004082440 0x4002000400101008 0x12800094041014c0)])]),(31,.ds 0x4fcfd [(49,.dc 0x1e56fd8c494fe378d51943d),(27,.s 0 0x1080022088090040 0x4880005004002008 0x580018c0880130c8 [(65,.dc 0x83df34cd271b81b),(52,.c 1 0x10001880880810c8 0x7084012048 0x10801ab004011080)]),(52,.dc 0x795bf691655754a4f4ff1943d)]),(27,.s 0 0x8801a0540003080 0x25080025044010048 0x2100018910c0914c0 [(49,.c 0 0x80008408092400 0x4082000000000048 0x500200900c081480),(37,.s 0 0x21010002504091040 0x4010180108000408 0x2108018840c0014c0 [(13,.c 0 0x21010188408002400 0x24010002104000040 0x108018a00c0004c0)]),(52,.c 1 0x100000500c080448 0x18c400013088 0x10801a90040014c0)]),(39,.s 0 0x20892000562000400 0x4212207144010048 0x28020b0060134c0 [(19,.ds 0x839de6f5a6458ee3289a [(12,.c 1 0x20000200426081048 0x88200e0000000c8 0x20090008566001080)])]),(10,.ds 0x44855 [(52,.c 0 0x90022402002400 0x4210205004010048 0x12803a30040114c0)]),(34,.ds 0x112 [(19,.ds 0x3489e [(6,.s 0 0x890020462080000 0x4280207040000040 0xa103035200010c0 [(49,.dc 0x1f7739bd6312319833)]),(60,.c 0 0xa12202560080000 0x4092024142000008 0x1280223002081080)])])]
private def c10_16 : Cert := .ds 0x1924fd1217c07 [(43,.s 0 0x201282000001800 0x400020042a100809 0x2800804aa101015 [(59,.c 0 0x800201402001810 0x40812000c0000800 0x810810ca101011),(8,.s 0 0x810800c0000100 0x400000040a100101 0x2812034ca100801 [(12,.c 0 0x280080001900 0x4081202040000800 0x810024ca101101)]),(30,.c 0 0x80080440000814 0x408000006a000008 0x20000142a001815),(36,.dc 0x127448de)]),(2,.s 0 0x722042a100801 0x25000225004001840 0x210800014ae101045 [(30,.c 0 0x4084004040000804 0x108010904c000040 0x2500010842a001805),(44,.ds 0x59912 [(29,.dc 0x1f66fd253eced1943305805)]),(39,.ds 0x13d [(31,.c 0 0x200822000a6000004 0x4002205000101040 0x80009088101845)])]),(44,.ds 0x8c60a769653a8cd29465 [(8,.c 0 0x810204c4001100 0x4280223040000800 0x20030308a101901),(36,.dc 0x1273f8dd),(31,.c 0 0xa80222008000810 0x4080120080100058 0x2420030002e101801)]),(36,.s 0 0x100402840a100811 0x4802021024000950 0x58830080e8100101 [(65,.c 0 0x850004c0000800 0x24000001000000808 0x200800090c8100001),(3,.c 0 0x400087021042000810 0x50800204c4000008 0x10000094ae100811)]),(31,.s 0 0x421a02220024001840 0x400022c008100809 0x128000808e101051 [(8,.c 0 0x80020086001100 0x4280226000000800 0x120020a088101901),(37,.c 0 0x8000a008000810 0x25080000084000058 0x210000080ae101841)]),(20,.s 0 0x420807020400001810 0x5200226004000858 0x128520a404101040 [(8,.dc 0x6498211807),(0,.dc 0x735bc61ca617405)]),(12,.ds 0x65 [(59,.dc 0x1da654cd)])]
private def c10_17 : Cert := .s 0 0x488302200000011c 0x21084004584010050 0x2580018848411114d [(13,.s 0 0x21203223004002140 0x20086080180000514 0x5280303084100454 [(34,.ds 0x112 [(41,.c 0 0x80120400102000 0x4080021100000140 0x1200101004100544),(39,.c 0 0x82208400102000 0x24002201100000150 0x2028000b004100554)]),(39,.c 0 0x420087000080000554 0x24200203104000150 0x28020b084102405),(0,.ds 0x6 [(6,.c 0 0x404087120100000004 0x280223080000440 0x4200303100102405)])]),(45,.s 0 0x20080200484010454 0x4804204100000148 0x588018808010151d [(19,.c 1 0x500030c100181001 0x2480008458400000c 0x180010848010115d)]),(57,.s 0 0x1284020484090050 0x24082024000000518 0x21202188484110541 [(32,.ds 0x1e760912418d7274820dc06 [(8,.dc 0x1e56fd4f40cd22785611005)]),(48,.dc 0x831e56fd823489e2085611034)]),(19,.s 0 0x21080023004080050 0x488000458000011c 0x2180018948410114d [(49,.dc 0x7dde563d23458fe34c3307816),(48,.ds 0x186 [(65,.dc 0x835825993f4950629c9f06c16),(36,.c 0 0x480000010008011c 0x81001104000050 0x588118800010010d)])]),(36,.ds 0x19253123 [(32,.dc 0x1f34f92544856),(10,.c 1 0x401007189000100041 0x2080000140401054c 0x18801a800010051d)]),(10,.s 0 0x831aa000101011 0x25080004504010050 0x2180018840411154d [(50,.c 0 0x2480000000401015c 0x84022000000550 0x588002a00010140d)])]
private def c10_18 : Cert := .ds 0x2312ac55 [(38,.s 0 0x28022404a080400 0x4080020040201150 0x21200200408091551 [(48,.c 0 0x2000000400a090550 0x24081000000200150 0x128100c00a001401),(39,.c 0 0x20080000442000550 0x4080204048090000 0x200208008291551)]),(36,.s 0 0x10850a0448010001 0x4880020040202008 0x25800081008012559 [(49,.s 0 0x82000002090410 0x1002001408200001 0x508000040a002419 [(6,.dc 0x7cd8a4f927454dd3349f0d005),(39,.c 0 0x2008408092400 0x4082000002000018 0x8000900a280411)]),(44,.ds 0x16633882 [(19,.s 0 0x4880020042080108 0x20080001440200050 0x24800100408000159 [(48,.dc 0x20c6fd87334440d024)])]),(19,.s 0 0x10800a804a080001 0x20080001440200150 0x25800088408000159 [(48,.c 0 0x24800000002080158 0x20081001000200150 0x5881088008000009)]),(25,.ds 0x1f34fcca [(48,.c 0 0x801088000012548 0x4080080002200040 0x1880009002000509)]),(39,.c 0 0x885008440000508 0x24080001040200050 0x20800009008012559)]),(3,.ds 0x6493d3746707407 [(49,.dc 0x1ce63d16),(65,.c 0 0x284108048080400 0x4081202040200008 0x2020130a408201401),(34,.dc 0x1e74489e)]),(39,.ds 0x4fc07 [(50,.s 1 0x4084008008200400 0x4000202042212001 0x2008020a040010551 [(12,.s 1 0x4004008008201001 0x4880002002200410 0x80208042011451 [(8,.c 0 0x8000a040010500 0x4084000042201000 0x420800a001501)])]),(34,.ds 0x4489f [(12,.c 0 0x20802202440011150 0x4080208040210040 0x2008000840a081510)]),(12,.ds 0x67 [(27,.c 0 0x8100a048090400 0x4080000040201150 0x20802008008081551)])]),(34,.ds 0x112 [(19,.ds 0x7d9e77798e529153d0650d425 [(45,.c 0 0x20800200400080140 0x4080200002200050 0x21880180402001110)]),(12,.c 0 0x20802202440011150 0x4080220042210040 0x210801a040a001510)]),(12,.ds 0x19219c07 [(27,.s 1 0x5004180008281001 0x4003002000200550 0x10801a0040001551 [(16,.dc 0x63883)])]),(0,.ds 0x7 [(50,.c 0 0x20880020002002550 0x24204000008200150 0x128422204a010401)])]
private def c10_19 : Cert := .s 0 0x4892020062082100 0x84180148000048 0x2581618112c010101 [(48,.ds 0x60824 [(25,.s 1 0x1001081000010041 0x800009002082548 0x1880088000010509 [(44,.c 0 0x81001000092400 0x4890000000000148 0x4810101002080501),(32,.c 0 0x800008002082548 0x4081000100000140 0x1881009000010409)]),(19,.s 0 0x1000188108080011 0x4810001124000150 0x5891188028000101 [(65,.dc 0x83df36f9865953d49cdd06c05),(3,.c 0 0x10001124080010 0x4091000100000008 0x1081189008080011)]),(39,.c 0 0x20081001004012450 0x4890008020000118 0x2081000912c000541),(10,.c 0 0x21081001004012450 0x4890000020000118 0x2181018112c000541)]),(4,.s 1 0x401006189004000400 0x142c092001 0x1080188428000411 [(32,.c 0 0x880008520000410 0x4000000108082018 0x108000900c092401),(30,.s 0 0x1880001424010011 0x84188008000410 0x500018904c012409 [(19,.c 0 0x880000460080010 0x4080001004000018 0x100018904c080001)]),(3,.s 0 0x108018840c010011 0x4092000020000018 0x5012189028080401 [(50,.dc 0x7cde5648ee3548515805)])]),(39,.ds 0x4fd1227c57 [(50,.c 0 0x20084001046000440 0x4890008060000108 0x2081000902c012541),(32,.c 0 0x880008000092508 0x4080000508000040 0x2080000942e000549)]),(34,.ds 0x53112 [(19,.ds 0x20a3489d [(60,.dc 0x1f379d2745503374cd2681d)]),(10,.ds 0x55 [(16,.dc 0x33482)])]),(10,.ds 0x55 [(16,.dc 0x1f36954c3b4cf20856),(0,.ds 0x7 [(50,.dc 0x1925306f)])])]
private def c10_20 : Cert := .s 0 0x1081222046092050 0x42841a4108000018 0x421a1738216c010140 [(51,c10_14),(7,c10_15),(11,c10_16),(20,c10_17),(31,.s 0 0x420892020022082110 0x4080207004200019 0x421a122030ac210141 [(43,.ds 0x73d5a3346d [(2,.c 0 0x80080082082004 0x4000280008000000 0x902010a8201005),(12,.s 0 0x8000208a080018 0x404890000020200110 0x4008100800aa001109 [(45,.c 0 0x4890000022080110 0x80080080001018 0x4810280020201101)]),(19,.c 0 0x4890000022080110 0x80080088000018 0x4a10283028200101)]),(2,.s 0 0x21002221006092040 0x401222c020201001 0x210900090a4211045 [(44,.c 0 0x24080120026000004 0x80220088092040 0x4010301008293005),(27,.c 0 0x20092028000082004 0x25012004088010040 0x108000908c211045)]),(44,.s 1 0x4200001010a8001148 0x200202084292049 0x420280223024201111 [(25,.c 0 0x4890000000092100 0x80100082001048 0x4a10303002201101)]),(39,.ds 0x13e [(65,.dc 0x20a4f4fe378ad27c6e19405),(49,.c 0 0x82000082010050 0x4000008008092048 0x28000908e283011),(12,.c 1 0x400020c028281009 0x4080006086010008 0x800080a2201151)]),(12,.ds 0x66 [(59,.c 0 0x108022000a090010 0x4880000084000050 0x5800200008211001)])]),(2,.s 0 0x63a4142092040 0x25000200444211041 0x2108618c504001405 [(29,.ds 0xef [(48,.c 0 0x1000188000092444 0x4081084100000040 0x1081109020001405),(60,.c 0 0x1084000400000404 0x4080224140082000 0x1000221060083405),(36,.ds 0x127 [(34,.c 0 0x80020460092000 0x4080021140000040 0x4000188520000404)])]),(48,.ds 0x18257127378ce [(19,.ds 0x20c69d3340cd22bc9e [(60,.c 0 0x1081000000000004 0x408000410a080000 0x101000100a281005),(44,.c 1 0x10100e081041 0x4001001004200044 0x4080100002201005)]),(52,.s 0 0x91001004011001 0x408000400a002000 0x101018900a003405 [(6,.c 0 0x81008000002444 0x400010400a000040 0x9010d00a001405)])]),(52,.s 1 0x8410d008000404 0x1000025406083001 0x1080088404011445 [(45,.dc 0x5b55c)]),(27,.ds 0xde [(49,.c 0 0x82008000092404 0x5002000408000040 0x108000940c201445),(36,.c 0 0x4010841a8040080404 0x24080021144200040 0x2100018940c012445)]),(36,.ds 0x127 [(34,.c 0 0x20080020442092040 0x4082001144200000 0x25002188500010444)])]),(21,c10_18),(36,c10_19),(10,.ds 0x23144855 [(52,.ds 0x735a75955d4f4dd19c07 [(50,.dc 0x739a537ccf2086515805)]),(39,.s 0 0x420883202064010050 0x4080004502003011 0x120a446013549 [(50,.s 1 0x4804008028000508 0x4000202046012009 0x2080020a064010551 [(57,.c 0 0x20080008026000550 0x4204000000000158 0x284008040012401),(12,.s 0 0x20084000002001011 0x4080202044010058 0x2080020a066011541 [(27,.c 1 0x4000048001049 0x8000a004010448 0x20080008040001511)])]),(57,.ds 0x1ce6f587458f71103407c06 [(25,.c 0 0x201008400012540 0x4080004002000148 0x282008142000401)]),(27,.ds 0xdd [(8,.dc 0x6086a11c06)])]),(12,.ds 0x19219c07 [(27,.s 0 0x20002000544011151 0x4081026000000158 0x10831a2148001401 [(50,.c 1 0x1004000048001049 0x80022004010448 0x21080020040001511),(59,.c 0 0x108112040c010410 0x48800a0000000050 0x5800100148001401)])]),(0,.ds 0x7 [(50,.ds 0x192 [(13,.c 0 0x20080022026000550 0x4004000040002150 0x5280222048002401)])])]),(39,.s 0 0x81202046092050 0x4896004120000110 0x4a1320a064011141 [(65,.c 0 0x85008448002008 0x4280206140080000 0x2020020a008083009),(3,.s 0 0x83202446000010 0x4280000008090018 0x21320a068091001 [(50,.dc 0x648d6),(32,.c 0 0x201202108090010 0x4080008100000018 0x28020842e091001)]),(27,.s 0 0x4893002044010100 0x84004540001050 0x4812008408083150 [(0,.dc 0x61cf735c9a09005)]),(34,.ds 0x112 [(19,.c 0 0x81220a060080100 0x4082204142000010 0xa90008426001150)])]),(34,.ds 0x112 [(19,.s 0 0x821a0142081000 0x5280226044000048 0x21a12382524001140 [(4,.s 1 0x2184108081008 0x1800206464000008 0x1082382144001010 [(57,.c 0 0x12000564080000 0x4092004140000018 0x1280180424000010)]),(27,.c 0 0x801a6148080000 0x4892000040000148 0x2581218450c001100)]),(12,.ds 0x65 [(59,.dc 0x768cd)])]),(12,.ds 0x19219407 [(59,.c 0 0x88402000a080010 0x5081220044010050 0x100538014e091041)]),(0,.ds 0x7 [(50,.ds 0x192 [(13,.c 1 0x120420002c000001 0x84022042002000 0x21280202044000151)])])]
private def c10_21 : Cert := .s 0 0x4010120a02082004 0x15804680041000 0x4201303c80041444 [(27,.s 1 0x4904888080440 0x102a0808430c1 0x90ca00043481 [(34,.ds 0x49117 [(2,.dc 0x17c5893e4d09e0d416),(39,.dc 0x17c4f9343789e0e835),(7,.dc 0x17a589343789e0e835)]),(36,.ds 0x49016 [(31,.c 1 0x1090080400c1 0x21080882044 0x8880840085)]),(2,.ds 0x16 [(38,.c 0 0x11020200880404 0x4010004288000040 0x80880c1445)])]),(22,.s 1 0x18270004c0480 0x204905c02002004 0x204322800480444 [(12,.s 0 0x1410c802400084 0x4010222000080400 0x132a4804814c4 [(47,.c 1 0x10280800010c1 0x2482480444 0x82a000481405),(0,.c 1 0x1308080001041 0x4006882480444 0x12a000481405)]),(31,.s 1 0x1080804c00c4 0x200207082002041 0x200b0b800400085 [(41,.ds 0x14b [(38,.c 0 0x10020080480004 0x4210004000000040 0x2000000804400c5)])]),(0,.ds 0x739945b94b4fd262dc9b15c06 [(35,.dc 0x47434)]),(39,.dc 0x6516f4f92f49d1d0dc16)]),(7,.s 1 0x9280800430c0 0x204207882080440 0x21022b2000c3400 [(34,.c 1 0x20090d000080480 0x27402843000 0x2002084020c3440),(23,.ds 0xbf [(19,.c 1 0x905082001080 0x20002f000880000 0x200208282801040)])]),(23,.ds 0xbe [(44,.c 0 0x4011122200800004 0x210201280080440 0x42003014020c3405),(39,.ds 0x4fc07 [(34,.c 0 0x202402843040 0x4010a05000000040 0x42100084020c3404),(48,.c 0 0x201008200880444 0x4010805200000040 0x42100080020c3405),(31,.s 0 0x4000a06202800004 0x10a01280001041 0x401000b0008c3005 [(57,.dc 0x1f77397b4ccfe2686a0d005)])]),(0,.c 1 0x48050020c3001 0x201827080800404 0x200200282043445)]),(0,.ds 0x4fc07 [(48,.c 1 0x201109000041041 0x5002082444 0x200908a00081405),(31,.ds 0xfb [(47,.dc 0x73da55f13d4b8650cc05),(38,.dc 0x7cdcf6956c4f4fe258650d005)])]),(39,.s 1 0x180d000043000 0x204807c02080404 0x20020a200083444 [(31,.c 0 0x10808a02083000 0x4200a07a00000040 0x21020b080041044)])]
private def c10_22 : Cert := .ds 0x73856 [(31,.s 0 0x2820882482040 0x4002804800040881 0x200008080e408c1 [(29,.s 0 0x28a200c2800 0x4000904a00000081 0x20092c0800c28c1 [(22,.ds 0xb6 [(18,.dc 0x7dd655313d47cfb2503e0cc05)])]),(44,.s 0 0x200020202a80800 0x2800428c1 0x4200100000b42081 [(22,.dc 0xb725006)]),(33,.c 0 0x20202021c2040 0x4200004280800040 0x200008082bc2881),(20,.s 0 0x202004880800040 0x4000028000482840 0x200828080dc2801 [(7,.c 0 0x28208009c0000 0x4202804880000040 0x2000080805c28c0)])]),(51,.ds 0x6753d458ca2f4b52b89a1a806 [(18,.s 0 0x200128c02040001 0x4004024120a40000 0x4208108220e00041 [(49,.c 0 0xa008200c00040 0x4000000202240040 0x208008402c40001)]),(29,.s 0 0x204100d20000040 0x400002c000482840 0x20c928b00482800 [(0,.ds 0x47406 [(50,.dc 0x7ddcd679935313d438b60d805)])])]),(18,.s 1 0x4001000522340081 0x400602c900e00400 0x28622d00441 [(44,.ds 0x16644ceb [(70,.c 0 0x20200c40440 0x4200100000240000 0x200100602500441)]),(70,.c 0 0x20a00c40440 0x420002c100240000 0x200008602700441)]),(7,.s 1 0x4000928100682880 0x4006004f22300000 0x28622582840 [(23,.ds 0x7c5ce6517c52d34434bb1bc56 [(49,.c 0 0x202000000080c40 0x4000000602102040 0x200008602982c80)]),(10,.ds 0x56 [(13,.ds 0x6f [(29,.c 1 0x204900900000480 0x4828520402000 0x200128a00402440)])])]),(13,.ds 0x2f86a [(22,.s 0 0x203928800002000 0x4002800d22300001 0x200108422500441 [(50,.dc 0x1964fcca)])]),(22,.s 0 0x6924c22100000 0x4202028100280c00 0x20590c800580c40 [(0,.s 0 0x6824902480c00 0x4002800920300040 0x4200128020780c01 [(48,.c 0 0x200808820080c00 0x4001800900600040 0x20110c002580c41)])])]
private def c10_23 : Cert := .s 0 0x122a2008c2840 0x4006b04b00200040 0x690cd2a1c2801 [(52,c10_21),(30,.s 0 0x4800000460a42000 0x4905842040040 0x400490c822e80c04 [(57,.s 1 0x404004904800280400 0x4000008422242881 0x90c840042cc1 [(23,.s 0 0x40004420c2840 0x40009040400000c1 0x20090c0008c2c81 [(33,.c 0 0x242880440 0x4204104040000040 0x2041082020c2c81)]),(33,.c 0 0x204108042080440 0x4000004260200040 0x200108220242c81),(22,.s 0 0x204000c42040440 0x4000904040240081 0x20090c000482cc1 [(29,.ds 0x19659933478ea25c34 [(10,.ds 0x55 [(13,.dc 0x6f)])])])]),(33,.s 0 0x4000000062a80040 0x400c0400430c1 0x4000008220a43c85 [(59,.c 1 0x41080082010c1 0x202880c40 0x82422c1c81),(44,.c 0 0x260880c44 0x400010004a200040 0x10020a0c3c85),(27,.c 0 0x240880c44 0x4004004048200040 0x400c2080c3c85)]),(27,.ds 0x7dd935ed33498dd1983e0d017 [(18,.ds 0x7cd925951a2fcaf1583f0d805 [(59,.dc 0x19759d1f37cbe2ac950f434)]),(0,.ds 0x6 [(23,.ds 0xbf [(44,.dc 0x59923)])])]),(12,.s 0 0x800000460480c44 0x4004904842200040 0x490c802481c85 [(23,.dc 0x1f664d7b595332f89f17c57)]),(7,.ds 0x3d [(19,.dc 0x1f34f9253a8bd2d8ad27834),(10,.ds 0x57 [(50,.dc 0x77d923286d)])]),(0,.ds 0x7 [(50,.dc 0x775921bc5f),(35,.dc 0x77d1a3286f)])]),(59,.s 0 0x800a286000c0800 0x4004b00b0a300000 0xd12888a1c1840 [(10,.s 1 0x828100e40480 0x4100d0a300001 0x32820ad00441 [(48,.s 0 0x1900a0a900001 0x4000801b00201040 0x80010900a501441 [(18,.c 1 0x1001102340001 0x108908e00400 0x10920a500441)]),(36,.ds 0x124 [(32,.c 0 0x800021000040440 0x4000028100c40080 0x940ad004c1)]),(12,.ds 0x67 [(27,.c 1 0x41001082010c1 0x28c00800440 0x828300a01481)])]),(36,.s 1 0x91010806000c0 0x4009c0a300001 0x9028088540841 [(32,.c 1 0x10014081400c1 0x8029002c80040 0x8008508d00001),(23,.s 1 0x1090000c00c1 0x502140a900040 0x410840a100881 [(31,.c 0 0x210028c0880 0x4800000080040840 0x4800109008900081),(51,.dc 0x67d9259d3f458de33895)]),(19,.ds 0x9f [(0,.c 0 0x9020882480040 0x4800001800200000 0x4809108088500041)])]),(22,.s 0 0x804b20c02100800 0x4000228100241881 0xd9088825410c1 [(19,.c 1 0x1200480301041 0x81280824800c0 0x8908d00701081)]),(23,.s 1 0x480050a1c0001 0xd928100801080 0x830860a1010c1 [(31,.dc 0x17a598fc37c9f1985d0e834),(11,.dc 0xa71783a)]),(7,.ds 0x3e [(19,.c 1 0x908180301080 0x20d8a080000 0x208e08301040),(41,.dc 0x17e5310e2505c)]),(0,.ds 0x6 [(19,.c 0 0x9a20282081040 0x4000b00b08300000 0x809108888101041)])]),(57,c10_22),(51,.ds 0x67866 [(36,.s 0 0x6100d22400004 0x40020288002c2800 0xc1291004c2844 [(23,.s 0 0x40284020c2840 0x4002100100000041 0xa1291008c2801 [(27,.s 1 0x4004101108080044 0x29000842841 0x4002128100042805 [(34,.c 1 0x9008880044 0x4002101500002040 0x4002128100840804)]),(2,.c 0 0x4006120102080004 0xa029000800040 0x4008108500842805)]),(27,.ds 0x19237806 [(2,.ds 0x14c46817 [(13,.c 0 0x6020c00002004 0x400a001900200040 0xc109408000045)])]),(0,.ds 0x7 [(19,.dc 0x14a3bc9a)])]),(11,.ds 0x5d [(29,.ds 0x535334b5123a817 [(22,.ds 0xb5 [(0,.c 0 0x4b26800000804 0x4008220000400840 0xc908820401045)])]),(22,.c 0 0x4004202c02000844 0x8b0c000400040 0x400a12a000401805),(2,.dc 0x629332f817)]),(19,.ds 0x2f89a [(22,.dc 0x19f629032d89e19416),(2,.ds 0x17 [(49,.dc 0x67d8a2fc9e19c16),(38,.dc 0x4ccaf)])]),(22,.ds 0x2d865 [(18,.s 0 0x6024c22040001 0x4000222100240040 0x830a422400041 [(2,.s 0 0x8204c22000040 0x4000228000240041 0xc12c900440005 [(49,.dc 0x6293d45ccf)])]),(2,.c 0 0x4002320c02002004 0xea24100400040 0x4008108820601045)]),(2,.ds 0x17 [(49,.dc 0x628bf),(38,.dc 0x4ccaf)])]),(31,.s 0 0x4000022002ac2804 0x2904880040840 0x400290e828b00005 [(45,.ds 0x16c1943f [(18,.c 0 0x30c800400084 0x40002000a0a00040 0x4000108022f40085),(22,.dc 0x11e2dcad)]),(36,.ds 0x639664fd25478bf2dcad0fc17 [(27,.ds 0x37cbd0f407 [(2,.ds 0x16 [(49,.c 0 0x20000800c2004 0x4002001000a00040 0x4000008088a40805)])])]),(33,.s 0 0x40000210422a100041 0x282800c2840 0x400012e00abc2805 [(7,.s 0 0x4002026020a40800 0x202821c2840 0x4000108222b83080 [(27,.c 1 0x108088a010c0 0x2006280082040 0x28200ac3880)]),(12,.c 0 0x202a200080844 0x40000002a0a01040 0x10c0aa981805)]),(7,.ds 0x3f [(49,.c 0 0x200000a1c2800 0x4000000080241840 0x808ad830c0),(22,.s 0 0x220800c1040 0x4000904802300040 0x90c882543880 [(29,.c 0 0x8220204c0800 0x4000904880040040 0x400012e800483880)]),(12,.c 1 0x1000000080a8a010c0 0x926882180040 0x90c802b01880)]),(12,.ds 0x65 [(27,.c 0 0x404002802800280804 0x2828880801040 0x400012e008a01805),(22,.dc 0x5f11c2dc5e)]),(22,.dc 0x1f75f0b62b45e)]),(36,.s 0 0x4003120900042800 0x9000c408c4 0x4002108d2ad00085 [(50,.ds 0x7d592530de338bd2b4a61b806 [(10,.ds 0x57 [(7,.c 0 0x21020840440 0x400402000a340000 0x400900a5024c0)])]),(19,.s 0 0x2128902480084 0x2001d08100041 0x4000108428f00085 [(48,.c 0 0x1008000c80044 0x4000101900200040 0x400010892a580005)]),(21,.ds 0xaf [(22,.c 0 0x3108c00402084 0x4002001800200440 0x1290024404c5),(10,.c 0 0x4003020400200004 0x212180a000440 0x400010880a242485)]),(10,.ds 0x57 [(7,.ds 0x531123bcdf328bd2d43d [(20,.dc 0x1f34f52740ca715837)])])]),(7,.ds 0x3e [(19,.ds 0xbe26866 [(22,.dc 0x2d865)]),(22,.s 0 0x222422400c40 0x4006b04900200040 0x692e900443c80 [(20,.ds 0x40ca7 [(49,.dc 0x62917)])]),(10,.s 0 0x22262a900040 0x4002b04b00200440 0x290cc2a143480 [(50,.dc 0x658ef)]),(12,.ds 0x65 [(27,.c 0 0x2022608000840 0x4004904b00000040 0x4000108c08a01880)])]),(10,.s 0 0x7b26a00800040 0x4000200702343041 0x690cc2a143401 [(22,.ds 0x2d415 [(29,.s 0 0x828d20043001 0x4001a06900000040 0x132a000443445 [(50,.c 0 0x202020400444 0x4004200000000040 0x400002a000443405)])]),(2,.ds 0x15 [(29,.c 0 0xb00a20000444 0x4005204700000040 0x5928c00043405),(27,.ds 0x18a378bd [(47,.dc 0x17d4f8ba)])])]),(12,.ds 0xb619416 [(27,.ds 0xde [(2,.ds 0x1332b417 [(49,.dc 0x628bf)])])]),(2,.ds 0x16 [(13,.dc 0xbe2d86a),(22,.ds 0xb6 [(18,.dc 0x192629875994f4c91a40c97)])]),(22,.ds 0xb6 [(18,.dc 0x639865393d4b91240cea32895)])]
private def c10_24 : Cert := .s 1 0x9981800240480 0x4021042281003 0x8ba0a40011403 [(31,.s 0 0x8001a8000041091 0x4000a21200240010 0x1000b89288411081 [(35,.c 1 0x2090082c1081 0x1000001882610000 0x1000028080451091),(25,.s 0 0xa01202091003 0x5000b88200200080 0x1800189082401083 [(18,.c 0 0x1800388200400080 0x4000200280240000 0x1000189082440083)]),(1,.s 1 0x901080241090 0x1000089008690000 0x10002a8088441012 [(33,.c 0 0x800000288010002 0x40000202002d0010 0x10001a80880c1092)]),(19,.c 0 0x800a20280480000 0x4000a01200201090 0x1800189088401091)]),(34,.ds 0x1e65e93e44cb6 [(4,.dc 0x17d5a8da2689520c25),(19,.dc 0x5f4da2683e),(27,.c 0 0x1800188408050400 0x4000020040251002 0x10089a9048001482)]),(39,.ds 0x13f438f5 [(27,.ds 0xdf [(12,.s 1 0x4008008281081 0x1800a00210410 0x808a40001493 [(51,.c 0 0xc808a00081012 0x4800800a00200010 0x808008008011003)]),(4,.c 1 0x40010482d0001 0x9009000200402 0x8808a40050413)]),(22,.ds 0xb6 [(47,.c 0 0x800808002480410 0x4009800040201012 0x809008040411483),(35,.ds 0x5bd3e474f721c25 [(12,.c 0 0x200842490410 0x4009200040211080 0x809008000481491)]),(4,.c 0 0x8040080004c0410 0x4009000040241012 0x809209040411403)]),(4,.ds 0x26 [(51,.c 0 0xc8008000c1012 0x4000a01200250010 0x808209a00011003)])]),(60,.ds 0x1e65f4b6 [(35,.s 1 0x4001000802241090 0x4800000008680400 0x22084a481410 [(36,.s 0 0x80002080a040410 0x4009020040640010 0x100900184a400481 [(19,.c 1 0x1000001048280001 0x9001802600080 0x1009020040400091)]),(0,.c 0 0x800200808080410 0x5009000840600010 0x100922004a4c1401)]),(27,.ds 0x37825 [(51,.c 0 0x1808801200040010 0x40048000082c0010 0x100c021208081003)]),(4,.c 0 0x8048002004c0410 0x5009800040241010 0x1809201240401403)]),(4,.ds 0x5f56a474de2d89721c25 [(51,.s 0 0x804980008440010 0x4000a012002d0010 0xc381a08491002 [(0,.c 1 0x301008281001 0xc081a00610000 0x8900200451011)]),(12,.ds 0 [(16,.ds 0x83 [(50,.c 0 0x800200208410400 0x4004200200210010 0x4000048401413)])]),(1,.c 1 0x8012006c0410 0x5181008210000 0x4380248480412)]),(27,.ds 0x64983534f53689a25c830fc0d [(33,.ds 0x10e [(43,.c 0 0x800000240080402 0x4009000040241082 0x90802080c1481),(44,.c 0 0x800020240090402 0x4009020040241082 0x809100208041481)])]),(22,.ds 0xb6 [(47,.c 0 0x800020002490400 0x4009000040211002 0x809800040401483),(35,.ds 0x11b [(19,.c 0 0x809000800400080 0x4000220840280000 0x9221042481081)])])]
private def c10_25 : Cert := .s 0 0x200050006400c2000 0x24008904a00200400 0x208b078400c2403 [(31,.ds 0x3f89a1983f [(2,.s 0 0xa0ca000c2000 0x24000a01200201001 0x200000090804c3005 [(44,.ds 0x598de2d89a2546a [(1,.c 1 0x101208680004 0x20000001080243000 0x2002804c3006)]),(27,.dc 0x83525470ff37c6a1941603c05),(1,.dc 0x13d498ff2dc9d2546a1980e)]),(3,.s 0 0x20000800a88400000 0x4200a03a00080008 0x20020b088681081 [(18,.c 1 0x200203080240089 0x20000108088400008 0x20030ba08600001),(44,.dc 0x831652bc9a)]),(27,.ds 0x13d4a8dd [(36,.dc 0x1f748cde2546a0f40e)]),(22,.s 0 0xb06800080082 0x4000208000243003 0x2000090c880443081 [(36,.dc 0x13e4951c3fcb61a805),(57,.dc 0x73c941a80f)]),(39,.ds 0x4f52a [(36,.dc 0x839f748d1c2546a0f40c),(45,.dc 0x20e5b0951a8650f40c)])]),(3,.s 0 0x20009800e40040000 0x4200a03a00080408 0x20920b0402c1481 [(50,.s 0 0x2000c008200041080 0x24000000208400408 0x20820b008641481 [(30,.dc 0x839cf4fd0e3d0b6250651583d)]),(44,.s 0 0x201203440240001 0x24000000240440408 0x20208303200601481 [(27,.s 0 0x20000102200081081 0x24009000240240000 0x9100048041489 [(34,.c 0 0x200000004480c0400 0x4000003040240008 0x8103008281480),(36,.dc 0x125378ad1583d06c05)]),(19,.c 0 0x20009200640400008 0x4200203200280000 0x209103040481089)]),(27,.ds 0x13f494df [(37,.c 0 0x20008802a00080400 0x24000000408200008 0x8808e08041489)]),(22,.c 0 0x20200a03c00080400 0x4009800840600008 0x20920b0404c1489)]),(7,.ds 0x1543f [(12,.s 0 0x20004204e40000002 0x4000202040680402 0x2000010a600481480 [(47,.dc 0x20a7dd7b448de2d8ad27856),(27,.ds 0xdf [(37,.dc 0x831974a91e45d0c3789a1580e)])]),(27,.ds 0x4f4dd [(36,.dc 0x82997498f437c951b4560f40c),(37,.ds 0x12e [(13,.c 0 0x20000008608002402 0x24004802200200000 0x400010a808200482)])]),(22,.ds 0xb6 [(18,.c 0 0x20200203440040402 0x4004004840240000 0x20430f800400482),(39,.c 0 0x20200203440080402 0x4004a04840200002 0x20480f800482480)]),(39,.ds 0x13e [(30,.c 0 0x20204008e00000402 0x240000002402c2000 0x20080d0400c2482)])]),(12,.s 0 0x2000d904e00000400 0x24000202240280000 0x8b0e840081403 [(22,.s 0 0x120a040480406 0x4004b04840200002 0x2000490cc00481405 [(51,.ds 0x19f [(50,.dc 0x1924fd2e)])]),(27,.s 0 0x2000000a208080003 0x24008904a00200400 0xd90cc08001403 [(30,.c 0 0x20000808e00080404 0x4004904a08200000 0x410c048081407),(2,.s 0 0x20005000600281000 0x2400000c208000003 0x1908c08201407 [(51,.c 0 0x20004800e00080004 0x4008808a00201002 0xc10c008081007)])]),(2,.s 0 0xda04a40001002 0x24000a00600200001 0x20009008440081407 [(44,.dc 0x5949a)])]),(2,.ds 0x4f816 [(13,.s 1 0x4004108008600404 0x4001201400202003 0xa09a00400407 [(30,.ds 0xf7 [(36,.c 0 0x4108c40400406 0x24000001040200002 0x20000109008402405)]),(51,.s 0 0x20008008600402000 0x24000201200200003 0xcb09800400007 [(27,.dc 0x13f498df)])]),(30,.s 0 0x20004904c40040000 0x4000008048240003 0x490ca08480407 [(36,.dc 0x13d49cde)]),(27,.ds 0xdd [(36,.ds 0x16549c0f [(35,.ds 0x11a [(48,.dc 0x1f548d1d37815)])])]),(22,.ds 0xb6 [(18,.s 1 0x4001108000640404 0x4004201c00200003 0x20000309000400407 [(38,.c 0 0x20001008400040004 0x24008004000600400 0x820c000440407)])])]),(27,.ds 0x4f4dd [(36,.ds 0x16549c0f [(35,.dc 0x20d4f925470f7378971bc56)]),(37,.c 1 0x4004100408242001 0x400800a000280402 0x8808e00042403)]),(22,.ds 0xb6 [(18,.c 1 0x4201007000240001 0x400c10cc00400400 0x20830b040600403),(39,.ds 0x13e [(30,.c 0 0x20000008c00480402 0x4004804840002002 0x4200009040682401)])]),(39,.ds 0x13e [(30,.dc 0x7397d4d51a3dc9f25c6f1580e)])]
private def c10_26 : Cert := .ds 0x1e5734ca2146a [(48,.ds 0x1825753d3389f2085611005 [(3,.c 0 0x1001988a00410400 0x4000800a020c0018 0x12001880026c0411),(18,.c 0 0x100018ca02400510 0x4001000200240110 0x1201188000440403)]),(51,.s 0 0x120618ca00000111 0x400002020220011a 0x120812800205200b [(47,.c 0 0x1008820002492010 0x4000800400200118 0x120800840041010b),(34,.s 0 0x200000400212102 0x40000240020c011a 0x12081a80026c0010 [(49,.c 0 0x12000004020d2010 0x400800800024001a 0x120a00840041000a)]),(19,.c 0 0xa084a0040010a 0x4000020002280112 0x1208128202480019),(22,.ds 0xb5 [(18,.dc 0x1cd678b62b49709c1b03005)])]),(39,.s 0 0x6804a400d2010 0x4000800280600518 0x2000080c04d250b [(34,.s 0 0x2800402400190 0x40028000402d2000 0x2000080404d2592 [(3,.dc 0x1cf5f53e3d0951583d0941e),(38,.dc 0x4d844)]),(7,.s 0 0x20680c802080400 0x40028008c020000a 0x2000082c049248a [(18,.dc 0x18a468f433c94)]),(25,.ds 0xca [(49,.dc 0x6310e33cb6268972086a1581e)])]),(3,.s 0 0x69a08020c0410 0x50000200c0450018 0x1202980cc0610401 [(33,.ds 0x7958c5955d438f42b8970f826 [(10,.dc 0x15407)]),(7,.c 1 0x4000900080600488 0x4004000c422d0000 0x20a00c04d0408)]),(18,.ds 0x11225055 [(0,.c 0 0x60a48c0440510 0x4000020242240000 0x1200100282400511),(1,.c 0 0x12061a4040000402 0x40000204c2240002 0x1200100682440490)]),(0,.ds 0x15c05 [(31,.dc 0x14a430ff)]),(10,.c 1 0x404000800a02200590 0x4006184400612000 0x69a4a42400412)]
private def c10_27 : Cert := .s 0 0x90200c208211a 0x5000001000210191 0x100f1818c001008b [(34,.s 0 0x400202044001210a 0x10021a8040600084 0x500018900248059e [(18,.s 0 0x120442440094 0x10000a9048240400 0x500018800840059e [(49,.c 0 0x200040a040018 0x4008001000240412 0x100800940a40048e),(51,.dc 0x67d67378ce2dc240540e)]),(51,.ds 0x19f [(2,.c 0 0x20a040a092000 0x400a0a1000200002 0x100810940a400006),(27,.c 1 0x400010800820010a 0x4000001400292010 0x20a900008011a)]),(27,.ds 0x795655753d48d173749a11c27 [(7,.dc 0x7dd123789e1583d07c0f)])]),(18,.s 0 0xf0a08c004000a 0x5000128048640400 0x100910908840059a [(2,.ds 0xcd05c05 [(27,.c 0 0x404007020840040004 0x80210c0240402 0x5008188888000407)]),(25,.ds 0x57cca [(49,.c 0 0x100a008000400402 0x400000008204000a 0x1008009082640481),(0,.c 0 0x100c188802400500 0x40010000c0040108 0x10091890c0640401)]),(0,.c 0 0x60a1800040510 0x40090200c0640018 0x10091090c8400509)]),(2,.s 0 0xd0200c2092002 0x4002121800200002 0x500b1888c0412404 [(27,.s 0 0x2028048092003 0x500a021040200400 0x100c189808000407 [(48,.c 0 0x1000800092406 0x4000001800200002 0x5000188008080405),(31,.c 0 0x10020a0880092004 0x4002181800200000 0x5000108088010007)]),(0,.s 0 0x61a0840092004 0x500a0200c0600400 0x100c181882400405 [(48,.dc 0x609675713f470b627856),(39,.dc 0x1924f91c3dcca2d8871bc56)])]),(39,.ds 0x4f4dd2d455 [(49,.ds 0x18c [(4,.dc 0x7dd8f48cb62085603405)]),(50,.c 0 0x400800a00051a 0x4008000040612110 0x800904841248b),(35,.c 0 0x880a480510 0x40090000c0202118 0x90090c8492489)]),(10,.s 0 0x1006081800010191 0x4001020040602110 0x100102104a41248b [(44,.c 0 0x1020040412512 0x400012004a00000a 0x10100a600591)]),(27,.ds 0xdd [(49,.dc 0x1e6498ff37c820f81f03c05)]),(22,.ds 0xb5 [(35,.dc 0x47045)])]
private def c10_28 : Cert := .ds 0x6753d [(3,.s 0 0x1000a220080d0011 0x4006980800241010 0x100e380a08411009 [(34,.c 0 0x10100ab8a000490000 0x104002a00408200008 0x10081a840a441018),(39,.ds 0x13d [(33,.c 0 0xa002200050010 0x400400020a080018 0xc00800a2d1001),(25,.dc 0x4b8ca)]),(25,.dc 0x4b8ca)]),(27,.s 1 0x4004100608200114 0x4000028000293003 0x28a8e00001117 [(38,.dc 0x4cc9a25485),(18,.ds 0x4ac97 [(1,.c 0 0x61a2008040010 0x4008008000240012 0x100c188608000006)]),(37,.ds 0x12b [(13,.c 0 0x8000e00002112 0x4004882200200110 0x500810a808200003)])]),(34,.s 0 0x222a000490104 0x4002220402243010 0x898c402443114 [(60,.ds 0x1e6 [(8,.c 0 0x1008a04002402000 0x4000a220002c0000 0x10080224004c1100),(1,.c 1 0x1040008000006c0014 0x4002006402203000 0x220402483016)]),(1,.ds 0xc [(49,.dc 0x18a27885)])]),(60,.s 0 0x1006a06a00400004 0x4000a202022c2010 0x10080220024c3016 [(8,.c 1 0x4000000000243101 0x4004026802680000 0xa222004c3001),(0,.c 1 0x104002a20002243001 0x4004006000680014 0x4020a024c3015)]),(25,.ds 0xca [(16,.s 0 0x4004a02410106 0x4002202000200103 0xa30a200411005 [(47,.dc 0x5fd2e)]),(37,.s 0 0x802a020c3001 0x4000800a00200102 0x4008188002443103 [(50,.c 0 0x8002200400102 0x4004000002200102 0xc008202443001)]),(0,.c 0 0x100006a00202480104 0x10400ab84800200000 0x818ca00443105)]),(0,.s 1 0x104000a28000243001 0x4006086800690004 0x2a2004d3115 [(44,.c 0 0x202200490114 0x4008300200200000 0x8120000443115)])]
private def c10_29 : Cert := .s 0 0x6ba6840090002 0x4000220240600196 0x7984e80443194 [(59,c10_24),(65,c10_25),(57,c10_26),(36,c10_27),(51,c10_28),(3,.s 0 0x68808020c1090 0x5002988808400408 0x100132a008641490 [(30,.dc 0x57d12430f6278861943d09005),(34,.ds 0x57d1633882 [(7,.ds 0x3f [(27,.c 0 0x1002988408010400 0x40028a20000c0008 0x100012a0082c1480),(10,.c 0 0x100002a20402400408 0x104002a02000250000 0x10001aa000451488)])]),(33,.s 0 0x30222020d0410 0x4004180008050008 0x418820a281491 [(60,.c 0 0x700028a000418 0x40000222002c0010 0x100002208a0c1489),(31,.c 0 0x20a2200290090 0x40020a0082041008 0x10828a241091)]),(31,.ds 0x3f8ce20805 [(7,.ds 0x3f [(27,.c 0 0x2882888090008 0x40028a0800240000 0x1000128088041088)])]),(16,.c 0 0x3222008410400 0x4006b20802000018 0x490880a601491),(0,.ds 0x5 [(48,.dc 0x18657c24)])]),(60,.s 0 0x2820a02482194 0x4007800c80201000 0x10052026c0401195 [(38,.ds 0x531323d0dd25c0c [(19,.dc 0x79d6c4d4cd),(10,.dc 0x5b1151583f)]),(18,.s 0 0x7222c42040000 0x4000020240640194 0x1003202288400594 [(0,.ds 0x6 [(48,.dc 0x79d87438cd2d8561182605805)]),(1,.c 0 0x3222048040402 0x40040004c2240010 0x100420068a400496)]),(27,.ds 0xdd [(30,.s 0 0x401004000040081082 0x4000800a40200416 0x1000800e08003495 [(8,.c 0 0x608082500 0x4004800a00200100 0x1004800848081401)]),(37,.s 0 0x1000802a00081091 0x4000800a00200512 0x1004000488001583 [(13,.ds 0x6d [(50,.c 0 0x208002512 0x4004002200200110 0x5000002008200483)])]),(1,.ds 0x17e1540c [(49,.c 0 0x2000480003012 0x4000000008280402 0x1000000688083494)]),(10,.dc 0x18237c651583d)]),(1,.ds 0x17e5b14c3d0b51540c [(49,.dc 0x1e66290d33c9d1bc6609415)]),(10,.ds 0x56 [(7,.c 0 0x1006220e42400400 0x4002a22040200000 0x5000002200603480)])]),(27,.ds 0xde [(49,.c 0 0x2000200080416 0x4000000488210002 0x86880d3495),(47,.ds 0x17f4f806 [(8,.dc 0x1825f14d45cff3d49e15805),(10,.dc 0x18215805)]),(0,.ds 0x13d15c05 [(48,.dc 0x18227c44),(31,.dc 0x14d430ff)]),(39,.s 0 0x4000e00200196 0x40010040c0052102 0x10082c82d2494 [(37,.c 0 0x2288090512 0x4004000e00200110 0x4008c88043482),(12,.ds 0x67 [(16,.c 0 0x5004cc0011000 0x4000008048210402 0x1008688001596)])]),(10,.ds 0x56 [(50,.c 0 0x22040053082 0x4004020048200002 0x4000208043594)])]),(39,.ds 0x13f [(33,.s 0 0x4002002242092000 0x4004280010514 0x400200a0c0201595 [(48,.c 0 0x1000200092516 0x4000004002200102 0xc2020c1415),(18,.c 0 0x2006240000516 0x40040000c2200002 0x4008282040595),(1,.c 0 0x60060c2001012 0x4000000240212082 0x4008282093494)]),(4,.ds 0x6089f15c25 [(0,.c 0 0x6a06800080410 0x40018000c0610010 0x120a0c04d3401)]),(0,.ds 0x6313d3fcce15c05 [(48,.dc 0x18227c44)]),(10,.ds 0x18233456 [(50,.dc 0x6492e2100e)]),(25,.ds 0xcd [(48,.dc 0x18227c44)])]),(25,.ds 0xcd [(48,.dc 0x18227c5611005),(0,.ds 0x15c05 [(31,.dc 0x430ff)]),(10,.ds 0x56 [(50,.dc 0x6492e2100e)])]),(10,.ds 0x18215805 [(50,.dc 0x197438b61183d09816)]),(0,.ds 0x5 [(48,.dc 0x18227c44),(31,.dc 0x14d430ff)])]
private def c10_30 : Cert := .s 0 0x20008020c02841812 0x1204aa4108050811 0x5a0a200828811103 [(44,.s 0 0x24800022422040814 0x8021200452810 0x4a08102208412005 [(8,.s 0 0x22602843101 0x4200201200090900 0x2083014024d3801 [(27,.c 0 0x8023200881100 0x4000100208000100 0x8101408853801)]),(45,.s 0 0x208002004220d2800 0x4008200000811802 0x8100002cc3016 [(0,.ds 0x6 [(19,.dc 0x20e778ee3289a)])]),(19,.s 0 0x2000002262a080001 0x24008001200801002 0x810142ac01017 [(57,.dc 0x1cf67966454ed328b609005),(59,.dc 0x778dd32824)]),(12,.s 0 0x122200410814 0x124800000620010801 0x120808100420c01017 [(25,.dc 0x2217699f59d2e448cd2f805),(27,.c 0 0x20800022600010814 0x24008020000801012 0x8100608811807)]),(23,.ds 0xbe [(59,.dc 0x768cd)]),(1,.ds 0xe [(59,.dc 0x768cd),(2,.dc 0x7d4de33815)])]),(37,.s 0 0x24000002a00890112 0x20004800702042911 0x5008088c02843803 [(29,.ds 0x470ee [(1,.c 0 0x6204d2810 0x4004882100040812 0x500800a200493002),(22,.ds 0xb5 [(12,.c 0 0x100808a100490810 0x4004800900000810 0x100c888c20401001)])]),(27,.ds 0xdf [(18,.dc 0x1e756c95)]),(22,.ds 0xb5 [(12,.ds 0x67 [(11,.c 0 0x2100c008c02400110 0x24000882000000910 0x500800a000401803)])])]),(13,.s 1 0x104006880920800104 0x204aa1102002003 0x24200201a00800017 [(27,.ds 0x4fcdf [(34,.ds 0x53513 [(36,.c 0 0x210020a8408002000 0x2400a0a1100800002 0x1008009008800116)]),(36,.c 0 0x20006020900002114 0x2400a001000800102 0x100c089908800017)]),(34,.ds 0x7c5e66794d4f9132fcb6 [(2,.c 0 0x2000a881522800002 0x4002aa0100002000 0x1008229000c02006)]),(22,.s 0 0x120006820902002114 0x124202201000000103 0x120ca89900400017 [(29,.ds 0x16c3bc0c [(57,.c 0 0x1008028800402010 0x4004880920000010 0x5208008020400003)])]),(39,.s 0 0x24002000a20800114 0x204a01300000113 0x4208209800802007 [(25,.ds 0xca [(49,.dc 0x1f37399f6353e1a805)])])]),(36,.ds 0x126 [(35,.s 0 0x120800020822040110 0x40000280004c0814 0x121808009020490904 [(27,.c 1 0x25000001008090001 0x4800008800000104 0x21800029000050915),(0,.ds 0x6 [(8,.dc 0x14e25844)])]),(19,.s 0 0x12000202042a080101 0x125002088100400104 0x100808942ac00007 [(59,.dc 0x778df32824),(4,.c 0 0x2080520480010 0x400a081100800002 0x1008009008c80013)]),(2,.s 0 0xe081000850802 0x400000052a050801 0x100800942ac00007 [(65,.c 0 0x20004000500440804 0x4008001000840800 0xc009108c00007),(41,.c 0 0x1004020400450804 0x4008021100840802 0x101008001028c10007)]),(39,.ds 0x13f [(16,.s 0 0x4802000520010110 0x110a000013 0x480a00802ac00103 [(50,.c 0 0x400000a410110 0x4008001000800112 0x100808009028c10003)]),(22,.dc 0x7dddf63d3e494ea2d84703405)]),(22,.c 0 0x21008020422450810 0x48060a0100040910 0x580a001000410103)]),(33,.ds 0x14a4f90c [(18,.s 1 0x4806084120040100 0x202040ac10a000003 0x4a02008228000113 [(2,.s 0 0xe0a8000840002 0x400002412a040001 0x100800822a800007 [(65,.c 0 0x20004004200040004 0x24008000300800000 0x8008008840007)]),(23,.ds 0x834bb [(25,.c 1 0x4006004102040001 0x500808c100800000 0x1008088202040101)])]),(2,.s 0 0x2000a0a0022801002 0x250020ac108000001 0x1008008208891807 [(50,.c 1 0x100004008028001003 0x24004020002800004 0x4000008200811807)]),(19,.dc 0x8309a)]),(2,.ds 0x4f91d3a815 [(49,.s 0 0x200040a040001 0x4008008000841002 0x800840ac91807 [(60,.ds 0x1e6 [(25,.dc 0x63115328b62689505805)])]),(19,.ds 0x7996c2f4b727c0c [(0,.c 1 0x124000204128001001 0x400002c102c80004 0x20000888820c01005)]),(22,.s 0 0x21008008420450800 0x4000024002051803 0x100c8a8902401007 [(45,.c 0 0x4284800050806 0x5008208100400002 0x21008008422451805)])]),(19,.ds 0x8309a [(39,.s 0 0x20a02a00928080010 0x4000804902001013 0x20820800ac81003 [(8,.c 0 0x8808802c80000 0x4000804d00001100 0x208208408c01101),(34,.c 0 0x20802804522400010 0x4200a00108080010 0xa0a20c008c81002)]),(34,.ds 0x117 [(45,.c 0 0x1008280002480002 0x24800204520000102 0x21808080420c01110),(22,.c 1 0x500a884100001000 0x24000024522480010 0x10080a0000481112)]),(22,.s 0 0x200820902081013 0x124802804920000110 0x121a0a080020401103 [(45,.c 1 0x4000204102081003 0x24800004120400110 0x80802401113)])]),(39,.ds 0x13e [(35,.c 0 0x20800008822400110 0x4008000800041010 0xa08208008451901),(22,.ds 0x7dddf7399d63cea2d48511c06 [(45,.s 0 0x24800200020010902 0x4204502051801 0x4008008402441103 [(4,.c 0 0x804204520410810 0x4008200000050800 0xc00c100441013)])])]),(22,.s 1 0x10100e884120410100 0x20204884502001003 0x1208020000451813 [(35,.c 0 0x20800020022440910 0x4008020800041810 0x1a08200800411101),(45,.ds 0x16f [(12,.c 0 0x21808080020400102 0x4004004502001112 0x100c280402411811)])])]
private def c10_31 : Cert := .s 0 0x24810020822000110 0x200000220800d0814 0x481000a0281d2905 [(7,.s 0 0x100022088a410800 0x124810220020000800 0x1218100080a8453080 [(19,.s 0 0x104810222020080000 0x10000020088a100000 0x581000182a101080 [(65,.ds 0x20c4fd1e2dca6 [(45,.dc 0x83df34f4ff2d466)]),(39,.c 1 0x1000002010aa101000 0xa080480080 0x9822501080),(22,.c 1 0x1000002010a2101000 0x1000022080480080 0x1000001822501080)]),(20,.c 0 0x4800222800100800 0x21000221080410800 0x25000008880553080),(37,.ds 0x221831a44bc5f [(29,.dc 0x1e73b8b72105c)]),(36,.dc 0x221831f748c5d)]),(45,.ds 0x5b0b72548419427 [(65,.dc 0x20f7ccff2d89e17816),(60,.ds 0x1e5 [(13,.c 0 0x882402114 0x5000200800000000 0x10102000a0500115),(18,.dc 0x7cde76956f3f8ed2d89409016)])]),(36,.s 0 0x21000021802110011 0x8880480814 0x5810009020590905 [(13,.c 0 0x21000020882400014 0x24010021020000110 0x50100080a8502105),(18,.c 0 0x800020882440114 0x424010021020040010 0x4218100090a8500105),(27,.ds 0xdf [(2,.c 0 0x21010020080090004 0x24010001800000000 0x5000008888010805)])]),(12,.ds 0x1e52dc65 [(27,.s 1 0x1000008088001001 0x4000002880090004 0x5000028800001815 [(8,.c 0 0x22800081100 0x5000000080010100 0x1000008888011801)])]),(60,.ds 0x1e52dc94 [(13,.c 0 0x1000022802402014 0x4010000880000110 0x5010002028500105)]),(22,.dc 0x2dc95)]
private def c10_32 : Cert := .s 0 0x200100802020d2910 0x24010002280800102 0x400000a02a9c2813 [(47,.s 0 0x420010808022001110 0x800088492810 0x40401000a028c93902 [(7,.ds 0x1e63a83e [(20,.s 0 0x802000901002 0x25000800080410000 0x21000008080513882 [(19,.dc 0x2f49a)]),(52,.c 0 0x1000008a492000 0x4010802000800002 0x500000a088c11082)]),(20,.c 0 0x20000000080492910 0x4000802000800812 0x2500000a080d01103),(60,.ds 0x1e72686a [(11,.c 0 0x10000000a8c00110 0x4000802000000910 0x500000208a401803),(0,.c 0 0x100000008a482110 0x4000802000800110 0x50100020a8c01001)]),(0,.ds 0x8c406 [(8,.c 0 0x802080c90000 0x4000808000001100 0x808ac03901)])]),(60,.s 0 0x100022008c2910 0x4010000222101101 0x10000000aa5c3811 [(7,.ds 0x3e [(19,.dc 0x8910d3fcde338bf2989a0f40e),(1,.ds 0xf [(29,.dc 0x79d2f434fe3a86d1985d0f40c)])]),(1,.ds 0xf [(29,.dc 0x79d2f438ea2d8951b4650940c)])]),(7,.ds 0x165574ea328b52183d [(27,.c 0 0x20010002288800002 0x240100002000d2800 0x1880880d3882),(20,.ds 0x20a2985c [(12,.dc 0x831665713e4a90d268821985d)]),(12,.dc 0x2d865)]),(44,.s 0 0x40000020008d2812 0x4200100000a0041910 0x42401010202a901103 [(22,.ds 0x2dc65 [(29,.dc 0x3a89f21c6f)]),(33,.ds 0x10c [(18,.dc 0x231829a43a89711027)])]),(22,.c 0 0x20000082000490902 0x4000000082042112 0x1000a0a25c3811),(12,.c 0 0x24000082200810112 0x28a080910 0x401000a02a981803)]
private def c10_33 : Cert := .s 0 0x200002a8200c10884 0x4812a05220010900 0x48120080a2c43194 [(35,c10_31),(37,c10_32),(44,.s 0 0x1208002202a2090900 0x4000200200153801 0x1208001000a0543195 [(52,.s 1 0x100088c00094 0x21082083003 0x201202c11097 [(18,.ds 0x10e2ec95 [(45,.dc 0x16f32cbe)])]),(27,.s 1 0x4000100088801002 0x4000000200092194 0x20280841996 [(0,.ds 0x12719c2505807 [(8,.c 0 0x21200890900 0x4000000080043100 0x1012880d3801),(33,.dc 0x14f43497)]),(36,.ds 0x127 [(2,.dc 0x580f)])]),(1,.ds 0x1271a80f [(18,.c 0 0x420800221222100002 0x4000220080040002 0x101282540094)]),(36,.ds 0x1272506a [(23,.ds 0xbf [(0,.c 0 0x40000200008d2814 0x20800021080040910 0x24800100082900105),(20,.c 0 0x40001200001d2800 0x20800021080040900 0x24800100080900194)])]),(23,.ds 0x33cba [(19,.c 0 0x220202880094 0x124800200280000100 0x120800100080901195)])]),(27,.s 0 0x4208120200000d2910 0x4000024080841812 0x421812088088801103 [(47,.ds 0x17c [(7,.c 1 0x4000800080801082 0x5000008008092000 0x1000028088801802),(2,.s 0 0x1010000088092800 0x10828000001803 0x5000028088801007 [(65,.c 0 0x24000800000800004 0x800088082800 0x4000008008883807)]),(11,.dc 0x8c5f7799df5ecfe2e86611c0d),(41,.dc 0x52885)]),(7,.s 1 0xd0080c2080 0x200020a5080801002 0x8288893802 [(60,.ds 0x7d1e649cfe26c6b [(49,.c 0 0x20000080c2800 0x4000000080841802 0x1000001288883082)])]),(36,.ds 0x126 [(49,.ds 0x7d98c48cbe25c6d1742705c0e [(60,.ds 0x6a [(11,.dc 0x1f7628fe17c260580c)])]),(59,.dc 0x1da27886),(2,.ds 0x17 [(1,.dc 0x8de0f69d273f8de0540e)])]),(2,.s 0 0x20012020080883002 0x2501208c008000001 0x1000088088851807 [(33,.ds 0x10c [(49,.ds 0x6289d [(13,.dc 0x7946f)])])]),(33,.ds 0x10e [(49,.dc 0x6289e2186e)])]),(19,.s 0 0x1000aa8202081081 0x124812a04220000100 0x1218120880a0c01195 [(36,.ds 0x8920c6918c49ccf29c44 [(59,.c 0 0x800020082480002 0x4000001000800092 0x1800089080d00091),(1,.c 0 0x20000021002180012 0x240120200a0000010 0x5012089022500086)]),(20,.ds 0xa6 [(7,.ds 0x8858c43cb70fc0d [(65,.dc 0x4f50c3fcb50f40e),(59,.c 1 0x1000888080101080 0x280c80000 0x10002a8200581002)]),(1,.c 1 0x5000204080480004 0x40020ac000101002 0x1000808280501016)]),(1,.s 0 0x4812220020080002 0x1000aa4200400086 0x258120002a2401094 [(39,.c 1 0x400020c000480084 0x40020040a2001002 0x808282401096)])]),(60,.ds 0x798ba [(1,.s 0 0x4812220020000802 0xa25082043012 0x5010000282443894 [(20,.dc 0x7dd323f8a72586e1985c0980f)]),(20,.ds 0x1e53f8be2946a09805 [(7,.s 0 0x802224000143800 0x4000220080c00800 0x1000001280d43080 [(47,.dc 0x7dde677d7c528fb2e8b51b45d)]),(18,.c 0 0x802220200c00104 0x4002224080040010 0x1800001280540115)]),(0,.s 1 0x501002805020001101 0x825082c02014 0x1000200280c01815 [(18,.c 0 0x4008120002a0c00114 0x5010205200000100 0x1000221082c40015)])]),(20,.s 0 0x200022a8200053881 0xa05280410914 0x4000008080543197 [(59,.c 1 0x809000141083 0xa1080c00010 0x208280d11813),(23,.ds 0xbf [(8,.dc 0x1f65753d2e8971bc6711805)])]),(1,.ds 0x530821780c [(33,.c 0 0x200020a0082043012 0x50481000c020000002 0x5008100082a2053894)]),(0,.s 0 0x24812220222010900 0xa84280c10814 0x48120080a0c43115 [(36,.dc 0x15c48c5d)])]
private def c10_34 : Cert := .s 0 0x4000202e42810802 0x120816a84320010800 0x12481200a060843082 [(44,.s 0 0x20800220460052882 0x4000220240480402 0x10020a5d2c80 [(52,.s 0 0x10222200892402 0x4010000602041000 0x322402c41482 [(27,.ds 0x37c65 [(18,.dc 0x5994f4bd12378bf2540f)])]),(37,.s 0 0x20000102208490400 0x24000000622101000 0x10042a543c80 [(23,.dc 0x165338ba278972106f1945e),(1,.ds 0xc [(65,.s 1 0x4000100400143080 0x4000002008480c00 0x408543c02 [(33,.c 0 0x20000002208080402 0x24000100200101000 0x100008143c82)]),(33,.ds 0x10d [(18,.dc 0x1674b8ea37cca2500e)])])]),(23,.s 0 0x2080000040a1d2800 0x4000220040850800 0x32004a983080 [(10,.ds 0x3d057 [(33,.c 0 0x20800020240810400 0x400010004a110000 0x2080010020a143480)]),(33,.dc 0x5990c2f49f25c6f)]),(12,.dc 0x10e37c65)]),(41,.ds 0x885e55311e45d0f268942086a [(27,.s 1 0x1004804508040080 0x4024900882402 0x1000000e08810c02 [(12,.c 1 0x4824108880402 0x1000804d00001080 0x1000020200811c82)]),(22,.ds 0x2d4a6 [(10,.ds 0x44857 [(52,.c 1 0x1004804000400480 0x4824400053000 0x1000020800441402),(12,.dc 0x7ddda5391f3a8b629c841580f)]),(12,.dc 0x1f77994a47116214661740c)]),(20,.s 1 0x4004804d00141080 0x4000024100882402 0x4000e00911c02 [(60,.s 0 0x4800020c00142002 0x48243000c0c00 0x5000000a00181c82 [(23,.s 1 0x1004004500101080 0x4024300882800 0x1010008006001c3800 [(10,.c 0 0x1800020600042400 0x4004824100140000 0x5000000200901480)])])]),(10,.ds 0x44857 [(52,.c 1 0x4824000840482 0x1004004400013000 0x1000020a00801402)])]),(19,.s 0 0x20802a82d60800002 0x400288490a180000 0x100020a04ad80082 [(52,.s 0 0x10000e0a480000 0x4010886200800002 0x500000a008c81082 [(45,.c 0 0x10200402080002 0x500028c000400002 0x1010088c00c01080)]),(33,.c 0 0x2080200022a180000 0x4000086340800002 0x500000a04a981082),(12,.ds 0x65 [(22,.dc 0x16f4bd033dcce29866)])]),(27,.s 0 0x20802000e08010800 0x4004886340810802 0x400000ac48843082 [(52,.ds 0x6911220856 [(60,.dc 0x7991a)]),(60,.ds 0x1e6 [(35,.dc 0x7cde7474f42506a17856),(10,.ds 0x56 [(34,.dc 0x63112)])]),(10,.ds 0x56 [(34,.c 1 0x886108800402 0x2000088c500053080 0x200a040843482)])]),(20,.ds 0x8860a7698a4bd1e2fcb729857 [(60,.ds 0x1e7 [(23,.s 0 0x1000a02600901000 0x104802a04300000400 0x101802000400143c80 [(50,.c 0 0x1800202200040c00 0x4004000000142800 0x5000200200903480)]),(34,.c 0 0x100802a06000040402 0x105000800500141000 0x1000200400503c82)]),(34,.c 0 0x20802a82400800402 0x400288c100141000 0x20a000d53c82)]),(60,.s 0 0x4200c42042882 0x4812a04160000002 0x5812002020442c80 [(33,.s 0 0x4010006242802802 0x100816000320000c00 0x105802002060801482 [(18,.dc 0x7dda74cd0d3d0ea25056)]),(23,.s 0 0x4812202040800000 0x6a04542042800 0x5810000402043880 [(10,.c 0 0x1000202442042400 0x4816804140040000 0x5812202000801480)]),(12,.dc 0x12e2d8651583d)]),(22,.s 0 0x20812200422410800 0x4004a86140010802 0x481200a040443082 [(35,.c 0 0x202842410c00 0x124810200060010000 0x12081000a020443c80),(10,.ds 0x56 [(52,.c 1 0x488c000400480 0x4886402053000 0x208402443402)])]),(10,.ds 0x57 [(52,.dc 0x1f764856)])]
private def c10_35 : Cert := .s 0 0x1220640492c06 0x24012224160001003 0x20016980a20581c05 [(18,.s 0 0x200172a4a40800002 0x24010000702140001 0x1001328442d40407 [(29,.c 1 0x52a4140040003 0x100418c520400404 0x1000328a40400407)]),(60,.s 0 0x4002220842882002 0x16a24560101001 0x5010000e20d01407 [(48,.ds 0x6918233c5c [(19,.c 0 0x1000800a02480004 0x4001804b00800002 0x1011000020d01007)]),(11,.dc 0x18a468f633c5c)]),(25,.ds 0xcd [(43,.dc 0x1f756d152e86d19405),(23,.s 1 0x400690c100080404 0x4001004502803001 0x208602093c05 [(30,.c 0 0x8600092c04 0x4004804240800000 0x4000108042881c05)]),(39,.ds 0x13e [(33,.dc 0x1a46498a43c871bc6503405)])]),(39,.ds 0x13e [(33,.c 0 0x20013000200092c04 0x24016004140800002 0x4000008260981c07),(23,.c 1 0x4006804500103001 0x400100c100880c04 0x208440193c05)]),(23,.s 1 0x4006904300080c04 0x4001024500903001 0x200640193c05 [(43,.c 0 0x1200240880c04 0x4010280040000000 0x4010000600183c05)])]
private def c10_36 : Cert := .s 0 0x100813888d20012001 0x6884b00480c10 0x10481000a260c80c13 [(44,.s 0 0x8000006004d2c10 0x4001202040850802 0x1302240c81413 [(52,.dc 0x1a4599154309a25482),(29,.ds 0xea [(13,.dc 0x6096c5992a4550f3d0ed1bc0c)])]),(18,.s 0 0x400802000e20040011 0x500008cb00400410 0x100128a440c40403 [(50,.c 0 0x1004000200440410 0x4000202040840012 0x181020a260c00403),(52,.s 1 0x1284400040001 0x100008e000c00400 0x1000008e00440411 [(1,.c 0 0x11000600440010 0x500008c000040010 0x101028a200400402)])]),(45,.ds 0x5b15b47503 [(60,.ds 0x1e676866 [(52,.c 0 0x14204800800402 0x4010000000482010 0x1000200400c83413),(29,.dc 0x7cd92468ed2d86f1945603005)]),(12,.dc 0x1da21066)]),(60,.s 0 0x1002a00c82812 0x4816804920000002 0x5812000620483811 [(30,.dc 0x769123d4bf1a856),(10,.ds 0x56 [(13,.dc 0x799a56352f448ed2fc6a0900f)])]),(12,.ds 0x88466 [(59,.ds 0x1f65ed5b4fd0c40c6509005 [(23,.c 1 0x4880140081001 0x1888500810400 0x8240801c11)])])]
private def c10_37 : Cert := .s 0 0x20104104b09c00000 0x20200053200000229 0x20c10f109440221 [(1,.s 0 0x20000042200048004 0x20004105309600020 0xc11e109440006 [(57,.s 0 0x20200040000248020 0x44004301440000 0x248058200608022 [(44,.c 0 0x200140000048000 0x8010001240022 0x20248110201400002)]),(54,.c 1 0x4149008240024 0x8017001208022 0x8058101040006)]),(54,.s 0 0x20200003000a48020 0x44104101040004 0x24811b000a0802c [(35,.ds 0x1434fd1d12c1b [(42,.ds 0x54cc52bc4e [(27,.c 0 0x20000040008040008 0x8001800040200 0x4804280820000c)]),(27,.c 0 0x20000000808048000 0x8019000040228 0x4801a80820800c)]),(42,.s 0 0x20040100100040004 0x200040001a40208 0x248145100a00004 [(37,.c 0 0x20008040000840000 0x20040002000200208 0x48102109240000),(27,.c 1 0x101108200204 0x8045000a00008 0x810410004000c)]),(9,.s 0 0x2004000a000a08004 0x20000115109000200 0x4810c109240004 [(57,.dc 0x7359f5993d4d90630cbd2b497)]),(27,.c 1 0x411810820002c 0x8007100a08020 0x801d00004000c)]),(2,.s 0 0x20008004a00048000 0x20004101309400220 0xc158109e40004 [(56,.c 0 0x20100104308408000 0x20008011201200020 0x815c109448004),(0,.c 0 0x20004040a00c08004 0x20008019200240000 0xc14c109440005)]),(21,.ds 0xab [(3,.ds 0x6481e [(44,.c 1 0x113008240021 0x8051001608008 0x20008002201440029),(15,.dc 0x1c7679974a92347cdf1e805)]),(15,.dc 0x71c7a)]),(15,.dc 0x71c7a)]
private def c10_38 : Cert := .ds 0x838fe3d0c52d856 [(34,.s 0 0x20000104449440400 0x2801814034000a 0x811d0095006aa [(37,.ds 0x12d [(7,.dc 0x595434b90537cc52f8b51f80e),(23,.c 0 0x20008008400140008 0x20110109040220 0x810a108908428),(15,.c 0 0x20000100508408002 0x2001200120020a 0x2810a108748000)]),(57,.s 1 0x81040016404a0 0x2000001840030022a 0x811c14150060a [(23,.c 0 0x20200000440848400 0x28018041140208 0x20810c1009084a8),(15,.c 0 0x2000801844014000a 0x220000040248200 0x20811c10170808a)]),(2,.ds 0x48d062f47d1544b0ac15 [(53,.dc 0x1ad4ccc52fcb52987e),(21,.dc 0x59d454f53731cb72b47e15c0e)]),(23,.ds 0xc32f47e [(9,.dc 0x1061544b)]),(15,.c 0 0x2000000844814020a 0x20115140248000 0x810c10950828a)]),(51,c10_37),(7,.s 1 0x24104889048480 0x12405a08190000a 0x15c94810840a [(22,.ds 0x20b705624b9042d895 [(35,.ds 0x839a94911b3f8ac2487b [(37,.c 0 0x20000002880408400 0x20050800300008 0x20000058080540488)]),(36,.s 0 0x20104001040040400 0x2004014034800a 0x2000014900050848a [(31,.dc 0x20a71cfb2b8a61f81b)]),(21,.s 1 0x158000640480 0x560c020800a 0x200001080c040040a [(50,.dc 0x64d2f1fc1e)])]),(33,.ds 0x43504 [(21,.s 1 0x1400c0240080 0x4600920840a 0x200000002c904040a [(50,.c 0 0x2000000804804040a 0x204002041048000 0x20000a20820848a),(39,.c 0 0x20300002208008402 0x200000042c1040008 0x2000080c8248482)]),(30,.c 1 0x410c00900048a 0x20004044201808000 0x2000000824804040a),(57,.dc 0x835c16a56754d343f87b0780e)]),(36,.ds 0x490ac [(50,.c 0 0x2000000004804840a 0x44008041140000 0x40009008b0848a),(31,.dc 0x59d2646cdf2b8a60700d),(24,.ds 0xc6 [(15,.dc 0x5892646d04310ae29895)])]),(21,.ds 0x2bc0d [(3,.ds 0x7381c [(50,.dc 0x1935113e4bc7f)]),(57,.ds 0x1ce [(38,.dc 0x73dc7551444ccfe318ac1ec0f)])]),(57,.ds 0x1ce [(38,.dc 0x71dae54d343f87b)])]),(33,.s 0 0x46040348020 0x3240081c9040203 0x20300048208308623 [(3,.ds 0x709672e81e [(21,.c 0 0x20304100208008400 0x20000048281200008 0x20014a048248421),(5,.dc 0x4f82f)]),(44,.s 0 0x20000042240848021 0x20120000289100202 0x300102048140627 [(21,.c 0 0x20200102200008404 0x200000402c0240020 0x3001000c9048607)]),(23,.c 0 0x20220040280808404 0x20004006341040020 0x22000a0c8140625),(2,.c 0 0x240041c1048004 0x20000040240240420 0x20124008389100607)]),(54,.s 1 0x2410018910020a 0x2005e181a08004 0x58048b4020e [(35,.s 0 0x20200000848048400 0x59040340220 0x24005880830840c [(31,.s 0 0x20000000808148000 0x200003081040228 0x24000b808308224 [(40,.dc 0x1ce51d2d29c2e)]),(37,.c 0 0x20000040800148020 0x20040012001200208 0x6004a008340420),(53,.c 0 0x20040008040140008 0x220051048048020 0x24004880910802c),(24,.dc 0x1cf6d93e474c52987f1541e)]),(36,.ds 0x6bd534f92441cff31cbb2b02c [(10,.ds 0x57 [(32,.c 0 0x20000048000940000 0x2000000100900062a 0x4004810914040e)])]),(57,.ds 0x73d464f82f [(10,.s 0 0x20044144100000000 0x20000010041140228 0x24010c140940422 [(21,.c 0 0x20044004040040000 0x5004124022a 0x2024011800100060a)])]),(10,.ds 0xc61582c [(9,.dc 0x1664f934368c42eca712816),(20,.dc 0x1342eca70580f)]),(5,.ds 0x2e [(3,.c 0 0x20000002040a40020 0x240101c9040008 0x6410a188b00020),(1,.c 0 0x20000104048140020 0x240181c1040002 0x4011e008300026)])]),(5,.ds 0x829ce6b947374bf0ac16 [(37,.s 0 0x104102909840000 0x1800034002a 0x2000411898950040a [(53,.c 0 0x20000002000c40020 0x20110801040000 0x10a808d0002a)]),(20,.s 0 0x20204100900040000 0x20005081440424 0x22411898150040e [(56,.dc 0x7141f),(23,.c 0 0x20000104000140020 0x224001181840000 0x20011d00090042c)]),(22,.s 0 0x20300008040040002 0x20115940240020 0x30010c98040042e [(50,.dc 0x73d951581e)]),(3,.c 1 0x80024118189000408 0x324001981a00020 0x200019040240428)]),(37,.ds 0x4a8a7 [(42,.ds 0x153 [(53,.dc 0x829ae4b91f374c62fca506c05),(3,.dc 0x1c259d1f41cc72b4a506c05)]),(3,.ds 0x1b [(53,.dc 0x20f6b93d4b91a374c329405),(21,.c 0 0x20104100808408400 0x20000002081040008 0x11a008648401)])]),(20,.ds 0xa7 [(3,.ds 0x1cd30c1b [(53,.c 0 0x20000100801c08000 0x20220051000000008 0x220109001540001),(36,.c 0 0x20100001800840400 0x4040181448008 0x20000149000508409)]),(57,.ds 0x734c3 [(38,.dc 0x1554c8bd)]),(2,.c 0 0x20000048000c40004 0x24104981048400 0x10015d800d08607)]),(2,.ds 0x15 [(38,.c 0 0x4c040c48004 0x200200100c0240400 0x20100048089c00607)]),(3,.ds 0x1b [(53,.dc 0x83dcd6b9534f527468dd31805),(21,.s 0 0x104100848448400 0x200000010c1040009 0x20000159008608401 [(57,.dc 0x20e7356555d433f8af1fc05)]),(36,.c 0 0x100100848c48400 0x40481c1040008 0x20000149008408409)])]
private def c10_39 : Cert := .s 0 0x128032281c00500 0x400041d4b08008100 0x281049c9548421 [(34,.ds 0x454d33342f [(21,.s 0 0x4000001040b008100 0x1008199000600520 0x10081aa44b440400 [(38,.c 0 0x4020002404a048020 0x30441240100 0x41208008409408520),(57,.c 0 0x10081a8442440000 0x40200020040248020 0x41208198001408500)]),(30,.s 0 0x10446c08120 0x41220199008000500 0x1200188048c48420 [(24,.c 0 0x441848100 0x40020005040040020 0x41220188401000500),(38,.c 1 0x40020018000800500 0x4002000440e408020 0x1c048c48420)]),(39,.s 0 0x440f400500 0x40220003100008120 0x4020800f009548420 [(23,.ds 0xbf [(66,.dc 0x21341857)])]),(60,.ds 0x1e66ad2630cb7 [(57,.c 1 0x28004101400520 0x4502948020 0x28030403540400)]),(57,.ds 0x1cf [(38,.c 1 0x8010001c00500 0x14407108020 0x8024000d48420)]),(36,.ds 0x123 [(43,.c 0 0x402948100 0x8081000000120 0x2808040b540400)])]),(26,.ds 0x13e3ecd2 [(36,.ds 0x4f5263582f [(53,.c 0 0x68840448100 0x60021044040000 0x4014800c500121),(30,.c 0 0x104100848448400 0x49040040120 0x4014800c408501),(54,.c 0 0x160808148020 0x44028180040100 0x4810980c100520),(22,.ds 0xb7 [(35,.dc 0x55d4f4fd23468fe34cb61e82d)])]),(41,.ds 0x73d975393234c7a [(51,.ds 0x1c66d99d6491a2dc7f0bc06 [(57,.ds 0 [(22,.dc 0x1c267966535362d805)])]),(54,.c 0 0x40124004140000 0x224020988040020 0x240104808108520),(56,.c 0 0x100020200140120 0x200000384000100 0x200104188548420)]),(54,.s 0 0x144848148020 0x2240021c4040400 0x24010e80c100520 [(51,.c 0 0x801e000048100 0x40050004000120 0x24c10890c040000),(40,.c 0 0x40014004100100 0x240121c0040120 0x240106848148420)]),(56,.ds 0x1ce7199d2dc2f [(10,.c 1 0x80000104308400520 0x5e104100020 0x58240540500)]),(57,.ds 0x1cf [(38,.dc 0x55d3f4c8fe34c7a)])]),(39,.s 0 0x100002240940121 0x4005b0b200100 0x2c00c94b540421 [(31,.s 0 0x300003a02a08120 0x4289400100 0x20000f009f48021 [(54,.dc 0x855b74fd32374c32507d11c2d),(66,.c 0 0x4a8b400100 0x40200003200a00100 0x20000b089f40001)]),(54,.ds 0x2136d5ab2b47a [(51,.ds 0x6782b [(57,.s 0 0x44004802200100 0x40200000101008120 0x40248008000248020 [(23,.dc 0x859ce6dd934ccbd2507e11c2e)])]),(10,.ds 0x6d8f42b8941142b [(57,.ds 0x1cd64932468ca2f447 [(32,.dc 0x21240cce)])]),(57,.c 0 0x20400c802a40000 0x60000101040100 0x40240008040b08120)]),(66,.ds 0x848bd [(57,.ds 0x2137359f4c91a328b72b457 [(32,.c 0 0x40008000201400500 0x200008300800100 0x208008003d40401)])]),(57,.c 0 0x12c008a02400500 0x200004301a08100 0x228008040f48421),(15,.c 0 0x104002a40c08100 0x28009200340100 0x800e14bd48001)]),(54,.s 0 0x10441a4842140000 0x20031140240500 0x412401d1008108520 [(31,.s 0 0x24883040100 0x40200033000248020 0x41240182081108120 [(27,.s 0 0x40194800808100 0x33000240120 0x10401a6088040000 [(66,.c 0 0x40040022000040100 0x31080a40000 0x40104888800100)]),(23,.c 0 0x40200033000808120 0x14083040100 0x41240181082148020)]),(37,.s 0 0x40008012000148100 0x415090b200120 0x104c18090b140000 [(53,.dc 0x6ad562e82e),(10,.c 1 0x10090b240420 0x400040c2100b00020 0x400041d080b100500),(23,.dc 0x84cba)]),(51,.s 1 0x40195100200100 0x4020405180a208020 0x402401e4108048020 [(24,.c 1 0x8104901200120 0x402040c1100a08020 0x208125801848000),(23,.c 1 0x402001c0108008120 0x4000c0d5002800000 0x208131108848020)]),(24,.ds 0xc3 [(21,.dc 0x85dcf65d5748cc51e8551142b),(23,.c 1 0x220001101808500 0x400241c4101100020 0x200125040948420)]),(23,.ds 0xbd [(66,.dc 0x85dcf51533494df338ba15445),(27,.c 0 0x10401e0040848000 0x24024148040020 0x1064191008000500)])]),(36,.s 0 0x11081a0840940000 0x400240601c9440020 0x102c181189508500 [(21,.ds 0x328ab [(66,.c 0 0x40008000081400500 0x10180a200100 0x81208cb440401),(0,.c 0 0x100c0a08c0440400 0x61040248100 0x100814008b408501)]),(25,.ds 0xca [(23,.dc 0x15248cf533c951e85611005),(0,.c 0 0x100c0008c2440400 0x40020041040048100 0x10081c0180408501)]),(0,.ds 0x6 [(51,.dc 0x1525352347cb62547a11005)])]),(21,.s 0 0x413000a2048040001 0x4174843240000 0x1204184a0b408501 [(31,.s 0 0x200096a00208120 0x1000110289400100 0x120012200a648021 [(66,.c 1 0x80000122008240001 0x4883600000 0x32281440101),(56,.c 0 0x300032202208120 0x14281040100 0x1200182088648020)]),(5,.c 0 0x104032a42040100 0x81200090208200120 0x812081a6049440400),(51,.ds 0x19f [(50,.c 1 0x402000a240001 0x8002001608000 0x8030203440101),(25,.c 0 0x1008184a00408100 0x40300052200200100 0x41308182002440001)])]),(25,.ds 0xcf [(15,.s 0 0x100012a42c08100 0x1204194300000101 0x12081020c0c48001 [(53,.dc 0x1ab57d32)]),(60,.s 0 0x4016a42040121 0x220050300800100 0x12080420c0c40421 [(56,.dc 0x70933)]),(57,.s 1 0x1d0040040021 0xc0d4882c00400 0x80002c0c40521 [(32,.c 0 0x108010202c00500 0x40200050300000100 0x40208040000c40421)])]),(60,.ds 0x1e6 [(53,.c 0 0x26a40c08100 0x20050201140120 0x1200062048d40021),(24,.ds 0x1cf4ccc3 [(42,.dc 0x7399f4d52e469053dcc529c97)]),(57,.ds 0x1cf [(38,.dc 0x55d33)])]),(57,.ds 0x1cf [(38,.dc 0x21755d33)])]
private def c10_40 : Cert := .s 0 0x40a488b04041a 0x40010061004448070 0x1005808b4086ab [(56,.s 0 0x110021202048030 0x12000f2004040014 0x121000328d40842c [(6,.s 1 0x10408b0404c0 0x10006a080400044 0x1015c20b400404 [(36,.c 0 0x10002008b040400 0x10041000048040 0x1014808b408484),(15,.c 0 0x31001e208008000 0x10030282040040 0x30012800b440084)]),(39,.ds 0x71d3d4c8fb34cc3 [(7,.c 0 0x1000420e408400 0x310003281000008 0x30000f008448480)]),(38,.c 0 0x11007020a408020 0x1210014285000400 0x120004008c4484b4),(7,.s 1 0x100089448488 0x12000e3085000008 0x121011320c408400 [(25,.c 0 0x1110190202400400 0x210053280008008 0x1200183000448480)]),(44,.ds 0x5941b [(31,.c 0 0x310132208008020 0x10011206040010 0x20010008b44803c)])]),(34,.s 0 0x12001a840e040400 0x40000021000c402f4 0x1210198009c00494 [(3,.ds 0x50d2530c7d0bc1b [(66,.s 1 0x80200113009800408 0x10018403400008 0x21002b000c40410 [(7,.c 1 0x119008440480 0x33403800008 0x1010840b400408)]),(37,.dc 0x6912f2d8951fc3d0b425)]),(37,.ds 0x12f2d87f0900f [(7,.c 0 0x1001200b808402 0x40010090404040040 0x100010840b440482)]),(38,.ds 0x13737cbe2d87f15c3e09016 [(60,.s 0 0x10024002448030 0x30009040612 0x1210000409408426 [(7,.c 0 0x210030008808402 0x10014403040000 0x120000040a448482),(23,.dc 0x374c32fc17)]),(57,.dc 0x1a751d3f4d4b51f8560f40e),(1,.c 0 0x4001000040e408020 0x1003c001000402 0x400000380084484b6)]),(1,.dc 0x1e759d5f4fc7e0900e),(15,.ds 0x7d [(24,.dc 0x21e69d1731cba1e83d09415),(40,.dc 0x1cf691442d8951fc3d09415)])]),(44,.ds 0x1654a8d22e84b [(2,.s 0 0x10070202848001 0x40010011288000262 0x12008b440407 [(26,.ds 0x1573487d [(54,.c 0 0x13000c008402 0x50031000000222 0x50140088048404)]),(54,.dc 0x1b531c57)]),(40,.ds 0x73da4510df258570b42606c0f [(66,.s 1 0x80200110080800488 0x4000001200a00000b 0x20000008a840413 [(22,.c 0 0x40210002080000402 0x10110000400098 0x200100082440493)]),(54,.c 1 0x820406d8 0x20010200c808268 0x20011008a008432),(22,.c 0 0x10110006408400 0x100100800400f8 0x2001020004486b3)]),(57,.ds 0x1cd [(7,.c 1 0x400001000870004ca 0x40050040204c08040 0x5002028344040a),(54,.c 1 0x4000010008300066a 0x40200040004808260 0x20002008704041a),(33,.ds 0x10f [(42,.c 1 0x4000304020b 0x200140004800408 0x200100203000653)])]),(54,.c 1 0x4000010008b0006ea 0x40000043004808260 0x2308f04041a),(33,.ds 0x10f [(42,.c 1 0x8000014000b00028b 0x42204800448 0x20b040653)])]),(54,.ds 0x1e56d415 [(9,.s 1 0x2000d3008808600 0xd4887000004 0x200023085848414 [(39,.c 0 0x680b848010 0x50009000040210 0x25000c88f000404),(60,.ds 0x1e7 [(24,.c 0 0x1000027800048410 0x50020001040210 0x1250043080800404)])]),(40,.s 1 0x400000000848400d4 0x4000400480e00844a 0x1001008880841e [(5,.dc 0x1ce4b8ff3582c),(37,.c 0 0x1001088a80840a 0x41054012004000040 0x104000208e0404da),(57,.c 1 0x2000008808484ca 0x40004004086000058 0x214014802808412)]),(37,.s 1 0x404008b04048a 0x410040c2084808040 0x4100008080f00045a [(5,.ds 0x4fcfe34c2c [(50,.c 0 0x104000a004840000 0x14000000040020 0x105000800b00042a)]),(39,.dc 0x851974f8ff350cf31c34)]),(7,.s 1 0x402000810048484c0 0x400040cc80e00004a 0x20006900880840a [(60,.c 1 0x404408b040488 0x1204041880808000 0x120002500b00040a),(31,.dc 0x5753e490ff33cc71ec0e),(24,.c 0 0x402040e1000848402 0x50028000040048 0x25000d801808482)]),(57,.ds 0x7395d4f8fb354ca30cbe0d41b [(66,.dc 0x2124fd35478cd)]),(23,.ds 0x574ba [(50,.c 1 0x1004009000000464 0x100b808068 0x100002800b04041c),(38,.dc 0x6dd524fd363f47a1542b)])]),(33,.s 0 0x40a408b040412 0x4120002200404025c 0x4121000228f008426 [(42,.c 0 0x10040200840094 0x1210006204000448 0x120000200f0406d7),(7,.s 1 0x4000408008f0400c0 0x400000ae00400844a 0x1402828b00040a [(23,.c 1 0xa80800404c8 0x400608b808048 0x140ac20b000400)]),(39,.s 0 0x1400420a00024a 0x210002285808404 0x20000a00884864f [(5,.c 0 0x1000228f80040a 0x214004200000020 0x20400808b04040e),(66,.c 0 0x40010002280800414 0x10004203040008 0x20000808a840417),(4,.c 0 0x4006004840410 0x10000281048018 0x21000a20c808603)]),(0,.ds 0x3ec06 [(10,.ds 0x2124d857 [(23,.c 0 0x14004202800414 0x41210080209000048 0x412000a2008840455)]),(23,.c 0 0x14002280808014 0x41210084209000048 0x412040a008a040055)]),(23,.ds 0x2132fc1e [(60,.dc 0x798ca30c1b)])]),(60,.s 0 0x14064802448030 0x31081040299 0x12100530004086a5 [(1,.s 0 0x402408b040412 0x10071000448030 0x121004208b408426 [(7,.c 1 0x4044089440480 0x204063082008002 0x210017009408402)]),(27,.s 1 0x100405008800060c 0x570008080a9 0x10000250800404b5 [(35,.ds 0x11b [(37,.c 0 0x1000002888000410 0x10050800008218 0x10100400880484a1)])]),(23,.ds 0xbf [(9,.dc 0x79d434bcfd2f44b),(0,.dc 0x4945705c05)])]),(23,.ds 0xbd12c15 [(37,.s 0 0x20008482b1 0x4000008008b040458 0x1005808b0006a9 [(50,.c 0 0x200b808458 0x14018000000050 0x1001800b0404a9)]),(57,.ds 0x1cd [(40,.dc 0x85dcf69144328be2542d0981b),(7,.c 1 0xa80800404c8 0x4044083808048 0x140ac003000400),(0,.dc 0x5553f1f407)]),(0,.c 0 0x400040f8000840414 0x10021080048058 0x1001d00b808405)]),(37,.ds 0x56d2a [(50,.ds 0x64cd2 [(6,.dc 0x1a4649444bcca31cb62547e)]),(35,.dc 0x212478fb3481b)]),(57,.ds 0x1cd [(40,.ds 0x518ca [(7,.dc 0x1ce691443fc951f81f),(31,.c 0 0x10004802448030 0x40200000084040058 0x40210010004408223)]),(7,.c 1 0x2808504048a 0x14044887408000 0x100e800040844a)]),(2,.ds 0x15 [(9,.c 0 0x1001480b008200 0x100b9004400400 0xe808b440604),(0,.c 0 0x400000e8000448404 0x402488f040040 0x1409d80b400405)])]
private def c10_41 : Cert := .ds 0x145 [(31,.ds 0x799c559cfe2f4b60900d [(7,.s 0 0x90000080a148002 0x10080a40040 0x110011080af00082 [(66,.c 1 0x11000a340080 0x40000010080e00000 0x10088ad00002),(54,.dc 0x79db759d452f4ad)]),(35,.c 0 0x40800000808408270 0x10882240010 0x4104000008a540261),(21,.s 0 0x900010000048203 0x40100002240030 0x114011008a400253 [(66,.dc 0x212779433f8cd2d82403405)])]),(7,.s 1 0x12400050a340080 0x41020000940e08040 0x4110401044a500042 [(44,.s 0 0x940000442148000 0x20010048240442 0x14010040a5004c2 [(23,.dc 0x2136dd6651517378bd29c56),(66,.c 1 0x40000100008440480 0x40000010402300000 0x110048700402)]),(10,.ds 0x57 [(66,.ds 0x213478bf [(30,.c 0 0xc4a040402 0x40840000040440000 0x84001000ae00482)]),(30,.dc 0x64d133d8df32cbe)])]),(1,.s 0 0x1808100040408402 0x2401044a300002 0x100c10040a540430 [(32,.c 0 0x840000402148010 0x41000000108440030 0x4104801040a500402),(66,.ds 0x217448cd [(54,.c 0 0x40800000048140000 0x40110042240010 0x4004810000a100412)]),(54,.c 1 0x2410000a200430 0x808000040348020 0x28010042140412)]),(23,.ds 0x1e7338bd [(53,.c 0 0x800000040848030 0x1060010400040050 0x104010044a900061),(4,.c 0 0x808010400840410 0x40004100108048210 0x1048110148908401)]),(4,.s 0 0x940000400148011 0x1028010040640010 0x114c100d48500001 [(66,.c 0 0x40000100908400410 0x8010940340010 0x848100448540401),(9,.dc 0x7951c410b52b8971544b),(10,.dc 0x1123d857)]),(21,.s 0 0x1144100c42040001 0x40000010048640260 0x41840100008408661 [(51,.s 1 0x144110402200001 0x40800010008608260 0x4014000040a440261 [(35,.dc 0x47492)])]),(22,.s 0 0x104100d02040021 0x1028010040140240 0x1808100140508461 [(66,.c 0 0x808100900400400 0x40000010940000000 0x40008100442540401)]),(60,.ds 0x79cce [(56,.dc 0x71903)])]
private def c10_42 : Cert := .s 0 0x8041e0948048000 0x40140021442140261 0x16c180d8b500401 [(26,.s 0 0x944020e00440010 0x28031084040610 0x84804828c500402 [(0,.s 0 0x8240601c0448010 0x8031244040400 0x2c119388500411 [(35,.dc 0x5354548d1c3dcde29c9715824)]),(5,.ds 0x3d02e [(32,.c 0 0x10002840c140000 0x840020300440020 0x948019208500402),(54,.c 0 0x12084c140020 0x8640280c0040000 0x848119808100422),(44,.c 0 0x900031440140002 0x1200cc040020 0x128111208500422)]),(7,.s 0 0x800160448448400 0x1240381c0140002 0x10011920c508482 [(35,.c 1 0x2000108c440480 0x59804108000 0x200780c8500400),(54,.ds 0x1b759c0e [(40,.c 1 0x24010180040480 0x2410018c108000 0x110048108402)])]),(32,.s 0 0x808071000048410 0x100028108140212 0x14801960c100602 [(22,.dc 0x51d3e49cb6)]),(30,.s 0 0x4804c040002 0x124011c40040210 0x904048e08408412 [(54,.c 0 0x840040044048010 0x24111800040210 0x4410884c000402),(44,.dc 0x769c65955243cf6374d71e824)]),(44,.s 0 0x840060604040010 0x120031080140212 0x14011160c508602 [(51,.c 0 0x900060008048212 0x40031604040010 0x14810060c400202)]),(15,.ds 0x7d [(39,.ds 0x13e [(33,.dc 0x1da7159e64d3d3ecd61e84d)])])]),(40,c10_41),(23,.s 0 0x8000612000482b0 0x10241a0189140011 0x10081892089006a1 [(66,.ds 0x216448cf [(30,.ds 0x84ddd6d5153d0c72e85709805 [(39,.ds 0 [(34,.dc 0x45c55)])]),(7,.ds 0xa615c3d [(54,.c 1 0x4000000108b040480 0x40000129000900000 0x10818b100400)]),(54,.dc 0x2136d96648d073fcce31ca6)]),(34,.ds 0x112 [(6,.ds 0xf41fc560f436 [(25,.dc 0x875af5992341ccf1f833)]),(25,.c 0 0x800000440848400 0x20001142040220 0x81028188102808480),(30,.dc 0x4fd253d0de1f85612c3d0b425),(15,.c 0 0x18001a8408140010 0x20020101048210 0x1008189108908080)]),(6,.ds 0xf433c560f436 [(54,.ds 0x1b7 [(27,.dc 0x13f494de)])]),(25,.ds 0xf43383f [(5,.c 0 0x840000240840000 0x240011c2040020 0x186c188382000400),(54,.c 1 0x102c188180000680 0x24041182808000 0x1008189042040400)]),(30,.c 0 0x10001c8048848400 0x240012410402b0 0x18401892080004b1),(54,.ds 0x1b7 [(27,.c 1 0x10081890000006a0 0x24041188808020 0x102c1a8188040410)])]),(1,.s 0 0x840060640248010 0x102c1a81c1440080 0x104818860a700092 [(66,.ds 0x84d23 [(31,.dc 0x3f4c529824),(32,.s 0 0x800020509400002 0x40040021202000012 0x4800830b540010 [(7,.dc 0x4f917414c52d4a7250560f40e),(10,.c 0 0x40000021002140012 0x840020701040010 0x84000960a500402)]),(24,.c 0 0x808020441040402 0x40040128040140000 0x48109201300492),(10,.ds 0x55 [(20,.dc 0x29824)])]),(5,.ds 0x4991215c2e [(54,.c 0 0x18401a8040140000 0x2402114b240020 0x106c18818b100402)]),(10,.s 0 0x800061442140002 0x44020341240010 0x104018920a700412 [(7,.ds 0x3f [(54,.c 0 0x80006004b040402 0x10441a8140140000 0x104010900b300482)])]),(36,.ds 0x125 [(27,.ds 0x674df [(7,.dc 0x1b7448de2b47e0f40e)])])]),(33,.s 0 0x1800168048148001 0x401240a0043040240 0x112410820b3002b1 [(31,.ds 0x578fb [(66,.dc 0x2174f50f338c309005)]),(32,.s 0 0x800020101048091 0x4010006000a140230 0x110800030b1006c1 [(39,.c 0 0x40800000201008450 0x80083000400f0 0x90800800b140681)]),(51,.ds 0x678df [(0,.c 0 0x1808060200048050 0x400040a8000240010 0x100810820b200041)]),(10,.ds 0x56 [(0,.s 0 0x800020240040450 0x400040e8040340000 0x14820b300451 [(60,.c 0 0x406000b040410 0x800020200240010 0x180000024b100401)]),(20,.c 0 0x40904020001040410 0x60200140270 0x818001882011006c0)])]),(39,.ds 0x4f4c6 [(31,.ds 0xfe2d8ad0f424 [(35,.ds 0x47c05 [(54,.dc 0x1b64f91d3fcdf31cae29825)])]),(7,.s 1 0x400000090003400c0 0x40124001c0b400440 0x20008149700400 [(15,.dc 0x1ac4fd26410c41f835)]),(4,.ds 0x24 [(21,.ds 0x718af [(30,.dc 0x1c76d59747cb62b45609c05)]),(30,.dc 0x458f7)]),(21,.dc 0x1c6338af)]),(7,.ds 0x3743e [(50,.dc 0x79993494de30cb62b4560f436),(60,.dc 0x795ab318ab),(21,.s 1 0x100101c03200080 0x400000c1088600440 0x100020ccb440440 [(15,.c 0 0x900020c4b048000 0x401a00c0440040 0x140181c0b600080)])]),(60,.s 0 0x904060c0b048010 0x20021100340231 0x110c001ccb500221 [(54,.s 0 0x828060080048410 0x402190b040230 0x106c0009cb100400 [(21,.dc 0x1b6674fd3d0ae15426)]),(10,.c 0 0x1800060408440410 0x4021903240030 0x110400094b500601)]),(4,.ds 0x24 [(30,.ds 0xf7 [(34,.c 0 0x800000440248010 0x40020001041040200 0x40000181408600410),(21,.c 0 0x400041c0808048410 0x840001000640010 0x940100849408601)]),(21,.ds 0xaf [(56,.dc 0x878ab)])]),(21,.ds 0xaf [(56,.dc 0x1c659d5f338c62ac35),(25,.ds 0xce [(43,.dc 0x574fe)])])]
private def c10_43 : Cert := .ds 0x6790e [(66,.ds 0x2124a8c52d81e [(23,.s 0 0x212610b040011 0x4004000160004001c 0x4811c70b80000d [(57,.ds 0x7394c4c8cf [(24,.ds 0x2124f93340cc3 [(49,.c 1 0x42000401000009 0x8008001840008 0x48008600040011)])])]),(25,.s 0 0x40200002c02040004 0x42105100640000 0x4024a11e10040000e [(33,.ds 0x43407 [(1,.c 1 0x2102100240004 0x800c102200002 0x800a200040006),(39,.dc 0x67d8c4c90f40c9507c05)]),(0,.dc 0x1432d407)]),(29,.s 0 0x40040022420040011 0x200125900040014 0x248118d2000000f [(33,.ds 0x438c3 [(0,.c 0 0x40200022020040014 0x8024301040018 0x4020810a20000000d)]),(22,.ds 0x213539464f935448ea2d40e [(37,.c 0 0x8108d20400010 0x4000001090000001a 0x811a00044000b)]),(24,.ds 0xc3 [(36,.c 0 0x40100d20000014 0x4000800190100000a 0x4812800104001f)])]),(2,.s 0 0xa03c800040002 0x40000121109440000 0x48118709600006 [(0,.dc 0x1452d807)]),(34,.dc 0x4f9172d40e),(54,.dc 0x84dcd6dd8a51932374c62bc0e)]),(34,.s 0 0x21a4526440010 0x200023000a48274 0x20a196101e0800e [(27,.ds 0x4f4de [(49,.c 0 0x200000804825a 0x8019000a40030 0x100801840c80024e),(60,.c 0 0x2600804821a 0x8031100a40030 0x100801140880020e)]),(39,.dc 0x4f4c6),(60,.s 0 0x200023422a48030 0x3410104021a 0x1208013001e0822a [(49,.s 0 0x2000402448030 0x1200001000040214 0x120a01000140802e [(23,.dc 0x494c32f41b),(21,.ds 0xab [(9,.dc 0x1e67359e63d4331cad1f415)])]),(2,.c 1 0x1000a48224 0x5523400220 0x34101e08006)])]),(5,.s 0 0x1061a6900840000 0x40001226240020 0x4e194b2700000a [(22,.s 0 0x300022026040004 0x803900024002a 0x30e19e10040000e [(35,.dc 0x1e54b51e),(60,.ds 0x1e6 [(56,.ds 0x1c2 [(29,.c 0 0x8030020040008 0x300025100040020 0x130801300040000c)])])]),(27,.ds 0x79d3d37817 [(49,.ds 0x7198a [(23,.dc 0x2f41e)])]),(39,.ds 0x4f4c6 [(2,.s 0 0x8008022840002 0x6005901040020 0x4e00cb05a00006 [(56,.dc 0x7158c4cd2743d03348c52bc96)]),(57,.dc 0x735c56799262932469032f41e)]),(57,.ds 0x739c66498a5694c4c91a40cbe [(44,.dc 0x708ba),(60,.ds 0x1e6 [(23,.c 0 0x46024102040000 0x200030001840028 0x124a000300800020),(56,.c 1 0x200004101240028 0x102024023000008 0x202010320200020)])]),(60,.ds 0x79c17 [(29,.c 0 0x10c03080104000a 0x25320040020 0x104801322100000e),(25,.ds 0xce [(49,.c 0 0x10a01000080000a 0x2001002240020 0x104801020204000e)])]),(2,.ds 0x16 [(49,.dc 0x1c6628be),(38,.dc 0x4ccae)])]),(37,.s 0 0x140042020848011 0x411090b040218 0x114c18290f000041 [(1,.s 0 0x2009048012 0x40050226240010 0x104818822f400002 [(32,.ds 0x15640cc3 [(40,.dc 0x6d59f51d2d3a8d23287e)]),(50,.ds 0x193338af [(40,.dc 0x6d59e65d464b4ea37cd333cab)])]),(22,.s 0 0x104002806240011 0x40020048258 0x10081ca024608001 [(32,.s 0 0x126048010 0x100052000040219 0x1108002100408241 [(39,.dc 0x4f433)]),(40,.ds 0x143 [(6,.c 0 0x8100020408040 0x104010802200040 0x10c102802440001)])]),(39,.ds 0x7093d4a90c3b8d630cae25434 [(15,.ds 0 [(56,.c 0 0x8008226040050 0x100002301200050 0x10800a009048008)])]),(33,.ds 0x10d [(43,.c 0 0x8082000848010 0x220240218 0x10808022b200001),(21,.c 0 0x8002200048058 0x10404000b240210 0x110c10020b000249)]),(21,.ds 0xae [(56,.c 0 0x1008182000048010 0x50000240058 0x110818000b000048)])]),(25,.s 0 0x146194b02400000 0x200050200a0824c 0x24a1cc100e48004 [(1,.s 0 0x206085102008002 0x10420d0300600004 0x1248009200448006 [(44,.dc 0x59d0c)]),(0,.s 0 0xe084b02400048 0x20d9900240004 0x120814820044004d [(23,.ds 0x146498be0cc1b [(33,.c 0 0x1202148000808004 0xe084300000048 0x120810820204004d),(15,.ds 0x1e773d8a57d35414cd2507a [(50,.dc 0x1ce67d45494ca1f816)])]),(15,.s 0 0xa000200448048 0x4115902240000 0x120c18cb02400049 [(2,.c 0 0x6184b00408044 0x1008019200200040 0x100c188102440005)])]),(36,.s 0 0x106001902a08000 0x104218010040024c 0x1048189000e48004 [(42,.dc 0x1e66798f555072f4ad25015)]),(60,.c 0 0x110c000a02440000 0x42014100040208 0x124a044300e08004)]),(22,.ds 0xb5 [(35,.c 0 0x200068800048014 0x1008030000440258 0x1208049024600045),(3,.ds 0x4981b [(21,.c 0 0x100a1a8000448010 0x104070000040018 0x130c189000600001)]),(2,.ds 0x15 [(49,.dc 0x62955),(38,.c 0 0x40024248004 0x1008004000440040 0x1108038004600247)])]),(24,.ds 0xc5 [(43,.c 0 0x40000220a48014 0x8080001040208 0x348081200200017),(3,.ds 0x1e [(54,.ds 0x79db7 [(57,.c 1 0x46128001200008 0x8040021848008 0x48028900240010)]),(60,.ds 0x1e7 [(56,.c 0 0x202020120248010 0x100060001040018 0x1308001301200000)])]),(2,.ds 0x15 [(49,.ds 0x18a5553d498c32f4ad [(54,.dc 0x6d5572fc4b)]),(38,.c 0 0x40040220a48004 0x1008004001040040 0x1148028200200247),(54,.c 1 0x4101901040204 0x40069020a08200 0x44128901200046)]),(54,.s 1 0x4610c101200000 0x200045121808242 0x240029000240252 [(35,.c 0 0x1008021800048050 0x200060001040210 0x1248049020200040)])]),(54,.ds 0x1b5 [(35,.c 0 0x200060828048010 0x1008031004040258 0x124800980c200044),(50,.c 1 0x4400100c200054 0x801902480804a 0x4803800024001e),(3,.dc 0x795cd6dd8f5193d41cdd34c1e),(2,.ds 0x15 [(49,.c 0 0x2000008048242 0x8051004a40000 0x104800900c800246),(38,.c 1 0x4000002c200244 0x7c000808242 0x40078004a40006)])]),(3,.ds 0x4981b [(21,.c 0 0x100e1a8800040010 0x71200248018 0x1308109208208001)]),(2,.ds 0x15 [(49,.dc 0x18a554bd),(38,.dc 0x1454ccad)])]
private def c10_44 : Cert := .s 0 0x60a4c6a140000 0x412200221c5040040 0x4120001362e3000c0 [(42,.s 0 0x10004204894000a 0x20001266240400 0x144b2f10048a [(49,.s 1 0x10600012006400c0 0x2004100e30000a 0x104204020850004a [(23,.c 1 0x100b0404c8 0x1040041200900040 0x104200020b100408),(24,.dc 0x79db76a55343cc6158370780e),(10,.ds 0x56 [(54,.dc 0x739b1)])]),(22,.ds 0x79dcf4bd2740cea348ca2d437 [(35,.ds 0x468d7 [(29,.dc 0x795ce6bd52478560cc1b)]),(56,.c 0 0x1300003046040400 0x40060340048 0x1200147124700480)]),(6,.s 1 0x400012203400c0 0x14580b800440 0x40104b6b300400 [(37,.c 1 0x2010090b040480 0x20042120b00000 0x140a2b300440)]),(54,.ds 0x799b65492e3a8df358c707c0f [(20,.c 1 0x220103105800480 0x2004490110000a 0x20004300494040a),(57,.c 1 0x144803040488 0x220040124a00008 0x220104943200402)]),(57,.s 0 0x1200040064840400 0x120000942340002 0x1300104807100482 [(3,.ds 0x11d43c1f [(56,.dc 0x1c254d053bcca2bc1b)]),(33,.ds 0x1e5719674dd0d354c715c0e [(20,.c 1 0x1000104301000480 0x44105940000 0x1000040200140402)])]),(60,.s 0 0x10004086a940002 0x20006141240400 0x1100007a0b100482 [(3,.ds 0x1f [(37,.c 1 0x2004000b040488 0x100042220b00008 0x20000b2b300400)])])]),(44,.s 1 0x60111622300080 0x2001308ca0044a 0x400206ea14044a [(22,.ds 0x12e44cf63accb2d87e [(20,.c 1 0x1010844004c8 0x3404148040 0x3048054040a)]),(24,.c 1 0x1010810004ca 0x40003620b08040 0x400206e134040a),(15,.ds 0x7b [(26,.ds 0xd6 [(20,.dc 0x6dda95192645d0f3f0d70700e)])])]),(56,.ds 0x1c657d2a1e857 [(29,.s 0 0x37260048400 0x3000280c0040048 0x300019321400480 [(43,.dc 0x574c3),(60,.dc 0x79dc2529434d4ff30c7e)]),(39,.ds 0x13e [(25,.ds 0x1ce33c1f [(6,.s 0 0x1000003c2400040 0x2007200208440 0x200e1c0448480 [(57,.c 0 0x300008042040400 0x20041c0448040 0x20200c300608480)]),(22,.dc 0x123414ff2d4ab)]),(22,.c 1 0x10844404c8 0x200f004308040 0x81c0700408),(3,.c 0 0x302002148008400 0x20081c1140008 0x20000920c348480)]),(22,.s 0 0x102022042048000 0x1200011084240440 0x12020861c44084c0 [(20,.c 0 0x1202026084048400 0x100031000140048 0x1300091184500480),(3,.c 1 0x1086240488 0x102023144608000 0x20901c2408408)]),(3,.ds 0x1b [(32,.c 0 0x300022108008400 0x10103140008 0x120000120e148480)])]),(23,.ds 0x4f5272f41e [(33,.s 0 0x41002022240148040 0x40a41cb040408 0x4100000828b9004c8 [(53,.dc 0x1e773dab57d32338c30dc1e),(57,.s 1 0x40843001400c8 0x4084183808400 0x20202c3100448 [(39,.c 0 0x206004142808400 0x400020003c1100048 0x402000082009484c0)])]),(10,.ds 0x57 [(66,.s 1 0x1500b040488 0x40033400900000 0x4200454b100408 [(39,.ds 0x13f [(34,.c 0 0x40202003140800400 0x200454b100008 0x20000b40a940480)])]),(54,.ds 0x1b6 [(27,.dc 0x6dd9356d3f4a92515836)])]),(15,.ds 0x64c7a [(43,.dc 0x1b657d2a494df),(54,.ds 0x1b6 [(27,.dc 0x4f92a494df)])]),(54,.ds 0x1b6 [(27,.dc 0x859e66dd935793f4a9250d81f)])]),(39,.ds 0x64d3d49c7a [(33,.s 1 0x4008189140088 0x60063a7008400 0x826e10044a [(21,.ds 0x2b81f [(27,.c 0 0x200e048048402 0x400040000c0040048 0x40004008208200482)])]),(22,.s 1 0x26006180448480 0x240085a610000a 0x200e04050844a [(35,.s 0 0x220003066040400 0x8c0148048 0x22000b800508480 [(21,.dc 0x217468b72b47e),(66,.dc 0x8492a49d1e3bccf)]),(21,.c 1 0x9000640488 0x6007482208000 0x40084c240044a),(36,.c 0 0x20005e6400448 0x40026001140108002 0x90805484ca)]),(10,.s 0 0x400844a04040a 0x40040001064340040 0x4000c92930048a [(49,.c 1 0x4000000100f0404ca 0x40040009404300040 0x4200800b30040a),(37,.s 0 0x4000000200c04044a 0x44000523140000 0x4000842a3004ca [(35,.dc 0x478c60cc1b)]),(57,.ds 0x1ce [(3,.c 1 0x7040488 0x44008c20300008 0x40008167300400)])]),(1,.s 0 0x20200e048048002 0x640005e3140000 0x24000942e300082 [(66,.s 1 0x40008181240080 0x20065ab100000 0x4000846a300002 [(36,.c 0 0x42000460300002 0x400000011cb000002 0x4000858b340080)])]),(3,.ds 0x1e [(29,.dc 0x6d93e475123a87f),(54,.ds 0x1b6 [(27,.c 0 0x40026002988008000 0x42001944200008 0x640080c8040088)])]),(54,.ds 0x1b6 [(27,.dc 0x2136ddae65923418fe34c33)])]),(22,.s 1 0x26095100600080 0x200114a620044a 0x60a41c044044a [(35,.ds 0x5151f3f8f62487f0d81e [(20,.dc 0x12b29c56),(37,.dc 0x5112f47456)]),(37,.s 1 0x24002180448480 0x240105a6300000 0x12020708442 [(43,.c 0 0x208004840a 0x20000422340000 0x804a250048a),(3,.ds 0x3ac1f [(21,.dc 0x64d443fcac)])]),(20,.s 1 0x200010844404c0 0x608500410804a 0x2003008050840a [(32,.c 0 0x200021404048402 0x41000030000140048 0x412000011005084c2),(34,.dc 0x6b18e5794e5113744cd30d40d)]),(15,.ds 0x15d514f72487e [(50,.dc 0x64cf63bcd41fc360780d)])]),(1,.s 0 0x200022466048402 0x410040a4149140000 0x41200093208308482 [(49,.c 1 0x2000108f040480 0x42001604308000 0x6001068b300402),(31,.c 1 0x40001226340080 0x708d208002 0x400b02ab100002),(53,.s 0 0x26049048002 0x60031662140000 0x104008062f100082 [(57,.dc 0x738c3)]),(54,.ds 0x1b7 [(27,.dc 0x2124a8de),(66,.dc 0x2123bccf)])]),(54,.ds 0x1b6 [(27,.ds 0x7992e37cd61fc570d81f [(66,.c 0 0x400000200c8040408 0x42033040240000 0x42006988000488)]),(10,.s 0 0x60a4940240080 0x1200033045040448 0x12400031263004c0 [(66,.s 1 0x200013001040488 0x40014823300008 0x242023060300400 [(32,.dc 0x52d05)])]),(15,.ds 0x64c7a [(43,.dc 0x1af575272bc1b),(3,.ds 0x1e [(29,.c 1 0x640201c1040088 0x240131a1008000 0x40031860000008)])]),(3,.ds 0x1e [(29,.c 1 0x640001c1040088 0x240331a1000000 0x40091860000008)])]),(10,.ds 0x57 [(66,.s 0 0x4000002204a040408 0x31660340000 0x4f2b300488 [(49,.dc 0x1ce63125434cf30cad25c1b),(57,.c 1 0x30001040488 0x14e23300008 0x20760300400)]),(3,.ds 0x1b [(32,.c 0 0x1200022426040400 0x20109140008 0x1200013208100488)])]),(15,.ds 0x64c7a [(43,.c 1 0x81220340080 0x8248b008008 0x16eb300008),(3,.ds 0x1e [(29,.ds 0xea [(35,.dc 0x14649d1d)])])]),(3,.ds 0x1e [(29,.c 0 0x41200023460040000 0x240303c1040008 0x41200093a00000088)])]
private def c10_45 : Cert := .s 0 0x460a4e62140000 0x200211c9640020 0x2600027afd00404 [(44,.ds 0x709674a8fd [(53,.c 0 0x12046e140020 0x220033041840002 0x240103208d0002e),(40,.s 0 0x1204484040a 0x46a340020 0x4011042a50040e [(56,.c 0 0x10006e140020 0x300012040240000 0x30010208850042c),(57,.c 0 0x466340020 0x40110040440008 0x240100080f00422),(31,.dc 0x3fca6)]),(1,.dc 0x374d205c0d),(3,.dc 0x1cf528dd34cc52e8b50bc1d)]),(56,.ds 0x795c651d2743d033bcde318a7 [(39,.s 0 0x302002166000004 0x20051c9400428 0x30000a08954040c [(21,.c 0 0x20060cb040400 0x300009040240020 0x30000828b40040c),(33,.s 0 0x2006262140000 0x1c104042c 0x3000082ab10040c [(26,.dc 0x1cf7193e434de35c5507415)])]),(31,.ds 0xfd [(37,.c 0 0x10000008b440008 0x1000092004040000 0x10000022ad700028),(22,.c 0 0x100021022340020 0x2094000440008 0x12020850a4700024),(3,.c 0 0x13020a008a000000 0x2091225200008 0x12000012ac340020)]),(22,.c 0 0x100021062340020 0x2094140440008 0x1202087124700424),(3,.ds 0x4941f [(29,.c 0 0x813000a2040040000 0x1360040020 0x81200091221000408)])]),(40,.s 0 0x601084004040a 0x456a140020 0x20001242eb0040e [(31,.ds 0x3fca6 [(22,.ds 0x79cb7 [(29,.c 0 0x12020040022 0x8020001480000000a 0x81200002880440024),(25,.c 0 0x2014802040002 0x1200012000200022 0x120000208244000c)]),(54,.s 0 0x12000100ac800002 0x12000240026 0x124000608a14000c [(49,.c 1 0x200000084a40024 0x200000a300028 0x20001008e90000e),(35,.c 0 0x82e140020 0x1200010080040008 0x1240002888300024)]),(60,.c 0 0x200680a140002 0x10020a40028 0x12000008aab00026)]),(53,.s 0 0x42012064c00002 0x14402140022 0x262002442540004 [(27,.c 0 0x204c84000a 0x22014840040020 0x1042004c0800002e),(35,.c 0 0x66140008 0x220010840040020 0x124000280250002c),(3,.c 0 0x2002064c40020 0x81220010000040000 0x81242002442500028),(60,.ds 0x1e6 [(49,.c 0 0x2000402140002 0x220010000800022 0x1240000402d40024)])]),(22,.ds 0x1e54c8d72d4ab29855 [(57,.ds 0x799ce510f5358a725c560740c [(29,.c 0 0x204000c60040000 0x1000004140440020 0x1204010c0040040a)])]),(54,.ds 0x795b54c8ee2f8ab07c0f [(57,.c 1 0x400202000124a00420 0x401490230002a 0x20001004494040a)]),(60,.ds 0x1e54c8ab [(23,.dc 0x2f81f)])]),(39,.ds 0x13d [(37,.ds 0x65d2a348ba0740d [(35,.c 0 0x40008826100008 0x2800240020 0x6000a089540408)]),(26,.ds 0xd60580d [(3,.ds 0x1cf2d41d [(20,.ds 0x6311c4490435cb62949515c1e [(53,.dc 0x1b56293f4691534c940b81d)])]),(20,.ds 0xa5 [(57,.c 0 0xe04140020 0x66004180440000 0x24200ca00500422),(10,.dc 0x6dd2645d0f40cd72d4a60540e)])]),(1,.dc 0xdd05c0d),(3,.c 0 0x46000e62140000 0x2200011c1a40020 0x24000962af00428)]),(1,.ds 0xd [(26,.ds 0x35816 [(20,.s 0 0x206027004000402 0x60020380400006 0x240003204540424 [(34,.c 0 0x2027000140002 0x200020504040020 0x220001404500406)])]),(2,.ds 0x37417 [(60,.ds 0x798cd [(29,.dc 0x1974ccea)])]),(60,.ds 0x1e6 [(29,.dc 0x1974ccea),(25,.dc 0x6b52545d0333cb625c0c)])]),(60,.ds 0x1e5 [(23,.ds 0x65d332e81e [(49,.s 0 0x202000080840404 0x100b040028 0x124000068b90040c [(53,.c 0 0x200000a140008 0x220001001840020 0x124000160a90002c)])]),(3,.ds 0x1e [(29,.c 0 0x40020660440008 0x240209c1040020 0x1240003a00400428)])]),(3,.ds 0x1e [(29,.dc 0x73d2f49d033f4c52d41d)])]
private def c10_46 : Cert := .s 0 0x440124001e42040200 0x580c0a4004c 0x4400621dd300e00204 [(1,.s 0 0x6106142008002 0x1020099040600402 0x10041cc582440404 [(66,.s 0 0x4020000a040000406 0x42115140600002 0x24210c582440404 [(33,.c 0 0x20060c2040002 0x40000000340200002 0x40200108282040404)]),(33,.s 0 0x22002240208006 0x120418c140000402 0x1220108282240404 [(42,.c 0 0x2046040040002 0x20000342200002 0x1200140202040404)]),(57,.c 0 0x104618c142400000 0x220505c0240000 0x12401c8480448402),(54,.c 0 0x2007040048402 0x240501c2240000 0x1064189182008406)]),(37,.ds 0x8c52e2d805 [(33,.s 0 0x40000042000a48000 0x1024188180040001 0x100018a202a00209 [(56,.c 0 0x100002282040040 0x40300208048 0x10001c8082048408),(6,.c 0 0x100202008440 0x24048380a00040 0x14a000a48401),(10,.c 0 0x400040c2000840400 0x302240208 0x100010a202800609)]),(60,.s 0 0x104010802040208 0x20002100e48400 0x1040012400c08609 [(31,.dc 0x79d434b4ff2f8b62b47e12c1b),(42,.c 0 0x1100002800c40400 0x20040002040208 0x1060002102600601)]),(10,.ds 0x1584b [(66,.c 0 0x4000000a000c40400 0x110902040008 0x40108d02e00401)]),(15,.ds 0x1af2f87e [(9,.dc 0x1434f5073fcb52b84b)])]),(0,.s 0 0x60dc840a40004 0x200012c2040448 0x220159302a00405 [(66,.ds 0x21348c1f [(31,.ds 0xff [(33,.dc 0x2177398d4d4fb3281b),(22,.dc 0x21650d3d2d8ab)]),(22,.dc 0x21773d8d50cca2d8ab1581e)]),(60,.s 0 0x4004a4244840c 0x200501c0a40000 0x1200051200e0840d [(49,.dc 0x6315250d233fccf2e8ab25c7a)]),(15,.ds 0x5747a [(50,.dc 0x51d3d328b62b47e),(22,.dc 0x1ab50d233fcb62ac970d01e)]),(22,.c 0 0x404c84244000c 0x2200110c0240440 0x2021c818040044d)]),(60,.s 0 0x6044dc2040000 0x202011140808608 0x1240041680c48404 [(53,.c 0 0x81202004840040000 0x60011642040008 0x81240040602c0800c),(56,.c 0 0x100001242248000 0x2054140440008 0x1202005380608404),(21,.c 0 0x206044840248000 0x40011642040208 0x124004068260840c)]),(57,.ds 0x1cf [(40,.ds 0x5187f [(66,.c 0 0x40042104140440000 0x104c2240008 0x242104d82c00408),(10,.dc 0x8c5b66396651536418b61544b)]),(15,.ds 0x7f [(39,.c 0 0x20200c840a48000 0x1640005c2040000 0x340008602e00248)]),(10,.c 0 0x146184d42440000 0x40200048040a40240 0x2421cc300e00408)]),(15,.ds 0x7d [(43,.c 0 0x140080040c40000 0x200014c2040208 0x4008068260800c),(54,.c 0 0x2015840a48000 0x240001c2040248 0x64119182a00004)]),(10,.c 0 0x104058c42a40000 0x40042185140040240 0x421dc300e0040c)]
private def c10_47 : Cert := .s 0 0x12060a3844040001 0x20020149448408 0x120005b02ce08409 [(66,.s 0 0x40042100b00400010 0x200018a09000418 0x24212a148440401 [(23,.c 0 0x20012a008840410 0x40000011201040018 0x40242109348000401),(29,.s 0 0x40000023240040410 0x80200130941040008 0x80240109b20000411 [(22,.c 0 0x108920400410 0x40200011900000018 0x4020012b040440401)]),(36,.c 0 0x40000028008440418 0x121801240010 0x42108949400409),(21,.s 0 0x40002122840040400 0x200038049040009 0x242108a08200411 [(22,.dc 0x2177358a4f52f468b609805)])]),(56,.s 0 0x100023264240000 0x2170141440008 0x120218932d600400 [(15,.c 0 0x813001aa008040010 0x11225240018 0x8120218936c608000),(4,.dc 0x1653dc24)]),(44,.c 0 0x200160028848410 0x60031200640018 0x24010224d400409),(33,.ds 0x10f [(27,.ds 0x3d8dd2ac24 [(23,.c 0 0x20022240848410 0x6060140040008 0x1026088308000411)]),(4,.ds 0x24 [(30,.c 0 0x48060848408 0x24000241240010 0x1200088204200419)])]),(54,.ds 0x1b63d824 [(36,.s 0 0x10000e8028848410 0x6021905240010 0x1046088949000408 [(53,.c 0 0x10420a0844040010 0x20021021848010 0x104004906c808008)]),(57,.c 0 0x42020840048018 0x24078121a40010 0x12400d8064a00408)]),(4,.ds 0x24 [(30,.ds 0xf6 [(57,.ds 0x73543 [(29,.c 0 0x20040060448410 0x4010841040008 0x1224088800400411)]),(36,.ds 0x123 [(24,.c 0 0x24081840040410 0x40061a48008 0x1020049020a08411)])])])]
private def c10_48 : Cert := .ds 0x14c4a9172e87a [(25,.s 0 0x82020048c0809042 0x8044880542002048 0x240011682a0388a [(44,.ds 0x7ed664a8fb2e80c [(22,.c 0 0x200013402202802 0x80000100c040804a 0x200103040609888)]),(37,.ds 0x13d4a90f [(35,.dc 0x1e56d9434b8ff2d8ab1945e),(60,.ds 0x1e62e80c [(22,.ds 0xb6 [(12,.dc 0x1e5510ce2d4af19c5c0780e)])]),(22,.c 0 0xa00040a04a 0x8004890482001042 0x4008582603888)]),(60,.ds 0x7980c [(23,.dc 0x18c4ccba),(22,.c 0 0x1206804d82001000 0x281114020800a 0x12000004c040b88a)]),(39,.ds 0x13e [(31,.ds 0x17c3ec33 [(22,.dc 0x13d498b52b86d06c0f)]),(22,.ds 0x4f5262d4ae1b40c [(63,.ds 0 [(1,.dc 0x1972ac0e)])])]),(22,.ds 0x1263fcb5 [(40,.dc 0x19650d052ac0c),(21,.c 0 0x206881c02201000 0x80028800c000804a 0x20000504060b08a)])]),(27,.s 0 0x202a04880800a 0x290068a45c4000040 0x2900001968c2008ca [(35,.ds 0x7ed1a1b867 [(37,.ds 0x831b74bcfb [(12,.c 0 0x2800001080c008000 0x8040012080200848 0x104000a808209880)]),(54,.c 1 0x108c2010c8 0x3888000a848 0x8000039044203880)]),(44,.s 1 0x80001112842008c0 0x800000248c80a048 0x3164820280a [(65,.ds 0x8b0ff [(12,.c 1 0x100088a01088 0x200000024c000800a 0x12240a09882)]),(12,.ds 0x1474590f368d61985f0fc1c [(63,.c 0 0x2204880800a 0x80400206c0200802 0x40100608201888)])]),(13,.ds 0x6e [(54,.ds 0x1b7 [(63,.dc 0x1fb6598a4fd063f8bd1bc0c),(31,.dc 0x6295f50d3d48cfe2f40c),(1,.dc 0x6280c)]),(1,.dc 0x6280c)]),(54,.ds 0x1b7 [(63,.dc 0x1fc6294f4fd323ecbd1945f),(31,.c 0 0x202608800884a 0x210408b1004000800 0x2104008808ca010ca),(12,.c 0 0x200020b000800880a 0x1044816144000840 0x104000a04ca090ca)]),(12,.ds 0x67 [(63,.dc 0x1fc6294f4fd32458fb2fc0f)])]),(22,.s 0 0x290000224c4008042 0x69b5940200002 0x2900698cd844028c0 [(3,.ds 0x1b [(36,.ds 0x20a79526448fb348ae2987e [(63,.c 0 0x6100d40108000 0x80020281c0400008 0x129000708888),(11,.c 0 0x200060a0c40108008 0x200020a1084000800 0x1000109040508888)]),(21,.c 0 0x20206022c00208000 0x280028b00c0400008 0x120010a0c0609088),(57,.s 0 0x1202030c84008800 0x48b0140100808 0x12001084c4500088 [(63,.c 0 0x8006020c40100000 0x202120180008008 0x8200108140508880),(65,.c 0 0x20000810440108000 0x204910980000008 0x204108940508880)]),(20,.ds 0x628a7 [(32,.dc 0x20f7fd444f917414d729866),(12,.ds 0x66 [(63,.dc 0x1ff65965478fb2985c)])]),(12,.ds 0x66 [(63,.c 0 0x6020d40408800 0x8000022080000808 0x800210a140409080)])]),(57,.ds 0x1ce [(63,.dc 0x7edcf62932468fb2b8a6),(65,.dc 0x829cf5f9664d91e448ff2987e),(20,.dc 0x6294440ca7)]),(12,.ds 0x66 [(63,.dc 0x7ecfb2b8a6),(20,.dc 0x6294440ca7)]),(20,.ds 0x628a7 [(32,.dc 0x14449d03)])]),(39,.s 0 0x28006005804a010c0 0x28040008181002840 0x40009044b0b88a [(47,.s 1 0x808081102088 0x200002485a09000 0x20000844430304a [(11,.ds 0x1781c [(20,.dc 0xff1985d0dc0e)])]),(34,.ds 0x73d334486a [(49,.c 0 0x8002000400108042 0x200001005a0104a 0x8200009404b03880),(37,.c 0 0x28000002404b01040 0x2800000010100804a 0x840030b88a)]),(37,.s 0 0x2800000200490804a 0x28044000381200840 0x4000820030b88a [(35,.dc 0x4781b)]),(33,.ds 0x73993434a71e86d1743d07c0f [(30,.dc 0x1fb6493e430f734cc51fc33)]),(57,.s 0 0x2820200c800808042 0x280400000c5102048 0x240008140b0288a [(50,.c 0 0x20044000040102048 0x28200000005808042 0x240008040b0a88a)])]),(57,.ds 0x1cf [(63,.s 0 0x202024840a08002 0x440207c010200a 0x8240000600b02088 [(44,.c 0 0x4002064090a00a 0x82001200c0000002 0x240100600302888),(11,.c 0 0x46024e4010000a 0x82000200c0808002 0x240000600908888)]),(65,.s 0 0x20200010600a08800 0x40102c110080a 0x200904940b0808a [(13,.ds 0x6dc6f [(1,.c 1 0x4910381102080 0x20204000581208000 0x20001024030a002)]),(54,.c 1 0x9001c110808a 0x204004981a00000 0x200010040b0880a)]),(13,.ds 0x6e [(21,.s 0 0x12020208c0008042 0x448a0640200002 0x12400106812020c0 [(44,.dc 0x1663ec33)]),(54,.ds 0x6d993510f62983d [(49,.dc 0x628bd)]),(20,.ds 0x40ca5 [(49,.c 0 0x1002010600108040 0x200010285800002 0x12000004009020c2)])]),(54,.ds 0x735b7629444c91a3dcd62f8a7 [(47,.c 1 0x8000c51000ca 0x200000085a08000 0x200020040b0084a),(11,.c 0 0x460b4840100848 0x200030085808802 0x12401000409080ca)]),(20,.s 0 0x6030600100848 0x200030085808802 0x200984f009080ca [(60,.dc 0x7981b)])]),(20,.s 0 0x28a290090800a 0x29006884d85000040 0x290000116841088ca [(44,.s 0 0x40030600102848 0x8000033085808802 0x401032009090ca [(65,.dc 0x8286e)]),(13,.ds 0x4986d [(54,.ds 0x6dcfb [(63,.c 0 0x4002200090a002 0x8006020980000002 0x46001900102080)])]),(54,.s 1 0x8006001085101042 0x8000886985808080 0x8b59001018c2 [(68,.c 0 0x40b480010880a 0x1040032181000840 0x10400030049090ca),(3,.ds 0x65d8f5f8d31f8670e81c [(63,.c 0 0x40022000908808 0x8006020980000800 0x46001900101088)])]),(12,.ds 0x67 [(63,.c 0 0x2026600108808 0x4020980801802 0x8000000e0090108a)])]),(54,.ds 0x1b7 [(63,.dc 0x1fb4dc6f1941f),(13,.s 0 0x210400a0044002042 0x69209c1008002 0x21042991904a080c0 [(37,.dc 0x17d5955d5112f475032fcaf)]),(12,.ds 0x65 [(38,.dc 0x4c8bd),(47,.dc 0x6d94e4b8670f434)])]),(13,.s 0 0x69a2940808002 0x290000214c4200042 0x29006990f840020c0 [(24,.ds 0xc5 [(33,.c 0 0x200020a2040a08042 0x40003c1002042 0x1000102200a0a080)])]),(12,.ds 0x67 [(63,.c 0 0x6122940809002 0x80000244c000000a 0x8006100f80201880)])]
private def c10_49 : Cert := .ds 0x14c4488d [(47,.s 1 0x862080a20088 0x2000004048d412808 0x22049e22842 [(20,.s 1 0x80808512008a 0x61000040485412040 0x6100002800053084a [(23,.c 1 0x808081120088 0x62481802808 0x20000048400132840),(37,.dc 0x8252f)]),(39,.dc 0x4f92f378c42fcb62bc8f1b85e)]),(50,.s 0 0x28000023204a100c0 0x28004008009412840 0x924c72288a [(40,.c 1 0x401004832004a 0x12004e12880 0x1200000000405328ca),(60,.s 0 0x1000022040920002 0x402004940200a 0x1000001209722888 [(57,.dc 0x73d9230cbf2d4af1b41b)]),(57,.c 0 0x2000402004012004a 0x28200028005a00000 0x200008240f328ca)]),(37,.s 0 0x6800008a00413004a 0x280000c0189412840 0x58008f2288a [(60,.c 0 0x2900920802 0x50589202808 0x1000000e8952208a),(35,.c 0 0x68000002804130040 0x28000050089600048 0x8889522888),(44,.s 0 0x28000102004930040 0x2800005008921004a 0x10028952288a [(66,.ds 0x21245c0c [(23,.dc 0x430bd1bc5c)]),(34,.dc 0x16545cc51bc5f0780e)]),(34,.c 0 0x6800008a004830042 0x28000090408302048 0x8509d2288a),(33,.dc 0x13f434be29c821741f)]),(39,.s 0 0x100202004dc8000000 0x4800000814412004a 0x10020000868853288a [(65,.s 0 0x20000008e0012000a 0x200001b80a00000 0x200009001f2288a [(38,.ds 0x4f5333fcf637cc72f4b72b45c [(57,.dc 0x13f4d4fb314bf2d4af)]),(27,.c 0 0x20000000d40820002 0x81c8002008 0x9a08a22882),(30,.dc 0x20c4f51a3d8c32f81b)]),(23,.ds 0x630ba [(38,.ds 0x7f13330c34 [(66,.c 0 0x40000000240120800 0x100200004689000800 0x1002000084c8920080)]),(36,.dc 0x8853e495173fcdf31ca62386f),(24,.c 1 0x1000020001c1120048 0x8581812080 0x82409208c8)]),(21,.s 0 0x800200c84003004a 0x1082000014c8210040 0x10020000848942208a [(33,.c 0 0x200c04002200a 0x482020000c9010040 0x402000082082300ca),(66,.ds 0x21263135 [(35,.c 1 0x40000001089422008 0x40000009800200080 0x80c9602088)])]),(24,.ds 0x10330c34 [(36,.c 0 0x2000c4012004a 0x400020011c1010000 0x400000090001328ca),(66,.ds 0x21263133 [(35,.c 0 0x840122000 0x40200000881000008 0x40200008040120880)])]),(36,.c 0 0x2008d4012000a 0x480020001cc402040 0x908853288a)]),(23,.s 0 0x280000f00008128c0 0x69000081281110048 0x41002115300122880 [(30,.s 0 0x69000180040030040 0x8200044449000848 0x1200151408820880 [(13,.c 0 0x20000040640822000 0x61200181208000040 0x9200190049820080),(33,.dc 0x20c79d675490d3d8be2105d)]),(27,.c 1 0x2184588020048 0xf5100802080 0x116888108c8),(34,.s 0 0x600021b4100030800 0x9000030401100848 0x90021855009200c0 [(13,.c 1 0x49002100101120040 0x11501802080 0x690000b10009000c0),(57,.c 1 0x8002104401130048 0x200000b4001800088 0x80000105009108c0)]),(57,.c 1 0x2104181122008 0x70381800880 0x280000942001128c8)]),(27,.s 0 0x600000b1244210882 0x80000604c800204a 0x2155f88222888 [(60,.c 0 0x2064d40022002 0x10000200c800000a 0x1002015b08220880)]),(22,.ds 0x20a54d443dcd22d8a72186e [(21,.s 0 0x280020a484003004a 0x128200051480210040 0x1012001604c042008a [(66,.ds 0x8498c4d51c [(13,.dc 0x18e5994c478f41b40c)]),(13,.ds 0x8858e5715247d121a80f [(31,.dc 0x5291e)])]),(36,.ds 0x49cf4 [(63,.ds 0x7ed52 [(3,.c 0 0x8002120840120000 0x80000414c0000008 0x140d80520888)])]),(57,.ds 0x1cf [(63,.c 0 0x206094012200a 0x8202000d80000800 0x20010444052088a),(30,.dc 0x50cf4),(20,.ds 0xa5 [(32,.c 0 0x20000020400132042 0x61200070004000008 0x412000001045200c2),(49,.c 0 0x40002000004130042 0x1202050480000008 0x12000004805228c2)])])]),(57,.ds 0x1cf [(63,.ds 0x7edce63156458a723c3d07c0f [(33,.ds 0x14a430f7 [(49,.dc 0x6286d)])]),(65,.ds 0x829572bc6e [(20,.dc 0x1042940f)]),(20,.ds 0xa5 [(32,.dc 0x40c1d),(49,.dc 0x6300d)])]),(20,.ds 0xa5 [(49,.dc 0x6300d),(32,.dc 0x40c1d)])]
private def c10_50 : Cert := .s 0 0x2000202854401440a 0x49002891140105040 0x4100012d0015014ca [(37,.s 0 0x12401406c02 0x69000890104014042 0x6900008a005e11cc0 [(44,.s 0 0x2800001040011604a 0x28000002005610c40 0x112001505c8a [(66,.s 0 0x2401402c02 0x40000100000101002 0x112001f05c80 [(3,.dc 0x1655112a45cba2bc651701e)]),(23,.c 0 0x28000012001810c00 0x28000000400112048 0x110401107c80)]),(3,.s 0 0x60000880504114008 0x8000812101400c00 0xa400f05c88 [(60,.c 0 0x802100c00c00 0x810501304008 0x1000000400705c80)]),(20,.s 0 0x69000090404114042 0x812101404c02 0x4900008a001513cc0 [(23,.ds 0xbd [(13,.ds 0x6a [(65,.dc 0x20c51476)])])])]),(13,.ds 0x2f86d [(44,.s 0 0x30440306000 0x48200021044800442 0x200111001f04482 [(65,.c 0 0x20200000440804402 0x111040304000 0x200100001d02482)]),(21,.ds 0x83dfd7395f531232dcab1d46a [(47,.c 1 0x200008000014004c0 0x28401202000 0x20000028040604442)]),(57,.ds 0x1ce [(41,.ds 0x1ff53103 [(14,.dc 0x84de55f14a45d0434c771a833)])])]),(21,.ds 0x73d5f48cab [(63,.dc 0x7f1ce6294a4f533499172bc1b),(47,.c 1 0x828001400488 0x20000000401215008 0x28040605442)]),(11,.ds 0x5d [(38,.ds 0x7f1464ccbe [(57,.ds 0x1cf [(20,.s 0 0x20000034400104000 0x48200038004800042 0x20000c001d04882 [(60,.dc 0x1e652933458ba1d00c)])])]),(44,.dc 0x84dcf531443d8bf2987617033),(23,.ds 0xbe [(57,.ds 0x1ce [(41,.c 0 0x20400904800 0x41200000001000848 0x492008004001040c0),(3,.c 0 0x69002880440100000 0x202898001000808 0x49200008040904880)]),(3,.c 0 0x690020a0040100800 0x811401004808 0x49000008441905088)]),(57,.ds 0x1cf [(20,.c 1 0x208000800405100048 0x280020a8005400880 0x184005048ca)])]),(23,.ds 0xbe [(57,.ds 0x1ff7397d5754c414c321c1b [(14,.c 0 0x612021a8040000400 0x2824540100048 0x12001084009044c8)]),(3,.ds 0x5f55d30c1b [(63,.dc 0x167494bd1941e)])]),(57,.ds 0x1cf [(20,.ds 0xa6 [(41,.c 0 0x41200020004010442 0x20800082040010400a 0x12001045015044c8),(10,.dc 0x84de67397c51ca71dc3307c0f)])])]
private def c10_51 : Cert := .s 0 0x68049c100400a 0x48042800b04412840 0x400082c1e1788a [(65,.ds 0x20a4cd23 [(50,.ds 0x73993498f430c741785607c0c [(20,.ds 0xa7 [(22,.dc 0x20c65cb51dc6a19c5d06c0e)])]),(20,.s 0 0x20040804a00102008 0x200801b81801002 0x24000d000d0388a [(10,.ds 0x57 [(12,.c 0 0x2000000080140040a 0x40804b00100002 0x40008201d01488),(14,.dc 0x5ed3343874)]),(14,.dc 0x17b4f93348d0d410ff1d06d)]),(10,.ds 0x7397b478f42f8741581f [(24,.dc 0x17c4f9254710c40cf730cbd)]),(57,.c 0 0x20040000240406802 0x2000080c1a0400a 0x24080cb00e02880)]),(36,.ds 0x123 [(63,.c 0 0x80060008c0800402 0x8040009040302008 0x40008180d02c8a),(20,.c 0 0x40002001804814402 0x46000981104048 0x40009000d02cca),(10,.dc 0xf71d056)]),(57,.s 0 0x48040000244114048 0x82048041c0814402 0x240008280d02cca [(35,.c 0 0x48200000844014400 0x80400080c0304048 0x240008801702c80),(49,.ds 0x18a34cab [(66,.c 0 0x40202008000804402 0x42000280304008 0x240008201f02c82),(24,.c 0 0x202000000000c42 0x4000028111204a 0x240008200b12c80)]),(21,.ds 0x2d8ad1b837 [(24,.c 0 0x40204800280000442 0x40804241012008 0x2400080c02124c2)]),(24,.c 0 0x40200800280810402 0x44804341100048 0x2400080c0902cca)]),(20,.s 0 0x6804b00412880 0x48000800184805042 0x40008280d1788a [(24,.s 0 0x46004a00112800 0x381010c4a 0x400080809034ca [(47,.c 1 0x80808180048a 0x40000000081113048 0x40000008000901c42),(66,.c 0 0x2004981000c0a 0x40040000300102800 0x4000828190348a)]),(10,.ds 0x57 [(14,.c 0 0x600c800c04402 0x4004000020410604a 0x40808300d02488),(12,.ds 0x6dd0f2f4a721c651583d0780e [(22,.dc 0x85dff5ed3e40cd50d00c)])])]),(10,.ds 0x18a468f41d056 [(47,.dc 0x8497e4fcd230c821d43407c0c)])]
private def c10_52 : Cert := .ds 0x2e865 [(47,.s 1 0x8400403010c2 0x60000040085610408 0x200c1501c4a [(23,.c 1 0x800081000c88 0x410000600c1901008 0x61000000040111c40)]),(38,.ds 0x855333fca5 [(22,.c 0 0x69000020084010c40 0x70040301802 0x90000040c05014c2),(54,.s 0 0x61040030040110042 0x74081000402 0x1040004045b114c0 [(63,.dc 0x7edb75494a3d0a717856),(11,.c 0 0x40024044900002 0x610000600c0001042 0x610400140011018c0)]),(10,.c 0 0x20000070200010442 0x69000004241110040 0x49000010044b01482)]),(22,.s 0 0x610000a00c4410442 0x617094000100a 0x1006100980601cc0 [(63,.dc 0x1fc6294a414b52aca70780e),(20,.ds 0x414a7 [(49,.dc 0x6300f)])]),(54,.ds 0x1b7 [(63,.ds 0x1fb29c1f [(10,.c 0 0x8006020800800402 0x8040040040300008 0x4012014090148a)]),(66,.s 0 0x42120900800002 0x400000008c110100a 0x40042110140301880 [(10,.dc 0x849b753144479032f4651581f)]),(10,.s 0 0x200020a0904a01080 0x10460c0940110040 0x1040010045b114ca [(44,.dc 0x5954306c0c)]),(20,.ds 0x144418a5 [(49,.c 0 0x1040000004910042 0x204008000104a 0x1042010001111880)])]),(10,.s 0 0x690000a0044010442 0x617094100000a 0x29006180905a014c0 [(20,.s 0 0x2000203000580040a 0x200061e0900001080 0x490001909011114ca [(33,.ds 0x10d [(63,.c 0 0x6020200800402 0x8000040200100008 0x8000120100901482)])]),(33,.ds 0x5690e [(63,.dc 0x1fb5481e)])]),(20,.s 0 0x690000f0204810840 0x401028110080a 0x690001809041110ca [(49,.dc 0x18a55cbd)])]
private def c10_53 : Cert := .s 0 0x8000070041806880 0x80069841c0004008 0x610069953010128c0 [(10,.ds 0x21055 [(66,.c 0 0x202831200800400 0x40040810240102008 0x240105141906488),(57,.ds 0x1cd438c3 [(65,.c 0 0x20200140200800400 0x20044804340102008 0x240110041106488),(54,.s 0 0x92000f0000804440 0x8040010041116008 0x12409841401124c0 [(49,.dc 0x1fd63143),(50,.dc 0x1932141f)]),(20,.s 0 0x80000702018140c0 0x1204984300010440 0x9200110001106488 [(49,.dc 0x18c434850cc1b)])]),(54,.s 0 0x280029e4000810440 0x28040091040112048 0x42904141106488 [(50,.dc 0x7999351526),(60,.c 0 0x2860100006400 0x1042004141104008 0x1040811040900480)]),(20,.s 0 0x280000f0000912048 0x29004885300010440 0x1000111201106488 [(49,.dc 0x6394330cbd29c6a1581b)])]),(54,.ds 0x1b5 [(66,.s 1 0x40040905000102088 0x400000011c1804000 0x400341c1106808 [(49,.c 0 0x42000000904000 0x40202001080004008 0x40240011001102880)]),(36,.s 0 0x290020e0040814040 0x460001c1106008 0x290400810001128c8 [(44,.c 0 0x28040160000112040 0x280000000c1814048 0x40101040904880)]),(57,.s 0 0x282040e0180810040 0x28040890040112048 0x2441041c1106088 [(49,.dc 0x1fb7998c2187417436),(60,.c 0 0x40070040904008 0x1204814180004000 0x12400000c1102888),(11,.s 0 0x8040070040904048 0x8204010081004800 0x2409840401008c8 [(65,.dc 0x20a5ed574ccff314bf1d45c)])]),(20,.ds 0xa5 [(65,.c 0 0x20000050000904008 0x20044000181002800 0x40914000106888)])]),(57,.ds 0x1cd438c3 [(65,.c 0 0x20004900140104000 0x2000441c1804008 0x204950280902880),(20,.s 0 0x6964100904000 0x49202080181014040 0x412049942001128c0 [(3,.ds 0x1b [(63,.dc 0x1fe65d8a59d53431072f45c)])])]),(20,.ds 0xa5 [(65,.dc 0x20c5f477)])]
private def c10_54 : Cert := .ds 0x1b7 [(63,.ds 0x1fb29c1f [(10,.s 1 0x200101100200482 0x46004900300008 0x24002104010040a [(42,.dc 0x55105)]),(57,.c 0 0x46124840100002 0x2000601c020080a 0x8240100100300880)]),(66,.s 0 0x40042020040300000 0x28310c000040a 0x4010498130448a [(11,.c 1 0x40040901040100080 0x4000200588100400a 0x400300c110480a),(57,.c 1 0x930181000488 0x42004981300000 0x4003004030440a)]),(57,.s 1 0x12009500042100c0 0x60d488120040a 0x12000001c501444a [(41,.ds 0x14d4105d [(14,.dc 0x3f8a71dc56),(20,.c 1 0x92008500048a 0x1044004885110040 0x1040020100110c4a)]),(11,.c 1 0x910085104088 0x2060c4885000800 0x20005004010484a),(20,.c 1 0x2049041810004c2 0x40d4105110008 0x20205088010444a)]),(10,.ds 0x6315f48d04318ab1583d0780e [(50,.c 0 0x2000003000401440a 0x1044010041104042 0x10400210403004c8),(20,.ds 0x34ca7 [(65,.dc 0x839444cd2640cc307c0c)])]),(20,.s 0 0x68b5800100800 0x160181004888 0x210409111051140c0 [(1,.c 1 0x100006841080100002 0x41c4185014080 0x135101104882)])]
private def d10_0_ch0 : List (Nat × Nat × Cert) := [(53,0x420000000000000,c10_7)]
private def d10_0_ch1 : List (Nat × Nat × Cert) := [(9,0x10000200,c10_13)]
private def d10_0_ch2 : List (Nat × Nat × Cert) := [(55,0x180000000000000,c10_20),(6,0x4000040,c10_23)]
private def d10_0_ch3 : List (Nat × Nat × Cert) := [(21,0x200008,c10_29),(51,0x208000000000000,c10_30),(31,0x1080000000,c10_33)]
private def d10_0_ch4 : List (Nat × Nat × Cert) := [(7,0x8000080,c10_34),(2,0x100004,c10_35),(4,0x2000010,c10_36),(60,0x1000000000000000,.s 0 0x4813022060840100 0x4a043400c2800 0x5812200620083901 [(35,.ds 0x470f5 [(18,.c 0 0x20840440500 0x5001222040040000 0x1811202020400501),(10,.dc 0x1f379da54bcf73b4b61a856),(22,.ds 0xb7 [(45,.c 0 0x200800482800 0x404810200020000100 0x401810000020483901)])]),(1,.ds 0x16c2dc0c [(18,.dc 0x117434b525c55),(10,.dc 0x7dddf5312f4490d2d46a19855)]),(22,.s 0 0x101001a02440042001 0x104816804120040100 0x5812222060480d01 [(12,.dc 0x16c4b466)]),(10,.c 0 0x1003222240800400 0x4816a04160000100 0x5810000620043501)]),(0,0x400001,.s 0 0x122a200c90c00 0x4816a84320010900 0x48120080604c3501 [(65,.ds 0x8316747c5e [(45,.dc 0x7cd975b93d4dd1a41cb7)]),(35,.ds 0x5351a [(37,.dc 0x4f52e),(48,.dc 0x2277cd3d470821a85e)]),(44,.ds 0x166 [(19,.dc 0x1f3619655312e43cf42f89a)])]),(10,0x1400,.s 0 0x20810222620800502 0x4011000240052100 0x7ba6940852402 [(39,.s 0 0x1008e00053000 0x4004806b40800002 0x12480200a060841502 [(52,.c 0 0x11008600053000 0x4014804a00000000 0x4a0e800843402),(45,.dc 0x5b11f)]),(12,.ds 0x67 [(16,.s 0 0x1222240811002 0x4810200720010100 0x812904c60001502 [(50,.dc 0x6590f3d00d)])])]),(39,0x8000000000,.c 0 0x20813202660010100 0x4006a04940800002 0x24810008e208c2902)]
private def d10_0 : D1Cert := .o 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (d10_0_ch0 ++ (d10_0_ch1 ++ (d10_0_ch2 ++ (d10_0_ch3 ++ d10_0_ch4))))
private def d10_1 : D1Cert := .plain (.ds 0x6ad4c4fcea2507a [(65,c10_38),(8,c10_39),(52,c10_40),(59,c10_42),(51,c10_43),(7,c10_44),(5,c10_45),(25,c10_46),(31,.s 0 0x202488144801c 0x400000b1024a40050 0x1000190a9f0020f [(37,.s 0 0x10001a000848213 0x40040080224340050 0x1400182a970020b [(35,.c 0 0x4100000208c440050 0x10801048218 0x10400088a8708041),(60,.dc 0x1e530c1b),(44,.s 0 0x40002224b40010 0x10001008104025b 0x140110229708203 [(66,.ds 0x212 [(23,.dc 0xc32fc05)])])]),(44,.ds 0x1cd5950f2e8a7 [(9,.c 0 0x21224b48000 0x200030089040200 0x240101288708014),(56,.dc 0x7087d),(1,.c 0 0x40000021224348000 0x200030089040002 0x2401012a8708016),(54,.ds 0x1b537815 [(57,.dc 0x21273943358c32fca50d81b)])]),(60,.s 0 0x102024808148213 0x310a1a40018 0x1140011228f00207 [(57,.ds 0x1ce [(20,.c 0 0x1042024a00448010 0x200030081840218 0x1340000280d00003)])]),(54,.ds 0x1cf6d4ff3b4de2b44e05c0e [(40,.ds 0x146 [(27,.dc 0x1473f8d512c15)]),(36,.c 0 0x420a8820b08000 0x400020a100d00024a 0x400080a934021e)]),(57,.ds 0x1cd [(33,.ds 0x43ca7 [(23,.dc 0x2177395d30cbe2944b0dc1b)]),(20,.dc 0x85dcf6395f515363ecd72e81b)]),(33,.ds 0x10f [(23,.dc 0x85d5d30cbe12c370981b)])]),(34,.s 0 0x21a4564440000 0x220033040a48404 0x202186108d0864e [(66,.ds 0x2134f4c6 [(21,.ds 0x2157353f4b4df1581f0540f [(4,.ds 0x24 [(30,.dc 0x8493d45cdd31c550980d)])]),(40,.ds 0x145 [(27,.c 0 0x40002106148000400 0x201014080000a 0x104408840416),(4,.c 0 0x40000000460140010 0x2114100440018 0x40202106140d00402)]),(4,.ds 0x24 [(30,.dc 0x13f3d4de)])]),(60,.ds 0x79c7e [(23,.c 0 0x1002026448140000 0x200031041848608 0x1220001508908414),(24,.ds 0xf531424 [(20,.c 0 0x2027000148212 0x20020501040018 0x120000140010060e)]),(4,.ds 0x24 [(30,.dc 0x3d4de)])]),(39,.ds 0x4f4c6 [(6,.c 0 0x2000468148040 0x220007141240000 0x22000b408f00444),(4,.ds 0x24 [(30,.c 0 0x20001464240010 0x4049448208 0x22000d008e08412)])]),(24,.ds 0xf531824 [(43,.dc 0x6b95b49caf15816)]),(4,.ds 0x24 [(30,.dc 0x3d4de)])]),(2,.ds 0x438f429c15 [(49,.ds 0x628bd2d455 [(54,.ds 0x2136d9555153d31cad15c4b [(20,.dc 0x55d474fcd5314bf29855)]),(42,.ds 0x55456 [(24,.c 0 0x2040000a40004 0x1020001201040440 0x1100041200b00647)]),(24,.c 0 0x2008000848404 0x41020001200340040 0x41100009201900647)]),(38,.s 0 0x64069c48400 0x40120038040140203 0x14001c20d700407 [(6,.c 0 0x20070260a48004 0x24049440440 0x16001c209700405),(60,.dc 0x1e52ac4f)]),(22,.ds 0xb5 [(35,.c 0 0x20020840448404 0x40000079060340240 0x1020058024700405),(10,.ds 0x56 [(66,.dc 0x848ee)])]),(54,.ds 0x1b6578c5 [(66,.dc 0x2136d5464f91f31cae29857),(10,.ds 0x55 [(50,.c 0 0x100002006c940040 0x4031041040402 0x1040019008300446),(32,.c 0 0x6802c940002 0x1000031001040640 0x1040049108100446)])]),(24,.ds 0xc5 [(43,.c 0 0x80000848404 0x20001221240000 0x100081260300607),(10,.ds 0x56 [(66,.c 0 0x120861840404 0x40000021340240000 0x40000109a01100407)])]),(10,.ds 0x56 [(66,.ds 0x848ee [(23,.dc 0x85d464f52743d03374a505805)])])]),(20,.ds 0x7392630ca7 [(33,.ds 0x10e [(3,.ds 0x1b [(53,.s 0 0x20206a000848010 0x10200a0005040011 0x12000c8204900009 [(44,.dc 0x1673487d)]),(37,.ds 0x12a [(42,.dc 0x15331456),(10,.dc 0x85de564d3d40cd22945607805)]),(10,.s 0 0x20204940018 0x40006160101040011 0x1202188301100409 [(56,.dc 0x1c25594a4f90c354c32581b)]),(57,.ds 0x1cd [(49,.dc 0x18a554bd)])]),(37,.ds 0x12a [(42,.c 0 0x1000102204800450 0x20040301040050 0x1100140000140603),(10,.c 0 0x100018a004840410 0x40004000301040050 0x41100188200100643)]),(10,.s 0 0x100060000940213 0x41004024305040050 0x41300188204100643 [(49,.dc 0x7158e34ca71584d03405)]),(57,.s 0 0x2060e4000848010 0x41020020305040050 0x41300048204908243 [(44,.dc 0x166548ba)])]),(54,.ds 0x6d59351c1f [(35,.c 0 0x40040068000148018 0x20030801040210 0x124000b804100448),(10,.ds 0x56 [(66,.dc 0x848be)])]),(3,.ds 0x1b [(53,.c 0 0x22020801448010 0x200073004840018 0x122018b005d00001),(22,.ds 0x2122d456 [(35,.dc 0x21554d1a)]),(10,.c 0 0x40304023004840410 0x2070901040018 0x120218b905900401)]),(22,.ds 0x2122d456 [(35,.dc 0x2155551a)]),(10,.c 0 0x1200063000840410 0x40006184905040050 0x130611f901100603)]),(3,c10_47),(33,.ds 0x10e [(37,.s 0 0x100042021848013 0x40024188008040210 0x110018a20d000443 [(21,.c 0 0x410041c8008040410 0x200248250 0x110010a209208403),(32,.c 0 0x1000040224848450 0x40000002101040010 0x4110000a20c000643)]),(30,.s 0 0x4144069848000 0x40300088044040243 0x32410c209000613 [(60,.c 0 0x1200040028848410 0x24004201240010 0x1320000248200603),(21,.ds 0xad [(10,.dc 0x64856)])]),(10,.s 0 0x2160021840410 0x3040ac108040213 0x4130210820d000643 [(21,.dc 0x6495a4d8ab)]),(24,.ds 0xc3 [(21,.s 0 0x102020001048213 0x2040ec000240010 0x41300048201200243 [(44,.c 0 0x200160000048010 0x40000000200240250 0x300100201208003)])])]),(54,.ds 0x1b6 [(66,.s 0 0x203a060a40000 0x40000001849040402 0x4011c929a00412 [(57,.ds 0x1cf [(24,.c 0 0x42124160040010 0x40200028040a40000 0x24010c901a00412)])]),(24,.ds 0xc5 [(43,.c 0 0x40000060a40010 0x20080041040200 0x240083000208412),(10,.ds 0x57 [(9,.c 0 0x42124940040010 0x68061a40200 0x124014b120a00410)])]),(10,.ds 0x57 [(9,.ds 0x4b [(21,.dc 0x7358a55d324a8dd2bc55)])])]),(24,.ds 0xc5 [(43,.dc 0x5792d3d456),(10,.ds 0x55 [(50,.c 0 0x4028020840410 0x1200021000240050 0x120000b061800443),(32,.dc 0x49903)])]),(22,.ds 0xb5 [(35,.c 0 0x20020840448410 0x40000078060240240 0x122005b024600411),(10,.ds 0x55 [(50,.dc 0x735974f4f4348b61582703405),(32,.dc 0x7394749903)])]),(10,.s 0 0x12061ac808040410 0x40000071024a40050 0x130015a068a00603 [(32,.dc 0x8493f4950334836)])])
private def d10_2 : D1Cert := .o 0 0x71240206882 0x690000000c501404a 0x69006995b042108c0 [(15,0x2008000,c10_48),(17,0x8020000,c10_49),(34,0x2400000000,c10_50),(39,0x8000000000,c10_51),(12,0x401000,c10_52),(23,0x802000,c10_53),(54,0x240000000000000,c10_54),(10,0x100400,.s 0 0x29002021244014440 0x24800405004011400a 0x210009d5b041004ca [(24,.s 0 0x2000202004100040a 0x41006061240110040 0x41000985b011104ca [(21,.dc 0x20f648ab)]),(21,.c 0 0x80060a484001440a 0x69000051240214040 0x610009212000004ca)])]
private def d10_3 : D1Cert := .plain (.s 0 0x28bc90200200a 0x29002881d84210020 0x2900003a485410c0e [(50,.ds 0x1923d0741b80c [(23,.s 0 0x4022202911800 0x19200010c2c 0x800401804310540c [(65,.dc 0x20c1d86d17c1d),(60,.c 0 0x31202803820 0x4010241104808 0x100000304090542c),(13,.c 0 0x8004000242106000 0x8000039040804020 0x3a203902404)]),(20,.s 0 0x29000033204014000 0x800401800140440c 0x2100000920451342c [(11,.ds 0x5f [(3,.dc 0x835e5494d52d8a71782e),(1,.ds 0xc [(63,.c 0 0x4028000101002 0x8000023000000022 0x800000a200501804)])]),(1,.ds 0xc [(63,.c 0 0x4028000103002 0x8000023000000022 0x800000a200503404)])]),(12,.s 0 0x800403804201000a 0x8000002041610c24 0x2100003a005401c0e [(33,.ds 0x20c430f5 [(63,.dc 0x7fc5c)])]),(33,.c 0 0x2000400024301400a 0x20000028200212820 0x900002a045006c0e)]),(44,.ds 0x5954a5110c3d8a61d85c [(23,.s 0 0x8000032600816800 0x800001108100442c 0x100683113c0c [(65,.c 0 0x20000110600105800 0x112c1002828 0x1020c190740c),(30,.dc 0x51cf4)]),(37,.s 0 0x20000010604416822 0x800001208100440a 0x8000102202503c20 [(21,.s 0 0x2800000048301240a 0x28000012000610020 0x10208340542a [(33,.c 0 0x28000100002017000 0x28000000281210028 0x102200205422)])]),(12,.c 0 0x20000120446111002 0x8000030241200822 0x100282701c2c)]),(30,.s 0 0x20000010e02805802 0x815241402828 0x9000080845c1700e [(21,.s 0 0x28000890e02010404 0x28000085001612028 0x81424140740e [(60,.dc 0x1e51d00c),(39,.c 0 0x28000008442015002 0x8000005041616028 0x80ca0140340e)]),(39,.s 0 0x28000000647014800 0x805a00811822 0x8000008841c0540e [(13,.dc 0x830d61dc6a)]),(10,.ds 0x55 [(16,.dc 0xce2f482)])]),(33,.s 0 0x200020a0200115802 0x4383012828 0x900000208710740e [(21,.ds 0x1373f8ab [(39,.c 0 0x20002006202013000 0x2000000820021042a 0x800000808300740e)]),(23,.ds 0xbe [(39,.ds 0x831fc4f52a43cfe29c5d [(24,.c 0 0xa200913800 0x20002004300010820 0x2000200808110340c)]),(20,.ds 0x3f8a7 [(24,.c 0 0x210020a2000901000 0x20002084300012820 0x1000000281113c0c)])]),(39,.ds 0x13e [(14,.c 0 0x2000000800610600a 0x2006180004022 0x200e200102c2c)])]),(14,.s 0 0x200020a0c8200600a 0x80c900404c26 0xb486e02c0c [(60,.ds 0x1e73fca6 [(11,.dc 0x7958c4a92345cfd2e8b50540e)]),(20,.ds 0xa6 [(31,.dc 0x4f92f48cfd)])]),(23,.s 0 0x290020a3000111000 0x28000884583012028 0x100001948390340c [(11,.ds 0x5f [(3,.c 0 0x280028b3000800020 0x8000810483000808 0x100000b402901820),(31,.ds 0x13e48cfd [(40,.dc 0x20f7958f510ce2e85c)])])]),(20,.ds 0x14a4cca6 [(12,.ds 0x66 [(40,.c 0 0x21000010404111002 0x201498000002a 0x1002006900501c24),(3,.c 0 0x20002880d04111020 0x9002882981000008 0x900002a000501c20)])]),(12,.ds 0x66 [(40,.dc 0x18a5112a479033f4ce1701d),(3,.c 0 0x20002880d06201020 0x9002882981010008 0x900002a000611c20)])])
private def d10_4 : D1Cert := .o 0 0x680000a8004410c00 0x8000050000301009 0x6928900701c01 [(60,0x1000100000000000,.c 0 0x1000060100c00c00 0x6810900000808 0x1006800800701401),(23,0x800800,.c 0 0x78000810c08 0x48004880100110800 0x68002018000101409)]
private def d10_5 : D1Cert := .o 0 0x69002060804010040 0x6984900101001 0x69000118004111445 [(22,0x400400,.ds 0xb5 [(40,.dc 0x18a5111a)])]
private def d10_6 : D1Cert := .plain (.dc 0x13f)
private def orbs_10 : List (Nat × Nat × D1Cert) := [(62,0x16001600000000000,d10_0),(18,0xdb00000300c0300,d10_1),(7,0x248000008020080,d10_2),(5,0x36c300c030,d10_3),(3,0xa0280a,d10_4),(2,0x501405,d10_5),(39,0x8000000000,d10_6)]
set_option maxHeartbeats 8000000 in
private lemma modes_10_ok : checkModesOk5 l4_10 cands_10 modes_10 badCols_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_10_ok : checkVmCompatOk cands_10 0x3ff 0xffc00 0x3ff00000 0x7ffffc0000000 0x380001c0300c00 0x1c0000e00c00003 0xe0000700000300c 0x7f0000f800701c070 0x1000108000000000 0x38e6c0e11219465000 0x5b2a1b22206a100194 0x6d416d4404800a86a1 0x769db6984934ad2b4a compat_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_10_ok : checkCandsComplete l4_10 cands_10 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_10_ok : checkAutsOk5 l4_10 cands_10 auts_10 orbs_10 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_10_nodup : cands_10.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_10_ok : chkMode_10 0 (0x7fffffffffffffffff - (0x7fffffffffffffffff &&& foldOrbsD1 orbs_10 0)) 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_0_ch0_ok : checkD1OrbsG chkMode_10 compat_10 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (1 <<< 62) 0x521fbfbafffefd3fdf d10_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_0_ch1_ok : checkD1OrbsG chkMode_10 compat_10 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (1 <<< 62) 0x521b9fbafffefd3fdf d10_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_0_ch2_ok : checkD1OrbsG chkMode_10 compat_10 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (1 <<< 62) 0x521b9fbaffeefd3ddf d10_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_0_ch3_ok : checkD1OrbsG chkMode_10 compat_10 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (1 <<< 62) 0x521a1fbaffeafd3d9f d10_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_0_ch4_ok : checkD1OrbsG chkMode_10 compat_10 0 0x208100006220d2900 0x400122204085080a 0x20817ba6f60800102 (1 <<< 62) 0x521817baef6add3d97 d10_0_ch4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb10_0_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 62) 0x521fbfbafffefd3fdf d10_0 = true := by
  unfold d10_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb10_0_ch0_ok ?_
  rw [show peelOrbsC 0x521fbfbafffefd3fdf d10_0_ch0 = 0x521b9fbafffefd3fdf by decide]
  refine checkD1OrbsG_append_of orb10_0_ch1_ok ?_
  rw [show peelOrbsC 0x521b9fbafffefd3fdf d10_0_ch1 = 0x521b9fbaffeefd3ddf by decide]
  refine checkD1OrbsG_append_of orb10_0_ch2_ok ?_
  rw [show peelOrbsC 0x521b9fbaffeefd3ddf d10_0_ch2 = 0x521a1fbaffeafd3d9f by decide]
  refine checkD1OrbsG_append_of orb10_0_ch3_ok ?_
  rw [show peelOrbsC 0x521a1fbaffeafd3d9f d10_0_ch3 = 0x521817baef6add3d97 by decide]
  exact orb10_0_ch4_ok
set_option maxHeartbeats 12000000 in
private lemma orb10_1_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 18) 0x4e1b7e1fffeff087ff d10_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_2_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 7) 0x3692469fffcff3fc4a d10_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_3_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 5) 0x7a90069bffc7f17c0e d10_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_4_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 3) 0x7e90069f8904f11c01 d10_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_5_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 2) 0x7e90069fc904511441 d10_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb10_6_ok : checkD1Cert chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 (1 <<< 39) 0x7e8006804904010040 d10_6 = true := by decide
private lemma orbs_10_ok : checkOrbsG5 chkMode_10 compat_10 0 0x79001062244810150 0x22300611208200313 0x4b306b8694c010243 0x7fffffffffffffffff orbs_10 = true := by
  unfold orbs_10
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffffffffffffffff - (1 <<< 62)) &&& compat_10 62 = 0x521fbfbafffefd3fdf by decide]; exact orb10_0_ok
  rw [show 0x7fffffffffffffffff - (0x7fffffffffffffffff &&& 0x16001600000000000) = 0x7e9ffe9fffffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e9ffe9fffffffffff - (1 <<< 18)) &&& compat_10 18 = 0x4e1b7e1fffeff087ff by decide]; exact orb10_1_ok
  rw [show 0x7e9ffe9fffffffffff - (0x7e9ffe9fffffffffff &&& 0xdb00000300c0300) = 0x7e924e9fffcff3fcff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e924e9fffcff3fcff - (1 <<< 7)) &&& compat_10 7 = 0x3692469fffcff3fc4a by decide]; exact orb10_2_ok
  rw [show 0x7e924e9fffcff3fcff - (0x7e924e9fffcff3fcff &&& 0x248000008020080) = 0x7e90069fffc7f1fc7f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e90069fffc7f1fc7f - (1 <<< 5)) &&& compat_10 5 = 0x7a90069bffc7f17c0e by decide]; exact orb10_3_ok
  rw [show 0x7e90069fffc7f1fc7f - (0x7e90069fffc7f1fc7f &&& 0x36c300c030) = 0x7e90069fc904f13c4f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e90069fc904f13c4f - (1 <<< 3)) &&& compat_10 3 = 0x7e90069f8904f11c01 by decide]; exact orb10_4_ok
  rw [show 0x7e90069fc904f13c4f - (0x7e90069fc904f13c4f &&& 0xa0280a) = 0x7e90069fc904511445 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e90069fc904511445 - (1 <<< 2)) &&& compat_10 2 = 0x7e90069fc904511441 by decide]; exact orb10_5_ok
  rw [show 0x7e90069fc904511445 - (0x7e90069fc904511445 &&& 0x501405) = 0x7e90069fc904010040 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7e90069fc904010040 - (1 <<< 39)) &&& compat_10 39 = 0x7e8006804904010040 by decide]; exact orb10_6_ok
  rw [show 0x7e90069fc904010040 - (0x7e90069fc904010040 &&& 0x8000000000) = 0x7e90069f4904010040 by decide]
  rfl
private lemma solve_cls_10 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_10)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_10_ok vm_10_ok comp_10_ok auts_10_ok cands_10_nodup
    root_10_ok orbs_10_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd2 hna2
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero (by rw [hd2]; decide))
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw1
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd2
  have ha : maskHasAll2 (n45TargetMasks cid) = false := by
    cases h : maskHasAll2 (n45TargetMasks cid); rfl
    exact absurd ((hasAll2_iff_of_masks hcid hL4_eq).mpr h) hna2
  have hcase : cid = 10 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) == 2 && !maskHasAll2 (n45TargetMasks c)) || c == 10) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hd, ha, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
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
  exact False.elim (solve_cls_10 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
