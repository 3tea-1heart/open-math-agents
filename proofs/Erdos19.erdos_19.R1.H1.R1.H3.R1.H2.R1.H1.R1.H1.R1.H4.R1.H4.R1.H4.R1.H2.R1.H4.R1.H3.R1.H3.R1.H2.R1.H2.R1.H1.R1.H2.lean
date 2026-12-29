import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H1.R1.H2`
(isomorphism classes `['1', '2']`) via finite orbit-reduced 7-coloring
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

private def l4_1 : List Nat := [0xf,0xf0,0x311,0xc21,0x1142]
private def cands_1 : List Nat := [0x1081,0x412,0x812,0x222,0x282,0x482,0x882,0x602,0xa02,0x414,0x814,0x1014,0x124,0x224,0x1024,0x244,0x444,0x844,0x184,0x284,0x484,0x884,0x1084,0x504,0x904,0x604,0xa04,0x1204,0x1404,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x448,0x848,0x188,0x288,0x488,0x888,0x1088,0x508,0x908,0x608,0xa08,0x1208,0x1408,0x1808,0x1410,0x1810,0x1220,0x640,0xa40,0x580,0x980,0x680,0xa80,0x1280,0x1480,0x1880,0x1600,0x1a00]
private def compat_1 (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x18ffff7ffffbffffe else 0x1fff7ffffbffffd59) else (if i < 3 then 0x1ffefffff7ffffab9 else 0x1ffdffffbffffde67)) else (if i < 6 then (if i < 5 then 0x1e3fffefffff7fe07 else 0x1dafffdffffefff0d) else (if i < 7 then 0x1b5fffbffffdffe8b else 0x17bbfbffffdfffe45))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xf77f7ffffbfffe23 else 0x1fff7ffffad6ef1fd) else (if i < 11 then 0x1ffefffff5addf1fb else 0x1ffe7fffec7bfb1ff)) else (if i < 14 then (if i < 13 then 0x1fffffffdfe7b8fff else 0x1ffdffffbf1f70ff7) else (if i < 15 then 0x1ffdffff7c7bf87ff else 0x1ff3fffeff1f45fff)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x1ffbfffdfed6c7dff else 0x1ff7fffbfdadc7bff) else (if i < 19 then 0x1fcffff7ffe03efff else 0x1e3fffefff1835fef)) else (if i < 22 then (if i < 21 then 0x1dafffdffed02fddf else 0x1b5fffbffda81fbbf) else (if i < 23 then 0x18ffff7ffc783b7fe else 0x1feffefffec6aedff))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x1fdffdfffda59ebff else 0x17bbfbfffe1665d7f) else (if i < 27 then 0xf77f7fffd0d55aff else 0x6fdeffffc1b717ff)) else (if i < 30 then (if i < 29 then 0x15ff5ffffc52eb5ff else 0xbfebffffc29db3ff) else (if i < 31 then 0x1fff5adde3ffffdfd else 0x1ffeb5bbe3ffffbfb))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0x1ffe0f7f63ffff7ff else 0x1ffffcf71ffffefff) else (if i < 35 then 0x1ffde3ee1ffffdff7 else 0x1ffd8f7f0ffffbfff)) else (if i < 38 then (if i < 37 then 0x1ff3e3e8bffff7fff else 0x1ffbdad8fbffeffff) else (if i < 39 then 0x1ff7b5b8f7ffdffff else 0x1fcffc07dfffbffff))) else (if i < 44 then (if i < 42 then (if i < 41 then 0x1e3fe306bfff7ffef else 0x1dafda05fbfefffdf) else (if i < 43 then 0x1b5fb503f7fdfffbf else 0x18ff8f076ffbffffe)) else (if i < 46 then (if i < 45 then 0x1fefd8d5dbf7fffff else 0x1fdfb4b3d7effffff) else (if i < 47 then 0x17bbc2ccbbdffff7f else 0xf77a1aab7bfffeff)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x6fd836e2f7ffffff else 0x15ff0a5d6afffffff) else (if i < 51 then 0xbfe853b65fffffff else 0x15fe5fffeaffff5fd)) else (if i < 54 then (if i < 53 then 0xbfe3fffe5ffff3fb else 0x6fdefff3f7ff9ff7) else (if i < 55 then 0x17b3fbfcffdfe7f7f else 0xf73f7faffbfd7eff))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x1d8ffed7fff6bffdf else 0x1b4ffdb7ffedbffbf) else (if i < 59 then 0x142bfbcfffde7ff4f else 0xa17f7afffbd7feaf)) else (if i < 62 then (if i < 61 then 0x3def6fff7b7ffee else 0x10af5f5ffefafffde) else (if i < 63 then 0x85ebf3ffdf9fffbe else (if i < 64 then 0x4b94bfffe5ffff7f else 0x274a7fffd3fffeff)))))))
private def modes_1 : List (List Nat) := [[0,0,1,2,2],[0,0,1,2,3],[0,1,2,3,3],[0,1,2,3,4]]
private def badCols_1 : List (List Nat) := [[0x7fffffffffffffff,0x19ff9f197cf8cbf9f,0x1fffffefffff7ffff,0x0,0x0,0x0,0x0],[0x7fffffffffffffff,0x19ff9f197cf8cbf9f,0x1effef66ef7b377ef,0x1f3ff38fb39c7d9ff,0x0,0x0,0x0],[0x7ffffffffffff,0x7ff80fffc07ffe7f,0x19ff9f197cf8cbf9f,0x1fffffefffff7ffff,0x0,0x0,0x0],[0x7ffffffffffff,0x7ff80fffc07ffe7f,0x19ff9f197cf8cbf9f,0x1effef66ef7b377ef,0x1f3ff38fb39c7d9ff,0x0,0x0]]
private def auts_1 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,11,10,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,11,10,12],[0,5,10,11,8,1,6,12,4,9,2,3,7],[0,5,10,11,8,1,6,12,4,9,3,2,7],[0,5,11,10,8,1,6,12,4,9,2,3,7],[0,5,11,10,8,1,6,12,4,9,3,2,7]]
private def chkMode_1 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x1 0x1fe 0x3ffffe00 0x7ffffc0000000 0x180001c0000e06 0x20000e00007008 0xc0007000038000 0x7f000f80007c0071 0x300308201841000 0x19ce1c1140e08a198 0xa54a5220529102a2 0x14a94a440a5220544 0x1f03f080938404801 badCols_1 m U b0 b1 b2
private def c1_0 : Cert := .s 1 0x80420c252110000 0x800001061420ca0 0x1202082338704a4 [(61,.s 3 0x4201003841880 0x205000d200038804 0x850008241859004 [(10,.ds 0x1f057 [(16,.c 0 0x2004209200010480 0x2020c200040080 0x2820005040041400)]),(29,.dc 0x5bcea33c16)]),(43,.s 3 0x280013918084 0x50085020028c20 0x850001072910c04 [(18,.dc 0x1b65792443ce2328941f83f),(12,.s 1 0x920004050130020 0x810001060008c80 0x170084020021ca4 [(25,.c 0 0x800080062021004 0x20284002000004 0x930205040001c20),(45,.s 3 0x50201010009004 0x81020038ca0 0x850000060001ca4 [(20,.c 0 0x850081040029004 0x70201000108004 0x820200060101c80)])]),(33,.ds 0x10e [(23,.c 0 0x850081040028004 0x70005000808004 0x820004260800ca0)])]),(52,.s 3 0x50209201448080 0x5012d70020 0x850008252918000 [(12,.c 0 0x840204052501081 0x1502010020080a1 0x930009040039020),(0,.ds 0x69d3c49cce21806 [(28,.c 1 0x810004250008020 0x920009040060000 0x1702082010280a1)])]),(54,.s 2 0x44208220000c00 0x120004010d40004 0x160008261860c05 [(12,.c 1 0x920000070420420 0x80420c040100800 0x164204000121425),(5,.ds 0x1933882b [(22,.c 0 0x84000c200c00404 0x44208200000424 0x824200041820020)])]),(15,.s 3 0x4208001849080 0xc230508c20 0x800000261841c20 [(0,.ds 0x6 [(18,.c 1 0x824000060040024 0x800204050008800 0x20204210040c85),(2,.dc 0x64d6f4fcea39cc20ac16)]),(2,.dc 0x64d6f3a8e7308b70ac16)]),(12,.ds 0x19c550a807 [(29,.dc 0x1373a8a5),(17,.c 1 0x920000050520020 0x804208042000880 0x1242010020210a5)]),(0,.ds 0x6 [(28,.c 1 0x92400c040040024 0x800201250000000 0x120208211060485),(39,.c 1 0x820008060030024 0x804005042900800 0x2400c003910485)])]
private def c1_1 : Cert := .s 1 0x28000040611204a8 0x805081840c10800 0x8005088a3b83048c [(14,.s 1 0x2800084041024429 0x8841209242040080 0xa05028860393048d [(56,.s 1 0x800284040034080 0x841001242008005 0x15020460200c48d [(50,.c 0 0x804000041024489 0x40000203038489 0x94000164201c004),(24,.c 0 0x5008420301c08d 0x800080041000089 0x951001642018004)]),(50,.ds 0x65516 [(15,.c 0 0x280400004010c025 0xa000008200008485 0x8800008641844488),(2,.ds 0x17 [(7,.c 0 0x2804000041034001 0x2000008201020081 0x800009640944084)])]),(15,.c 1 0x8100042400044a0 0x801088440948004 0x201120060194048d)]),(13,.ds 0x7e5c5694e21b42e [(18,.ds 0x6dd8343893 [(11,.dc 0x5b88a17805),(45,.dc 0x7b5b66996f5751a39c8a0a805),(0,.ds 0x5 [(52,.dc 0x1a64d50f234821b83f)])]),(45,.ds 0x16d05c05 [(52,.s 1 0x810080840930000 0x2901001040002020 0x2150200000d120a1 [(28,.dc 0x1c657d1f3888f1b82e)]),(54,.s 1 0x900000860920020 0x2801080040002005 0x2140280800d02805 [(28,.dc 0x3888e1582e),(10,.c 0 0x2840080040500401 0x40280000002421 0x901200840802020)]),(56,.c 2 0x8000200030400880 0x101081800030404 0x101001070402c05)]),(54,.s 1 0x2914004050502020 0x801088840800804 0x155080821802424 [(17,.ds 0x4348f05405 [(23,.c 1 0x850008a40020024 0x805000040c00800 0x2055088200802005)]),(0,.ds 0x5 [(29,.dc 0x4d90d3a8a7),(33,.dc 0x10d31c15)]),(33,.ds 0x10d [(24,.dc 0x31c15)])]),(0,.ds 0x6 [(29,.c 0 0x101005040902025 0x800000840012001 0x901009a20810084),(5,.ds 0x2a [(28,.ds 0x6498343ce7 [(35,.dc 0x4dd1a)]),(33,.c 1 0x14004040812024 0x801001240002800 0x810000201830c05)]),(33,.ds 0x10e [(24,.c 3 0x8001001201010085 0x805005010100800 0x800000250012805)])]),(33,.ds 0x10e [(24,.ds 0x71da657537314861bc3d0bc16 [(48,.c 3 0x1000001410884 0x2800004210500820 0x801000250012004)])])]),(53,c1_0),(18,.ds 0x1b76998324c8a1fc5e [(34,.ds 0x116 [(7,.s 1 0x800000470030400 0x2800080048008805 0x2004084420068485 [(52,.c 0 0x2000284048028081 0x800204010010081 0x810000458058000),(45,.ds 0x16f568ed2588a1ec5d15416 [(28,.dc 0x39c05)])]),(0,.c 1 0x854000062038020 0x800204058040800 0x5420441a018c05),(45,.dc 0x5b417)]),(45,.c 3 0x4128101a058005 0x11001820060ca8 0x850080060018c8d),(0,.ds 0x7 [(50,.dc 0x7e5b5648e737c8e2147d17c05),(35,.dc 0x13546817)])]),(34,.ds 0x7e5c769d925b51736c850b817 [(61,.ds 0x6d5954ec7d [(12,.ds 0x8a19857 [(29,.c 0 0x2800000460000004 0x2040208402018004 0x84020c042019080)])]),(43,.s 1 0x800004052930004 0x840080049009080 0x150080433911ca4 [(45,.s 1 0x800080450930004 0x910000068008c20 0x8150200432900ca4 [(12,.ds 0x1f96956e45cce21865 [(2,.ds 0x15 [(7,.dc 0x3e)])])])]),(54,.ds 0x719b565d3b458e2314b219c05 [(2,.ds 0 [(50,.dc 0x19645ce72f8b72988a1942a)])]),(15,.s 3 0x8000208431408880 0x400c000909025 0x800000470c01805 [(10,.c 1 0x900000450500420 0x804008040809000 0x1042044008014a1)]),(0,.s 3 0x800020841a810805 0x400c029120ca0 0x8000004618304a5 [(12,.s 1 0x900000470130420 0x80420c04a000880 0x1042044220214a5 [(52,.c 0 0x1100044001310a1 0x800004040001081 0x891020845a100020)])]),(12,.s 0 0x804204058511800 0x810008042001080 0x11020c43a420ca0 [(2,.c 0 0x880400805a111004 0x810000843a020024 0x9002044604218a0)])]),(15,.s 1 0x2800004070500828 0x905088840808000 0x105000831c01889 [(10,.ds 0x16e43455 [(12,.c 0 0x21050848105004a9 0x800080040001489 0x905208840009020)]),(45,.ds 0x5b417 [(52,.dc 0x698e22d4660b81d),(12,.c 0 0x2101080830508025 0x2800080040009005 0x9012008401018a8)]),(52,.dc 0x1a6438e22f4b21983e0bc1d),(33,.s 1 0x8040840411000a9 0x2901000040008004 0x210008023140888d [(23,.dc 0x2f83d)]),(2,.ds 0x17 [(50,.dc 0x1c6658e22c87e19c5b0b81d)])]),(12,.ds 0x67 [(16,.s 0 0x914088840011404 0x800204040401089 0x11020c028400cad [(48,.c 0 0x20012040004100ad 0x800204040401089 0x911008060011c04),(61,.c 0 0x2804001840011404 0x2000205008000404 0x81020c068001888),(36,.c 0 0x800428880841008d 0x800200040401089 0x8910009068001c24)]),(52,.s 1 0x2800080840420029 0x801205052100000 0x2050284012501089 [(27,.c 1 0x910081840120020 0x840008048001080 0x21502050001010a9),(56,.c 2 0x8800000052001000 0x101081800020000 0x901205040401089),(39,.c 0 0x2001005050521029 0x800000840020009 0x8510098020010a0)]),(54,.c 1 0x905000860020420 0x280020c058500808 0x214128481052142d),(56,.s 1 0x904080860020408 0x880020404a400880 0x810020502202148d [(28,.c 0 0x804080840021489 0x204010020489 0x901205050001004),(48,.dc 0x61407)]),(0,.ds 0x7e53b494e236c650bc05 [(25,.dc 0x60d6f4f93748d1a33c8a1782a),(45,.dc 0x60d6f468e729c8a1782a)]),(35,.c 0 0x2800001850521024 0xa00020501a500004 0x880020c06a001c88),(45,.dc 0x5b417)]),(54,.s 2 0x5280808800000 0x205000c230500c00 0x55088a61820c09 [(56,.ds 0x1c6 [(43,.c 1 0x910004060020c08 0x840280041000000 0x150200239000c0c),(2,.c 2 0x40200238400800 0x105004800000004 0x141200a4142080d)]),(5,.ds 0x64ce20ac16 [(22,.c 1 0x800204041020028 0x805000840c00000 0x55208a0180040c)]),(2,.ds 0x16 [(50,.dc 0x192378ba)])]),(56,.s 3 0x800128181a410804 0x4005021420c88 0x80108086103048c [(0,.ds 0x7 [(29,.dc 0x61137438eb),(33,.c 1 0x914005040000800 0x80100025a010004 0x110001213030c8d)]),(33,.s 1 0x800080071420488 0x901005048000800 0x110085203030c8c [(50,.dc 0x192394b3)])]),(52,.s 1 0x28000840404200a9 0x8801209258000000 0x801028821ad10089 [(24,.c 1 0x810008a42110020 0x2801005058400000 0x201008d213410089),(35,.c 1 0x810000842930020 0x2800009058000000 0x2010205012d10089)]),(45,.c 3 0x28101a400c89 0x1001820d30824 0x80108084091048d),(0,.c 1 0x804004842910024 0x801009278000800 0x8a3b830c8d)]
private def c1_2 : Cert := .s 1 0x20000000b15220a2 0x3523080042000 0x802522a210300a2 [(43,.ds 0x19d568e52085f [(23,.ds 0x1b7438bd [(51,.c 2 0x2208000a0 0x40483000020000 0x404032a00020a0)]),(54,.c 3 0x180021060002 0x808000210140820 0x808080291022802),(20,.c 1 0x5020a0102800 0x808001280002000 0x808582221020882)]),(23,.s 2 0x801000a00800002 0x42423020420800 0x2840403aa0402822 [(7,.s 1 0x803022800800000 0x2800001080402801 0x2001008aa0822081 [(51,.c 1 0x802a220422000 0x801021800802000 0x808008a80820081)]),(0,.s 3 0x4140b000800801 0x800028a20020822 0x840403a80002003 [(49,.c 0 0x802001000820003 0x1080002023 0x8400082a0802820)]),(39,.ds 0x1fe7b9d96753d46cfe0ac0d [(49,.dc 0x2e)])]),(51,.s 3 0x404010a1450081 0x109a00560020 0x40128280032001 [(37,.c 1 0x8080022a0402000 0x1008880142020 0x809000a011200a1),(48,.ds 0x184 [(22,.c 0 0x410000814300a0 0x848000280400080 0x809128201002020)])]),(54,.s 3 0x42108220440800 0x2001028801160022 0x41000aa1422802 [(28,.c 0 0x840020290020021 0x40108080002001 0x801108a11042002),(0,.ds 0x6dd844fd0f3bcc62385f03806 [(35,.c 0 0x40020881142021 0x80a0022003 0x840108821060802)])]),(39,.s 2 0x8003408001020082 0x1830500820 0x20000090b0422883 [(16,.dc 0x7bd253fcee2d4831bc5e0bc0d),(37,.c 0 0x2001000891522023 0x800002080002001 0x80100a8210208a2)]),(11,.ds 0x5f0a806 [(49,.dc 0x7790e314972348616c3d03405)]),(0,.ds 0x6 [(5,.c 1 0x8000002b0032020 0x3001881042000 0x802502a11010001),(29,.dc 0x77d765994e4b91f2083d03405)])]
private def c1_3 : Cert := .s 2 0x8007480901810000 0x20000042305204a0 0x151a2b208324a4 [(56,.s 0 0x1544070b0402404 0x90c004280002002 0x85b483b01020406 [(11,.s 2 0x8000200201000087 0x106084880022000 0x144407280002807 [(48,.c 2 0x41200201000800 0x100002080012004 0x140204280022887),(16,.dc 0x64d8a5c96e20c5e0f81503405)]),(45,.s 2 0x8003280900020080 0x40403030400401 0x153483900022405 [(16,.s 2 0x8003401020000400 0x280800410083 0x110601020402487 [(32,.c 0 0x601020400487 0x100200000002083 0x900401100012404)]),(1,.c 0 0x50683020402403 0x802200010002003 0x953403930020400)]),(16,.s 0 0x1144818a1012404 0x110000280402087 0x80a401321400483 [(48,.c 2 0x111000081000404 0x220410080 0x1100042a0402487),(38,.ds 0x137 [(33,.s 2 0x8000400221000404 0x84000410083 0x8110004300402487 [(49,.dc 0x18a3b815)])])]),(7,.s 0 0x1100020a1422485 0x808000211020481 0x91f080b90002004 [(38,.c 2 0x110000121002080 0x3084810400000 0x113080b00002405),(36,.c 0 0x6081821420485 0x808001210400005 0x9180003b1022480)]),(0,.ds 0x6 [(52,.dc 0x69132)])]),(31,c1_2),(39,.ds 0x13d [(11,.ds 0x6dca622c5f0ac0d [(37,.c 0 0x2005000801902025 0x2000008000022087 0x80100a001820882),(36,.c 1 0x8040008011300a2 0x2802008000002800 0x20020010018220a7),(0,.c 0 0x8007404001122027 0x800000800812007 0x8843408801830880)]),(37,.s 2 0x1008021820082 0x2000002010500405 0x1400a1200224a7 [(63,.c 0 0xa021422407 0x14000001120421 0x814008900902026),(35,.c 0 0x2800002810d00405 0x20210204a7 0x8180088218220a2)]),(54,.ds 0x779a16498e608c72e80d [(51,.c 2 0x1008021820400 0x4004800102020 0x4000c020422405),(0,.c 0 0x5400c020102427 0x800000010802007 0x853008931820400)]),(36,.ds 0x1a749c0d [(17,.s 0 0x281a008900022020 0x18008000402083 0x802001910d00087 [(50,.c 0 0x2804001010d00025 0xa000001000420085 0x8808008010822082)]),(7,.s 0 0x814008830910480 0x2010009020400485 0x280a001110c12005 [(24,.c 0 0x201c009800512005 0x2802001010400005 0x81a008111002080)]),(0,.s 0 0x804001811910023 0xa001101002003 0x81a008110812404 [(29,.dc 0x3b414)])]),(1,.s 2 0x8003408021020400 0x2004004910d10000 0x4008920932403 [(52,.c 0 0xa003404011522003 0x800000800812003 0x8813408801830000)]),(0,.s 2 0x8003408021020480 0x14004110102020 0x140081208324a5 [(35,.c 0 0x800404810910405 0x4000210204a5 0x8180088218320a0)])]),(45,.s 0 0x20032a0900122023 0x50600020002c83 0x853480930830c80 [(22,.s 0 0x426200004220a2 0x10203000002426 0x850403900c10484 [(48,.c 2 0x11022000800404 0x40000000430080 0x502220004024a6),(51,.dc 0x6702a)]),(51,.s 3 0x40603000040481 0x1021820970024 0x41402800912405 [(43,.c 2 0x2000000020a0 0x40483020030400 0x40403020942424)]),(37,.s 2 0x8010202020000c80 0x2001000900960020 0x11082920942c07 [(28,.c 1 0x810002010040004 0x8010809000204a0 0x102028000624a7)]),(36,.ds 0x1de6295a494a5228860bc15 [(18,.ds 0x95 [(28,.c 2 0x200910040080 0x10021000020420 0x10081900042487)])]),(2,.s 0 0x20030a0920062025 0x2800080010812005 0x843200910850880 [(20,.dc 0x18a5d56c5691a41ced29816),(46,.dc 0x5d91f41ce5)]),(18,.ds 0x2588a [(43,.dc 0x5682c)])]),(11,.s 0 0xa0425a2001062085 0x5102800912005 0x8845400a01950880 [(5,.ds 0x1f957d324982a [(49,.dc 0x63007)]),(36,.c 0 0x4081801970087 0x20020a0001022083 0x2802121200842804),(38,.dc 0x5953405c0c),(1,.dc 0x7e5654b80c)]),(54,.ds 0x6d982 [(23,.s 2 0x807000900800000 0x2000020220020425 0x280a004b00002407 [(43,.dc 0x57d0e),(22,.c 2 0x45000a00800404 0x12020100022020 0x50004b00402426)]),(18,.s 2 0x7080000002007 0x2010120220020420 0x50180b20042407 [(28,.s 0 0x44084900062023 0x101a0000002407 0x854120b10040404 [(48,.dc 0x779b46150c398951bc540500d)]),(38,.ds 0x133 [(41,.c 0 0x808024100002001 0x50004220002401 0x859000b20040406)])]),(0,.ds 0x1de6c5a16494f438c703805 [(32,.c 0 0x24031122427 0x800100200002007 0x840120321020420),(51,.c 2 0x120021002000 0x5004800120020 0x45120a00102405)]),(1,.c 2 0x3120021020400 0x2004084110502000 0x8041a0b20022402)]),(18,.s 0 0x20105a6020022427 0x800080210012007 0x817522b30050400 [(51,.s 3 0x503020040485 0x5085800070020 0x55a2800012405 [(33,.ds 0x5c90e [(37,.c 0 0x80c0802200204a1 0x82000022481 0x809002200042004)])]),(36,.ds 0x52926 [(7,.dc 0x629645683d),(44,.ds 0x1645682e [(1,.ds 0xd [(32,.dc 0x7bdde495063a8e2230861bc54)])])]),(7,.ds 0x3d [(49,.dc 0x62935),(48,.c 1 0x810122010012004 0x801000220040480 0x2010126220022485)])]),(36,.ds 0x127 [(1,.s 0 0x2800001a10510003 0x800020a21020402 0x20060a1121422401 [(23,.c 0 0x20020a1220420403 0x14001000402003 0x814000b20822400),(44,.s 0 0x2004081131502002 0x800001821010002 0x804180900032401 [(52,.c 0 0x800080801130003 0x2000081011420003 0x2810101010402000)]),(52,.dc 0x1a563d5f)]),(17,.s 0 0x20140a02004220a1 0x14001010902024 0x802001b10d00085 [(51,.c 1 0x80c020a00102020 0xa1000422080 0x808180200820085),(44,.c 0 0x800180800022005 0x2000101010502005 0x28140011105000a0)]),(7,.ds 0xea0e807 [(49,.c 0 0x800000221410481 0x2000001002481 0x812001200912004),(33,.s 2 0x10000221800480 0x2000001010510005 0x2014081320402485 [(41,.c 3 0x1221000485 0x14001110c10000 0x14020300812405)])]),(0,.s 0 0x80e100a10002005 0x10100100912005 0x818001331910420 [(41,.c 0 0x4021821800405 0x800001210810005 0x818020331012400)]),(33,.c 0 0x280a0a0210502004 0x160a0100812004 0x81c001321810420)]),(1,.ds 0xf [(10,.c 0 0x20025a6010502403 0x800080200002003 0x807522b00810400),(0,.ds 0x7 [(29,.c 0 0x2526020002003 0x800004200002003 0x803522b00910000)])]),(0,.ds 0x5 [(41,.ds 0x1a752d353ac8b0e817 [(28,.c 0 0x10024011022485 0x800000201020481 0x815020b00002004)]),(52,.c 0 0x101062101020a1 0x800102800812001 0x8813400a018300a0)])]
private def c1_4 : Cert := .s 2 0x608208000082 0x2004084900910020 0x63aab0881040a [(56,.s 0 0x84e483900011401 0x140407000000409 0x90a20430800100a [(7,.dc 0x1c55bd3543c3f)]),(54,.s 2 0x6300908040000 0x2040004200101021 0x460a8b00041409 [(23,.s 0 0x200622c20800042a 0x20420a0000000409 0x840288b08800003 [(51,.c 1 0x808224000000028 0x804088808800000 0x4c284a00800409)]),(1,.s 0 0x280030ca08100002 0x844000b00041002 0x463a8108041408 [(0,.s 0 0x806104900100409 0x40100000041409 0x842208b08041002 [(41,.c 0 0x22400800040b 0x800000a00000409 0x844204b08041002)])])]),(18,.s 0 0x20062a42080400aa 0x804004900050088 0x800702b08010423 [(51,.c 3 0x307008040009 0x4081a000500a0 0x4262000004a9),(36,.ds 0x125 [(44,.c 0 0x2004081808010423 0x2800101000000401 0x8001001080400aa)])]),(36,.s 0 0x280e001900111401 0x2000129000000409 0x80a32830800102a [(43,.c 0 0x800300208910022 0x8201208001022 0x808181000801488),(23,.s 0 0x2004228a0800042a 0x280a020100000408 0x80a209308800003 [(7,.c 1 0x200e021800000400 0x800028108800400 0x2808201300800081)]),(7,.dc 0x5bd655353d43c3f)]),(12,.s 0 0x42848081104ab 0x25a2000000489 0x80a726108001022 [(61,.ds 0x1ef5d1644f9374b01f [(7,.dc 0x7796f5953c4b50637466)]),(39,.dc 0x18d4f007)]),(0,.s 0 0x8040049009104a9 0x2522000000489 0x80272ab08810002 [(51,.c 3 0x10e008800009 0x4208a081100a0 0x6262000004a9)])]
private def c1_5 : Cert := .s 2 0x8005280902810080 0x2808004210501002 0x80f5a2b00811402 [(27,c1_4),(54,.s 0 0x216032c200500429 0x92012800000540a 0x847280b00405003 [(28,.ds 0xe2 [(5,.ds 0x2d [(43,.dc 0x1b56b9665710f39c951942a),(18,.c 0 0x844004210000421 0x60300200000409 0x821300910040008)]),(18,.c 1 0x820124010000408 0x845080900040000 0x643a0a0000040b)]),(23,.ds 0xbd [(49,.c 0 0x802204200404023 0x20200200c0000b 0x862008000800408),(51,.dc 0x67c72)]),(18,.s 2 0x7300900040000 0x20200a4000004022 0x67004b00044423 [(3,.s 0 0x280a0a400000442a 0x20023a0200000409 0x84c300b00040003 [(48,.c 0 0x840120200004421 0x2048204000000409 0x280930420004000a)])]),(51,.ds 0x19f [(14,.c 1 0x80c20c000100028 0x9011a0000004000 0x148328200004409)])]),(39,.s 2 0x8003400012910000 0x40060004050a2 0x240080129114aa [(61,.s 2 0x800400002005082 0x5006900810000 0x82500890081540a [(36,.c 0 0x2004001902005082 0x800001000815002 0x824008902810488),(15,.ds 0x7f [(48,.dc 0x1822e83d),(23,.dc 0x1df6b9954f87d1cc560780d)])]),(35,.s 3 0x800040e002408089 0x9800119022 0x700040142b [(28,.c 0 0x800407010001021 0x403800009003 0x80000881000848a),(23,.c 0 0x800407800c00021 0x8403000408003 0x80800880080848a)]),(36,.ds 0x7e5de64927418e3328a31dc3a [(49,.s 0 0x90005054aa 0x8002810489 0x802001002815023 [(53,.ds 0x1ac [(7,.dc 0x2f8b72083f)])]),(0,.s 2 0x8000008012000488 0x24000000114022 0x200090008054ab [(32,.c 0 0x20008012110489 0x10020040a3 0x82000910080542a)])]),(32,.s 0 0x40c012518481 0x204000000044a3 0x82000810281d022 [(37,.ds 0x4b01c [(7,.dc 0x12f)]),(3,.c 1 0x404012505022 0x800408102818000 0x80000010081542b)]),(15,.s 1 0x44060004054a2 0x21408000908400 0x82f0000109010a2 [(3,.ds 0x6181f [(0,.ds 0x7 [(20,.c 0 0x8007406000100409 0x800002000005409 0x880b40800000d002)])]),(0,.ds 0x6 [(5,.c 3 0x500e000809001 0x80a00801000c020 0x80a406010001401),(50,.c 2 0x8008010808002 0x804002000105000 0x80840a00000d483)])]),(0,.ds 0x6 [(28,.dc 0x4b8e3),(20,.dc 0x64d2e28c77)])]),(5,.s 1 0x5484902814020 0x808401202441000 0x80f182b00811408 [(28,.s 1 0x804106000000429 0x801481100049000 0x1703210041409 [(35,.dc 0x4d51a),(53,.c 3 0x380310008401 0x4487100049020 0x800503200041401)]),(53,.s 3 0x802501100c41000 0x4205202458021 0x800200302819401 [(37,.s 0 0x20082002408421 0x24000100841420 0x80c080302849001 [(45,.c 2 0x200100841000 0x20002000400420 0x20080102849421)]),(43,.c 2 0x505000841000 0x280202018000 0x20205202859420),(51,.dc 0x19e5d4ba)]),(45,.s 1 0x80a400900004420 0x1481000c41400 0x80b201102859001 [(37,.c 2 0x8001200102841000 0x280040c020 0x1080900849429),(3,.s 1 0x480902814420 0x80b401000041400 0x80a280102c11009 [(15,.dc 0x1de6798e61d5b40cbf25c7b)])]),(15,.s 2 0x8007400100841000 0x4a0040c020 0x4102b00849429 [(43,.c 0 0x808420000c428 0x800180000800408 0x808502200849000)]),(0,.ds 0x5 [(49,.dc 0x18f4341e)])]),(36,.ds 0x1d96652725c1d [(56,.s 0 0x124081810414408 0x120200202000489 0x80a201312405081 [(1,.ds 0xe [(28,.dc 0x39c06)])]),(14,.s 2 0x8000201002004082 0x20060a0100910008 0x410130091440b [(18,.ds 0x97 [(16,.s 0 0x28061a0000014408 0x2002220200000489 0x808301200044083 [(32,.c 1 0x2000020100010408 0x800101000044400 0x80030030001408b)])])]),(53,.ds 0x1ad [(49,.c 1 0x22000000910400 0x800001000441402 0x820200202911083),(33,.s 1 0x2820020010100400 0x804081102c50000 0x240a0302810483 [(51,.dc 0x1de6bd9e6495a530cd29c54)]),(0,.dc 0x9620c07)]),(33,.c 0 0x280a0a0210000489 0x4000102910489 0x80c001312d50002),(0,.dc 0x9620c07)]),(14,.s 0 0x28025a2000004481 0x105400100940481 0x90530230295c000 [(51,.s 3 0x5400002950088 0x130620004c001 0x4320200918409 [(56,.dc 0x1c657087),(43,.c 2 0x700202018000 0x6000944000 0x280202958488)]),(38,.ds 0x4dc1f [(48,.ds 0x61005 [(7,.s 0 0x800004200814481 0x2100020200008481 0x2901020000958000 [(44,.dc 0x1ea598a221c76)]),(1,.c 0 0x280000420211c003 0x120202018409 0x90112000084440a)]),(32,.ds 0x105 [(1,.c 0 0x280000420211c003 0x520202018401 0x90052010084440a),(33,.c 2 0x8100404002940088 0x2010001c000 0x2100004300958409)]),(1,.dc 0x5900e)]),(1,.s 1 0x28025a2000004400 0x5400102950400 0x80430220291c003 [(56,.dc 0x77dc66595b4a8cd214770780f),(3,.ds 0x1f [(25,.c 0 0x28021a200000440b 0x302202000409 0x805200302044002)])]),(3,.c 0 0x28023a220201c001 0x8001600202018401 0x8905502100944408)]),(18,.s 2 0x8020522002000488 0x7080900050000 0x2332230004840b [(61,.s 2 0x5400902040080 0x2000204200008002 0x25302b0004840a [(16,.c 1 0x2020604000010408 0x801500300040400 0x824300a0001008a)]),(28,.s 2 0x5400900040080 0x204210008003 0x25322b0004840b [(43,.c 1 0x820106010000408 0x800480000048000 0x2070220004048a)]),(38,.ds 0x135 [(15,.s 2 0x8000400200008083 0x3004900040000 0x23120b0004840b [(43,.c 0 0x8000484000048082 0x808080200008002 0x8828500200040488)]),(33,.c 1 0x80a4a0200000402 0x21400100050408 0x82800420201008b)])]),(15,.s 0 0x2922126010501408 0x1251a0900800408 0x80f282b00809002 [(46,.c 3 0x2000284110c08009 0x80c080b00109002 0x280860420040140b),(7,.s 2 0x7080900808000 0x2000204210500081 0x263a2b00408481 [(56,.c 0 0x121206a00408401 0x80a200210008001 0x92f080910001480),(12,.ds 0x2cc67 [(45,.ds 0x16a [(48,.c 1 0x2008220010508400 0x801022000000400 0x808202000009081)])])]),(0,.c 0 0x2032621010840b 0x80a200200009003 0x92f122900801408)]),(0,.s 0 0x105204910910089 0x80820420000108b 0x90f522b00801402 [(25,.dc 0x6b58a3301d),(53,.s 0 0x808200310111083 0x2722200000483 0x92a526100801400 [(50,.dc 0x19239864)])]),(3,.ds 0x1d [(46,.c 0 0x80c480a00011402 0x2808204210401002 0x2100604110d00408)])]
private def c1_6 : Cert := .ds 0x715b625415 [(39,.s 0 0x206000c009105027 0x828008018004806 0x84f000911001801 [(29,.c 0 0x204000c020900029 0x2100080080000f 0x86b008920001006),(22,.c 0 0x6100c801420026 0x82b000801021022 0x85e00810080100c),(52,.ds 0x698c52fc8d [(0,.s 2 0x21008009804002 0x802000810100000 0x82200c80802400b [(12,.dc 0x46ce73688e1942b0780d),(5,.dc 0x11b39c2b)]),(3,.c 2 0x2003004011100008 0x800000800821020 0x280000c01890500a)]),(23,.s 0 0x825004908800026 0x280a000900820008 0x206b00800802480e [(0,.c 2 0x80f000100000800 0x20008808024026 0x82800c10880480f)]),(17,.ds 0x8a [(20,.c 0 0x2500080812000f 0x80a000100021009 0x86b008108005806),(3,.s 1 0x840000010005005 0x805008908000820 0x204f00090002102d [(1,.ds 0xf [(32,.dc 0x1ea41477)])])]),(3,.s 1 0x805004910104020 0x840008008001805 0x204f00090110102d [(1,.s 0 0x2840004811105003 0x800008808004802 0x46008109001809 [(48,.dc 0x1df6d5864f4751741c03804)])])]),(24,.s 2 0x3004019404800 0x2000020200100027 0x44084b18404807 [(52,.s 2 0x803000a01000002 0x2120120000100028 0x920104a1840400a [(43,.c 0 0x60084019004022 0x820100208004022 0x950180201100008),(0,.dc 0x16553d3338cdf1dc2f07405)]),(53,.s 0 0x2040084301500027 0x1601a0101000000 0x92a120210400007 [(11,.c 0 0x21620a0001100005 0x44004001000023 0x924104200100826),(50,.c 0 0x164120001100025 0x2040000011400001 0x2928120210400006)]),(56,.ds 0x1c638cb3 [(3,.ds 0x1cc1e [(27,.c 0 0x84e080901000001 0x140004001000009 0x90800430800000e)])]),(44,.ds 0x167 [(1,.c 0 0x200108401950000b 0x44080901000009 0x845100908004802),(3,.ds 0x1f [(2,.s 2 0x2000180009000009 0x5004910504020 0x204508090110002d [(11,.c 0 0x200508480110002d 0x2040080001000009 0x841100800000804)])])]),(3,.ds 0x1e [(14,.dc 0x1ee29873),(27,.dc 0x37c06)])]),(33,.s 2 0x117000100940008 0x2040020020424820 0x150000320d4480f [(28,.s 1 0x854004010040000 0x9210a0100020020 0x174020200060027 [(3,.c 3 0x1080310000007 0x1050a4100060028 0x90400420004000f)]),(43,.c 0 0x858080200020006 0x808000228004822 0x17000402894482c),(27,.c 0 0x2042024208020025 0x848000200000007 0x91c00410894002a),(53,.ds 0x6b9a74d8b5 [(32,.dc 0x41cea)]),(38,.ds 0x133 [(41,.c 0 0x41004300c44005 0x848000200000007 0x81902012084080a)])]),(5,.ds 0x4cc2b [(49,.s 0 0x52000028064824 0x5020400044000d 0x800204028c05829 [(53,.c 0 0x20204020c60025 0x802204000401001 0x872000000841804)]),(43,.c 2 0x20204018840008 0x800100020024820 0x86018400084580c),(0,.s 2 0x10300038000808 0x5004900860020 0x5510092084180d [(14,.c 2 0x1300000840004 0x54000100004020 0x5500410086000d),(53,.c 0 0x54100120861025 0x20304000800005 0x87c204110041800)]),(3,.ds 0x1f [(14,.dc 0x23c73)])]),(0,.s 0 0x842020920021005 0x15400000094100d 0x916204918944808 [(48,.s 0 0x50304030004809 0x80830000000100b 0x959000020941806 [(41,.c 2 0x9200010800808 0x50020020045004 0x5820401006180f),(17,.ds 0x8c [(45,.ds 0x16e [(52,.dc 0x1de6d1a561d6c3988a1d81d)])])]),(51,.c 2 0x120300808940004 0x44020020005000 0x16400480096100d),(44,.ds 0x1654c9073b40e [(28,.dc 0x1ad3888d),(53,.dc 0x775b76b9363a8a62580c)]),(53,.ds 0x6b5073980d [(11,.dc 0x6285e)]),(1,.ds 0xd [(28,.dc 0x715a56556f4dd0539c950740e),(11,.c 0 0x10602400096100b 0x800000800001003 0x944204800940808)])]),(38,.ds 0x589373a8e7 [(1,.s 2 0x3180928000000 0x2120004010d40008 0x92308090084500a [(11,.c 0 0x20430a0800041002 0x801100000041802 0x960104800900808),(41,.dc 0x14f2f896)]),(3,.ds 0x1f [(14,.c 0 0x29031a0000944004 0x151000100940004 0x858104100004008)])]),(1,.ds 0xf [(11,.c 0 0x28422a0000021802 0x805000800141002 0x165300800940808),(44,.c 2 0x20100038020008 0x2005080900540000 0x82510090016500a),(3,.c 2 0x200038500008 0x21070a0900860000 0x905200900d4500a)]),(3,.ds 0x1f [(14,.dc 0x1a7649051d816)])]
private def c1_7 : Cert := .ds 0x1c549c15 [(15,.s 2 0x8110400021000888 0x4210405007 0x116080b2000980f [(48,.c 0 0x120602140508b 0x11020400000808d 0x919000211009806),(53,.ds 0x779c16792b3a8e6 [(52,.c 3 0x2680201408083 0x10086010009000 0x810202200401083),(45,.dc 0x1df67d8b5b9072d81503405)]),(45,.ds 0x1775a92f [(1,.ds 0x1063ac0d [(49,.dc 0x63c05)])]),(37,.c 0 0x82a2140d087 0x11408010100108b 0x91c000b1000880c)]),(16,.s 0 0x105481829015800 0x100204028404889 0x80b605101401089 [(52,.s 3 0x8003405009405002 0x280a08410081 0x800205200005083 [(53,.dc 0x6b96e49067),(3,.ds 0x1f [(33,.c 2 0x8003400209000002 0x110005000404000 0x11008120801000b)])]),(53,.s 2 0x100405021000880 0x4080200410007 0x90a005300401807 [(45,.c 0 0x120280000410087 0x80a200100401083 0x92a401120001804)]),(1,.ds 0xe [(46,.c 2 0x100400121000808 0x4284808414000 0x10020430840580b),(33,.s 0 0x807080301010002 0x800005200400003 0x103085129404801 [(3,.ds 0x1e [(48,.dc 0x775c7434ea2c8841c81c03804)])])]),(33,.ds 0x10d [(49,.c 0 0x200102140008d 0x800001200410005 0x900004229014888),(32,.c 0 0x40510140008d 0x800401200410005 0x900000329014088),(2,.c 2 0x8101401021004800 0x4080208010004 0x10000522840488d)]),(2,.ds 0x16 [(24,.c 2 0x8003400101000888 0x104084808014000 0x10000510840488d)])]),(38,.s 2 0x8003480903000080 0x4210405007 0x103080b29001807 [(53,.s 2 0x110400121000880 0x84012400005 0x918080302001807 [(49,.dc 0x1de705a762935438eb0f405)]),(52,.c 2 0x8803400001005002 0x80a1a000000 0x80000421a40508b),(3,.ds 0x1d [(27,.c 0 0x80a480901001001 0x100404001001009 0x90800430800000e)])]),(24,.ds 0x1933181e [(52,.s 3 0x8803401a01000002 0x1081010404089 0x800080a0200008b [(27,.c 0 0x12483801000089 0x80000020100008b 0x910403208000002),(53,.c 2 0x20402003000080 0x802080210000000 0x820003211400003),(37,.c 0 0x110000212404089 0x800002202000081 0x91108280100000a)]),(1,.s 2 0x8800400212000800 0x7082900404000 0x807081b11000803 [(27,.c 0 0x106483901000009 0x800403001000001 0x90000030800000a),(3,.s 0 0x800403211404003 0x807080b00000002 0x107483901000809 [(25,.s 0 0x7081a03000003 0x801003001004002 0x900002302004809 [(22,.dc 0x6558f478b2)])])]),(0,.ds 0x6 [(32,.dc 0x1df705a95d52d4950f1cc05),(33,.s 1 0x12240200a004004 0x809401212000800 0x92800021900488d [(50,.c 2 0x880800021a000800 0x4403000004004 0x80840320100488d)])]),(33,.s 2 0x6480101000088 0x101003000404004 0x90f08131000080c [(27,.c 0 0x90e080208000004 0x100403008000004 0x808403301000088),(25,.c 2 0x6080103000008 0x808002200404800 0x80b08130100080c)])]),(33,.s 2 0x8808400212000880 0x21002028404006 0x82f08031800080e [(36,.s 2 0x800608010a000008 0x110001030404004 0x11608130002008f [(11,.c 0 0x126080202020089 0x1202000087 0x92000100002080e),(53,.c 2 0x14000132000080 0x80a080200020000 0x81c001302400087)]),(0,.ds 0x23405 [(49,.c 0 0x2000022a024087 0x802000202000081 0x93200000800480e),(32,.c 0 0x100402122024089 0x800400212000081 0x92000031802000e),(50,.s 2 0x8120400002020088 0x4000018004800 0x12000021802480f [(37,.dc 0x1c76bd2e388da2345e0f417)])]),(17,.ds 0x8d [(50,.s 0 0x80c002210404882 0x8808400212000804 0x812440000202008e [(27,.dc 0x77d9f655763708e0500c)])])]),(1,.s 2 0x880020001a005002 0x7080920020000 0x807483900405003 [(11,.c 2 0x8100200002000808 0x27080800020002 0x12140300002180b),(53,.c 2 0x806200102001000 0x10403030400000 0x812483100021003),(3,.s 2 0x800060300a001001 0x114000130404008 0x11548390002100b [(49,.c 0 0x112201020420009 0x80020000040500b 0x91000102a005002)])]),(3,.s 2 0x800060301a404004 0x7080900021000 0x11748312040580c [(0,.ds 0x6 [(14,.dc 0x19523c73)])]),(0,.s 2 0x8101200102020080 0x6000838004800 0x101403138025805 [(52,.c 0 0x12603802021081 0x800200012004081 0x931403018005000),(53,.dc 0x779c1679973888b1783f)])]
private def c1_8 : Cert := .s 0 0x201600c930508888 0x27000901008022 0x83100a0210058aa [(51,.s 2 0x54008211000a0 0x6000c05005 0xd008800909025 [(53,.c 2 0x8408021008080 0x804004000901020 0x80800a000c09005),(3,.ds 0x199608ed1f81d [(20,.c 2 0x1408021000008 0x4006800105000 0xe02000d00d)])]),(46,.ds 0x5dc2c03407 [(23,.ds 0x414bd05c0c [(14,.c 0 0x200040c000008027 0x800400000004001 0x81400810080c00e),(53,.ds 0x1ec649764fcb60a81403c04 [(52,.dc 0x1ea779a55d13d2fcb41f40e)])]),(53,.c 3 0x408021001807 0x201400c110508820 0x814000100009027),(2,.ds 0x17 [(24,.c 1 0x2800404010504004 0x804008900008820 0x440090100c02d)])]),(23,.s 2 0x15008020800888 0x802006900404000 0x81200892000888f [(61,.c 3 0x2500090080c006 0x1000e120008888 0x83000882000488e),(5,.s 0 0x1400c92040c828 0x806002900008020 0x83300a02080080c [(0,.s 0 0x800006020804829 0x7004900800009 0x81700a90000c804 [(53,.ds 0x6bd924bd06 [(49,.dc 0x18e)])])])]),(2,.ds 0x1ec65d8d47d0729c7205004 [(53,.ds 0xa2 [(50,.dc 0x7a9ae3107f1905d0f016),(32,.c 1 0x282000c010500000 0x8000001210080a0 0x2000a0210010a5)]),(24,.s 0 0x280000e01050c804 0x7008900008004 0x807002901004889 [(5,.c 0 0x7006901400029 0xe00040800d 0x80300811100c804)])]),(0,.s 0 0x500491010c023 0x802002000009003 0x81700a9201018a8 [(53,.ds 0x1ae318a2 [(50,.dc 0x1dd65d3e4b4c41fc640f02f),(32,.c 1 0x820006030000000 0x800008100108020 0x200061011010a3)]),(24,.s 2 0x8013008001000888 0x4004910104020 0x140089001088ab [(37,.c 1 0x810002010004808 0x805008900108020 0x150029011008ab)])])]
private def c1_9 : Cert := .ds 0x951f815 [(39,c1_8),(12,.s 2 0x8007480100001080 0x2000204010508022 0x173a212000982a [(35,.dc 0x1765a91f05806),(53,.ds 0x1ad3a815 [(11,.c 0 0x246040001010a3 0x20024a0000009085 0x28223a2000008806),(52,.ds 0x1a66283e0b807 [(43,.c 0 0x10480010109082 0x20284000008022 0x8307060000010a0)]),(0,.ds 0x7 [(5,.c 0 0x20706030000005 0x80a502000001005 0x82e204100009020)])]),(0,.ds 0x7 [(5,.c 2 0x800b604010000808 0x14002120001020 0x1c30411000982d),(2,.ds 0x17 [(45,.c 1 0x808022030100800 0x8003400100109004 0x880b60001000188d)])]),(2,.ds 0x65c16 [(32,.dc 0x1765a907)])]),(24,.s 2 0x8000404011404880 0x20070a0900100020 0x7084b1040c807 [(37,.ds 0x12e [(28,.c 0 0x21082801008027 0x800080210008007 0x835000b110000a8),(52,.c 0 0x2010080201508089 0x800082001004089 0x831002a0000c022),(53,.c 0 0x2020082001508007 0x40801000080a7 0x82c0023010008a0),(3,.c 0 0x2005080b00508027 0x800020100800f 0x80d002901104828)]),(44,.s 2 0x80050009011000a0 0x10104010404808 0x1518090010882f [(61,.c 0 0x280010400000c806 0x21000801008006 0x835100901004888),(53,.c 0 0x20184011500087 0x140800010080a3 0x83c100100008824)]),(52,.s 1 0x2010424210508020 0x8014a0800004002 0x810000a0100c0ab [(49,.c 0 0x200040015040ab 0x802000001000089 0x83200020000c022),(53,.c 0 0x20200a4011508023 0x800080200008003 0x8304202010000a0)]),(53,.s 2 0x204200011000a0 0x2000004210400007 0x260a0300108027 [(11,.c 0 0x244040011000a7 0x20024a0001008081 0x28220a0200008806)]),(3,.ds 0x1e [(14,.dc 0x1ee29873)])]),(33,.s 2 0x8017400100040088 0x2000020030504820 0x1400033044c88f [(43,.s 0 0x1048202000c086 0x2008400094800e 0x838404210940888 [(5,.dc 0x4b82a)]),(37,.s 0 0x1400232040c0a3 0x35000100948024 0x829000210940887 [(61,.c 2 0x15000100800888 0x200000222000c000 0x203000030004888e),(3,.c 0 0x14002320d4c00f 0x1000200008027 0x81d000110940828)]),(53,.s 3 0x160003200088a0 0x2020004110d48004 0x304202209408a4 [(1,.s 0 0x2802000310408003 0x10420220008803 0x832424120940800 [(50,.c 0 0x2020420000d40001 0x4400000408003 0x824000210848802)]),(0,.s 1 0x24420020940024 0x808420310008800 0x828004210940885 [(49,.c 0 0x20004200948005 0x802000200008005 0x8320000209408a0),(52,.c 0 0x800004210908021 0x20020200008001 0x830420010840080)])]),(23,.ds 0x2f83f [(38,.ds 0x133 [(41,.dc 0x77da14d9073acbf2d8731783e)])]),(38,.c 2 0x8003420020004820 0x2010004110540088 0x1002032004c8af)]),(7,.s 2 0x14322020000880 0x21004010d44004 0x331a2920948804 [(61,.dc 0x7adad69d8541cbd2547f1d815),(0,.ds 0x47c05 [(49,.c 0 0x2020400094c005 0x802200000008001 0x832000020940884),(32,.c 0 0x80012203080c005 0x20304000108005 0x820204110940080)])]),(1,.s 2 0x8021600000004002 0x2010126030500808 0x363a292000c80a [(23,.ds 0xba [(46,.s 0 0x810404820404802 0x280020080000c003 0x2014680120808809 [(53,.c 2 0x14600020000800 0x2800004100c00000 0x810480120808803)]),(63,.c 0 0x4286900c0c003 0x800200000008003 0x8140a0920800808),(0,.c 2 0x15020020800808 0x802006900004000 0x81222092000880b)]),(18,.s 1 0x2807004910040000 0x8105a2020008800 0x37722920044802 [(0,.ds 0x1c805 [(53,.c 3 0x2200110048003 0x14526120040800 0x810722020008803),(3,.c 2 0x8013522020000808 0x4004910044000 0x1432292004880b)]),(3,.ds 0x1f [(46,.c 0 0x1448083004c002 0x804080900008802 0x2810604100040808)])]),(0,.ds 0x6 [(14,.c 1 0x814006000104008 0x803520100000000 0x1672000010800b),(53,.dc 0x779a96498a5dd6d4185e03405)])]),(38,.s 3 0x23580900948004 0xa413040c828 0x821004810d4080c [(52,.ds 0x1ef [(63,.c 0 0x80018080080c021 0x100a0000008001 0x810124000d40008),(0,.c 2 0x23500800940000 0x1002401000c020 0x31020800948029)]),(0,.s 0 0x252092000c025 0x2050400094000d 0x82a004910948808 [(48,.dc 0x77d864d4be298961f01d)])]),(0,.s 0 0x652292000c025 0x1050200094000d 0x81e000910948808 [(48,.c 0 0x132002094c025 0x808300010008001 0x81900201094080c),(53,.ds 0x1af [(52,.dc 0x1de695755b12d398a22547c),(45,.s 0 0x808200130008801 0x2602000048005 0x82a422100140824 [(23,.dc 0x14a2f42a)])]),(45,.ds 0x16c41c16 [(46,.c 2 0x8600030000808 0x10000900944020 0x1820011094880d),(37,.dc 0x1a64a91f2f8a62587f0bc1c)])]),(3,.ds 0x1f [(46,.c 1 0x280c200810100028 0x80048012040c800 0x2018600030c4480c),(14,.c 0 0x8031a2000004024 0x200b280000008004 0x281c302100948008)])]
private def c1_10 : Cert := .ds 0x950540d [(16,.ds 0x2181e [(7,.ds 0x37c3a [(33,.s 3 0x5000320050085 0x20030a4108044800 0x800004208014805 [(53,.c 0 0x20220a4200050005 0x14000220010085 0x83c004120040880)]),(0,.s 0 0x80e204900010081 0x324028004881 0x82b120128044804 [(52,.c 1 0x812000800010000 0x821120008044000 0x30324008014081)]),(38,.c 2 0x104028004880 0x28020a0100010000 0x821004900054884)]),(5,.s 0 0x3e284108040028 0x18500120044808 0x820704a28014820 [(48,.c 0 0x120400005402d 0x10300220010009 0x819100220040804),(2,.ds 0x7605c07 [(11,.dc 0x6b05e),(29,.ds 0x630ea [(43,.c 0 0x8808480200050004 0x8020604000040024 0x828304220000028)])]),(0,.ds 0x1d807 [(11,.dc 0x6b05e),(29,.dc 0x630ea)])]),(33,.ds 0x17243cdf [(14,.dc 0x629824dd0d2588503c05),(0,.ds 0x6bd8a60937434eb2588503c05 [(11,.c 0 0x2700400004000f 0x800004200010009 0x821420200050806)]),(38,.ds 0x60935 [(2,.ds 0x7416 [(32,.c 0 0xa820004208010004 0x8020420028000004 0x800420320050008)])])]),(0,.s 0 0x10724020014809 0x80a200100010009 0x83b520920040806 [(50,.c 0 0x2450000005000d 0x808500000000007 0x82802000804480a),(27,.c 0 0x2724008000007 0x800500800010005 0x81820490805000a)]),(38,.s 1 0x2808084800010008 0x821000108044006 0x203852402800480e [(49,.c 0 0x822000008014006 0x30000028004806 0x812004020040808)])]),(38,.ds 0x1a74d876 [(32,.s 0 0x40013204408d 0x200041080400aa 0x82050420a000027 [(61,.c 1 0x2000404022000088 0x800500302040000 0x82010022800408e),(41,.dc 0x528e5)]),(3,.ds 0x1f [(46,.c 0 0x201048480004000d 0x200000402800402b 0x818400238044826),(33,.s 2 0x801000021a000820 0x1020020044006 0x201100420004082f [(49,.c 1 0x810000222004024 0x802000008040808 0x1200420204000f),(43,.c 0 0x800008403a004026 0x800080200000806 0x881800421a040808)]),(0,.c 2 0x801012003a000808 0x3004800044020 0x1312082004080f)]),(0,.s 0 0x8084202320048a1 0x2040400a000083 0x82b004a18040806 [(44,.c 2 0x880010001a004800 0x21000820040024 0x821104800044887),(52,.s 1 0x812420010000000 0x821004008044022 0x3042420a0040a3 [(35,.c 0 0x800002401a0000a1 0x800004802000083 0x8810400818040002)])]),(33,.dc 0x699724dd0e3b8e737c771783a)]),(33,.ds 0x10e [(32,.ds 0x1050f42b0741603806 [(53,.c 1 0x2820022010000004 0x800000320060022 0x204222220200a7)]),(50,.ds 0x1950f42b0741603806 [(53,.c 0 0x20044200020600a7 0x20402002000005 0x82c002210040882)]),(0,.s 0 0x808020230024889 0x210000080200ab 0x82b402218040826 [(25,.ds 0x3308f07414 [(52,.dc 0x1a56392e4302a)]),(52,.c 2 0x8013402000040008 0x20020018004020 0x300222080600ab)]),(3,.s 0 0x20120a202806402a 0x801040200204000c 0x880840023a004826 [(48,.c 0 0x11020222060026 0x801002000044806 0x2818002212004808)])]),(3,.ds 0x1e [(5,.s 2 0x800328081a000004 0x502020024820 0x1758290004480c [(0,.s 2 0x8014200112040008 0x2000828024820 0x1450212804482d [(48,.dc 0x779a161ceb25c761782b07417)])]),(0,.ds 0x5d56553d2d46cdf25805 [(48,.dc 0x61d665392e3ac972347317817),(1,.c 2 0x801072203a000800 0x6000900044008 0x1652212006080b)])]),(0,.s 2 0x800720091a040000 0x10522020004024 0x17522900060087 [(11,.c 0 0x23420802060087 0x46000020000a1 0x825302800040826),(53,.s 2 0x20200012040002 0x160200200200a0 0x345020200400a7 [(32,.dc 0x41ceb)])])]
private def c1_11 : Cert := .ds 0x3142d0780d [(20,.s 2 0x8000502009004880 0x4200100007 0x7182b08004807 [(53,.ds 0x775ae64d8a5955f4345d0fc16 [(32,.dc 0x5990f)]),(52,.c 2 0x8803400a01000002 0x106008104000 0x800182a0800408b),(3,.ds 0x6081d [(35,.dc 0x4d51b)])]),(16,.ds 0x86 [(7,.s 0 0x24124008414085 0x3084901400081 0x82b1a0b09004804 [(61,.c 2 0x11000101000880 0x804004a00010000 0x830100b08014884),(52,.c 2 0x803000a01010000 0x20124008404000 0x8201a0a08010081)]),(0,.s 2 0x8007400901010000 0x10124000004828 0x15120b0001080f [(53,.c 0 0x24004201010027 0x80a000300010005 0x83a520101000822),(27,.s 0 0x1452080101000d 0x80a000101000009 0x81a524108000026 [(33,.c 2 0x12400101010008 0x4024008000020 0x1002030801000f)])]),(2,.s 2 0x8003404009404800 0x20040a0100000028 0x4084b0841480c [(53,.c 0 0x2022524001400024 0x65a0100010004 0x82c080301010820),(44,.dc 0x59933)]),(33,.dc 0x629825c93543cdf30875),(38,.c 2 0x8003500001400808 0x28000a0900010000 0x82010490841482a)]),(0,.ds 0x5c07 [(11,.c 0 0x254048020000a7 0x2422003000089 0x823122a0100080e),(14,.c 2 0x8017400103000080 0x126000004028 0x1412230200008f),(33,.ds 0x4ad0f [(46,.c 0 0x1c404101000029 0x800400211000001 0x83800031800000e),(38,.s 2 0x800300401b000000 0x100201000000a8 0x801000431a00008f [(53,.c 0 0x20024211000027 0x80a000200000007 0x83a0201030000a0)])]),(38,.ds 0x133 [(49,.c 0 0x100040030000a9 0x802000001000089 0x83200000a000006),(41,.s 0 0x800002401b000089 0x2100080100008f 0x882900491a000006 [(52,.c 1 0x810024010000008 0x821000809000002 0x3002080300008b)])])]),(2,.s 2 0x8800400212000880 0x7084901000020 0x8231a2b19004804 [(22,.dc 0x765ae5392e434c62d41e),(3,.s 1 0x280e004001000028 0x8015a2100004800 0x200a52221b00480c [(35,.c 0 0x800522810000824 0x800052600a000004 0xa80800401b000808)])]),(33,.s 2 0x8006480102000088 0x21006001404022 0x82708031100082a [(27,.c 0 0x20024a6009000022 0x808004208000022 0x81c402301000088),(61,.dc 0x1a6),(41,.c 0 0x35020103004002 0x829000211000002 0x81c004312400888)]),(38,.c 2 0x8010520002000888 0x2003084911400000 0x331a090900482a)]
private def c1_12 : Cert := .ds 0x1360540e [(32,.ds 0x4142b07406 [(53,.c 2 0x800500120801000 0x2000020212110024 0x800004312c11087),(33,.c 0 0x8004201228140a1 0x2000404012100089 0x2800004318d1000e),(2,.ds 0x17 [(29,.dc 0x1ee3ac3a)])]),(52,.ds 0x69c76 [(22,.s 2 0x8023520000000008 0x4a004000a2 0x30120a028100aa [(12,.ds 0x67 [(35,.dc 0x5954d478ca2181d)])]),(0,.s 2 0x801000001a910008 0x2524000004020 0x1252020091108b [(48,.c 1 0x810120000804028 0x801000212110000 0x1010421291108b),(53,.c 2 0x12500202010000 0x800020010900020 0x810004212811083),(35,.c 1 0x10520802100028 0x80040001a810000 0x81012401081108b)]),(33,.c 2 0x8003400010910008 0x20100a0202000080 0x3000421a9140aa),(3,.ds 0x1f [(46,.c 0 0x2010404018105022 0x800000808004022 0x810480800811008)])]),(33,.ds 0x43c76 [(46,.c 0 0x202008400891402f 0x480020c10009 0x828400238404806),(0,.ds 0xbc06 [(14,.c 0 0x8080042020040a3 0x2020202000089 0x80b02000091000e),(3,.c 2 0x800b004010000808 0x20228100022 0x800423a81080f)]),(3,.s 0 0x2000024038d14828 0x308000091000c 0x80b0a0228004826 [(25,.c 1 0x2000024022004028 0x3080002400804 0x280b08420000000e)])]),(0,.ds 0x6 [(5,.ds 0x2b [(49,.c 0 0x2000400281002d 0x802000002811005 0x822000028005808),(3,.c 2 0x800010003a000808 0x1004800814020 0x150082081180d)]),(3,.s 2 0x8003520020000808 0x4812914000 0x12082291180f [(27,.c 0 0x80800480091100b 0x2524000800009 0x80a520008001006)])]),(3,.ds 0x1d81f [(46,.c 1 0x2000404030104028 0x480808c10804 0x280808481091100e)])]
private def c1_13 : Cert := .s 1 0x10000162454200540 0x42045802884b0 0x110043a60c50201b3 [(62,.s 0 0x4180122444020520 0x1000004010e14a2 0x803240d5041192 [(15,.ds 0x7e [(39,.c 0 0x400000e050008106 0x4000000441008402 0x85910015b4),(2,.dc 0x41c940bc14),(8,.s 0 0x4000002541041122 0x2041d0041100 0x100324491008022 [(10,.c 1 0x100124410000500 0x4000002540041400 0x4100322040009122)]),(32,.c 1 0x4100122400008400 0x204510040410 0x1003240110090b2)]),(39,.s 0 0x40000064810214b0 0x800005450a0420 0x8000c1d4001194 [(1,.c 1 0x8000c094000500 0x4040002180081410 0x40c000a405021102),(54,.c 2 0x1c5081010 0xc0100a0120 0x85d0001514)]),(2,.c 2 0x2001110810b0 0x801260440a0000 0x1801205450610b4),(54,.ds 0x6dd07 [(1,.ds 0x7180c [(10,.c 2 0x200110081110 0x100124000080400 0x100120500041512)])]),(32,.ds 0x107 [(1,.dc 0x719bf310942385611c0c)])]),(57,.s 0 0x240084410000407 0x2140005800810b2 0x100541a21c40015b5 [(55,.c 0 0x12001a2410000405 0x1080102040080407 0x2940005d00010b2),(17,.c 0 0x12000a0410021027 0x1054080180081087 0x2541025d0000190),(15,.ds 0x7e [(60,.c 1 0x126410000504 0x10140005800014a0 0x2141221c00091a6),(10,.c 1 0x204024410000420 0x1a2140008510 0x200102450001193)]),(60,.ds 0x1e6 [(54,.ds 0x1b7 [(5,.c 0 0x254004490001024 0x1050100080001404 0x1200100554000500)])])]),(39,.s 0 0xa411220544 0x140005812a14b0 0x940081d40091b7 [(38,.s 1 0x4455200403 0x1000000500281470 0x50008145009067 [(8,.c 0 0x100000c051001123 0x1000000441281403 0x50008510208500),(7,.c 1 0x10008410208444 0x1000000545280400 0x1000c145009085)]),(54,.c 1 0x54000580201460 0x1000008410280514 0x540081d5021107),(60,.s 3 0x1000008051028102 0x1400a1802090e0 0x10140005c10214a2 [(26,.c 0 0x8414000066 0x100000a044000002 0x10140025d0001084),(2,.c 0 0x1000002451220004 0x80008410008004 0x108400a1410090a0)])]),(55,.ds 0x1be24c65 [(2,.ds 0x15 [(24,.c 0 0x11801e2041000001 0x1000002451080005 0x1841005100000b4),(56,.c 2 0x1000202050081010 0x40c0100280080 0x1004082540001095),(37,.dc 0x5792d)]),(52,.s 2 0x102000100810b0 0x10001e2040080001 0x10101024412410b3 [(6,.c 0 0x802a00110010c3 0x1000302041080083 0x11901a24400c1000)]),(56,.s 3 0x4240190081090 0x1000002141280053 0x10040404c1001483 [(43,.c 0 0x1000824012014c2 0x80080041081082 0x1802004d0000410)]),(37,.dc 0x15e4b40e)]),(18,.ds 0x93 [(2,.ds 0x15 [(15,.c 1 0x42640500000b0 0xa0540048000 0x10043024000400b5),(17,.s 0 0x1000122440060025 0x44080500040084 0x10443c2150000081 [(4,.c 0 0x440a0500060005 0x240410000005 0x44342150040010)]),(54,.ds 0x1b5 [(60,.c 1 0x1004324044000020 0x40060144040000 0x1040340410000004)])]),(52,.s 0 0x501620540401c0 0x1050204000040083 0x1000326444020123 [(4,.c 0 0x1e0444068003 0x50102044028001 0x50206410040012),(43,.s 0 0x102044100400a2 0x10102440040140 0x3860440281e2 [(54,.c 0 0x50284000060022 0x204410000062 0x50100454040140)]),(15,.s 0 0x103640100080e2 0x1010122040008001 0x10002064400400a3 [(8,.dc 0x6996f539324b0f41f84403404)])]),(15,.ds 0x7d [(60,.ds 0x1e6531152547b [(8,.dc 0x1e76556d53932450931f42d)])]),(54,.ds 0x1b5 [(60,.c 0 0x1000244410020462 0x1044204180040002 0x441205c4060520),(17,.s 0 0x440a0500060022 0x44100140040150 0x3404d0000172 [(0,.dc 0xa806)]),(1,.s 1 0x44264094000400 0x120104040550 0x44300480000153 [(43,.c 0 0x40204490040002 0x80404040402 0x40380084000550)])])]),(52,.ds 0x69c67 [(38,.s 1 0x4455200022 0x1000080044281191 0x1101a04010091a3 [(6,.c 0 0x10400840110010c3 0x1000124044088003 0x1501a0445009080),(54,.ds 0x1b7 [(8,.c 0 0x10001a4051001103 0x1040080001281003 0x150120440200120)])]),(45,.s 0 0x110022450001160 0x1100804040a8022 0x402a2044029183 [(4,.c 3 0x200054028013 0x400a2000001010 0x40080444229003),(21,.ds 0xaf1f43f [(43,.c 2 0x280010001180 0x100002400200020 0x1000804400091a2),(60,.ds 0x1e56dc0d [(15,.c 1 0x22450201100 0x1110000400208000 0x1102220400091a2)])]),(60,.ds 0x1e5 [(7,.c 0 0x1102004100000c0 0x1000202000001080 0x1110022444029000),(54,.c 0 0x1050200010001042 0x1100200400020022 0x150020444021120)])]),(54,.s 1 0x400c0055201041 0x10000004442a0032 0x1501a0401021023 [(8,.c 2 0x1000004100a0120 0x160040280000 0x11001a0441021023)]),(56,.c 2 0x1000002041081190 0x40410280040 0x1000082455029013)]),(2,.ds 0x19415 [(17,.s 3 0x1000302110080015 0x440e01000a10b0 0x10441c2400001085 [(30,.c 0 0x1400c0410001025 0x44280000081085 0x11042004400200b0)]),(24,.s 1 0x46451000001 0x1044080500080090 0x1441a2141008085 [(5,.c 0 0x440c4410008005 0x1040182040088005 0x1000102551080020)]),(54,.ds 0x1b5 [(60,.ds 0x78dc74c907 [(45,.dc 0x715b75b94a454f4398d419c2a)]),(56,.c 0 0x100040444200005 0x44080144081001 0x144284510001014)]),(56,.dc 0x2017195b4c92d458f43509c)]),(56,.s 3 0x42801050a8083 0x46150089150 0x82445221553 [(31,.ds 0x79cff10833 [(54,.dc 0x1e46dc24),(37,.s 0 0x100002094208050 0x80090081190 0x100080405029183 [(60,.c 2 0x90001180 0x100002004208040 0x100000485029082)])]),(60,.ds 0x1e6 [(26,.c 0 0x1000246054000042 0x1100204400000002 0x144002544001080),(54,.ds 0x6dcf6 [(8,.c 0 0x1000044451221402 0x1044200041001002 0x144200500220500)])]),(54,.s 0 0x100244410220450 0x1000004450a0403 0x44284155001013 [(8,.c 2 0x200150081100 0x40444002a0002 0x40080541221503)])]),(54,.ds 0x6d465 [(17,.s 0 0x10000160450020162 0x10002004800a0032 0x110443a01c0081110 [(0,.dc 0x9b0bc04)]),(60,.ds 0x78d05 [(1,.c 0 0x1000244411200442 0x1044204180001002 0x44120585201500)]),(1,.ds 0x8c0f [(31,.dc 0x15f3f4c7)])]),(12,.ds 0x65 [(17,.c 2 0x42001900810b0 0x1e2040080140 0x41025c00211f3)])]
private def c1_14 : Cert := .s 0 0x400012104106302a 0x19010c1192 0x4000308b50002198 [(26,.s 0 0x328294000038 0x120108a04040004 0x412020189004101e [(30,.c 1 0x200854000038 0x4000001244001080 0x412020821004109c),(7,.s 0 0x4000001910001080 0x120000980040084 0x4120109284041004 [(45,.c 1 0x220014000080 0x4000021104001000 0x4120201800041084),(41,.c 0 0x4000001a14000004 0x20021010000004 0x20020b84041080)]),(32,.c 0 0x4000001104041026 0x201210041016 0x120328314000038)]),(10,.ds 0x57 [(56,.s 0 0x100001150000518 0x120201000082402 0x402020034000319a [(35,.dc 0x11e3d43e07c0d)]),(53,.c 0 0x4000001150041102 0x4020129000080402 0x203283400415b0),(8,.s 0 0x4000020940043122 0x208b100c0100 0x4000209250003402 [(44,.c 0 0x1010003422 0x4000100000083022 0x4000101900040500)]),(32,.c 1 0x128010002408 0x2003000c04b0 0x40003292000030ba)]),(31,.s 0 0x4000000a900200ba 0x120128090082018 0x120129a010630a2 [(8,.c 1 0x100128090082100 0x40000012800c3000 0x4120128a01021122)]),(56,.s 2 0x200211080084 0x9400a0118 0x400000135000111e [(13,.c 3 0x4000201101000092 0xb10020114 0x4000001250002106)]),(2,.c 0 0x40000019010610b4 0x2092100c1004 0x20328b510220b8),(53,.s 0 0x40000211000211b0 0x4000209210081000 0x20208351040192 [(44,.c 0 0x4020100001060022 0x200010110c0002 0x4000101110001190)])]
private def c1_15 : Cert := .s 1 0x1140401d4282048 0x18452e04b0 0x1140a89810225bc [(62,c1_14),(57,.s 3 0x200101014000108 0x140819000210b0 0x2140001d00830b8 [(2,.s 1 0x204021854002020 0xa01440a2098 0x120008121002108d [(53,.c 0 0x2201a0244020001 0x1012140a0005 0x2240011500010b4),(44,.c 0 0x1200081810021025 0x1000180004083005 0x204101114082098)]),(10,.s 0 0x1004080b000015b0 0x1020120240082418 0x2201a1150003188 [(1,.s 2 0x1000100210080510 0x204080900082008 0x120010130000341b [(41,.ds 0x1e152d1e [(50,.c 1 0x224020000002408 0x1000020210080510 0x22000121000310b)])]),(0,.dc 0x9804)]),(1,.s 2 0x10000100014080118 0x140809800a3000 0x1400119000301b [(60,.c 0 0x1000120a04021102 0x1200001210001002 0x214121194002108),(33,.dc 0x14b4381f),(41,.ds 0x14b [(35,.c 0 0x200001814022003 0x2000408210b 0x210021090001118)])]),(41,.s 2 0x10014000184080198 0x200000a3001 0x214001190003099 [(35,.c 1 0x10020884023000 0x1200021014082010 0x210001090001189),(33,.ds 0x10f [(13,.c 0 0x1200021210020001 0x1014000380002001 0x214001190002190)])]),(33,.s 0 0x220080244022109 0x140003840801b1 0x2340011d00020b8 [(60,.c 1 0x254022120 0x1200001044002000 0x214001390000188)]),(0,.c 0 0x220100844022109 0x101054080101 0x2340011900030b8)]),(45,.s 1 0x110021844002464 0xa01440c3181 0x11028101000159d [(21,.s 3 0x201110000198 0x1000081800201007 0x10000a014000319f [(5,.c 2 0x200150002008 0x10001800200020 0x1008114000312d),(52,.ds 0 [(53,.c 0 0x200a0040201183 0x110001000001181 0x130201050200012)])]),(60,.ds 0x1e341c97 [(1,.s 1 0x220010002448 0x100021904060400 0x110020090402300a [(8,.c 2 0x10201010000400 0x100020900060100 0x110001900043502),(52,.c 0 0x1814061042 0x1000201000041002 0x1110220804022008)]),(17,.c 2 0x110220000002088 0x940061120 0x11002115004314c)]),(53,.s 0 0x130021010061464 0x100011400c1114 0x1202201400205b3 [(26,.c 1 0x110021054040044 0x20220144000030 0x1302810000410a7),(43,.c 0 0x130201010040026 0x202800000a04a2 0x1100810400615d4)]),(1,.ds 0xf [(8,.c 0 0x2a0010022403 0x10201000083003 0x1100a1900061500),(17,.c 0 0x1100a1000063003 0x20001008300b 0x110201910040058)]),(17,.ds 0x8a [(6,.c 0 0x2200500030c9 0x2809000a0089 0x1100a1940063000)])]),(60,.ds 0x7950d1940d [(39,.s 1 0x1000000055220442 0x14001184203420 0x10140081c10231aa [(2,.c 0 0x4009814002024 0x1000001050001004 0x1000008145223088),(35,.s 1 0x10d0003062 0x10000080c0002188 0x98052215aa [(52,.dc 0x6980d)])]),(41,.ds 0x530af [(8,.c 1 0x20a10200500 0x14021180043400 0x1014000391023102)]),(8,.s 3 0x1000001051041102 0x4101a00260420 0x10001402c1223402 [(32,.c 0 0x41011203422 0x1000100200023022 0x1100101301260500)]),(44,.ds 0x1651500f [(12,.c 0 0x1000140814220446 0x1804221022 0x10141011800014ac)])]),(44,.ds 0x59405 [(43,.s 2 0x100001800050a0588 0x10000090080070 0x100810810614be [(21,.c 0 0x20181000202006 0x100010802010a2 0x301000900031bc),(13,.c 0 0x81011060486 0x10001080042026 0x101800810225f0)]),(53,.c 0 0x141014041147 0x201000052a0501 0x340011812614b6),(1,.s 0 0x14041190041043 0x18052a1403 0x14100985260518 [(13,.c 0 0x141011260443 0x14100080022401 0x14001981242112)]),(12,.c 0 0x140814220545 0x101000081125 0x140019842214b8)]),(53,.s 1 0x200600552a0460 0x140011c42c0090 0x340203810215b5 [(39,.c 0 0x9014000545 0x200010412a0407 0x340081c52211b2),(43,.s 1 0x802542a0150 0x10452c10a2 0x1200002910015f6 [(52,.c 0 0x110081015020062 0x200800452e0002 0x1300012402411b0)]),(1,.c 0 0x41215240143 0x1200202040a0501 0x134021181261412),(56,.c 0 0x20040255220141 0x100001204080505 0x1340011c1221494)]),(33,.ds 0x10f [(24,.s 0 0x140e118100009b 0x100001001082023 0x1140003900021fc [(30,.c 0 0x1140c104000200d 0x250082149 0x1100012110001f4)]),(1,.c 0 0xe1204260403 0x1140003840a2409 0x11400119024215a),(0,.ds 0x5 [(41,.c 0 0x1400118026048d 0x21004082405 0x140203940421d8)])]),(12,.s 0 0x140411900010f7 0x140a81800811b8 0xa980422050f [(30,.ds 0x3d456 [(35,.c 1 0x110048054280448 0x18442a00b0 0x1100088000215bd),(56,.dc 0x71807)]),(56,.c 0 0x1000c0814021545 0x81000281107 0x11400198422049a)]),(1,.s 0 0x41911240152 0x1140010812c200a 0x1140a8984022518 [(0,.ds 0x4 [(21,.c 0 0x9810200103 0x100021000002003 0x114028190002118),(18,.c 1 0x14060194002408 0x21804040550 0x1400098002215b)])]),(0,.ds 0x5 [(41,.c 1 0x14020984282050 0x21014042104 0x140001910a059d),(39,.c 1 0x140009c4282070 0x9054082104 0x140081910205bd)])]
private def c1_16 : Cert := .s 0 0x1941e8a00000426 0x4280412a40280062 0x431072a0d020045c [(18,.s 0 0x50800c0150040043 0x842101c0040098 0x50147a208000049f [(5,.s 0 0x5084080940040021 0x90512140040404 0x50107c209000040d [(53,.s 2 0x20250090000000 0x4512000000425 0xa07421c0040405 [(43,.c 0 0x10782200000424 0x90502010000404 0xa02002d0040020),(33,.c 0 0x4080442250000021 0x4020412040000405 0xb4000380040424)]),(33,.ds 0x10e [(43,.c 0 0x90402210000424 0x104020c0040404 0x800802d0042008),(13,.c 0 0x1014040390002425 0x5000412240000405 0x40944021c0042020)]),(13,.c 3 0x1000792010000405 0x1084090940040020 0x805421c0042405)]),(35,.ds 0x470f6 [(13,.ds 0x6e [(60,.c 1 0x105620d0002444 0x10800008c0042000 0x90722800040486)])]),(53,.ds 0x1ad [(46,.s 1 0x40844c0200000403 0x600190040410 0xa0200290000057 [(52,.c 0 0xa00c0010040043 0x90480000000003 0x30600200040010)]),(52,.c 0 0x900e0040040083 0xa0112040000043 0x303022100400d0),(33,.c 0 0x40840c01c0040083 0xa0032040000407 0x200223900404d4)]),(33,.ds 0x10e [(43,.c 0 0x482050042046 0x80080200002006 0x904022c0040498),(13,.ds 0x6d [(46,.c 1 0x4014440180040440 0x1080400210000410 0x94000390042007),(10,.c 1 0x40601100404c0 0x5000032040002410 0x4084002340042083)])]),(13,.ds 0x6e [(60,.c 1 0x105620d0002444 0x10800001c0042000 0x94722100040486)])]),(60,.s 0 0x90522a10000466 0x84240a800000aa 0x10147620c100148c [(39,.s 0 0x840089900000e8 0x9040a010000404 0x10144021c100148e [(21,.ds 0x65d764b9073fcf62b83f07c15 [(13,.ds 0x6f [(7,.c 0 0x10100020c0202004 0x90008090002004 0x108400a950000080)])]),(13,.ds 0x6e [(7,.ds 0x4b43f [(2,.dc 0x648f631c15)])])]),(57,.ds 0x1cf41cfd [(50,.c 2 0x204002040002088 0x520010000404 0x28052224000342e),(13,.c 1 0x105220d0002404 0x12000001c0002080 0x290522b000004a6)]),(21,.s 2 0x14200190000088 0x522840200000 0x10145223c000108e [(5,.dc 0x64caf1b82b),(13,.ds 0x6e [(7,.dc 0x1a765d655392e41cff3d83f)])]),(56,.ds 0x1c44100d [(33,.s 0 0x1080042251000042 0x90400200000406 0x11144021c100240c [(7,.c 2 0x2041002080 0x14040190000040 0x10140023c0002404)]),(13,.ds 0x6f [(7,.c 2 0x1000202041000080 0x14040190002040 0x10140029c0002404)])]),(32,.c 2 0x200101002088 0x562010000444 0x8052230000342e),(13,.ds 0x6f [(7,.s 0 0x84240a900000c0 0x10042020c1000080 0x1090122a41002004 [(10,.dc 0x3d457)])])]),(32,.s 0 0x40005221012004f4 0x800103010810b3 0x28076a21000140f [(56,.ds 0x1c66b92a [(13,.c 3 0x202101002015 0x40000403102000d2 0x4000412200202487),(46,.c 2 0x200111080018 0x4000440000280444 0x8040030100141f)]),(13,.s 0 0x40002401012020f3 0x732000002407 0x8052a3110004b4 [(57,.dc 0x1cc52807)]),(53,.ds 0x1ae [(46,.c 0 0x4080448210200445 0x220600000080407 0x2a0208311001032)])]),(24,.s 0 0x12056a051002045 0x80412a41080023 0x1b4128a800020be [(43,.s 3 0x804802010000a2 0x10182010000058 0x901022c008203a [(2,.c 2 0x502041080098 0x80000210080020 0x8018225000201c)]),(62,.ds 0x1f5 [(4,.c 0 0x4080422a41000002 0x1a0108a00002006 0x12052a0d1002014),(31,.c 0 0x4080402a010000a2 0x1a0138a00082022 0x120528091002088)])]),(7,.s 3 0x84298210000080 0x40101fa000200444 0x901222d0082404 [(35,.s 0 0x40002428c02030c1 0x110378080080484 0x419012a050003405 [(57,.dc 0x1cc4bcfe)]),(12,.c 2 0x110338010080404 0x42240d2040280040 0x33012a0c02014c5),(0,.c 2 0x84218210080080 0x10172000280444 0x9012a2d0002405)]),(12,.ds 0x64 [(35,.ds 0x11a0a804 [(42,.dc 0x6f9a559d1e388550b814)]),(0,.s 0 0x842400d0001073 0x3a001804008100b 0x33472a08000043c [(21,.ds 0xaf [(39,.c 0 0x8040a010001025 0x20402040201007 0xb40080d020001a),(56,.c 2 0x4210090000018 0x10412000200004 0x946000c000101f)])]),(53,.ds 0x1ae [(52,.c 2 0x10210010081030 0x572040280040 0x905aa040001032)])]),(53,.ds 0x1ae [(52,.s 3 0x1039a010080010 0x800d8200200062 0x90522240080032 [(0,.ds 0x7 [(5,.c 0 0x2a0140040200021 0x90512040080001 0x23064a210200000)])]),(0,.dc 0x195388320b404)]),(13,.ds 0x6e [(10,.s 3 0x84298a00000022 0x40001da050002041 0x4080522a40002423 [(4,.s 3 0x4000302050002011 0x84088a00000012 0x408052a240002403 [(42,.dc 0x54d1f)])]),(0,.ds 0x4 [(5,.dc 0x1554682a),(35,.ds 0x11a [(42,.dc 0x1be69567478e21b014)])])]),(0,.ds 0x4 [(5,.dc 0x1554682a),(35,.ds 0x11a [(42,.dc 0x69567478f438855)])])]
private def c1_17 : Cert := .s 2 0x200810150082108 0x40948800a10b0 0x2145261c00034bc [(26,.s 0 0x10526a14000026 0x220010a4400002a 0x2745a214000108c [(31,.s 2 0x40512004001001 0xb0a000000a2 0x40402a900010bb [(60,.c 0 0x240400a140000a2 0x1000000a84001022 0x1240522080001088)]),(4,.s 1 0x10126054000010 0x400a0344001005 0x270102a00001017 [(46,.c 2 0x14400100000010 0x84814000000 0x14080b04001017),(50,.c 0 0x260000250001007 0x40122204001005 0x224122044000012)]),(60,.ds 0x799a5 [(46,.dc 0x1771981d),(41,.dc 0x1e4739b653d1e35c6407414)]),(0,.s 0 0x54506110001085 0x512a04000027 0x274000b440010aa [(41,.c 0 0x22000421400000b 0x10020204001007 0x27402090000108c)])]),(15,.ds 0x7e [(1,.s 2 0x10d32010000500 0x1004094880001010 0x1010526280009413 [(64,.c 0 0x2000a0b00009003 0x512200001403 0x200506990008418),(32,.c 3 0x1000800310009003 0x106100008118 0x100053020000151b),(3,.ds 0x1e [(46,.c 0 0x1204080a00009003 0x100000429000100b 0x210404090008408)])]),(3,.s 1 0x4c34090001420 0x10005b0300008405 0x12049062c000102d [(52,.ds 0x6997c53932 [(35,.dc 0x1e373d6550d1f1fc05)]),(35,.ds 0x468e619c2a [(44,.c 0 0x1000904090001425 0x1000110800008405 0x200804880009028)])]),(33,.s 3 0x11000880200008105 0x10140841900000b0 0x144303800084b5 [(30,.c 2 0x108102100005b0 0x11004014040000000 0x110100802400084b5),(37,.s 2 0x1000812010000505 0x4090180000090 0x10100023800084b5 [(64,.c 0 0x200082000008405 0x90210000405 0x2000003900080b0)])]),(0,.s 2 0x10010d32000000504 0x40149100000b0 0x145229c00084b5 [(12,.ds 0x67 [(35,.s 0 0x8048900011a1 0x10532000001585 0x210d260d0008404 [(4,.dc 0x5f026)])])])]),(1,.s 2 0x4810190080118 0x105b28000a0400 0x1452618000341b [(60,.ds 0x7946e [(33,.dc 0x4cd0d)]),(64,.s 0 0x8419000301b 0x90a000a3403 0x240402b80020418 [(41,.c 0 0x20002401000300b 0x40004180083003 0x240000b90020418),(44,.dc 0x59d1d)]),(33,.ds 0x1b752d0d [(38,.c 1 0x50434210000400 0x220430100082012 0x27008020000250b),(13,.ds 0x6e [(4,.c 3 0x800310020013 0x144a2100000410 0x10422280022403)])]),(54,.dc 0x6bda6)]),(54,.ds 0x6d50d [(41,.ds 0x14b [(35,.c 2 0x10000804010080118 0x100208000a3000 0x101002409000341d),(0,.dc 0x809c969d3641cfe3986f09805)]),(44,.ds 0x69d673f46515c05 [(50,.dc 0x19323c2b),(38,.c 2 0x10110010080518 0x240014900080020 0x25018090000341d),(5,.ds 0x2b [(43,.dc 0x207725b16bda55788e1b456)])]),(0,.ds 0x5 [(52,.dc 0x6b9a1)])]),(33,.ds 0x52d0d [(46,.s 0 0x224004210002138 0x10000802100a0111 0x123048000002240d [(31,.c 0 0x1020080080022029 0x1200480000080001 0x220400290002118),(32,.dc 0x1af41805)]),(37,.dc 0x69d2e41c05),(0,.ds 0x5 [(52,.dc 0x6b9a1)])]),(0,.ds 0x5 [(41,.s 2 0x10820010080504 0x40009000a0098 0x1002418002349d [(64,.c 0 0x200020980020485 0x80083405 0x200004910003098)]),(52,.dc 0x6b9a1)])]
private def c1_18 : Cert := .s 2 0x8f801008a100 0x140109800800f8 0x144ea1c100a099 [(62,.ds 0x1c659816 [(1,.ds 0x1ad4cd2b4740d [(46,.c 2 0x120404081082008 0x910080110 0x12000cb8000a11a),(33,.c 2 0x810111080118 0x120036080082000 0x12000438100a01a)]),(33,.s 0 0x1204260d1002004 0x432141080198 0x416000038000a19c [(47,.c 2 0x800111080098 0x4000022040082020 0x404000234100a09c),(5,.c 0 0x43d000a124 0x4040412210080104 0x40604021c100a008)]),(38,.c 0 0x12012c81100a024 0x414053800008a084 0x40604009410001b8),(53,.ds 0x1ad [(46,.c 0 0x4120008180008024 0x120408001080004 0x400191008130)])]),(44,.ds 0x5995d0580d [(42,.ds 0x54d1d0b406 [(54,.c 2 0x10000100901080130 0x20040010082008 0x102000090100203f)]),(38,.ds 0x4cc36 [(35,.c 0 0x10400048010000e3 0x101011400008a007 0x5010001100a19c),(54,.c 0 0x1020184001002067 0x1050090101080003 0x7010011000215c)]),(54,.ds 0x1b5 [(1,.s 2 0x10004110900080110 0x20010090082048 0x102408098100201b [(47,.dc 0x79d7a59d1b388c61b41e)])])]),(2,.s 2 0xc12041080009 0x40549100800b0 0x40aa94100a0bd [(54,.s 1 0x44951082030 0x11200b8040082008 0x160028b0100003d [(50,.c 0 0x16402820000202d 0x40010210080005 0x1120028051002018),(47,.ds 0x5f06f [(19,.c 2 0x800151080008 0xa8800080020 0x400a834100000d),(30,.c 2 0x1000800051000010 0x88800002028 0x104008824100201d)])]),(56,.ds 0 [(60,.s 2 0x4400901008080 0x46050002008 0x1004002b4000a00c [(47,.c 2 0x800151000008 0x2a00000080 0x100000b4100a08c)]),(33,.s 2 0x449010108a080 0x56050080018 0x408234000a01d [(47,.c 2 0x800151080018 0x2200080080 0x8034100a09d)])]),(33,.ds 0x10f [(50,.c 2 0x410011080098 0x4032040082020 0x2225000a01d),(32,.c 1 0x20c66010002008 0x1000c101010800b0 0x2002230100a0ad)])]),(38,.s 0 0x400849110001b8 0x11060090941080082 0x1113002805000a11a [(46,.s 1 0x404a10000070 0x12040810008a008 0x1120088a0100207b [(8,.c 0 0x488a11000101 0x1020404001080003 0x113000c31000a122),(52,.c 2 0x400a01080070 0x11000c010080008 0x110088a0000a07b)]),(6,.s 0 0x1500a89110080c0 0x1040090941080083 0x113002c04000a00b [(33,.c 0 0x11200a401100000b 0x1050090201080083 0x17002034000a0c8)]),(33,.s 0 0x11000a401100a023 0x100009014108011b 0x15002034000a1b8 [(53,.dc 0x1ae1f43c)]),(0,.c 0 0x15002c01100a081 0x600108010800a3 0x13002894000a13a)]),(54,.s 0 0x10000c0a11000073 0x11200b800108200b 0x174028b80002078 [(47,.s 0 0x1600a8911002048 0x50080b01080030 0x13082820000203b [(60,.c 2 0x800151000008 0x100028800002060 0x110002834100200a),(30,.c 2 0x800210080070 0x120088800082000 0x120008241002079)]),(8,.s 2 0x50010190080100 0x40f8800082020 0x10500e81c1002003 [(33,.c 0 0x1060040251000003 0x400b0200080101 0x11340a01c1002122)]),(30,.c 0 0x1120048051002049 0x1044090841080001 0x174088a00002038)]),(56,.ds 0xe [(60,.ds 0x1e5 [(46,.c 1 0x114440190002048 0x400a00008100 0x1114000b8100210a),(33,.c 2 0x802051000108 0x11404018000a040 0x1140023c100a08a)]),(33,.ds 0x54d0e [(43,.s 3 0x4002110881d0 0x2008204008a008 0x208022d0002158 [(1,.s 1 0x110c02080002008 0xc80210008150 0x13000029100215a [(19,.c 2 0x20c00080080008 0x2210080140 0x2008029100010a)])]),(13,.c 0 0x114840190002043 0xc12041000003 0x1144023c1002190)])]),(1,.ds 0xe [(41,.ds 0x53406 [(33,.ds 0x10e [(13,.c 0 0x1014020181002003 0x11000800001000003 0x10014800390002150)])]),(33,.ds 0x54d0e [(43,.s 1 0xc02210000150 0x10c8008008a000 0x3000029108a152 [(3,.c 0 0x10402210088042 0x800280088002 0x10c82081000008)]),(13,.ds 0x6f [(4,.c 0 0xc40210000003 0x14000380002003 0x14c02181002010)])])]),(33,.ds 0x56d5352d0e0d82e [(13,.ds 0x1bc26 [(7,.c 1 0x14840190002040 0x10008b20c1000000 0x14022341002081)])])]
private def c1_19 : Cert := .s 3 0x10000a04094040118 0x20182040062040 0x207060d0002458 [(7,.s 0 0x301060d0042080 0x100002800480c4 0x2018224402a444 [(45,.dc 0x6bd6f4b0d61f83d0c814),(47,.c 0 0x2018204006a044 0x90001000a044 0x30802250040480)]),(2,.c 1 0x20904044022028 0xa80214008010 0x6070225004201c),(5,.s 3 0x10020182044048108 0xa84090028020 0x20e060d0040408 [(13,.s 1 0x3042c0022020 0x504820c0042000 0x50f02210040100 [(10,.ds 0x56 [(45,.c 0 0x10000202050042120 0x10040402040040100 0x40680000002420)])]),(33,.c 1 0x804214020120 0x50c82004008400 0x704022d0040508)]),(1,.s 2 0x50c00010040100 0x206080000058 0x5068408404a01a [(10,.s 1 0x20402010040448 0x580200008510 0x20b0620004011a [(13,.c 0 0x40c86000040402 0xb04000042002 0x40702210002550),(54,.c 0 0x40a84200040002 0x804010040152 0x60300210000558)]),(17,.s 2 0x902010000150 0x280080022008 0x1002030208004215a [(46,.c 0 0x30480000062002 0x20000200002142 0x10600290040158),(33,.c 0 0x10050880080060002 0x10000800210040152 0x70002290002158)]),(44,.c 1 0x900014000158 0x50880084048000 0x7010408004211a),(33,.ds 0x13343c37 [(3,.c 0 0x40482204008042 0x804214008002 0x50c06090040048),(31,.c 0 0x4048201404a002 0x2008008400a002 0x60402280040150)])]),(15,.c 1 0x10d00210000450 0x10000c82040048100 0x100303062c0040518),(33,.s 3 0x10000880204020510 0x20086010040048 0x200062c0062418 [(46,.c 0 0x30404090042048 0x20004280022418 0x10480204060510)])]
private def c1_20 : Cert := .s 3 0x14000902144042109 0x42441900400f0 0x40047360c00024b9 [(43,c1_19),(52,.s 0 0x50e440100400c3 0x50410a000600b0 0x20b26a4002203b [(8,.ds 0x7f1b845 [(53,.dc 0x1ae0b807),(60,.ds 0x1e6 [(13,.ds 0x16f4c90e2386f [(35,.c 2 0x50402010040100 0x120840020020 0x50766040042002)])])]),(26,.ds 0x798d7 [(4,.c 1 0x50466054040000 0x20020844000012 0x70702a00040003)]),(15,.ds 0x7f [(4,.s 0 0x30044810040012 0x10422040000010 0x20722a40048003 [(47,.dc 0x6957f5292a3d0e71f02503004)]),(60,.ds 0x1e6 [(47,.c 1 0x922050000048 0x1010800000040080 0x10122a400480aa)])]),(60,.c 0 0x1050400a000600e2 0x1000a44210020002 0x50f66050042088)]),(2,.s 1 0x4a64854002020 0x100013024402a011 0x40f46210068005 [(7,.s 1 0x4004022944042080 0x1000a74054002000 0x4b44b10048085 [(53,.s 2 0x4210140040080 0x54214028001 0x20122344068005 [(47,.c 0 0x4000902210008005 0x20120240028005 0x20820150060080)]),(17,.c 0 0x5000122240022005 0x4000b52050002001 0x1004a40b10040084)]),(53,.s 3 0x40e02110040014 0x4104304028031 0x40572204068005 [(30,.c 2 0xa10210000030 0x24054000040004 0x20000244068035),(62,.dc 0x6c5ae5d48b)]),(62,.ds 0x7dc8a [(3,.c 2 0xa10150040008 0x14a04028020 0x522b4406800c),(32,.ds 0x103 [(40,.c 0 0x40206210060024 0x4040112000040004 0x400030031400a000)])]),(3,.ds 0x1e [(47,.c 0 0x1000922010020025 0x1040102a00008005 0x40800b50048008),(32,.c 0 0x100036421000002d 0x1000110304028005 0x40646114068008)]),(32,.s 0 0x40e46010040005 0x1040512200060014 0x1000b0430402a031 [(41,.c 1 0x1000224204022010 0x820114042000 0x1040a00210008015)])]),(35,.s 0 0x5228000405e8 0x1004404a18b 0xf660d400a403 [(4,.s 1 0xa64894020400 0x400012004400a411 0x4040f460d004a001 [(1,.ds 0xf [(44,.c 0 0x404004080404a003 0x80409400a003 0x40904890060410)])]),(60,.ds 0x1e6 [(46,.c 1 0x440010040548 0x1000604080002400 0x20488406a12a),(41,.ds 0x53c8e [(54,.c 3 0x1000804010060102 0x200880042048 0x100022408402240a),(1,.c 1 0x224094002448 0x1000820004040500 0xa0488006a10a)]),(17,.s 0 0xa408900601a8 0x1020400421c8 0x1000b420d0002042 [(54,.c 2 0xa40090002108 0x1000100800020060 0x10003400c006200a)]),(54,.s 3 0x1000900050040100 0x244880042068 0x10003440c4002408 [(1,.c 2 0xa04084002108 0x1000140010000440 0x100030488004240a)])]),(62,.ds 0x7dc8a [(26,.dc 0x6d1743581d),(54,.c 2 0x930010020508 0x108c0040000 0x3240c006242a)]),(17,.ds 0x8a [(6,.c 0 0xb200d0002049 0xa10880020083 0x4052284006208a),(54,.dc 0x1b41181e)]),(54,.ds 0x6d01e [(8,.c 0 0x40244090002423 0x401300c0000401 0x320840042122)])]),(1,.s 3 0x4a44190042108 0x4000002304068043 0x467428402a40b [(4,.s 1 0x160214022410 0x404042210400a001 0x4044d06200060413 [(31,.c 0 0x4040402204068003 0x2012020402a003 0x60522090042010),(45,.c 3 0x400020011000a013 0x40422100060010 0x404040200404a403),(53,.s 3 0x24800100040012 0x144314028011 0x20520204068403 [(37,.c 1 0x4024042004040400 0x800114000410 0x20802210068003)])]),(44,.s 2 0x40810190040100 0x24154000020408 0x6010018406a40b [(6,.ds 0x65833 [(38,.c 0 0x100010001400a443 0x1040110100000401 0x6000410404a00a)])]),(54,.s 3 0x11000800304060103 0x4244190042048 0x100423428002240b [(53,.ds 0x1af [(50,.c 0 0x20020214020541 0x40010204000101 0x64020000060402)])])]),(15,.ds 0x7e [(37,.s 2 0x810110040188 0x4000012200000470 0x42403800485b8 [(0,.c 0 0x10000a40210048141 0x20212200008409 0x100248021800405b8)]),(3,.c 1 0x4701d0040448 0x4e34000008420 0x5004b043c0040029),(33,.ds 0x10e [(30,.c 2 0x8102100005b0 0x4004054000040040 0x40042400484b1)])]),(17,.s 1 0x20d72050002048 0x4e101800400b0 0x10243222c00220b9 [(8,.s 0 0x5000122250020121 0x20250210002100 0x50643421c0042001 [(46,.c 1 0x4024640080002020 0x400110040100 0x1020200290022121)]),(62,.c 1 0x4040c302000200a0 0xe10190040010 0x40603022d0002098),(54,.s 0 0x44a40190040060 0x60130140042008 0x1024b202c0022038 [(0,.dc 0x6d97c5b1063f0960b404)])]),(54,.ds 0 [(60,.c 3 0x4a44190040108 0x1000100300040460 0x10043642c4002408),(53,.ds 0x7c5ae [(33,.s 0 0x24864090040420 0x48101c0040150 0x4060020340000571 [(26,.c 0 0x4060044210040041 0x4040030244000001 0x240241c4040030)]),(0,.s 1 0x20264094000460 0x44030104040410 0x643041c0040121 [(47,.dc 0x17c53856)])]),(33,.s 0 0x48441d0040158 0x4834084040420 0x4040020344000539 [(13,.ds 0x6f [(10,.ds 0x55 [(62,.c 1 0x4040024240002020 0x30140042410 0x4040810210000510)])])])]),(33,.ds 0x10f [(31,.c 2 0x4102100001d0 0x20030080040028 0x20002294042159),(50,.c 1 0x24022044042028 0x1000030254002150 0x204022100405c9),(38,.ds 0x133 [(6,.c 1 0x20424010040448 0x1000430144002400 0x20004344042089)])])]
private def c1_21 : Cert := .s 3 0xb8a050008109 0x40140c81802090f0 0x145321c00015b9 [(2,.ds 0x79816 [(30,.ds 0x137438f5 [(40,.c 0 0x4104000a000090a5 0x4000214210001081 0x12020405020800c),(35,.s 2 0xa00050000009 0x48002010b0 0x10000c0400090bd [(42,.c 0 0x110004001000100d 0x1000000040009005 0x1000008400080b8)]),(3,.c 0 0x111048c4010001025 0x500008004020100d 0x14104a08240208028)]),(33,.ds 0x13743904 [(3,.c 1 0x10104c74010000020 0x40004b2100208008 0x1510480220020002d),(37,.dc 0x5552b)]),(35,.s 0 0x4100d2a000209005 0x1001388000080b4 0xe448100010b9 [(60,.ds 0x7956e5592d468e62bc650a81f [(46,.dc 0x5dc1e)])]),(38,.ds 0x137 [(3,.c 0 0x10001ac01000100d 0x5000490000201005 0x4100528100208028),(32,.c 1 0x12012c010200004 0x1000010100208030 0x41205281000090a5)]),(3,.s 0 0x50005a2000201005 0x1104090100009025 0x10476a110008028 [(47,.dc 0x1c55fd3e4a90539c7d0b41e)])]),(38,.s 1 0x4048402010a3 0x1105a8140208408 0x11012c2100015db [(60,.ds 0x1e6 [(7,.c 0 0x1000004a102014c0 0x110128a00200480 0x111012c140009000)]),(62,.c 0 0x4000404a50009022 0x120138a00008422 0x4120528140001598),(40,.c 0 0x20004250201183 0x110110200001589 0x13010094020846a),(53,.ds 0x1af [(52,.s 0 0x11012c210008170 0x1101a8000009083 0x200802502011d3 [(46,.c 3 0x8c010008103 0x10088200009070 0x10404200201013)])])]),(35,.ds 0x7c51b [(42,.c 0 0x1100040850009023 0x1010502040001403 0x1105028000085b8),(56,.s 2 0x110a10090000408 0x108002011d0 0x41100000c000959b [(46,.c 3 0x5000000010009103 0x200880208058 0x500060008000141b),(37,.dc 0x2077dde77056d4bc420f826)]),(1,.ds 0x1e76842603c07 [(31,.c 0 0x400000881020814b 0x4000532000008003 0x100052a090001118)])]),(33,.ds 0x7990e1080e [(30,.ds 0x79193510f52b47e15c360b81f [(0,.c 0 0x20840050200149 0x104810000008101 0x1340002402084b8)]),(3,.s 1 0x5000c12200200043 0x110cb0100008420 0x111006029000042b [(50,.dc 0x19753054)]),(37,.c 2 0x148101900001b0 0x40000d2000208042 0x10140c03800084b3)]),(1,.ds 0x7986607c0e [(44,.c 2 0x10910010000518 0x4004050180208040 0x1418018000941b),(8,.ds 0x16e19c42 [(37,.c 2 0x14010190001100 0x400025a000208002 0x10142c8180009403)]),(37,.ds 0x12b [(42,.dc 0x15541057)])]),(56,.ds 0 [(60,.dc 0x79da16596e4bd043f8f71083e)])]
private def c1_22 : Cert := .s 2 0x120b180100a0008 0x140f01800810b0 0x134108b800211fc [(46,.s 2 0x400210080144 0x50000808000a1023 0x50042c029000314f [(4,.ds 0x6956e56d3e4146f09417 [(42,.c 0 0x120040210003007 0x10400200001007 0x130400900022010),(62,.c 0 0x4020408800023006 0x120008180002006 0x4100600390001010)]),(52,.dc 0x6b53d),(39,.c 0 0x4000408810001165 0x50204000000a1003 0x102400819002210e),(32,.c 2 0x1004001000a0008 0x20240010082062 0x12020030002312f)]),(30,.s 2 0x4a10010080144 0x10090a000a10b0 0x40100002500031fd [(42,.c 1 0x50040250003004 0x11200008400a2030 0x170000a000211ad),(39,.ds 0x6d9a64f8e223c65108330ac1f [(50,.c 0 0x640080000030a9 0x400000100811c5 0x102000805002215c)]),(56,.ds 0 [(60,.c 3 0x1040800210001144 0x1004200800020088 0x442002400030cc),(54,.dc 0x1b709817)]),(54,.ds 0x1b709817 [(5,.c 2 0x4a90010082008 0x110200108400a0020 0x1102408024000310d)])]),(37,.s 2 0x4a50090082108 0x5000092000081047 0x10042c09800230bf [(39,.c 2 0x14800190080198 0x200088000a0062 0x3400a18002309f),(52,.dc 0x6b90d),(33,.ds 0x10d [(32,.c 2 0x8101100a01b0 0x4000052000082048 0x10000403000220bf)])]),(13,.s 0 0x41141e8010002154 0x110b38080002005 0xa00a900201f3 [(60,.s 2 0x4a00a000200a2 0x100168010000144 0x110128b800221a6 [(54,.s 2 0x40800a10000144 0x114020180020020 0x154248b80002066 [(44,.c 2 0x14800190002100 0x1000140000000044 0x1014100980022026)])]),(32,.c 2 0x10000810100020130 0x100178010002044 0x1003283000220b7),(54,.ds 0x1b7 [(47,.c 0 0x110928010002047 0x4040880000000003 0x41501a8a00022034)])]),(1,.s 2 0xa10910080150 0x1241f80000a0008 0x1120128b0002115b [(31,.c 0 0x160128090021009 0x5040090080081003 0x51201a8a0002015a),(54,.ds 0 [(64,.c 0 0x10036821002000b 0x40290a00080003 0x1401a8900021058)])]),(0,.s 0 0x40040b100011d5 0x44a10280081025 0x124b289800201b8 [(52,.c 2 0xa10810080070 0x1201780000a0008 0x120108a000211f9)]),(54,.ds 0x1b5 [(8,.c 2 0x318210080100 0x1200f08000a0020 0x174308b80021020)])]
private def c1_23 : Cert := .s 0 0x41504288002014c5 0x4040e54090081081 0x110b6e0d000051c [(26,.s 0 0x1002448940000f8 0x5100010844001023 0x50107260c000109f [(39,.ds 0x6d53d4bc0c [(46,.c 0 0x1000008804001067 0x5010400000001007 0x401040c094000018)]),(54,.s 3 0x1000354094000018 0x1000010800001077 0x2640d000100f [(56,.c 0 0x5100040854001043 0x5050010040001007 0x15020488400001c)])]),(5,.s 2 0x4000d12050280100 0x50018800080424 0x405074e0c020240c [(0,.ds 0x5 [(42,.dc 0x685573d46715816),(12,.c 0 0xd02840201121 0xa14090081109 0x5070e0d020040c)]),(12,.ds 0x65 [(45,.dc 0x5dd6a1141e),(3,.c 0 0x50c06880201424 0x15050512040080404 0x1500094c0d0001028)])]),(60,.ds 0x1e5 [(8,.s 1 0x400448d0202400 0x10104220c0003000 0x15052a800201500 [(45,.c 2 0x40402010200500 0x20840003000 0x1040622040203402),(1,.ds 0x1b75340e [(10,.c 0 0x1040446010001402 0x1100128000003002 0x14052a800002500)])]),(3,.dc 0x1e4715b65d94d4f52e3d00c),(1,.c 0 0x1000a44890201042 0x1100128000003002 0x150f6e090002400),(13,.dc 0x1b854)]),(1,.ds 0x1b00c [(46,.s 0 0x24481020215a 0x110244080082402 0x4110400090001519 [(39,.c 0 0x4000408810200141 0x4000404000083003 0x1000c09000351a)]),(54,.ds 0x1b6 [(41,.c 2 0x800090080518 0x10000020800281040 0x1000022408000341b),(56,.c 2 0x810090080518 0x4040050800281040 0x404024408000341b)])]),(13,.ds 0x6e [(10,.ds 0x54 [(62,.s 2 0xb30050002000 0x10001e000000100 0x100128840002590 [(46,.c 0 0x4000400800000510 0x204810000110 0x10060c010002400)])])])]
private def c1_24 : Cert := .s 2 0xf32010080404 0x4000054000283062 0x5261000035be [(26,.s 0 0x400024621400004b 0x120138204000007 0x12036c1100010bc [(46,.s 0 0x12024c114000028 0x5100000304000023 0x502060820000104f [(4,.c 0 0x402044c010001007 0x4100400104001001 0x120208304000016)]),(60,.s 0 0x10036c014000068 0x140128104000080 0x104024431000108e [(37,.dc 0x4a82f)]),(54,.ds 0x1b554826 [(5,.dc 0x7ddb46b9664f932388d519014)])]),(39,.ds 0x1b64f92b [(46,.c 1 0x20404000202468 0x408110280514 0x502000c01000310f),(0,.ds 0x7 [(5,.dc 0x4bcad1082b)])]),(33,.s 3 0x8003100801b2 0x4000046100282059 0x4362000024ab [(2,.s 0 0x5040446210200005 0x1120030200082025 0x41604221002020b8 [(47,.c 2 0x800110080098 0x4120022000282020 0x11200203000020bd)]),(54,.ds 0x1c76d806 [(5,.c 2 0x810110082108 0x4000054000280020 0x40004300002429),(1,.s 0 0x5040044210200403 0x512003020008200b 0x160020100202558 [(47,.c 1 0x120820010002048 0x40800100280410 0x516002020020240b)])]),(56,.ds 0 [(60,.ds 0x1e6 [(7,.dc 0x1554ac6d1583f)])])]),(56,.ds 0x6d806 [(60,.ds 0x1e7 [(13,.dc 0x1e171d6d4d5071080d)])]),(54,.ds 0x6d806 [(41,.s 3 0x20a04110082118 0x5000000100281057 0x102022400000340f [(64,.c 0 0x40020100203047 0x204010083007 0x40204110200458)]),(44,.ds 0x167194420b41f [(1,.dc 0x1b75993541c6d0981e03405),(38,.c 0 0x5020104000202465 0x1040110100081405 0x60004110003138)])]),(0,.ds 0x6 [(41,.c 0 0x20a04010200443 0xa24000083007 0x2002010020359c)])]
private def c1_25 : Cert := .s 2 0x11000810204081103 0x4120178000280444 0x112032c29000141f [(50,.s 1 0x4000054283062 0x1100138044280118 0x14412820000352f [(53,.c 0 0x140128214000545 0x60010240280407 0x124128044201132)]),(43,.ds 0x5786e [(5,.ds 0xaf0ac16 [(33,.c 1 0x200040c4282028 0x880014280100 0x708002d000250c),(30,.c 2 0x20a00010280408 0x10000004044080120 0x1002008004420350c)]),(30,.s 2 0xa04014080118 0x50080200080404 0x5020425000345c [(21,.c 3 0x50880210001104 0x284000200018 0x5020424000301c)]),(33,.c 2 0x804094080118 0x50000200280440 0x5008429000241e)]),(5,.s 2 0x50818204080504 0x4000010040083021 0x405024c2d000340d [(21,.dc 0x5a9654dcff3d4e22ac450bc05),(44,.c 2 0x10000854014080108 0x1020110000080420 0x102014409000340d)]),(13,.ds 0x6f [(10,.s 3 0x1040018210000510 0x5000a54000000053 0x40a2c240002403 [(44,.c 0 0x4040044010002043 0x10000814000002103 0x15040900000000510)]),(30,.c 2 0x1000a14010000110 0x4040058200200044 0x104020c240002015)]),(30,.c 2 0xa14014080118 0x4050058200280444 0x105020c25000141d)]
private def c1_26 : Cert := .s 2 0x108102100805b0 0x40004f2040280040 0x41144062c02024f8 [(26,.s 0 0x11040e0204000027 0x4100432044000060 0x50004062d000005f [(7,.c 1 0x1140640d4000000 0x10200b2044000044 0x41340022800000c5),(52,.c 1 0x10462050000058 0x11204b4040000020 0x13000620400003b),(53,.c 0 0x41240c40c4000023 0x432044000007 0x120426290000074)]),(2,.s 2 0x8f0010082008 0x40040160002800b0 0x10040e42000020bd [(46,.c 0 0x51240c0200002025 0x1000400200280005 0x120404010202038),(30,.ds 0x54cf6 [(43,.c 0 0x100884010002024 0x80200082094 0x1208042402000b8)])]),(1,.s 2 0x4854090082108 0x4010432000280440 0x101446628000240b [(43,.ds 0x56cad [(4,.c 1 0x10c02010000410 0x120c84080002000 0x130006280202412),(6,.c 0 0x10c86000000402 0x804210080042 0x130402290002448)]),(4,.ds 0x54c26 [(13,.c 0 0x4104844080202003 0x10422000002403 0x114c26290000410)])]),(0,.ds 0x70405 [(50,.c 0 0x204220402024c9 0x1044100000804a1 0x124022250002138)])]
private def c1_27 : Cert := .s 1 0x2000a16480004640 0x18500040f98 0x2000a04b8000899e [(30,.s 1 0x220810c41044040 0x10818400008c98 0x2230000241041d9c [(45,.c 0 0x2020000c40845144 0x20210c00848004 0x1020004000ddd8),(23,.s 2 0x10000810040804110 0x201001c000000c88 0x10008a4000ccdc [(34,.c 0 0x2200004440808044 0x8400804144 0x21000804000cd90)]),(38,.c 0 0x223000ce01048004 0x1001824000d144 0x220000c41045dd8)]),(44,.s 0 0x1010090000c9dc 0x230110401048006 0x222080458104199a [(10,.c 0 0x2000804400045192 0x200810d00048042 0x22010090000d5d8),(9,.ds 0x4e [(7,.dc 0x6b91641c3f),(32,.c 1 0x2000914400000218 0x220810501048200 0x22010000104515c)])]),(46,.s 1 0x400901845440 0x408200008f10 0x2000204381841b18 [(2,.s 0 0x202020ca0000820c 0xb01849004 0x220608101845a08 [(4,.ds 0x27 [(18,.c 0 0x2000404900048004 0x20400000044004 0x20200b0000ca10)])]),(52,.s 0 0x200020c20080831a 0x220208a0000c042 0x230400800845358 [(24,.c 0 0x2020404801004042 0x30008a01008002 0x1040820000c358)]),(57,.s 1 0x2000404000000f18 0x400180809400 0x220000980805b1a [(33,.dc 0x4381f)]),(53,.c 1 0x2000404200000f50 0x408180849400 0x20200381841b52),(1,.s 1 0x2000604880004448 0x400101841c10 0x200020c28184900a [(8,.ds 0x47 [(24,.c 0 0x200000ca8000c002 0x408201008002 0x2000404181000900)])])]),(24,.s 0 0x201080e28000c044 0x1001830000899c 0x2020804d8100099a [(9,.ds 0x6b1a54f51c4510d31c7d13015 [(8,.c 0 0x2000ee01004300 0x2000018200000300 0x2030000d81008000)])]),(52,.s 0 0x2000a0620084d040 0x2220210e00008202 0x230804c0084129a [(8,.dc 0x13d4c846),(39,.dc 0x7b93c2fc0c)]),(23,.s 0 0x2000a0e28000c002 0x21830000899a 0x2020804d808009dc [(10,.ds 0x7313243856 [(47,.c 2 0x2000800000800408 0x29000040d0 0x2000008b0000849a)]),(57,.c 0 0x2220006e0000c006 0x220810c80800002 0x200080038080899c)]),(12,.s 0 0x2020806c80001444 0x2200a1c080009002 0x220208d00008d9e [(9,.ds 0x4e [(2,.c 0 0x2000806c00008004 0x10900009094 0x2220a08500001298)])]),(53,.ds 0x1cd6b53d43d032547b [(2,.c 0 0x2000a06200008204 0x2220018200048004 0x220a08100040a90)]),(57,.c 0 0x2200006e0000c406 0x200810800008b02 0x2000800780000f9c)]
private def c1_28 : Cert := .s 0 0x2080100e00014c44 0x20100107808c1404 0x2b0308180847808 [(9,.s 0 0x230002d800002d8 0x220118c00086204 0x209010838000709c [(45,.c 2 0x610000080298 0x10012100087040 0x30200d0004321c),(18,.c 0 0x20a0102a00006244 0x20512400046044 0x90400f80040298),(46,.c 2 0x10400101080018 0x80008a00084240 0x209000838000321c),(24,.c 0 0x20a010a200006244 0x20112c01086044 0x90008f81000298)]),(25,.s 0 0x900008c2045046 0x10318282000804 0x2080308641041c0a [(32,.s 2 0x318202000404 0x220012400044048 0x22010870104141c [(1,.ds 0xf [(3,.dc 0x1cd19c1d)])]),(57,.s 0 0x2230000c82000004 0x10112082000c1c 0x2a0102c40005c1a [(33,.c 0 0x2200020c2004006 0x22a0010240004002 0x2090000282000c1c)]),(53,.s 0 0x2020208282000404 0x31a202000850 0xa01020c0041c56 [(24,.c 0 0x20300000c3000006 0xa0018241000002 0x9010a282000854),(52,.dc 0x6916e)]),(4,.ds 0x27 [(39,.c 1 0x2010000482000404 0xa0c3001810 0x90002c41005416),(37,.c 2 0x10200202000c10 0x2080005004 0x10000e81045c16)]),(37,.ds 0x12a [(35,.c 1 0x2000200883000048 0x1001a082000c04 0x209020200104140e)])]),(30,.s 0 0x2230000040006c98 0x220010e40096044 0x90000e00851cdc [(24,.c 0 0x2080008c00016844 0x2010010600082094 0xb0008241004898),(39,.c 0 0x20a0008040007004 0x20008c00896044 0x90000c40811cd8),(45,.c 0 0x20a0000c40851044 0x20210c00896044 0x90200040047c98)]),(46,.s 1 0x10400880814444 0x2206081000c2408 0x22b020828081300c [(24,.c 2 0x10400101080818 0x20000880096040 0x3000838000681e),(11,.s 2 0x4000808c1004 0x220008800092048 0x22020828084381c [(1,.ds 0xf [(3,.dc 0x1cd43c1d)])]),(4,.c 1 0x10400880851404 0x2080400300000410 0x22b0208280847006),(1,.dc 0x780f)]),(24,.ds 0x438c41d43f09c1c0540d [(37,.c 0 0x2020002c81006046 0xa0018e01080002 0x209000838000289c)]),(7,.ds 0x3f [(23,.ds 0x4a91e2f872 [(11,.dc 0x1cf6bd1f45d0d3f06c1743d)]),(37,.ds 0x12a [(35,.c 0 0x2080002800043044 0x20021a000083844 0x290208880040c80)])]),(4,.ds 0x9c0d [(18,.s 1 0x2000002680010404 0x20300180006c10 0x20a0300e00046006 [(52,.c 0 0x20202c00056002 0x20a0200000006002 0x2090100e00040010)]),(37,.ds 0x12a [(35,.c 0 0x200208880803006 0x2280208000002002 0x2090002080801c14)])]),(37,.ds 0x12a [(35,.c 0 0x200208880843046 0x2280218000082002 0x2090002080841c0c),(1,.c 0 0x22020a180847042 0x22a0218200086002 0x2090000780841c08)]),(1,.c 0 0x230208980857042 0x2a0318200086802 0x2090100780841c08)]
private def c1_29 : Cert := .s 0 0x2020506c41004042 0x20018e03090202 0x50a342014bd8 [(47,.s 1 0x50808a00004ac0 0x2000800100082214 0x207000a24100288c [(25,.ds 0x7b9a75f9674fd0f3305b [(1,.ds 0x12a4740d [(3,.c 0 0x802902004042 0x10908200000802 0x2010108b03000808)])]),(16,.s 0 0x10108b010108d8 0x2000010108609e 0x2030908200006806 [(30,.dc 0x3d03e)]),(1,.ds 0x4a91d07c0d [(44,.c 0 0x60000901006042 0x2020800000086002 0x2050900901000818)]),(44,.c 0 0x2020900000006244 0x60100801086044 0x50800901000a98)]),(31,.ds 0x3f45e [(13,.c 0 0x40408a01010282 0x2000018280002202 0x20405020810029d0),(8,.c 0 0x2060000c83010002 0x20512c01084002 0x4050a282014b00),(54,.c 0 0x10060008880004202 0x10020118200080a52 0x2040100681000858)]),(13,.s 0 0x200000ca00012356 0x50018100002886 0x50402b41010bd0 [(44,.dc 0x5900d)]),(2,.s 0 0x204050e242014004 0x4001830209089c 0x20502d41004898 [(9,.c 0 0x202010ce00004204 0x6051a000084004 0x40402f01000298)]),(52,.c 0 0x207000ce03000082 0x20512c41084042 0x5050a2420143d8),(54,.c 0 0x206000c901004002 0x20018600084a42 0x40100f41000b58)]
private def c1_30 : Cert := .s 3 0x80818204828903 0x5041b000000c64 0xd04032c40a8407 [(38,.s 2 0x10200888144 0x18014100080830 0x58400300008cd5 [(1,.c 0 0x22000c204008003 0x50410204088c03 0x270408100800d50),(26,.s 0 0x3800c200800864 0x604100008000c5 0x58408344000881 [(4,.c 3 0x40400100800815 0x1800c300000810 0x58408244000005),(57,.c 0 0x20004204800025 0x208010344000001 0x278400140800884)]),(30,.c 0 0x4000c200808105 0x220010040880145 0x270008240008cf0),(39,.dc 0x1a64f837)]),(7,.s 2 0x10210080080484 0x80121440a8040 0x988011c4828405 [(11,.s 0 0x80208244028881 0x20021b2000808c0 0x2a00030c4808045 [(47,.c 0 0x20002240028045 0x800200888005 0x220808040820880)]),(39,.c 0 0x9080b0008004c1 0xa0801080880005 0x380081c4028484),(33,.ds 0x10e [(31,.c 0 0x20000080800081 0x2000130800800c1 0x2a8003204828040)])]),(4,.ds 0x41024 [(45,.ds 0x16e3548b [(51,.c 0 0xa0000004828001 0xc0403004028405 0x68603000800414),(55,.c 1 0x10402000800404 0x20600100000c10 0xb0200040800007)]),(51,.dc 0x19e4f807),(39,.ds 0x13e [(0,.ds 0x7 [(52,.s 1 0x50c0a000008000 0x20c00000800010 0xf0008044828003 [(36,.dc 0x494f43508a)])])])]),(45,.c 0 0x20200000828067 0x88210144088103 0xf8403144800d44),(32,.dc 0x5153e41007),(51,.dc 0x67807)]
private def d1_0_ch0 : List (Nat × Nat × Cert) := [(30,0x40000200,c1_1),(13,0x400002000,c1_3),(10,0x80000400,c1_5),(54,0x40000000000000,c1_6)]
private def d1_0_ch1 : List (Nat × Nat × Cert) := [(56,0x100000000000000,c1_7),(15,0x1000008000,c1_9),(18,0x8000040000,c1_10),(24,0x200001000000,c1_11),(38,0x4000020000,c1_12),(1,0x2,.s 2 0x50203a404800 0x20070a0900910000 0x805502b20d15802 [(52,.ds 0x7e9af [(0,.ds 0x6 [(14,.c 0 0x10122202914009 0x80010000080000b 0x8813400202110002),(3,.ds 0x1e [(46,.c 0 0x10400010911009 0x800000a00800009 0x810400a08001002)])]),(3,.ds 0x1e [(46,.c 0 0x2010400018505002 0x800000a08004002 0x810480a00811008),(14,.c 0 0x20030a0202110002 0x801002000004002 0x810102202914008)])]),(0,.s 2 0x8003522028004800 0x4000912910000 0x4122b2a805803 [(53,.dc 0x1df64d8f5d8e2328ba),(3,.ds 0x1e [(27,.c 0 0x804402900911001 0x2522000001009 0x80212030880000a),(14,.dc 0xa721c73)])]),(3,.ds 0x1e [(14,.c 1 0x20060a0002910008 0x1502102104000 0x80450220081400a),(46,.c 0 0x2800400a10501002 0x800000a28000802 0x4480128811808)])]),(33,0x200001000,.ds 0x43815 [(32,.s 2 0x802042000a0000a0 0x2000000230404005 0x202002030891002d [(37,.c 0 0x28000003029000a1 0x232400089 0x820002138c0400c)]),(50,.s 0 0x2808022218404824 0x808400212000881 0x440200ad1408d [(53,.dc 0x1ae334b7)]),(0,.s 2 0x8003400012910004 0x22228004820 0x23a9108ad [(53,.dc 0x1ae69d75388cd),(52,.ds 0x1a6 [(28,.dc 0x39c2e)])]),(3,.s 2 0x8003480000800008 0x2010020202110024 0x1008023ad1480c [(37,.c 0 0x818002232d04804 0x1100000a900024 0x2809080218000828)])]),(2,0x4,.ds 0x15 [(0,.ds 0x64d4f07806 [(32,.c 0 0x4201229140a9 0x800400012000081 0x82010211891000c),(5,.c 2 0x8003400030000808 0x24102808004020 0x2010203a81480d)]),(3,.c 2 0x8003502020000808 0x20040a0902910020 0x418293ac1480c)]),(3,0x8,.s 2 0x800050203a404800 0x20070a0900000020 0x17582920d14808 [(0,.ds 0x28c05 [(52,.c 1 0x10522802104020 0x80300001a100000 0x812522010810009)])]),(0,0x1,.s 0 0x80e4008121000a1 0x10400102810081 0x81a122138814800 [(48,.c 0 0x10200229140a1 0x808000012000081 0x819102010910800),(53,.ds 0x1ad3a8a7 [(11,.dc 0x775ae65d8a5292a2982e)])])]
private def d1_0 : D1Cert := .o 2 0x801420019a0010a0 0x20025a2020424800 0x35502da0d15aa0 (d1_0_ch0 ++ d1_0_ch1)
private def d1_1_ch0 : List (Nat × Cert) := [(34,c1_13),(36,c1_15),(55,c1_16),(57,c1_17),(24,c1_18)]
private def d1_1_ch1 : List (Nat × Cert) := [(18,c1_20),(15,c1_21),(17,c1_22),(35,c1_23),(32,c1_24),(54,c1_25),(33,c1_26),(56,.ds 0x1e4 [(0,.s 2 0xc12050081101 0x4254000282042 0x146460c000349b [(26,.c 0 0x120040054000043 0x10412044001007 0x13460608000109c),(2,.c 0 0x120442040203005 0xc12050081001 0x124a0401000209c)]),(1,.s 3 0x1000a54094080118 0x5004092000283052 0x46c409000340a [(52,.ds 0 [(53,.c 2 0xa14014080110 0x10452000280040 0x10686010001012)])]),(12,.ds 0x66 [(10,.c 2 0x4000c12050081140 0x1004254000080010 0x50006820400014d8)])]),(5,.ds 0x2f [(0,.ds 0x1af6859355d332b46f0ac06 [(12,.s 2 0xa50094080108 0x1411c000080424 0x1074a0d000140d [(21,.c 0 0x24b060c0200029 0x10e10080001005 0x3051a05020110c)])]),(3,.c 1 0x40042c8054200008 0x10008140c4281020 0x10f0e09000142c),(12,.ds 0x67 [(45,.ds 0x16a [(8,.c 0 0x1020280010001100 0x4000492040281100 0x5030602040200420)])])]),(12,.s 2 0x14000c12044081101 0x42540900800d8 0x401472e0c000149d [(43,.s 2 0x10010800084080598 0x506050280040 0x105820c02014de [(45,.s 0 0x104820002014c6 0x10000080044081182 0x1001060205400051c [(53,.c 1 0x542811d0 0x10482044280404 0x30602000001596)])]),(21,.ds 0x805755a9664b4e22ac651181e [(39,.c 3 0x808010001107 0x1400e080000098 0x144000c020109f),(1,.c 2 0x4a14090000118 0x10532000200000 0x1472608000101b)]),(1,.s 2 0x10004a14084080118 0x10572010080440 0x501472608000141b [(39,.s 2 0x808014080500 0x4014002080080058 0x1400c08400141b [(46,.s 0 0x15000008014001143 0x500400408008101b 0x1001440c084000518 [(53,.c 2 0x4004084081110 0x20008010080042 0x2440c080001413)])])])]),(1,.s 2 0x890014082103 0x4010572000280440 0x147a608400241b [(39,.ds 0x13e [(0,.ds 0x7 [(52,.c 0 0x20808004202143 0x10c02004080101 0x3040e01000201a)])])]),(0,.ds 0x6 [(41,.c 0 0x20800014200541 0x10820004082105 0x3422408020249c),(52,.c 0 0x20b4c014002101 0xc12044280141 0x3070a0402020d8)])]
private def d1_1 : D1Cert := .plain (.s 3 0x10dba010000504 0x40042dc0802000d8 0x147260c408249c (d1_1_ch0 ++ d1_1_ch1))
private def d1_2 : D1Cert := .o 1 0x20500040860a2404 0x81060c2998 0x50c11580000d9c [(15,0x1000008000,c1_27),(55,0x80000000000000,c1_28),(24,0x200001000000,c1_29),(23,0x100000800000,.s 0 0x2000004f0082011e 0x200412140884158 0x250402ec00044c6 [(47,.s 0 0x2050008b00820454 0x220002940882058 0x27080a240006c0c [(7,.c 1 0x2010808200020c80 0x200802140086000 0x23000aa40806cc4),(1,.dc 0x1780d)]),(26,.s 0 0x2030004d008008dc 0x220412c40804044 0x21040a34400489a [(31,.dc 0x1b73f85f),(54,.ds 0x1b7 [(30,.c 1 0x2010004444800008 0x220018044004810 0x270008e0080404c)])]),(13,.s 0 0x205000c280022c84 0x2000010980802154 0x25040ab40800dd0 [(1,.c 0 0x225040e000022c02 0x200018180802002 0x50402b80800d50)]),(53,.ds 0x6b13d435063f05e1183e09815 [(1,.c 0 0x227040e000020c02 0x220018180880002 0x50402380800d50)]),(11,.ds 0x4f45d [(31,.dc 0x1b73f045)]),(39,.ds 0x13d [(31,.dc 0x1b73f045)])]),(9,0x40000200,.s 1 0x222081c400022208 0x810f000c0390 0x26040aa000071dc [(26,.s 0 0x223000c180000298 0x26041a000005244 0x50402b840050dc [(34,.c 0 0x205000e004044004 0x250008400040244 0x22000005840012d0),(18,.c 0 0x2050402a04044044 0x70416000040204 0x2020004384000298)]),(31,.ds 0xfe [(39,.c 1 0x20404020800a7040 0x20008c80082200 0x60402c000053d8),(57,.c 0 0x2220000c80022208 0x260412400084208 0x2040402280007190)]),(52,.s 0 0x222000ce00026240 0x10e000803d8 0x27040a000047198 [(47,.c 0 0x2220002a00022258 0x27000a0000c2088 0x50808a000452d0)])]),(16,0x2000010000,.s 0 0x222080c880017042 0x2010814680081404 0x230008700006d9e [(26,.s 0 0x200041c204005006 0x1000830400089a 0x230410d000158dc [(31,.s 0 0x22000082040108c8 0x2020010e04040002 0x220008c8004589a [(46,.ds 0x1764fd1a [(3,.dc 0x7b5cf4f0961dc6617c370740c)])]),(18,.c 0 0x20404c00054046 0x2020014204004002 0x201040070404089c)]),(18,.s 1 0x2010c14480000488 0x20c10500046006 0x30000a800165de [(11,.c 0 0x2020c10400002806 0x20000e00012156 0xc14a800509d8)]),(46,.ds 0x177 [(33,.c 0 0x2220404000006406 0x220000200086942 0x10400380010d5c)])]),(53,0x20000000000000,.s 0 0x226040c002060046 0x2200182000c0c92 0x50400382001cd4 [(8,.dc 0x1a6435073fccf27c5e15845),(26,.dc 0x1ce6bd0c350971783d09417),(47,.c 0 0x2240800102061042 0x208080000c1006 0x270008302000cd4)]),(12,0x200001000,.s 0 0x2200c04c80021040 0x2000814180081998 0x250408500000ddc [(26,.c 1 0x2010004184000098 0x40418004001844 0x250400d800010de),(25,.s 1 0x2010804480020418 0x200818d02000800 0x21000098200155c [(1,.ds 0xdc0d [(8,.c 0 0x221001cc00020c02 0x200000d82000002 0x10018182001d00)])]),(1,.ds 0xe [(46,.c 0 0x210408800020c02 0x200008100081152 0x2010404180001d58),(6,.dc 0x23832)])]),(14,0x800004000,.s 1 0x2010c14480020418 0x240c185020c0080 0x2500080820045dc [(26,.c 0 0x204040c004004046 0x200018404040002 0x2504005800440dc),(1,.ds 0x13d0dc0d [(8,.dc 0x1cd69cff15046)])]),(57,0x200000000000000,.s 2 0x10000800086082104 0x2000414400020400 0x10410582082c9c [(1,.ds 0xfd17c0e [(25,.dc 0x144458cd09c1f)])]),(1,0x2,.ds 0xd [(46,.c 0 0x200040c004062002 0x8104082942 0x10400180040d58),(6,.dc 0x1b70dc1e)]),(6,0x40,.c 0 0x2010c04480060488 0x50010180080cc8 0x40c08506042840)]
private def d1_3 : D1Cert := .o 1 0x10206088660 0xc11100001e11 0x320c092060c9001 [(23,0x300001800000,c1_30),(30,0xc0000600,.s 3 0x80815000001991 0x50018202018874 0xd080d246099005 [(17,.ds 0x8b [(6,.c 0 0x40801202061081 0x600102420800c1 0x130809040041840),(18,.c 0 0x20801040060021 0x50811002000005 0x70000242040994)]),(10,.s 0 0x800042400015b1 0x400102020984d0 0x3e0008042059141 [(36,.c 0 0x320008202050081 0x12020804a1 0x320009040041570),(47,.ds 0x5f93f3d4820c82c [(56,.c 1 0x120800000010400 0x800040089050 0x1600002420014d1)])]),(18,.ds 0x96 [(0,.ds 0x7 [(52,.s 2 0x50011002040080 0x14200010170 0xd0001244058151 [(47,.c 0 0x40800202058041 0x60000242018001 0x308000400400b0)])])])]),(54,0xc0000000000000,.c 0 0x32080c004060023 0x50810204081007 0x378008300041954),(16,0x6000030000,.s 2 0x18410100080890 0x8150000c1062 0x18805300051917 [(39,.ds 0x4f407 [(26,.c 0 0x8409004011047 0x20405000001005 0x3800c1040008b2)]),(26,.ds 0x19f3483e [(46,.s 0 0x220004204010063 0x18000304000813 0x238400100051854 [(56,.c 0 0x20404000011047 0x100400104001005 0x138004304000812)])])]),(7,0x180,.c 2 0x10818204080880 0x80101000c1040 0x18009300049885),(51,0x18000000000000,.ds 0x19e5f017 [(25,.c 0 0x8801202041005 0x320018202000005 0x328809000041070)]),(1,0x6,.c 1 0x320c18000040040 0xc10306088810 0x3200092060c9003)]
private def d1_4 : D1Cert := .o 0 0x50308a80004c64 0x2580100c0080606 0x208308341841a02 [(26,0x800004000000,.s 2 0x208318004000a08 0x110010980844060 0x1318208380841a0f [(30,.ds 0x1173d417 [(33,.c 0 0x110004044840029 0x1000010244000005 0x135000020084484c),(38,.c 0 0x50008844044065 0x1000014044801001 0x135000c40084180c)]),(34,.ds 0x115 [(12,.s 0 0x258000480001a64 0x1050204080001007 0x130830c404000a03 [(32,.ds 0x104 [(2,.c 1 0x10010c404000220 0x240200500000200 0x1340308004001005)])]),(38,.s 2 0x1000100004000203 0x208004100004860 0x1308000500840a47 [(39,.c 0 0x1000004400804267 0x8008404000007 0x105800c104800a00)]),(60,.ds 0x799c97159f2f49517c0e [(39,.c 0 0x1008008084804066 0x58008104000002 0x1050000580800a04),(31,.c 2 0x40100004004800 0x100000080840060 0x348000480844a02)])]),(38,.ds 0x1a14cd1f [(6,.c 0 0x1040004900845241 0x1008014204800203 0x15810830404180a)])]),(13,0x400002000,.s 0 0x1000304800820367 0x10002141c0002203 0x501083c0802d44 [(24,.s 0 0x150004b80002064 0x118018180002b00 0x1048008a41000b47 [(44,.ds 0x16441814 [(31,.dc 0x11a3f832)])]),(51,.ds 0x1cf7199f3f037 [(18,.c 0 0x1008304a00022461 0x1040110280020401 0x48204080042104)]),(56,.dc 0x1c63f86e11c37),(57,.ds 0x1cf [(31,.dc 0x2067350c)]),(18,.ds 0x96 [(6,.dc 0x79db669967418fe23c6c13432),(44,.c 0 0x50004980062023 0x1000114000002407 0x1050100180040f04)])]),(8,0x100,.s 2 0x501101808c1100 0x8218a00084a20 0x10582083c1061a03 [(10,.c 0 0x124030c200004421 0x1008110240081403 0x348208940841102),(38,.c 0 0x1240004941045023 0x1110110041881003 0x358108b00840b00)]),(56,0x100000000000000,.s 0 0x111020428002060b 0x15001088008444c 0x1048200b41005247 [(11,.c 0 0x11000008c1020047 0x10400102410a1003 0x14020428000180c)]),(17,0x4000020000,.s 0 0x250208880845864 0x1240218200080a03 0x10180003c086120f [(44,.c 0 0x1050000980061027 0x120801000008020f 0x258100180045a48)]),(60,0x1000000000000000,.s 2 0x308200000e00 0x1000000880805064 0x12080082c1841e06 [(32,.c 0 0x240208000005262 0x1200308200000606 0x104010030184540c),(3,.ds 0x1d [(1,.c 0 0x1240208801005042 0x1000100201001c02 0x250308280840c08)])]),(3,0x8,.ds 0x1d [(12,.c 0 0x500009c0001263 0x110040080607 0x258308180001c0c),(0,.ds 0x4 [(52,.dc 0x694c4)])]),(0,0x1,.ds 0x4 [(52,.dc 0x694c4)])]
private def d1_5 : D1Cert := .o 0 0x218502840030606 0x2080140c0087222 0x10506180007dac [(25,0x400002000000,.s 0 0x10806082005105 0x10010e82020026 0x208800f0002192b [(30,.s 0 0x1200004842021021 0x200810802004900 0x1010800640005d05 [(3,.ds 0x69937468f4334671785607005 [(60,.ds 0x1a5 [(11,.dc 0x1985f)])])]),(10,.s 0 0x1008914600004423 0x1000102200000509 0x208812d0200010a [(12,.c 1 0x8804c00001422 0x1200010502000400 0x20890610200110b)]),(44,.s 3 0x10010100182000904 0x1000004900005823 0x1010814482001007 [(3,.c 0 0x10804882005027 0x1000914000021003 0x121810018202080c),(17,.ds 0x8b [(14,.c 0 0x1208100400020027 0x1000910000004105 0x218800582004102)])]),(60,.ds 0x1e6 [(47,.c 0 0x10800a02025026 0x1000802000005022 0x121800230200080c),(8,.ds 0x19c4d9043f8cd17044 [(52,.c 0 0x210004e02020022 0x1200000c00000002 0x1010002202005100)])])]),(26,0x800004000000,.s 0 0x208106444004a09 0x110a440000a3 0x218000e80801aae [(32,.c 0 0x1000106204005027 0x1000010600811207 0x200112504810288),(16,.ds 0x85 [(60,.s 0 0x18000e44014026 0x10080040c4001002 0x121000468001188c [(44,.c 2 0x18100404000808 0x48800140a0 0x10180044800058ae)]),(12,.dc 0x13746867)]),(60,.ds 0x1e5 [(52,.c 1 0x10106044804008 0x1200000c44000200 0x210100e008012aa)])]),(34,0x400002000,.s 0 0x208102040034306 0x218000440080e22 0x1010106480805d25 [(32,.c 0 0x10001060000244a7 0x2000044000b0283 0x1200102500811704),(7,.s 0 0x10106080025484 0x208000480085880 0x1218102400810e05 [(30,.c 0 0x11000004440831005 0x200000400894005 0x11210000040005c80)])]),(23,0x100000800000,.s 0 0x1000006a00824107 0x10100102800a04a3 0x218000980800dac [(30,.dc 0x43cf4)]),(60,0x1000000000000000,.ds 0x1e6 [(52,.dc 0x1e74b50e23c851c8660f82a),(33,.dc 0x4c92a43cfe23c861c857)]),(33,0x200001000,.s 0 0x2180040c0004626 0x208010140080b8a 0x10000380030d8d [(37,.c 0 0x100002800206ab 0x12200084307 0x218002180004d8c)]),(0,0x1,.ds 0x6 [(52,.dc 0x69446)])]
private def d1_6 : D1Cert := .o 1 0x2048860160e0 0x1000c10406042000 0xf064c00441a9 [(1,0x6,.s 1 0x10400c82052040 0x1000a14082006002 0x10f04604064403 [(8,.ds 0x22845 [(37,.c 0 0x10000e82026401 0x1000210600020403 0x1010202082042102),(10,.c 1 0x510c00014500 0x414402042400 0x1000304202006103)]),(37,.c 1 0x10002086046048 0x1000010e06022400 0x10a00e8006040b),(3,.dc 0x1743f81e)]),(9,0x600,.s 2 0x10000110e04020120 0x100120800440c8 0x10a04e800602a9 [(46,.s 2 0x10000004084040108 0x400800024060 0x1000604280060209 [(13,.c 0 0x204a80002361 0x1000000200020301 0x1010604080062000)]),(13,.c 0 0x10a06080002261 0x1000b14200020201 0x1010100a800621a0)]),(51,0x18000000000000,.ds 0x19f [(46,.dc 0x174434d52346e11c1f),(33,.c 1 0x8002006052148 0x1000814086006020 0x88042800641a9),(17,.c 1 0x8800c02062020 0x1000112002006140 0x8b024800441c9)]),(33,0x200000000,.s 1 0x40860620a8 0x1000412046006040 0x4022c00541c9 [(47,.dc 0x17c3346f)]),(17,0x30000,.dc 0x5b5664b8fd3d88a1183d0d82a)]
private def d1_7 : D1Cert := .plain (.s 1 0xc16400027024 0x1000e10401080089 0x202a010073cd [(26,.c 1 0x204c800042e8 0x1000110604000200 0x70628400108d),(31,.c 2 0x410081087080 0x10e000a0260 0x102e80007349),(44,.c 1 0x800c010242e8 0x1000814400083200 0x10400102318d)])
private def d1_8 : D1Cert := .o 0 0x48000071eb 0xc10400080189 0x1000c04600013006 [(26,0x400004000000,.c 1 0x400400015046 0x1000410e04000020 0x4a040050af)]
private def d1_9 : D1Cert := .plain (.c 0 0x1000000206084067 0x1000c10600000007 0xc10406080188)
private def d1_10 : D1Cert := .plain (.dc 0x17c4510e1980e)
private def orbs_1 : List (Nat × Nat × D1Cert) := [(59,0xc01000008000000,d1_0),(28,0x6060030300000,d1_1),(61,0x6000080000400000,d1_2),(53,0x20000000000010,d1_3),(54,0xc0001000008000,d1_4),(57,0x300000100000800,d1_5),(18,0x18008000040000,d1_6),(9,0x3000c1800600,d1_7),(16,0x6000030000,d1_8),(14,0x800004060,d1_9),(1,0x200001006,d1_10)]
set_option maxHeartbeats 8000000 in
private lemma modes_1_ok : checkModesOk5 l4_1 cands_1 modes_1 badCols_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_1_ok : checkVmCompatOk cands_1 0x1 0x1fe 0x3ffffe00 0x7ffffc0000000 0x180001c0000e06 0x20000e00007008 0xc0007000038000 0x7f000f80007c0071 0x300308201841000 0x19ce1c1140e08a198 0xa54a5220529102a2 0x14a94a440a5220544 0x1f03f080938404801 compat_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_1_ok : checkCandsComplete l4_1 cands_1 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_1_ok : checkAutsOk5 l4_1 cands_1 auts_1 orbs_1 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_1_nodup : cands_1.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_1_ok : chkMode_1 1 (0x1ffffffffffffffff - (0x1ffffffffffffffff &&& foldOrbsD1 orbs_1 0)) 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_0_ch0_ok : checkD1OrbsG chkMode_1 compat_1 2 0x801420019a0010a0 0x20025a2020424800 0x35502da0d15aa0 (1 <<< 59) 0xa17f7afffbd7feaf d1_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_0_ch1_ok : checkD1OrbsG chkMode_1 compat_1 2 0x801420019a0010a0 0x20025a2020424800 0x35502da0d15aa0 (1 <<< 59) 0xa13f7afb3bd7d8af d1_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb1_0_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 59) 0xa17f7afffbd7feaf d1_0 = true := by
  unfold d1_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb1_0_ch0_ok ?_
  rw [show peelOrbsC 0xa17f7afffbd7feaf d1_0_ch0 = 0xa13f7afb3bd7d8af by decide]
  exact orb1_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb1_1_ch0_ok : checkChG chkMode_1 compat_1 3 0x10dba010000504 0x40042dc0802000d8 0x147260c408249c (1 <<< 28) 0x153f4ffffc52eb5ff 6 d1_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_1_ch1_ok : checkChG chkMode_1 compat_1 3 0x10dba010000504 0x40042dc0802000d8 0x147260c408249c (1 <<< 28) 0x15174ffebc42eb5ff 6 d1_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb1_1_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 28) 0x153f4ffffc52eb5ff d1_1 = true := by
  unfold d1_1; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb1_1_ch0_ok ?_
  rw [show peelCh 0x153f4ffffc52eb5ff d1_1_ch0 = 0x15174ffebc42eb5ff by decide]
  exact orb1_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb1_2_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 61) 0x102f0f1ffc78fffde d1_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_3_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 53) 0x3d8f1f3c78f9ff7 d1_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_4_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 54) 0x11318b1cfc58e7f6f d1_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_5_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 57) 0x19018d16fc68b7faf d1_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_6_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 18) 0x19018f16ec60367ef d1_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_7_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 9) 0x19000f16e850a71ed d1_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_8_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 16) 0x19000c14e040871ef d1_8 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_9_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 14) 0x19000c106060801ef d1_9 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb1_10_ok : checkD1Cert chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 (1 <<< 1) 0x19000c10606083109 d1_10 = true := by decide
private lemma orbs_1_ok : checkOrbsG5 chkMode_1 compat_1 1 0x4501c71400300460 0x1400430108480d98 0x10188150610a9b9 0x1ffffffffffffffff orbs_1 = true := by
  unfold orbs_1
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ffffffffffffffff - (1 <<< 59)) &&& compat_1 59 = 0xa17f7afffbd7feaf by decide]; exact orb1_0_ok
  rw [show 0x1ffffffffffffffff - (0x1ffffffffffffffff &&& 0xc01000008000000) = 0x1f3fefffff7ffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1f3fefffff7ffffff - (1 <<< 28)) &&& compat_1 28 = 0x153f4ffffc52eb5ff by decide]; exact orb1_1_ok
  rw [show 0x1f3fefffff7ffffff - (0x1f3fefffff7ffffff &&& 0x6060030300000) = 0x1f3f8f9ffc7cfffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1f3f8f9ffc7cfffff - (1 <<< 61)) &&& compat_1 61 = 0x102f0f1ffc78fffde by decide]; exact orb1_2_ok
  rw [show 0x1f3f8f9ffc7cfffff - (0x1f3f8f9ffc7cfffff &&& 0x6000080000400000) = 0x193f8f1ffc78fffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x193f8f1ffc78fffff - (1 <<< 53)) &&& compat_1 53 = 0x3d8f1f3c78f9ff7 by decide]; exact orb1_3_ok
  rw [show 0x193f8f1ffc78fffff - (0x193f8f1ffc78fffff &&& 0x20000000000010) = 0x193d8f1ffc78fffef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x193d8f1ffc78fffef - (1 <<< 54)) &&& compat_1 54 = 0x11318b1cfc58e7f6f by decide]; exact orb1_4_ok
  rw [show 0x193d8f1ffc78fffef - (0x193d8f1ffc78fffef &&& 0xc0001000008000) = 0x19318f1efc78f7fef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19318f1efc78f7fef - (1 <<< 57)) &&& compat_1 57 = 0x19018d16fc68b7faf by decide]; exact orb1_5_ok
  rw [show 0x19318f1efc78f7fef - (0x19318f1efc78f7fef &&& 0x300000100000800) = 0x19018f1eec78f77ef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19018f1eec78f77ef - (1 <<< 18)) &&& compat_1 18 = 0x19018f16ec60367ef by decide]; exact orb1_6_ok
  rw [show 0x19018f1eec78f77ef - (0x19018f1eec78f77ef &&& 0x18008000040000) = 0x19000f16ec78b77ef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19000f16ec78b77ef - (1 <<< 9)) &&& compat_1 9 = 0x19000f16e850a71ed by decide]; exact orb1_7_ok
  rw [show 0x19000f16ec78b77ef - (0x19000f16ec78b77ef &&& 0x3000c1800600) = 0x19000c16e060b71ef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19000c16e060b71ef - (1 <<< 16)) &&& compat_1 16 = 0x19000c14e040871ef by decide]; exact orb1_8_ok
  rw [show 0x19000c16e060b71ef - (0x19000c16e060b71ef &&& 0x6000030000) = 0x19000c10e060871ef by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19000c10e060871ef - (1 <<< 14)) &&& compat_1 14 = 0x19000c106060801ef by decide]; exact orb1_9_ok
  rw [show 0x19000c10e060871ef - (0x19000c10e060871ef &&& 0x800004060) = 0x19000c1060608318f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19000c1060608318f - (1 <<< 1)) &&& compat_1 1 = 0x19000c10606083109 by decide]; exact orb1_10_ok
  rw [show 0x19000c1060608318f - (0x19000c1060608318f &&& 0x200001006) = 0x19000c10406082189 by decide]
  rfl
private lemma solve_cls_1 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_1)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_1_ok vm_1_ok comp_1_ok auts_1_ok cands_1_nodup
    root_1_ok orbs_1_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7
private def l4_2 : List Nat := [0xf,0xf0,0x311,0xc21,0x1502]
private def cands_2 : List Nat := [0x1041,0x1081,0x812,0x222,0x242,0x842,0x282,0x882,0xa02,0x414,0x814,0x1014,0x124,0x224,0x1024,0x144,0x244,0x444,0x844,0x1044,0x184,0x284,0x484,0x884,0x1084,0x904,0x604,0xa04,0x1204,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x608,0xa08,0x1208,0x1808,0x1810,0x1220,0x940,0x640,0xa40,0x1240,0x1840,0x980,0x680,0xa80,0x1280,0x1880,0x1a00]
private def compat_2 (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xfcfffefffff7fffc else 0x9fffdffffefffffc) else (if i < 3 then 0xfff7ffff7ffffa5b else 0xffeffffbffffdea7)) else (if i < 6 then (if i < 5 then 0xfe3fffdffffefe87 else 0xfd5fff7ffffbfe4b) else (if i < 7 then 0xc7fffbffffdffe27 else 0xabffefffff7ffe1b))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x6f7efffff7fffe03 else 0xffffffffbbbdf1ff) else (if i < 11 then 0xfff7ffff557bf1fb else 0xfff7fffecef7b1ff)) else (if i < 14 then (if i < 13 then 0xfffffffdfdef0fff else 0xffeffffbe3de8ff7) else (if i < 15 then 0xffeffff7cef787ff else 0xffdfffeffde06fff)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xfe3fffdfe3d05fef else 0xffbfffbffbb07dff) else (if i < 19 then 0xfd5fff7fd5707bdf else 0xfcfffeffcef037fe)) else (if i < 22 then (if i < 21 then 0xfbfffdfffc0f6fff else 0xc7fffbffe20edfbf) else (if i < 23 then 0xf7fff7fffa0dfdff else 0xabffefffd40bfb7f))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x9fffdfffce07b7fd else 0xfbdfbfffd56b6bff) else (if i < 27 then 0xf7bf7fffe39cddff else 0x6f7effffc15adaff)) else (if i < 30 then (if i < 29 then 0x5eedffffc2d697ff else 0x3df3ffffc473b3ff) else (if i < 31 then 0xffff77be3ffffdff else 0xfff2af7e3ffffbfb))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xfff1def63ffff7ff else 0xffffbde1ffffefff) else (if i < 35 then 0xffec7bd1ffffdff7 else 0xffe9def0ffffbfff)) else (if i < 38 then (if i < 37 then 0xffdfbc0dffff7fff else 0xfe3c7a0bfffeffef) else (if i < 39 then 0xffbf760fbffdffff else 0xfd5aae0f7ffbffdf))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xfcf9de06fff7fffe else 0xfbff81edffefffff) else (if i < 43 then 0xc7fc41dbffdfffbf else 0xf7ff41bfbfbfffff)) else (if i < 46 then (if i < 45 then 0xabfa817f7f7fff7f else 0x9ff9c0f6fefffffd) else (if i < 47 then 0xfbdaad6d7dffffff else 0xf7bc739bbbffffff)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x6f782b5b77fffeff else 0x5ee85ad2efffffff) else (if i < 51 then 0x3df08e765fffffff else 0x3df3fffe5ffff3fb)) else (if i < 54 then (if i < 53 then 0x5eedfff3efff9ff7 else 0xf95fbf6ffdfb7fdf) else (if i < 55 then 0xf63f7f9ffbfcffef else 0x6c1eff5ff7fafecf))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x5c2dfedfeff6ffee else 0x3c53fe7fdff3ffde) else (if i < 59 then 0xabdfadfffd6fff7f else 0xc7bf73fffb9fffbf)) else (if i < 62 then (if i < 61 then 0x37eebfff75ffe3f else 0x6eddbffeedfffbd) else (if i < 63 then 0x9f3cfffde7fff7d else 0xc60ffffc7fffeff))))))
private def modes_2 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,1],[0,1,2,3,4]]
private def badCols_2 : List (List Nat) := [[0x7fffffffffffffff,0xbdfbc637de31bf5f,0xdefdd8ceeec677af,0xef7eeb5b775adbff,0x0,0x0,0x0],[0x7ffffffffffff,0xfffefffff7ffffff,0xbdfbc637de31bf5f,0xdefdd8ceeec677af,0x0,0x0,0x0],[0x7ffffffffffff,0x7ff83fffc1fffeff,0xbdfbc637de31bf5f,0xdefdd8ceeec677af,0xef7eeb5b775adbff,0x0,0x0]]
private def auts_2 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,7,6,8,9,10,11,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,1,2,3,5,4,7,6,10,11,8,9,12],[0,1,3,2,5,4,6,7,10,11,8,9,12],[0,1,3,2,5,4,7,6,10,11,8,9,12]]
private def chkMode_2 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3 0x1fc 0x3ffffe00 0x7ffffc0000000 0x80001c0000e04 0x10000e00007008 0x3e001f0000f8031 0x7c003e0001f000c2 0x420421202109000 0xb9d384241c212158 0x840884044420200 0xd6ad5080aa8405a4 0xe31e210931084803 badCols_2 m U b0 b1 b2
private def c2_0 : Cert := .s 1 0x10001003070a4 0x40002a4121b40408 0x2a0a044676ac [(25,.s 1 0x1010a1001200004 0x1a056242a0 0x1000a4a4642020e [(45,.s 1 0x101001204400200 0x1002000000260a4 0x52464062ec [(21,.c 1 0x1201000020a08 0x100005042004880 0x10020024222022c),(11,.c 0 0x1204000022088 0x101001042000840 0x90020024640202c)]),(32,.s 1 0x1001205620200 0x40000a50012060a4 0xa030642626c [(59,.c 1 0x101020102000008 0x41000202010242a0 0x400000530202228e),(1,.c 1 0x10051002060c4 0xa0304620260 0x2520602628e)]),(11,.c 1 0x801001a04600864 0x40000a50000228c0 0x8000a0a4660202e),(59,.ds 0x7dd1b [(13,.c 1 0x1021a00020280 0x4100025043000000 0x100000a420222a6)]),(13,.c 1 0x1021a000202c0 0x1000a1043400020 0x100084a420222c6),(6,.dc 0x30c34)]),(15,.ds 0x1f034 [(11,.c 1 0x801000a04600864 0x40002a40008028c0 0x8002a0a4460a02e),(21,.c 1 0x1200b00208024 0x82a412000c480 0x40080a0a6020062e),(51,.s 1 0x1000a04408260 0x2a400100e048 0x5002a0a44c022a8 [(1,.ds 0xe [(22,.c 0 0x9000a004040a0 0x501020000008040 0x50802424040200a),(35,.dc 0x1de745c167cbb1343b0740d)])]),(59,.ds 0x774f613c15 [(1,.ds 0xf [(41,.c 1 0x1004160808008 0x10002090000c6a0 0x10002406080260e)])]),(30,.ds 0x3d815 [(1,.c 1 0x1020020008448 0x400000840c0e0c0 0x4000202640064ae)]),(1,.dc 0x4d91b3bcb30b40d)]),(11,.ds 0x1243d85c0ec340540e [(21,.dc 0x6bd4c2b48b),(20,.c 0 0x821281000040860 0x101000a04120084 0x4820005a440228ce),(59,.c 1 0x4401025040800808 0x100221a00060880 0x45000042408030ae),(53,.ds 0x1ae [(12,.c 1 0x1210a0000000808 0x100024840c010c0 0x202840440218ce)])]),(51,.s 1 0x1010a4040107000 0x1002208001202aa 0x80828524462720a [(23,.s 1 0x101020204020202 0x1000a0840807020 0x808524402726a [(45,.ds 0x16e [(33,.c 1 0x121200004002020 0x100000200024240 0x20204244822268)])]),(24,.ds 0x765af6651d30c972344d0f437 [(36,.c 1 0x809001001001040 0x4000018050602a0 0xc080800440232c8),(58,.c 1 0x809000201001040 0x805060220 0x808084244023248)]),(6,.ds 0xd724c35 [(22,.dc 0x2cc97)]),(18,.ds 0x93 [(7,.c 1 0x101024040107080 0x9002a0a04740000 0x800005a4460728a)])]),(53,.ds 0x7195e539373dc771bc671583f [(45,.s 1 0x101200000100408 0x100000224d20200 0x20420442768c [(21,.dc 0x1c54cd0d3dcef2b08b1dc4e),(6,.ds 0xf50d416 [(13,.c 1 0x101000200100640 0x100004060d20000 0x204260802644)]),(30,.dc 0x3d417)]),(6,.ds 0x34 [(20,.c 1 0x101000a00100640 0x120084160106000 0x20000b44022646),(1,.ds 0xf [(14,.c 0 0x1084000c04600 0x120020140800440 0x21000344420246)])]),(1,.ds 0xd [(22,.c 1 0x1004100005084 0x20b20400400 0x2002426000748e),(35,.ds 0x11b [(29,.dc 0x1de7115b53133478d62b81d),(3,.ds 0x1d [(26,.c 0 0x84804800484 0x101020000901400 0x2100084400108e)])]),(3,.s 1 0x101020140b00000 0x1000a4224024084 0x344b2068e [(12,.ds 0x66 [(23,.c 0 0x801084000801004 0x101020104020000 0x82008014402120e),(21,.c 0 0x101004000021084 0x10a0120200400 0x1200a006000168e)])])]),(3,.s 1 0x101000300301084 0x84924724200 0x4100000a45c2128c [(10,.s 1 0x1004041305080 0x4820000905720000 0x8200a4944405488 [(33,.dc 0x77933439043dcd631cb61dc3b)]),(41,.s 0 0x4821004904620000 0x101020000005084 0x820000965e0508c [(9,.dc 0x3a8c22e84d)])])]),(36,.ds 0x49034 [(20,.s 1 0x1080140102008 0x40002009041242a2 0x480028106402264a [(18,.c 1 0x1001104102084 0x800280900144040 0x48000018440062ce),(2,.s 1 0x4101200004120202 0x100080160100048 0x400020114402624e [(35,.c 0 0x801081024000004 0x101000800120240 0x480000184402224e)])]),(59,.ds 0x1dd4149513c0f [(17,.ds 0x8f [(10,.c 1 0x1001041007020 0x4800001901020080 0x80020094000742a),(30,.dc 0x3d815)]),(30,.dc 0xf625c15)]),(30,.dc 0xf60540f),(32,.s 1 0x10001002070e4 0x4000080124260242 0x4000001005c272ae [(10,.dc 0x75d5e30cb31543f0ac0d)]),(1,.dc 0x46cef2cc0d)]),(59,.ds 0x1dd2548f1544f [(1,.ds 0xf [(30,.dc 0x530f624c15),(41,.dc 0x1d97114c47d0725c4d0740d)]),(30,.dc 0xf625c15)]),(6,.ds 0x34 [(20,.ds 0x1f5478a61cc0d [(30,.c 0 0x4001200060024040 0x101000a00140400 0xa64046466),(13,.c 0 0x4001284020002024 0x101000900160040 0x280b00062666)]),(30,.ds 0x3d815 [(1,.c 1 0x1020040005040 0x20a20c60400 0x264847466)]),(1,.ds 0xe [(14,.c 0 0x5000a4000844600 0x1000100c60440 0x501020204420226)])]),(30,.ds 0x3d815 [(1,.c 1 0x1020020340408 0x840f070a0 0x202640674ae)]),(1,.ds 0xd [(22,.dc 0x13646cef2cc2b),(35,.c 1 0x10a0020340408 0x4804b20280 0xa082406362e)])]
private def c2_1 : Cert := .s 1 0x1210100303026 0x10b213240c0 0x82a0a00023cfe [(23,.s 1 0x1021150800818 0x221a10021807 0x3008034080703f [(40,.c 1 0x11020000020858 0x20090050806850 0x300a025002702e),(6,.c 0 0x8221a00820004 0x30080150806860 0x390a1250007027)]),(25,.s 1 0x1210102000858 0x100a08000268f4 0x102b131320602c [(1,.c 0 0x809001a00020880 0x110b0110206064 0x8180a125200683e),(0,.ds 0x1043d806 [(45,.dc 0x5ac3f)]),(30,.dc 0x5ad4c3dc3f0d815)]),(28,.s 1 0x401010100100059 0x8221b00020454 0x4080312501004ad [(43,.ds 0x5743b [(12,.c 1 0x9001110020048 0x918100010b0 0x808010002147f),(1,.dc 0x1ad6640f)]),(12,.ds 0x1de7446607c16 [(1,.c 1 0x801031810000404 0x80211100200d8 0x80801094000147e)]),(1,.c 1 0x401030100100058 0x200109500200e0 0x42002125010043e)]),(36,.ds 0x49107 [(20,.c 1 0x1200100120016 0x808001920104cf0 0x808281060022c4f),(59,.s 1 0x100104100080b 0x2018010278a4 0x8080000600074af [(32,.c 1 0x1000101020018 0x8000010210044b0 0x80000112002340f),(4,.c 0 0x809201820020400 0x411000041004890 0xc18001060007487)]),(30,.c 1 0x9001021200858 0x2018412270a0 0x8000060007cff),(0,.c 1 0x9081020200c58 0x201901224060 0x8280920023c9d)]),(59,.s 1 0x10000011070b4 0x20084112001b 0x808000260007caf [(32,.c 1 0x411020100120018 0x1211070b0 0x4100202000234af),(40,.ds 0x14431c27 [(41,.c 1 0x11010000020084 0x8030021004c38 0x18020060023c9e)]),(41,.c 1 0x9020021000c18 0x100008410248a0 0x180200600074bf)]),(0,.ds 0xed0ac06 [(45,.c 1 0x9000020300c58 0x10200040326020 0x18000260007cfd),(30,.c 1 0x9000021300858 0x8413270a0 0x8020260007cfd)]),(30,.s 1 0x9010220300c50 0x2108003270a4 0x8000261007cfe [(41,.dc 0x53834)])]
private def c2_2 : Cert := .s 1 0x1230814090004 0x24031890e58 0x20210944202e5c [(14,.c 1 0x121010020065a 0x480b4304214044 0x4822024481069f),(43,.s 1 0x41010321200850 0x9010028064b 0x40000235012e9f [(23,.s 1 0x1080010093004 0x10a14890203 0x8080304003a5f [(54,.ds 0x6b5a56655d4386d1703703806 [(32,.ds 0x107 [(9,.ds 0x19c4e [(2,.c 0 0x21000000800200 0x41000100000000 0x60080000000204)])])])]),(51,.ds 0x67866 [(24,.c 1 0x9080000003050 0x40000a050100d0 0x48090a04013289),(35,.s 1 0x21000014292000 0x80009028b 0x2008001420321b [(6,.c 0 0x49080004000000 0x21000810090240 0x68000804003243)])]),(35,.c 1 0x1000011200e58 0x40080835290080 0x40000804013edf),(12,.s 1 0x1000011200e58 0x40080135290080 0x40000104011edf [(40,.dc 0x1450f40f)])]),(52,.s 1 0x9000005290804 0x14041880a83 0x48020264210617 [(32,.s 1 0x1000300000653 0x400041210810d4 0x860004204201687 [(16,.c 1 0x11020100010600 0x41218100c0 0x100202000016c7),(23,.c 1 0x1020000080250 0x840024104880000 0x840000304001257),(41,.ds 0x14e [(1,.ds 0xf [(7,.c 1 0x41024000001090 0x800020124280010 0x840004104201682)])])]),(45,.ds 0x1dd5b05d0dc24 [(19,.ds 0x7796d4dd0e19c4d0d025 [(54,.c 1 0x1200000200640 0x40a800c0 0x48200240801684)]),(12,.ds 0x67 [(9,.c 1 0x31200000010210 0x204020a10050 0x300000002012c5)])]),(6,.c 1 0x49020204090844 0x14021880e40 0x48030244011607),(59,.c 1 0x1020040090212 0x808024221890c00 0x808010240001e97),(12,.ds 0x67 [(9,.c 1 0x41020000091012 0x8024021a90004 0x48010000201297)])]),(12,.ds 0x6b9061941503405 [(21,.ds 0x16f514f62b85c0f40f [(35,.ds 0 [(30,.c 1 0x9020020080c18 0x20020840280880 0x2800006020141f)])]),(40,.ds 0x1450f40e [(30,.c 1 0x9020031000c18 0x100518018c0 0x4802006401145e)]),(30,.c 1 0x41220015090804 0x8000831880cd8 0x4822006401145f),(7,.ds 0x3d [(1,.c 1 0x49024010001800 0x20934090880 0x4800490401169a)])]),(0,.ds 0x10e0f806 [(45,.dc 0x5b0e5),(35,.c 1 0x10008040108d4 0x20004071a02850 0x2002085421268d)]),(33,.s 1 0x9000104212054 0x2141008006da 0x8200235292e0e [(54,.ds 0x1ae665443d8ac1383607817 [(13,.c 1 0x1010200080ac0 0x20010161882040 0x20200340002e86)]),(30,.c 1 0x1000071a10018 0x808010210290cc0 0x808200265802c5e)]),(1,.ds 0xf80d [(21,.dc 0x1af41cf72bc5c1544d0941d),(32,.c 1 0x1020010090258 0x20134892080 0x400041040026de)]),(7,.c 1 0x21200815080200 0x14151292080 0x28220964212e18)]
private def c2_3 : Cert := .s 0 0x1210800212203 0x10000053ad2008 0x1900024284125b [(14,.s 1 0x1220042850018 0x2350002140f0 0x15246a4024b [(43,.c 0 0x90800000140b0 0x1011002a40048 0x808020685021b)]),(26,.ds 0x57d4d4dd25354bc25066 [(4,.ds 0x16b0e823 [(19,.c 0 0x9021a04800080 0x11084040080000 0x182a5246001012)]),(5,.ds 0x2a [(40,.dc 0x14330833),(6,.ds 0x33 [(24,.dc 0x6798453926438d6334650d405)])]),(6,.ds 0x33 [(24,.c 0 0x9024205000000 0x11011800040040 0x180a0a46041001)]),(7,.ds 0x3a [(45,.dc 0x5ac9a)])]),(36,.ds 0x48c2a [(19,.c 1 0x10010402030e0 0x10081802a80040 0x102008428032ba),(7,.ds 0x5743a [(45,.c 1 0x1000012211010 0x10201010252080 0x10001042003299)]),(43,.ds 0x15a [(35,.ds 0x11f [(3,.dc 0x679855791a2ac921984d03405)])])]),(38,.ds 0x1372482a [(7,.ds 0x3a [(45,.c 1 0x1200012210018 0x80040102d3000 0x8204202003299),(18,.c 1 0x1004011203080 0x8020a11240010 0x802420000329b),(41,.ds 0x14b [(24,.c 0 0x9004001002008 0x11020800010290 0x18000802003289)])]),(41,.ds 0x14b [(24,.c 0 0x9004001003020 0x11020802050010 0x18004802043249)])]),(41,.ds 0x52c3a [(24,.c 1 0x10200400130b0 0x10020803050010 0x100108420432e9),(5,.ds 0x2a [(40,.c 1 0x1000012211040 0x10030010a12020 0x1002004200326a)])]),(43,.ds 0x15f2e83a [(5,.ds 0x2a [(23,.c 0 0x9010a00801040 0x11080010092020 0x1808020000326b),(40,.c 1 0x1010012210048 0x8080011213020 0x809020200324a)])]),(5,.ds 0x2a [(40,.c 1 0x11000050212008 0x10013a11040 0x1001024200326a)]),(7,.ds 0x3a [(45,.c 1 0x11000050212008 0x2000122d1010 0x10200242003299)])]
private def c2_4 : Cert := .ds 0x1252f02a [(9,.s 0 0x801222d2058 0x10112170a4 0x10001020052ff [(23,.s 0 0x1000800813003 0x280110096014 0x108101008524f [(5,.ds 0x2f [(19,.dc 0x6116e4189b1b8330b80d)])]),(45,.c 0 0x2000000d70a4 0x1032250058 0x120002200327d),(35,.ds 0x11e [(3,.ds 0xcf0f82e07c16 [(12,.c 0 0x808200d00a8 0x1001011250200 0x108002008120f)])])]),(1,.s 0 0x814a564a4 0x81062840c58 0x108007621301e [(19,.ds 0x569072ac9a0f82e [(35,.c 0 0x1001804a02084 0x1080040081060 0x8104620343e)]),(32,.dc 0x15a499032ac830f837)]),(12,.ds 0x6608c06 [(29,.c 0 0x1280060000078 0x1001904210000 0x9642110dd),(3,.s 0 0x12801400410a0 0x1001815210804 0x944a1148d [(19,.dc 0x5bcab2682e)]),(43,.ds 0x15e [(6,.c 0 0x80804850424 0x1111801c40 0x1000904091045)])]),(0,.ds 0x8c06 [(29,.dc 0x184579270dc05),(43,.ds 0x15e [(6,.c 0 0x1000903844020 0x1001014012840 0x80916852405)])]),(43,.ds 0x15e [(6,.c 0 0x1080902044060 0x1001031880c00 0x1926852444)])]
private def c2_5 : Cert := .s 0 0x621498082a000 0x2800461280082840 0x2886601b40028242 [(43,.ds 0x5744f0cc0f [(51,.c 0 0x880800000a2000 0x2082011800808040 0xa490a00802203),(0,.c 0 0x80401a00800a40 0x2086000180028000 0x4481380022a45),(2,.c 0 0x80090800802004 0x860001000a8840 0x200648130002a206)]),(47,.s 1 0x2000621200008a00 0x2000a10800808007 0xcc21380002a07 [(19,.ds 0x7bd7e5dd4c49d0f2784f0dc16 [(1,.c 0 0x8c000980802000 0x80421200080240 0xcc21380002206)]),(17,.s 0 0x84220a80022800 0x2000011180802040 0x80830300800807 [(46,.c 0 0x88810800800004 0x2080200100020840 0x2008e00000022007),(51,.dc 0x1bc6796f508ba2386f)]),(6,.ds 0x34 [(45,.c 0 0x880008080a004 0x80201080002840 0x88e00200008205)])]),(51,.ds 0x19f [(61,.c 0 0x88014800802000 0x20804212000a8000 0x84242400a2201),(46,.c 0 0x8014800822000 0x8224004000a202 0x8884040400a0243),(0,.s 0 0x888001a00800040 0x82260000028200 0x808261240022241 [(38,.dc 0x1df5ad53535364346e13437)])]),(0,.ds 0x1eb6f14f3f46d17c4f0cc05 [(59,.ds 0x14b [(9,.c 0 0x80425200800200 0x886200900008000 0x804421a80002205),(2,.c 0 0x84204840820000 0x882401300008800 0x800425240802805)]),(2,.ds 0x15 [(30,.c 0 0x84200840820000 0x2002441200808840 0x80421240002845)])]),(2,.ds 0x16 [(32,.c 0 0x880044000888004 0x80021100002040 0x28004612000aa206),(50,.dc 0x1ee779974990e23c7f)])]
private def c2_6 : Cert := .ds 0x15c07 [(46,.s 1 0x44000008a043 0x40800440015a80c0 0x82610801502403 [(43,.ds 0x1f16315f410a426c35 [(24,.c 0 0x400801022080 0x8208010000a000 0x80490001000441)]),(47,.s 0 0x4000a00001088480 0x80010900500440 0x80c0080058a083 [(61,.c 0 0x800109005a0080 0x2080800000008400 0xc10900502401),(17,.dc 0x16f318a62283a)]),(32,.c 0 0x48000440000a84c0 0x2080000101500400 0x88044010058a043),(30,.ds 0xf7 [(22,.c 0 0x2082210800400400 0x40800400400880c0 0x6002600040002483)])]),(47,.s 1 0x2000801000008443 0x20801010015a80c0 0x84a10101502403 [(41,.s 1 0x1010008a0c0 0x840208004a8040 0x80830100002483 [(24,.c 0 0x4800801020400 0x80020100008440 0x80830001002081)]),(35,.c 0 0x44001000010a2080 0x208000180050a040 0x4809008005a0483),(33,.ds 0x10f [(20,.c 0 0x6084300200020440 0x80810100180080 0x20008002000824c3)])]),(58,.s 0 0x62509000a0400 0x2080041201408440 0x486210b41402001 [(43,.dc 0x569452380f),(38,.s 0 0x84040a01400402 0x2002244100008440 0x2480004201002043 [(59,.c 0 0x480004001082000 0x886200900008000 0xc04004a00002403),(19,.c 0 0x480004000402000 0x86240900080040 0x2406204b00002402)]),(59,.c 0 0x84200a01022002 0x80201110000a400 0xc80011241080403),(1,.dc 0x2d80f)]),(59,.ds 0x77d0f [(19,.c 0 0x880101200080480 0x86220900100000 0x4806205b40002402),(41,.dc 0x52d473d47e),(30,.c 0 0x84300841022002 0x400210120010a080 0x4880011241000483)]),(19,.ds 0x7d5bf5bd62551353d49a1b454 [(33,.c 0 0x86380100500000 0x40800440400820c0 0x6006004340502482)]),(30,.ds 0xf5 [(45,.c 0 0x12004204c0 0x80200000108400 0x802012400020c1),(33,.dc 0x54d0f)]),(33,.ds 0x10d [(45,.dc 0x5ac37)])]
private def c2_7 : Cert := .ds 0x1df5dd53 [(43,.s 0 0x88090800002084 0x6082000100128202 0x60084800010a2a06 [(29,.c 0 0x800908200002c0 0x2082400100128000 0x20004108000222c7),(0,.c 1 0x2002400100128240 0x82000901108880 0x2080480001022a45),(6,.ds 0x35 [(24,.dc 0x51d1f3088d)])]),(47,.s 1 0x8101000880c4 0x80210901520040 0x80c0000158a087 [(11,.c 0 0x4080210800520004 0x20808000000088c0 0xc10800502887),(29,.s 0 0x800020002007 0x80210900502000 0x2080c00800520247 [(7,.c 2 0x2000e00020008203 0x2000210900528080 0x410900502203),(15,.c 0 0x2080410800400240 0x80a00120008000 0x2000c00020002247)]),(51,.s 0 0x888000001a8000 0x20802108010002c0 0x8c1080010a2c3 [(22,.dc 0x11a2c89f)]),(9,.dc 0x16f50d1f318a626c7c13c3b)]),(29,.s 1 0x82240900508000 0x2644020028202 0x80410900522287 [(6,.c 0 0x80610800420200 0x82004160108040 0x404060422247),(30,.ds 0xf5 [(40,.s 0 0x80400020420000 0x2880050000108004 0x280044004042a006 [(7,.c 0 0x880050020400000 0x8000004010a080 0x2800440060022082)]),(2,.dc 0x1bf5d4f729c8e0580d)])]),(30,.ds 0x5acf50dc16 [(0,.c 1 0x2082240041108000 0x2802640800428840 0x8804000411028c5),(51,.c 1 0x20022500000880c0 0x2082240841528000 0x804100411820c2)]),(51,.s 1 0x2080040001508040 0x20022508000a82c0 0x82610801502203 [(38,.ds 0x133 [(19,.dc 0x1ef4789c)])]),(9,.ds 0x13407 [(24,.c 0 0x80044801000200 0x802440100008040 0x8804108000022c5),(2,.c 0 0x4080214800002002 0x2082400100108240 0x6800444000082247)]),(0,.c 0 0x600224400002a084 0x80000901502800 0x2882640900508045),(2,.ds 0x16 [(32,.c 0 0x2880400001400040 0x800401001a8004 0x68004440000a2046)])]
private def c2_8 : Cert := .s 1 0x2080040a00408240 0x20008440411a80c0 0x80ba4a41502200 [(40,.ds 0x143 [(58,.c 0 0x8888c0001408000 0x480010040002040 0x2c088c024002a202),(25,.ds 0x33c0f [(24,.ds 0xc6 [(9,.c 0 0x8001500020020c0 0x8980001002000 0x8888e0202000240),(17,.c 0 0x8120200022080 0x80010041002040 0x8888e0243000000)]),(17,.c 0 0x8089c0000022080 0x80030200002040 0x28888e0242000002)]),(17,.c 0 0x8089d0000002080 0x2000120200122040 0x28888c0241020042),(1,.c 0 0x8089d000040a000 0x1202001020c0 0x8888c02400082c2)]),(49,.ds 0x630a403c05 [(58,.s 0 0x482004001020200 0x8008004008a041 0xc0a081240422201 [(1,.dc 0x5680f)]),(36,.s 2 0x82001003500040 0x1010400a02c3 0x80000041502203 [(43,.s 0 0x80080003080001 0x820000001202c0 0x80810020222c1 [(1,.c 0 0x80800000a2080 0x2001002102040 0x8a080002100202)])]),(25,.ds 0xcf [(24,.ds 0x31837 [(9,.c 2 0x20002030002c1 0x800a4001000000 0x801202000022c1)]),(6,.ds 0x37 [(1,.ds 0xe [(22,.dc 0xb3)])])]),(6,.s 0 0x1a0001482001 0x8200004010a202 0x881a02400a0243 [(38,.dc 0x19e5914d4d89d0d805)])]),(36,.ds 0x124 [(42,.ds 0x1d74951b318a62704f03407 [(25,.c 0 0x80400000a2080 0x80001801402200 0x88040842400203)]),(1,.ds 0x33c0f [(58,.c 0 0x808880800422000 0x400001000082040 0xc88880040080202),(20,.c 0 0x8081018000220c0 0x980000182000 0x888881040080242)]),(58,.ds 0x75c07 [(24,.c 0 0x888880800020000 0x480001001002000 0xc08880040002241)]),(0,.s 2 0x20008010430002c1 0x2000381801422000 0x803800400022c1 [(20,.c 0 0x808b80800022000 0x2080101000102040 0x888880040100281)]),(25,.c 0 0x9800420a2080 0x2808201001002040 0x888881842400240)]),(58,.ds 0x1e97559f5ad5f3d4c327005 [(17,.dc 0x11b3180e),(1,.dc 0x11b2cc0e)]),(1,.ds 0x33c0f [(20,.c 0 0x808980800022080 0x144040182040 0x888884240100202)]),(0,.ds 0x5 [(45,.dc 0x16b33c3d),(25,.ds 0xcf [(24,.s 0 0x8081440000220c0 0x80100a01002200 0x8888c0a42000241 [(41,.c 2 0x820042002001 0x248010202c0 0x800008400222c1)])])]),(25,.ds 0xcf [(24,.c 0 0x1048420220c0 0x8089c0001002000 0x8888e4242000240)])]
private def c2_9 : Cert := .s 0 0x8808c4021080005 0x2086211800008240 0xc06ad0940082205 [(11,.s 0 0x84015800422004 0x2882240200008840 0xc00815240002845 [(43,.c 0 0x406010880022000 0x208008108000a840 0x482090200000807),(31,.ds 0x13549cfe03806 [(40,.dc 0x1d66f57e51d0d3f06c1780d)]),(1,.ds 0xe [(40,.c 0 0x480010040402000 0x880840000008840 0xc0080024002a006)])]),(17,.s 0 0x842000c1022002 0x28008c1080002045 0xc828d0941000007 [(29,.ds 0xef [(0,.s 0 0x880001a20020040 0x2482200140002000 0xc008c1360002045 [(31,.dc 0x1d56fd6a57d533f06c)]),(33,.ds 0x10e [(30,.c 0 0x480000040022000 0x882250020000040 0x2c00040260002046),(2,.s 0 0x482880020000000 0x2080250100002040 0x402a10300022006 [(59,.dc 0x77c6e)])]),(2,.s 0 0x482210900020000 0x20808c0060000040 0x402891960002006 [(59,.dc 0x77d8b50d1a40cf6)])]),(33,.ds 0x10e [(30,.c 0 0x2084200201020006 0x482010040002000 0x2c00040241002047)])]),(22,.s 0 0x84015800402006 0x20822401c0008040 0x4008051c0082047 [(29,.ds 0x10f3d4ef [(32,.c 0 0x400044120002000 0x2080041200408040 0x480800300402007),(31,.dc 0x4d5273f806)]),(33,.ds 0x43cf5 [(32,.dc 0x759bf5f90d2dc9a1b0330540d),(31,.dc 0x7597e3f49f1b40d)])]),(1,.s 0 0x482094920000000 0x880041200088044 0xc02011bc0002006 [(47,.c 0 0x4048000a0082000 0x80010b80002240 0x480801a00088206),(50,.c 0 0x404004040002000 0x8000c100008a044 0xc800c4240080206),(9,.dc 0x6f4fc1b04d)]),(31,.s 0 0x802840a1002000 0x280084108008a041 0xc82ad0800080201 [(33,.ds 0x57d0e [(45,.dc 0x5f56b2744e0dc05)])]),(33,.ds 0x54d0e [(43,.dc 0x1ee5694540cc626805),(47,.c 0 0x84800020088004 0x2480210101002000 0x40081030008a245)])]
private def c2_10 : Cert := .s 0 0x40001e40800a2085 0x80101281402a00 0x822f0b02480205 [(50,.s 1 0x840042080043 0x840602004a0a40 0x808a4242002a07 [(24,.ds 0x579243103d [(42,.c 0 0x84040200020200 0x45043000000 0x80004242002285),(6,.c 0 0x84020200022200 0x5043002040 0x808a4242000245)]),(36,.c 0 0x2084000040420202 0x800410000828c4 0x2800881042002287),(7,.c 0 0x2084000200420202 0x80064040082880 0x2800884242002283)]),(61,.s 0 0x20001140800a2084 0x80121a80402a00 0x2080884a42420205 [(32,.ds 0x12640c8a [(41,.dc 0x7bdbe5393733cb22744e0f415)])]),(30,.s 0 0x4800101200422084 0x80060041082802 0x882211a43400006 [(0,.ds 0x6 [(6,.c 0 0x4002300801422004 0x80121200002840 0x82020a42420005),(36,.c 0 0x4082300800420004 0x80001041002880 0x802040842422085)]),(6,.ds 0x33 [(41,.c 0 0x80020001420004 0x82010802080840 0x4002030842022006)])]),(59,.ds 0x7780f [(41,.c 0 0x4880014903000000 0x820200000a0a80 0x802010982022287)]),(47,.ds 0x17e [(1,.dc 0x52c9a0d40e),(41,.ds 0x52c35 [(24,.c 0 0x80020080022200 0x10983002040 0x808309020002c5)]),(6,.c 0 0x4080300a80422200 0x11183002840 0x80810b02480245)]),(1,.ds 0xcc0f [(22,.s 0 0x2110982400000 0x1450800828c4 0x82005302002086 [(41,.c 0 0x800140020000c0 0x82020900480800 0x2000982402046)])]),(6,.ds 0x33 [(24,.ds 0xc2 [(17,.dc 0x6395d5354347906338c705405)])])]
private def c2_11 : Cert := .ds 0x16455d3248cfc1ec6c [(23,c2_5),(10,c2_6),(46,c2_7),(51,c2_8),(58,c2_9),(25,c2_10),(30,.ds 0xf5 [(45,.c 0 0x80000040522000 0x80020122000a840 0x8800012601808c5),(59,.ds 0x77d0f [(41,.c 0 0x4884010821000000 0x820200000a8884 0x80601084002a087),(0,.c 0 0x4084100060102000 0x210180102a880 0x882000a40128085),(2,.dc 0x64816)]),(0,.s 0 0x4084100001520004 0x2080061220008840 0x21261502885 [(49,.ds 0x18b [(6,.dc 0x1bf6396448cea308a52386c)]),(35,.c 0 0x600014002102a004 0x80121800502800 0x20800408405280c5)]),(33,.ds 0x54d0f [(2,.dc 0x64816)]),(2,.dc 0x64816)]),(47,.ds 0x17f31c4d [(41,.s 0 0x84030800402005 0x6080000100028242 0x60008200210a2a07 [(7,.s 0 0x800200800a2a80 0x200401098040a000 0x84830900400a03 [(24,.dc 0x6fd925f94f5151a40cc61343d),(29,.s 2 0x2000820020008201 0x2000010900428080 0x30980402201 [(1,.c 0 0x80000880422280 0x301a0002000 0x80820020408202)])]),(31,.ds 0x7ad4f3f80e [(62,.dc 0x7d49b1f45b)])]),(33,.ds 0x10d [(45,.c 0 0x80200080422200 0x2a010a840 0x80a00220080ac5),(0,.s 0 0x40049000a1022800 0x208000018050a000 0x80800321500ac1 [(2,.c 0 0x4080100221002a00 0x200410010042a040 0x84800300520a05)]),(2,.ds 0x64816 [(32,.c 0 0x60001002210a2200 0x8010010050a040 0x6080800200520206)])]),(0,.s 0 0x4004b000a1022800 0x208010198050a040 0x80800921500885 [(9,.dc 0x1be65d7d5b91e3fcea3084e)]),(2,.ds 0x64816 [(32,.c 0 0x40001000210a2200 0x208000110050a040 0x4080900100520206)])]),(59,.s 0 0x8043108800a2005 0x400210518110a002 0x4880035201080a07 [(29,.s 0 0x1252a0022080 0x8230018010a202 0x880231220000207 [(35,.ds 0x11a [(38,.c 0 0x880004820008000 0x80120000100280 0x80010088000a287)])]),(7,.ds 0x3a [(45,.c 0 0x5280022a80 0x8020008010a000 0x880001200180a01),(50,.ds 0x6589a [(0,.dc 0x4c92330ca71f807)])])]),(9,.s 0 0x84310a80002200 0x21e018018a005 0x60800e5201080207 [(7,.ds 0x3a [(45,.dc 0x5aced29c9a),(50,.dc 0x7ad954c92330ca51f40e),(29,.ds 0xef [(0,.c 0 0x800849a0102000 0x200206128000a000 0x80021b00100281)])]),(29,.ds 0xed0d40e [(61,.c 0 0x801840a0002200 0x200011198010a000 0x80030b00100205)]),(6,.s 0 0x4006314981002000 0x1a108008a045 0x862b0b00080207 [(20,.ds 0xa6 [(45,.dc 0x5a936)])])]),(33,.ds 0x10d [(45,.dc 0x5ac3705806),(0,.ds 0x5d05c07 [(29,.c 0 0x21841a002a080 0x2080140280002040 0x82000300528085)]),(2,.dc 0x7b5bf54cea3089b23415)]),(2,.s 1 0x1e0000082841 0x4006054921580840 0x20063b090052a007 [(36,.s 0 0x86300900520000 0x6080041001080842 0x6006081901502007 [(29,.dc 0x7ad5f55d233bc0d)])]),(0,.ds 0x7 [(29,.c 0 0x1050a00220c0 0x208234098050a000 0x800a1920500041),(11,.c 0 0x40043050800228c0 0x208204088050a000 0x800a58005008c1)])]
private def c2_12 : Cert := .s 1 0x2008041200400044 0x2004370810084840 0x8925252484806 [(49,.ds 0x7cd8c4cc3b07405 [(6,.ds 0x35 [(1,.c 0 0x88121200084004 0x82000000400840 0xa025242400006)])]),(32,.s 1 0x10064010084084 0x6000061200480002 0x60100053120040ce [(44,.s 2 0x900102080049 0x5110404044 0x8010501008400d [(1,.c 0 0x90100000484008 0x80001310000044 0x1080521240000e),(33,.s 1 0x80000300400000 0x904100084004 0x8080420240004d [(28,.c 0 0x80100102000048 0x80804010000000 0x80430240004d)])]),(0,.s 1 0x80020300000040 0x100051104040c4 0x90865212004085 [(3,.c 1 0x21112000008 0x80025210404080 0x8084030240000d)]),(47,.ds 0x5f8e4 [(52,.c 0 0x4090001000400084 0x80020300080040 0x10821202480006)])]),(62,.s 0 0x4080814840400000 0x90061010084804 0x401080505200404d [(33,.ds 0x17d4dd0e3d433 [(3,.c 1 0x840010084804 0x80014210480800 0x8084024240400d)])]),(52,.s 0 0x94211000400004 0x800602000808c1 0x108052424000c7 [(44,.dc 0x1a7679674c90e0cc05),(51,.c 1 0x80260000080040 0x80552004800c0 0x88a21242400003)]),(7,.s 0 0x84a14840004080 0x88021210480800 0x880524240408b [(42,.dc 0x54ce6),(61,.ds 0x1ed [(0,.c 0 0x8c021a00400800 0x2080804040004080 0x8825242004889),(3,.c 0 0x8c031a00400800 0x2080800000084080 0x8825242084888)])]),(0,.ds 0x5 [(38,.s 0 0x84004810404800 0x2088260200000004 0x802421200484d [(44,.dc 0x6796247ce32dc72)]),(3,.ds 0x1d [(47,.s 1 0x8821010000804 0x84321a10400800 0x88800a0240000d [(14,.c 0 0x88121200004004 0x2084200000400008 0xc82120240000d)])])]),(3,.ds 0x1d [(47,.s 0 0x84810800484800 0x2088021210000004 0x8a2120208480e [(44,.ds 0x19e59d2327c7717c16 [(33,.c 2 0x2000800212000806 0x110010484808 0x208001020040000e)])])])]
private def c2_13 : Cert := .ds 0x133 [(44,.s 1 0x8004011200848 0x80100211284202 0x8a004b02000a4a [(52,.s 0 0x80100001080201 0x888000300200844 0x818104202200205 [(1,.c 0 0x888100000280004 0x90004102000840 0x818004202200206)]),(0,.s 1 0x82000300000a00 0x2002104111204004 0x2080004213200a4d [(35,.dc 0x4785c)]),(2,.s 1 0x2000902000840 0x80100200084a42 0x82004b13200206 [(3,.ds 0x18c4105f0780e [(35,.dc 0x47c5c)])])]),(52,.s 1 0x10064000080884 0x480c260101280840 0x81c0041022000c7 [(9,.s 0 0x90004003080000 0x88c260100200040 0x81c004302200243 [(62,.c 0 0x4090004002000000 0x80060100200240 0x810060202080205),(7,.ds 0x3a [(24,.dc 0x779a7679964c90633c3d)]),(2,.s 1 0x80260000080202 0x800064103080040 0x880200302200247 [(50,.dc 0x1dd64d37438cd31caf0d417)])]),(33,.ds 0x10f [(32,.c 0 0x90004001080084 0x4080000300200002 0x48100442020000c7),(50,.c 0 0x14044000200084 0x80040201280802 0x8900042020000c7)])]),(1,.s 1 0x80060200200a40 0x40408102840c4 0x80024212084a8e [(32,.c 0 0x8800041020040c0 0x80060210280004 0x80000031220024e),(49,.dc 0x6fd8e53d0f26c7317c4f0f816)]),(19,.s 0 0x4086204800000280 0x2880060200280004 0x2806200b0220024c [(51,.dc 0x1de6798f5bd354690e2b84f)]),(3,.ds 0x1d [(42,.s 0 0x4080044a00000280 0xc040111000800 0x8c000b02000209 [(14,.dc 0x1f76f19e555031c84f07c16),(2,.dc 0x6fd924d91f43d03398c613c16)]),(59,.ds 0x1d9 [(62,.c 0 0x4080004000004208 0x82020912000800 0x4802000b0200020d),(2,.c 0 0x84204001004208 0x82020912000800 0x806200b0200020d)]),(2,.s 1 0x2002000912200000 0x6004204011204208 0x4006220b0200020d [(11,.c 0 0x4084204800000008 0x2082020002000800 0x600200420220000d)])]),(2,.s 1 0x2002240902200040 0x6084060200200a40 0x82224b13004a04 [(0,.ds 0x7c5dd4cd0d30cad1cc05 [(28,.c 0 0x4084204010000004 0x880060902000040 0x800004b12000245),(50,.c 0 0x84004001004200 0x2080060002000840 0x2804000202200245)])])]
private def c2_14 : Cert := .s 1 0x2080021211200a00 0x2006311911284080 0x886270b02000a41 [(43,.ds 0x56d4523c1d [(52,.s 0 0x8c0101002800c0 0x4080001205020a02 0x401c080306220242 [(0,.ds 0x1f222807 [(2,.c 0 0x4094080002020000 0x80001301200844 0x10081207200205)]),(2,.ds 0x192519273389b22815 [(21,.s 0 0x4094000002020000 0x80090100280800 0x10081202080806 [(9,.dc 0x7dd97579422684f)])])]),(26,.s 0 0x6080081201084002 0x82010904000084 0x6000001a070000cf [(50,.c 0 0x84080002000008 0x20800010010848c0 0x802060848cf),(11,.c 0 0x4080080000000888 0x2082011802000040 0x2090a0600080f),(51,.ds 0x7bd9e5751a358c726c3a0cc0f [(49,.c 1 0x82000001000002 0x2081204084080 0x800012070000cb)])]),(1,.s 0 0x840808100a4004 0x82011300000ac0 0x81212084ace [(51,.c 0 0x880802000a4040 0x82011810200280 0xa010a020202ca),(21,.ds 0xab [(49,.dc 0x6395a2688e1c83e)])]),(7,.ds 0x3f [(50,.c 0 0x20800002000a4280 0x84001011200800 0x2004080202220209)]),(2,.s 0 0x80090002084049 0x86000900020a00 0x2006011a1322024d [(62,.ds 0x1f76391e4189b0cc1f [(0,.ds 0x48c05 [(28,.dc 0x38c36)])])])]),(26,.s 1 0x8061204080844 0x40801400410848c0 0x8a231b47004004 [(50,.c 2 0x4060046080849 0x65201084886 0x8000124300004f),(1,.s 0 0x88121204004084 0x82050900080840 0xa035b4600000e [(52,.c 0 0x88160000080880 0x90014142000040 0x18065246000806)]),(38,.ds 0x133 [(44,.s 0 0x80100204084005 0x2088004001000848 0xa004b0600084d [(52,.c 0 0x88100100000840 0x90004003080000 0x18004306000845)]),(3,.s 0 0x80000205084085 0x82260902000800 0x400a204b0600008d [(61,.dc 0x7ad4e1743a)]),(0,.ds 0x6 [(51,.c 0 0x88024205000000 0x2092240800004080 0x18020a060040c1)])]),(0,.ds 0x18c5b0f517c3507405 [(32,.ds 0x104 [(42,.c 0 0x4090001001004000 0x80040102000008 0x1000130600408d)]),(35,.c 0 0x4088160000000880 0x2080001805000004 0x806084600084d)]),(3,.s 0 0x82310902004080 0x88061204080804 0x400a231b4700000c [(61,.c 0 0x80010942000008 0x2080100000084880 0x812134608488c)])]),(22,c2_12),(47,.ds 0x5f40d [(52,.s 0 0x4014301000220084 0x80030300200a40 0x90821202000a87 [(24,.ds 0x6f19f599273088e13817 [(50,.c 0 0x94021000020004 0x80800003000000 0x108212020002c5)]),(19,.ds 0x1bc2ac9f13817 [(51,.dc 0x69d9e5ad4b438ae2684f0e836)]),(51,.dc 0x6f1a76796753942438ab23c3f)]),(6,.s 1 0x821011084804 0x84321210020a02 0x80810b03084246 [(0,.ds 0x47c05 [(32,.c 0 0x4080101011024004 0x80800102000040 0x821213004205)])]),(2,.s 0 0x4084b000010a4004 0x80031300200a00 0x821203084a0f [(28,.c 0 0x4084310102000008 0x80021a10020200 0x810b0202020f),(35,.c 0 0x2080001801200004 0x40801200000a0a08 0x600090100322020f),(61,.ds 0x7ad45 [(32,.dc 0x12341407)])]),(17,.ds 0x8b [(14,.ds 0x1d81f [(33,.c 0 0x4088100200024080 0x2084210100200008 0x400ca1030202000b)]),(3,.ds 0x1f [(35,.dc 0x59d1b)])]),(3,.ds 0x1f [(35,.dc 0x16746c9f)])]),(38,c2_13),(52,.s 1 0x10061000080884 0x843600410a0802 0x8900110430000c7 [(32,.c 1 0x80001201200202 0x48001011032200c0 0x880060302080247),(21,.s 0 0x94310000020280 0x88021200280804 0x18101242220287 [(62,.dc 0x7dd23434f6338ad2688f13c15)]),(9,.ds 0x43c4e [(2,.c 0 0x4014361000000004 0x80040201080202 0x890031202000247)]),(33,.c 1 0x80040201080842 0x40143400420a0840 0x90010243000087)]),(17,.ds 0x8b [(1,.s 0 0x84160800024800 0x80a151300200004 0x88802124220480e [(6,.s 0 0x88120200024004 0x86011900000840 0xe030b42020006 [(28,.dc 0x6496750d264690339c8a)]),(28,.s 0 0x884110900020080 0x88061010000004 0x80c07094200000e [(33,.dc 0x19e6495650d0f40ce70fc16)]),(7,.ds 0x3a [(50,.c 0 0x880001200204080 0x84060000020800 0x80400124222000a)])]),(14,.s 1 0x82230100004000 0x400a311300220084 0x8802124220404d [(42,.s 0 0x88040000024084 0x4080011300000000 0x400804124202000d [(50,.c 0 0x4040042020008 0x80041000004000 0x8000024200408d)]),(50,.dc 0x1932b03f)]),(2,.s 0 0x4084100042020049 0x82211311000800 0x280004125320084d [(35,.c 0 0x6080101011220004 0x880060800000800 0x280000185320004d),(41,.c 0 0x6082000001020004 0x884030110200800 0x280601014222004d)]),(3,.ds 0x7cdd93d41d [(42,.s 0 0x4080001211020880 0x84050900000000 0x4011b53000809 [(51,.dc 0x1bf6795450923468e330c8e)])]),(30,.ds 0x1f3764f5 [(42,.c 0 0x400c050800020080 0x80041211000800 0x408c000242020001)])]),(30,.ds 0x3d41d [(42,.c 1 0x41210080884 0x84050801084800 0x8000125300408f),(1,.s 0 0x88121200004084 0x884010810280840 0x80c031a4220004e [(49,.dc 0x7798f52d232b89a0d817)]),(59,.ds 0x1d9 [(62,.c 0 0x4080000040084008 0x82031812000800 0x4802010a4200000d),(2,.ds 0x17 [(50,.dc 0x19327c77)])]),(2,.ds 0x17 [(50,.dc 0x19327c77)])]),(1,.s 2 0x82021212000a02 0x41319100848c0 0x84050b00200242 [(2,.s 0 0x804151800004004 0x160112080848 0x88000130200424e [(49,.c 1 0x2001000200044 0x80121200284a40 0x82020202000a0e),(21,.ds 0xac [(44,.c 0 0x80100000084a08 0x80010902200000 0x11b02000a0e)])]),(3,.ds 0x1f [(35,.dc 0x16746c9f)])]),(2,.ds 0x17 [(50,.c 0 0x84000001084248 0x2080061012000800 0x280404020220024d),(32,.dc 0x1df55d0507407),(3,.ds 0x1d [(42,.dc 0x55d4546c9f),(59,.c 0 0x4080300001084208 0x82031812000800 0x4802310a0200020d)])]),(3,.ds 0x1d [(42,.dc 0x6fd965190f4185c13c1e),(59,.ds 0x1d9 [(62,.c 0 0x4080001800004208 0x82030112080800 0x4802011302000209)])])]
private def c2_15 : Cert := .s 1 0x28080c1000209040 0x20800010017840c0 0x8883e0001529208 [(23,.s 1 0x8021010088048 0x22740108a0200 0x8a2c104002d248 [(35,.s 0 0x2880040800809040 0x80020050080203 0x280804504000924b [(43,.dc 0x7ad9e5792327c8f1343703405),(17,.dc 0x48c8d)]),(52,.ds 0x1de5500f [(0,.c 0 0x8882c0000021000 0x90005040808040 0x8180e4240801201),(33,.dc 0x4387c)]),(33,.s 0 0x88014000828048 0x20822c0050084000 0x80802500ac24b [(59,.c 1 0x82200200008202 0x22040500ac000 0x8001425080420b)]),(1,.s 0 0x808055000808040 0x800e0050085000 0x88808104002d24a [(49,.ds 0x77dbd62d363d4bc2688a1ec1e [(41,.dc 0x1de53d3227c8f1f8721981f)])]),(0,.c 0 0x8880c400000d040 0x2082221010020200 0x280a240040829249)]),(28,.s 1 0x2105000020b 0x80025a10420080 0x803c0a4040920b [(20,.ds 0xa7 [(40,.c 1 0x50000100048 0x1c00500200c0 0x8009025010020a),(6,.c 0 0x88384000100000 0x80001a10020040 0x8004a40120243),(33,.dc 0x6f96f59d5f55d0e3d4a507405)]),(40,.s 0 0x8001004040020a 0x480120010020080 0xc081c004002928a [(6,.c 1 0x400130010000040 0x90040429040 0x4801a0250009202),(33,.ds 0x10e [(30,.c 1 0x50000408008 0x400140050028080 0x48001025040000a),(3,.c 1 0x10010400208 0x8081c0010028080 0x8880d020040820a)])]),(6,.ds 0x36 [(1,.c 1 0x400121010008040 0x85840429040 0x4801a4250001202),(58,.c 0 0x88280800029000 0x480005050000040 0x408084250409201)]),(58,.ds 0x1d6 [(1,.c 0 0x8880c0800429000 0x480004050000008 0xc080c524000920a)])]),(40,.s 1 0x20800c004000d040 0x24101700000282c8 0x4901a0041725208 [(1,.ds 0xe [(43,.c 0 0x8808000010c008 0x4900100002202c0 0x41800020012928a),(33,.s 0 0x8140000428048 0x410150040304080 0x49800024000c2ca [(59,.dc 0x779bc588a7234720e81f)]),(14,.c 1 0x400060000028048 0x15000070c0c0 0x48003004072020a)]),(33,.ds 0x10d [(20,.c 0 0x20801002000240c0 0x8880d0000100000 0x28180c0240020248)])]),(49,.s 1 0x8208004010d000 0x4021240001a8089 0x4801a1241685009 [(6,.ds 0x13435 [(22,.s 0 0x80104040085040 0x482020000008001 0x408025240405041 [(1,.c 0 0x88001200400040 0x48212000008c000 0x408125240085042)]),(24,.c 0 0x88005201000040 0x482120000028200 0x4081a1240021241),(1,.c 0 0x88181200084040 0x482020000128200 0x408025240021242)]),(9,.ds 0x6f58e56cc42b07e1cc4d0f80d [(36,.c 0 0x888180000085080 0x482001001300000 0xc0a08000010120b)]),(1,.s 1 0x80a000200708000 0x821800401ad080 0x88808524060500a [(41,.c 0 0x888004000604080 0x820200000a0008 0x8080200406a900a)])]),(35,.ds 0x11b22c05 [(19,.s 1 0x8065000080048 0x400160800480280 0x4881050401012c8 [(43,.c 0 0x88080000181000 0x24800018002000c0 0x40800080010128a),(21,.dc 0x2b83b07c0d),(1,.ds 0xd [(20,.c 0 0x8144800100088 0x800141000080040 0x88800504010024a)])]),(38,.s 0 0x80004800500080 0x2480120001200209 0xc08160800509249 [(1,.c 1 0x400160000200248 0x800448007000c0 0x48012080050920a)]),(30,.s 1 0x2400160000200049 0x20800408017200c0 0x48012004150900b [(36,.c 1 0x2808041001201040 0x2080101801720080 0x88804084050104b)]),(1,.ds 0xd [(41,.c 0 0x8880008000090c0 0x80020000600000 0x80800000062924a),(44,.c 0 0x808100800429000 0x80101000300040 0x88800000010920a)])]),(38,.ds 0x133 [(1,.c 1 0x410160000088248 0x4400078c0c0 0x49012020070120a),(19,.s 0 0x90100000480288 0x2880260200200040 0x2818004200701248 [(58,.c 0 0x2080204000001000 0x888040200680040 0x2c18200200601208)]),(0,.s 1 0x2080240001508000 0x241036400000c288 0xc90120201700249 [(12,.c 0 0x88004000600080 0x2490320001000208 0xc18160000601249)]),(33,.c 0 0x888004201204040 0x2480340000008280 0xc181002007002c8)]),(1,.s 1 0x41200200242 0x4101600003a00c8 0x4900a124010520a [(22,.c 0 0x8121000400008 0x41014004008c0c0 0x49802124000508a),(15,.c 0 0x888180200204040 0x490060040000280 0xc180002402082ca)]),(33,.s 1 0x2080240001508000 0x24103c00000ac208 0xc90000201720249 [(7,.ds 0xf62d43b [(43,.c 0 0x880000001a8088 0x2090080001204000 0x1808020010c209)]),(30,.c 0 0x881400000ac040 0x2490200041100008 0xc18040240728049)]),(30,.ds 0xf7 [(22,.c 0 0x88001000484000 0x2490360000008008 0x4181210404010c9),(0,.c 0 0x888340000029040 0x2090001041204080 0xc1806004010d0c9)]),(0,.ds 0x5 [(45,.c 1 0x410001000028248 0x8020100000d0c0 0x490200000721209),(17,.c 0 0x881000000240c0 0x2490021001300008 0xc180e0000121049)])]
private def c2_16 : Cert := .s 0 0x840c0840625000 0x2240331288800 0x480090271085a09 [(61,.ds 0x7ad23 [(32,.c 0 0x80084020085004 0x2480001100028008 0x40008430042520d),(38,.c 0 0x480004020084808 0x2084000800408200 0x404004a00401a0d),(2,.s 0 0x484010840400209 0x208008102000c800 0x4000802600a4a0d [(12,.dc 0x5149f22865)])]),(59,.s 1 0x400000051080a08 0x62049310ac800 0xc0621094002920d [(36,.ds 0x4909b [(1,.s 0 0x4820009200a4000 0x880001010001804 0xc0200094002120e [(50,.dc 0x649273d89b228771944e07815)])]),(33,.ds 0x10d [(40,.ds 0x5180f [(30,.ds 0xf7 [(17,.c 0 0x480000061004008 0x880010010000800 0xc0001024002000e)])]),(1,.s 0 0x484004030004800 0x882000300088004 0xc000042100a4a0e [(30,.ds 0xf5 [(17,.dc 0x10d3d8ef38c8a1dc5f07815)])])]),(1,.s 1 0x20008100a8804 0x804014130085800 0x886010940029206 [(3,.s 0 0x482014920004000 0x880000010089804 0xc0201090002920e [(50,.dc 0x65cf61f44e07815),(30,.dc 0x1473d49a2387d)])])]),(6,.s 0 0x486210800020200 0x80000200089047 0x402005231025a07 [(32,.ds 0x15a40c9a [(22,.dc 0x2c89e)]),(30,.ds 0x1233d49d [(11,.c 0 0x484010840400000 0x82201000028840 0x402200240029007),(22,.c 0 0x484010850484000 0x82201020008040 0x400001270085047)]),(22,.c 0 0x484010810484800 0x82205020008040 0x400005230085847),(43,.c 0 0x482090820084200 0x84001011028840 0x406010a00029247)]),(38,.s 0 0x80040a21684200 0x2240100209007 0x480004a10401a07 [(50,.s 0 0x84004011404800 0x80040200089007 0x400004211005a0f [(21,.c 0 0x480004000004a08 0x84000000288000 0x404000200201a0f)]),(3,.ds 0x1d [(28,.dc 0x4dd1a39cb21984d03805)])]),(36,.s 0 0x4000c0060284209 0x80241011201802 0x48620094042120b [(2,.ds 0x15 [(32,.dc 0x1072dcab2386503405),(50,.dc 0x6495d2c89d22875)])]),(1,.s 0 0x40d0830684800 0x402040100228208 0x4800802300a5a0a [(30,.ds 0xf5 [(33,.ds 0x1d66f1533dcef23415 [(21,.ds 0x1bf3d87717c1e [(29,.dc 0x6f1473a8af)])]),(2,.ds 0x16 [(29,.dc 0x5191e3a8b6),(11,.dc 0x2385f)])]),(2,.ds 0x16 [(11,.dc 0x1d66fd5f54d462285f07815),(29,.dc 0x15a5191e3a8b6)])]),(2,.ds 0x17 [(11,.dc 0x1bf50cf51f816),(29,.dc 0x47cea2dc8f)])]
private def c2_17 : Cert := .s 1 0x2006250900008040 0x6000140200e080c5 0x6214b31604805 [(43,.s 0 0x4086010800800280 0x2080000301008046 0x2006090a31004a06 [(21,.s 0 0x400401080020020a 0x2000300208085 0x4080080200004a8f [(29,.dc 0x1bf5790d3b84f0e81503405)]),(0,.ds 0xc20fc07 [(61,.ds 0x1eb4681e [(32,.dc 0x6fd5a435073a8bc1c83d05405)]),(3,.ds 0x1d [(14,.c 0 0x4004080000804208 0x82000100808000 0x408400020000028d),(28,.dc 0x1f657d1a434e70e81e05405)])]),(3,.c 0 0x4084010800800288 0x8208013000c800 0x6004080231004a0e)]),(41,.s 0 0x4000004061a0020b 0x2006010900e08040 0x86030940404a0b [(28,.c 0 0x40800041408080c8 0x84030810400200 0x401094040824f),(7,.ds 0x3a [(24,.c 0 0x86014900008080 0x80020001000000 0x6020940008209),(29,.c 0 0x80014900600080 0x2082020020008000 0x2096060020b)]),(2,.ds 0x17 [(32,.dc 0x6f14e2e8af1d84d0741603405),(50,.dc 0x6493731cb2)])]),(1,.s 0 0x80100200a04a80 0x6050900e08040 0x86014b40400a0a [(28,.c 0 0x4114810c00084 0x140140808048 0x800043500002ce),(29,.c 0 0x1440602000c8 0x82050b00600200 0x80004a6040824e),(2,.ds 0x15 [(30,.s 0 0x4110840c08008 0x80140000a04840 0x8000024000c80e [(49,.c 0 0x80100200604004 0x82000000800840 0x2000240e0800e)]),(3,.ds 0x62c1f [(35,.dc 0x167468b2)])])]),(30,.ds 0xf5 [(11,.c 0 0x4084310800600004 0x20820402000088c0 0x10a40e008cd),(3,.c 0 0x4084110800800088 0x208224007100c000 0x400410027160400d)]),(9,.ds 0x4e [(32,.c 0 0x6080004211a00084 0x8004012000c040 0x200014023120424d),(3,.c 0 0x4084110800800288 0x208224403100c000 0x400410423120420d)]),(3,.s 0 0x4080100a00e00084 0x208204403100c800 0x4214b3160480c [(0,.ds 0x6 [(35,.dc 0x1f55951a)])])]
private def c2_18 : Cert := .s 0 0x41009c0442008 0x2000520284002201 0x42234404528d [(51,.ds 0x6755e2d4a52487619846 [(58,.s 0 0x400002800040209 0x2000082040007000 0x408080244407209 [(8,.ds 0x47 [(13,.dc 0x1d76795e1b84d11405)])]),(7,.c 0 0x80a0800046088 0x2000002040141000 0x20084a0244403209),(3,.c 1 0x82040105000 0x8002a04540000 0x85a0244405209)]),(58,.s 1 0x2080007804 0x4082904440800 0x4040009c440720d [(8,.s 1 0x400002904000800 0x820c0047800 0x400000bc4407301 [(50,.c 0 0x4080040407100 0x2000002200042800 0x2400080244045301)]),(33,.s 0 0x400082000044a00 0x20000001c0042008 0x4000023c4402a0d [(50,.c 0 0x2000080200044004 0x4002004440a00 0x240400024440220d)])]),(43,.s 2 0x4402104005884 0x80100040b09 0x208000738d [(35,.c 1 0x402080002808 0x82804040a80 0x40088410338d),(33,.ds 0x10f [(3,.c 0 0x4080180144008 0x2000002000040a00 0x4002384100a8d),(20,.ds 0xa4 [(11,.dc 0x17817)])]),(20,.ds 0xa4 [(11,.c 0 0x4080000040908 0x2000402080140000 0x200048008400298d)])]),(11,.s 0 0x4100a80403185 0x122080102808 0x200002024014118d [(46,.c 1 0x2040100908 0x402804440800 0x40004450318d),(26,.c 0 0x4100a04040084 0x20000020c0041800 0x2000020ac410118d)]),(20,.s 1 0x4500184102000 0x940140309 0x45020c400638d [(33,.c 0 0x2000100200044084 0x4002184142000 0x20040003c400230d)]),(8,.ds 0x7b9674ad0e3d445 [(32,.c 0 0x2100041100 0x2000122000006000 0x520304407301)])]
private def c2_19 : Cert := .s 1 0x2081700805 0x4005a2015042800 0x4005208947023c5 [(59,.s 0 0x4400102800042080 0x2051000b0b 0x4c081000c000338f [(20,.s 0 0x1008c004030b 0x102090102084 0x808000050002b8f [(62,.c 1 0x4000002040000a08 0x402890042800 0x40004000d010230d),(46,.c 1 0x2010002884 0x8000002840140900 0x800040005010238f)]),(41,.ds 0x14b [(24,.c 0 0x808000880041084 0x22001042000 0x8080200c000330d)]),(46,.s 1 0x2001001984 0xc000002841040a00 0xc00040004000338f [(28,.dc 0x7c5df5dd2e3d4e413445)])]),(3,.s 1 0x2805700004 0x820c1141003 0x4005208c4601a0f [(28,.s 0 0x8002800541004 0x4400120010040280 0x44081020c010128f [(43,.c 1 0x2010101004 0x400080810040280 0x40040288010128f),(46,.dc 0x5d4f7)]),(7,.ds 0x3e [(22,.c 0 0x8000800440088 0x422000040800 0x84200c040100b),(21,.c 0 0x8002880201080 0xa00c0240800 0x848204004120b)])]),(30,.ds 0x11b3d4c619405 [(1,.ds 0xd [(7,.c 0 0x8000800740080 0x422014040800 0x8420054703002),(6,.c 0 0x8002800541004 0x400520014042840 0x408522054103006)])]),(1,.ds 0x1980e [(21,.s 0 0x400102880040a80 0x81a0080200000 0x4080a2000001b86 [(46,.c 0 0x8080800041084 0x402000240800 0x8480000201306)]),(20,.c 0 0x8182080142004 0x1008900029c0 0x84028041003c6),(22,.s 0 0x400520810442000 0x20000409c0 0x4005200900031c6 [(51,.c 0 0x8002800440080 0x400520010042040 0x408522010403102)])]),(12,.ds 0x66 [(21,.c 0 0xc008080080241000 0x2880200984 0xc408520800001385),(22,.c 1 0x400522010000800 0x28000411c0 0x4005200904019c5)])]
private def c2_20 : Cert := .s 0 0x40043001c02031c0 0x8002091702804 0x180a21405411cc [(61,c2_18),(14,.s 1 0x804002184700000 0x4007a2000140209 0xc0452018460438d [(6,.ds 0x3d435 [(1,.s 0 0x8182000544004 0x420304040240 0x84222c4500206 [(50,.c 1 0xa2000104004 0x4002040540040 0xa0244044246),(58,.dc 0x1d74b10d3f8f7354921dc4d)]),(2,.ds 0x43816 [(50,.dc 0x1d165d4e2dc06),(32,.c 0 0x4400182000044200 0x420304040040 0x4400422204500205)]),(33,.ds 0x10f [(44,.c 0 0x8100204444000 0x2100140000 0x8002244400241),(58,.c 0 0xc082084404000 0x202300040040 0x40c0002c4440241)])]),(30,.s 1 0x2000104184 0x804702204700001 0x80040024464418f [(41,.c 0 0x480c000004640080 0x22000044004 0x80c02004460410f),(58,.c 0 0x80c200204640004 0x400002000044000 0xc0800024460410f)]),(1,.s 0 0x1a0080044088 0x80c102184700000 0x80c0a030464030a [(46,.c 0 0x808000104644080 0x82000140104 0x80848010460030e),(58,.c 0 0x80c080184644000 0x400002000040208 0xc0c00038460030e),(2,.c 0 0x804180104644000 0x22200140004 0x80402030460020e)]),(33,.s 0 0x4004380000044208 0x808002184740000 0x480c20038460038d [(58,.ds 0x75997 [(45,.c 0 0x808200284240004 0x400002080004000 0xc0800020460430d)])])]),(35,c2_19),(46,.s 1 0x400114202840 0x280140040b4b 0x40205570230f [(59,.s 1 0x4000002041000a0a 0x202001041985 0x401040005000338f [(63,.s 0 0x20004004020a 0x2001103085 0x800400040003a8f [(32,.c 0 0x800000000003084 0x2101142000 0x80040010004120f)]),(32,.ds 0x41ca4 [(2,.c 0 0x4010000011042004 0x800002100141000 0x81040011000320f),(0,.c 0 0x4010400010042080 0x800002101141000 0x810400110003309)]),(20,.c 1 0x10002010102084 0x800602000140800 0x810400050002b8f)]),(52,.s 1 0x8002001700804 0x2821410419c0 0x84001447013c7 [(62,.ds 0x1a7418f62d4a7198460d817 [(21,.c 0 0x4010400000200200 0x2140240800 0x10480140041305)])]),(7,.s 0 0x280050242080 0x8002101702808 0x840015450028b [(12,.c 0 0x8282104640000 0x2051001880 0x840014460128b)]),(12,.ds 0x107390c42d8651383703406 [(21,.dc 0x4b0af1784507805)])]),(58,.s 1 0x2041000b0b 0x80c282101041840 0x80c0001d420334f [(22,.c 0 0xc202080440008 0x410002150002840 0x41c0002d040310f),(63,.c 0 0x400280040242208 0x800002181203840 0xc000003c400124f),(33,.ds 0x434ff [(13,.c 0 0x80c280180042040 0x400002041002a00 0xc0c0003c0000347)])]),(59,.s 0 0x40003000c004220a 0x102281103185 0x4808000340001b8f [(50,.s 1 0x2201101107 0x10002051142080 0x1400025000338f [(11,.ds 0x2945c [(41,.c 0 0x10002000042084 0x804022000001800 0x81400004000318f)]),(41,.c 0 0x10020010042084 0x804002001041000 0x81402005000330f)]),(28,.s 1 0x201d0100008 0x220210041185 0x40000023c010138f [(44,.c 0 0x808002200041004 0x102110100000 0x80810025000130f)]),(41,.c 0 0x4808000180041080 0x10022001042804 0x8180201c000330f),(52,.ds 0x1a60f80f [(62,.dc 0x7c92c40cfd2586517c4f05405)])]),(26,.s 1 0x2085100007 0x3a2001140808 0x1a01c40019cf [(50,.ds 0x19543847 [(7,.s 0 0x10080040040088 0x4002001141800 0x1408024410100b [(41,.dc 0x538f535c65)]),(30,.c 0 0x14020000140008 0x2041041940 0x1002024410114f)]),(33,.s 0 0x40103800c0040008 0x21811009c0 0x100803440409cf [(51,.c 1 0x102005100080 0x8282201140040 0x81002440001cb)]),(52,.ds 0x1a7 [(11,.c 0 0x103a0080140004 0x4000102084000802 0x40100200441011c7)])]),(1,.s 0 0x180040042348 0xc120190702800 0xc0021c070134e [(7,.ds 0x698ac0f81f [(33,.c 0 0xc080180742008 0x10002050202880 0x1c0003d050028a)]),(52,.ds 0x1a65994e4b10d11433 [(30,.ds 0x649624ad0f3d4b6298940dc16 [(41,.dc 0xb2)])]),(33,.s 0 0xc180180742000 0x102040002a48 0xc0003c070034e [(28,.ds 0x4b9073fce313416 [(50,.c 0 0x4000040440248 0x82010140000 0x8025000034e)])])]),(33,.ds 0x438f513806 [(32,.c 0 0x4010182010002084 0x2101340048 0x1008031044234d)]),(9,.ds 0x6713806 [(32,.c 0 0x40101a0011042000 0x2100341084 0x101a20100033cd)]),(0,.ds 0x6 [(32,.c 0 0x40101a0011042000 0x21002410c4 0x101a201050318d)])]
private def c2_21 : Cert := .s 0 0xc00042b58 0x2040101411207000 0x142110000505b5c [(52,.s 0 0x848900004040004 0x100141301150 0x858801144401354 [(38,.s 0 0x104001040a10 0x300241143 0x10100200501b17 [(26,.c 1 0x301000956 0x8004100141850 0x8104205101107),(59,.c 0 0x808100100041000 0x10104001100814 0x818004300101307),(51,.c 0 0x8004001740000 0x10100000040250 0x18104200301303)]),(11,.ds 0x14248d0f3d4b22545b0cc0f [(21,.c 1 0x811040200000 0x40111000240810 0x40900240001917),(20,.s 1 0x10000040040850 0x101204000852 0x10011244140107 [(47,.c 0 0x10110000040000 0x1200140950 0x10901200000947)]),(0,.ds 0x6 [(54,.dc 0x6dc46)])]),(40,.ds 0x5090f3d4b22544f [(12,.dc 0x69d6750cc225065114330940d),(1,.ds 0xf [(6,.dc 0xd729833)])]),(33,.s 0 0x10100041440000 0x848900104300004 0x858800244040354 [(1,.ds 0xd [(6,.dc 0xd529c33)]),(0,.ds 0x5 [(4,.c 0 0x808000205640004 0x10100100140210 0x818900244200205)])]),(1,.ds 0xe [(59,.dc 0x77d9f498f511823),(51,.s 0 0x48900004040000 0x10001000740040 0x58800044500312 [(12,.dc 0x1944f)])]),(0,.s 1 0x10001001700004 0x1141241150 0x10100144501355 [(47,.ds 0x1a16797e [(22,.dc 0xb719434)])])]),(26,.s 0 0x4441044158 0x102110500141001 0x10010124400115f [(35,.c 1 0x104100095a 0x8005800141844 0x810404510111f),(61,.c 0 0x8101604044004 0x2000004540041810 0x200801524410110d),(51,.ds 0x19d [(1,.c 0 0x8101604044000 0x102010400141050 0x10a01524410110a)]),(11,.dc 0x1c358936498f729c5e09c05)]),(47,.s 0 0x110a00442040 0x2000101011202b18 0x800a00041b5f [(14,.c 1 0x800100140012 0x8101300704014 0x881120064034f),(56,.ds 0x70d9d49d1a318b62b8a324837 [(32,.c 0 0x900000143004 0x100100300602240 0x10080120150130e),(1,.dc 0x19e)]),(32,.dc 0x10f418a50780f),(51,.ds 0x19d2940f [(0,.c 0 0x8100a00043050 0x2000901011302000 0x8800200501359)]),(20,.c 0 0x100800042b58 0xa000111210102000 0xa000801210000b5f)]),(59,.s 0 0x105811046800 0x10211004010231a 0x808005151005b1a [(34,.s 0 0x114400144104 0x1451040a03 0x808014140101307 [(56,.ds 0x1c7 [(1,.dc 0x7799e4d52640ca3178450540d)]),(4,.ds 0x27 [(0,.c 0 0x808100400041004 0x5511144810 0x808005051005a05)])]),(33,.ds 0x43415 [(32,.c 0 0x800104201046000 0x100100110102014 0x90000021004030f),(0,.ds 0x5 [(51,.c 0 0x8104001106010 0x802100210042000 0x808000240140319)])]),(0,.ds 0x10305407 [(4,.ds 0x23 [(49,.c 0 0x808005001044004 0x2100000140a10 0x808101040003a15)])]),(2,.c 0 0x800104901046000 0x102111010103804 0x90201094014121e)]),(32,.ds 0x41805 [(1,.s 0 0x140100400441010 0x4510346004 0x14010501000731e [(6,.ds 0x43433 [(20,.c 0 0x100600044240 0x140000510140000 0x40005300102246)]),(33,.c 1 0x4110302014 0x8000100300504310 0x800000421064230e)]),(33,.s 0 0x40104001306004 0x100602319 0x204000420154034d [(28,.dc 0x5910f39cb52484d1143307405),(56,.c 0 0x104001006348 0x100100342000 0x10000020044034c)]),(38,.s 0 0x4401044358 0x2100000510340004 0x210010001000335d [(22,.dc 0x2d833)]),(9,.ds 0x4d [(20,.c 0 0x40100500140010 0x2100001410046004 0x4000110010635d),(2,.dc 0x1b6595071d8660dc2707c16)])]),(38,.s 0 0x104401047001 0x210a000410740004 0x8100000703b5d [(35,.ds 0x11f [(1,.c 0 0x8100800742000 0x100100010002a58 0x8004000701b5e),(51,.c 0 0x8100800043050 0x2100104011302000 0x8004001701359)]),(33,.ds 0x4341e [(1,.c 0 0x8104000706004 0x102100010002b58 0x8000200740b5e)]),(1,.c 0 0x8100400744004 0x102000410040b58 0x8004000703b5e)]),(51,.s 0 0x100e01442000 0x2102100050002349 0x48000e40141359 [(21,.c 0 0x8001e00244000 0x142110400041010 0x4810124020131b),(14,.c 0 0x48100600044010 0x2102011400540040 0x14a01024050031b),(40,.dc 0x14230c0e),(1,.ds 0x4680e [(36,.ds 0x127 [(30,.c 2 0x2001050001152 0x8001c00540048 0x810044050311a)])]),(36,.ds 0x63923 [(56,.c 0 0x100100c00043000 0x8001401502000 0x108101040401348)])]),(30,.ds 0xf609c06 [(33,.s 0 0x110200402107 0x2142100011006810 0x4000024104495f [(21,.dc 0x6d96750cac2484503405),(20,.s 0 0x100200044950 0x2102010010140004 0x210200025000295f [(54,.s 0 0x40100200042006 0x2110010106800 0x4000025000494f [(61,.dc 0x7bd62514f7294971c85b)])])]),(11,.ds 0x5f0cc0e [(12,.c 0 0x40110c00440810 0x2102001400241044 0x14210004000191f)]),(1,.ds 0xe [(6,.c 2 0x8002011050003042 0x111c00504044 0xc40543006)])]),(33,.s 0 0x100001006b58 0x2102110010702005 0x10200740b5f [(54,.s 0 0x110000744001 0x2002000010040b48 0x40010201700b4f [(13,.c 0 0x40110001502004 0x2002100000042840 0x2042000201140307)])]),(1,.ds 0xe [(6,.c 0 0x11c00440a40 0x102100410146000 0x40101010007a46),(11,.ds 0x5b [(21,.dc 0x70d8b50d25458ac1784509c0d)])]),(0,.ds 0x5 [(49,.c 0 0x40100000247010 0x2001001702804 0x4210000050535d)])]
private def c2_22 : Cert := .s 0 0x200980242958 0x2100421291202201 0x4500c20300000bd9 [(50,.s 1 0x2000001011200b58 0x2004021211640000 0x820200045bdc [(13,.s 1 0x800001140012 0x4001201500bd0 0x821200042bc7 [(58,.c 1 0x2000001201000b50 0x2004801001440000 0x800200042b57)]),(20,.s 1 0x4000010100818 0x1210040bc0 0x48012001003df [(14,.c 0 0x4000000144098 0x2100001200040340 0x480120010035f)]),(1,.ds 0xf [(41,.ds 0x14c [(21,.c 1 0x820000005884 0x4020000240800 0x480000020539e)])]),(0,.ds 0x5 [(14,.c 0 0x4000000444218 0x24008010002400c0 0x40482020040039d)])]),(52,.s 0 0x4010621081200200 0x3802019d5 0x10c21200041387 [(20,.ds 0x50ca32505f13c3a0dc2705405 [(51,.c 1 0x110001001d0 0x8a00000140010 0x8c112000003c3),(45,.dc 0x5fd0d29c9216c4e1143d0cc23),(31,.dc 0x1233f8a6)]),(51,.s 1 0x10621001000210 0x2102014011d1 0x10c212000413c3 [(21,.c 1 0x11200200312 0x410631000240000 0x410c20200001393),(58,.dc 0x6859f518b624c6511805)]),(58,.c 1 0x11300200b40 0x210181640050 0x801281401b17),(22,.ds 0xb6 [(40,.dc 0x1f553d423f8941943a),(41,.dc 0x7dd7f2c8961944505405)]),(40,.ds 0x147 [(33,.c 0 0x4010000080040084 0x810001240840 0x10800281000b16)])]),(14,.ds 0x2d8a61d433 [(62,.s 0 0x4000401280600200 0x100020180340058 0xc0130044424c [(8,.c 0 0x21080044100 0x4000810180300000 0x4100c21200404301),(40,.c 0 0x4000000080540018 0x430200240240 0xc2028050421c),(0,.c 0 0x4000800000044004 0x1180740058 0xc2038050421d)]),(51,.s 1 0x2100421200200241 0x2000201000740158 0x500c20200504399 [(40,.s 1 0x2000010000700148 0x20004202002042d0 0xc3020054031a [(58,.c 0 0x8010200440000 0x2400800000244040 0x40880020000431a)]),(1,.ds 0xe [(41,.c 0 0x8000000644080 0x100020000040358 0x880000060034a),(56,.s 0 0x8800000144080 0x100400200640240 0x108c0120050030a [(58,.dc 0x75dc35fd26438b22b87713436)])])]),(40,.s 0 0x10080604388 0x2000020280340050 0x200081020044034e [(46,.dc 0x17750cab25026),(58,.c 0 0x400800080244000 0x10080600358 0x240081020040430e)]),(2,.ds 0x15 [(1,.ds 0x70d4b49cb728c961c83608c0d [(58,.dc 0x7fdd671d232ac940cc26)]),(58,.dc 0x758b7)]),(1,.ds 0xf [(41,.c 0 0x800000444080 0x100020180240050 0x8001802043ca),(56,.c 1 0x400180700008 0x13003043c0 0xc0128044034a)])]),(51,.ds 0x19d2aca51944e [(40,.s 0 0x400420011442000 0x1000024035a 0x408c2001010331a [(61,.c 0 0x8810000141080 0x2000000200440310 0x408c20200503318),(33,.ds 0x43c3e [(3,.c 0 0x8010000540008 0x400800011240080 0x40880020050028a)]),(7,.ds 0x5dd4b508e3318b62b83a [(13,.dc 0x19e538c32dca308c0d)])]),(22,.ds 0xb6 [(6,.dc 0x75d9e4990e39c3303405),(1,.ds 0x70d4b49c0f [(58,.c 0 0x8001800442008 0x500800010040000 0x40880120000311a),(7,.dc 0x6794f438941bc3a07c0d)]),(7,.dc 0x7bd9e52c05),(58,.dc 0x1c36792619c4709c05)]),(1,.ds 0xe70cc0e [(58,.c 0 0x8000a00243050 0x500800010202000 0x40880120000135a),(7,.dc 0x5d94b2b03f)]),(58,.c 1 0x2008801011201000 0x2000201a11240350 0x8800200003359),(7,.dc 0x7159e5f90d298661342707c05)]),(40,.ds 0x14617c27 [(20,.s 0 0x4000000080002bd8 0x2000010290102004 0x2000800210040b5e [(46,.c 0 0x4000010000102184 0x2000400010002a58 0xc10000140b5e)]),(22,.s 0 0x10280403106 0x20080042858 0x440082020004118e [(61,.c 0 0x400430080402818 0x2000800080042000 0x400c2020004199c),(46,.c 0 0x4000010000440188 0x400010042850 0xc1001040310e),(28,.c 0 0x4400810000440080 0x20090040058 0x44008002800011de)]),(12,.s 0 0x4000020000040b98 0x2000410091240040 0x2000c20091001b1e [(58,.dc 0x1eb759473f0e330c9211c37)]),(1,.ds 0x75d42438950f83308c1f0580d [(28,.ds 0xe6 [(8,.dc 0x7597643c47)])]),(2,.c 0 0x400420000042a18 0x4000810000202040 0x6400c20211000a1c)]),(20,.ds 0x7bd2640ce728c4e08c1503405 [(62,.ds 0 [(2,.dc 0x7d8a516c33),(0,.dc 0x1f75fd76438e6134450d41d)]),(7,.c 2 0xc0010010021b 0x201b10140890 0x401290002a8b)]),(1,.ds 0x14b2dc650540d [(7,.dc 0x2585b0e827),(58,.ds 0x759c649d033985b11c3308c1f [(33,.ds 0 [(3,.dc 0x71d0638c1e)])])]),(12,.ds 0x75c65 [(2,.s 1 0x4000800100001850 0x400620900040a59 0x4400c2100160120d [(28,.dc 0x7c5d15f52739cb61944e07805)]),(22,.c 1 0x21110001950 0x4400a21810040880 0x4400c001804011d9)]),(22,.ds 0xb7 [(41,.ds 0x52c17 [(61,.dc 0x7b90716c4708c1f05405)]),(2,.ds 0x17 [(46,.c 0 0x4000200800442008 0x2100400110040850 0x6100e0001000200d)])]),(2,.s 0 0x4400a00800042000 0x100420300002a51 0x6500c21211200205 [(3,.c 1 0x400001111200808 0x100621a11240200 0x500c20300000a0d)])]
private def c2_23 : Cert := .s 1 0x4100041400008d0 0x6a1304040a50 0x4104252c5700284 [(50,.s 1 0x4000000700850 0x81201040956 0x414005241700186 [(41,.s 1 0x40024000001816 0x20040040bd1 0x8440040446013c7 [(24,.c 2 0x40200440003d1 0x840024001001014 0x8400000400413c5)]),(26,.s 1 0x4001001100810 0x850410419c0 0x40042441011d7 [(42,.c 0 0x414044040140000 0x41005040890 0x410005244101187)]),(42,.s 0 0x4040200441007 0x45001140990 0x410005240001b87 [(54,.c 0 0x414040040440080 0x40041001141804 0x450000240101387)]),(9,.ds 0x1de74525310a419c4d0d807 [(38,.c 0 0x410004000040280 0x804000001340050 0xc140002002013c7)]),(12,.s 1 0x410005041000880 0x81001040907 0x4140040400011d7 [(21,.c 0 0x410084040240080 0x44001000200810 0x454004040001197),(22,.c 0 0x14005000440084 0x440000000040850 0x450005040001187)]),(0,.c 1 0x50410009c0 0x44081001140810 0x8440042407001d5)]),(62,.s 1 0x800050004600845 0xc01c0141850 0x8104311c4701215 [(38,.s 0 0x4000044000141104 0x800040184640851 0x810424084701305 [(33,.dc 0x1a64c90d3f8b511405)]),(33,.s 0 0x40100c0040040000 0x800050184700005 0x8100802c4640b55 [(54,.c 1 0x50100200a40 0x100901c0340040 0x100402c0500b05)]),(8,.ds 0x47 [(31,.dc 0x51cfe)])]),(40,.s 1 0x410020040000a10 0xa0081740814 0x4100100c17013c4 [(26,.s 1 0x500000019c4 0xc00c1140850 0x4302c5101194 [(51,.s 1 0x410001100012 0x900401411c0 0x84202450011d2 [(42,.c 0 0x8050204040080 0x410440001140000 0x418400244001112)]),(1,.ds 0xd [(41,.dc 0x53037)])]),(42,.s 0 0x48050200041084 0x40041040b12 0x580002c0501306 [(46,.dc 0x5d4a6),(58,.dc 0x75da7434fe2c865114260540d)]),(46,.s 1 0x100000019d4 0x80041340850 0x10410041701384 [(1,.ds 0x69d443d8b72b02505c0d [(11,.s 1 0x10080040040850 0x8004100006008d0 0x810480040641106 [(20,.dc 0x1d92905f0dc27)])])]),(33,.s 1 0x10081700044 0x90040040352 0x8480002c1700b16 [(7,.c 0 0x848080200440800 0x10010000340280 0x8580002c1000a92)]),(1,.s 1 0x30000700800 0x8480a0080041804 0x8480100c0701316 [(6,.c 1 0x48000080101844 0xb0000440840 0x480a00c0141206),(7,.c 1 0x300a80 0x100b0000740000 0x100a00c0041a92)])]),(42,.s 0 0x440205440203 0x40140141910 0x10405244101397 [(31,.ds 0x755b748cff [(8,.c 1 0x45001000902 0x40040080141800 0x40005285501303)]),(51,.ds 0x1d56dd9f48cf5 [(8,.s 0 0x8045204440000 0x410440001140200 0x418401244401303 [(54,.c 1 0x441201400000 0x48040000141000 0x48401241501303)])]),(54,.s 0 0x440040100040880 0x40201141107 0x450401300401b07 [(30,.c 0 0x410040041540000 0x40441000040802 0x450400240101187)]),(58,.c 0 0x410044041440000 0x41104040a10 0x410005244001307)]),(1,.ds 0xf [(41,.c 1 0x20040000bd0 0x808020184640810 0x8480041c46013c6),(8,.s 1 0x8001180700800 0x840481204040800 0x8484043c4701102 [(9,.c 0 0x848084180041000 0x410400000340000 0xc58401380001302)]),(12,.s 0 0x410084040240080 0x848000180201854 0xc584050c4001286 [(22,.c 0 0x48000080441004 0x4100041400408d0 0x4584050c0001086)])]),(8,.s 1 0x41301101 0x848280185340000 0x8484213c4001b01 [(22,.dc 0x53136490b517005),(38,.dc 0x4d8d52bca617005)]),(0,.ds 0x5 [(24,.s 1 0x410421001000200 0x811c1041050 0x4104203c40012d5 [(38,.c 0 0x808004081041004 0x410420100040050 0xc18420284001285)]),(12,.ds 0x65 [(22,.ds 0xb7 [(41,.c 0 0x48020000440810 0x100041400400c0 0x580240c0001895)]),(21,.c 0 0x48284080241004 0x10421180200810 0x458425040001285)])]),(12,.s 1 0x401101600850 0x848280184040854 0x8484050c5601084 [(41,.ds 0x531070d416 [(9,.c 0 0x24001040210 0x100001002400c0 0x858020080001294)]),(9,.dc 0x1b549107310ac1383609815)])]
private def c2_24 : Cert := .s 0 0x4000465410046000 0x802050f04740004 0x800421a14606b5c [(43,.s 1 0x2411314300000 0x2010900140b58 0x481214207b5c [(56,.ds 0x1c4 [(34,.c 0 0x4000401404040200 0x80500244940 0x100481084105b04),(32,.c 0 0x4000000100242048 0x100401204302200 0x48130404534c),(31,.c 0 0x80880247000 0x4100001284300200 0x4000081204007b48)]),(34,.s 0 0x4000081400044200 0x10500141955 0x4000411094301305 [(54,.c 2 0x410190301045 0x91100204b40 0x1480141b05)]),(31,.s 0 0x4040000a80243010 0x2090090306000 0x4040081210005b58 [(26,.c 0 0x80800044918 0x4002011204140000 0x4000081284001959),(0,.ds 0x17c05 [(36,.s 1 0x1010200b58 0x2081810340000 0x2000880103b59 [(14,.dc 0x2947613c1d)])])]),(0,.ds 0x5 [(14,.c 1 0x2000100100358 0x2481100144000 0x40120420435d)])]),(56,.ds 0x1c35dd4b49cfe3d866 [(32,.ds 0x41416 [(9,.s 0 0x4000045400040148 0x40500347004 0x10042520000734c [(59,.ds 0x1df [(13,.c 0 0x4100420200002200 0x800000100142000 0x900425200040304)])])]),(35,.ds 0x1f64d925468ff2b092 [(2,.dc 0x175)]),(2,.c 0 0x4000440400040a48 0x100064440147000 0x800405244607a4c)]),(54,.s 0 0x4000461610040800 0x2050540140349 0x404212d0005b4d [(13,.s 1 0x2010300000b40 0x2010980540005 0x421280502b45 [(30,.s 0 0x40460a00040800 0x51000500145 0x4040420240502905 [(49,.ds 0x7c98b28c951b035 [(36,.dc 0x1f663ca72485b11405)])]),(42,.dc 0x5d95451d2647d073f44705405)]),(21,.ds 0xab [(35,.c 0 0x40400880240000 0x4000021040200a08 0x40404000c000130d),(49,.s 0 0x40000000c0240208 0x2000280201105 0x4040420240005b0d [(36,.c 0 0x4040000080205004 0x2001000240800 0x420000c004530d)])]),(35,.c 2 0x421090101805 0x21850400b48 0x400c014134d),(22,.ds 0xb7 [(6,.c 1 0x20101c0005040 0x2431110040800 0x4216d0405845),(30,.s 0 0x4040040600045000 0x2071410440804 0x404201024040110d [(46,.c 0 0x40440400444800 0x4002040450040008 0x404041004000590d)])])]),(30,.ds 0xf5 [(12,.ds 0x1945e [(3,.dc 0x51ce307805),(0,.c 0 0x4002040c00040004 0x61450041950 0x802400844601155)]),(11,.s 0 0x4800441604240000 0x2070c00540814 0x802411a4470014d [(13,.ds 0x1b436 [(8,.c 0 0x800411a00440800 0x4002040040042000 0x4800421240102901)])]),(0,.ds 0x5 [(4,.c 0 0x4000040c40044010 0x2461410142000 0x4800421254602015)])]),(31,.ds 0xfe [(12,.ds 0x5354738c660d806 [(36,.c 0 0x41c00040b48 0x4002040410001010 0x4800001084601b59)]),(36,.ds 0x125 [(4,.s 2 0x2001010100a10 0x800000884704011 0x800041484640a01 [(13,.c 0 0x4000001080042200 0x2000880502810 0x4802041800500201)]),(0,.ds 0x7 [(35,.c 0 0x4000000884242200 0x800041090202840 0x4800040004500349)])]),(41,.s 0 0x4800014084602001 0x20090002b58 0x802010c04640b59 [(14,.c 0 0x4800004484640000 0x2030400044010 0x800020084604359)]),(0,.ds 0x7 [(35,.s 0 0x4000044800442000 0x40000340b58 0x4800004084002b59 [(28,.c 0 0x4800044800440000 0x40090140010 0x800000890400349)])])]),(12,.ds 0x1945e [(3,.dc 0x14541ce31381e05405),(9,.ds 0x1de5dd4f49d1d39c6605806 [(21,.c 0 0x4000425000200200 0x2000d00240010 0x2431c00041305)]),(0,.c 0 0x4002044400041004 0x61d10040950 0x802400904601155)]),(0,.ds 0x7 [(35,.s 1 0x60000100958 0x45810242844 0x42501470231d [(59,.c 0 0x4000404000002218 0x800021810042800 0x80040080014031d)])])]
private def c2_25 : Cert := .s 0 0x80c210c80041004 0x1551140918 0x9084203c010131d [(49,.s 0 0x404104419a 0x2421200140a00 0x8084212c1001b1e [(58,.s 0 0x808005201044004 0x20000c0043003 0xc080012c0003a1f [(8,.s 0 0x4000000c0042201 0x80a000280003000 0xc08005241005b01 [(1,.c 1 0x20000c0007000 0x402004000040800 0x4000052c0007b02)])]),(13,.s 1 0x2005000100184 0x2420200140a10 0x4252c0002b97 [(24,.ds 0xc6 [(7,.dc 0x63d7653933438c425c4e0ec24)])]),(0,.ds 0x5 [(51,.dc 0x7799e4990e3d4c21143d09c1f)])]),(14,.s 0 0x4214500044080 0x10002044014031b 0x80461134000030b [(31,.ds 0x12743cfd07805 [(58,.ds 0x1d6 [(45,.c 0 0x800201280040000 0x100004080004110 0xc00005600004309)])]),(51,.s 0 0x444004439a 0x500230400140001 0xd0801124010031b [(46,.c 0 0x808210400040000 0x100004440144190 0x80840404000438b)]),(2,.ds 0x1d6649775a9424d8f61d815 [(32,.c 0 0x500024400144000 0x800001700040014 0xd0042120010020f)]),(58,.s 0 0x800005600044000 0x20054004011a 0xd0001124000031b [(50,.c 0 0x404004400044000 0x900001600040010 0xc0000524000430b)])]),(13,.s 0 0x4042101c0002080 0x100025081100116 0xc00005b41042186 [(46,.s 0 0x808200900042800 0x14001102194 0x808414100000b87 [(56,.c 1 0x100400000100a00 0x100200940142080 0x404141002b86),(30,.c 1 0x10001000994 0x8000200841140810 0x8000410040102187)]),(51,.c 0 0x808201a00042000 0x100024041102112 0xc08015241000383),(11,.s 0 0x4215080002184 0x5000200c0102811 0xd00015a40140185 [(1,.ds 0x5080e [(7,.c 0 0x800015200040880 0x104020800140010 0x804001ac0002802)])]),(0,.ds 0x7fd4f4690f3f4c32504f05405 [(38,.ds 0x136 [(32,.dc 0x40cc2)])]),(9,.ds 0x779955b5454c90f2586c1343a [(58,.c 0 0x504210880002200 0x800000380042010 0xd00005201040306)])]),(58,.ds 0x1d543d053d44f0941d03c07 [(56,.ds 0x4dd2740cc71341f [(33,.ds 0x10e [(31,.c 0 0x500004080000000 0x800000281040800 0xd0020020004030a)])]),(38,.ds 0x135 [(32,.c 0 0x400004400040218 0x800000511040000 0xc0000030000131f),(4,.dc 0x39423)])]),(38,.s 1 0x100420211000a01 0x4200991140818 0x10442438010139d [(63,.s 0 0x4480001087 0x420401100a18 0x800420a80041a1f [(45,.dc 0x5aca6),(32,.c 0 0x800004601041004 0x20500140090 0x80040030000128f)]),(34,.s 0 0x24400140185 0x400411040a12 0x80c420180101317 [(45,.c 1 0x4000101914 0x100600090040810 0x100404490101385),(56,.c 0 0x80c004580041080 0x100420400140a00 0x80c400181001b06)]),(1,.ds 0xd [(7,.c 1 0xc020190101800 0x800024a10040880 0x80c400b8014121a)])]),(1,.s 0 0x80c010d80041080 0x100421610140800 0x80c4213d0001b1a [(2,.ds 0x64816 [(32,.dc 0x7fdc75d5254390324823)])]),(7,.ds 0x6583a [(45,.c 1 0x401090000818 0x8100201050141800 0x81004006c0101299)])]
private def c2_26 : Cert := .s 0 0x80400044b58 0x2000401495242003 0x6410984102b5b [(56,.ds 0x715974990d28c650f415 [(32,.ds 0x103 [(24,.dc 0x75d23418921b04f),(58,.dc 0x1d70cc0e)]),(35,.s 1 0x400085300002 0x1801340b48 0x8481084003b4e [(7,.c 0 0x8080880042808 0x100000081303080 0x108481004001a8a)]),(51,.c 1 0x8000401302008 0x800013451c0 0x84016040073ca),(58,.s 2 0x4001005200b48 0x81081207006 0x480043b4e [(33,.ds 0x10e [(3,.c 0 0x400080000044a08 0x104000084240000 0x404000285200a0e)])]),(1,.ds 0 [(50,.s 0 0x4080404246000 0x100001400140b48 0x4001204203b4e [(7,.ds 0x3f [(3,.ds 0x43c1d [(12,.dc 0x66)])])])])]),(51,.ds 0x7559e [(33,.s 0 0x90000240349 0x400000011306090 0x4480102140063c9 [(61,.c 1 0x400000004102090 0x2000080200144010 0x2400010204042389),(49,.s 1 0xa000004302000 0x208000114001a 0x80002052023db [(14,.s 1 0x2000000100158 0x402080004104281 0x4000002040403db [(21,.c 0 0x48080200044010 0x402000000240080 0x44a00020000039b)])]),(1,.c 1 0x400010014302080 0x90200344040 0x4000002140423da)]),(12,.s 1 0x2402001c10200280 0x200048101124001a 0x402410c010013db [(26,.ds 0xd6 [(49,.c 1 0x240000100001a 0xa081004040000 0x84010050011db),(34,.c 0 0x8090400041080 0x2000001401040152 0x408480005001113)])]),(8,.ds 0x6d8a613445 [(49,.c 1 0xa000004302000 0x2481001144000 0x8401005206303),(58,.c 1 0x2400011015202000 0x2000081c11244000 0x400010c04042303)]),(7,.ds 0xa61343d [(54,.dc 0x6d81f)]),(54,.ds 0x1d66d59d639464781f [(6,.s 1 0x402010800100040 0x80400042043 0x402411c11106003 [(9,.ds 0x4e [(20,.dc 0x51124458e71dc4d03405)])])]),(9,.ds 0x4d [(20,.ds 0xa6 [(6,.dc 0x62d7557d434991a39ca303405)])])]),(33,.ds 0x43817 [(3,.ds 0xf81d [(49,.s 0 0x80204240203 0x42000081304004 0x440000285004a0f [(7,.dc 0x1b63f05f1343e03405)]),(58,.s 0 0x40080204044006 0x4000191240800 0x44401038420020f [(61,.dc 0x7bd9643d033f817)]),(54,.ds 0x1b6 [(9,.c 0 0x40080080044084 0x2004010191300008 0x4401030010428f)])]),(7,.s 0 0x6090180342000 0x2040000091206880 0x46010304104a83 [(4,.ds 0x39c23 [(61,.c 0 0x2000080200046000 0x4000180102810 0x2004010284140281)])]),(54,.s 0 0x80080242341 0x402010190306800 0x440000211004b47 [(61,.s 1 0x10180102005 0x90100144900 0x2000000280006b05 [(50,.s 0 0x44080000142000 0x2400000000002a00 0x444000200100b05 [(14,.dc 0x1d66495f2507713417)])]),(50,.ds 0x6dd9630cab11405 [(28,.dc 0x38ca7)])]),(58,.ds 0x1d5 [(50,.c 2 0x2004000015202007 0x2000080211204b50 0x204042b57)])]),(2,.ds 0x5d817 [(12,.ds 0x65 [(35,.c 0 0x440080804040000 0x2000401011200a58 0x440400804001a5f),(54,.ds 0x1b7 [(0,.s 2 0xa006000011201005 0x2000481011240a48 0x401400001a4d [(32,.c 0 0x40080400041004 0x2400001511200000 0x44040010000124d)]),(58,.ds 0x1d6 [(6,.dc 0x18e16c35)])]),(58,.ds 0x1d6 [(6,.dc 0x18e16c35)])]),(54,.ds 0x1b5 [(49,.c 0 0x40080001246004 0x402001000302840 0x44240000110420f),(40,.ds 0x75547 [(1,.c 0 0x400480410046000 0x10400340a48 0x440400010002a4e)]),(58,.ds 0x1d5 [(50,.dc 0x6585d)])]),(58,.ds 0x1d5 [(50,.dc 0x6585d)])]),(7,.s 0 0x400c84046083 0x2006011511341000 0x649018410381b [(9,.c 0 0x44080500145010 0x2002011c11240280 0x4641098010329b),(54,.s 0 0x6090d00140000 0x200040149124200b 0x4641098010708b [(11,.ds 0x5d [(12,.ds 0x66 [(35,.dc 0x7bdb65751a2b09216c3e07405)])])])]),(12,.ds 0x65 [(35,.c 0 0x440080884040000 0x2000401091200a58 0x440400804001b5b),(54,.ds 0x1b7 [(0,.ds 0x6 [(11,.ds 0x75c5f [(31,.c 0 0x40080080241000 0x2002001080200940 0x440001400001949)]),(58,.c 0 0x44080180041000 0x2402001411200000 0x446000580001349)]),(58,.s 0 0x402090500040000 0x2000001411200b48 0x446010180001b48 [(1,.c 2 0x8006001410000a0a 0x91110041940 0x1058020134a)])]),(58,.ds 0x1d6 [(6,.dc 0x18e16c35),(8,.ds 0x65d8e519072bc9216c4503405 [(61,.dc 0x5145e)])])]),(54,.s 0 0x80080242349 0x2006011991302000 0x446410900104b49 [(34,.ds 0x519143fcab [(1,.c 0 0x400480410044800 0x44010580300040 0x444401090104b02)]),(1,.ds 0xe [(6,.ds 0x33 [(28,.dc 0x1d76557650d264750339ca5)])])]),(58,.ds 0x1d5 [(50,.c 1 0x2004001015200200 0x2000081011244950 0x4000404006b5b)])]
private def c2_27 : Cert := .s 0 0x2008c1042112 0x2006050180502040 0x6431341500b12 [(56,.ds 0x1c367d4b4d835 [(2,.s 0 0x100620a00042200 0x4040100502840 0x104425301500206 [(30,.c 0 0x404040840442000 0x100461200140840 0x400601241002846),(58,.dc 0x759925510f40cc72506d)]),(7,.ds 0x3d [(46,.s 1 0x100440000400a00 0x244801040802 0x100404141402282 [(20,.c 0 0x8244800140000 0x100040140000a80 0x108404040102282)]),(42,.c 0 0xc040980540080 0x100041201040a00 0x10c0043c0502202)]),(58,.c 1 0xc040180002840 0x241a00440a40 0xc0053c1402302),(42,.c 0 0xc040980442000 0x100441200140a00 0x84053c1002b02)]),(51,.s 1 0x2000040001500150 0x2000660a00040241 0x435201502391 [(49,.s 1 0x20000401003c1 0x2400201540010 0x84052414023d1 [(41,.c 0 0x48020001440010 0x2004000042002 0x480240400023d3),(1,.ds 0xf [(22,.dc 0x67d754d80d)])]),(1,.ds 0x1d549c0f [(41,.c 0 0x48030800040080 0x440350 0x48024040402302),(30,.ds 0xf5 [(40,.dc 0x75db55d546434f71bc3f0940d)])]),(58,.c 1 0x11a00400350 0x2000255001040040 0x2400240a40442311),(30,.ds 0xf6 [(22,.c 0 0x8031800442000 0x2040640200040010 0x484212400021d1)])]),(38,.ds 0x13609416 [(7,.c 0 0x64200040a90 0x2006240901540000 0x6420b80502a13),(58,.s 0 0x4004881402106 0x2002240180042850 0x2402244001040307 [(33,.s 0 0x404044000442000 0x2002240181040006 0x2400004281002b56 [(0,.s 0 0x400004081002a10 0x2002240180042040 0x402200300440b15 [(50,.dc 0x1972506f)])])]),(0,.c 0 0x4004881502104 0x2002240180042850 0x2002664201140305)]),(2,.ds 0x6d816 [(58,.s 0 0x400040840440201 0x4250100042850 0x2404211341002207 [(49,.c 0 0x40000201042012 0x2001000402844 0x442000241400217),(54,.c 0 0x44250801440006 0x2000041300040a40 0x2440201241002247)]),(4,.ds 0x49825 [(0,.ds 0x5592330c06 [(30,.c 0 0x4000841540010 0x2002661200040800 0x421241102815)]),(30,.c 0 0x4010841540010 0x2002661200040800 0x421241102816)]),(30,.s 0 0x4210840042003 0x2000461200040840 0x421241502807 [(49,.c 0 0x40020001540004 0x2401200040840 0x40421240102847),(54,.c 0 0x44070800540004 0x2000641201040840 0x40421240102847)]),(0,.c 0 0x44000901540000 0x2002641200040a40 0x44421b00102a45)]),(7,.s 0 0x408c0042083 0x2250101540010 0x4212c1502a13 [(50,.c 0 0x44060200440810 0x2000041001140202 0x2040021240002a93),(61,.c 0 0x40420280042810 0x2000011980502000 0x40430b40500a91),(54,.ds 0x1b7 [(22,.dc 0x14f2d45f)])]),(58,.s 0 0x41201440b40 0x22501c0042003 0x440001ac0002b53 [(50,.dc 0x1eb648c3),(61,.dc 0x1eb50905)]),(0,.ds 0x5 [(11,.c 0 0x44420a80402010 0x2002241080042840 0x2042660240140111),(36,.c 0 0x44200980142010 0x2002041001402000 0x440011c1500351),(54,.ds 0x1b65d845 [(30,.c 0 0x44420a00402000 0x2002240001142000 0x2042660240040141)])]),(54,.s 0 0x6210980542000 0x2000061080002b40 0x46431301500b02 [(30,.ds 0x14d3dcc71740f [(36,.c 0 0x44000800502000 0x2002241000042840 0x2042240041140102)])])]
private def c2_28 : Cert := .ds 0x75575535371dc67134470fc37 [(32,.s 0 0xa100040611440000 0x400460504040251 0xa500424214005385 [(21,.c 0 0x400424400044298 0x8100000500240000 0x850042020000131f),(20,.c 0 0x444000443d8 0x2100440710140000 0x210040021400035f),(3,.c 0 0x2000044201045006 0x500060114040080 0x240040030440128f),(1,.c 0 0x400464414044080 0x8100040500440250 0x8500420214401306)]),(51,.s 0 0x2444010451c0 0x2102460614040201 0x84242045053d9 [(21,.ds 0x14b46915434ac2482307c0f [(49,.c 0 0x8004000244080 0x402420000040218 0x40842020020131b),(58,.c 1 0x100004000005110 0x108200a00240010 0x800460020530b)]),(35,.ds 0x75d1a [(24,.c 0 0x80448000410c0 0x100040001040118 0x408424005001349),(1,.ds 0xe80e [(6,.dc 0x1c7678e7354b22984d0cc0d)])]),(1,.ds 0x14d2c80f [(58,.s 0 0x8004604444000 0x502040410040040 0x50a00021440031a [(12,.dc 0x70d8b5513638cd72c86613c36)])]),(58,.c 2 0x2002240014400309 0x200a244201005050 0x8000600441359)]),(33,.ds 0x10d17c0d [(26,.ds 0xd50981e05405 [(58,.s 1 0x2002044001004900 0x2006240080040058 0x400428500495f [(63,.c 0 0x400004081004008 0x240080040850 0x40024020404000f)])]),(3,.ds 0x1d707805 [(21,.c 0 0x400004080244880 0x106200080200208 0x404204200004a8f),(2,.dc 0x1ee438e72d4a30740e)]),(0,.s 0 0x404204010044880 0x2002040081740004 0x400004291704bc5 [(4,.s 0 0x404044010444880 0x2002240001140210 0x2402204210204a85 [(31,.dc 0x55cfc2d4ac2484d)])]),(58,.ds 0x75c45 [(6,.ds 0x35 [(1,.dc 0x2c80e)])])]),(26,.ds 0xd603806 [(24,.ds 0xc2 [(50,.c 0 0x4044401040058 0x500060404040000 0x4040200040011dd),(35,.c 0 0x444081040058 0x500060804040000 0x4004008840011dd)]),(20,.ds 0xa3 [(61,.c 0 0x2000004c00044084 0x4400484040810 0x200440408410010d)])]),(1,.ds 0xd [(41,.s 0 0x4004880605084 0x100020090200b58 0x4400045bde [(49,.c 0 0x24000044b98 0x2000000640040 0x2020080401b1e)]),(58,.ds 0x759353fcb21784e1142707815 [(21,.dc 0x1972bc7219426)]),(11,.c 0 0x440c000408d8 0x106040480740000 0x440408070195e)]),(0,.ds 0x6 [(24,.c 0 0x4404081040058 0x402060c00040200 0x406400c800013dd)])]
private def c2_29 : Cert := .s 0 0x44040c81444004 0x2671710040800 0x404212d1004b4d [(61,.s 0 0xc000d80544008 0x2000011400041185 0x4c43038050198d [(58,.ds 0x1d5 [(33,.ds 0x14243c75 [(9,.dc 0x75db651d0d1c84f1141f05405),(30,.c 0 0x4c010200440004 0x2400000000044800 0x44800024000490d)]),(30,.c 0 0x4c010c00441004 0x2400001400044800 0x44800004000590d),(9,.dc 0x75db6515171944f1141f05405)]),(30,.s 0 0x44430e00440800 0x2000001400045084 0x4042024010598d [(51,.ds 0x19e [(46,.dc 0x6dd77458b6298650f41e)])]),(9,.ds 0x1b65087713405 [(3,.dc 0x65d4741c721983a07c16)])]),(21,.ds 0x5a8ab1980d [(49,.s 0 0x8001280240004 0x20000c000030b 0x448421240204b0f [(7,.ds 0x5d94e3fcac1945e1383d [(51,.c 1 0x104024000a 0x2001000205080 0x242024004120b)]),(12,.c 1 0xa000080200004 0x2421000040a08 0x84210c0201b0f)]),(51,.c 1 0x400431000200008 0x211840245180 0x40042064000538b),(7,.dc 0xfd13c3e),(58,.ds 0x75447 [(1,.ds 0xe [(14,.c 0 0x400000440044208 0x44010580240000 0x4440012c000030e)])])]),(51,.ds 0x19e29866 [(24,.s 0 0x402050c01040280 0x61440040149 0x44a010a400013c9 [(46,.c 0 0x48010c00041080 0x2440401040000 0x48400041001349)]),(14,.ds 0x538720e80f [(58,.dc 0x1d76dd26438770d80d),(22,.ds 0xb7 [(1,.dc 0x5d525438f72c87711c3f0dc0d)])]),(58,.s 0 0x402250c10040000 0x4144004034b 0x44a00025000130b [(22,.ds 0xb2 [(45,.c 0 0x48200600041000 0x400001450000040 0x448000250401109)])]),(7,.ds 0xe80d [(22,.c 1 0x224040004000a 0x2671a10400000 0x42165004108b)]),(1,.ds 0xd [(6,.dc 0x175539424950d3dce319c37)])]),(20,.ds 0x5a8a3 [(7,.dc 0x5d9420fc0d),(1,.ds 0xd [(6,.c 0 0x4411e00040a40 0x2000550144000 0x404012d0004a46)])]),(1,.ds 0x1980d [(6,.ds 0x33 [(49,.c 1 0x2021000400804 0x210c0045840 0x24002c0405246),(58,.c 0 0x404010c50044000 0x1700440a40 0x4400012d0405206)]),(7,.ds 0x3e [(31,.c 0 0x40040e00045080 0x2071410440a00 0x4201028040120a)]),(58,.s 0 0x406050d00440000 0x40041490045804 0x4420109c000530e [(33,.ds 0x5090d3d81e [(49,.dc 0x6d98b43cfc3d4b7248761781d)])])]),(58,.ds 0x1d531c66 [(8,.ds 0x47 [(28,.dc 0x75d965a923435063dcb524845)]),(6,.ds 0x33 [(49,.dc 0x30837),(45,.dc 0x1d75a9234550d3dcb52485b)])]),(7,.ds 0x3d [(12,.ds 0x65 [(9,.c 0 0x44050d80041080 0x2241411040000 0x46620180001209),(3,.ds 0x1f [(28,.c 0 0x44250900041080 0x461010440000 0x446001c0401009)])]),(3,.ds 0x1f [(28,.c 0 0x44250a00040080 0x611d0040000 0x404003c0400289),(33,.dc 0x5090e3fcc71dc5e0f81d)])]),(12,.ds 0x66 [(24,.dc 0x5086513c1f)])]
private def c2_30 : Cert := .s 0 0x4250400044184 0x2008041580740058 0x842038450439d [(49,.s 0 0x421204044080 0xa000080740004 0x84212c470035c [(58,.c 1 0xa001204600004 0x2000080044050 0x80012c460435f),(1,.ds 0xd [(6,.c 0 0x8020000540004 0x20000c0044040 0x84212c4104246)]),(0,.c 0 0x8021200044084 0x2000040140358 0x84212c460035d)]),(56,.s 0 0x405400441c8 0x108060480740004 0x84013c470034e [(45,.s 2 0x600044000348 0x8200080704084 0x80004c074034c [(33,.c 0 0x2000c0040348 0x500000080104080 0x4080002446043cc),(36,.c 0 0x201400040348 0x500000440104080 0x4080010c46043cc)]),(50,.ds 0x19713815 [(58,.c 2 0x404004020034a 0x41204604044 0x164444030e)]),(58,.ds 0x1d635c45 [(6,.dc 0x75dc7679033f8f7354b60cc16)])]),(58,.ds 0x1d53d4d71d44e0941e03806 [(2,.ds 0x43c17 [(32,.dc 0x1d6434720981503405)]),(33,.ds 0x10e [(3,.dc 0x3581f)])]),(30,.ds 0xf6 [(1,.c 0 0xc071604440004 0x404403441c0 0x84212440041de),(2,.dc 0x5dd5353d272d4a61dc2607815)]),(1,.c 0 0xc040480544098 0x471704240240 0xc42128450031e)]
private def c2_31 : Cert := .s 0 0xa04000821a8 0x40804502103050 0x40ca520618130a [(58,.s 0 0x80400480718 0x2040805400001446 0x44080410440331e [(59,.c 0 0x410004400082400 0x800000700001434 0xc1000520000332e),(52,.c 1 0x1104400250 0x40884100080450 0x40805204401726),(5,.dc 0x438d60b81d),(33,.ds 0x10e [(3,.dc 0x3581d)])]),(59,.s 0 0x40000045000031b0 0x2042140010220a 0x82040130008133e [(25,.ds 0x1a7439053349b0580e [(4,.dc 0x13817)]),(52,.c 1 0x21100100610 0x4800404100180090 0x800421200081726),(10,.dc 0x1bc54)]),(61,.s 0 0x20481404482200 0x7001031b4 0x20204052064017a4 [(41,.s 0 0x2000000400402620 0x40804500003094 0x204082400008178c [(26,.c 1 0x502000418 0x20104080030 0x244060015ac),(25,.ds 0xce [(9,.dc 0x7b54e33c9a1183a0b42607815)]),(53,.ds 0x1ae [(10,.ds 0x54 [(13,.c 0 0x40804000082480 0x2020020000002000 0x2060804100400510)])])]),(47,.s 2 0x8003021011b4 0x20401100580218 0x204012004017ac [(13,.c 0 0x2020401000082280 0x800102102410 0x2020c01202400724)]),(3,.c 1 0x84102100408 0x20401104580280 0x202048520640162c),(54,.s 0 0x806000821a4 0x2020401400402200 0x604013025013a4 [(10,.c 0 0x20481400082400 0x2040000600001480 0x604013005031a0)])]),(22,.s 0 0x10421400402428 0x40804502001452 0x50c2520208318e [(53,.ds 0x7ddae [(41,.c 0 0x4030000400402088 0x20500083150 0x7080410040155e)]),(62,.ds 0x1f7 [(25,.c 1 0x10005100002058 0x800502400070 0x1082560208210c)])]),(52,.s 1 0x421104000250 0x803000811f4 0x40c252060017a6 [(20,.ds 0xa4 [(6,.dc 0x1f65dd0e27c370ac15),(62,.ds 0x1f5 [(10,.ds 0x13635456 [(46,.c 0 0x4040884004000400 0x10400000080400 0x4050c00104100130)])])]),(62,.ds 0x1f5 [(25,.dc 0x7d9b75fd4d4dd0d33c450b415),(10,.s 0 0x4040804000081400 0x421304000450 0x4070ca5204001020 [(8,.c 2 0x4040c04104001000 0xa1300080100 0x4040825200001500)])])]),(53,.ds 0x1f26b417 [(33,.s 1 0x20000104102012 0x40884100180414 0x608042040027c6 [(3,.dc 0x3541e)]),(10,.dc 0x1b454)]),(62,.ds 0x1f2 [(2,.ds 0x16 [(3,.c 1 0x400100000208 0x40884102181000 0x40c2520610120c)]),(5,.s 0 0x40080502101420 0x421604080640 0x4040425306103208 [(47,.ds 0x17d1941e [(13,.c 0 0x4000800002002400 0x100182060 0xc21302100620)])]),(10,.ds 0x54 [(13,.dc 0x7dd765692628c9a1b8450d425)])]),(2,.dc 0x1765689a13815),(10,.ds 0x54 [(13,.c 0 0x481200082040 0x201001021b0 0x40c053000005e2)])]
private def c2_32 : Cert := .s 0 0x848080480401424 0x2204400805d0 0x68480010c00813c6 [(46,.ds 0x175 [(62,.c 0 0x4000080440400630 0x840400404080440 0x4840404044101314),(26,.c 2 0x2000600004101036 0x840401801d0 0x20002044400015e6),(38,.c 0 0x8004400181484 0x2800400400400440 0x808604000501336),(20,.dc 0x5a8a3)]),(58,.ds 0x1eb7556a48c9d13c3309c0f [(22,.ds 0x6496f3d42f [(38,.c 0 0xc000480480410 0x2400004400000440 0x40c204080401136)]),(26,.s 0 0x400084440080400 0x2000201400001572 0x4082000c4081136 [(50,.dc 0x7b59257d35494f73589b1540d)]),(38,.ds 0x16f4c82f [(50,.c 0 0x404000400000610 0x2800000400080460 0x2c00004000001336)]),(50,.c 0 0x400080440080610 0x2844001400000440 0xc44000040001336)]),(50,.ds 0x1ad658a3 [(2,.s 1 0x25042001002 0x40a1000080250 0x4004442501256 [(26,.c 0 0x2020084442000040 0x4020400181010 0x2024001046101056),(54,.c 0 0x44020400500004 0x80442081040 0x20600a1042101206)]),(25,.ds 0x135358cd [(9,.s 0 0x84402080080 0x2844001400000040 0x844084002000332 [(41,.dc 0x5340e)]),(36,.dc 0x1eb48c25)]),(26,.c 2 0x4020044101132 0xa50001800d0 0x54400015e2),(38,.dc 0x4c8b729c9b0e8360b427)]),(25,.ds 0x135358cd [(62,.s 1 0x21040000350 0x8000a1004480024 0x800000446400374 [(38,.c 0 0x4000004080000350 0x20482080000 0x800000406400374),(31,.dc 0x14d458ff3384d114340b425)]),(9,.s 1 0x2000004002000052 0x2804000800f4 0xa000025402080386 [(31,.s 1 0x40221002000012 0x8000a5080080040 0x8402004820802f2 [(8,.c 0 0x840080480080000 0x2000025402000000 0x2840204082000302)])]),(36,.dc 0x7ad6d48c25)]),(53,.ds 0x1ad5b4a3 [(62,.ds 0x7c932354b5 [(43,.dc 0x15f29833)]),(26,.dc 0x4dcd626867),(38,.dc 0x1372d89a19c3a)]),(20,.ds 0x16a358a3 [(38,.dc 0x1f25b5320e82d)]),(26,.c 0 0x8000484080484 0x20002a1400000570 0x40082a40c4001136),(38,.c 0 0x4808004480400484 0x2000020400081440 0x2808200080401376)]
private def c2_33 : Cert := .s 1 0x848820000081004 0x40000240400803d8 0x86880004400337e [(49,.s 1 0x20040000358 0x4000024000083082 0x400200404040337e [(26,.ds 0x7c5af4d8d719424 [(10,.c 0 0x40000040400005d8 0x2020000081400 0x2200004400117a),(25,.dc 0x6314f4d4ce1142f0980d)]),(10,.ds 0x1ae638f72d8550d42e0941d [(8,.c 0 0x4840000000002400 0x22020000482000 0x862004040401502)]),(25,.s 1 0x2020000480220 0x4000024000080186 0x200404240037e [(13,.ds 0x6f [(8,.dc 0x7d99e63d3633cb31b84d1140d)])]),(53,.dc 0x1f36bd8f4ccb72706d1940d)]),(10,.ds 0x56 [(22,.s 2 0x80040200400801d0 0x4040824000401032 0x40408040400815c2 [(3,.c 0 0x44800000401480 0x2020020000080420 0x60608040400010aa),(13,.c 1 0x200000801d0 0x44824000400410 0x608040400825e2)]),(50,.s 1 0x20000080158 0x40000400830e0 0x408240400035ba [(26,.c 1 0x24040081140 0x40200040800a0 0x400404400155a),(52,.dc 0x6dda65fd373d465158450b425)]),(12,.ds 0x67 [(3,.c 0 0x68000040000014a0 0x40820004080400 0x286080004400102a)])]),(50,.ds 0x64cb3 [(7,.dc 0x6a5974d4f535cce2dc9b0901d),(38,.ds 0x136 [(59,.c 1 0x20000080318 0x14024002080000 0x1000400200333e),(25,.dc 0x33815)]),(25,.dc 0x33815)]),(22,.ds 0xb5 [(13,.s 0 0x4040804000402022 0x2020020042002050 0x60608040420801c6 [(51,.dc 0x19e0d40f)]),(1,.c 1 0x30020042000018 0x200004801f0 0x708040420811ce),(25,.dc 0x33c45)]),(25,.ds 0x33815 [(51,.s 0 0x848800004082080 0x2000020000002370 0x84882404600033a [(52,.c 1 0x20000080350 0x8480000040800e0 0x848824046000312)])])]
private def c2_34 : Cert := .s 1 0x2000200002080442 0x48488040040800c4 0x2848a00206400736 [(63,.s 0 0x2000020024ba 0x400804040182040 0x400a0424650061a [(54,.ds 0x6d8cf07c16 [(53,.c 0 0x200000400822c8 0x200502000 0x6020024040064e)]),(59,.c 0 0x400004002182088 0x800200200002414 0xc2000424210062e),(2,.c 0 0x400804042182000 0x204402054 0x420a0424650020e),(53,.c 0 0x204480680 0x804040100450 0x20a0424450220a)]),(49,.s 1 0x2000000580060 0x40000040400803da 0x84a00024050073e [(26,.s 1 0xa000200100450 0x4002004040180188 0x800024408057e [(25,.c 1 0x2000042000058 0x20002040800a0 0x424600017e)]),(25,.c 2 0x200004208035a 0x40000042004800e4 0x24040233e),(13,.s 1 0x20002001801c0 0x84a000000500424 0x48480042400825c6 [(4,.c 0 0x808000200480484 0x422000000100610 0x4c2a004240402206),(9,.c 1 0x422000000100200 0x40020042001801c0 0x420000200082366)])]),(50,.s 1 0x8065a 0x404804042580040 0x4008042421007be [(26,.c 1 0x2041000b4 0x4000040180158 0x20000042460805ee),(54,.ds 0x1b7 [(13,.s 1 0x2000000200100640 0x4000000580184 0x20200002400827e6 [(25,.c 0 0x40000404023c0 0x40000002082000 0x20400002420003e6)]),(30,.dc 0x759b53d8ce2985511c3f0bc0d)]),(52,.ds 0 [(59,.dc 0x1a71544d1183e0b8250580d)]),(13,.ds 0x10e1b446 [(10,.ds 0 [(8,.dc 0x6bd7d4d4a42786f1540d)])])]),(3,.s 1 0x2000200200000406 0x20202000044802a0 0x42000424650062e [(62,.c 0 0x4020000040000608 0x40804002180400 0x86080424650022c),(47,.c 1 0x8000200480004 0x4008000021800a0 0x408a0020250060e)]),(13,.ds 0x1b857 [(61,.ds 0x1e9758f6 [(25,.c 0 0x4823b0 0x2000804042002000 0x48804242400334),(20,.c 0 0x2020000040082200 0x48804000102410 0x20688042400007a4)]),(25,.c 1 0x200480350 0x40008040420800c0 0xa04242402336),(30,.c 1 0x200000500114 0x8082002000804d0 0x828000240502566),(20,.c 0 0x4848804000002484 0x200182150 0x868a00200080766)]),(20,.s 1 0x4000804040100012 0x848200000100434 0x48488042400805c6 [(26,.c 1 0x40180170 0x40080042040800c0 0x8200244100536),(9,.c 1 0x2030000000100230 0x40002002001801d0 0x20308042000803e6)]),(30,.ds 0x7a5b643cf52dc0d [(58,.dc 0x7b1b55b4f626c551182e09815)])]
private def c2_35 : Cert := .s 1 0x2000201000001172 0xa0060010005800c0 0x8846a00000501532 [(62,.s 1 0x2000000101150 0x822800004180020 0x830805004001578 [(13,.c 1 0x2800000080440 0x4020405000082040 0x22c01000502530),(22,.dc 0x1ad63d754ccb5270570d02e),(46,.s 1 0x840400004080000 0x4002804000181020 0x842c00004101478 [(8,.dc 0x18d5f447)])]),(26,.s 1 0x2200000101132 0x422400004180080 0x42060500400157a [(50,.dc 0x1ec745a965ca60d00d)]),(3,.s 1 0x402800000180080 0x46200000501020 0x444a0500008148a [(46,.c 0 0x8000000004804a0 0x2042a04000101400 0x840c0400050102a),(63,.ds 0x1fe77dd15fd6c2d8a626c3b [(5,.dc 0x6c42f)])]),(46,.s 1 0x42200000100412 0x20040005011a0 0x8406040000815d2 [(47,.s 0 0x8000001830a0 0x2000200000002452 0x2010e00000501422 [(8,.c 0 0x10400000082400 0x2000200000500500 0x10c00000503102)]),(13,.c 0 0x8004000000820e0 0x2002200000502110 0x840404000580552)]),(13,.ds 0x6e [(8,.s 1 0x2842a00000000400 0x2002205000082002 0x840805000502502 [(50,.c 2 0x5000082102 0x444800000580000 0x440805000102402)]),(4,.ds 0x5b13649824 [(61,.c 0 0x4005000402400 0x2020000000100410 0x2420805000082080)]),(38,.c 0 0x404004000402480 0x802000000180440 0x2c202040000820e2)]),(38,.c 1 0x8006000000580040 0x28000040000804c0 0xa806200000501532)]
private def c2_36 : Cert := .s 0 0x224880840420420 0x2142420200008410 0x4360ca5240002032 [(58,.s 0 0x340080200402430 0x200600190002a040 0x546804b40028410 [(59,.s 1 0x20200014000a001 0x6000900028132 0xa00001240002533 [(63,.c 0 0x400004140020410 0x800001a00008420 0xc00000b40002033),(38,.dc 0x1d7725371bc460b82603805)]),(8,.s 1 0x2002001300008402 0x20600090042a001 0x2200085240002503 [(47,.c 0 0x204001200402402 0x210000090002a100 0x400801b00028503)]),(0,.ds 0x5 [(38,.dc 0x132478b61ec6d1502e)]),(1,.ds 0xe [(56,.dc 0x1c349837)])]),(59,.s 0 0x42200040400024a0 0x106020900128410 0xa26401b4002a020 [(8,.s 1 0x102000100108401 0x400600494012a002 0x4100025240002503 [(46,.c 0 0x4200004040002402 0x102000900128500 0x80040494002a103)]),(0,.ds 0x5 [(36,.dc 0x77992498f52286d0fc2f)]),(1,.ds 0xe [(57,.dc 0x1ca4d83f)])]),(8,.ds 0x11806 [(47,.s 1 0x800100108403 0x420442110010a000 0xc21a00422503 [(53,.c 0 0x4024800000022002 0x2100000900502100 0x20820b00500503)]),(57,.ds 0x1ca569062988f [(35,.dc 0x123478f5)]),(53,.c 1 0x4002004100102002 0x146020b00520400 0x41400a4240002503),(32,.c 0 0x4140024200022400 0x200040110010a002 0x21404a1200400503),(20,.c 1 0x102084040100100 0x2106001a00120400 0x2000485240002503)]),(6,.ds 0x40c33 [(49,.s 1 0x200004010a003 0x424a0200528020 0x40425240022443 [(62,.c 1 0x2208004010a020 0x2005000528440 0x204a5240002461)]),(20,.s 1 0x220080140102020 0x4401b00120040 0x260c85240002462 [(62,.s 0 0x4100404200020401 0x20081040002460 0x160480b40102021 [(47,.c 0 0x4020000900022020 0x100401200102040 0x20c01b00000461)]),(0,.ds 0x7 [(36,.c 0 0x44000900020420 0x801000100440 0x44880940122001)])]),(0,.ds 0x7 [(54,.dc 0x7c95d48d1e418f52d805)])]),(7,.s 1 0x142020300108410 0x6804940528080 0x160c25240002492 [(43,.s 0 0x40000a00022490 0x202240110010a002 0x2360481a00000413 [(50,.c 0 0x202400100000a002 0x140000200122090 0x2060081200028483)]),(61,.s 1 0x14010a081 0x44420b00528010 0x2040425240002491 [(47,.dc 0x7bd7e5d54d49c7e1b45709005)]),(0,.ds 0x7 [(38,.c 0 0x2200490000a080 0x4420000502010 0x26400b00408401)])]),(20,.ds 0x40ca3 [(61,.s 0 0x44004900120410 0x2000401200000401 0x264480b40102031 [(47,.c 0 0x24800800020420 0x2000401300100410 0x2220c01200002021)]),(0,.ds 0x6 [(53,.dc 0x7c9974c91f4346c15405),(5,.ds 0x23c2a [(50,.c 0 0x44080000022020 0x805040102000 0x44804240120401)])])]),(32,.ds 0x103 [(61,.ds 0x1ad5393248d052d46e0b406 [(47,.c 0 0x222000100040a020 0x420300022010 0x2020c21200028401)]),(0,.dc 0x7c97d5753248d062d86c15405)]),(0,.ds 0x6 [(53,.ds 0x7dd5d53405 [(38,.c 0 0x6022004000002000 0x4000800402010 0x2026020a00400401)]),(5,.ds 0x23c2a [(50,.c 0 0x44080000422020 0x200080504000a000 0x44824240020401)])])]
private def c2_37 : Cert := .s 0 0x244080504420420 0x2120421410100410 0x20644051540251c0 [(62,.ds 0x1f6 [(15,.s 2 0x40015400c170 0x4800084100408041 0x800080440404531 [(41,.ds 0x14e [(30,.c 0 0x4040000400004430 0x100020450008540 0x4840000044408151)])]),(59,.dc 0x7c9de6b94f4c8a5228770b805),(32,.s 0 0x4000084400025520 0x100000500500451 0x1004a1014505121 [(54,.c 0 0x20481410404420 0x4040000500001440 0x4060421010105101),(53,.c 0 0x4020084410024400 0x100020504500410 0x20080114405141)]),(0,.ds 0x1dc05 [(38,.dc 0x7c9ae53d322d8a50cc2e)])]),(59,.s 0 0x300024400020481 0x540109532 0xb20421040005133 [(58,.ds 0x1d6 [(57,.c 0 0x600000440004410 0x800001510009400 0xc0000414002d112),(50,.c 1 0x1050005130 0x804005010028000 0x80400044000d533),(28,.c 0 0x4400020532 0x800001510009400 0xc00000140009133)]),(50,.s 1 0x4021010109000 0x250500241b0 0x400044010d533 [(56,.c 0 0x820005400024480 0x104020400109400 0x82400104000d122)]),(28,.c 1 0x140109130 0x425010128080 0x421550001533)]),(58,.s 1 0x8014000d170 0xa004005110428040 0xa000085450005533 [(57,.c 0 0x600084450404400 0x2040001504028440 0x440004154025112),(26,.c 0 0x84400005532 0x2004001504008440 0x504000144001133)]),(15,.s 0 0x1404a4400004410 0x20000005400085e0 0x3444201444001b0 [(28,.s 0 0x200080400400423 0x44420010000410 0x444005400081d3 [(38,.c 0 0x204020400400530 0x45100084c0 0x4240100001b3)]),(0,.dc 0x1965d54d4dd062c8770a805),(1,.c 0 0x2000844404045e0 0x104020500008410 0x4440414400c1c2)]),(0,.ds 0x5 [(38,.c 0 0x2024000410400420 0x45001055d0 0x20204240140051e1),(14,.ds 0x72 [(22,.c 0 0x24000540400420 0x2040421400004450 0x604201400041b1)])]),(1,.ds 0xf [(28,.ds 0xe3 [(4,.c 0 0x4004500520490 0x2000a1450001400 0x224480140501012),(20,.c 0 0x2040054000005c0 0x20080550100420 0x604850500201e2)])])]
private def c2_38 : Cert := .s 2 0x1004208141281d0 0x3008a4040501032 0x8048400295c2 [(54,.s 1 0x440021810100000 0x2000a10504091e0 0x4400008401095cb [(53,.ds 0 [(62,.c 0 0x20080800400440 0x4040020010001400 0x4060000840101149),(63,.c 0 0x200008400004c0 0x40020000101402 0x6008004040104b)]),(46,.s 0 0x2000800404095e0 0x2040000810100400 0x404008401091cb [(62,.c 1 0x80040109120 0x400810508000 0x480050001569)])]),(59,.s 1 0x820021810008000 0x40000250501211b0 0x82000084010953b [(58,.ds 0 [(57,.c 0 0x400004800020410 0xa00001010001400 0xe0000084000911a),(63,.c 0 0x400004800020410 0x800001000009420 0xc0000084000103b)]),(46,.s 0 0x40000040401215b0 0x900000810008400 0x80040084010913b [(57,.c 1 0x4040109180 0x400810128000 0x40405000159a)])]),(58,.s 1 0x400001804028040 0x200885040409060 0x40088484402141a [(8,.c 1 0x2000885000008400 0x2400001814428000 0x400884054001503),(28,.s 0 0x80042842a 0x200880000001451 0x60088405002900b [(36,.c 0 0x600080800420420 0x1010000458 0x40080084002105b)]),(0,.c 0 0x4800420428 0x2000081040009450 0x400884044021019)]),(53,.ds 0x1f7 [(63,.c 0 0x20800804420402 0xa4040100418 0x208840440010cb),(3,.c 1 0x4100824040101002 0x100020814520080 0x400088405400148b),(0,.c 1 0x20020014100010 0x8a4800520410 0x208840540015c1)]),(36,.s 2 0x1814500170 0x42008810400210c1 0x200880840501531 [(1,.s 2 0x801054001062 0x18005201d8 0x80004050153a [(43,.ds 0x15f [(20,.c 0 0x200081014000420 0x1000008001004d0 0x18140201ca)])]),(3,.c 0 0x800800521420 0x6100001014000480 0x42008810441010a9)]),(3,.ds 0x1f [(47,.c 0 0x4000800800429480 0x2300020010100420 0x4200c200001090ab),(0,.s 1 0xa4010000408 0x208501090a0 0x484044509409 [(17,.dc 0x22c2f)]),(12,.c 0 0xe200084040401420 0x100020814020480 0xe00040484402108a)]),(0,.c 0 0x40000048005205b0 0x2000420014008440 0xca0854501131)]
private def c2_39 : Cert := .s 1 0x2012421010000008 0x200208015000d1e0 0x104213400095cb [(63,.ds 0x7f94c438b62901d [(46,.c 0 0x400800004054a0 0x400100108440 0x404000400050cb),(53,.c 0 0x200001400044c0 0x40020200101402 0x6008034040104b)]),(53,.ds 0x6b8b6 [(20,.s 1 0x20001401041c0 0x4006080100100009 0x400802400045cb [(28,.dc 0x1b16bd0e3dce707405)]),(41,.ds 0x7cde96d9a9685931d81d [(22,.ds 0xb3 [(62,.c 1 0x2000140005140 0x32000110400000 0x30020050005549)])]),(50,.dc 0x19357877)]),(57,.ds 0x72cb3 [(20,.ds 0x7b50429077 [(28,.dc 0x10e3981d)]),(14,.dc 0x7b5d6495041f077)]),(50,.ds 0x659242d8a6 [(41,.c 0 0x14020010404420 0x20400000000094c0 0x500200500051ab),(52,.c 0 0x4100800404004a0 0x44001000108440 0x454000240101183)]),(20,.s 0 0x20104010100044a0 0x2000140100549 0x605040125000014b [(43,.c 1 0x20013001001c0 0x2012480110104020 0x20104012100005cb)]),(22,.ds 0xb3 [(14,.dc 0x7b94d439041f0770740e)])]
private def c2_40 : Cert := .s 1 0x421210000212 0x211100281e8 0xc0030212935b [(58,.s 1 0x1210001107 0x200081110428060 0x40000030002935f [(38,.c 0 0x20000000040033a 0x400004110008040 0xc0000421000131f),(47,.c 1 0x1110028148 0x200001210400230 0x80030042935f)]),(38,.s 1 0x10000035b 0x40000041021090d0 0x2021210932f [(46,.c 1 0x10009106 0x40000041105000b0 0x40010050937f),(22,.dc 0x2d80f)]),(43,.s 1 0x102109050 0x22048110000025a 0x204012121092ae [(8,.c 1 0x300128300 0x220481110108000 0x20401212021303),(17,.ds 0x4948f0ac06 [(53,.dc 0x7dda9)]),(0,.ds 0x6 [(15,.dc 0x1f027)])]),(54,.s 1 0x210100011a4 0x200421210400203 0x4003021093af [(53,.c 1 0x20020010000248 0x4000020110500080 0x2000030050134f),(6,.dc 0x29835)]),(22,.s 1 0x21210001185 0x20021112408060 0x204003020091df [(47,.ds 0x17e4341f [(8,.c 0 0x4220800002008002 0x21110001100 0x20c00302409103)])]),(62,.ds 0x1f3 [(5,.c 0 0x4000401000020248 0x20310108020 0x800c21212001269),(2,.dc 0xcf22c15)]),(2,.dc 0xcf22c15)]
private def d2_0 : D1Cert := .o 0 0x108628404d8 0x12001010dcc00 0x100007728687c [(56,0x6300000000000000,c2_0),(17,0x528000,c2_1),(53,0xc60000000000000,c2_2),(51,0x18000000000000,c2_3),(36,0xa5000000000,c2_4),(9,0x1200,.s 0 0x8222160f8 0x210311292004 0x100023308025f [(18,.s 0 0x1200a00041003 0x1010110206084 0x2100072df [(24,.dc 0x51d0730c16)]),(23,.s 0 0x1210800803024 0x1000110090058 0x20030000327f [(14,.dc 0x5ac76)]),(12,.s 0 0x1000021291003 0x2101102100a4 0x10000100012ff [(35,.c 0 0x10008000002f8 0x1000031290000 0x2108125f)])]),(0,0x3,.ds 0xbc0a805 [(28,.dc 0x16a4350638c3d),(33,.ds 0x10d [(13,.c 0 0x1200063840020 0x1000300000c50 0x262842485)])]),(33,0x240000000,.ds 0x10d [(13,.c 0 0x1210142000050 0x10002218c0c00 0x3628424f4)])]
private def d2_1_ch0 : List (Nat × Nat × Cert) := [(13,0x480002400,c2_11),(25,0xc00006000000,c2_14),(51,0x18000000000000,c2_15)]
private def d2_1_ch1 : List (Nat × Nat × Cert) := [(58,0xc00000000000000,c2_16),(15,0x5000028000,c2_17),(9,0x240001200,.s 0 0x4080100031884080 0x2080040200201047 0x6210a31085207 [(41,.ds 0x14e [(24,.dc 0x40cc20fc1e),(32,.dc 0x7bd0307405),(3,.s 0 0x4084000020a05000 0x2030810a80084 0x8201080000528f [(61,.c 0 0x84010800800288 0x2080020020084000 0x402002008520d)])]),(32,.ds 0x7bd0328c3507405 [(42,.dc 0x558ef39cc727c660580d),(43,.ds 0x15e [(24,.dc 0x3083f)])]),(20,.ds 0x6498f5a95e51d1f29c1d03405 [(7,.dc 0x19762d6b5690e3a89a1c83e),(33,.ds 0x10d [(3,.c 0 0x6084300210000004 0x820d0020184000 0x20000c023008420f)])]),(43,.ds 0x15e [(24,.dc 0xc20fc1e),(3,.c 0 0x4084080020084208 0x2082010810a00080 0x4006010a0080128f)]),(3,.ds 0x1d [(49,.c 0 0x4080100020884088 0x82000001200200 0x400200022080120f),(35,.dc 0x1f55951a)])]),(2,0xc,.s 0 0x40801a0031884800 0x2086240900200040 0x63b0910584805 [(1,.ds 0x51cb729c0d [(3,.ds 0x1e [(28,.c 0 0x84010900d00008 0x801e0010000000 0x1e0100d0000e),(14,.c 0 0x4190100f04008 0x82060000a00000 0x8403010050000e)])]),(3,.ds 0x1e [(28,.c 0 0x84210900d00008 0x4080100010000000 0x40001e0100d0000d),(14,.c 0 0x4084180000004008 0x2082250100e00000 0x4004030100f0000d)])]),(0,0x1,.c 0 0x40843e0020004800 0x2082000911f00000 0x20e0920d048c1)]
private def d2_1 : D1Cert := .o 0 0x4006110d00d20480 0x20000e0430a84c40 0x862b0931584802 (d2_1_ch0 ++ d2_1_ch1)
private def d2_2_ch0 : List (Nat × Cert) := [(37,c2_20),(44,c2_21),(47,c2_22),(52,c2_23),(62,c2_24),(59,c2_25)]
private def d2_2_ch1 : List (Nat × Cert) := [(43,c2_26),(13,c2_27),(38,c2_28),(54,c2_29),(14,c2_30),(51,.ds 0x6794e3d4b72bc4d0f42607805 [(24,.s 0 0x102050c00041080 0x40441000359 0x10a0312440013c9 [(46,.c 0 0x8050c000410d0 0x102040441040108 0x8400045001359),(58,.ds 0x1d6 [(12,.ds 0x12319425 [(26,.s 0 0x400050c05040000 0x10a041400040008 0x408011844001158 [(0,.ds 0x5 [(4,.dc 0x23)])])])])]),(1,.ds 0xe80d [(6,.ds 0x53ce72c8a319836 [(58,.dc 0x75d25434f738cd5)]),(58,.c 0 0x8041e04640000 0x502050410000208 0x40801124460131a),(12,.dc 0x53cd62d8ae1944f0941f)]),(58,.c 0 0x8241e04640000 0x2502040450000218 0x408011244601359),(12,.dc 0x14f498d62d8ae1944f09c1f)]),(58,.ds 0x1d54990e41cff3dc6713437 [(8,.s 0 0x4250d00441100 0x2000041605240203 0x502210314001303 [(11,.s 0 0x502250c00040000 0x4041484600800 0x506010284601103 [(61,.dc 0x1ef649423dcd62c894),(30,.dc 0x6494249d0f3d494)]),(30,.c 0 0x506050c10440000 0x2000241605240000 0x502001254201103),(31,.c 0 0x502250c00040200 0x2000041495600000 0x502010284401303)]),(1,.ds 0xd62c80e [(21,.ds 0xaf [(12,.ds 0x66 [(36,.s 0 0x404000c00040a18 0x102001400240004 0x5020000c0001a1e [(32,.dc 0x10613c15)])])])]),(26,.ds 0x10535807 [(24,.s 0 0x4050dc0040058 0x102041401041004 0x5020001c400105d [(33,.dc 0x759c365d8b50d0d3fcc20dc15)])]),(0,.c 0 0x2004041e11640004 0x402240500040a18 0x24000012d1201a5d)]),(7,.s 0 0x4250c80540009 0x2102041411241080 0x102420280501a99 [(32,.ds 0x418d509807 [(1,.c 0 0x40100301090 0x100461214600200 0x40170454121a)]),(26,.ds 0x3d8d509805 [(1,.dc 0x14b16c0d),(11,.c 0 0x4630c00040818 0x2002041604040080 0x1004212c4101899)]),(1,.s 0 0x4050c00740080 0x102461610040a00 0x44212c0700a1a [(12,.dc 0x1941f)]),(30,.ds 0xf6 [(22,.c 0 0x104010c40441010 0x2002241610040880 0x100421250001899)])]),(30,.s 0 0x4210c0144011a 0x2000461614240040 0x10062125510111b [(49,.ds 0x638c22986616c4508c1d0580d [(21,.dc 0x52caf)]),(11,.ds 0x5f [(26,.s 0 0x4240c40040158 0x100071400141804 0x10041024410115f [(61,.dc 0x1ef508a6)]),(2,.c 0 0x2004250c40041002 0x100461400140858 0x200040124060184f)]),(2,.ds 0x17 [(46,.dc 0x550e3358c30dc2707c16)])]),(1,.ds 0xf [(41,.s 0 0x4030c00040a18 0x102000594640000 0x20184601b1e [(6,.dc 0x354b219c37)]),(12,.c 0 0x106050c00441004 0x440594240850 0x10240109420130e)]),(12,.ds 0x1ee7198e48cc32dcab19807 [(31,.ds 0 [(49,.c 0 0x20001440b18 0x2001004240000 0x21084201b59),(41,.c 0 0x10c00440b58 0x2000020415240000 0x100020084001b59)]),(41,.dc 0xb2)]),(0,.ds 0x6 [(24,.c 0 0x4041c00040348 0x2440581040010 0x42128500035d)])]
private def d2_2 : D1Cert := .plain (.s 0 0x4250c81740004 0x2102461614040200 0x421385700b5c (d2_2_ch0 ++ d2_2_ch1))
private def d2_3 : D1Cert := .o 0 0x4434600082002008 0x284a800084002004 0xc78c000460801cc [(32,0x900000000,c2_31),(34,0x480000000,c2_32),(41,0xa0000000000,c2_33),(33,0x240000000,c2_34),(10,0x2400,c2_35),(20,0x500000,.s 1 0x84a800004100004 0x224010001800c8 0x868e0100400037e [(62,.s 1 0x842800004100004 0x4002004000100330 0x840c0000408037c [(36,.c 1 0x1000100358 0x12000000180010 0x81280100400036c)]),(50,.c 1 0x800800004080064 0x440040001800d0 0x84480100410033e),(38,.ds 0x136 [(59,.c 1 0x122000000000b4 0x8000204000180110 0x80324040001003ae),(26,.ds 0x1ad35427 [(8,.dc 0x1ef6bda76656e4d4d6)])])]),(36,0x5000000000,.s 1 0x28010000010e4 0x84c001004080040 0x84ea000040013be [(62,.ds 0 [(52,.dc 0x7d97f498d633c671382d09015),(25,.c 1 0x1000000358 0x2001002080000 0x80280000600037c)]),(58,.ds 0x1ec [(63,.dc 0x1fe6c57f0bc17)]),(25,.ds 0xcd [(8,.dc 0x6357d5b84e1180e),(9,.c 1 0x28000000800e4 0xa014201000080240 0xa0128010020002be)])]),(4,0x30,.s 1 0x808a00000001014 0x412200002080090 0xc3ac00006001206 [(50,.dc 0x765a96540e)]),(9,0x1200,.ds 0x19c4e [(25,.s 1 0x848800000080004 0x400420000208000a 0x8488000020003ce [(49,.c 0 0x4848000000000084 0x2000002080040 0x84a00000200030e)]),(1,.s 1 0x20000000801c0 0x84e800000001004 0x848c000000813ce [(63,.dc 0x1d66b434)])]),(1,0x2,.s 1 0x20000000801c0 0x436400002000008 0x430c000060801ce [(63,.dc 0x1de6d43b)])]
private def d2_4 : D1Cert := .o 1 0x2421314108000 0x420688414010d000 0xca5254005458 [(13,0x2000,c2_36),(34,0x400000000,c2_37),(35,0x800000000,c2_38),(54,0x840000000000000,c2_39),(53,0x420000000000000,.s 1 0x200010010041a 0x26880140524000 0x208802400055db [(28,.ds 0x13639c24 [(41,.c 0 0x4020804040020482 0x4020110001450 0x2480014040115b),(47,.c 0 0x4020800000020482 0x4000110500418 0x2480030050115b)]),(62,.ds 0x1f353933 [(22,.ds 0x711a9535062d867154470dc27 [(47,.c 1 0x800100005050 0x4100020300000450 0x100820200405509)]),(26,.c 1 0x102000140101150 0x4102084204104000 0x4000020344001559)]),(38,.s 1 0x102000000100458 0x106004104504080 0x400030440155b [(63,.c 0 0x200041000044c8 0x20004500410 0x2000030440104b),(41,.ds 0x14c [(49,.dc 0x14e4dcd52cc7719c470fc37)])]),(26,.ds 0x1a95794e3546711c3f0dc0d [(56,.c 0 0x802000055c0 0x104020104100400 0x240003440011ca),(63,.dc 0x1ff29c730ec34)]),(41,.ds 0x14e [(1,.dc 0x1d40f)])]),(8,0x100,.ds 0x5f44703405 [(17,.ds 0x8b [(57,.s 0 0x200880040105400 0x2012421010000400 0x210c21240121102 [(32,.ds 0x40ce7 [(61,.dc 0x7bd4d)])])]),(22,.ds 0xb3 [(62,.s 0 0x400080404000d400 0x112421010000400 0x4010c21240409101 [(32,.ds 0x40ce7 [(56,.dc 0x71d25)])])])]),(5,0xa0,.ds 0x8b0bc05 [(38,.s 1 0x200410010d040 0x2420314508020 0x42421400544b [(50,.dc 0x64c2f),(62,.ds 0x1f61cc35 [(22,.dc 0x1f1715a743477194560d81e)])]),(22,.ds 0xb3 [(62,.ds 0x1f71fc2b [(14,.c 1 0x21140008048 0x2821000004420 0x102c00340408449)]),(1,.ds 0xd [(6,.dc 0x17d5dd4f3d4e7194560d82d)])]),(1,.ds 0xd [(6,.ds 0x34 [(49,.c 0 0x2080000105420 0x421204028440 0x2420244121002),(20,.s 0 0x8114000000120400 0x880140004460 0x8110c81244104022 [(28,.dc 0x5f8e7)])])])]),(17,0x420000,.ds 0x8b [(57,.ds 0x1cf [(14,.s 0 0x200080140000458 0x2002000200120402 0x200042134002405a [(47,.dc 0x7b5cf5fd4b48d0d29c8d1c80d)]),(1,.ds 0xd [(6,.c 0 0x2104a1010000400 0x2000300120440 0x10c21250021042)])]),(1,.ds 0xd [(6,.ds 0x34 [(49,.c 0 0x2080000105400 0x421200020440 0x2420240121002),(20,.dc 0x17d39c36)])]),(0,.ds 0x5 [(4,.c 1 0x2000140105010 0x4006421310120000 0xca1250005411)])]),(0,0x3,.ds 0x5 [(4,.s 0 0x4004080040005410 0xa012005110108400 0xa0104a5254005011 [(47,.c 1 0x800100109010 0x4004401110004010 0xc2121010d401)])])]
private def d2_5 : D1Cert := .o 1 0x400304420250 0x4200800122108050 0xc0020652d3a4 [(28,0x10000000,c2_40),(53,0x420000000000000,.s 1 0x40020204120016 0xa4020104359 0x86000030442034f [(47,.ds 0x17e43c8f1983f07406 [(62,.c 1 0x800100005054 0x4100020300020250 0x10082020050530d)]),(62,.ds 0x1f6 [(12,.c 1 0x10020100000258 0x4820004104420050 0x8300a000440130d),(2,.c 1 0x110020000120218 0x1200a4100104050 0x83000030442024d)]),(7,.ds 0xf80f [(12,.ds 0x35466 [(17,.dc 0x23c06)])]),(12,.ds 0x35466 [(17,.dc 0x23c06)])]),(54,0x840000000000000,.s 1 0x20000012000091e4 0x204008112210c040 0x404203021013ad [(52,.s 1 0x122108040 0x2104a1100508220 0x104212220013c5 [(1,.ds 0xd [(7,.c 1 0x401300508200 0x2000a0120108080 0x2404a1222401202)])]),(22,.s 1 0x10000d1e4 0x20040010240804b 0x404202220051af [(36,.c 0 0x4240000020005084 0x2000001100400160 0x400001024051af)]),(1,.ds 0xd [(41,.c 0 0x2000200000042a8 0x40000122000040 0x24002002200930e)])]),(36,0x21000000000,.s 1 0x20008010000050e4 0x6200081024020242 0x40008001045253be [(0,.ds 0x1cc06 [(5,.c 1 0x4000001120000048 0x80104424260 0x4000801026521209),(25,.s 1 0x11000041d4 0x4000000104420250 0x4000881006004385 [(3,.c 0 0x4000880000024084 0x2000001102000008 0x88010640420d)])]),(25,.ds 0x334b3 [(8,.dc 0x1e973d7d418b6238731180d)])]),(38,0x84000000000,.s 1 0x400102108058 0x4200004324508201 0x2004002064053fd [(1,.c 1 0x410010d184 0x200000122508078 0x4042260053de)]),(3,0x8,.dc 0x5f4a41f01f03c07),(0,0x3,.ds 0x6 [(17,.c 1 0x3000001f4 0x10400120024050 0x10c002021211a5)])]
private def d2_6 : D1Cert := .o 1 0x400e000020108008 0x2884042509022 0x400cc2527600100a [(59,0x800000000000000,.s 1 0x2421010108000 0x400600006010820b 0x80042125000122b [(25,.c 1 0x102020210000220 0xc116005010020000 0x801002524200022b),(58,.ds 0x7f9363b88b [(51,.c 1 0x1200009020 0x512005010028000 0x51200025000122b)]),(51,.ds 0x1a64cc8b [(56,.dc 0x1c41fc4e)]),(17,.ds 0x8b [(29,.c 0 0x10420000020028 0x902001220100000 0x81042126002100b)]),(38,.c 1 0x6020010109000 0x4800024230000020 0x80640020010922b)]),(54,0x40000000000000,.s 1 0xa00e000010109000 0x2002080072400060 0x801c421062109248 [(33,.ds 0x4341f03405 [(52,.c 0 0x404c080020400020 0x410000042108040 0x445c000262100203)]),(1,.ds 0xd [(41,.c 1 0x6000010000248 0x4a020030400020 0x4c02006200924a),(52,.dc 0x1b76859f65cf633834)]),(0,.ds 0x7 [(29,.c 1 0x2000001040109060 0x2012081020408040 0x412420040501229)])]),(17,0x4000020000,.s 1 0x2106400010020048 0xa10a0a1230000020 0x800cc21262121049 [(52,.dc 0x7dd4c2900d),(1,.ds 0xd [(20,.dc 0x19939ca4)])]),(58,0x400000000000000,.ds 0x1ec0d807 [(63,.c 0 0x400080000400028 0x1204008240 0x40080024400120b),(9,.dc 0x18f490e41fc4d03405)]),(9,0x40000200,.ds 0x18f53124390a71fc4d0d405 [(1,.dc 0xd80d)]),(6,0x40,.ds 0xd807 [(62,.c 1 0x421214008040 0x112081000408060 0x112c20216101001)]),(0,0x1,.dc 0x7)]
private def d2_7 : D1Cert := .plain (.s 1 0x200200405000010a 0x6a0e880030008004 0x808c8424440830f [(63,.c 0 0x840080204400004 0x804040008002 0xc40c2424400020f),(52,.ds 0x14c [(54,.c 1 0x410420000008200 0x204080060408000 0x4104a0260000307)]),(41,.ds 0x14d [(22,.c 0 0x424c804020400000 0x2102020010008004 0x604a80406000810f)])])
private def d2_8 : D1Cert := .plain (.dc 0x10d19c4d03405)
private def d2_9 : D1Cert := .plain (.dc 0x5)
private def orbs_2 : List (Nat × Nat × D1Cert) := [(48,0x1000008000000,d2_0),(55,0x1080000000000000,d2_1),(18,0x14a000a50000,d2_2),(19,0x210001080000,d2_3),(10,0x480002400,d2_4),(32,0x900004800,d2_5),(5,0xf0,d2_6),(15,0xa5000528000,d2_7),(9,0x240001200,d2_8),(0,0x3,d2_9)]
set_option maxHeartbeats 8000000 in
private lemma modes_2_ok : checkModesOk5 l4_2 cands_2 modes_2 badCols_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_2_ok : checkVmCompatOk cands_2 0x3 0x1fc 0x3ffffe00 0x7ffffc0000000 0x80001c0000e04 0x10000e00007008 0x3e001f0000f8031 0x7c003e0001f000c2 0x420421202109000 0xb9d384241c212158 0x840884044420200 0xd6ad5080aa8405a4 0xe31e210931084803 compat_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_2_ok : checkCandsComplete l4_2 cands_2 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_2_ok : checkAutsOk5 l4_2 cands_2 auts_2 orbs_2 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_2_nodup : cands_2.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_2_ok : chkMode_2 0 (0xffffffffffffffff - (0xffffffffffffffff &&& foldOrbsD1 orbs_2 0)) 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_0_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 48) 0x6f782b5b77fffeff d2_0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_1_ch0_ok : checkD1OrbsG chkMode_2 compat_2 0 0x4006110d00d20480 0x20000e0430a84c40 0x862b0931584802 (1 <<< 55) 0x6c1eff5ff7fafecf d2_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_1_ch1_ok : checkD1OrbsG chkMode_2 compat_2 0 0x4006110d00d20480 0x20000e0430a84c40 0x862b0931584802 (1 <<< 55) 0x6c063f5b71fadacf d2_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb2_1_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 55) 0x6c1eff5ff7fafecf d2_1 = true := by
  unfold d2_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb2_1_ch0_ok ?_
  rw [show peelOrbsC 0x6c1eff5ff7fafecf d2_1_ch0 = 0x6c063f5b71fadacf by decide]
  exact orb2_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb2_2_ch0_ok : checkChG chkMode_2 compat_2 0 0x4250c81740004 0x2102461614040200 0x421385700b5c (1 <<< 18) 0xed5eff7fd5707bdf 6 d2_2_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_2_ch1_ok : checkChG chkMode_2 compat_2 0 0x4250c81740004 0x2102461614040200 0x421385700b5c (1 <<< 18) 0xa54e6f5fd5707bdf 6 d2_2_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb2_2_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 18) 0xed5eff7fd5707bdf d2_2 = true := by
  unfold d2_2; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb2_2_ch0_ok ?_
  rw [show peelCh 0xed5eff7fd5707bdf d2_2_ch0 = 0xa54e6f5fd5707bdf by decide]
  exact orb2_2_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb2_3_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 19) 0xec7eea5fc65037fe d2_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_4_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 10) 0xef76ca5f5452f1fb d2_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_5_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 32) 0xef70ca523652d3ff d2_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_6_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 5) 0xed5eca527652924b d2_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_7_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 15) 0xef5eca427440030f d2_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_8_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 9) 0xef7ec0023200110f d2_8 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb2_9_ok : checkD1Cert chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c (1 <<< 0) 0xec7ec0003600010c d2_9 = true := by decide
private lemma orbs_2_ok : checkOrbsG5 chkMode_2 compat_2 0 0x463440002a212008 0x294a80001c212004 0xc78c0000600495c 0xffffffffffffffff orbs_2 = true := by
  unfold orbs_2
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffff - (1 <<< 48)) &&& compat_2 48 = 0x6f782b5b77fffeff by decide]; exact orb2_0_ok
  rw [show 0xffffffffffffffff - (0xffffffffffffffff &&& 0x1000008000000) = 0xfffefffff7ffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfffefffff7ffffff - (1 <<< 55)) &&& compat_2 55 = 0x6c1eff5ff7fafecf by decide]; exact orb2_1_ok
  rw [show 0xfffefffff7ffffff - (0xfffefffff7ffffff &&& 0x1080000000000000) = 0xef7efffff7ffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7efffff7ffffff - (1 <<< 18)) &&& compat_2 18 = 0xed5eff7fd5707bdf by decide]; exact orb2_2_ok
  rw [show 0xef7efffff7ffffff - (0xef7efffff7ffffff &&& 0x14a000a50000) = 0xef7eeb5ff75affff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7eeb5ff75affff - (1 <<< 19)) &&& compat_2 19 = 0xec7eea5fc65037fe by decide]; exact orb2_3_ok
  rw [show 0xef7eeb5ff75affff - (0xef7eeb5ff75affff &&& 0x210001080000) = 0xef7eca5ff652ffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7eca5ff652ffff - (1 <<< 10)) &&& compat_2 10 = 0xef76ca5f5452f1fb by decide]; exact orb2_4_ok
  rw [show 0xef7eca5ff652ffff - (0xef7eca5ff652ffff &&& 0x480002400) = 0xef7eca5b7652dbff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7eca5b7652dbff - (1 <<< 32)) &&& compat_2 32 = 0xef70ca523652d3ff by decide]; exact orb2_5_ok
  rw [show 0xef7eca5b7652dbff - (0xef7eca5b7652dbff &&& 0x900004800) = 0xef7eca52765293ff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7eca52765293ff - (1 <<< 5)) &&& compat_2 5 = 0xed5eca527652924b by decide]; exact orb2_6_ok
  rw [show 0xef7eca52765293ff - (0xef7eca52765293ff &&& 0xf0) = 0xef7eca527652930f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7eca527652930f - (1 <<< 15)) &&& compat_2 15 = 0xef5eca427440030f by decide]; exact orb2_7_ok
  rw [show 0xef7eca527652930f - (0xef7eca527652930f &&& 0xa5000528000) = 0xef7ec0027600130f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7ec0027600130f - (1 <<< 9)) &&& compat_2 9 = 0xef7ec0023200110f by decide]; exact orb2_8_ok
  rw [show 0xef7ec0027600130f - (0xef7ec0027600130f &&& 0x240001200) = 0xef7ec0003600010f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xef7ec0003600010f - (1 <<< 0)) &&& compat_2 0 = 0xec7ec0003600010c by decide]; exact orb2_9_ok
  rw [show 0xef7ec0003600010f - (0xef7ec0003600010f &&& 0x3) = 0xef7ec0003600010c by decide]
  rfl
private lemma solve_cls_2 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_2)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_2_ok vm_2_ok comp_2_ok auts_2_ok cands_2_nodup
    root_2_ok orbs_2_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw0 hd4 hnp34
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero (by rw [hd4]; decide))
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw0
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd4
  have hp : maskHasP34 (n45TargetMasks cid) = false := by
    cases h : maskHasP34 (n45TargetMasks cid); rfl
    exact absurd ((hasP34_iff_of_masks hcid hL4_eq).mpr h) hnp34
  have hcase : cid = 1 ∨ cid = 2 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) == 4 && !maskHasP34 (n45TargetMasks c)) ||
      ([1, 2] : List Nat).contains c) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hd, hp, beq_self_eq_true, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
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
  rcases hcase with rfl | rfl
  · exact False.elim (solve_cls_1 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)
  · exact False.elim (solve_cls_2 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
