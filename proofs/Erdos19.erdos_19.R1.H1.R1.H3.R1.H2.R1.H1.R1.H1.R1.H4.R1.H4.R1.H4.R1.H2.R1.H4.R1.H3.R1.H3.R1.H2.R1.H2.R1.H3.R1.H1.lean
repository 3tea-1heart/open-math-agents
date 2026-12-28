import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H1`
(isomorphism classes `['11', '12']`) via finite orbit-reduced 7-coloring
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

private def l4_11 : List Nat := [0xf,0xf0,0x311,0x522,0xa44]
private def cands_11 : List Nat := [0x821,0x1021,0x441,0x1041,0x481,0x881,0x1081,0xc01,0x1401,0x1801,0x812,0x1012,0x1042,0x282,0x882,0x1082,0x1202,0x1802,0x414,0x1014,0x1024,0x184,0x484,0x1084,0x1104,0x1404,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x448,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0x1208,0xc08,0x1408,0x1808,0xc10,0x1410,0x1810,0x1220,0x1820,0x1140,0x1440,0x980,0x1180,0x680,0x1280,0xc80,0x1480,0x1880,0x1900,0x1600,0x1c00]
private def compat_11 (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xfff7ffffbffffd5c else 0xfff3ffff7feffcb4) else (if i < 3 then 0xffdffffdfffffe63 else 0xffcffffbffffecb1)) else (if i < 6 then (if i < 5 then 0xf2ffffdfffbffe0b else 0xebbfffbfffffbd0e) else (if i < 7 then 0xe57fff7fff7f7c85 else 0x7bff6ffffffffc4a))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x37dedffffdfffc21 else 0x4ff5bffffffdfc14) else (if i < 11 then 0xfffd7ffff7fdb3ff else 0xfffcffffeff463ff)) else (if i < 14 then (if i < 13 then 0xffcffffbfffc67f7 else 0xfcffffeffffe1fff) else (if i < 15 then 0xebbfffbffffd1bdf else 0xe57fff7fff7c07bf)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xbdfbf7fffffc47ff else 0x4ff5bffffffc21ff) else (if i < 19 then 0xfffe7ffff9b3ffff else 0xfffcffffec63f7ff)) else (if i < 22 then (if i < 21 then 0xfff3ffff7c67fffd else 0xff3ffff7fe1fffff) else (if i < 23 then 0xf2ffffdffd1bffef else 0xe57fff7ffc077fbf))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xdf6ffdfffc47ffff else 0x37dedffffc23feff) else (if i < 27 then 0xfffe4bdde3fbffff else 0xfffd2ebfa3fffbff)) else (if i < 30 then (if i < 29 then 0xfffc957b63f7f7ff else 0xfffbf3ef1fffffff) else (if i < 31 then 0xfff7aebf17fffffe else 0xfff3957b0feffffd))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xffeffcf0ffffffff else 0xffdfcbd8fbfffffb) else (if i < 35 then 0xffcf95786fffeff7 else 0xff3ffc06ffdfffff)) else (if i < 38 then (if i < 37 then 0xfcfff307dfffdfff else 0xf2ffcb05fbbfffef) else (if i < 39 then 0xebbfae07b7ffbfdf else 0xe57f95036f7f7fbf))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xdfbfacb6b7ffffff else 0xdf6f94726effffff) else (if i < 43 then 0xbeffc3cddbffffff else 0xbdfb916b4ffeffff)) else (if i < 46 then (if i < 45 then 0x7bff0a9db3ffff7f else 0x37de815969fffeff) else (if i < 47 then 0x4ff5843b27fdfdff else 0x7bfc6ffff3fbfb7f)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0x37dc5fffe9f3f6ff else 0x4ff43fffe7f5f1ff) else (if i < 51 then 0xbdf3f7ff5feefffd else 0x4ff1bfff3fedfdfc)) else (if i < 54 then (if i < 53 then 0xdf4ffdfafeffeff7 else 0x37cedff9fdffeef3) else (if i < 55 then 0xcb3ffeb7ffdfbfdf else 0xc52ffd77fe5f7fbf))) else (if i < 60 then (if i < 58 then (if i < 57 then 0xb0fffbcfffbfdfef else 0xa47bf76fff7e5fbf) else (if i < 59 then 0x62bf6f9fffbfbf4f else 0x205edf5ffd3f7eaf)) else (if i < 62 then (if i < 61 then 0x4135bf3fff7d3d9f else 0x4f25bcfffefdfdff) else (if i < 63 then 0x34dad3fffdfefeff else 0x3d40ffffdfdfc7f))))))
private def modes_11 : List (List Nat) := [[0,0,1,2,2],[0,0,1,2,3],[0,1,2,3,3],[0,1,2,3,4]]
private def badCols_11 : List (List Nat) := [[0x1fffffffffffffff,0x63d78f193d2d2fff,0xffffff7fefffffbf,0x0,0x0,0x0,0x0],[0x1fffffffffffffff,0x63d78f193d2d2fff,0xedfdb72be777fd97,0xf77edd576bff76ad,0x0,0x0,0x0],[0x7fffffffffff,0x1fff80fffcfcfc7f,0x63d78f193d2d2fff,0xffffff7fefffffbf,0x0,0x0,0x0],[0x7fffffffffff,0x1fff80fffcfcfc7f,0x63d78f193d2d2fff,0xedfdb72be777fd97,0xf77edd576bff76ad,0x0,0x0]]
private def auts_11 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,6,5,7,9,8,11,10,12],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,6,5,7,0,2,1,3,9,8,11,10,12],[8,1,5,10,9,2,6,11,0,4,3,7,12],[8,5,1,10,9,6,2,11,4,0,7,3,12],[9,2,6,11,8,1,5,10,0,4,3,7,12],[9,6,2,11,8,5,1,10,4,0,7,3,12]]
private def chkMode_11 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0x3fc00 0x3fc0000 0x7ffffc000000 0x380001c0c0c00 0xc0000e0100003 0x3000070000100c 0x1fc000f800e0e070 0x20d0030901200000 0x43040c1020012000 0xcd21b42206440194 0xb44ad140480246a1 0xfabf6a84939b9b4a badCols_11 m U b0 b1 b2
private def c11_0 : Cert := .s 2 0x100042000400e10 0x2090004c018000 0x10092200c45ec10 [(23,.ds 0xbf [(16,.s 2 0x500020000000210 0x140060804400 0x500860024054410 [(37,.c 1 0x22040050000 0x60020020004200 0x60800068854400),(27,.dc 0x15237497)]),(29,.s 0 0x60100024846200 0x500002004042a10 0x560822020004c10 [(27,.c 1 0x60002020044810 0x400022008800810 0x540020020046200)])]),(19,.s 0 0x120062044400610 0x94200c01a200 0x54092002849e410 [(21,.ds 0x1c54b4ec35cac1d825 [(50,.s 2 0x20040008200600 0x12004000e000 0x520022008286410 [(26,.c 1 0x2002004400e010 0x500020000080210 0x50400000428e400)])]),(50,.s 2 0x60000004600 0x2090004c00a000 0x50092200c08e410 [(22,.dc 0x2d875)])]),(21,.ds 0xaf [(15,.c 2 0x40060048200 0x40490200c300000 0x10482006c248410),(29,.s 3 0x20020020200600 0x90000c116200 0x2090202c212c10 [(18,.c 0 0x520102008114c10 0x100020008142410 0x400122020252a00)]),(20,.ds 0xa6 [(11,.c 0 0x520902048100810 0x500022000046810 0x96000c346200)])]),(20,.ds 0xa6 [(22,.c 1 0x2092004c01a000 0x40060000104200 0x4094002c51ec00),(11,.s 0 0x400962004142200 0x60042024004200 0x160820060046810 [(27,.c 0 0x560000028100810 0x100020008146010 0x440062020046a00)]),(29,.c 0 0x500922008118410 0x160020020004410 0x6080002c05e200)]),(29,.c 2 0x92000c01a000 0x400000020044200 0x10090202c45ae10)]
private def c11_1 : Cert := .s 0 0xd00102042d99810 0x5000220001c6010 0x16024425fa00 [(48,.s 1 0x500122200d01010 0x20002104801a204 0x74100604841f014 [(42,.s 1 0x60002004841b014 0x41024000004210 0x241044048a1e404 [(50,.s 2 0x40048e00200 0x100000000f000 0x1020048e06414 [(38,.c 3 0x4000080a204 0x4004000e01400 0x402000060a414)]),(20,.c 1 0x441044000305000 0x1020000400610 0x24006004861b414)]),(29,.ds 0xed [(38,.s 2 0x100020000400610 0x20000420011a004 0x30002022061b414 [(23,.dc 0x2f463)]),(21,.s 0 0x401102220205200 0x20000020821a204 0x30102002801e414 [(20,.ds 0xa2 [(12,.c 1 0x700122008003010 0x1020020200210 0x301000228306404)])]),(10,.s 1 0x441102020101000 0x20100020001a204 0x34002022041b414 [(23,.c 0 0x41120220800414 0x400022000011414 0x541002020013200)])]),(50,.s 1 0x4112420080c000 0x500023000401210 0x545006008605414 [(13,.c 1 0x400126008c01410 0x1020040002210 0x45000248e02404),(30,.dc 0x434f2)]),(21,.s 1 0x501026000100410 0x100120000e204 0x10012024821f414 [(57,.c 1 0x401126000201010 0x200020048000210 0x201000248304404)]),(10,.s 1 0x20110024091a004 0x401007000001200 0x70002604041b414 [(54,.c 2 0x100020000400610 0x103200901000 0x30002304041b414)])]),(57,.s 2 0x142204100200 0x600040620c5000 0x4401622265c4010 [(27,.ds 0x1d35292b374b32b8a513815 [(53,.c 1 0x460020000304010 0x200062008080810 0x600420206c0a00),(11,.c 1 0x400020002544010 0x200062208000210 0x40042222640a04)]),(10,.ds 0x55 [(58,.ds 0x1d33dc15 [(53,.c 0 0x420040060380200 0x200040024240200 0x6000200041c0400),(21,.c 1 0x4000200621c0000 0x60004201200 0x2000402662c1404)]),(2,.s 0 0x200126040401404 0x2400000620c0004 0x400600266c0600 [(20,.dc 0x28867)]),(21,.s 2 0x20040060201200 0x1062021c0000 0x200240622c1410 [(26,.c 0 0x220024044001410 0x20002180410 0x200000026380200)])]),(11,.s 2 0x400020000400210 0x20146206104000 0x400162264700814 [(18,.c 1 0x600024040144010 0x162200000a10 0x260142260240804),(54,.dc 0x6d4f3)]),(2,.c 2 0x20062440000 0x400146004201200 0x400400667c4204),(21,.s 3 0x220040060201200 0x2001062021c4000 0x200240622c5010 [(26,.dc 0x1d36a5333dcef35873)])]),(38,.ds 0x5fd36 [(15,.s 0 0x20844226248200 0x40204380204 0x1008200205c8414 [(50,.ds 0x197 [(19,.c 2 0x4840004200200 0x100020200408410 0x104824004680414)])]),(53,.s 0 0x20044020b80200 0x840024252200 0x100820004dd2410 [(11,.s 0 0x120024000442210 0x4800004142200 0x104860024700810 [(23,.c 1 0x20044020800810 0x4800004040a10 0x104860024842000)]),(50,.c 0 0x124824000600410 0x100060000c80010 0x4840004ac2600)]),(50,.ds 0x19415014 [(56,.s 1 0x100024000001200 0x20200a80c04 0x104800204240e04 [(25,.c 0 0x4824202200404 0x104000200201804 0x100820004001e00)]),(19,.c 1 0x800040204601200 0x800824000082000 0x4860204202614)]),(2,.s 2 0x40020601a00 0x804006152000 0x820024653c04 [(23,.c 1 0x824004052000 0x100060000001a00 0x100840024853c04),(19,.c 3 0x44020280604 0x804004493000 0x820024212404)]),(10,.s 0 0x44206b51200 0x100060204202200 0x900024020453410 [(19,.c 1 0x24204013010 0x60020280210 0x900040224612600)]),(29,.s 3 0x20e81a00 0x8040069d2000 0x820024653810 [(33,.ds 0x10f [(18,.c 0 0x900004200911810 0x900020000042010 0x24020253a00),(47,.ds 0x13442cbb [(25,.c 0 0x804022011810 0x100020000013810 0x100820220202200)])])])]),(36,.s 1 0x2410020621c800 0x801008908e00 0x40492020cf10410 [(59,.s 1 0x800820004040000 0x4021200104604 0x4900244355c04 [(27,.ds 0x1b63749e [(11,.c 0 0x844000208300804 0x40020200204804 0x4021008144200)]),(19,.dc 0x1b65f4f23549e),(54,.dc 0x1b65fd67434f22186615415)]),(19,.s 1 0x420020040409010 0x490100c218200 0x44492020c694014 [(10,.dc 0x1d7654d42b49f21456)]),(18,.s 1 0x20020208b00414 0x121040019a10 0x6410004825dc04 [(58,.s 3 0x4000001040059200 0x20001208b00604 0x20020048259404 [(11,.c 1 0x20200940800 0x404001000000a00 0x424020048240004)])]),(12,.c 1 0x92004ee01010 0x440021000000210 0x44490020c305404),(54,.dc 0x6d9673c8d715416),(2,.c 1 0x90004ee18800 0x400021000008a00 0x40492000c314404),(30,.ds 0xf2 [(14,.dc 0x197530f52f8ad2988517424)])]),(53,c11_0),(47,.ds 0x17f [(50,.s 2 0x100042000401a10 0x80000024280e004 0x10082220040f814 [(19,.ds 0x27c7b [(21,.c 1 0x900062040009010 0x4820000200210 0x104842200287004)]),(21,.c 1 0x900062042001810 0x4820000200210 0x10484220020f804)]),(29,.s 1 0x100022002504210 0x40020200a90814 0x140802220619a04 [(59,.c 0 0x800820200186004 0x40000200397804 0x40820020211a00),(13,.c 0 0x820002d82014 0x40000020381814 0x40822220203a00)]),(14,.c 1 0x900062042c01810 0x820000210210 0x100842200395804),(2,.ds 0x715b44b414 [(21,.c 1 0x900042042188800 0x800000219a00 0x100862000393004)]),(54,.c 1 0x840060242d80010 0x100022000001a10 0x14084220019b800)]),(27,.ds 0xde [(11,.ds 0x658a617016 [(54,.ds 0x6d12d3b026 [(56,.dc 0x71d0c3b4a225414)]),(29,.ds 0xed [(33,.dc 0x1de428ce2d0a2)])]),(50,.s 0 0xd00062200c08210 0x422020c6200 0x50402000a6c6014 [(54,.s 3 0x44040208800204 0x200acc3000 0x440202020c2014 [(15,.c 0 0x4400000a0c8014 0x104020008400014 0x1400622024c0200)]),(12,.c 3 0x4040208a00204 0x200acc7000 0x40202022c6014)]),(54,.ds 0x1c56d12d43014 [(4,.dc 0x6d90a3b4dc338a6278841e864),(29,.s 0 0x100022200d02204 0x1400020224c0200 0x4002002a0db004 [(59,.c 0 0x840000208191004 0x40020200182004 0x20028053200)])]),(2,.ds 0x3b416 [(12,.c 2 0x200020c6000 0x400042020601200 0x4002abc6204)]),(29,.ds 0xed [(33,.s 0 0xd00020022e00210 0x220786200 0x50002020819f010 [(18,.dc 0xad2507a)])])]),(50,.s 2 0x900022000400410 0x1000420cf000 0x9000422066c6610 [(23,.s 2 0x500042000001a10 0x4100240804404 0x504022200047c14 [(26,.c 0 0x440020040801c14 0x4020004004414 0x544000004007a00)]),(11,.s 2 0x20000006204 0x800140246200000 0x500162204606814 [(18,.c 2 0x60000046200 0x44102200200000 0x44020040246814)]),(2,.ds 0x17 [(18,.c 2 0x60000046200 0x900102040009000 0x900022000246404),(25,.c 2 0x40006200200 0x100102040009400 0x100062004206604)])]),(29,.ds 0xed [(26,.s 1 0x80000000698e004 0x500020004408210 0x540020020787814 [(16,.c 0 0xd00020002d84414 0x40020004214404 0x540000024390210),(10,.ds 0x57 [(58,.c 0 0x22b89404 0x400020020a00404 0x400020006182200)])]),(33,.ds 0x10e [(12,.s 0 0x840000022e41200 0x220786200 0x5400202001c7010 [(10,.ds 0x55 [(58,.dc 0x1d2338bf2bca6278941b862)])]),(54,.dc 0x1b6530cf2d0a727c951e854),(10,.s 0 0x400000222b80200 0x20025a200 0x5000200204da410 [(59,.dc 0x7690f3b0a727c962186e)])]),(54,.ds 0x6dd4d3bcb42889f1544c09415 [(59,.dc 0x1b659d4c3b4a72545413414),(13,.c 0 0x401200229c0414 0x22000401c14 0x400020224c3a00)]),(10,.s 1 0xc00022002582010 0x20000059210 0x22bdb404 [(56,.c 0 0x100120000219404 0x2b90004 0x1000200229c0600),(44,.dc 0x598ca)]),(2,.ds 0x17 [(18,.dc 0xae2547a)])]),(54,.s 0 0x800020046c42614 0x1422041c2200 0x40162200191c14 [(56,.c 0 0x140120240019c04 0x40000202990804 0x1000200069c0600),(15,.c 0 0x40120042188414 0x62204000414 0x400422065c0200)]),(10,.ds 0x54 [(58,.dc 0x7494c33cbf29c9f2586e18814),(19,.dc 0x1c75312a27c14),(2,.ds 0x17 [(18,.dc 0x71d575312f2b8a72547a1b414)])]),(2,.ds 0x17 [(18,.c 2 0x60000046200 0x400102000119800 0x20040a5f804)])]
private def c11_2 : Cert := .s 0 0x860146246150022 0x42005020050064 0x502163224500016 [(23,.ds 0x1622e806 [(14,.ds 0x7192c4990c350951d42707804 [(53,.c 1 0x20120060804010 0x102063000000012 0x120043024054003)]),(3,.s 0 0x42143060840008 0x540020020040018 0x502063204010031 [(38,.dc 0x4d0ee)]),(53,.ds 0x6ddaf639374b1263b8d40bc04 [(1,.s 1 0x500122004800012 0x22003064000002 0x560024060050030 [(42,.dc 0x75daa63956531323c8bb0900f)]),(18,.c 1 0x460126020000030 0x102061000800010 0x162041060050021)])]),(14,.ds 0xf41c804 [(59,.c 2 0x2021020000004 0x14020430400a 0x214106425000f),(3,.c 1 0x20062544018 0x2120204210010 0x100143264650009),(21,.ds 0xac [(18,.c 0 0x120063200144003 0x120040250041 0x102143060310016)])]),(3,.s 3 0x5042450009 0x2147220300008 0x2060062640011 [(5,.s 1 0x802060062600000 0x123204100008 0x2142224350020 [(56,.c 0 0x102000062140008 0x100264250008 0x102120204210020)]),(26,.c 1 0x440024022100008 0x902021040400010 0xd40000064610019),(54,.dc 0x1b76301f)]),(21,.ds 0xaf [(36,.ds 0x4990f35004 [(44,.dc 0x18d59d4c21c15)]),(0,.ds 0x4 [(38,.ds 0x132 [(59,.dc 0x6394c4d50f3b8d72b8a521c15)])])]),(0,.ds 0x4 [(38,.c 0 0x920024002450001 0x100060204500041 0x2044224150014),(54,.s 0 0x960020002450001 0x100162204500041 0x42142224150014 [(36,.c 0 0x820120202500011 0x860000006050041 0x42021004450014)])])]
private def c11_3 : Cert := .s 0 0xd02021060c08014 0x4062005022004064 0x4560166206504032 [(8,.s 0 0x444126200544021 0x546005000106020 0x102021060642101 [(42,.s 1 0x20040449101 0x644004000904120 0x446064000744021 [(16,.c 0 0x2040040f50001 0x400020040450021 0x442064000204120),(13,.dc 0x2c86e)]),(57,.s 1 0x600106204100101 0x2000060601100 0x200020264645021 [(54,.c 1 0x40122220100100 0x202020004000000 0x240000064441101)]),(15,.ds 0x4bc7a [(26,.c 1 0x444004024108020 0x2001044208100 0x144020060600121)]),(26,.s 1 0x500024000106101 0x2001060e00100 0x140020064e13021 [(50,.dc 0x1951d462)]),(16,.ds 0x4bcba28884 [(14,.c 0 0x102103240f10001 0x20040650001 0x102023020044100)]),(23,.ds 0x12f2e86e [(12,.s 1 0x100260841100 0x446005000004120 0x544024060047021 [(37,.dc 0x4b8f23bc95)])]),(12,.c 0 0x502127000443001 0x44020200544021 0x146001260306120)]),(57,.s 0 0x6200240420040b4 0x4020200206000b0 0x202142264700006 [(54,.s 1 0x200020042400094 0x2162204100012 0x26014222410108e [(0,.ds 0x25806 [(2,.c 1 0x2122020001004 0x240060004100000 0x42040026540005)]),(18,.dc 0x6a895)]),(3,.ds 0x2889607406 [(33,.c 0 0x6000240021040b1 0x202000200200081 0x402020260640038)]),(0,.ds 0x2d09605c06 [(12,.c 1 0x402126020201014 0x200060204104010 0x2040226744005)]),(18,.ds 0x25817 [(12,.c 0 0x4001662001050b2 0x200040240144002 0x2020200602400b4)]),(12,.s 0 0x4021260206010b0 0x2000200400000b4 0x202040264704006 [(25,.s 1 0x126044001096 0x202042204200002 0x20602222040b4 [(58,.dc 0x748f5)])])]),(7,.s 2 0x40022041100c2 0x840040062e01048 0x4406222434700a [(15,.s 0 0x20024062448080 0x44000224108082 0x146063204540002 [(3,.s 2 0x102063000000080 0x4206108000 0x102043264608008 [(18,.dc 0x63d3542cef2bca62547b)]),(21,.c 2 0x20060048080 0x102047002100000 0x106043264248002)]),(62,.s 0 0x4002020494608a 0x270000030c0 0x4200702464500a [(30,.c 0 0x4200320494400a 0x4000004464504a 0x2023040603080)]),(53,.s 0 0x20024060a46080 0x44000024b000c2 0x146063004146002 [(22,.c 0 0x66045064104002 0x44020004504042 0x2061020412080),(16,.c 2 0x20060a000c0 0x60004004054040 0x140043064b50002)]),(36,.c 1 0x800020046c4004a 0x46021200104000 0x440002043550ca),(38,.c 2 0x600202010c8 0x804004002c50040 0x404422435300a)]),(13,.s 0 0xc02020042c02034 0x2142204102046 0x46016222430103a [(38,.s 0 0x2000422630300b 0x2000204002057 0x2202002064101c [(59,.s 1 0x802004020201004 0x80004020410000a 0x2060224342007 [(50,.c 0 0x800060004043009 0x4024000042001 0x604420420100c)]),(23,.c 1 0x24024020001014 0x202000004200a 0x404022484201f),(50,.c 0 0x20064006641009 0x2020200442041 0x604020420301c),(42,.c 0 0x2006400064100b 0x20002542041 0x204000230201e)]),(50,.s 0 0x822020242042025 0x214020420304c 0x404162004641039 [(23,.c 1 0x42012204000301c 0x46020000040030 0x6404024484202d),(54,.c 0 0x820162046043009 0x2020000442051 0x4614220440101c)]),(0,.s 0 0xc00162204d42001 0x60020000243049 0x62140224b0101c [(25,.dc 0x759574b90f35cca1981e)]),(18,.ds 0x95 [(53,.s 0 0x400120000942032 0x20000060242042 0x422062060200030 [(54,.dc 0x1b75512c3c8ed290961b825)]),(21,.ds 0x12a3d4af [(20,.c 0 0x40214222030300c 0x802000240002054 0x800060060241078)])])]),(16,c11_2),(50,.s 0 0xd02020240e08014 0x544024000444070 0x4614620424502c [(53,.s 0 0x544124000c4c030 0x520020040600051 0x66047040244021 [(26,.c 1 0x46400400400c060 0x102021004008050 0x544024040e04031)]),(25,.ds 0xca [(36,.s 0 0x44101246209001 0x2001002000055 0x446020204204034 [(3,.c 1 0x44120244208010 0x402021000004018 0x444000206204029)]),(15,.s 0 0x102026042000031 0x160204008021 0x146142204208014 [(58,.c 1 0x2004220000c 0x406020000000000 0x40404020420800d),(3,.c 1 0x44120244208010 0x102066000000018 0x146042206200021)]),(0,.c 3 0x40206200049 0x44410600000504c 0x44060204204015)]),(36,.ds 0x494d7 [(44,.c 1 0x84410000080c054 0x802001000601058 0x4402000064502d),(0,.ds 0x5 [(3,.c 1 0xc44020000c04010 0x2021200200018 0x44600020424c001)])]),(0,.ds 0x4 [(58,.dc 0x75c94),(4,.dc 0x10a2b426)])]),(3,.s 1 0xc40026002444030 0x2161204808010 0x40144266a4c028 [(56,.c 1 0x100264b08008 0x4200400604c020 0x140024062244029),(20,.ds 0xa6 [(0,.c 1 0xc4010602014c008 0x802021000408010 0x40060224644019),(18,.c 1 0x402166200300010 0x800021060008018 0x84204026024c020)]),(0,.ds 0x7 [(44,.dc 0x594ee)])]),(0,.s 0 0x16420694c041 0xd00022000440011 0xd02143224c08054 [(53,.ds 0x749c56ddaf5552d3bcb42bc33 [(4,.c 1 0x12002094c010 0x62025000000010 0x6004402424c001)]),(54,.s 1 0x840100222948040 0x902021000408050 0x140062026441011 [(2,.s 0 0x102063002d40001 0x120004449041 0x142143024009004 [(59,.dc 0x1da3b8a5)])]),(21,.ds 0xad [(36,.s 0 0x400021002144011 0x101006049041 0x402120204209014 [(59,.dc 0x768a71d864)]),(12,.ds 0x67 [(59,.dc 0x1da59d3729876)])]),(12,.ds 0x67 [(59,.dc 0x1da59d3729876)])]),(12,.s 0 0xd00162246d00012 0x540024000441070 0x42147224141026 [(14,.ds 0x1c72dc941d027 [(21,.ds 0xad [(36,.c 1 0x800000042145040 0x802101204200042 0x120244241016)])]),(21,.ds 0xad [(36,.dc 0x49c2c)])]),(18,.ds 0x7c497 [(53,.s 0 0x102163000848020 0x20020060240060 0x562047060304002 [(4,.c 1 0x40160000b00012 0x22025040000010 0x6004406024c002)]),(21,.ds 0xac [(36,.c 0 0x12104014c022 0xc00001000100052 0xc02020200244034)])]),(21,.ds 0xac [(36,.c 1 0x80010020610c042 0xc02021000008070 0x420120244200036)])]
private def c11_4 : Cert := .s 1 0x4410260024c5030 0x20016020c100012 0x611442663c412e [(7,.s 3 0x4102402a0c4088 0x8044248620c08 0x410422262e4c02 [(53,.s 2 0x8062004100082 0x600040400c4000 0x480420247e4c02 [(27,.ds 0x1ad3bcdd2cc8b [(11,.c 3 0x208020008440082 0x240040028304000 0x48042020640802)])]),(20,.c 3 0x200060208220c80 0x200004068545008 0x42264661c08),(12,.c 2 0x410200220c4080 0x8046244001000 0x4904222e6c4402)]),(47,.s 2 0x40024002184020 0x8042200621003 0x48044262384137 [(53,.s 2 0x8022000400003 0x20040060220800 0x480460207a4823 [(4,.c 2 0x20020020810 0x60004040184000 0x480400203a4813)]),(3,.c 3 0x44040620809 0x48006222184028 0x40020062684831),(11,.ds 0x5d [(8,.dc 0x55533434f73b8b728c460b405)])]),(17,.ds 0x8a [(58,.ds 0x1d629807 [(25,.c 1 0x20062020004 0x600020008000008 0x40004022422000f),(48,.c 3 0x200040208220003 0x60000006810000c 0x6026020000f),(18,.c 1 0x42002006030010c 0x200060208020000 0x2004026026010f)]),(0,.ds 0x6d406 [(38,.ds 0x135 [(21,.c 1 0x2002402230011c 0x200060204020010 0x210402242e010d),(29,.c 1 0x202005a0014 0x21024022000118 0x2210002261c0105)])])]),(51,.ds 0x67c55 [(44,.dc 0x19a19c5f),(11,.s 1 0x2800222020090c 0x24000400a044820 0x46002402264413c [(26,.c 1 0x400020022400830 0x208020004200000 0x46800402420493c),(42,.s 1 0x42002400020411c 0x208020008440010 0x6804000064092c [(25,.c 1 0x8044002004800 0x600020008000830 0x44806000020003c)])])]),(0,.ds 0x15407 [(44,.dc 0x1622dca219c5f),(11,.s 0 0x20004620e104801 0x6004222020090d 0x66002002c60011c [(18,.c 1 0x46000402030411c 0x200042208000910 0x6006222024080d)]),(20,.ds 0xa2 [(22,.c 1 0x2100402000550c 0x24104020c100100 0x4006022450440d),(12,.c 1 0x400026020201514 0x240060208104010 0x41040224344505)])]),(10,.ds 0x55 [(30,.ds 0x4bcf2 [(58,.dc 0xf6)])]),(11,.s 1 0x162246500012 0x22002002800411c 0x46014622410492e [(18,.c 1 0x440126000144012 0x200060208000830 0x6004026024492e),(21,.dc 0xf72bc72)])]
private def c11_5 : Cert := .s 3 0x1000064000029820 0x1800004042586024 0x400001af946 [(3,.s 1 0x100002004043c811 0x4824000180030 0x44840040710809 [(59,.s 1 0x800820000026000 0x800004040210809 0x40860040392821 [(50,.ds 0x6dd9717405 [(30,.c 1 0x800060040220800 0x44020000084020 0x44840000226808)])]),(25,.c 1 0x100482000023c010 0x40064000000838 0x44840042212821),(13,.ds 0x6f [(50,.c 3 0x1000024040082021 0x1040044000620028 0x40040040282819)])]),(4,.s 0 0x10400040421bd810 0x820040013810 0x40864002382003 [(50,.c 1 0x100482000002c010 0x40064000281810 0x64840042203801),(53,.c 3 0x44040290801 0x10008040001ae002 0x820040312813)]),(16,.s 1 0x860040042184142 0x1000024000400163 0x40860000794001 [(2,.dc 0x5fd55531362c8870cc1603405)]),(53,.s 2 0x4820000100042 0x1000000040628841 0x44840040784823 [(38,.c 0 0x20064000428801 0x20000582041 0x48400003aa802),(13,.ds 0x6e [(50,.c 0 0x10600400402a0821 0x24000040600041 0x44860000482820)])]),(54,.s 0 0x804820042402003 0x40020000182045 0x448400001a9806 [(8,.dc 0x55cf52d0a62287a1b46217c45)]),(0,.s 2 0x60000026044 0x1800004002188040 0x24002787805 [(8,.s 1 0x1000820000026100 0x4004000680100 0x486000060b801 [(20,.dc 0x1e32888f)])]),(21,.ds 0xae [(15,.c 0 0x4840000388022 0x4804042200102 0x64042180124)])]
private def c11_6 : Cert := .ds 0x5f1244286c [(23,.s 1 0x20020260024114 0x40024000811830 0x6080506001392e [(37,.s 0 0x82004080202b 0x60020020004125 0x6080202003790e [(50,.c 2 0x2002000000610c 0x40002000021820 0x6000004080692d),(51,.c 0 0x2880202080610c 0x2002000000610c 0x40820020811820)]),(42,.s 3 0x40000831821 0x6800404080410c 0x6002400001593d [(1,.c 0 0x60044040805022 0x40860000006002 0x20824000033834),(13,.s 2 0x6004400002010c 0x40801830 0x6002400000393d [(51,.c 0 0x6082400080210c 0x6804400000010c 0x8860000003830)])]),(56,.s 3 0x108000000830003 0x6000406080510c 0x14802002000410f [(5,.s 3 0x820020001028 0x240830824 0x80022003190e [(53,.c 2 0x20020020000020 0x40830800 0x128000020030822),(50,.c 0 0x82004080010c 0x10000000002190c 0x104820200021820)]),(11,.c 2 0x6002002000410c 0x4240800800 0x16800406000490f),(33,.s 1 0x108020240021001 0x4002400080410a 0x14480404001510b [(29,.c 0 0x8800220831001 0x100020000011001 0x14082402080410a)])]),(51,.dc 0x66876),(50,.ds 0x1971b865 [(0,.c 2 0x6002400000410c 0x200821810 0x6000500002791d),(11,.c 0 0x2082504080210c 0x6400520000410c 0x44820200006830)]),(0,.c 0 0x821220803009 0x4060024000006101 0x406080502003591c)]),(37,.s 0 0x100c82200012e002 0x2082006020214c 0x2c00206031192f [(25,.s 0 0x882200022200e 0x2004001b845 0x4080006221d82b [(60,.c 1 0x4020062200004 0x100082000000200a 0x480202021380f),(50,.ds 0x196 [(3,.c 3 0x20042002021 0x4000000022c028 0x40002042202809)])]),(54,.ds 0x6d5ad3b4871885f1141d05407 [(19,.ds 0x9f [(16,.c 1 0x6800006000014e 0x820000080042 0x6082202001010d)])]),(19,.ds 0x9d [(16,.ds 0x86 [(1,.c 1 0x20822000004002 0x1000002020080022 0x1000820060210004),(51,.dc 0x66875)]),(12,.s 1 0x4002020005146 0x8000040280163 0xc820060206005 [(60,.dc 0x78d975fd4c3d4ae2744603c05)])])]),(51,.ds 0x6681c [(15,.ds 0x498cf27c7c07816 [(42,.c 1 0x8060002400010 0x824000088030 0x6884000020810c),(21,.c 3 0x402000400228012c 0x805220088020 0x2082102020001c)]),(14,.ds 0x2bc7619017 [(59,.c 1 0x808041220080800 0x800800000211008 0x861020295804),(42,.ds 0x1572c8ac27c15 [(16,.ds 0x84 [(3,.dc 0x5fd5453cb527885)])]),(19,.c 0 0x12800122008410c 0x2002002040415c 0x100821000691010)]),(2,.s 0 0x848004002611824 0x8041020280044 0x40865020093820 [(56,.c 0 0x40824000211804 0x148000000210844 0x108820022080020)]),(42,.s 0 0x8820000412830 0x820820002002140 0x860040002211938 [(19,.c 3 0x824000092020 0x48044000681028 0x40840000213158),(38,.c 0 0x820824002402108 0x28044000200148 0x8860000213810)]),(21,.s 1 0x908020200002150 0x800005000091970 0x100820020213828 [(53,.c 0 0x20824000210030 0x20020080870 0x108801020292800),(25,.c 0 0x108820220203008 0x805022201048 0x100025002012830)]),(19,.s 1 0x868000020401158 0x800005200090170 0x60820220013028 [(56,.c 0 0x28820220000108 0x120000020080148 0x140824000091020)])]),(42,c11_5),(50,.s 1 0x190000004042d951 0x844004200280174 0x144820240603805 [(53,.s 0 0x112002004042e011 0x140024000480870 0x64804040282821 [(36,.c 3 0x21040680801 0x10600010000ac020 0x60000040600871)]),(25,.s 3 0x1100005002002028 0x100000424022d821 0x100021040203819 [(6,.c 0 0x100820040027801 0x100005042001841 0x44825202202004),(54,.c 2 0x4002000000000c 0x100000240029810 0x14000104200381d),(2,.ds 0x16 [(56,.dc 0x71cae)])]),(3,.s 1 0x10400242000ac830 0x900021040400019 0x944804040680821 [(13,.c 3 0x24040680821 0x10008042000a2028 0x800800040602819)]),(36,.ds 0x123 [(5,.c 1 0x804800040601100 0x800021000080120 0x4820200228824)])]),(3,.s 0 0x10408052221ac028 0x900801060400018 0x940024042586031 [(16,.s 0 0x1100821220404018 0x40805022180028 0x140024042790031 [(59,.dc 0x7690d3c876)]),(11,.s 1 0x900020042402811 0x1040004200104830 0x140821220106029 [(21,.dc 0x7157e530ee2b86f1742b07805)]),(21,.c 1 0x100082022022c018 0x25002182030 0x4900801062382009)]),(2,.ds 0x2d815 [(56,.s 0 0x1100024020224805 0x400000223a0864 0x140820002199021 [(1,.ds 0x1373d08a1e80d [(12,.c 0 0x804042281022 0x100820000200002 0x1140020022084024),(16,.dc 0x1323bc84)]),(30,.dc 0x3d08a)]),(19,.s 1 0x80082000042b040 0x184000502008c060 0x1040820060216024 [(0,.dc 0x1e56d4ed2bc871d407),(1,.c 1 0x800821040402002 0x40024000291020 0x104080102023f006)]),(0,.c 0 0x180082000061b801 0x40004002715841 0x40825022126004),(21,.s 0 0x24042237804 0x180002002000e044 0x1800801020339842 [(5,.dc 0x768cf1e82f)])]),(19,.s 3 0x824000291020 0x11000052000ae023 0x900801000213153 [(22,.c 1 0x106000022002c162 0x825000082142 0x60820060413021),(30,.ds 0xf7 [(1,.s 1 0x182002024002c010 0x100021000082032 0x110080120023f002 [(54,.c 0 0x860801240082002 0x80100003b002 0x1400202000b9010)]),(36,.c 1 0x180082000002c150 0x860001200080170 0x60820240211020)]),(29,.ds 0xee [(16,.ds 0x87 [(1,.dc 0x1e7765c16ddab534ef2080e),(56,.c 0 0x1000824200014021 0x100000200090061 0x160820020280100)])])]),(0,.ds 0x5 [(4,.c 1 0x6002002202d010 0x1000825000102010 0x60801222316801),(21,.ds 0xaf [(38,.c 0 0x10082400211b001 0x100020200222841 0x820800220239900)])]),(21,.ds 0xae [(59,.c 0 0x805240333802 0x800801020102002 0x800020220234820),(25,.ds 0xcf1985e [(16,.dc 0x7993243cf2328af1d82e)])])]
private def c11_7 : Cert := .s 2 0x400200398c0 0x80c002246d00042 0xc06222416f802 [(60,.s 3 0x20048611888 0x100000120a182008 0x3046793802 [(42,.s 2 0x20000411880 0x210000420c2000 0x10400006d3c0a [(20,.s 2 0x20008102080 0x1000000040441008 0x40048743c08 [(16,.dc 0x21c1d)]),(50,.ds 0x658de33c63 [(11,.dc 0xcb1741f)]),(27,.ds 0xde [(11,.dc 0x5d0780e)])]),(56,.s 2 0x1000020204000080 0x42311800 0x110000024c211c0a [(19,.c 1 0x12002004800140a 0x1004020204210000 0x10400022c29048a),(18,.ds 0x10b3b896 [(50,.dc 0x1ab)]),(50,.c 2 0x100020000000c80 0x1021000242000000 0x12100004e201c08),(29,.ds 0xef [(16,.c 2 0x21000022010080 0x100020200100400 0x12102002e20040a)])]),(50,.ds 0x61c97 [(53,.c 0 0x1020020044042080 0x23000082880 0x100400300c6c0c00),(10,.c 2 0x10210020c2080 0x4002244001000 0x50032066c2408)]),(18,.s 0 0x1000003200311c82 0x20000060211888 0x2002306014240a [(27,.ds 0xdf [(29,.c 2 0x20000211880 0x1000002220140000 0x100000002825380a)])]),(29,.ds 0xee [(16,.s 3 0x21000022090080 0x220878040a 0x2102002a60040a [(26,.dc 0x14f354cb2b8560780d)]),(10,.ds 0x56 [(12,.c 0 0x1001002206182002 0x22204500402 0x1020022683480)])]),(10,.s 2 0x21002182080 0x1000002204011000 0x300679340a [(30,.ds 0x4b5273d8cf2b8a727c861bc66 [(26,.c 1 0x2002004260040a 0x1000020004011000 0x100479348a)])])]),(56,.s 2 0x200000398c0 0x20cb0004a 0x4100400e2fd80a [(50,.s 2 0x100020000020cc0 0x44004042844040 0x14400400c265c08 [(15,.c 2 0x10240420c0080 0x44000204008000 0x6500424e2c0408),(19,.c 0 0x120024048025408 0x6400424c201048 0x144020204280480),(33,.dc 0x19161d0b3d4cf)]),(53,.ds 0x6ad333cced [(23,.c 3 0x28830c80 0x6000404c844002 0x40020024064c02),(20,.c 2 0x200040580c0 0x100004048104040 0x10000006c278c00),(10,.dc 0x35857)]),(10,.ds 0x35857 [(30,.c 0 0x41000246bc000a 0x14002000420044a 0x1010200420d9480),(29,.ds 0xed [(38,.s 2 0x10240020800c0 0x204959040 0x10040262d9408 [(1,.c 1 0x100020204808402 0x10040260c0002 0x1010200222d1480)])])]),(30,.ds 0xf6 [(17,.c 0 0x4100024626000a 0x14002000420004a 0x1010200429c0080)]),(29,.ds 0xed [(38,.ds 0x133 [(23,.dc 0x619353b88f21c670740d),(33,.ds 0x10e [(12,.dc 0x29863)])])])]),(38,.ds 0x765332bca3 [(23,.s 2 0x20200030880 0x2000400404300a 0x40224872c0a [(48,.s 1 0x1040020821400 0xd00420000000a 0xc060220802482 [(16,.c 2 0x40020810480 0x8020200000000 0x6402080040a)]),(62,.c 0 0x802020406240a 0x400404380a 0x24020801c80)]),(19,.s 0 0x2002420403b080 0x200006024ca 0x402246b840a [(50,.s 2 0x600040290c0 0x20004000600448 0x402046ab408 [(59,.c 1 0x800040000221408 0x804004204080000 0x4060204202488)]),(59,.c 3 0x44020290488 0x80042040a3002 0x806022420240a),(51,.s 1 0x8040204608440 0x20004024089048 0x20060220203488 [(16,.dc 0x6b9575310f3b8d72b4850dc1e)])]),(22,.ds 0x2d455 [(3,.s 1 0xc020204500000 0x64020020c08 0xc04022413ac80 [(48,.c 2 0x2020001a080 0xc004000520000 0x404422011a408)]),(13,.c 0 0x402d004204521002 0xc040224100c42 0x4021064020002c80)]),(3,.ds 0x5554a438ed2b4972186f1541d [(50,.c 2 0x60200220c80 0x801004002008000 0x1044206262c08)]),(10,.ds 0x55 [(18,.c 2 0x600202004c0 0x4004000059040 0xc044220352402),(13,.c 0 0x825004022101402 0xc040204300442 0x809060226202080)])]),(36,.s 3 0x21000631888 0xc00124690000a 0x80c000204739842 [(19,.ds 0x19b27077 [(3,.ds 0x1913788f1581e [(16,.c 1 0x808020040404400 0x84000020c210008 0x40021204294480)]),(10,.dc 0xd62cc57),(27,.dc 0x3788b)]),(18,.s 2 0x21000020cc0 0x248919040 0x4000104807dc0a [(50,.dc 0x654af1ec1f),(51,.s 2 0x40020000211880 0x20800c448 0x48001008251c48 [(23,.c 1 0x28020200004408 0x40020008850000 0x60001000055c88)]),(21,.dc 0x1252b873)]),(10,.ds 0x56 [(12,.c 0 0x484d000246f00002 0xc020204100442 0x4041021000201480),(16,.c 2 0x80202041000c0 0x40000042e10040 0x4800120431040a)]),(14,.ds 0x77 [(51,.ds 0x77dab6658542cdf354bf1cc37 [(25,.c 0 0x802020c004048 0x100e000048 0x21002215880),(62,.c 0 0x2000cc04048 0x800020c200048 0x8021200205880)]),(27,.c 1 0x804020202d04002 0x21021008000048 0x25001200315882)]),(27,.ds 0xde [(11,.c 1 0x860020202e00000 0xc02000810004a 0x6c001200300882),(17,.c 2 0x2000a9000c0 0x44000200620040 0x4400120ab0000a)])]),(19,.s 2 0x200082004ca 0x220443b040 0x4004022c29e40a [(50,.ds 0x196 [(3,.c 2 0x20000086080 0x800042244028000 0x4220c6a6408),(30,.c 2 0x200400820c0 0x4004020422d040 0x44042044683400)]),(51,.ds 0x19b [(12,.c 0 0x48042224281080 0x200200860c0 0x84006000c607400)]),(30,.ds 0x434f7 [(26,.c 0 0x82000004463940a 0x4000000068444a 0x400200040bf080)])]),(3,.ds 0xae1581e [(15,.c 2 0x1020062040080 0x8042204108000 0x104006e648408),(17,.s 2 0x62204020080 0x80000000a902000 0x4226e722008 [(18,.c 0 0x840042268a20008 0x40060020242008 0x804020048942080),(50,.dc 0x61cdd)]),(11,.c 2 0x40060020200880 0x80800224ad00000 0x84004006ee46808),(27,.s 0 0x484400002ae54008 0x48042220144008 0x400c062208312080 [(48,.c 1 0x49042220104008 0x5000008e10000 0x44060020616088)])]),(27,.ds 0x1f565557528dd2b485 [(14,.ds 0x25876 [(11,.c 2 0x600202008c0 0x800220ad00040 0x404002ae44802),(12,.dc 0x1f165865)]),(13,.s 2 0x80002000ac000c0 0x42220321840 0x80804002ae63802 [(50,.c 2 0x10200000420c0 0x82000000ae01040 0x21042208263800)]),(18,.ds 0x96 [(11,.c 1 0x864020000040002 0x8062208900040 0x4c042220340882)])]),(10,.ds 0x19555d4a3b4b52b49621855 [(13,.c 2 0x400600202010c0 0x4002242d00440 0x4c042224343402)]),(21,.c 2 0x600202218c0 0x4215e040 0xc04226427b802)]
private def c11_8 : Cert := .s 0 0x508122200419810 0x5410240004c4070 0x486110400a0ddd20 [(42,.s 0 0xc41024002ccc030 0x42002000840055c 0x6904400a2c452c [(11,.s 0 0x848040002e42800 0x6004400820094c 0x42802400804213c [(14,.dc 0x951d426)]),(12,.ds 0x758ca2c8941d06c19827 [(48,.c 1 0x400060000601410 0x41024008804070 0x49044000206424),(19,.c 0 0xc00020008407554 0x8060000206004 0x848044008280570)]),(16,.ds 0x32886 [(48,.s 0 0x804000821044c 0x41004008214024 0x441064000404478 [(23,.c 1 0x9040000004408 0x401020008800030 0x44006400001443c)]),(14,.ds 0x67956534dc2d4ae254841dc14 [(19,.c 1 0x8060000484010 0x820020008000158 0x820040000294104)]),(19,.s 0 0x448024000410034 0x460004008210568 0x2006000828051c [(59,.c 1 0x8060000000408 0x800024008080020 0x84004000821040c)])]),(13,.ds 0x6f [(10,.ds 0x54 [(58,.c 0 0x28040002a0050c 0x42002000020054c 0x4090600000c2000)])])]),(26,.s 0 0xd08020004c0a010 0x800002420254c 0x456002402260453c [(11,.s 0 0x86000402280492c 0x540024000400870 0x52802002440611c [(36,.c 0 0x868000006e0410c 0x6000100000494c 0x408021004200830),(21,.c 0 0x92002400200610c 0x800400420414c 0x508020024202830)]),(12,.s 0 0x408005004a03004 0x40000026a84060 0x148021022486434 [(59,.c 1 0x808020000006000 0x840004004281020 0x40021024207404),(8,.s 0 0x500021020403500 0x40005020084520 0x148024004286020 [(23,.c 1 0x508025000003000 0x40020004800020 0x148001024006520)])]),(16,.ds 0x1af328ac21477 [(36,.ds 0x1b4675252c8840b815 [(19,.c 1 0x848000004610150 0xc00020000084170 0x46002100421440c)]),(19,.c 1 0xd08020000400150 0x840004004290170 0x56002002461440c)]),(36,.dc 0x7c5ac67d2435c9d1504407014),(19,.dc 0x1f16bc9d)]),(23,.s 1 0x2802120000211c 0x400126008811810 0x46110702005792c [(56,.c 2 0x40024000011820 0x1100220844000 0x61004028055d2c),(10,.ds 0x56 [(13,.c 1 0x441126000041030 0x8020200802010 0x6900022004252c)])]),(36,.ds 0x1f1494cf07415 [(59,.s 0 0x808021000044404 0x8101008241008 0x40120208215c2c [(19,.c 1 0x848000200011020 0x800101008280008 0x4012000821542c)]),(27,.ds 0xde [(11,.dc 0x1ae2b85d1181e),(21,.ds 0xae [(15,.c 0 0x2100120a2c810c 0x2800000820010c 0x4090210020c0030)])]),(21,.ds 0xae [(15,.c 0 0x211012022c850c 0x2800000020050c 0x4090210020c0030)])]),(3,.s 1 0xc00122200418810 0x4102402a0c4038 0x1491002220de820 [(10,.s 2 0x12000001a000 0x490062020c0020 0x411040226da428 [(4,.c 0 0x490040222c0408 0x10022021a408 0x411242020da010),(62,.c 0 0x810222060a408 0x400020020600408 0x4401240000ca020)]),(21,.ds 0xae [(15,.c 0 0x910620a2c0028 0x100028208008 0x5010240220c8030)])]),(13,.s 0 0x4c2810620a003104 0x49000220082864 0x486102002a480d30 [(18,.s 0 0x400126020043830 0x4820020008042540 0x4c28000228200d34 [(54,.c 0 0x4820122208000514 0x40020020001c54 0x4868000028043900)]),(21,.s 2 0x4020020008200540 0x400106020081870 0x4428000228282d34 [(25,.c 0 0x40010602a203c04 0x8000220200c44 0x802020a002030)])]),(2,.s 0 0x408106000219804 0x490000222c4064 0x1410200224ddc20 [(59,.c 0 0x848004020080c04 0x40104008291804 0x800120028255420),(27,.c 0 0x508022008600004 0x8219844 0x5410200220dd820)]),(21,.ds 0xae [(15,.c 0 0x528022220200510 0x500120008008010 0x2110402a2c8520),(29,.ds 0xef [(38,.dc 0x1f177daf615352749515047)])]),(29,.ds 0xef [(38,.c 0 0x928020220400510 0x100020000419c50 0x8210040220d9900)])]
private def c11_9 : Cert := .ds 0x1623c8ba1d804 [(17,.ds 0x1d565d2625c8c [(2,.s 0 0x444124040802006 0x1020004042025 0x445045024060023 [(37,.c 0 0x4002048820003 0x41000060840021 0x45020028042026),(56,.c 0 0x10412000c020003 0x141024000040021 0x4510406c840026),(27,.s 0 0x444000028820024 0x41008800006 0x444061020042023 [(48,.c 1 0x1020000022004 0x445000028800020 0x444061020002027)])]),(1,.s 0 0x500121040842012 0x43204062002 0x561066204020030 [(27,.c 3 0x4000041008842002 0x61002228820020 0x61021020042032),(29,.ds 0xed [(38,.c 0 0x4021004204840002 0x100020004042002 0x4121024020022010)])]),(3,.s 1 0x444120060800030 0x100025008002019 0x544043224022021 [(48,.dc 0x615574bd0a3d48f1b405),(18,.dc 0x55d2f428f52548f1b405)]),(27,.s 3 0x4021041008802100 0x44002228860020 0x65021020042130 [(0,.ds 0x6 [(8,.c 0 0x444020220842001 0x100063000062001 0x544043028020100)])]),(0,.ds 0x1b405 [(58,.dc 0x75c95),(4,.c 1 0x160220820010 0x44025004040010 0x65040024062001)]),(13,.c 0 0x404142264820030 0x4465004020000130 0x4061066204062100)]),(36,.s 0 0x101240811d0b 0x4100100404450a 0x441020044055831 [(53,.ds 0x1ac65c0f [(27,.c 1 0x464000000014830 0x20008800810 0x444021000050023)]),(2,.c 0 0x510104c840003 0x441001000051821 0x44402000c015c26),(27,.s 1 0x440020200015830 0x1020008840011 0x44100100005192b [(50,.c 1 0x45000200844120 0x401020008000118 0x444021000045831)]),(50,.ds 0x197 [(48,.c 0 0x1121040800031 0x5001200004401 0x444020200005438)])]),(2,.s 0 0x104120060806405 0x4042024004406 0x540066004013823 [(27,.ds 0x1c73b4dc258841d807 [(48,.ds 0x1d2719854a8ef2fc7518806 [(1,.c 1 0x500062000001002 0x41020028804020 0x141040020016026)])]),(48,.ds 0x1b4615343b4841d457 [(58,.s 0 0x60060801404 0x404020000010404 0x405040020812001 [(1,.dc 0x61954534f62e8670540c)]),(12,.ds 0x1b559d353b0bc18854 [(50,.c 0 0x45104040802021 0x101042040003001 0x144066000005424)])]),(18,.dc 0x71c96)]),(27,.s 0 0x10002020884202b 0x16100002800610a 0x461022020055931 [(42,.s 1 0x20020000043111 0x444000008810130 0x44406000005602b [(48,.dc 0x1b561027),(11,.c 0 0x400060000800831 0x44040000044823 0x46402000804611a)]),(50,.s 0 0x64000208806128 0x520002008003918 0x544022000045831 [(48,.c 0 0x504022200802011 0x141020000006021 0x445002008005038)])]),(3,.s 1 0x444120060804030 0x24004052019 0x444042224056c21 [(56,.c 0 0x144120204850021 0x101024040000801 0x45004064054c28),(48,.c 1 0x162220004418 0x444024000810030 0x445044060016429)]),(13,.ds 0x6e [(29,.s 0 0x120204842413 0x440004004043823 0x8461024020001d30 [(37,.dc 0x7e5b553d2e25c6f1905c0b00e)]),(50,.s 0 0x421142244803101 0x21020040002510 0x44064204840431 [(11,.c 1 0x444126004040010 0x20020040802110 0x64040244042921)]),(18,.c 0 0x60124040842101 0x62200042403 0x460046200001d32)]),(50,.s 0 0x500162204801411 0x121020040000510 0x65044244844121 [(11,.c 0 0x60146240804901 0x4042204040821 0x564024004044130)]),(18,.s 0 0x40146240851821 0x60004020055520 0x520062220004d11 [(1,.ds 0xe [(11,.dc 0x7190a3dc740b40c)])])]
private def c11_10 : Cert := .s 0 0x4401462040ad022 0x46000404828416c 0x12016224c60051e [(59,.s 1 0x800020060024404 0x25200082003 0x14022422740f [(27,.s 1 0x800020200024021 0x840041020281008 0x4006002821302d [(1,.s 3 0x20008092024 0x400402202a5020 0x40040028213006 [(36,.dc 0x1242b82f)]),(50,.c 1 0x804000008221004 0x840041200084028 0x44060208286025)]),(16,.ds 0x870bc0d [(54,.c 0 0x80006104000040b 0x120204010001 0x4014122409040e)]),(5,.c 1 0x800061060021000 0x12000408202a 0x414122422340e),(54,.ds 0x1b5 [(44,.s 0 0x840001020083009 0x4101000082003 0x4412002000140e [(17,.c 1 0x84000002002000c 0x804101000080002 0x4412002000200f)]),(50,.c 2 0x2100000040c 0x800040044021000 0x412040a340d)]),(50,.ds 0x196 [(17,.ds 0x1de65527434f62281f05c06 [(42,.c 1 0x804020000200004 0x64000020008 0x40400402a2005)])])]),(60,.ds 0x789241b004 [(16,.s 0 0x110012020c610410 0x2010006c21010c 0x12006306048051d [(1,.ds 0x1674bcf43b4d70500f [(53,.c 1 0x2010204c210002 0x1000043024080002 0x1100160068610410)])]),(29,.c 1 0x102002022020051c 0x12000c082012 0x12010202c60350f),(50,.s 1 0x100021040483011 0x102002000820051c 0x12410320c28250d [(42,.dc 0x196554de2b89d1bc5605805)]),(12,.c 1 0x20048601514 0x1000162204000012 0x10014320c282507)]),(16,.ds 0x1d2589544c8ec21806 [(36,.ds 0x6d9240b804 [(1,.c 1 0x840010004c610002 0x60001204084022 0x60020248614434),(14,.dc 0x59872)]),(1,.c 0 0x460146224084022 0x100162204400412 0x540020068690434)]),(36,.s 0 0x600012000ad52c 0x4410020c284062 0x42412100c60051e [(0,.ds 0x4 [(14,.c 0 0x121000481011 0x4001204084041 0x2402020c60411c),(54,.s 0 0x210004a9411 0x2000100808014d 0x6402020c40051c [(44,.dc 0x6b59759c4507415)])]),(30,.ds 0xf2 [(17,.c 0 0x444020204620032 0x44001204280042 0x42002104008013c)])]),(13,.ds 0x12a2b86f [(0,.s 0 0x400126204403011 0x2000020c20254d 0x6006002868051c [(17,.s 2 0x20020420050 0x42010600820014c 0x200002286a211d [(42,.c 2 0x2004000822014c 0x24000400050 0x2002000868211d),(26,.c 0 0x4000200204a2011 0x4020004202041 0x46400402428011c)]),(50,.c 0 0x400166200481411 0x44040204280041 0x6402000c60251c)]),(29,.c 1 0x122204423012 0x440024008080078 0x460104224282526),(50,.ds 0x196 [(42,.ds 0x1d555056 [(38,.c 1 0x60000021450 0x4024000680010 0x2404000060254c)])])]),(29,.ds 0xec [(38,.dc 0x1372b806),(0,.ds 0x6 [(44,.c 0 0x100120000489011 0x2a0441 0x16002002062451c)])]),(50,.ds 0x196 [(42,.c 0 0x600004a9431 0x444044000084061 0x46402404860451c),(0,.ds 0x15c05 [(4,.c 0 0x202000a9411 0x410020c280001 0x6412400c204418)])]),(0,.ds 0x6 [(44,.c 0 0x100120000489011 0x2a0441 0x16002000062451c)])]
private def c11_11 : Cert := .ds 0x4281c [(36,.s 0 0x144010024823c828 0x110104a240009 0x441021002450c31 [(59,.s 0 0x800101048220c08 0x4410024c304008 0x44021204164c21 [(16,.c 0 0x840020204144021 0x120048250021 0x4010124c314408)]),(26,.s 0 0x104400100412c428 0x1040210c09 0x444020044714831 [(25,.ds 0x6dd973d8d7338720b406 [(11,.c 1 0x1444000004204810 0x21000000838 0x44020046200021)])]),(50,.ds 0x196 [(11,.c 1 0x1004120208204010 0x440021000000838 0x44410004a640821)]),(20,.ds 0xa6 [(11,.c 0 0x400121200100831 0x1040001000044801 0x1440020048644038),(16,.s 0 0x1101248344009 0x120048600418 0x441021000450431 [(60,.c 1 0x120208300418 0x1001021000000010 0x1001048650409)])])]),(27,.s 0 0x100002020a16e021 0xd00022000440031 0xd4004202a702018 [(16,.s 3 0x800000000a450009 0x1040042228104028 0x1040060020454031 [(48,.c 1 0x1041042220104020 0x501020008000018 0x1540060020614031),(21,.c 1 0x9c00020022044030 0x100062008100018 0x100042222354021)]),(48,.s 0 0x104100022862c028 0x404002008700018 0x545022020106031 [(42,.c 2 0x40008600008 0x140400000012c030 0x404020008702039)]),(11,.ds 0x5f [(59,.dc 0x1da6595453d0c25c771bc5c),(50,.s 0 0x1140040208206808 0x100020008042029 0x444062200640831 [(25,.c 3 0x1000060200200021 0x110000000a006028 0x100042208202819)])]),(50,.ds 0x196 [(25,.s 0 0x110404220822c008 0x100042002002009 0x40402000a202031 [(54,.dc 0x6dd555312d1b02607404)]),(13,.ds 0x6c [(5,.c 0 0x800042208622008 0x4000008002008 0x4060200260020)])])]),(13,.s 1 0xc04122204500010 0x1000064020200438 0x5142266342409 [(54,.s 0 0x841142246100009 0x40040024420c18 0x801020062462c11 [(50,.c 3 0x8001100004042009 0x800042242420c08 0x1062204062c11)]),(17,.ds 0x8a [(58,.c 0 0x5000246162001 0x401020042042001 0x404060224300008),(59,.c 0 0x4024200162021 0x800020060042001 0x804144064300028)]),(11,.s 1 0x800102262500810 0x1000046004200838 0x800060066642009 [(58,.c 0 0x4040246300801 0x60200242801 0x404020024142008),(50,.c 1 0x804102246600810 0x1000046000000838 0x1004160204242021)])]),(18,.s 1 0x440122220104018 0x1000064000220c30 0x44004006027cc09 [(59,.s 0 0x800040260230c08 0x44044020304428 0x44024200174821 [(44,.c 3 0x120000050029 0x20324c08 0x800020020260c21)]),(56,.ds 0x1c7 [(50,.c 0 0x104400024026c821 0x100020040200c01 0x144124000040428),(21,.c 0 0x100012424007c821 0x100020000140021 0x100104060310c08)]),(50,.s 0 0x1400124040244029 0x140240228808 0x4062200068c31 [(54,.dc 0x1b4588f2)])]),(50,.ds 0x65c06 [(11,.c 1 0x804120246600010 0x1440024000004038 0x1544146204204821),(21,.ds 0xac [(37,.dc 0x12f1502d)])]),(0,.ds 0x6 [(21,.ds 0x4bcac [(20,.s 0 0x500126000310811 0x1000040204238801 0x150006022402c418 [(59,.c 0 0x800024020104401 0x20200030801 0x800140224230c08),(48,.c 1 0x501126000100410 0x100104002002c008 0x110006022023c411)]),(29,.ds 0x59cec [(26,.c 1 0x180000002602c400 0x500024004000018 0xd00020022210c11)])]),(20,.s 2 0x100020000420c10 0x440146020104008 0x14004022443cc19 [(60,.c 1 0x1142220100c08 0x1101020000400810 0x100060024410419)]),(29,.ds 0xef [(38,.c 1 0x801000026420400 0x101024004000018 0x100020220038c11),(16,.c 0 0x1d01020002404411 0x801102206010001 0x140122224410418)])]),(20,.ds 0xa7 [(11,.c 0 0x1c40040264704028 0x106060600808 0x140166204104830),(16,.c 2 0x100020000010410 0x1440146204104020 0x1140060264604438),(21,.c 1 0xc01106060300008 0x180104020402c020 0x10006026422c418)]),(21,.ds 0xac [(37,.dc 0x12f1502d)])]
private def c11_12 : Cert := .s 2 0x44024000044060 0x802110104200b140 0x8165007002466d30 [(26,.ds 0xd6 [(38,.s 2 0x8100020002400150 0x20004000221c44 0x10002000462ac15 [(59,.c 0 0x4024004003001 0x800020000002001 0x804000004220c04)]),(2,.ds 0x7e4ad05407 [(22,.dc 0x1252cc7f),(56,.c 0 0x100020042001c21 0x100000000402d861 0x114402000422c404)]),(21,.s 0 0x182400004622c400 0x404000000201c70 0x150002000402f831 [(8,.s 0 0x10002004022b101 0x1040200d00 0x104021004006c21 [(60,.c 0 0x1004000044201801 0x100020040203801 0x104021004002500),(58,.c 2 0x1000020d00 0x44209000 0x21004222c01)]),(36,.dc 0x1d549c2d09407)]),(0,.ds 0x7e407 [(8,.c 0 0x114402000402e001 0x500020000403801 0x444001004401d00)])]),(33,.s 2 0x8001021002002140 0x1000000240629841 0x8045005042647921 [(4,.c 1 0x100402020802c410 0x40025000201810 0x4500004a243c01),(10,.s 2 0x40024000041060 0x900100120200a140 0x8045005002643520 [(0,.s 1 0x804000200209540 0x1d00024000400140 0x505021202642401 [(54,.c 0 0x4402020004b001 0x900020000442441 0x8945001202400500)]),(30,.s 1 0x845000240209100 0x1801001002042160 0x144021202642400 [(58,.c 0 0x4000240209540 0x400020000000540 0x405021202242000)])]),(27,.ds 0xdf [(11,.s 0 0x9844000200244821 0x500020200600841 0x54402000a446120 [(36,.ds 0x1f9749b765d4e4910f2c8af [(60,.dc 0xb6)])]),(0,.s 2 0x4020008200040 0x900100120202e140 0x800500100a643101 [(54,.c 0 0x44020200469001 0x900020008440041 0x894500120a002100)])])]),(42,.s 0 0x1c60024042444030 0x404020008600454 0x104404400826dc24 [(8,.s 0 0x4004822bd00 0x444004048006120 0x444064000644c21 [(60,.dc 0x1e219857)]),(48,.ds 0x1e561862 [(0,.ds 0x748b21b004 [(4,.c 0 0x104006000022f001 0x1024000002001 0x45044008201410)]),(13,.c 3 0x1000040048022064 0x1404004000601460 0x4020048602414)]),(13,.ds 0x758ad2506c09c04 [(22,.c 0 0x9000060000421c21 0x44044000001861 0x64024048402404)]),(0,.ds 0x5 [(17,.c 0 0xc60024002440001 0x60000260041 0x6404400a220014)])]),(27,.s 2 0x20002040161 0x150000200042d850 0x504022008641835 [(54,.ds 0x7e9db23c6e [(36,.dc 0x1272d825)]),(13,.c 0 0x9c00022000461831 0x21020002042161 0x2500200a623914),(36,.s 0 0x140402000862c014 0x882500000a200144 0x8c21021002401911 [(5,.c 0 0x8821001002029904 0x4001008600804 0x882502000a640120),(18,.ds 0x95 [(11,.c 0 0x9c20001000200901 0x20000244841 0x24021008044114)])])]),(2,.ds 0x7e49705807 [(5,.ds 0x2b82f [(13,.c 0 0x122000623c04 0x801020042002004 0x805000042660c20),(36,.c 0 0x4101040629c04 0x8801001002020c04 0x8805020002640020)]),(21,.ds 0xad [(37,.c 0 0x100002200006f801 0x1020042042041 0x5002042201c04),(56,.c 0 0x110102004206c001 0x1104042041841 0x104124000201c04)])]),(0,.ds 0x7e407 [(8,.s 2 0x20000046100 0x100000629c00 0x100023000666c01 [(38,.c 0 0x4004000669801 0x100020000600c01 0x104024000042500),(60,.c 0 0x1104102000601801 0x100022000443801 0x4121000242500)]),(21,.s 2 0x4020000200440 0x150000200002d850 0x504003002243c11 [(38,.dc 0x4cccb23c7d),(44,.ds 0x166 [(10,.c 0 0x180510100224a001 0x21001002043041 0x124120000201410)])])]),(21,.ds 0xad [(4,.c 0 0x100410004022dc10 0x25005002000410 0x21125042243800),(37,.c 0 0x100402000026c420 0x22000041860 0x25002042203d00),(56,.c 0 0x110402400006c420 0x4104040241860 0x8121120042201d00)])]
private def c11_13 : Cert := .s 0 0x992100022a12e102 0x100020008142063 0x8c21022022451931 [(42,.ds 0x1b5554ad [(58,.s 0 0x20040008329106 0x420000008210944 0x400060000152803 [(25,.dc 0x330ae05406),(48,.dc 0x6114f3748505404)]),(4,.ds 0x1b824 [(16,.c 1 0x8060060002104012 0x1000020008210010 0x41040008354003),(1,.c 1 0x104006000022d810 0x802102000a000010 0x8061040002243802)]),(22,.s 0 0x106004000810e106 0x20000008433944 0x40060000531823 [(48,.dc 0x18437c8a1b42c05404)]),(16,.dc 0xac294840500d),(2,.ds 0x14 [(1,.c 0 0x184100000a04e022 0x40008223802 0x41060002265824)])]),(36,.ds 0x126 [(59,.c 0 0x840020200144023 0x21000061821 0x40001208335806),(54,.s 0 0x20008569011 0x40000208110854 0x8061021202450905 [(1,.c 1 0x20000469012 0x2102100a000010 0x61001202450806)]),(2,.ds 0x14 [(1,.c 0 0x140000000863d822 0x100100a640002 0x401021002051824),(21,.c 0 0x140102100206c021 0x1001002251841 0x400020008311824)]),(21,.ds 0xac [(20,.s 0 0x402000020833d900 0x4420020008200170 0x401021000079831 [(60,.c 0 0x1021021200040101 0x20000251801 0x21001008311910)])])]),(54,.ds 0x7e5b6 [(59,.c 0 0x840020200142003 0x20008053001 0x40000228131806),(2,.c 0 0x10000200853b803 0x41002022450841 0x14102002a142006)]),(2,.ds 0x14 [(56,.c 0 0x110000000833d803 0x1000022251861 0x10102002a140026),(1,.s 0 0xc00002008639802 0x100002a240022 0x102002207f824 [(60,.dc 0x1e24b8b4)]),(21,.ds 0xac [(13,.c 1 0xc01002020221804 0x180100000a100060 0x2002a362805),(20,.c 1 0x1c0100202012c004 0x801000008211840 0x100002002027d825)])]),(21,.ds 0xae [(59,.c 0 0x800020220064021 0x20000251821 0x800000028313802),(25,.dc 0x530ef378cf03804)])]
private def c11_14 : Cert := .s 0 0x8021101242239904 0x9061001006044160 0x1440020204674834 [(59,.c 0 0x840020204144023 0x120040251021 0x40101244335c06),(1,.ds 0xf [(60,.s 0 0x1021101206000002 0x100244611802 0x21021042611c14 [(18,.c 0 0x20101040251802 0x1000001200040002 0x1000120240210c14)]),(5,.s 0 0x101244229c06 0x120204640002 0x4021021002460c24 [(16,.c 0 0x21001042440022 0x101204250002 0x21120204210424)]),(10,.ds 0x55 [(58,.c 0 0x421001206201002 0x244258002 0x21021042058404)])]),(10,.s 0 0x21101046049521 0x60001202210544 0x441020204650035 [(60,.c 0 0x21101242711101 0x1000000044651001 0x1021021006040514),(20,.s 0 0x4061101040308504 0x1004151465 0x4461020004651131 [(33,.c 0 0x41000240659101 0x1040551441 0x441021000300530)])]),(0,.ds 0x7e404 [(8,.c 0 0x440120000751801 0x100002020446c001 0x104000120423d900),(20,.ds 0xa2 [(15,.c 0 0x401120204448011 0x1001004140001 0x460021000700014),(12,.dc 0x799d26d8d62dcaf2507619c15)])]),(20,.ds 0xa7 [(60,.c 0 0x120240711814 0x21021000000114 0x1021001044651900),(18,.c 0 0x6010024031d904 0x60001000260144 0x400121040079830)])]
private def c11_15 : Cert := .s 0 0x8c21146026301101 0x40204239845 0x8921020222438d14 [(60,.s 0 0x122200711c15 0x21000002613901 0x1021060022002514 [(26,.c 0 0x100020002513811 0x1100020004002001 0x1020000024611d14),(56,.ds 0x71815 [(18,.dc 0x25417)]),(18,.c 0 0x122200153811 0x1000060020042001 0x1020040020211d14)]),(14,.ds 0x12c2bc72 [(44,.c 2 0x100020210144 0x100000002105850 0x100020020641915),(18,.s 0 0x20200355801 0x20020020040145 0x920002020211914 [(42,.c 0 0x8820020000255801 0x40000311841 0x60000144114)])]),(54,.s 0 0x4014222415b801 0x10002000445a451 0xc961060022401d10 [(17,.s 0 0x800162204542001 0x20020062055 0x4061142226120114 [(56,.dc 0x1c76114f3b4cc22815)]),(2,.ds 0x16 [(42,.c 0 0x841040002542001 0x100000005b841 0x40060000119c04),(12,.c 0 0x941020022442001 0x100122004003041 0x41102024141404)])]),(13,.s 0 0xcc21106206102101 0x20204002455 0xc821020022621d14 [(42,.c 0 0xc21024002442101 0x60000263841 0x21044002321d14),(18,.c 0 0xc20126020043101 0x20200262c41 0x820000220320d14)]),(18,.ds 0xaf2507c [(42,.dc 0x15721015)])]
private def c11_16 : Cert := .s 0 0x46001418005e020 0x600040018840e1 0x100012101cfac91 [(60,.s 2 0x100142001400c10 0x109800c0000 0x1200139004c2c11 [(26,.ds 0x71dae4991e354b32145f0e827 [(21,.c 0 0x1020001004012401 0x84212081 0x120011180280c90)]),(47,.c 0 0x1100843081082001 0x120043801280001 0x20810980612810),(27,.ds 0x374b32b49e21c6f0fc07 [(36,.dc 0x1262585f09c06),(35,.ds 0x6d [(18,.c 0 0x20000880052881 0x1000040800010881 0x1100040089042010)]),(18,.c 0 0x1100042081042001 0x120042009200001 0x20000188252890)]),(7,.c 2 0x10101052080 0x100043080480800 0x1200539002d2c00),(21,.c 1 0x20102080200410 0x1000010180052010 0x1200511002d2c01),(16,.c 0 0x1020011900050001 0x20143801080001 0x1001521814d0410)]),(44,.c 0 0x1401010818ce021 0x120001801282441 0x60000980674c30),(47,.ds 0x5f957 [(35,.ds 0x47072 [(5,.ds 0x2f [(23,.dc 0x1c75f51e3f4ba2386d1782c)])]),(36,.ds 0x1272f885 [(21,.c 0 0x80008023c821 0x20001000010861 0x20811180280010),(40,.ds 0x145 [(17,.dc 0xc62c89d23c04)])]),(21,.c 0 0x20844080284821 0x5010009a861 0x210081218023a010),(40,.ds 0x51072 [(5,.c 2 0x810080012000 0x100002000c28800 0x1008420814a2820)])]),(35,.ds 0x11c35872 [(5,.s 3 0x20000400040fa020 0x89c80420 0x80d85ac00 [(56,.c 1 0x884078800 0x20000800880820 0x12000000d078420)]),(27,.s 1 0x2000080007c800 0x8098828c1 0x5000000814fa091 [(42,.s 0 0x420040089c82000 0x2000000806e040 0x408018fc881 [(4,.c 1 0x20000880024810 0x40089880010 0x408018fa801)])]),(42,.ds 0x157 [(7,.c 0 0x8804f8880 0x200008000868c0 0x2004000187e400)])]),(27,.s 1 0x460002080404830 0x2108878850 0x1600011010fe021 [(7,.s 0 0x2000018005e880 0x1000431010988c0 0x100043089ec6000 [(17,.c 2 0x9e000c0 0x100043080020040 0x100043108ee2000),(54,.dc 0x1b56b8fd378ba2c895)]),(21,.c 0 0x42000018825e001 0x210004310007a041 0x21200430082a0830),(42,.c 0 0x400400818ec021 0x20040009882041 0x460000188452830)]),(26,.ds 0x414d6 [(21,.s 0 0x4000010842b2081 0x100010104230850 0x1200151000868b1 [(15,.c 1 0x420001084008400 0x100014104088030 0x120011100200491),(10,.c 0 0x120005004210401 0x10104292041 0x5000111800824b0)]),(40,.ds 0x51072 [(5,.ds 0x1252c82f [(23,.dc 0xbe21c6c)]),(36,.c 0 0x420001081884481 0x58a80c1 0x20011004438c10)]),(36,.ds 0x127 [(23,.dc 0x6d9af410bc1c83c0b804)])]),(36,.ds 0x127 [(23,.c 0 0x60010100854081 0x1100820c81 0x440011080070c30),(21,.c 0 0x10802ec401 0x200110000c0041 0x420010180210cb0)]),(42,.s 0 0x40005018067ac00 0x40001aa0cc1 0x600141018de0a1 [(4,.c 0 0x60044081a84001 0x501018da001 0x4001018027ac10)]),(21,.c 0 0x1200060002a4c01 0x1000121000da041 0x40001018027acb0)]
private def c11_17 : Cert := .s 0 0x184080408288e020 0x4000810980012040 0x41400169024b5830 [(24,.s 0 0x100000720103d821 0x900017101400050 0x900810180413831 [(35,.s 0 0x84028101e021 0x100040201421871 0x10080080043b81c [(59,.dc 0x7691f3f8871d46d),(60,.c 0 0x100800881403009 0x1100040201002001 0x1000840a0001181c)]),(54,.s 0 0x84308102b001 0x900043101400051 0x940800380412814 [(3,.s 0 0x840800080402008 0x40000300038808 0x10084338103a801 [(4,.dc 0x10a1e827)])]),(42,.ds 0x1544d804 [(3,.c 1 0x180001010043c810 0x800804080002008 0x850181412831),(2,.ds 0xb016 [(12,.dc 0x1e61d862)])]),(3,.s 1 0x180080228002e010 0x800017100410818 0x810181412821 [(56,.c 0 0x100080030103c821 0x100000380010821 0x100814081000008)]),(2,.ds 0x14 [(37,.c 0 0x802081023021 0x10101010861 0x100081018001e804)])]),(36,.s 0 0x185080108080d028 0x1080120023184c 0x400103802b4834 [(22,.c 0 0x10801380481829 0x4040010300090861 0x505081100003d00c),(25,.c 0 0x101080130202d029 0x40000182200061 0x5081108021181c),(62,.ds 0 [(61,.c 0 0x801200a89809 0x4000001100084861 0x400080018020503c),(0,.c 0 0x10108013008ad009 0x40000380a80041 0x5081108020181c)]),(0,.ds 0x5 [(4,.c 0 0x10000103008bc811 0x40000080a80001 0x50811180211818),(40,.s 0 0x10801080085009 0x12002b0805 0x810810200a3984c [(60,.c 0 0x1000800280211801 0x10001000211809 0x1081108008000c)])])]),(21,.s 1 0x180001020003c854 0x910046000081071 0x110852080219805 [(62,.s 1 0x500000038002c011 0x14080080874 0x400081410028180d [(52,.c 1 0x10000162000ac814 0x802080200070 0x10814080282805),(37,.c 0 0x10008001802ac821 0x2100081869 0x200081208020300c),(13,.s 0 0x10008003800a2030 0x81408000204c 0x1410028183d [(61,.c 0 0x804300083829 0x4000000300280861 0x400080008020201c)])]),(13,.ds 0x1b81e [(11,.s 0 0x810042300200831 0x5420020084d 0x1081418000203c [(60,.c 0 0x1000800382202001 0x10042102002009 0x1085208020081c),(25,.c 0 0x846282200801 0x10042300000871 0x1081018020203c)]),(32,.ds 0x418ce07c06 [(2,.c 0 0x800802182082021 0x401022a1061 0x1000844080223004)]),(25,.ds 0xce [(3,.dc 0x12c0bc1b),(2,.c 0 0x10846080201021 0x10050002003061 0x3000810082222004)])]),(3,.ds 0x4181f [(25,.ds 0x1e3438fc3288f07406 [(40,.c 0 0x100001020203c831 0x800082200021 0x100852080210818)]),(0,.c 1 0x180001230003c010 0x800806080200018 0x100850180290801)]),(32,.ds 0x106 [(25,.c 0 0x100846082205801 0x100042100011871 0x1000800180238034),(2,.c 0 0x1800800180218821 0x100042100031861 0x1008460802a5004)]),(25,.c 0 0x111084228022d001 0x110046002001061 0x814082210834)]),(42,.s 0 0x185004400288d028 0x10040100431858 0x408041824b6830 [(40,.s 0 0x1810810000c19818 0x10080417854 0x1084008008602d [(17,.c 0 0x108400004a2029 0x800050002880061 0x81081008280201c),(25,.c 0 0x100080008200e021 0x10040002001069 0x1085008001381c)]),(35,.ds 0x4787419c06 [(5,.c 1 0x810040082c01008 0x80008009a020 0x1084080003b80c),(2,.c 2 0x2000040080026044 0x1800000802888040 0x882497805)]),(2,.ds 0x2c05804 [(25,.dc 0x1e63287f)]),(0,.ds 0x4 [(3,.c 1 0x100080008003e010 0x40044080080818 0x840840102c92801)])]),(52,.s 1 0x191000220042c051 0x840014800090874 0x150812880412805 [(23,.ds 0xba [(14,.c 0 0x110802200804001 0x110012800010801 0x810880810814),(17,.c 0 0x10800280802021 0x110002000020031 0x140816880022014)]),(25,.c 0 0x100080028202e021 0x110002002000071 0x150816880012814)]),(33,.ds 0x10a [(59,.c 1 0x840014a000a4000 0x800800080002008 0x40814880093821),(3,.s 1 0x5040014a8003c010 0x82c80031 0x4040814802c12009 [(11,.s 0 0x1040804280806008 0x4040004002004029 0x4100810082402831 [(35,.dc 0x7197d470b61dc6d1702607404)]),(56,.ds 0x1e3719334749f2141e [(54,.c 0 0x1000002028b8001 0x140000080080001 0x40800280038008)])]),(0,.c 0 0x10008002828ae001 0x4040014802890041 0x4140814880413810)]),(3,.ds 0x1d [(17,.c 0 0x900002102ca0031 0x800180082021 0x140816880022018),(4,.c 1 0x504001408200c010 0x800080882018 0x4040814902012809),(11,.c 0 0x5900002102c04821 0x100802080402801 0x4040814982006028),(0,.ds 0x7 [(40,.dc 0x1f15152f)])]),(2,.ds 0x16 [(5,.ds 0x1464782f [(25,.c 0 0x81090201a004 0x10001200003b804 0x100802980021820)]),(25,.dc 0xcf228861c805),(0,.ds 0x5 [(17,.c 0 0x800802180c20001 0x900000100802041 0x140814880082004)])]),(0,.ds 0x7 [(40,.c 0 0x10008000828ae001 0x900002002880041 0x900812080413810)])]
private def c11_18 : Cert := .ds 0x1ed1583c [(17,.s 1 0x400168824e0000 0x4028da00048 0x50055a07ac2080 [(56,.s 0 0x40014a82ac0080 0x1000008c2000c8 0x15001490e0e0008 [(24,.dc 0x31c1e)]),(59,.s 1 0x800040284220000 0x400148880c0008 0x50055a052e2080 [(32,.dc 0x1dc55d33418fa35caf27496)]),(32,.ds 0x105 [(36,.c 0 0x10eea0008 0x4000008c240048 0x400011838c0080)])]),(36,.ds 0x490ae [(52,.ds 0x69085 [(11,.c 0 0x180001120ac04880 0x400010802008c0 0x85001008ee40000),(27,.ds 0xdd [(33,.ds 0x10a [(59,.dc 0x1b543cfd3789521875)])]),(40,.ds 0x147 [(14,.c 0 0x10001284214080 0x810001000c000c0 0x800010206ed0000)])]),(40,.ds 0x51c75 [(16,.s 0 0x1285294080 0x800001003c80480 0x800010206e50448 [(60,.c 2 0x100020d0080 0x285600000 0x112072c0408)]),(3,.s 0 0x1800010080c4c408 0x10205640008 0x1285284c80 [(25,.dc 0x1e651d0e3e8d633cac1f854)])]),(16,.s 0 0x1800001303c84480 0x400010810c00c0 0x84000018ee50400 [(3,.s 0 0x4000008c654008 0x840000102844408 0x80000110fa90480 [(60,.s 0 0x100000028c600408 0x100b680408 0x1000001307090080 [(18,.dc 0x1e74950f41cc525886)]),(33,.dc 0x438df)])]),(32,.ds 0x107 [(54,.c 0 0x84000008ec41408 0x40000104049848 0x80000110b888c80),(27,.s 0 0x1800001103888880 0x18004c8c0 0x108b6c5008 [(62,.c 0 0x3000001009e09008 0x88645048 0x20000011810c4880)]),(3,.s 0 0x1800000084e44408 0x10070c4008 0x1183688c80 [(62,.dc 0x1ef2747a)])]),(3,.ds 0x2701f [(25,.c 0 0x100000020e00c408 0x40000088200408 0x104000128420c880),(27,.c 0 0x3800000209e08008 0x40000088644008 0x20400012810c4880)]),(27,.c 0 0x580000120b888080 0x10016818c0 0x484000008a645800)]),(40,.ds 0x51c6f [(14,.s 0 0x800000082a55880 0x422052118c0 0x100052285444008 [(19,.c 0 0x10042284485008 0x4910052004001048 0x4900010200294080),(52,.c 2 0x4000010080054040 0x800042206c00040 0x42284244880)]),(3,.ds 0x1d [(24,.c 0 0x190001008044a408 0x52205042008 0x100042285410c80),(33,.c 0 0x1900010002cc8408 0x100000200610c08 0x102822d2880)]),(52,.ds 0x1a5 [(33,.c 0 0x1800010082aca080 0x2802108c0 0x1100102024d2c00)])]),(13,.s 0 0x3810042305802080 0x500049020c20c0 0x2040046a876c0400 [(3,.s 1 0x29824c2800 0x3040046a0c000808 0x3040040307ac2080 [(59,.s 1 0x840040284200000 0x4988000c08 0x40040b05282c80 [(18,.dc 0x6dd1c414ff3189717056)]),(10,.s 0 0x29824c2408 0x3040042a04000408 0x3040040307ac2080 [(38,.dc 0x55136414c72b06f)])]),(11,.ds 0x5f [(25,.c 1 0x40042a84200800 0x100000680a000840 0x5004430e202080),(18,.ds 0x95 [(21,.c 0 0x5800004088200080 0x422802008c0 0x4810042308042800),(27,.dc 0x7bdb5699574bd1c43cde1b85c)]),(27,.s 0 0x1800000980e008c0 0x2000042a00200880 0x3810042309802040 [(54,.c 0 0x10042381402080 0x50000100002880 0x840042209800840)])]),(12,.ds 0x27067 [(25,.dc 0x799b64c92a41cfc37462),(27,.ds 0x1b537cb72bc95 [(35,.dc 0x1ef55d1c43cde31cb61b466)])]),(27,.s 0 0x800000982ec0080 0x20000422802000c0 0x2010042b0b0c2000 [(60,.c 0 0x1000000288602080 0x10042081002080 0x1004290b6c0000),(54,.dc 0x6d5a6410fd378ca3189c2546c)])]),(52,.ds 0x1a5 [(27,.ds 0x1c56d9574bd0f374b525876 [(25,.dc 0x1c66dda65592e428ff33472)]),(33,.ds 0x10a [(59,.c 0 0x500048800c4080 0x10000200210880 0x840004a002d0c00)])]),(32,.ds 0x104 [(12,.s 2 0x20000400812000c0 0x1040006004045040 0x1040000186e44480 [(19,.c 0 0x1040046104085080 0x49000001080800c0 0x594004008c604400),(27,.ds 0x1e537ccf2fcb325475 [(54,.c 0 0x80000010bc00080 0x1000421000010c0 0x140042089041000)])]),(21,.ds 0xae [(56,.dc 0x7a505370d42b0851c85d0f41c),(27,.c 1 0x18000001820cc000 0x2000042088000048 0x20000421022d4880),(3,.ds 0x1d [(61,.ds 0x1e9 [(62,.c 0 0x2000000084244408 0x6000280408 0x20000061040c8880)])])]),(27,.s 3 0x20000401090180c8 0x4000008ac44048 0x4000218005c880 [(60,.c 1 0x1000000082440000 0x100042089080008 0x1000421034d0880),(19,.c 0 0x140042080484008 0x4840000008004048 0x4900042108098080)]),(3,.ds 0x1d [(24,.c 0 0x194000408044c408 0x40046005044008 0x100042185410c80),(61,.ds 0x1e9 [(62,.c 0 0x2000000084444408 0x6000084c08 0x20000061048c8880)])])]),(27,.s 1 0x840000082c4c040 0x800042209088048 0x40042a812d5880 [(60,.dc 0x789c7428fc338b6),(56,.c 0 0x10000020b889008 0x140000088045048 0x400008832d4880),(62,.c 0 0x2000002209e09008 0x40000088645048 0x2040002a810c4880)]),(3,.ds 0x1f [(25,.c 0 0x110004620600c408 0x140042080000408 0x1040000a84218880),(19,.c 1 0x90000208040c408 0x3840044204088000 0x3140042a04610488)])]
private def c11_19 : Cert := .ds 0x4 [(36,.s 0 0x101200a19c0d 0x11020c446c 0x4000001826d5831 [(59,.c 0 0x8000003800c4821 0x10030c291821 0x10108c25540c),(26,.ds 0xd6 [(11,.c 0 0x400000184e00831 0x4000000006a04041 0x400000110200483c),(62,.ds 0x1f7 [(19,.c 0 0x40000008460d409 0x104089071 0x200000110068043c)])]),(27,.s 0 0x240000008860501c 0x308619848 0x20000013020d8815 [(23,.dc 0xbc1942f07407),(5,.c 0 0x28861980c 0x2000001200018804 0x200000110a6c1028)]),(62,.ds 0x1f6 [(11,.c 0 0x4400100300e00811 0x4000000080244061 0x40000118044483c),(12,.c 0 0x400100300e85021 0x2000001000e40041 0x20000013800c4434)])]),(13,.s 0 0xc00006088403414 0x9820c2045 0x800140b0eec0411 [(5,.ds 0x1f62c82f [(11,.s 0 0x2800042306c00820 0x90020082c 0x2000042a8424200c [(44,.dc 0x7dde9599072b86c1782d07014),(27,.ds 0xdf [(35,.c 0 0x80000008ac4200c 0x400000080800200c 0x4000040a80040820)])]),(35,.s 0 0x800040a02c8042c 0x14020c081020 0x10088c04340c [(62,.c 0 0x400000088840240c 0x10020888200c 0x4000100a048c1420)]),(3,.c 0 0x80010008ee02408 0x200014220c002008 0x20000423802c0420)]),(3,.s 1 0xc00002980400c10 0x80014620ca00018 0x140b06ac2c01 [(62,.dc 0x7d85c)]),(11,.s 0 0x400146a84e00800 0x2000006800000854 0x2000140306a42015 [(59,.c 0 0x140384242001 0x800000108042001 0x800144a0c200804),(27,.c 1 0x2400002880400814 0x42a08a00840 0x2000040302242015)]),(62,.c 0 0x2400106b040c3001 0x908ec0041 0x200000028ce02414)]),(62,.s 1 0x102280e08c10 0x400006008084878 0x4400004980684421 [(26,.s 0 0x400000884e0840d 0x104888851 0x4000004900284c3c [(12,.c 0 0x400004004e85021 0x4000000904a00041 0x4000004980084434)]),(12,.s 0 0x400102088e01414 0x4000009804c0051 0x4000004908ac4425 [(33,.c 0 0x4400004880245021 0x4000000a00a80041 0x288cc4430)]),(18,.ds 0x25c16 [(58,.c 0 0x2000000b00848801 0x400000980000841 0x240000008824040c)]),(2,.c 0 0x4400006900484821 0x100908888841 0x4000104088a0c464)]),(27,.s 1 0x3828cc020 0x888211849 0xd000029026d5831 [(2,.c 0 0x5000421824c5821 0x900042008809841 0x80000090aadc064),(42,.c 1 0xc000001824c4030 0x800040008808058 0x40902add821)]),(3,.s 1 0xd0000208040cc10 0x41020c8829 0x900142306ec0431 [(35,.ds 0x4707d [(16,.s 0 0xd00000880404418 0x140a00880408 0xd00140204cd0031 [(25,.dc 0x11d3f8d7328841542c07404)])]),(16,.s 0 0xd00042182c00409 0x1000460000c4428 0x800104306ad4021 [(4,.c 0 0x4086054411 0x3048d0001 0x140380a80418)])]),(10,.s 0 0xd00006080411430 0x9000029024c0411 0x400144b068d9061 [(21,.s 0 0xd00004182200414 0x84259445 0xd001423040d9011 [(5,.c 0 0x900042080209404 0x100284210404 0x1001423060d1020)]),(2,.ds 0x7491e0bc16 [(12,.ds 0x19433 [(23,.c 0 0x500106180041021 0x40104840021 0x100040884800404)])])]),(2,.ds 0x19414 [(0,.ds 0x5 [(44,.c 0 0x9000009824c4001 0x1009020d9841 0x900100000e19804),(32,.c 0 0x5000460040dd801 0x800000106c59041 0x900042182e80804)]),(32,.ds 0x107 [(38,.dc 0x4d0ad)])]),(32,.c 0 0x800040106acc021 0x146004211841 0x5001061824d5830)]
private def c11_20 : Cert := .ds 0x69414 [(36,.ds 0x12437454 [(16,.s 0 0x1c40100284a14020 0x1010020c610450 0x45000108a4c4431 [(2,.s 0 0x80010008ee14404 0x1440000080004464 0x145010100c250021 [(19,.ds 0x9f [(60,.c 0 0x1000001000690001 0x1010000c610001 0x1010108c080404)])])]),(21,.s 0 0x14000002802acc34 0x10008c200444 0x41010100c0c0831 [(59,.c 0 0x8000010800c4021 0x1010100c0c0001 0x1010028c224c24),(25,.dc 0x69d24434fe330ad1745505404)]),(33,.c 0 0x1c400010828cc021 0x12020e0841 0x450000288424c30),(0,.ds 0x5 [(44,.c 0 0x1800001002ce8c11 0x101010020c0041 0x50100080424c14),(27,.c 0 0x145000108006c001 0x81000100ac40041 0xc4000008ac84814)])]),(33,.s 0 0x1110000a08e38c10 0x11000000a4c2451 0x4400008822f6821 [(59,.c 1 0x800000288024400 0x40004880290820 0x850000808252c01),(38,.c 0 0x202afa801 0x100040020c2041 0x110004080630c10)]),(13,.ds 0xdd1b454 [(37,.c 0 0x10000020028e0c21 0x1000000a0c2061 0x50002088222c04),(42,.ds 0x154 [(35,.s 0 0x18100400028c2021 0x4000000824c2050 0x410040880420c35 [(27,.s 3 0x4000a8e2041 0x410000088c00070 0x4100008020c2831 [(2,.ds 0x7449705807 [(25,.c 0 0x88a002004 0x8002004 0x10040802000000)])])]),(2,.s 0 0x14400040802c2004 0x84000008ae00444 0x81004000acc2421 [(17,.c 2 0x40008a20044 0x400040824c0060 0x5000400aac2025),(11,.c 0 0x1450044000240821 0x81000000ac40061 0x84004008ae02804)]),(0,.ds 0x5 [(27,.c 0 0x1c400000828c2001 0x400022e2841 0x450040088620810)])]),(0,.ds 0x5 [(44,.c 0 0x1800000802ce0c11 0x101008020c2041 0x50100080622c14),(27,.c 0 0x181000000acc2011 0x4400000820c2041 0x450000888620814)])]),(10,.ds 0x54 [(16,.s 0 0x1910142084c00410 0x1000008824c0451 0x4501468060d0021 [(21,.c 0 0x9d100460020c0021 0x110142004210041 0x1040862d0434),(2,.ds 0x14 [(22,.c 0 0x1000004084410421 0x10140004010061 0x50140880480404),(56,.c 0 0x11000000828c0421 0x101000060c0061 0x150104884010404)])]),(0,.ds 0x5 [(44,.c 0 0x1950000802cc8001 0x110100000600041 0x401008822c0414)])]),(27,.ds 0xdd [(37,.c 1 0x104000008023c804 0x10002088800040 0x500020022d0825),(42,.s 0 0x1c50000088c0c030 0x10000808630854 0x4400408802b4825 [(25,.c 0 0x141004008002c031 0x1004000a000061 0x44000088a210814),(18,.c 0 0x9c10040008808011 0x4004008084c061 0x50000888274834)]),(0,.c 0 0x191000000acc8011 0x4400000820c4041 0x550000888634814)]),(0,.ds 0x5 [(44,.ds 0x162 [(59,.c 0 0x8400000800c4001 0x101000000c0001 0x50100880234804),(60,.c 0 0x10001008022d0801 0x1100008024c0001 0x110100080610814)])])]
private def c11_21 : Cert := .s 1 0x1040000a8023c814 0x500002089080058 0xd40002903e90805 [(5,.s 0 0x3824f8820 0x39020c1028 0x3a09a3980c [(59,.ds 0x76957478fc31cae27c6d1981d [(33,.dc 0x77d24434fa37cc52746c0b41c),(32,.c 1 0x800000180050020 0x800040008221808 0x411012f3824)]),(56,.ds 0x1c7 [(35,.c 0 0x100000a0883980c 0x8030b0804 0x10000008b0c1028)]),(42,.ds 0x156 [(16,.dc 0x21c1e),(13,.c 0 0x88862380c 0x4000980200c 0x40903ae1820)]),(13,.c 0 0x288066300c 0x80ba0000c 0x38b8c2820)]),(12,.s 0 0x380bac1005 0x1040040209a04044 0x1540041a824c4011 [(59,.s 2 0x41800041001 0x380086000 0x1b092c7005 [(54,.c 0 0x400412800c1001 0x800001100041001 0x840040309082004)]),(13,.c 1 0x400002089403014 0x1040040280a00050 0x40040b0b2c2005),(32,.ds 0x106 [(36,.c 1 0x1400001081084014 0x40000088a01050 0x400011036c1005)])]),(13,.s 1 0x1c00002b00420810 0x4000288820084c 0xc40000183682015 [(23,.c 1 0x44000288000001c 0x42208820810 0x40040b0006280d),(18,.s 1 0xc40002880200814 0x1800042208020058 0x1040040b00262805 [(24,.ds 0x789da5592e47d0e3f0c617c17 [(54,.c 0 0x800042301020811 0x40040281040041 0x4000018806281c)])]),(42,.c 3 0x4010b082049 0x4000080862084c 0x40000982282815)]),(36,.ds 0x127 [(58,.c 0 0x400001380078801 0x303898841 0x100bae000c),(18,.c 1 0x1800000009a2c054 0x840001080040058 0x40000389a50805)]),(42,.ds 0x157 [(58,.c 0 0x400040980078801 0x40003888841 0x90baf000c),(18,.c 1 0x184000008080c814 0x908070858 0x40040981274005)]),(18,.s 1 0xc40002880214814 0x800002209800059 0x1040000b01a78805 [(56,.c 0 0x1100000b01838801 0x140000081044041 0x4000098827480c)])]
private def c11_22 : Cert := .ds 0x789263d005 [(44,.s 0 0x1004100020211c10 0x4001031182410 0x1019013d3803 [(52,.c 0 0x1004100800310803 0x18102d2801 0x141010201c2412),(3,.c 0 0x1004000900310c11 0x100811292801 0x41011211c2418)]),(29,.s 0 0x1010810220051818 0x10910111c12 0x108009211c240b [(26,.c 0 0x1000010900391811 0x10000821211c01 0x1001012518241a),(45,.ds 0x16d [(19,.c 2 0x81080021040a 0x10200020001010 0x1080092028341b),(24,.ds 0xc625c56 [(3,.dc 0x4101f)]),(21,.ds 0xad [(13,.c 0 0x1000200000200c11 0x210100302003 0x10810120143c1a)])]),(21,.c 0 0x10000103001c2013 0x10253803 0x10810120391c18)]),(52,.ds 0x698a725857 [(19,.ds 0x9c [(16,.c 1 0x1010800800000402 0x11840090012 0x10a50244210411)])]),(3,.ds 0x1f [(32,.ds 0x104 [(50,.ds 0x651273d854 [(11,.c 1 0x1004800100040810 0x1041002818 0x4a40145242001)]),(10,.c 1 0x1000240015200400 0x201114180018 0x401413d2411),(30,.ds 0xf7 [(47,.c 1 0x200050200818 0x1000041011180810 0x841141392008)])]),(50,.s 0 0x1004801800042408 0xa41214242009 0x4250a44280c11 [(24,.ds 0xc7 [(45,.c 1 0xa01800000c18 0x1004010000040810 0x4811841042409)])]),(10,.c 0 0x1000240205380011 0x250254252001 0x118411d2418)]),(10,.ds 0x57 [(18,.ds 0x29c96 [(24,.c 0 0x1004200b10042003 0x241011002401 0x4051941051412)])])]
private def d11_0_ch0 : List (Nat × Cert) := [(9,c11_1),(49,c11_3),(57,c11_4),(47,c11_6)]
private def d11_0_ch1 : List (Nat × Cert) := [(7,c11_7),(51,c11_8),(23,c11_9),(19,c11_10),(3,c11_11),(50,c11_12),(27,c11_13),(36,c11_14),(0,c11_15),(13,.s 0 0xc21102266503102 0x120204102456 0x1861024062040534 [(42,.s 0 0xc21020042402514 0x1061004042042160 0x1040064000261c34 [(1,.ds 0xf [(60,.dc 0x788b7),(5,.c 0 0x821040042200c22 0x40000661402 0x1020000463824)]),(20,.ds 0xa2 [(59,.c 0 0x24040263c04 0x800000000220c04 0x840060000142020),(22,.c 0 0x21024040102504 0x20000421c44 0x1061040040423920)])]),(17,.ds 0x8a [(58,.dc 0x14d43caf2889423c6d0d015),(21,.c 0 0x126004142032 0x821000066042142 0x821020262220134)]),(11,.s 1 0xc00022060600814 0x1060024002000170 0x60104266302906 [(18,.c 1 0x400126000142012 0x1820020060000170 0x860000260242906)]),(21,.s 1 0x400126004142012 0x1000020200200474 0x821000266242506 [(12,.ds 0x62 [(20,.ds 0xa6 [(18,.dc 0x1dc5390d3dcef2945511015)])])])]),(18,.s 0 0x144010620017d022 0x500126000100452 0x160020060251534 [(59,.dc 0x1da55136430f22347717455),(42,.ds 0x75d544d854 [(11,.dc 0x1d26ddaf539322bc5d11c25)]),(11,.dc 0x1d26d54e4c90c3dc5f)])]
private def d11_0_ch2 : List (Nat × Cert) := [(2,.ds 0x15 [(22,.ds 0xb6 [(48,.ds 0x61c66 [(16,.dc 0x1323bc86)])]),(56,.s 1 0x4010404610d062 0x1100020004000042 0x140024022324c24 [(16,.c 0 0x1041104026104022 0x100120004100442 0x141020062210424),(48,.c 0 0x100124040101422 0x141000000300442 0x104102002022c024)]),(21,.ds 0xac [(37,.dc 0x3dcaf1502e),(20,.c 2 0x1000060004000060 0x40010404011d000 0x1000140064239c64)])]),(21,.ds 0xac [(37,.dc 0xaf1502d),(20,.s 0 0x1421144264304100 0x21000060239940 0x100160204139c10 [(59,.c 0 0x124004115020 0x800000064011020 0x800060260224c00),(5,.dc 0x5882e)])])]
private def d11_0 : D1Cert := .plain (.s 0 0x182114226612c102 0x440146204111862 0xd61024062411d30 (d11_0_ch0 ++ (d11_0_ch1 ++ d11_0_ch2)))
private def d11_1 : D1Cert := .plain (.s 0 0x1d00000880e39810 0x400048022f5860 0x5401462874c4030 [(53,c11_16),(47,c11_17),(7,c11_18),(40,.s 0 0x510043083c81009 0x10000002078ac041 0x111005320403d81c [(59,.s 2 0x10040005030021 0x280204c04 0x10050205242c2d [(12,.c 0 0x410840c7021 0x800050004001021 0x8000112012c2404),(19,.s 1 0x800000280224400 0x810041004080021 0x1005008420242d [(16,.c 0 0x810041204210409 0x284214021 0x1005108008442c)]),(36,.c 1 0x800000280224c04 0x800011000050008 0x10010205270c25)]),(5,.ds 0xaf1f42c [(23,.c 0 0x11001108080200c 0x52200820c04 0x110043204073c28),(18,.c 0 0x10001020023b80c 0x10043201210c04 0x110053081042428),(13,.dc 0x3586d17c57),(10,.ds 0x56 [(12,.c 0 0x100003083680404 0x10080201404 0x100053205081020)])]),(13,.s 2 0x4000010082000454 0x42201ca1041 0x100402858c241d [(11,.s 2 0xc010000006042048 0x40281e00041 0x10050205a4281d [(37,.c 1 0x1000002080a00804 0x12002040848 0x10010083242005)]),(21,.c 0 0x1410042284021011 0x100520060c3041 0x4000100822c241c)]),(18,.ds 0x10c2b097 [(10,.c 0 0x1510043281808011 0x110053001051041 0x40001008025141c)]),(21,.ds 0xac2748419056 [(25,.ds 0x3345c [(4,.c 0 0x100001120203c811 0x1082200401 0x10050084211c18),(2,.c 2 0x10002220c44 0x110043080004040 0x110043004239c05)])]),(10,.ds 0x56 [(12,.dc 0x55d464a9243f4bf18855)])]),(61,c11_19),(52,c11_20),(27,c11_21),(36,.s 0 0x1c400010828cc021 0x10024f1851 0x440100285635830 [(2,.s 0 0x1800001001e39c04 0x11030c0445 0x4400001826f5821 [(44,.ds 0x162 [(60,.c 0 0x10000011034d0001 0x100100451801 0x101083281c04),(59,.c 0 0x401010810c5021 0x800001101080401 0x840000180274c24)]),(26,.s 0 0x440001084631c04 0x10030a0c25 0x1840000107a99061 [(14,.dc 0xb51c833)])]),(3,.ds 0x41c1d [(24,.ds 0x1c [(10,.ds 0x1d725854 [(0,.ds 0x5 [(44,.c 2 0x101001000408 0x1800000080008010 0x1180450419)])]),(0,.ds 0x5 [(44,.c 0 0x1800001101438811 0x40001081044001 0x40100180474818)])]),(10,.ds 0x1df42857 [(16,.s 0 0x18000011028c0429 0x400001080400418 0x4001003866d0031 [(54,.c 1 0x800100282800410 0x40001084080018 0x840000106c50409)])]),(33,.c 1 0x1c4000028080c010 0x800001000630818 0x4400000826f4821)]),(10,.s 0 0x1c00100180c09450 0x40000284610410 0x1840001307a98041 [(5,.c 0 0x1012078d9020 0xc800000104051020 0xc800001183680400),(18,.ds 0x95 [(24,.c 0 0x40101201059001 0x1c00001101000041 0x1c40000180051410)])]),(32,.ds 0x107 [(12,.dc 0x1d559d0535cc42d4af25825)])]),(13,.s 0 0x14400061024e3021 0x140307ac2041 0x1440144285a00434 [(59,.ds 0x1da1985e [(35,.c 0 0x800140205081029 0x402810c2021 0x100884063c0c),(17,.s 0 0x140285222004 0x400040800c2024 0x8401443052c0021 [(3,.c 1 0x840000080020020 0x800144205200008 0x401403852c2021)]),(3,.s 0 0x401040840c2028 0x140204202c08 0x8400443002c0c21 [(24,.c 0 0x800040380000c21 0x140205002821 0x840104105042408)])]),(35,.s 1 0x88042141c 0x1000140285800070 0x140a078c240d [(58,.dc 0x7488e1781b),(11,.dc 0x3e85c)]),(11,.c 1 0x44000608040081c 0x1000142205a00870 0x40144307a4200d),(3,.ds 0x1e [(60,.dc 0x1e24b8b5),(5,.dc 0x1582d)])]),(3,.ds 0x1d [(33,.s 0 0x1440004a00a3c808 0x440004003084029 0x1000008836b0c31 [(59,.c 0 0x800000281280421 0xa010b0821 0x40004880274c08),(18,.c 0 0x1100000281a2c411 0x400000001a10821 0x540004880050c38)]),(24,.ds 0x75d0431c56 [(54,.c 2 0x40140005040008 0x100002080420c10 0x140002104478c19),(18,.s 3 0x144101050029 0x110000408002c418 0x100002980050c31 [(62,.c 0 0x100000018002cc31 0x400102101000821 0x400106881040418)]),(0,.c 3 0x4000144901010009 0x100006080424c18 0x4100002904438c11)]),(10,.s 0 0x1c40146004818028 0x1429060c0009 0x5400049824d0431 [(21,.dc 0x12e2b02f)]),(32,.ds 0x104 [(21,.s 1 0xc0000218003c810 0x18000060020c0031 0x1401062f8809 [(56,.c 0 0x10000041020fc821 0x100000180010821 0x1001040862c0008)]),(0,.ds 0x4 [(17,.dc 0x1dc2f08a)])]),(0,.ds 0x4 [(17,.dc 0x7712a47ccc2f0b22b48a)])]),(2,.ds 0x14 [(12,.s 0 0x14400069020c5005 0x1040144005a04044 0x100140987ec0401 [(59,.c 0 0x8400049000c1021 0x1401052c0021 0x40144885205404),(5,.dc 0x4702e)]),(10,.ds 0x54 [(16,.s 0 0xc00002182680425 0x140085a00444 0x401449078d0021 [(60,.c 0 0x11000009824c0401 0x1429070c0001 0x100142085610404),(56,.c 0 0x1001041820c0421 0x1078c0061 0x140000885a10404)]),(0,.ds 0x5 [(44,.c 0 0x1940000902cc8001 0x100100101600041 0x401008832c0404),(32,.c 0 0x18400460078c8001 0x500042105400041 0x5400041826c0404)]),(32,.c 0 0x1d00000180e08404 0x142085200444 0x5401461074c0020)]),(0,.ds 0x5 [(44,.c 2 0x40100081004044 0x1000000000e38840 0x400009826f4805),(32,.ds 0x107 [(38,.c 0 0x800040107e78001 0x100040085200041 0x1000041800f8804),(54,.c 0 0x900042007cc0001 0x104078841 0x1400421810b8804)])]),(32,.s 0 0x400142085630804 0x400040022f4824 0x18401461078cc060 [(56,.c 0 0x114000408003c804 0x40104005a10844 0x100100187ac0020)])]),(10,.s 0 0x1900142285c08410 0x540004080411470 0x440146b070d1021 [(21,.dc 0x12f2b82d)]),(32,.s 0 0x1c40004182ccc060 0x1800140105a08040 0x401460072f5830 [(56,.c 0 0x1000100107aec021 0x1000001820c0061 0x140104085a11800),(0,.ds 0x7 [(44,.c 0 0x10400000838ec001 0x100003a91841 0x840100180655810)])]),(0,.ds 0x4 [(17,.c 0 0x840006a02ce0001 0x800140007e00041 0x5401448852c0010)])])
private def d11_2 : D1Cert := .plain (.s 0 0x514041197810 0x4818910051812 0x44a40b053c6002 [(27,.s 0 0x50241a20215808 0x40008900253803 0x1004112914201b [(50,.ds 0x6549f [(60,.ds 0x1e2 [(24,.s 0 0x1000000209002018 0x41001001811 0x4041908043809 [(45,.c 1 0x1004200900040000 0x200008001818 0x4001901043811)]),(45,.ds 0x6516d47cdc2586d1985f09005 [(21,.c 0 0x1000200100082811 0x4200008202001 0x140011082c1818)])]),(24,.c 0 0x4241300005811 0x49009003801 0x44000909042018)]),(60,.ds 0x1e2 [(19,.s 0 0x1000000308092010 0x10041120081018 0x1004182821300b [(45,.ds 0x16d [(35,.c 1 0x200820080012 0x101000080800100a 0x10000028093019),(1,.c 1 0x1000200008211000 0x10201020080010 0x10000128213012)])]),(45,.ds 0x5bc96 [(1,.s 0 0x1000201020042002 0x1800253802 0x1010000829211810 [(32,.c 1 0x200008211810 0x1000001021000810 0x1129253002)]),(32,.c 0 0x1000200100210811 0x200009302001 0x1129153818)])]),(61,.s 0 0x2000241320184010 0x8900391811 0x200004182821380b [(18,.c 0 0x4000200b08114011 0x4000048920211801 0x4102834381a)]),(19,.c 0 0x200308097011 0x10049120082001 0x5004182821101a)]),(60,c11_22),(61,.ds 0x49d063d0a22585707c05 [(50,.c 1 0x4a00b10004c10 0x14d014201818 0x49409442c3409),(29,.ds 0xec [(16,.c 0 0x49201d4011 0x308b14050001 0xb0022428041a),(62,.c 0 0x4000104820201c11 0x4000008b10386001 0x8003241c6c1a)]),(62,.s 0 0x904144041c1a 0x8310186c10 0x4000800a043c600b [(36,.c 0 0x12401c4813 0x4000001110040403 0x4000900144281c18)])]),(36,.s 0 0x310340391811 0x10801051211c01 0x508111051c441a [(46,.ds 0x172 [(50,.s 0 0x400305200c11 0x44000100004c10 0x54801205245009 [(19,.dc 0x10f418d72b09e1905509804)]),(33,.dc 0x6dda65f52543cc629c9f1dc56)]),(50,.ds 0x195 [(3,.dc 0xc41781f)])]),(52,.ds 0x698a725857 [(19,.s 0 0x8010700060086010 0x4401c860090010 0x54054a04216003 [(47,.ds 0x17e [(14,.c 0 0x4e08a00210003 0x10040220214001 0x14850860084012)]),(10,.c 0 0x8040740244282003 0x400401c840092001 0x4054054a24210412)]),(29,.s 0 0x8050714820050410 0x10008030200c11 0x40014a04356803 [(47,.ds 0x5f50f [(14,.c 0 0x10800a20304003 0x608810200003 0x10e18030010810)])]),(0,.ds 0x5 [(54,.c 0 0x14f00004142401 0x50048214042001 0x44840200110c10)])]),(10,.ds 0xa715c06 [(29,.c 0 0x700025211411 0x8314393001 0x40014b211c241a),(18,.ds 0x96 [(3,.c 0 0x4648301300411 0x140251212001 0x44114940152418),(24,.c 0 0x4061c841053001 0x140251002003 0x44154b00051412)]),(3,.ds 0x4381d [(45,.c 0 0x4014141192011 0x40200041082001 0x44210900210418)])]),(29,.ds 0x1fa6dd6a51d373b08507c05 [(47,.s 0 0xe08021380018 0x40014811191810 0x40814b2021380b [(14,.c 0 0x618900210813 0xa11384003 0x810321195818)]),(32,.c 0 0x700104052813 0xc0151c6003 0x40004121395818)]),(3,.ds 0x4381d [(45,.ds 0x5a8f4 [(38,.c 0 0x4200100310811 0x4001290801 0x48041011c2018),(0,.c 0 0x4210101186011 0x40000801292801 0x44810900350818)]),(0,.s 0 0x4514900210811 0x808814252809 0x48503051c6018 [(54,.c 0 0x540301090811 0x44048211180001 0x44800104152818)])]),(0,.ds 0x5 [(54,.dc 0x1b65a9563146d)])])
private def d11_3 : D1Cert := .o 0 0x1800200260615840 0xf85061180a 0x18000078211820ca [(46,0x600000000000,.s 0 0x4401301586482 0x100010211c20c8 0x14000b20255c0a [(37,.ds 0x12d [(21,.dc 0x1042b877)]),(59,.ds 0x1df [(52,.s 0 0x10401800252880 0x4000a00314882 0x814001220146402 [(19,.c 1 0x810000820004402 0x4400a00210002 0x14001220296480)]),(3,.s 0 0x800401120040408 0x12211c6008 0x800000b01396c80 [(50,.c 3 0x4001201200488 0x4011000c6008 0x4000b002c6c00)]),(18,.c 0 0x804400300146402 0x4001321104402 0x401821253880)])]),(50,0x14000000000000,.s 0 0x8100053404c7008 0x1000d0102418c8 0x4002b10286c80 [(60,.c 0 0x1014003300440408 0x10003051082408 0x40009416c3880),(24,.dc 0x6592a470f7394c71bc5d1583d)]),(62,0x6000000000000000,.ds 0x1063b096 [(10,.s 0 0x70615c3080 0x10000093111820c0 0x1000000b6064044a [(61,.c 0 0x200000786044140a 0xbb0018244a 0x20000003307c2080)]),(61,.c 0 0x7b4018700a 0x200000b82044004a 0x20000003307c6880)]),(32,0x120000000,.s 0 0x800000060611cc8 0x8110257882 0x71211c644a [(60,.c 0 0x100000310045040a 0x3070201c0a 0x1617d3880)]),(10,0x40400,.c 0 0x80000684065140a 0x1000008a1020044a 0x10000052411d30c0)]
private def d11_4 : D1Cert := .plain (.s 1 0xc00302050611800 0x100060c011082004 0x100341297c06 [(61,.s 0 0xc00106240611c02 0x2000008230200406 0x20001041600d7804 [(45,.c 0 0x400204100407402 0x1604c0402 0x2000602d6804)]),(52,.s 0 0x10608060640402 0x400106010610c02 0x4101062600d6804 [(59,.c 1 0x10504040046002 0x800000030080402 0x810000220256c04),(60,.c 2 0x4000000070090804 0x10302210042000 0x100000606c2c06)]),(18,.ds 0x43c951b457 [(29,.c 0 0x40070e100057802 0x1800000130046002 0x1c00106221211c04)]),(29,.ds 0xef [(13,.ds 0x6d [(10,.c 0 0x400706100601402 0x1800008130400402 0x1800600221282004)])])])
private def d11_5 : D1Cert := .o 0 0x400306310307001 0x3000608010240041 0x3800400360546000 [(2,0x100002404,.ds 0x16 [(10,.s 0 0x4c00506140300404 0x408060641044 0x4800200130443401 [(60,.c 0 0x1000302110043001 0x200070602001 0x1000000160740404)]),(32,.c 0 0x5c00306100144001 0x4800208060601041 0x1000400170647004)])]
private def d11_6 : D1Cert := .plain (.s 0 0xc00706110402001 0x1800008120444041 0x1000600230246404 [(61,.dc 0x7bc76)])
private def orbs_11 : List (Nat × Nat × D1Cert) := [(41,0x2830a0000000300,d11_0),(31,0x28000482828000,d11_1),(4,0x14005000c000030,d11_2),(7,0x801800000080,d11_3),(1,0x1400000109080a,d11_4),(12,0x101000,d11_5),(0,0x120242405,d11_6)]
set_option maxHeartbeats 8000000 in
private lemma modes_11_ok : checkModesOk5 l4_11 cands_11 modes_11 badCols_11 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_11_ok : checkVmCompatOk cands_11 0x3ff 0x3fc00 0x3fc0000 0x7ffffc000000 0x380001c0c0c00 0xc0000e0100003 0x3000070000100c 0x1fc000f800e0e070 0x20d0030901200000 0x43040c1020012000 0xcd21b42206440194 0xb44ad140480246a1 0xfabf6a84939b9b4a compat_11 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_11_ok : checkCandsComplete l4_11 cands_11 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_11_ok : checkAutsOk5 l4_11 cands_11 auts_11 orbs_11 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_11_nodup : cands_11.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_11_ok : chkMode_11 0 (0xffffffffffffffff - (0xffffffffffffffff &&& foldOrbsD1 orbs_11 0)) 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_0_ch0_ok : checkChG chkMode_11 compat_11 0 0x182114226612c102 0x440146204111862 0xd61024062411d30 (1 <<< 41) 0xdf6f94726effffff 6 d11_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_0_ch1_ok : checkChG chkMode_11 compat_11 0 0x182114226612c102 0x440146204111862 0xd61024062411d30 (1 <<< 41) 0xdd6d14726efffdff 6 d11_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_0_ch2_ok : checkChG chkMode_11 compat_11 0 0x182114226612c102 0x440146204111862 0xd61024062411d30 (1 <<< 41) 0xdd6114626673dd76 6 d11_0_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb11_0_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 41) 0xdf6f94726effffff d11_0 = true := by
  unfold d11_0; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb11_0_ch0_ok ?_
  rw [show peelCh 0xdf6f94726effffff d11_0_ch0 = 0xdd6d14726efffdff by decide]
  refine checkChG_append_of orb11_0_ch1_ok ?_
  rw [show peelCh 0xdd6d14726efffdff d11_0_ch1 = 0xdd6114626673dd76 by decide]
  exact orb11_0_ch2_ok
set_option maxHeartbeats 12000000 in
private lemma orb11_1_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 31) 0xfd70957b0feffcfd d11_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_2_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 4) 0xf054f5db7d3d7c0b d11_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_3_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 7) 0x781460fb717d7c4a d11_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_4_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 1) 0xfc1070e3716d7c04 d11_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_5_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 12) 0xfc0070e370746445 d11_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb11_6_ok : checkD1Cert chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 (1 <<< 0) 0xfc0070e330646444 d11_6 = true := by decide
private lemma orbs_11_ok : checkOrbsG5 chkMode_11 compat_11 0 0x352b604002426300 0xaa120805a80a140 0x2b8a54224dd28240 0xffffffffffffffff orbs_11 = true := by
  unfold orbs_11
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffff - (1 <<< 41)) &&& compat_11 41 = 0xdf6f94726effffff by decide]; exact orb11_0_ok
  rw [show 0xffffffffffffffff - (0xffffffffffffffff &&& 0x2830a0000000300) = 0xfd7cf5fffffffcff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfd7cf5fffffffcff - (1 <<< 31)) &&& compat_11 31 = 0xfd70957b0feffcfd by decide]; exact orb11_1_ok
  rw [show 0xfd7cf5fffffffcff - (0xfd7cf5fffffffcff &&& 0x28000482828000) = 0xfd54f5fb7d7d7cff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfd54f5fb7d7d7cff - (1 <<< 4)) &&& compat_11 4 = 0xf054f5db7d3d7c0b by decide]; exact orb11_2_ok
  rw [show 0xfd54f5fb7d7d7cff - (0xfd54f5fb7d7d7cff &&& 0x14005000c000030) = 0xfc14f0fb717d7ccf by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfc14f0fb717d7ccf - (1 <<< 7)) &&& compat_11 7 = 0x781460fb717d7c4a by decide]; exact orb11_3_ok
  rw [show 0xfc14f0fb717d7ccf - (0xfc14f0fb717d7ccf &&& 0x801800000080) = 0xfc1470e3717d7c4f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfc1470e3717d7c4f - (1 <<< 1)) &&& compat_11 1 = 0xfc1070e3716d7c04 by decide]; exact orb11_4_ok
  rw [show 0xfc1470e3717d7c4f - (0xfc1470e3717d7c4f &&& 0x1400000109080a) = 0xfc0070e370747445 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfc0070e370747445 - (1 <<< 12)) &&& compat_11 12 = 0xfc0070e370746445 by decide]; exact orb11_5_ok
  rw [show 0xfc0070e370747445 - (0xfc0070e370747445 &&& 0x101000) = 0xfc0070e370646445 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xfc0070e370646445 - (1 <<< 0)) &&& compat_11 0 = 0xfc0070e330646444 by decide]; exact orb11_6_ok
  rw [show 0xfc0070e370646445 - (0xfc0070e370646445 &&& 0x120242405) = 0xfc0070e250404040 by decide]
  rfl
private lemma solve_cls_11 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_11)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_11_ok vm_11_ok comp_11_ok auts_11_ok cands_11_nodup
    root_11_ok orbs_11_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7
private def l4_12 : List Nat := [0xf,0xf0,0x311,0x522,0xe04]
private def cands_12 : List Nat := [0x821,0x1021,0x441,0x841,0x1041,0x481,0x881,0x1081,0x1401,0x1801,0x812,0x1012,0x242,0x842,0x1042,0x282,0x882,0x1082,0x1202,0x1802,0x1014,0x1024,0x144,0x1044,0x184,0x1084,0x1104,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x1208,0x1408,0x1808,0x1410,0x1810,0x1220,0x1820,0x940,0x1140,0x1240,0x1440,0x1840,0x980,0x1180,0x1280,0x1480,0x1880,0x1900]
private def compat_12 (i : Nat) : Nat := (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7ff7ffff7ffffdb4 else (if i < 2 then 0x7ff3fffeffdffc6c else 0x7f7ffff7fffffec3)) else (if i < 5 then (if i < 4 then 0x7eefffefffffdda2 else 0x7e1fffdfff7fbc61) else (if i < 6 then 0x6ffffefffffffe1b else 0x5dfffdfffffefd16))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x43fffbfffdfdfc0d else 0x6f7ebffffffffc49) else (if i < 10 then 0x1ef57ffffff7fc24 else 0x7ffdffffeff6d3ff)) else (if i < 13 then (if i < 12 then 0x7ffcffffdfe1b3ff else 0x7fbffffbfffb0fff) else (if i < 14 then 0x7eefffeffff68bf7 else 0x7e1fffdfff7187ef)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0x77ffff7ffff86fff else 0x5dfffdfffff45bbf) else (if i < 18 then 0x43fffbfffdf0377f else 0x77bbdffffff127ff)) else (if i < 21 then (if i < 20 then 0x1ef57ffffff091ff else 0x7ffcffffd94ff7ff) else (if i < 22 then 0x7ff3fffef94ffffd else 0x7fcffffdfa3fffff))) else (if i < 27 then (if i < 25 then (if i < 24 then 0x7e1fffdff90fbfef else 0x79ffffbff8bfffff) else (if i < 26 then 0x43fffbfff84dff7f else 0x3bdfeffff80fffff)) else (if i < 29 then (if i < 28 then 0x7ffebef7c7ffffff else 0x7ffd75ef47fffbff) else (if i < 30 then 0x7ffc0bdec7eff7ff else 0x7ffbdf7a3fffffff))))) else (if i < 47 then (if i < 39 then (if i < 35 then (if i < 33 then (if i < 32 then 0x7ff775ee2ffffffe else 0x7ff30bde1fdffffd) else (if i < 34 then 0x7fcfe781ffbfffff else 0x7fbfdf41bfffefff)) else (if i < 37 then (if i < 36 then 0x7f7fbec1f7fffffb else 0x7eef75c16fffdff7) else (if i < 38 then 0x7e1f0bc0df7fbfef else 0x79ffe03dfeffffff))) else (if i < 43 then (if i < 41 then (if i < 40 then 0x77ffd83bbfff7fff else 0x6fffb837f7ffffdf) else (if i < 42 then 0x5dff702f6ffeffbf else 0x43ff081eddfdff7f)) else (if i < 45 then (if i < 44 then 0x3def65ad6fffffff else 0x3bdf039cdbffffff) else (if i < 46 then 0x77bb0b5a9ffbffff else 0x6f7e0ad6d7fffeff)))) else (if i < 55 then (if i < 51 then (if i < 49 then (if i < 48 then 0x1ef501ce4ff7fdff else 0x6f7cbfffd7eff6ff) else (if i < 50 then 0x1ef47fffcfe7f1ff else 0x77b3dffebfdbfffd)) else (if i < 53 then (if i < 52 then 0x1ef17ffe7fd7fdfc else 0x3ccff7edffbfdff7) else (if i < 54 then 0x3a0fefddfb3fbfef else 0x761bdfdbff7bafef))) else (if i < 59 then (if i < 57 then (if i < 56 then 0x6e1ebfd7ff7fbeeb else 0x1e057fcfff779de7) else (if i < 58 then 0x19eff5bffefeffbf else 0x1dfebbff8fdff7f)) else (if i < 61 then (if i < 60 then 0x43bbdb7ffdf97f7f else 0x437ebafffdfdfe5f) else (if i < 62 then 0xf579fffdf4fd3f else 0x18c567fffbf7fdff))))))
private def modes_12 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,1],[0,1,2,3,4]]
private def badCols_12 : List (List Nat) := [[0x3fffffffffffffff,0x4e7738c67d549fff,0x56bd594bcd6ffd27,0x7bdfeb9cdffdb76d,0x0,0x0,0x0],[0xffffffffffff,0x7fffefffffffffff,0x4e7738c67d549fff,0x56bd594bcd6ffd27,0x0,0x0,0x0],[0xffffffffffff,0x3fff07fffbf3fcff,0x4e7738c67d549fff,0x56bd594bcd6ffd27,0x7bdfeb9cdffdb76d,0x0,0x0]]
private def auts_12 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[1,0,2,3,5,4,6,7,8,10,9,11,12],[1,0,2,3,5,4,7,6,8,10,9,11,12],[9,10,2,11,4,5,6,7,8,0,1,3,12],[9,10,2,11,4,5,7,6,8,0,1,3,12],[10,9,2,11,5,4,6,7,8,1,0,3,12],[10,9,2,11,5,4,7,6,8,1,0,3,12]]
private def chkMode_12 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0xffc00 0x7f00000 0xfffff8000000 0x3000038100c00 0xc0001c0200003 0x1f0003e00c0701c 0x3e0007c0030380e0 0x4630184205400000 0x844208440049000 0x1081410808000124 0x631a8a1090092649 0x7deff42126be4b92 badCols_12 m U b0 b1 b2
private def c12_0 : Cert := .ds 0x3dcc72ac5d [(42,.s 1 0x40441000808 0x4000ce12049 0x8044dc09941 [(50,.c 1 0x100080000009108 0x12004000cc12048 0x20080c0dc19941),(51,.ds 0x1af [(54,.s 2 0x8080808008148 0x40045402048 0x800084d408800 [(16,.dc 0x31887)]),(35,.c 0 0x20040044c12800 0x8000801000848 0x28080845c19100)]),(35,.dc 0x15e474f73147e1985d11805)]),(39,.ds 0x75dc14f8df2d806 [(32,.ds 0x103 [(12,.ds 0x19c1c [(35,.s 0 0x2000000902410840 0x500008005800809 0x400080105411149 [(53,.dc 0x1af)])]),(35,.dc 0x7adb16a53c414bc17836)]),(50,.ds 0x1eb [(56,.c 0 0x80800000900 0x104008000410840 0x40408000f411141),(12,.ds 0x67 [(3,.ds 0x1c [(37,.dc 0x12b)])])]),(12,.ds 0x67 [(3,.ds 0x1c [(37,.c 1 0xa000400800 0x40000200f210008 0x40008800f401908)])])]),(32,.s 2 0x400080c07000149 0x160010108812048 0x560010c0f800801 [(12,.ds 0x66 [(22,.c 0 0x90800001900 0x2100000100410840 0xc0008010a411149),(35,.ds 0x1ef77dc16a51f [(23,.c 0 0x80100011900 0x2800000800800840 0x2c00080801001109)])]),(22,.s 1 0x40010400400841 0x2c40000d0a012040 0x2c0009080a408901 [(3,.c 0 0x2c0000090a010008 0x40010500400800 0xc0009000a408908)]),(15,.s 2 0x2000080500008148 0x2400010c0f800041 0x40000090f008809 [(13,.c 0 0x8010000a900 0x2060010400800840 0x46009080f808101)])]),(50,.ds 0x7add7 [(22,.s 1 0xc02000849 0x401000a412008 0x4090c08409941 [(56,.c 0 0x100090000009900 0x4000400410840 0x40408080a419101),(37,.c 0 0x400082000019100 0x240401000a002008 0x409000840b949)]),(12,.c 2 0x400082007801141 0x2004012808810048 0x40401000f001809),(15,.ds 0x7e [(0,.dc 0x7b1c350d2e47cdf1ac06),(40,.dc 0x1ec50d2e)]),(0,.c 2 0x2400080c0f000101 0x2120012402812000 0x42000280d810801)]),(51,.ds 0x19b50cb62187e [(12,.ds 0xf637c67 [(3,.ds 0x1c [(37,.c 0 0x400002045010800 0x80801000a400808 0x40809004d401100)])])]),(22,.s 1 0x40212400400841 0x2c40202c0a212040 0x2c0009080a409901 [(3,.c 0 0xc0001080a200808 0x2040202440410800 0x2c0008004a419108),(30,.c 0 0x9000020b900 0x2140002040410840 0x2c0008084a419141)]),(12,.ds 0x19c07 [(3,.s 1 0x2800000043000808 0x280001280ea10000 0x9004da01908 [(45,.c 2 0x280007001108 0x2000210808a10008 0x1000fa01800)]),(30,.c 2 0x10008200f801101 0x120012840a10040 0x2000004f011841)]),(15,.dc 0x75dc150cd61f806),(0,.ds 0x6 [(56,.dc 0x771d770517)])]
private def c12_1 : Cert := .s 0 0xc2902029100 0x6204a508804041 0x6428004980f149 [(59,.s 0 0x2002541216000 0x82000200cc04049 0x2208044dc01141 [(35,.ds 0x11e [(30,.c 1 0x800000041002108 0x800080800215008 0x20080045c07141)]),(40,.ds 0x147 [(6,.c 2 0x2080405003100 0x2010540e00040 0x20002145407040)])]),(58,.ds 0x751052a882 [(37,.dc 0x1d565d423dcdd2dc871a805),(40,.ds 0x142 [(16,.ds 0x2d485 [(3,.dc 0x1965b95f418f62e8671141e)]),(22,.ds 0x2d46a [(3,.c 0 0x404010100204008 0x442200440400000 0x6080140609108)])]),(22,.ds 0xb5 [(13,.c 1 0x2088400008100 0x2208540602040 0x400280848408141),(3,.ds 0x6596e57d063d8851f4671141e [(27,.ds 0x5bd5d41cf7378b72b8871c865 [(54,.dc 0x1b663c1b)])])])]),(26,.ds 0x35482 [(45,.dc 0x5bd4537474),(40,.c 1 0x40082400009140 0x44002540036040 0x409014401b109),(50,.s 0 0x40004026049 0x6008c08034000 0x408080c019149 [(37,.dc 0x4a86f)])]),(21,.ds 0x2a882 [(17,.ds 0x5088c [(37,.dc 0x18f4fd2b3dcdd2dc6a0cc05),(22,.c 1 0x40280400001140 0x40218c40202048 0x88048423109)]),(40,.c 0 0x2008000021f100 0x62202441404040 0x2090041409109),(22,.ds 0xb5 [(13,.c 0 0xc000020a100 0x4224a440400000 0x2088848408141),(3,.s 0 0x2002c40214000 0x24a008404008 0x2080448409100 [(54,.dc 0x6dd8b57d544f4f5378b51f81e)])])]),(40,.ds 0x147 [(16,.c 2 0x40080403001109 0x4210142c14008 0x64202541411001),(6,.s 0 0x22012002c04000 0x64202541006040 0x609014140b100 [(17,.c 0 0x4210141422000 0x62002400820040 0x64282141c01140)]),(22,.c 1 0x40282400009100 0x44212540406000 0x4080142429109)]),(22,.ds 0x2d485 [(13,.c 1 0x282400008140 0x224a540402040 0x208884a428101),(3,.ds 0x6596e57cf61f4671141e [(27,.s 0 0x4210a024008 0x6208440414000 0x428004a439108 [(54,.dc 0x1b757d043d4ca2d48a2147e)])])]),(16,.ds 0x82 [(25,.c 2 0x208840a001101 0x220ad40010008 0x2020014a005009)])]
private def c12_2 : Cert := .ds 0x1eb [(58,.s 0 0x104012020496400 0x400002028900049 0x404080008419509 [(34,.c 0 0x500010400096500 0x404080020100048 0x4080408c18501),(35,.c 0 0x500080000087100 0x404000820110448 0x4088800c19501),(39,.ds 0x13b [(6,.dc 0xde15c36)])]),(15,.s 2 0x2008002cd08149 0x4010821186448 0x2404280dc08401 [(25,.dc 0x70dad645173b8cf),(34,.ds 0x450ed [(3,.ds 0x1f [(10,.s 0 0x2024050008404000 0x20000425104408 0x409040d408500 [(23,.dc 0xba)])])])]),(22,.s 0 0x10005282a0a6001 0x4042020510448 0x408080a431501 [(61,.s 0 0x2004012800006400 0xa428504001 0x4090028403501 [(3,.dc 0x15f4f5153acde2d8671541b)]),(34,.dc 0x44c1e),(39,.ds 0x13b [(6,.c 0 0x1040008080a6000 0x82022121040 0x408880a501500)])]),(24,.ds 0x1c74f92d37cc729006 [(10,.s 2 0x8ac01100508 0x100018028905049 0x42c29021441 [(53,.s 0 0x2024040801020400 0x20008428100049 0x4080829001549 [(40,.dc 0x19757d45458eb1183306c05)]),(61,.c 1 0x88400101100 0x401ac00904400 0x4090829001509)]),(12,.dc 0x7186707007)]),(39,.s 0 0x202000280e8b4001 0x24082020104048 0x408800e802501 [(56,.c 1 0x8020100540 0x4080820130040 0x408800e001501),(12,.c 2 0x8002e101149 0x20000088209b0448 0x2000a00e801401)]),(12,.ds 0x4b46707007 [(10,.ds 0xdf29056 [(56,.dc 0x70d1e3b08d)])]),(10,.ds 0x12d45ca415c1c [(0,.dc 0x1e97059747d14358cc1cc06)]),(0,.c 2 0x2009000e900101 0x2100000c029b6000 0x2020052c2c030001)]
private def c12_3 : Cert := .ds 0xf7 [(59,.s 0 0x808092800004000 0x2000202cd14048 0x82008004dc12500 [(34,.c 1 0x2000002cd10048 0x800090020106048 0x82008040dc10500),(12,.c 0 0x2801282c810040 0x800082020101008 0x2008004dd11540)]),(58,.s 0 0x8212860410400 0x40000a428102008 0x40028004841b508 [(54,.c 0 0x408010808418000 0x440080020100048 0x4008804841a500),(23,.ds 0x458bb [(6,.dc 0x4f833)]),(14,.c 2 0x288460100548 0x8010828518048 0x20844841c400),(6,.dc 0x4f833)]),(39,.s 0 0x2000a004c16400 0x28002829104048 0x808880dc01500 [(25,.c 0 0x28002828414040 0x60082002005008 0x40088028413540),(54,.c 1 0x2d500048 0x40080820130048 0x4008800d402500),(17,.c 2 0x88024d00548 0x829123048 0x2000a00dc03400)]),(15,.ds 0x1432d87e [(14,.s 0 0x801080d404000 0x200460104448 0x28044d408500 [(25,.dc 0x16b57d153d4cf1f855),(42,.dc 0x57d54454f53147e1dc55)]),(24,.s 0 0x8092800108000 0x60242028800048 0x6008004990a540 [(34,.dc 0x1ac6795f54915378a31a833)]),(10,.s 2 0x80446100548 0x8010808d08048 0x4246ec08400 [(45,.c 0 0x2801080cc08000 0x280002100048 0x2008000ed08500)])]),(12,.s 0 0x80d2822101000 0x2024202c810048 0x2008004fd11500 [(17,.ds 0x3ac8c [(37,.dc 0x4ac1f)])]),(24,.s 2 0x280441100548 0x60010808934048 0x60252469804400 [(13,.dc 0x4506e)]),(22,.ds 0xb6 [(14,.c 0 0x8010808404040 0x2c0022104008 0x8044a510540),(10,.c 0 0x8050828020048 0x402c2402120000 0x8006a500548)]),(10,.s 2 0x280466000548 0x8212828804048 0x8050c4e020400 [(20,.dc 0x5b8a4)])]
private def c12_4 : Cert := .s 2 0x160292408804140 0x40202c063b2048 0x12005012eb06008 [(18,.s 2 0x8000a940149 0x47f12400 0x4216d440449 [(53,.ds 0x1af4fd14 [(40,.dc 0x1ad5191740cec33c34),(35,.ds 0x478c60d01c [(25,.dc 0x6b93e46ccb248871bc47)]),(24,.dc 0x31834)]),(58,.ds 0x1d74f117 [(35,.dc 0x7553f479033b0bf0d01c),(40,.ds 0x518b60d01c [(23,.dc 0x450bb1bc1e)]),(22,.dc 0x2d81c)]),(39,.s 2 0x88006d00508 0x80a352049 0xa92cc40441 [(24,.dc 0x31c34)]),(40,.ds 0x50d142fc87 [(24,.dc 0x31834)]),(34,.dc 0x450cb318bf21c34),(35,.dc 0x478ec32cc62fc870d01c)]),(11,c12_0),(49,c12_1),(50,c12_2),(51,c12_3),(39,.s 0 0x20000829223b1000 0x16000a128804049 0x6008000bb07541 [(26,.dc 0x1b635c76),(58,.s 2 0x140088000b02108 0x140000808895041 0xa128307049 [(10,.s 0 0x100082120b05000 0x400002928000049 0x400088808701501 [(54,.dc 0x1b34681f)]),(22,.ds 0xb7 [(14,.c 0 0x80100214100 0x400008800104008 0x400080828400141),(12,.c 2 0x400080028101149 0x8820790048 0x40000a108481001)])]),(22,.ds 0xb5 [(13,.c 0 0x2000008922022100 0x40082120300000 0x88008702141)])]),(15,.s 0 0x1000d2120b8e000 0x400242d26000049 0x400080c47f08501 [(53,.ds 0x7a9af51d1a44cdf3286d [(3,.ds 0x115 [(19,.dc 0x1ae57d53508eb378cf2bca7)]),(19,.c 0 0x50d41080100 0x2c0122300040 0x2008044b308101)]),(54,.ds 0x6ccdf [(61,.ds 0x7a9474681f [(13,.dc 0x2dc6d)]),(3,.dc 0x4681f)]),(61,.ds 0x1eb44cdf [(45,.c 0 0x2000000801006500 0x28000030c008 0x9000df0a501),(3,.ds 0x1f [(35,.c 0 0x2000000804a04400 0x161504008 0x80145e08500)])]),(27,.dc 0x11337c1f)]),(12,.s 0 0x20000c29223b1000 0x2025212c800049 0x2009004ff01501 [(58,.ds 0x1d77094247c85 [(23,.c 0 0x10940090500 0x280120800048 0x400080048811501)]),(56,.ds 0x1c3 [(45,.c 0 0x100010000430500 0x280000321040 0x8080f711501),(59,.s 1 0x800000828100041 0x165710440 0x80008084d401501 [(40,.dc 0x77d5f514f6354c62d85611805)]),(6,.c 0 0x10005080e220000 0x40161520440 0x8094f601500)]),(59,.ds 0x1db [(6,.dc 0x50837)])]),(10,.s 2 0x80045500548 0x2c0001080ab20048 0x2c0004296f420400 [(45,.ds 0x5b8d731c8d1d407 [(61,.dc 0x7a5ad)]),(14,.ds 0x7a5d97454746ccb1dc07 [(34,.dc 0x14345cec378cf2bc7315c06)]),(34,.ds 0x114 [(3,.c 2 0x80427100508 0x20010128f00008 0x2005040fc20400),(0,.ds 0x7 [(61,.dc 0x7a5af)])]),(0,.ds 0x7 [(61,.c 0 0x2000000961000500 0x40082120b00000 0x2009004d700501)])]),(30,.ds 0xf7 [(21,.s 2 0x100082061082140 0x60012828214041 0x5600500490a6001 [(3,.c 2 0x20000c00284b0108 0x400050861200008 0x24200020494b4000),(22,.s 2 0x140082028400141 0x140012840292000 0x684b6041 [(42,.dc 0x15520c77)])]),(22,.c 2 0xc0008082a120149 0x2000010060596048 0x2c0004284a430001),(24,.dc 0x1eb71db14b4ec31ca407006),(0,.dc 0x71006)]),(24,.ds 0x1c731c06 [(20,.ds 0x1b64b4a4 [(45,.dc 0x7056f)]),(21,.ds 0xab [(17,.dc 0x1c13bc8d),(19,.c 0 0x12c21080100 0x8002c2020200008 0x60080409200141)])]),(22,.ds 0x2d806 [(56,.c 0 0x100050120410100 0x2c0520300040 0xc0008080a730101),(14,.ds 0x5514347d173b0861cc3607007 [(21,.dc 0x21c06)])]),(0,.ds 0x6 [(56,.c 0 0x100090100000100 0x240524310000 0xc00080c0e330101)])]
private def c12_5 : Cert := .s 0 0x10210c0002120800 0x20600521003040 0xd490929303802 [(59,.s 0 0x28410920201040 0x22000441182400 0x800480161083444 [(11,.s 0 0x820410808002000 0x20000441000844 0x800080849201806 [(32,.dc 0x7754747d023186e19815),(51,.c 0 0x28410808003000 0x820080400000040 0x800480049003804)]),(48,.ds 0x1de61cad26865158330580d [(32,.dc 0x77d865791f414c51a86615415)]),(27,.c 0 0x28000108203002 0x820080400100040 0x802080049083406),(1,.dc 0x63d725791d45ceb1a8550cc0e)]),(49,.s 0 0x102044080a020040 0x26208541000004 0x4680949209046 [(40,.s 0 0x2201000020b000 0x24200501000042 0x6080103029006 [(30,.dc 0x1af6355e51cf5328c52300e)]),(13,.ds 0x6a [(17,.ds 0x2a88d [(1,.c 0 0x20400809002002 0x20280400020040 0x2088849020006)])])]),(39,.s 0 0x20408100082c04 0x2c000828300042 0x100c08880a2a0c06 [(48,.ds 0x614c72a865 [(25,.c 0 0x21080802001000 0x24000100002442 0xd088100083406),(17,.c 0 0x21080800021000 0x24000101002442 0xd088101203406)]),(24,.ds 0xc7 [(21,.c 0 0x20400829203000 0x1020080000020040 0x10004880290a3c04),(12,.ds 0x65 [(17,.dc 0x19a5d93b3b8de198570d815)])]),(12,.ds 0x65 [(17,.dc 0x669764ecee378aa198570d815)])]),(19,.s 0 0x20050928080040 0x4240563100004 0x24280049209046 [(46,.c 0 0x20400000089000 0x24080400300042 0x4480043209006),(48,.c 0 0x20090800289002 0x21040402000040 0x5280541209046),(60,.s 0 0x24200941080004 0x1020000420101040 0x1004280541209006 [(27,.c 0 0x20000008289002 0x1020080400100040 0x1004280149209006)])]),(30,.s 0 0x10004c000022b802 0x20010028120840 0x2009004b209406 [(48,.ds 0x6b19f6194247caf1fc0f [(17,.c 0 0x9010801203002 0x20000040000442 0x21080041023404)]),(35,.dc 0x1ad67d1f328c7),(51,.dc 0x6b19e57d42378cf23c5d)]),(15,.ds 0x7e [(11,.s 1 0x200c08208040 0x100c650501002042 0xc080909208806 [(25,.c 0 0xc410908002802 0x20200400008840 0x2c09080a008006)]),(10,.ds 0x57 [(29,.dc 0x1173ac16),(2,.ds 0x16 [(48,.dc 0x67d47414c52bc550540f)])]),(2,.c 0 0x102145002800a000 0x2c200501000042 0xd08012b308006)]),(10,.s 1 0xc010828300042 0x10010c0022121040 0xd690909201402 [(34,.s 0 0x10200d0002020004 0x21400429100040 0x548012b220406 [(51,.dc 0x1e566955)]),(2,.ds 0x15 [(46,.c 0 0x28400001001002 0x20080002120040 0xc080003221406)])]),(2,.ds 0x16 [(48,.dc 0x147414c52bc660540f)])]
private def c12_6 : Cert := .ds 0x5e0b816 [(59,.s 0 0x28410908012203 0x82000004100080c 0x8090849201a2f [(34,.c 0 0x480100212824 0x820010008000808 0x28090409200227)]),(7,.s 1 0x80400209080 0x20410508012081 0x2009804820980d [(45,.s 0 0x2000000121280c 0x28210808000001 0x809080900188d [(15,.dc 0x5087f)]),(35,.s 0 0x28000801200809 0x24008140012000 0x4080141013889 [(15,.dc 0x19d57d1d408f61f46a0ec05)]),(24,.ds 0xc5 [(39,.c 0 0x24480100212004 0x20008000000888 0xc08800920180d)])]),(60,.s 0 0x2000014121280c 0x28208c08008203 0x1008080849009a0f [(50,.s 0 0x102000000801a800 0x8401001a09 0x24080409019005 [(35,.dc 0x799ad65d5e4f51f2087d19805)])]),(25,.s 0 0x20408540012800 0x2801080a00020b 0xc098c48000a27 [(45,.c 0 0x20080002002824 0x20200800018008 0x8090808019a27),(15,.c 0 0x20490000002824 0x24000542000008 0xc080948008a2f),(12,.ds 0x67 [(35,.c 0 0x20080802000820 0x24008140010208 0xc080140011823)])]),(30,.s 0 0x2048000021b002 0x2028050808000201 0x8090849209a0f [(5,.c 0 0x20480000213020 0x2020040041000808 0x8080849209a2b)]),(0,.s 0 0x24080100212024 0x20648008009000 0x4480c09209825 [(40,.dc 0x1eb6b56e57d4544cc62a85c),(61,.dc 0x7a9ad4691341cdd31c7d1bc5c)]),(15,.dc 0x1eb65d725494231c7d),(12,.s 0 0x20400901010804 0x242c8000200028 0xc090809201a26 [(61,.c 0 0x2020400101001000 0x2421880820000a 0x4490909201826)]),(24,.ds 0xc7 [(42,.c 0 0x2c000809212002 0x20040400000208 0xc0c080900082e)])]
private def c12_7 : Cert := .s 1 0x2820058002000081 0x28000401422924a4 0x21098040089425 [(17,.s 0 0x29010c01201001 0x24208140002628 0x5280541023425 [(1,.s 0 0x20010800020422 0x20844100000e 0x2109004100142c [(13,.dc 0x6bd8651cf63186e0b415)])]),(9,.ds 0x1d94f11f450cf31c561302e [(45,.s 0 0x20200000212424 0x20000803000200 0x1280803009424 [(40,.dc 0x50886)]),(42,.c 0 0x2108000021b000 0x20040c01000200 0x5080c41009624),(30,.ds 0xf6 [(40,.dc 0x50c86)])]),(1,.s 0 0x20000c01092402 0x282024804200000c 0x1288c4100940e [(40,.dc 0x14231c86),(5,.s 0 0x2021080000099000 0x820040c0300000a 0x1280c4100b422 [(39,.c 0 0x200000080309200a 0x1088000001002 0x21080003003428)])]),(45,.s 0 0x28210800092400 0x2021000003000089 0x1280001213429 [(2,.dc 0x7d19c15),(15,.dc 0x1f42e)]),(34,.s 0 0x20000501092400 0x2821040002008089 0x508040128842d [(51,.s 1 0x200104020004a0 0x80004040201208c 0x8210d000000842c [(24,.ds 0xc7 [(42,.c 0 0x2108000001a000 0x28040401000008 0x9080401008424),(59,.c 0 0x29010401000000 0x820000000012408 0x1080401012424)])]),(40,.c 0 0x24010100292404 0x2820080402008080 0x80508010121840d)]),(3,.s 0 0x24000941090008 0x28280500022010a0 0xd090141209028 [(39,.ds 0x1ea65d864ed07334650f41b [(10,.dc 0x66857)]),(10,.dc 0x19a19457)]),(35,.s 1 0x804040142012480 0x2828048802088081 0x2408814021b421 [(24,.ds 0xc6 [(16,.c 0 0x280808002000a0 0x824048140010000 0x50801410110a1)])]),(24,.ds 0xc7 [(5,.s 1 0x2804040141000400 0x282004800009a001 0x24088141209421 [(51,.dc 0x66d3c21c6e)])])]
private def c12_8 : Cert := .ds 0xa3 [(9,.s 0 0x20450808038000 0x4248541022600 0x2428014911a424 [(59,.ds 0x1dd6b0c628c871984e [(5,.dc 0x2082f)]),(60,.c 0 0x102008000010b000 0x20008c08010200 0x4280949119404),(12,.dc 0x19417)]),(15,.ds 0x7d0b805 [(40,.s 0 0xc210141082482 0x2020000400000083 0x2428014110a405 [(3,.dc 0x15c1e)]),(50,.s 0 0x10244c0000002024 0x2020000c01080480 0x408080118842d [(27,.ds 0xdf [(10,.dc 0x1ea57cdd314a71fc56)])]),(30,.s 0 0x1028000840082420 0x2020440009000089 0x100048004910a42d [(1,.ds 0x1ea06c0f [(46,.dc 0x1eb6b86a07c0c)])]),(2,.ds 0x6695d378c6294570ec1503806 [(60,.c 0 0x20200101082404 0x1020080400100000 0x1008280109008407)]),(10,.ds 0x15231c57 [(3,.ds 0x1b [(34,.c 1 0x10000800001000a8 0x20440108108008 0x10200804090084a2)])]),(24,.ds 0xc7 [(42,.dc 0x6b59f5511f45c6a06c0f)])]),(30,.ds 0x11a3dcc71945706c05 [(42,.c 0 0x20000040092424 0x200c0000101008 0x8080849101427),(46,.ds 0x5c8c527c6a0bc17 [(61,.c 1 0x8000010002c 0x20400040102408 0x20080041001427)]),(5,.dc 0x3142f),(2,.ds 0x17 [(13,.c 0 0x1020010040022004 0x2820080000100080 0x8080049120007)])]),(5,.ds 0x3148a1982e [(59,.c 0 0x20400500092420 0x820080000101008 0x8080c09181423),(10,.ds 0x57 [(0,.dc 0x1965d56e57d524186715805),(3,.ds 0x1b [(34,.c 2 0x20080400100420 0x2000440409120008 0x2040010900042a)])]),(0,.dc 0x1965d51a19405)]),(0,.ds 0x4686515c05 [(50,.ds 0x1975d4c7 [(42,.dc 0x15f5491e3149e2186a15816),(2,.ds 0x17 [(13,.dc 0x7bde265972508c523c6a0fc16)])]),(2,.ds 0x6b55431c8c0f016 [(60,.dc 0x79dac5b95f418c51a856),(12,.s 0 0x801001b0004 0x2820058100000480 0x20498009101405 [(45,.dc 0x1ea5ac3c)])]),(24,.ds 0xc5 [(40,.dc 0x1df5b95f418c62286e1583f)])]),(12,.ds 0x4686515c1b [(50,.c 0 0x10204d0000001080 0x20200080081b0008 0x20040808090b1484),(2,.ds 0x17 [(46,.c 0 0x2008400001081082 0x20008000110482 0x820480001031404),(24,.ds 0xc5 [(40,.c 0 0x20200800001b1000 0x828010000000082 0x8290101101406)])]),(24,.ds 0xc5 [(40,.c 0 0x20000800001b1082 0x80820010100008a 0x28090101101400)])]),(2,.ds 0x15c16 [(60,.c 0 0x28000008092002 0x1020088400100000 0x100c280109000406),(7,.c 0 0x28410108092000 0x20088400100080 0xc290009080484),(24,.ds 0xc5 [(40,.c 0 0x2c010101082402 0x2820200400030000 0x2004080501132406)])]),(10,.ds 0x15231c57 [(3,.ds 0x1b [(34,.ds 0x19f65d7251d15408df31455 [(61,.dc 0x6557657d4644d053781e)])])]),(24,.ds 0xc5 [(40,.dc 0x67d6d51d052286d0740f)])]
private def c12_9 : Cert := .s 1 0x28000c0002209002 0x28006409230b2008 0x2068016120b42a [(9,.ds 0x7653c4504c [(42,.c 0 0xc000021b000 0x4040c09000200 0x24080849009420),(25,.c 0 0x20400828019000 0x20088402000200 0x428016a00b420),(27,.c 0 0x82008010023a000 0x20008409001200 0x804280049029420)]),(39,.s 2 0x4088100202428 0x4088290b1009 0x24400129203421 [(1,.c 0 0x20004008290b200a 0x2088002001002 0x2048002b003428),(25,.ds 0xcb [(19,.c 0 0x24080800080020 0x20408120000008 0x448012a001021),(16,.c 0 0x2c400900010020 0x22088002001000 0xc08012a001029)])]),(49,.s 0 0x20440808038001 0x6240541022008 0x2428014920b029 [(59,.c 0 0x22400540012020 0x820080000201008 0x2080c49201023),(25,.c 0 0x24600940012020 0x22080400009002 0x428014a00b02b),(1,.c 0 0x20080800039002 0x20640009002008 0x248044900b022)]),(34,.s 1 0x800040403080408 0x82044010a01a009 0x24080409288421 [(17,.s 1 0x4080400200002 0x400429020009 0x448012920242b [(51,.c 0 0x28400009002000 0x20080020020008 0x8080409020420)]),(1,.c 0 0x2020080000098002 0x82044002b002008 0x48042900a422),(29,.ds 0xec3389b [(59,.c 0 0x20000000292420 0x820080020000008 0x808080401200421)])]),(0,.c 0 0x20242009400b2420 0x8200c0002209000 0x468016920b421),(27,.c 0 0x20200800002b9002 0x82804000b000008 0xc28014920b422)]
private def c12_10 : Cert := .s 0 0x38200800020b0080 0x22648520002208 0x180c6d092a22208a [(6,c12_5),(11,c12_6),(48,c12_7),(20,c12_8),(5,c12_9),(15,.s 0 0x102a410c01082200 0x2024240142000484 0xe280d41288606 [(29,.s 0 0x3020010442082080 0x2800082100020b 0x3008080c43208287 [(50,.c 0 0x24010801082404 0x3020080402000280 0x100408082300840d),(10,.ds 0x56 [(61,.dc 0x1ea51cc6)])]),(3,.ds 0x1f [(27,.ds 0x15244cde [(49,.dc 0x62cca31c3e),(10,.s 0 0x302004000a008008 0x24080400200082 0x428014920840a [(51,.dc 0x1e766953454cb)])]),(10,.c 0 0x28090800208002 0x3020440402000088 0x10046c014100840a)]),(27,.ds 0x15244cde [(49,.c 0 0x1004240143002086 0x2080400200082 0x24280149208005),(0,.ds 0x6 [(19,.s 0 0x10000c0102080080 0x4240541000004 0x102428004b008085 [(21,.dc 0x1e75ad5f3d8c62a89e0f016)])])]),(0,.ds 0x6 [(19,.c 0 0x24210941080004 0x20080402208080 0x10046c0141208005),(49,.ds 0x18b548ce [(7,.c 0 0x24210141202004 0x22080400000080 0x4680941008085)])])]),(0,.ds 0x1ad5511a3b0c715c05 [(30,.s 0 0x22000041292404 0x18200c0022020080 0x180249084b0a0485 [(61,.dc 0x7ad5e5091a3dced3146f19457),(12,.dc 0x46865)]),(50,.ds 0x19722866 [(46,.dc 0x6b1965d4cf314650fc16),(2,.ds 0x17 [(13,.c 0 0x10240d0000002004 0x2022008402020080 0x200408002b020085)])]),(21,.s 0 0x1820090000222080 0x20208c00090404 0x18004808290b1485 [(42,.dc 0x18f54d1720816),(61,.dc 0x7a947468ae1bc16),(49,.c 0 0x22000801212004 0x1820288400020080 0x1802490809021085)]),(12,.ds 0x22866 [(59,.c 0 0x20010900090404 0x822080020000000 0x800480109011405),(2,.ds 0x17 [(46,.dc 0x1eb5c93d27c8c)])]),(2,.ds 0x16 [(60,.dc 0x1e76b16e57d063b4c51a856),(7,.dc 0x639725ad5f408c62786a1583f)])]),(30,.s 0 0x28010840290404 0x2022400029002208 0x180048006b0b248c [(42,.c 0 0x20080000293000 0x2804080800020a 0xa080849201606),(1,.ds 0x17219c0f [(29,.c 0 0x20200108000b3002 0x1820080020000008 0x1800090043003406),(3,.c 0 0x1020490000001002 0x282000080a030008 0x20020808490b1402)]),(12,.ds 0x67 [(3,.s 1 0x20000060010408 0x18000908220a0088 0x182048004b031480 [(21,.ds 0xab [(19,.c 0 0x1020010840080080 0x820080000200008 0x1000480069201080)])])])]),(10,.ds 0x66855 [(27,.s 0 0x2028040008201002 0x1820088402020280 0x180c28010b221486 [(3,.ds 0x1b [(34,.c 0 0x2c000108200008 0x38200c0002020080 0x100408040902040a)])]),(2,.s 0 0x1008000521021202 0x2820058122000480 0x2c098401201606 [(45,.dc 0x7a96b3283c),(46,.dc 0x5c88c)]),(24,.ds 0xc7 [(42,.dc 0x19f65d52454c52bc6606c0f),(12,.s 1 0x408121001208 0x3808088000020288 0x1804490921221482 [(45,.dc 0x5b04e)])]),(12,.s 0 0x2028440120001000 0x1820088002020288 0x18044d0922221482 [(45,.dc 0x5ac4e)])]),(2,.ds 0x16 [(7,.ds 0x19a575423788719815 [(24,.ds 0xc7 [(16,.dc 0x1765b55f414ee318aa2143f)])]),(60,.c 0 0x1020080000093000 0x2e008408200202 0x100c280129201006),(12,.ds 0x65 [(50,.c 0 0x20204000290b1000 0x22058002000200 0x6498029001204),(24,.ds 0xc7 [(42,.dc 0x1af6795d550de318660540e)])]),(24,.ds 0xc7 [(42,.dc 0x1af6795d550de3186a0540e)])]),(12,.ds 0x46865 [(50,.ds 0x1975d55537cc7 [(29,.dc 0x1473b4c5)]),(24,.ds 0xc7 [(42,.dc 0x63d5313c1b)])]),(24,.ds 0xc7 [(42,.dc 0xc52b86a)])]
private def c12_11 : Cert := .s 1 0x20002801204a 0x18220a460884c48 0x308844819bc02 [(42,.ds 0x5502f [(2,.s 1 0x2000441180c44 0x400c0400906040 0x42080049c9cc06 [(56,.ds 0x61c67 [(26,.c 0 0x100040008009002 0x10c0400000840 0x108004c019c06)]),(12,.c 0 0x10c0000101002 0xcc10042 0x308004dd91c04),(26,.ds 0x6d1893585f [(19,.c 0 0x40008088002 0x410c0400000040 0x108004c008006)])]),(26,.ds 0x1b9478d726c6b [(11,.c 0 0x800c0800019002 0x14004000c002008 0x8044c00b86a),(49,.dc 0x18e47d163d8df21c370b80d),(6,.ds 0x37 [(10,.c 0 0x1810c000000d000 0x40040c08000042 0x108084c009402)])]),(35,.ds 0x478b7 [(13,.c 0 0x10c000010a002 0x42000801800802 0x3080841508860),(6,.c 0 0x1010c000018d000 0x40040800800042 0x3080841509c02),(24,.c 0 0x1080800199002 0x2040041000c0a 0x14308004190dc20)]),(6,.c 0 0x1810c000090d000 0x40040408002042 0x308004958bc02),(22,.dc 0x1b92d86b),(24,.ds 0xc6 [(16,.c 0 0x1c0000009814002 0x10c000000100a 0x143080449105820)])]),(17,.ds 0x189604d73188d19815 [(46,.s 1 0x8000012004c 0x400044d02468 0x80445c21426 [(49,.ds 0x4f037 [(54,.s 0 0x40400000002062 0x2008045400002 0x40080045420064 [(3,.dc 0x1b55dcf6358c62d88a0b41f)])]),(39,.ds 0x13c [(6,.c 0 0x100080000023002 0x40400001c20440 0x488005501406)])]),(35,.s 1 0x280020900068 0x208864420448 0x88045d03422 [(56,.c 0 0x845420402 0x101088000101002 0x1280065501460),(54,.dc 0x6d8a4)]),(54,.s 1 0x8002010006c 0x3000061520048 0x3098041402426 [(26,.dc 0x6dd896055f4f8f6374d61582f),(27,.dc 0x4fcdd31457)]),(20,.ds 0x5bca4 [(5,.c 0 0x180002009022008 0x88400121002 0x28004940342a),(40,.c 1 0x20244002004c 0x292400103040 0x8004152140e),(22,.ds 0xb7 [(34,.c 0 0x100000008422002 0x400120448 0x80080408400406)])]),(40,.ds 0x518c7 [(22,.ds 0xb7 [(34,.c 0 0x100010000422402 0x3000420020048 0x8108002040044e)])]),(5,.ds 0x2f [(22,.c 0 0x181002028022008 0x288400021002 0x308006840342a),(39,.c 0 0x181002029820008 0x2088000021002 0x108002d00342a)]),(22,.ds 0xb7 [(34,.c 0 0x100000000422402 0x3000428020048 0x8108002840044e)])]),(46,.s 1 0x47d00000 0x400002992c24 0x80045489c26 [(14,.s 1 0x80000104068 0x40004711044c 0x8804740c426 [(49,.ds 0x4501f [(59,.s 0 0x80040000001000e 0x2000445400002 0x80008004540402c [(6,.dc 0x1dd5dcf6358c62d8720dc15)])]),(34,.ds 0x114 [(3,.c 0 0x200008000001c002 0x800400003404408 0x480405508422)])]),(54,.s 0 0x2400041092c06 0x800450804a 0x42088045488c24 [(61,.c 0 0x400041402c02 0x2040080000000022 0x40088045508c2c),(25,.dc 0x6dd3e32cb61f4370bc15)]),(59,.s 0 0x2400040492c22 0x40510104a 0x802080445481c24 [(56,.dc 0x70d163dcd62dca61985f15c36),(23,.c 0 0x400400013062 0x80008000080000a 0x2080441881c64)]),(34,.ds 0x450c72f8560b81f [(19,.c 0 0x400000480022 0x80400908042 0x80007d8802c),(6,.dc 0x5791735ccf2f0b5178570d016)]),(39,.s 1 0x180c6c 0x408004d12048 0x88004c81c26 [(25,.c 0 0x80002093002 0x10040800040004a 0x2480002401c64),(24,.c 0 0x2000400000013042 0x10008800090002a 0x2002080001981c64)]),(6,.dc 0x338b70d016),(3,.dc 0x31cbe0b81c)]),(25,.s 1 0x2208460000c48 0x29002208604c 0x208844a418c06 [(37,.ds 0x12c19c16 [(3,.s 0 0x200a010002 0x2008040480c2a 0x308004a489c20 [(40,.dc 0x51cf6)]),(5,.c 0 0x1082000019002 0x800a002002 0x308004a48bc20)]),(35,.ds 0x11d2d867 [(48,.s 0 0x1000802418002 0x20804008244a 0x4108804049f420 [(56,.dc 0x70d6d5793b3d4b521c6615437)]),(5,.c 1 0x40280020005028 0x208062482c08 0x4008884049dc22)]),(12,.ds 0x1c319c16 [(5,.c 0 0x181000028010002 0x28800200100a 0x308006a491c20)]),(48,.ds 0x186 [(5,.c 0 0x10100000049e002 0x20844200040a 0x41288440418420),(10,.c 0 0x100018040404402 0x41280400008042 0x108804240840c)]),(5,.dc 0x63d5e4fd173dccb27c7615c2e)]),(54,.s 1 0x40080020100068 0x3000061592848 0x43090849400822 [(10,.s 1 0x40008044400440 0x41010829000048 0x108806d40840a [(5,.c 0 0x2001000828008002 0x804550040a 0x4108006d408420),(2,.ds 0x2dc16 [(20,.c 0 0x1000018040400402 0x2040000009000042 0x40088049508404)]),(20,.dc 0x1b72901c)]),(2,.ds 0x6d15d50cf63bcd6298861f416 [(27,.dc 0x6393e37cd720c5e),(39,.dc 0x4f883)]),(26,.s 0 0x3000080020090820 0x40010828000842 0x100009884c00202a [(48,.dc 0x1864fd1a1f86f0d42d07c0c),(49,.c 0 0x100001080c01a002 0x200804000004a 0x4208884c018020),(15,.dc 0x7951a35c7e1bc2d07c0e)]),(39,.dc 0x4fcc5),(15,.dc 0x50c7d)]),(40,.ds 0x518c7 [(16,.s 0 0x100012444914000 0x803202021400808 0x3080465511802 [(55,.c 1 0x802200021400808 0x800210444110008 0x2080465511802),(2,.c 1 0x202444110004 0x103212421c04800 0x3080065511806)]),(26,.ds 0x18750cf63589b1ac560580d [(37,.ds 0x12c [(3,.c 0 0x2000082000089002 0x803002040000808 0x3090044009c02)]),(55,.dc 0x18e51d1635c9e1bc5e)]),(22,.ds 0xb6 [(13,.dc 0x6f5874b0a71ac15),(2,.ds 0x17 [(34,.c 0 0x102010000484c02 0x2001000420100042 0x803080020508c04)])]),(2,.c 1 0x2202441080c44 0x101212420906040 0x308006118bc06)]),(35,.ds 0x478b7 [(13,.ds 0x61cc62f46b [(26,.dc 0x11b3586e0b80d),(5,.c 0 0x2800080800008002 0x3008021d00802 0x80328006140a820)]),(26,.ds 0x1873589b1580d [(5,.ds 0x771c14f11b3d8ef20c2e [(14,.c 0 0x200008080001c002 0x803208020004008 0x3080064008422)])]),(24,.ds 0xc6 [(16,.ds 0x18729c831d42d [(56,.c 0 0x100000841010002 0x801208020100802 0x1101080061101820)]),(5,.ds 0x2f [(39,.c 0 0x2002000801080c02 0x10100802010100a 0x3080021905c20)])]),(5,.ds 0x2f [(39,.c 0 0x2001000820191002 0x10008800080400a 0x3080020d05c20)])]),(26,.ds 0x3580d [(48,.s 1 0x20a44400004c 0x10128240008d040 0x108804401b40e [(5,.c 0 0x10108200000d002 0x280020844009000a 0x200108044409b420)]),(5,.ds 0x2f [(39,.ds 0x13c [(29,.c 0 0x2000080000095002 0x18000802000000a 0x180088004007420)])]),(2,.ds 0x17 [(34,.ds 0x114 [(29,.dc 0xef26c56)])])]),(2,.ds 0x17 [(34,.s 1 0x80000908044 0x103000021c86840 0x3080421518c06 [(27,.c 1 0x2000401000c44 0x100080400986040 0x2080009d18c06)]),(22,.dc 0x12c2d86b),(24,.ds 0xc6 [(16,.s 1 0x102208040010004 0x10308a000904800 0x1280049111806 [(29,.c 0 0x1100080000805002 0x800008020010002 0x1000080061011004)])])]),(5,.ds 0x2f [(39,.s 1 0x80020105028 0x8200a020d90c08 0x2088009487c22 [(48,.c 0 0x2000002001494402 0x10100a000007008 0x1080001c03422)]),(22,.ds 0xb6 [(13,.dc 0x6f52c29c6b)]),(24,.ds 0xc6 [(16,.c 0 0x183002441804802 0x80020002801000a 0x3080469111820)])]),(24,.ds 0xc6 [(16,.c 1 0x3208460100808 0x180202029814008 0x103088449105802)]),(22,.ds 0xb6 [(13,.dc 0x6f52c29c6b)])]
private def c12_12 : Cert := .ds 0x55d45374d5 [(59,.s 2 0x8004401064c 0x800010808086249 0x80000296c010405 [(4,.s 1 0x2000440080410 0x480100013030 0x2090c4c081421 [(29,.s 0 0x8090800081030 0x800000020000051 0x800080044013421 [(34,.dc 0x19d57d46454d62086a15805)]),(51,.c 0 0x8410808011010 0x800080400000050 0x80809004c003420),(6,.ds 0x35 [(40,.c 0 0x10104003010 0x800080000000050 0x802090444083400)])]),(46,.s 1 0x80008000000024c 0x400000017249 0x800080444005425 [(19,.dc 0xf727c650bc05)]),(55,.s 0 0x80080120092000 0x800000128001249 0x8008044c001661 [(49,.c 1 0x2000440000068 0x800080100012048 0x80209044c001021),(51,.c 1 0x8010028001048 0x800080020012048 0x80809044c001420),(40,.dc 0x50885)]),(34,.ds 0x4501f [(5,.c 0 0x108080120084020 0x2000524012600 0x80008000c016429)]),(12,.s 0 0x108012164090404 0x800002928000249 0x80008084c011425 [(49,.dc 0x6395f5152a468dd354820b805)]),(5,.c 0 0x8082920084020 0x102002164012600 0x80008004c016429)]),(60,.s 0 0x40082120097000 0x110000a560000618 0x1040080c4c005441 [(45,.s 1 0x280000004058 0x100020000800b249 0x8080c01d615 [(19,.dc 0x47c9f1f46505805)]),(49,.s 0 0x200a140016014 0x1040082400005050 0x100208804c00900d [(35,.c 1 0x8140010058 0x1040088000007018 0x4008094401d041)]),(51,.s 0 0x1000082000017010 0x800282800c058 0x1008088c4c009400 [(54,.c 1 0x8000828008048 0x1000080020012048 0x100808884c008404),(2,.c 1 0x1000082400001040 0x242801e040 0x100008806c019404)]),(15,.ds 0x7087d1c83309816 [(54,.dc 0x789b757cf627856)]),(2,.c 0 0x100002164096404 0x100008a520000200 0x104008004c011445)]),(39,.s 0 0xc0482100034090 0x210a0088000a028c 0x20ca08080c085055 [(13,.ds 0x6a [(37,.dc 0x1ea6698b4b4df35c6f0b816),(29,.ds 0x7a93f468eb2286d13c330b407 [(2,.c 0 0x2008080020020004 0x8024002280 0x40088004022045)]),(5,.c 1 0x8004000230 0xc0488100002210 0xc008080c020021)]),(29,.s 0 0x21480800000a50a0 0x80200202d9 0x40080824015465 [(55,.c 1 0x24000468 0x20000800200b10c8 0x80880040016a1)]),(10,.s 0 0x200800080c0200c1 0x1400880000252b8 0x4048210c005461 [(55,.dc 0x1bf418dd35465158350b805),(2,.c 1 0x80040006c4 0x4821000202c0 0x4008800c025405)]),(5,.s 0 0x40290c030001 0x210a0080000a0218 0x214a08080c085221 [(55,.c 0 0x20080001000b1020 0x82088000000200 0x8808010c001029)])]),(15,.ds 0x1431f405 [(2,.s 2 0x804440006c4 0x41040808e2c1 0x44216c008405 [(45,.dc 0x16c13c3d),(54,.ds 0x1b4 [(9,.dc 0x5cc4f),(7,.ds 0x3bc3d [(32,.c 0 0x2010100082404 0x40080100000080 0x4208000c008405)])])]),(13,.ds 0x4746b [(5,.c 1 0x202464000020 0xc06c2120002010 0xc0080c4c008231),(30,.dc 0x6fdb75cd5f54d2c3d8ec1383e)]),(5,.s 0 0x8442928088009 0x21c20c2100004210 0xc048046c00c439 [(45,.dc 0x7a96e3747d1582e07405)]),(10,.ds 0x57 [(29,.dc 0x6fdb757d163d8ed3587715827),(30,.ds 0x5ccf7 [(37,.c 0 0x8012040000400 0x2000082000008280 0x8004c008449),(42,.dc 0x1534741c)])]),(30,.s 0 0x2102450840080280 0xc00c20200040d0 0x21c208004c08c219 [(51,.dc 0x669754b0ec3583b)])]),(2,.s 2 0x2804400106c4 0x1040c0872c1 0x25216c011405 [(46,.ds 0x5cc9e23475 [(54,.ds 0x6d03d [(9,.c 0 0x40480000032000 0x20200 0x40080044000404)])]),(17,.s 0 0x100002564002400 0x48212128001241 0x809044c021605 [(49,.c 0 0x2010140002004 0x40282500020000 0x208004c021045)]),(54,.dc 0x1b650cf73788715c3605c06)]),(5,.ds 0xf51542d [(3,.s 1 0xc02c0020004008 0x6429280b0008 0xc0080c4c0b4420 [(12,.ds 0x66 [(55,.dc 0x6fd5f414de3589b22c83)])]),(12,.s 0 0x4292c0b1001 0x21820c2120000210 0x8028004c001431 [(46,.c 1 0x44000630 0x800000b0210 0x480044001421),(51,.dc 0x19e5ad534aceb35424)]),(0,.ds 0x7 [(32,.c 0 0x5000b2420 0x21c2080000024010 0xc0080c0c084431),(27,.c 1 0x242444000420 0xc02c2000092010 0xc008044c024431)]),(27,.s 0 0x21080421080b0200 0xc02c0400024010 0x21c808004c086630 [(49,.dc 0x18d54d2b454d61d06a)])]),(12,.ds 0x19405 [(3,.s 1 0x2c0020020088 0x80642860090408 0x9004c0b1480 [(32,.c 0 0x20000801000a1080 0x201010c000008 0x8009080c011488)]),(10,.ds 0x57 [(29,.c 0 0x8010844020480 0x2180080000020290 0x80080064001451),(30,.c 2 0x9000c0012c1 0x804028400006d0 0x5004c021411)]),(30,.s 2 0x8000c0012d1 0x4108400b0290 0x4206c0b1041 [(55,.dc 0x1bb51834)])]),(0,.s 0 0xc0480100036090 0x22424600a0480 0xc2090c4c084411 [(56,.c 0 0x640560010400 0x100080020020080 0x290c4c030481),(61,.c 0 0x80602960002400 0x2040080520004010 0x4029004c006411)]),(10,.ds 0x57 [(29,.c 0 0x1c8090020004010 0x20000008200202c8 0x20c0080c44024490),(30,.c 2 0x80044000648 0xc0412808004258 0x4005004c024490)]),(30,.s 0 0xc04c2800034090 0x21020400600a02c8 0x21c209004c086210 [(51,.dc 0x19f5494747cf537c85)])]
private def c12_13 : Cert := .s 0 0x10805a100188009 0x20002425400106c4 0xc028804011c41d [(17,.s 1 0x208141002618 0x418c00101278 0x280541123464 [(37,.s 0 0x12008003241 0xa040500428 0x80048421665 [(51,.ds 0x668f637cc72d86f19c560cc2e [(39,.ds 0 [(6,.dc 0x67d5e4f52b2dca62306a19855)])]),(24,.c 0 0x18040022404 0x82000121060 0x8804910162d)]),(0,.s 1 0x88400120004 0x100218540502420 0x680949420425 [(4,.c 0 0x80800021030 0x208541102410 0x690149403421),(12,.dc 0x1c146c65)]),(51,.ds 0x19b [(46,.s 1 0x8400101078 0x408041402418 0x80441521464 [(54,.c 0 0x8400001422000 0x40080000120068 0x48088041400424)]),(27,.ds 0xf737866 [(45,.c 0 0x80000123020 0x8200009420048 0x88080009501434),(22,.s 0 0x40080000023020 0x844012005c 0x4808804840103c [(55,.ds 0x6e86f [(10,.dc 0x57)]),(10,.ds 0x57 [(3,.dc 0x1b)])]),(10,.c 0 0x48080000021020 0x8408120048 0xc008004900147c)]),(22,.ds 0xb6 [(13,.c 0 0x210040422060 0xc0088400120010 0xc8280840400074)])]),(27,.s 1 0x80400120044 0x208540502440 0x28804942061c [(12,.c 0 0x180080000121020 0x8008420258 0x280149501464),(5,.dc 0x4f02f)]),(22,.ds 0xb6 [(13,.dc 0x11f1ac2e)])]),(46,.s 1 0x400804000042d0 0x4004400926e4 0x4008804018c43d [(12,.s 1 0x400001500049 0x804019045c 0x4880414014b5 [(9,.c 0 0x480000111020 0x41400200 0x800088041501424),(59,.dc 0x1c366c87)]),(59,.s 0 0x400001016219 0x440584470 0x80008004148062d [(56,.c 1 0x440100464 0x800480400110040 0x800080041400425),(51,.dc 0x19e4581b)]),(24,.ds 0xc7 [(5,.dc 0x1170b824)]),(22,.ds 0xb7 [(2,.dc 0x6d53f2987e1d416)])]),(59,.s 0 0x8012808096211 0x2140504478 0x808090948400625 [(56,.s 1 0x540510440 0x100010c09100041 0x80949411421 [(2,.dc 0x19c15)]),(55,.s 1 0x8000009101249 0x140592468 0x88080149401621 [(34,.ds 0x114 [(3,.c 0 0x80000501090400 0x808010108400008 0x8090409580420),(40,.dc 0x50c87)]),(40,.dc 0x50c87)]),(34,.ds 0x113 [(3,.c 0 0x501094400 0x808010008404008 0x8090409580420),(24,.c 0 0x800080100016014 0x10400184470 0x808090009080625)]),(12,.ds 0x46866 [(24,.ds 0xc6 [(40,.dc 0x50887)])]),(24,.ds 0xc6 [(40,.dc 0x50887)])]),(60,.s 0 0xa00019e01c 0x48202409404251 0x100808800950920d [(56,.s 1 0x8c08100041 0x1000208540510400 0x280948418445 [(12,.c 1 0x208141100404 0x1000088800111000 0x1000280149401445),(24,.c 1 0x100088000108004 0x100208541010400 0x280c49108445)]),(32,.ds 0x102 [(19,.ds 0x6dd1a410a319c26 [(22,.ds 0x65 [(54,.dc 0x79db357cdd2d4a60d405)])]),(10,.s 0 0x1040080100005000 0x109500249 0x40088009405615 [(34,.c 0 0x100008000000c014 0x501504400 0x8010940865d),(35,.c 1 0x8101400618 0x88800109218 0x4008010150d441),(15,.dc 0x3147f)]),(35,.c 1 0x40080000104058 0x901113048 0x4008810140f211)]),(35,.ds 0x5b93f468f6318a31fc6e1581b [(54,.c 1 0x41102448 0x1000080800190048 0x100808804140a601)]),(30,.ds 0x7895e3d4a3274851985506c15 [(54,.c 1 0x4009064c 0x100008000010a248 0x8080049598405)]),(10,.ds 0x1e25b55e4f51528c661541b [(54,.c 1 0x800000064c 0x1000080000108248 0x8088009508405),(2,.dc 0x44c15)])]),(35,.s 0 0x2008200940092490 0x15002d9 0x40280141417621 [(56,.s 0 0x40900110041 0x100248141400400 0x2800415014e1 [(15,.c 0 0x1002401404004a0 0xc00001080c0 0x280941408421)]),(42,.ds 0x154 [(4,.ds 0x26 [(13,.dc 0x6755e5491d3dc7d1a82e09005),(15,.c 0 0x40040480430 0x80000108050 0x8080841488421)]),(15,.dc 0x3187f)]),(39,.c 0 0x20400808000950b0 0x1011024d8 0x48088101407621),(15,.dc 0x3187f)]),(13,.s 1 0x4020a401100001 0x580405020e0 0xc02824414080f5 [(9,.ds 0x1b96c56c45107378b62944e [(37,.c 0 0x1200840a200 0xa041100000 0x80049408224)]),(32,.ds 0x11440cde [(40,.c 0 0x9010010a004 0x20c00005000000d0 0xc0080001508015)]),(27,.s 0 0x20880c0000008094 0x4024a4401020c0 0x8008804950a015 [(5,.ds 0x2f [(39,.dc 0x1b64ed2c)])])]),(5,.ds 0x7a93b45cde2d8a31944e0b41b [(4,.c 0 0x2000240540090420 0xc8100109010 0x8280449509421),(55,.s 1 0x248441080408 0x80248008418209 0x80449589621 [(32,.c 1 0x8500500420 0x2000088400199000 0x80109409629)]),(24,.ds 0xc6 [(15,.c 0 0x2108242540080420 0xc2100108208 0x4028044910c421)])]),(12,.s 0 0x108252141480400 0x800ca10010001c 0x20802800494016d4 [(0,.ds 0xc521805 [(61,.dc 0x1ea514c6),(7,.ds 0x4183c [(37,.dc 0xb5278670fc16)])]),(16,.c 0 0x800c2000111080 0x108058008400290 0x829014950100c)]),(27,.s 0 0x210824a540080400 0xc00c2100104058 0xc0288449404611 [(7,.s 0 0x18008200010c084 0x208440490480 0x8004959840d [(54,.c 0 0x141090484 0x40088000100088 0x48080149408405),(51,.c 0 0x88002009404080 0x208440110488 0x8280449418404),(32,.dc 0x6f90728c9a)]),(16,.ds 0x4ec86 [(2,.dc 0x44c16)]),(2,.c 0 0x21080c2100188004 0x24a541400600 0x4028004950c445),(15,.dc 0x3187d)]),(24,.ds 0xc7 [(16,.s 0 0x8052100010281 0xc00c8400104090 0xc829004100421d [(56,.dc 0x7096e509063d88605805)])]),(22,.ds 0xb7 [(2,.ds 0x16 [(0,.dc 0x7a9b35ad5e5153d4ad070f005)])])]
private def c12_14 : Cert := .ds 0x4f0550f41c [(6,.s 1 0xc0082000804050 0x100000a0024a0440 0xc0488121c87410 [(35,.ds 0x11b [(60,.c 1 0x40088000805010 0x1000008120c02050 0x40080921485440)]),(27,.ds 0xdd [(2,.s 0 0x1040002108007040 0x10a00a101c80000 0x4a08000b4a5044 [(10,.ds 0x57 [(51,.dc 0x1b35793d4acdf3288a15433)])]),(32,.c 1 0x8008805050 0x1000088102822010 0x100208000b4a5440)]),(2,.ds 0x17 [(22,.ds 0x2d466 [(13,.dc 0x1b42386b)])])]),(2,.s 1 0x48002009c00201 0x1040482102832080 0x100808800b4a0685 [(14,.c 0 0x2008000100014404 0x1002088002004280 0x100048012b410485),(29,.s 0 0x3040080022021000 0x108008021c00201 0x48080001491605 [(7,.c 0 0x8020092404 0x140080020801080 0x8088001401485),(13,.dc 0x1ed2346a)]),(12,.ds 0x66 [(22,.c 0 0x40a1000b0484 0x3102080002021080 0x100808800a481605)])]),(5,.ds 0x1050b407 [(25,.s 0 0xa402120492200 0x10000a92a000019 0x4a08080a485221 [(55,.ds 0x6e99f578ce2dc9d1b4661544b [(49,.dc 0x6fd5f408dd334b61a8650b805)]),(10,.dc 0x669761584b)]),(12,.s 0 0x2000402929031001 0x18008a100800218 0x82480029c81431 [(51,.dc 0x6e99e5c92a3b0bd23c23)]),(27,.ds 0x37cb7 [(37,.dc 0x12d2386b)]),(22,.ds 0xb5 [(13,.c 0 0x80402920022020 0x2042080000020010 0x48088120402231)])]),(0,.s 0 0x30c0082122824010 0x10200a120092400 0xc0480809896411 [(7,.ds 0x11a268821943f [(22,.ds 0xb5 [(12,.dc 0x6e97257d2a2d89e21856)])]),(12,.c 0 0x30004029204b0400 0x18208a120800010 0x108048000bc01411),(22,.c 0 0x30000029220b2400 0x1c208a120004010 0x10c048000a406411)]),(12,.s 0 0x2088402928011200 0x102008121c80410 0x300a08000b4a1680 [(3,.ds 0x1b [(23,.c 1 0x1000088000801080 0x88298a0008 0x1000480129011488)])]),(27,.s 1 0x1000088002020298 0x8000a101c04618 0x100008010b4b2480 [(54,.dc 0x1b526c6b)]),(22,.ds 0xb7 [(37,.dc 0x12b27c8e)])]
private def c12_15 : Cert := .s 1 0x2008040080c84 0xc21190012080 0x28398dc080c05 [(29,.s 1 0x10029200000080 0x803882008800c 0x1000126401a48c [(31,.c 1 0x10000220000088 0x1c0a0082408 0x1001ca0409a484),(38,.c 0 0x8004844090404 0x50005000002080 0x1000106401a48d),(0,.ds 0x7 [(2,.dc 0x1ac15)])]),(51,.s 1 0x2d010000884 0x19411818008088 0x1142c04c01ac0c [(33,.c 0 0x209410208010800 0x40020250002c80 0x20140804c01a48c)]),(38,.ds 0x4d87d [(3,.ds 0x18f6197b3dce427c8515c1e [(31,.c 0 0x88c018080 0x41400000000088 0x340480c098c08)]),(48,.c 1 0x1814018084 0x8011d0082480 0x4000484409a405),(52,.s 1 0x40004010000081 0x2c00150080c84 0x4200484c098c05 [(31,.c 0 0x88c018080 0x50400000000080 0x1240480c098c04)]),(30,.c 0 0x2400040092c84 0x40805010000080 0x4200484c088c05)]),(48,.s 1 0x40020050092400 0x40821b90000080 0x9a4409a48c [(40,.s 1 0x11001210008080 0x8001d0092480 0x1101124409a409 [(2,.ds 0x17 [(13,.dc 0x1b406)])]),(0,.ds 0x5 [(2,.c 2 0x40828014088001 0x40021150012404 0x8344018485)])]),(3,.s 0 0x240410a00010080 0x2828250080c80 0x24200804c098c08 [(31,.c 0 0x410a84008080 0x240008208010088 0x24200008c098c00),(32,.c 0 0x31c008080 0x240028200010088 0x24203081c098c00)]),(52,.s 0 0x108081c0000880 0x40430818000081 0x1041884c018805 [(10,.dc 0xf51f855),(19,.dc 0x1a75093d469063f89a05805),(49,.c 1 0x42028000008004 0x404201c0010080 0x20188cc008085)]),(33,.s 0 0xc0039001a084 0x42028240080c80 0x28180dc088c05 [(57,.ds 0x7397a51cf638c7d1bc5e [(31,.c 0 0x240410208002000 0x284008080 0x24200808c088c04),(49,.dc 0x6a)])]),(15,.ds 0x7d [(40,.dc 0x50d2441cfd3909b)])]
private def c12_16 : Cert := .s 0 0x881c380020202 0x51420230022008 0x1141c82c00224b [(49,.ds 0x639723fcf71a8470cc2f07417 [(35,.s 0 0x240024180020002 0x12008140002122 0x250024844002161 [(3,.dc 0x11a3f4f535c450b41f)]),(52,.s 0 0x100001c0020122 0x4202c100000046 0x1201c04c000125 [(46,.dc 0x1764f5343dc2f)]),(57,.ds 0x739b662d454f4de [(1,.c 0 0x240000208020002 0x241820000200a 0x2404100cc00202c)]),(1,.c 0 0x41420802200a 0x4202c200000042 0x400200cc02006c)]),(8,.ds 0x15846 [(40,.dc 0x739a651cf63b4d715c1d),(57,.c 1 0x8070002500 0x8800bb0020000 0x8a4c022509),(30,.ds 0xf6 [(38,.dc 0x3dcec23c6e)])]),(2,.ds 0xf537c5505406 [(6,.ds 0x33 [(28,.dc 0x6999f6197251d373d8e51b80f)]),(57,.ds 0x1cf [(13,.s 0 0x240400308022000 0x8818230020203 0x2480180cc000207 [(48,.c 1 0x40000050020004 0x48818194002000 0x18244022207)])])]),(5,.ds 0xf537c550b406 [(35,.s 2 0x40820054002620 0x4802c810020003 0x800c164002423 [(31,.c 0 0x211004820020002 0x4000c08000020a 0x2510000a4002420),(3,.ds 0x1f [(51,.c 0 0x900c800020008 0x240020030020000 0x24102c044000428),(1,.c 0 0x100884002000a 0x240824030000002 0x24102c044000428)])]),(57,.ds 0x73c6d [(3,.ds 0x1e [(1,.c 0 0x2014002a8020002 0x80825400000a 0x24140806c000428)])])]),(57,.s 0 0x209c003a8020000 0x40010a10020203 0x20141886c00220b [(10,.ds 0x55 [(3,.dc 0x1454fd1d3dcd707c0d)])]),(10,.ds 0x13d478f5378550cc06 [(38,.ds 0xdf [(35,.ds 0x11d [(30,.c 1 0x40800020000400 0x800864020048 0x4800404400064b)])])]),(30,.ds 0x19e5c8f7 [(29,.c 0 0x10000860022000 0x48024220000242 0x1801424400220b)])]
private def c12_17 : Cert := .s 1 0x200a800a30080200 0x240c60130012040 0x224a030a0c090249 [(7,c12_15),(36,.s 0 0x20020401600b0c24 0x4805c120000243 0xa01d044088e27 [(46,.ds 0x5c88c [(61,.dc 0x5d53e4d12735c2f03005),(57,.c 2 0x8009004008203 0x2401040080c24 0xa0080400a8e27)]),(60,.ds 0x789ce63d22418dd27c8617005 [(1,.c 0 0x100000500c018002 0x242004020000042 0x24000804c098c44),(10,.dc 0x1cf6753e4d1073bcd613437)]),(48,.ds 0x1ce6189a [(5,.ds 0x1263d47e1542d [(57,.c 2 0x48008004008203 0x400010400a0420 0x8048140088623)]),(10,.c 1 0x40000140000444 0x2040041004028040 0x801d144008607),(2,.c 1 0x20400000400b0044 0x40041104008040 0x200801d0440b8207)]),(8,.s 0 0x2008041124088000 0x4205c120000c40 0x20201d044018d00 [(17,.ds 0x1223788a0d806 [(51,.dc 0x19f4f9353d8df15833)]),(0,.ds 0x739223d8dd3549f2187d11805 [(61,.ds 0x515263dc7e [(38,.ds 0 [(30,.dc 0x7bd34488f6)])])]),(27,.s 0 0x804c144000400 0x2242044008010040 0x24000904c018540 [(19,.c 0 0x4110c008000 0x40048140080040 0x20000c04c088100),(11,.dc 0x54c5c)])]),(57,.s 2 0x2048044080c24 0x8059008020203 0xa010168080e27 [(15,.c 1 0x2000060080c24 0x2041124008000 0x801104c088e27)]),(27,.ds 0xdf [(39,.dc 0x4f82d),(38,.ds 0x134 [(32,.c 0 0x20000041000b0c24 0x2005004008a00 0x4000110c008465)])])]),(17,c12_16),(31,.s 1 0x40000080000268 0x100245c000082e4c 0x4200c88c098c24 [(61,.s 0 0x2011404a28008808 0x40004280000924 0x114180ac00a52c [(1,.dc 0x17c0c)]),(8,.ds 0x1b14790f3f4ec378d621845 [(39,.c 1 0x2000a20080c48 0xac010048 0x12008a0c092d00),(52,.c 0 0x408ac010040 0x42054020080c00 0x1201480c098d40)]),(29,.ds 0x6c547438fb3b09e1bc4e0540f [(5,.c 1 0x10008020002228 0x8884098208 0x100042a400a422),(52,.c 0 0x10100000a0008002 0x4001c000080242 0x1001c824098604)]),(33,.s 1 0x8200080e28 0x1240458008012248 0x24000028c098c64 [(1,.s 1 0x8400006c 0x1002458000082c48 0x2018284098c26 [(48,.c 0 0x101028008a002 0x24004820001004a 0x241000084018464),(27,.c 0 0x1240040208012042 0x828400800a 0x24200008c098c64)])]),(1,.s 0 0x100245c000082c06 0x4000408000006a 0x4200888c098c24 [(48,.c 1 0x4808400800c 0x40048800090068 0x4001408400a466),(57,.c 1 0x2008000080c2c 0x1000458084002008 0x200088c088c26),(52,.c 1 0x40000084000064 0x104245c000080c40 0x200c88c098c26)])]),(8,.s 0 0x2008840164092400 0x4007c130000809 0x1001c24401ad09 [(49,.s 0 0x2044b0001a000 0x4007400c000049 0x212010a4c008109 [(39,.c 1 0x10008200000108 0x240008100012008 0x250000a0c000141)]),(6,.s 0 0x8014a1c088800 0x40844320000840 0x84817c00a500 [(52,.ds 0x1a5 [(10,.dc 0x1a75e9545191e4087f)])]),(57,.s 0 0x248010a08080800 0x840224008809 0x24000804c00a509 [(32,.c 0 0x18a00082d00 0x240000310000800 0x20000810c00a509),(28,.dc 0x6cd573d8e33547d1bc4607405)]),(27,.s 0 0x200880420c088809 0x4006c200010c00 0x5000004c01a509 [(32,.c 0 0x200000c200092d00 0x50024300000800 0x1000810c00a509)]),(35,.ds 0x11a [(47,.dc 0x69d34474d51fc5c11805)])]),(11,.s 0 0x8c54b08000a03 0x2240024210010840 0x220803884c01024f [(60,.ds 0x1e252d071f86a [(47,.ds 0x739b65ed1f37c861fc3603c07 [(52,.c 0 0x1000004804018006 0x1080c040000802 0x5000884c018845)]),(52,.c 1 0x4002c010000804 0x48020154010040 0xc84c018a47)]),(52,.s 1 0x4002081c018000 0x48c7c110000203 0x801c84c018a63 [(61,.c 0 0x2000000944000026 0x50400118008002 0x1041c04c008825),(2,.ds 0x15 [(6,.dc 0x39834)])]),(5,.ds 0x7e1b42d [(39,.ds 0x13e47cdf [(3,.c 0 0x2208c00908010002 0x4000811400000a 0x200408a0c010828)]),(3,.ds 0x14b47c1e [(51,.dc 0x675544690d3dcd62085f),(1,.dc 0x1ea5d80f)])]),(13,.ds 0x6a [(47,.c 0 0x1c244002804 0x240804200000840 0x24000884c008047),(15,.dc 0x14b3dc7d)]),(15,.dc 0x14b3dc7d)]),(1,.s 0 0x3010454a0009200a 0x242824230000042 0x125047804400244c [(27,.s 0 0x3002844200080026 0x5002420800804a 0x1280004c09a42c [(57,.c 0 0x1240040208002002 0x280820400800a 0x24000804c08842c),(39,.c 0 0x2040800208090042 0x101200820000200a 0x105000000c01246c)]),(48,.ds 0x1eb619535093e3d8e521c2d [(15,.ds 0x7d [(5,.c 1 0x40020054002420 0x2040864010080008 0x44a4400a42a),(10,.dc 0x14b3d47e)])]),(5,.ds 0x2d [(39,.dc 0x739b54fcd71bc1f),(15,.ds 0x1f86d [(42,.c 1 0x40044002428 0x2040810080008 0x1200025400a422)])]),(15,.ds 0x7d [(10,.ds 0x7ad7254d423b87e [(60,.c 1 0x6400044c 0x240824020000048 0x240004a44008406)]),(30,.ds 0x17254942474f6 [(61,.dc 0x7bdb347cf53b87e1a81d),(19,.s 0 0x14a44080042 0x1050464210000002 0x101044006400804c [(57,.c 1 0x7400000c 0x1000450030080000 0x1000450a4400800e)])])])]),(5,.s 1 0x204a020a10080200 0x41c60138008009 0x200b000a6c08a629 [(16,.s 1 0x12c40130000008 0xa80c810010201 0x1844c164000229 [(27,.s 0 0x40004308010001 0x1284c200000208 0x5004804c000029 [(51,.dc 0x19a54d3b2181b)]),(48,.s 0 0x1104c140010008 0x48044a10000201 0x19008a44000229 [(47,.c 0 0x4a44010020 0x1180c200000008 0x51008044000029)]),(33,.c 0 0x40440100010020 0x2848074000008 0x48008244000229)]),(38,.s 0 0x19400928088008 0x2042804120000201 0x5140404c00a429 [(28,.c 0 0x2008000944082020 0x51400110008000 0x1140404400a229)]),(39,.ds 0x13f [(29,.c 0 0x2008000a04082420 0x250000220000000 0x210008024002629),(27,.c 1 0x2008200000620 0x201a808100082200 0x1000030c002429)])]),(10,.s 0 0x2010c64320008008 0x48014a08000241 0x1841896c00860d [(57,.s 1 0x40010028000008 0x8c40b20008209 0x48018a4c008605 [(60,.c 1 0x806400040c 0x1008800320000008 0x1000008a4c008605)]),(60,.ds 0x7894b [(47,.c 0 0x80c240000404 0x1050004200000048 0x101000884c00840d)]),(48,.c 1 0x200002804400004c 0x2040874100000440 0x4801ca4400860d)]),(38,.s 0 0x2008804120098004 0x1051404010002008 0x101140092c01a04d [(9,.c 1 0x838008200 0x40404130012000 0x4000484c008204),(49,.dc 0x18e5c9023dc82),(30,.dc 0x1855d51e3dced3581d)]),(39,.ds 0x4f4df [(2,.ds 0x15 [(0,.ds 0x20c07 [(57,.dc 0x79dc96c58c61d3e43cdd05805)])])]),(2,.s 1 0x40820130008004 0x304a470210082200 0x200a80032c098244 [(0,.ds 0x5 [(16,.c 0 0x440144010004 0x1013840230000000 0x105101024c000005),(30,.ds 0xf7 [(33,.dc 0x1b16157c3d8ed3587d)])]),(30,.ds 0xf5 [(27,.c 1 0x2240860008000040 0x200a86020009a200 0x24a00024c008244)])]),(15,.s 1 0x4002001c000049 0x304a070a10082200 0x200ac00b2c088249 [(30,.ds 0x1b16157c5ccf637405 [(52,.dc 0x7ade16d1815ed7552d47)])]),(30,.ds 0x50cf5 [(27,.c 1 0x3010860040000000 0x200a860200092200 0x101a00024c000249),(0,.s 1 0x40000054012000 0x2042860a10080000 0x3002410a44092001 [(29,.dc 0x78d4c50ced)])])]
private def c12_18 : Cert := .ds 0x4f9354ad16434671581c [(47,.s 0 0x4014a08050808 0x804200009902 0x401844c04950a [(48,.ds 0x61c0c [(57,.s 0 0x1800200009002 0x204008a0004000a 0x205000c44049420 [(40,.ds 0x73945458f61fc67 [(50,.dc 0x1cf6558745cd61f866)])]),(5,.ds 0x2d [(39,.c 0 0x1800200001002 0x8a0401040a 0x5000804051420)])]),(5,.c 0 0x804200049800 0x20400ca0801080a 0x204000c4c059422),(57,.ds 0x1cf [(15,.dc 0x65d42434f73587e1140d)])]),(40,.s 0 0x209012560090100 0x2202320000c08 0x2030006d4019d00 [(18,.s 0 0x80027c4010400 0x202002230000102 0x20001044405050a [(61,.ds 0x7a91743d043f857 [(48,.c 0 0x1230004000a 0x20010006c0000002 0x10100d4040408)]),(48,.c 0 0x801038004000a 0x201002640010002 0x201010054050408)]),(50,.s 1 0x2003000020000808 0x2002012600090400 0x10026b4019c08 [(8,.c 1 0x2002620000c00 0x2000012024090008 0x2010694009d08)]),(61,.ds 0x7a94645ceb1785611c0f [(30,.dc 0x1874ad0c3dcd61704507c0d),(48,.dc 0x61c0e)]),(1,.c 0 0x2294009002 0x20120066001000a 0x2030104d4099c00)]),(35,.s 1 0x20026402000010a 0x2003248860090808 0x20302c0d4009902 [(32,.ds 0x73d896054f4f137418971582e [(8,.s 0 0x2000028104018008 0x20009100c0800 0x20000c8040c9908 [(10,.c 0 0x2200024900041000 0x8104008008 0x20002c004049500)])]),(18,.s 1 0x40064010408 0x200806c82000010a 0x2c0d4050522 [(57,.dc 0x734fe3dce635c9615c450b80d)]),(10,.c 0 0x20090008a0009100 0x20426c02000000a 0x2050240c4009522),(5,.ds 0x2d [(15,.c 1 0x2400e0000828 0x2008240834088008 0x2040240d4008822)])]),(27,.s 1 0x2482000c0828 0x20026c18000110a 0x20002420c0d9922 [(30,.s 0 0x200a002240080c20 0x20006620000110a 0x20202404c099d22 [(18,.s 1 0x60044000420 0x66200010102 0x424c04052a [(57,.dc 0x1cf54d0d37c97154450700d)])]),(34,.ds 0x45856 [(18,.c 0 0x8044188040008 0x2202064400010102 0x20002000c05052a),(50,.ds 0x197 [(8,.c 1 0x2002044000080c00 0x200006008c008008 0x20200440c098d08)])]),(50,.s 1 0x48080000128 0x200206c200090c08 0x200428c089d20 [(37,.c 1 0x200002000c008008 0x200202e000090c00 0x200c08c089d28)]),(37,.ds 0x12b [(10,.s 0 0x8002088049000 0x20002e00000010a 0x20002400c049522 [(61,.dc 0x7a93f3f457)]),(31,.c 0 0x200000200c098008 0x20200e000001102 0x20000408c04992a)]),(10,.ds 0x56 [(18,.c 0 0x208004388040002 0x200006c20400000a 0x20000800c040528)])]),(30,.s 1 0x201064020000108 0x442060090c28 0x201024054089d20 [(18,.ds 0x7358753535398d62545611c2e [(1,.s 2 0x2200040060040008 0x442034010428 0x2200004254000422 [(41,.c 0 0x3402220000002 0x2020004000a 0x3000064040428)]),(33,.ds 0x73d0d [(41,.dc 0x1865d94b35c571182d)])]),(1,.s 0 0x2406240090422 0x20106422000080a 0x203020054089c20 [(61,.c 0 0x406214009002 0x200100422000000a 0x1000074009c28)]),(33,.ds 0x14d4387e [(57,.c 0 0x8000214009000 0x201440220000108 0x203400054089d20)])]),(48,.s 1 0xc24810000000a 0x200026a600010428 0xc002794009422 [(18,.s 0 0x46304000422 0x20100c60001000a 0x201020494050420 [(61,.dc 0x7ad864f9133fcd525c550b41e),(51,.c 0 0x209002600010000 0x6e200040008 0x201024414050420)]),(19,.c 1 0x208600080028 0x24a194009008 0x204024694089022),(38,.c 0 0x200900400000800a 0x4206500010402 0x5000194019428)]),(50,.s 2 0x408094009108 0x2002028600090c28 0x20426b4089c20 [(38,.ds 0x4d4ec [(37,.c 1 0x2004008008 0x2002006000090c00 0x2004094009d28)])]),(15,.c 1 0x200620080c28 0x6421b4008008 0x200024694088d22),(57,.ds 0x2f [(49,.c 0 0x200642300040002 0x200860400000a 0x200200084041128),(51,.s 0 0x208602220000800 0x48210000d28 0x200602434001520 [(18,.dc 0x13f4b1173ace535c951182d)])]),(5,.ds 0x2f [(41,.dc 0x5391719857)])]
private def c12_19 : Cert := .s 0 0x508010008084809 0x2800230314840 0x400008248312549 [(18,.ds 0x1d425836 [(31,.ds 0x518fa2e837 [(56,.ds 0x1c3 [(29,.dc 0x71d474fd0d3f8aa21433)])]),(23,.ds 0xba [(51,.ds 0x19f [(16,.dc 0x51882)])])]),(45,.s 0 0x100210200096c00 0x400000208900849 0x400200098019509 [(49,.c 0 0x40000008021b100 0x402200200000048 0x201028880d101),(51,.ds 0x6686e [(14,.dc 0x7519e5ad0f378a721c7e1541b)]),(21,.dc 0x7556b39caf1fc4606c05)]),(54,.ds 0x6ccec [(49,.c 1 0x2008200018100 0x4020180c0202000 0x4000002c8018149),(47,.ds 0x17a1fc33 [(40,.c 0 0x400800040012500 0x440000200208040 0x1024031ad09)]),(31,.s 1 0x400000a0100048 0x18020382c48 0x40018280098d00 [(27,.c 0 0x440000008212040 0x400008200180c08 0x40000288088d40)]),(15,.ds 0x7f [(6,.dc 0x39833)])]),(50,.s 0 0x504010200096400 0x402008020100849 0x40002b0019d49 [(47,.ds 0x75d7a5190d37cbb214741b85c [(6,.ds 0x19c33 [(39,.dc 0x759974f50f3786d19855)]),(12,.dc 0x671541e)]),(27,.ds 0xdf [(11,.c 0 0x100008200808900 0x4000208012848 0x40400808801b101),(23,.ds 0xbb [(49,.c 0 0x400000080803100 0x406008200010040 0x400020801b149)])]),(23,.ds 0xbb [(49,.c 0 0x400000080819100 0x406018000002008 0x401028000b149)])]),(12,.ds 0x66 [(31,.s 2 0x4000000a0101148 0x2018020b90c48 0x402018280081c00 [(27,.c 0 0x500000008a90040 0x402008200100c08 0x2000288a11d40)]),(23,.ds 0x430f72fc65 [(10,.c 0 0x18240800500 0x8800220000048 0x408808048001501),(39,.c 1 0x8200810100 0x400808018881000 0x400000238011949)]),(3,.dc 0x5e9474fd0c398a32141f)]),(23,.ds 0x19f63d474fd0c3e8ba27c85 [(6,.s 0 0x40a800280080800 0x400000038808040 0x200827808ad00 [(40,.c 0 0xa810200880800 0x400000260002c40 0x40a8000d008a500)]),(15,.c 0 0x8010240082d00 0x402800238000808 0x4000000c880a509)]),(31,.s 0 0x500010200296400 0x402008020100848 0x2008280318d00 [(27,.dc 0x4ed0f378a315c36)]),(15,.ds 0x7f [(6,.dc 0x1d4678ae1f8721a85f)])]
private def c12_20 : Cert := .s 0 0x40502000b6400 0x2102840020120849 0x40002b1111d49 [(25,.ds 0x1ce7090c3acde33c7d17036 [(10,.s 1 0x4100800020008048 0x100aa005049 0x410081020800d501 [(39,.c 2 0x4100808008005049 0x100008282000508 0x228005541)]),(39,.ds 0x13b [(47,.c 0 0x808200002900 0x204000202010808 0x204008008017141),(29,.dc 0x1cf65d3e334871183306c05)])]),(57,.ds 0x1cd7093f3ace3 [(15,.s 0 0x304050028804000 0x2040220180c08 0x206000298088d00 [(47,.c 0 0x10200806d00 0x204800208000800 0x20400000810a509),(13,.c 0 0x50290002900 0x206000220100800 0x204000098808101),(0,.c 1 0x40030000500 0x102050220184800 0x2000218908d01)]),(23,.ds 0x15751d0c3e8ba1b85c [(19,.c 0 0x10290081100 0x204008208800000 0x2040400b8001109),(27,.ds 0xde [(10,.c 0 0x200840080021100 0x4048200820400 0x204000208001509)])]),(27,.ds 0x1ce70d3d430ff3786717055 [(3,.c 0 0x204840008024800 0x20082001a4c08 0x206000288081500),(42,.ds 0x1c254d0d [(49,.dc 0x73d975490c3f8dd1d46511805)])]),(31,.c 1 0x2000220180c08 0x100058020126008 0x102018280087d00)]),(15,.s 1 0x840220100841 0x104850029806008 0x400029910a949 [(19,.c 0 0x500b1080100 0x4040220900040 0x4000299008109),(10,.s 0 0x104010208804048 0x8402a0108001 0x4000089108549 [(61,.c 0 0x281804500 0x2004010208000000 0x4010029108509)])]),(23,.s 0 0x40002080b2848 0x858220820c00 0x4018099801548 [(49,.c 0 0x40081823100 0x6048200030040 0x4010209013149),(61,.c 0 0x2000000290001900 0x4018200802c00 0x40100b9003509),(0,.ds 0x7 [(10,.dc 0x65d424f8dd2e85611805)])]),(39,.ds 0x1ea7097a4ed0c37ca31b85c [(14,.c 0 0x2000800091004100 0x6008200114400 0x40002b9010549)]),(27,.s 0 0x21048002080a0848 0x2000281125801 0x4000089017549 [(42,.s 0 0x104040008096000 0x2040200100c48 0x6000289011d00 [(0,.dc 0x65d8b5550c37cc71705611805)])])]
private def c12_21 : Cert := .s 0 0x610a800202aa0800 0x402402a1065809 0x614a8000c10d7501 [(59,.s 0 0x10a810231081800 0x800020208900849 0x802800079013509 [(31,.s 0 0x300010020b96840 0x802000220000c08 0x202000281b11540 [(27,.ds 0xde [(20,.dc 0x1df430ff318a32146615433)])]),(14,.s 1 0x2800230310040 0x802830038004009 0x800000249310549 [(51,.c 0 0x8030209004000 0x800000230100448 0xa08000059010500),(32,.c 0 0x30211004500 0x202000300110040 0xa00000119010549)]),(32,.ds 0x73906 [(49,.c 0 0x30201803100 0x202000300010040 0xa00000109013149),(28,.c 0 0x100010111083100 0xa00000100810008 0x200000211911941)]),(57,.ds 0x1cd [(10,.ds 0x5e9463acbe2b856 [(12,.ds 0x65 [(30,.ds 0x1ce5ed422e8a619855 [(51,.dc 0)])])]),(13,.c 0 0x8010240202900 0x202800230900800 0xa00000048902101),(21,.c 0 0x300010240080900 0x2800230201800 0xa00000048201109)]),(21,.ds 0x76dc6528ef38caa27837 [(12,.ds 0x67 [(3,.dc 0x39c1b)])])]),(41,.ds 0x528df [(50,.s 0 0x1040002000a6c00 0x40002020b920809 0x40400000b009509 [(49,.c 0 0x2020080d100 0x6000201002000 0x40400000b02b109),(29,.ds 0xef [(25,.dc 0x65d4f438ec32c4606c05),(58,.dc 0x75197438ed11805)])]),(25,.ds 0xcb [(29,.c 0 0x108000240082500 0x40020202044008 0x4002006004f501),(45,.ds 0x1f167d4d438ca1fc741a856 [(56,.dc 0x71d4a430dd3346511805)]),(32,.ds 0x1f170d4d439043286a17856 [(15,.c 0 0x10000030008e100 0x42020100000c00 0x200020a008d09)]),(15,.c 0 0x100000240086d00 0x404a020200008800 0x400a00004a008509)]),(32,.s 2 0x40020009945101 0x10002010098a008 0x4000030906d809 [(49,.c 0 0x40002020082c100 0x402000100022008 0x4000030904b109),(10,.c 0 0x400000300020500 0x500020000928008 0x14000020904d509)]),(20,.s 0 0x5480000080e5001 0x400220041122008 0x40200249047509 [(15,.ds 0x7d [(10,.c 1 0x40200041000500 0x440220008004008 0x400000249108509)])]),(58,.s 0 0x440020008a45001 0x402200220080c08 0x420002480c7d01 [(56,.c 2 0x200028049101 0x400220060200400 0x400000248049c01),(51,.ds 0x19f1fc55 [(11,.dc 0x75db36790c1f86f1701f)]),(15,.ds 0x7d [(13,.dc 0x755b33d8ec3747f1b85c11805),(30,.dc 0x6d50e3dcdd1f87511805)])]),(15,.ds 0x7e [(19,.c 0 0x241080100 0x40220200a00000 0x20069a08109)])]),(32,.s 0 0x40000308077841 0x61020002029a0800 0x61420000190c5541 [(57,.ds 0x1ce51d3f [(15,.ds 0x7094243d042f89a1f45f15c1b [(0,.s 1 0x12908100 0x2000302982c00 0x201021808cd01 [(56,.c 0 0x100010210000d00 0x200000302100800 0x200000118008501)])]),(3,.ds 0x1b [(23,.c 0 0x10118860000 0x2008300080c08 0x2020002180e1d00)]),(0,.s 0 0x100000300082500 0x24000011a845000 0x240018208145d01 [(49,.c 0 0x202822100 0x202008300020000 0x240010108047101),(17,.dc 0x1b54ed0c41ce6374a323065)])]),(58,.s 0 0x500010118083000 0x8100144849 0x40000021805d941 [(10,.c 0 0x400000300000500 0x500008000908048 0x14001820884d501),(49,.dc 0x6dd8b2e86e19c1e),(54,.c 0 0x30009a100 0x440000118000040 0x400018218108909),(23,.dc 0x2ec1f)]),(15,.s 1 0x40000110808008 0x40010210984841 0x30110ad49 [(25,.c 0 0x10001011008e100 0x42000300000c40 0x200021a008d09),(27,.c 0 0x2100000201082d00 0x2000300108808 0x4000010980e549)]),(3,.ds 0x5181b [(23,.c 0 0x20000101080f0008 0x2008300800c00 0x2010219041d08),(39,.dc 0x7c5ea4fd0d410e63189a2285f)]),(39,.ds 0x13b [(25,.c 0 0x300012d00 0x4102008212080800 0x41420080080d7541)]),(40,.ds 0x146 [(6,.dc 0x147)])]),(58,c12_19),(50,c12_20),(57,.s 0 0x3480102080e5800 0xa40222b20800 0x24000804ab47500 [(49,.s 0 0x4001020aa65001 0x2248200022008 0x240258048047109 [(15,.c 1 0x2400c0000108 0x224020220a008 0x420102c880c101),(31,.c 2 0x258008203108 0x240248082844008 0x240010208267000)]),(28,.s 1 0x248200060809 0x100258002b86008 0x212b69901 [(51,.s 0 0x248010200064800 0x248242920808 0x24000005294d100 [(13,.ds 0x6f [(23,.dc 0x1cf3d4e61f86d)])]),(30,.ds 0xf7 [(21,.dc 0x71cab27c77)])]),(31,.ds 0x3fc1b [(15,.ds 0x3f47d1c86a [(10,.c 1 0x240028208008 0x1002500a2904008 0x28a308500)]),(21,.dc 0x1cf3f8df1c86a)]),(15,.ds 0xbe1fc1f [(25,.s 2 0xa00028008109 0x108a10062082400 0x24a00ac09 [(14,.c 0 0x208010040004100 0xa00222004400 0x20000024a008509)]),(0,.c 1 0xa40060000500 0x100a50028a8e000 0x248b08d01)]),(0,.ds 0x7 [(21,.c 0 0x1000082400a6d00 0x200a40220220800 0x240018048241501)]),(3,.ds 0x1b [(47,.dc 0x17a51ccb)])]),(28,.ds 0x4ece7 [(15,.s 0 0x2148200000084841 0x10012b06808 0x4021020030a149 [(42,.c 0 0x100040041086100 0x48040210a08000 0x8000241308949),(30,.s 1 0x52900848 0x40010013886001 0x40000241108949 [(21,.c 0 0x2100000241082900 0x210208848 0x4001005120e101)]),(24,.c 2 0x40200001100149 0x10010b8e048 0x40200211a08801)]),(6,.s 0 0x1080102110e5800 0x40200202b20840 0x8053b47100 [(42,.dc 0x6d95331437)]),(20,.c 0 0x21080002110a0100 0x248240132008 0x40010051157101),(0,.s 0 0x21000002410a2900 0x248212a20800 0x40010053a47101 [(16,.dc 0x142314ba21872)]),(40,.ds 0x142 [(25,.c 0 0x1480102100c5800 0x200202000808 0x40200050057100)])]),(39,.ds 0x4f4df28c33 [(16,.s 2 0x8028110108 0x40008083b45009 0x400002a9055801 [(47,.c 0 0x202a14900 0x808000104808 0x40800209051101)]),(31,.ds 0xfa [(21,.c 0 0x21400002810e5800 0x2000228220848 0x40008089247548)])]),(20,.ds 0x5494228c33 [(45,.s 0 0x21082000010a6400 0x10008125049 0x21020901b501 [(31,.c 0 0x21000102080b6000 0x200280109048 0x2000000089139500)]),(15,.s 0 0x2148810208084001 0x241102448 0x400100c900e501 [(42,.c 0 0x108000241082500 0x40040208004048 0x400000c910e541)]),(27,.dc 0x5e8de)]),(6,.s 0 0x4000020aa65840 0x410aa502200a0800 0x414a0100490c7540 [(15,.s 1 0x40a40028804040 0xa50061282c00 0x4000024988cd40 [(25,.ds 0xcb [(31,.c 0 0x1000100aa084800 0x42200220008840 0x10201020808e500),(40,.c 0 0x10a81002008c800 0x40200202004840 0x280026200a500)]),(31,.c 0 0x100050029a86000 0x42240220000c40 0x10200028908ed00)]),(31,.ds 0xfa [(21,.s 0 0x500282e6000 0x42240220000c40 0x20002890e5d00 [(56,.c 0 0x100010280061800 0x240228220840 0x89241540)])])]),(15,.s 0 0x2148810208884801 0x240222202c08 0x4001008aa0e501 [(49,.c 0 0x2c3202100 0x2240200008008 0x420100c980c101),(30,.c 0 0x2108800061082d00 0x40222208808 0x40010249a0e501),(24,.ds 0xc7 [(21,.dc 0x1b551cfe374c51f87511805)])]),(40,.ds 0x142 [(25,.c 0 0x2c2012d00 0x410aa00220080808 0x414a8100400d7501)]),(27,.ds 0xdf [(31,.ds 0xfa [(21,.ds 0x7c5ea708ff378ae26866 [(49,.dc 0x1b663cfd314aa258821d86a)])])])]
private def c12_22 : Cert := .s 2 0xe28008803080 0xc038141a0000c 0x400034900388c [(31,.s 0 0x2c4200281800800 0x820020888c 0x24461800920b00c [(56,.c 0 0x100410208009080 0x208281000880 0x204400089219804),(16,.c 0 0x80400289801080 0x40218200000888 0x441800921180c)]),(28,.s 1 0x100008010801080 0x10c218141a0000c 0x420035100188d [(13,.c 0 0x204610341002804 0x8008210208880 0x2cc208141a08005),(46,.s 1 0x210008081 0x200400011a11080 0x20040824100980d [(50,.c 0 0x204000201810804 0x100008210000888 0x30440800100900d),(54,.c 0 0x24121088c 0x240400210000080 0x20840804100880d)]),(16,.s 0 0xc0000310a10800 0x4108018200000880 0x41cc21805180000c [(0,.c 0 0x4200341a10804 0x180008210000880 0x1c4218141001005),(12,.dc 0x1ba414ba2b866)]),(15,.c 0 0x20c210341200804 0x1c0000210800880 0x3c420014180800d),(62,.c 0 0x4210340a0080c 0x80008210000880 0xc420814100100d)]),(16,.ds 0x83 [(51,.c 0 0x88410208011080 0x40208200800080 0x4801004980180c),(40,.c 0 0x18000024180088c 0x4a00300210080 0x4401014121180d),(62,.c 0 0x8460034001080c 0x8200a00880 0x44208149a0100d),(0,.ds 0x318bb0f006 [(39,.c 0 0x4c00300210804 0x180008200800880 0x1c4008009a11005)])]),(57,.ds 0x1c4 [(0,.s 0 0x204210340202804 0x1c0000200800880 0x3c4600148809005 [(39,.c 0 0x204c00300200804 0x100008208803880 0x2c4000108203085),(47,.ds 0x1bd6d57a51cdf2f4af1bc67 [(15,.dc 0x1b765d7b2a86a1783c)])]),(15,.ds 0x7f [(50,.c 0 0x180410208802808 0x204000200000880 0x204c1000800a00c),(30,.c 0 0x841020820a080 0x3c0800200800080 0x2c8000048a0880c)])]),(62,.s 0 0x430208a09801 0x4000301002880 0x460814900b00d [(54,.c 0 0x341202884 0x40038200000080 0x4041004900880d),(55,.c 0 0x4230341202808 0x80008200000880 0x8420814900b009)]),(15,.ds 0x19e40c7e1ac5f0f406 [(50,.c 0 0x430200002884 0x104800209000088 0x8402000980880d),(40,.c 0 0x21034120280c 0x108800200008880 0x1c8a0014180800d)]),(0,.ds 0x52cc62ec6f0f006 [(39,.c 0 0x4c00300200804 0x100008208803880 0xc4000009203085),(2,.ds 0 [(13,.c 0 0x400341002884 0x4a20200200080 0x44030049a00805)])])]
private def c12_23 : Cert := .s 1 0x800000a00920b 0xc2019201200c 0x8820298009a67 [(4,.s 0 0x4200342002860 0x438208001811 0x4e101d8009061 [(51,.s 1 0x2801a001010 0x200638040012050 0x20020025a011860 [(15,.c 0 0x40020a00a800 0x200220250000850 0x208610048008060)]),(16,.dc 0x2182d),(57,.ds 0x1ce [(5,.dc 0x1fc2d)])]),(45,.s 0 0x380030200012840 0x8200208009a0b 0x28802009a019247 [(5,.ds 0x719ba528821b82e [(57,.c 1 0x200200000828 0x100200092002008 0x800029a009a23)])]),(50,.s 0 0x41020a003801 0x100808290000a2c 0x204c30098011065 [(15,.ds 0x7e [(40,.c 0 0x8000029200a804 0x304800200000840 0x28401009000824d),(55,.c 0 0x4000282002820 0x280820210000840 0x28400000800a269)]),(55,.s 0 0x80038280000a09 0x212003820 0x204018008013269 [(47,.c 0 0x810200003820 0x20400020a010848 0x284808008011061)])]),(40,.ds 0x5187f [(62,.c 0 0x34201280c 0xc0000290008840 0x800100d200900f),(57,.c 1 0x5200080c 0x10081019200b000 0x88003c0009a0f),(30,.c 0 0x10001024200280c 0xc0800210010840 0xc800004201924f)]),(30,.s 1 0x82005200000c 0x8c2001801b203 0x800024a009a6f [(62,.c 0 0x80400210010824 0x40020242002848 0x5a00b02f),(57,.ds 0 [(56,.c 0 0x212000026 0x300000240000802 0x200400058009825)])]),(39,.s 2 0x410080809200020c 0x10840810801300b 0x800029a001807 [(6,.s 1 0x4008008012000004 0xc0011a003002 0x4008008208003846 [(31,.c 0 0x8040020a003002 0x4140008200000042 0x410000808a003804)]),(5,.ds 0xff3782f [(0,.dc 0x39c06),(1,.dc 0xfe39cdf33c5e0b80d)])]),(62,.c 0 0x400390012824 0xc0020202000848 0xc0020098009067),(57,.ds 0 [(56,.c 0 0x292000824 0x300400300000800 0x200400198009027)])]
private def c12_24 : Cert := .ds 0x73db453cde2f0871f86605c06 [(40,.ds 0x70d4341ce4 [(55,.ds 0x3dcab [(12,.ds 0x771d66e4c6 [(61,.c 0 0x4000341200800 0x2080000210000800 0x84010051001001)]),(24,.c 0 0x4010340212800 0x2080800211000800 0x88400015101a001)]),(30,.s 0 0x2700800241000804 0x40010210a03810 0xe0001004120b005 [(16,.c 0 0x10240a10814 0x4940800210000800 0x4500800041011015)]),(24,.ds 0xc6 [(15,.c 0 0x4010301202804 0x6140800210800810 0x6104800101008005)])]),(55,.s 0 0x680000209011800 0x4820310202820 0xe0400810920b021 [(61,.c 0 0x4000340202820 0x2000000219001800 0x84008059009021),(42,.c 0 0x4000210212820 0x280040241000800 0x284000059009021),(30,.dc 0x1d773d4a3dcdd31cae1b82e)]),(39,.ds 0x1b639cc620c2f [(57,.c 0 0x1000c00210002824 0x304008300a00810 0x244800118201025)]),(5,.s 0 0x4c40140002820 0x40020210a18810 0x40400024921b021 [(61,.dc 0x1ea5d506),(56,.ds 0x1c6 [(50,.ds 0x1d773dc25d553430e631c7d [(16,.dc 0x1d55dcc5)]),(57,.dc 0x76dcf4307d),(59,.dc 0x1df5d50c2a882)]),(59,.c 0 0x820300203820 0xa00000250810810 0x200400149a13031),(57,.c 0 0x44000310202820 0x200840240800810 0x244400058809031)]),(28,.s 0 0x3c00040300212800 0x244000251800814 0x3e04440041009005 [(56,.c 0 0x204400341010804 0x100000210209800 0x1e04040051209005)]),(30,.ds 0x1763dcc72ac83 [(42,.c 0 0x200000241212804 0x140040200800810 0x200040049009005),(41,.c 0 0x20241a00814 0x1d40000200002800 0x1c0040004900b015)]),(24,.ds 0xc6 [(15,.c 0 0x1004440300202804 0x2140820201000810 0x144000109a08015)])]
private def c12_25 : Cert := .ds 0x2f [(1,.s 0 0x600400209013002 0x200086824000080a 0x740008049801828 [(59,.dc 0x1df6e8f538c6f1700e),(55,.s 1 0x48200000828 0x80068041012008 0x25900b822 [(47,.dc 0x75db95ed0d3d8df21467)]),(15,.c 1 0x40020210800820 0x140c60051802008 0x10000024900a82a),(28,.dc 0x7bdd770d574ecf6394671781b)]),(15,.s 1 0x4148020018808210 0x440c60151802018 0x450800024900aa28 [(61,.dc 0x6ed9741cae),(55,.s 0 0x4010800aa08 0x280820051000800 0x28c000249208228 [(58,.dc 0x1d76e90c4146f)]),(21,.c 0 0x100c40208008a08 0x640020251000810 0x70000004920a228)]),(12,.s 1 0x100008041000a18 0x180c68100811210 0xcc40341201828 [(59,.s 0 0x100c00341000a18 0xa80020210810800 0x388020041a11238 [(27,.dc 0x5f54a414f7378ba2a882)]),(28,.s 1 0x400008011001208 0x280448140810218 0x680000251811830 [(21,.c 0 0x680400241010800 0x2100048200000a18 0x2600040051201020),(50,.c 0 0x280400201811800 0x2500048200000a18 0x2604440011001020)]),(27,.c 0 0x680020209811800 0x2100848240000a18 0x70c008149201238)]),(28,.ds 0xe7 [(51,.c 0 0x600400241012800 0x8c0048210800818 0x6c8000051800030),(30,.s 1 0x900040041000208 0x8c0040010a12018 0x1c0000251800a30 [(46,.c 0 0x100400241012a18 0x6e40000210000800 0x6700000041a00238)]),(24,.s 0 0x400301012a08 0x9c0048200800810 0x1c4000011a00238 [(61,.dc 0x7a9be5d90539c6d08c1b)])]),(30,.s 1 0x300000041000a08 0x1c0c60000810218 0x2c8020241a10830 [(62,.c 0 0x420209a10800 0x8c0040200000818 0xc0400049002030),(13,.ds 0x5f06b [(27,.s 1 0x2400860009002000 0x2288860040a00010 0x680000249802830 [(9,.dc 0x771c96e54b43cf52ec4f)])]),(27,.ds 0x52cdf [(55,.c 0 0x680060041010800 0x2c00840008000208 0xa08000249200828)])]),(24,.s 0 0x100c40109000a08 0x8c0028000810810 0x1cc020209a10238 [(61,.dc 0x1ea5d90c4146d08c1b),(13,.dc 0x19e4306d)]),(27,.c 0 0x2c00860208002800 0x3c0008200810a18 0xecc000108a12020)]
private def c12_26 : Cert := .s 2 0x43c0828000810258 0x10c45810820201a 0x2cc030208a10842 [(7,c12_22),(25,c12_23),(45,.s 0 0x2300030200810840 0x8020029100081c 0x2288020099019257 [(58,.s 0 0x180000200a1a810 0x8210208001a4b 0x588010098809217 [(41,.s 0 0x220200a00824 0x108000200008a1b 0x40820000800b227 [(55,.dc 0x75dba6756b2b87d1b84d03405)]),(5,.ds 0x1fc2e [(4,.dc 0x19e39c6509c05),(55,.dc 0x1ba2b86e)])]),(60,.ds 0x788be2b86a [(56,.ds 0x1c53e8c51fc670cc1603c07 [(28,.dc 0x73dc35bce621c7e1943703405)])]),(5,.s 1 0x20000900120b 0x80220090a12018 0x80020299801a33 [(57,.c 2 0x10820000800921b 0x100000090a02238 0x8000298809823),(15,.ds 0x7e [(24,.s 0 0x88020288008a03 0x100200201802818 0x820001920a22b [(61,.c 0 0x2000000200202820 0x20021900081a 0x80000099a0a033)])])]),(13,.dc 0x7ad6e53cc62fcaa1a84b0cc16),(21,.ds 0xaa [(56,.dc 0xae0cc16)])]),(31,.s 1 0x100458000003218 0x384008088a1021a 0x204450208213862 [(54,.s 1 0x800821820a 0x1040458081002208 0x40000289218862 [(2,.c 0 0x1240450208012800 0x2000008200208a42 0x640008089218006)]),(62,.s 0 0x1080410280803800 0x804040208210802 0x100441800821b01e [(5,.c 0 0x80000280818812 0x800448209003808 0x440000921b032),(6,.ds 0x37 [(1,.dc 0x789dd5dd5751cde318bb0cc0e),(24,.c 0 0x1000450208203840 0x880008280808810 0x84000089a09054)]),(24,.c 0 0x1000450209003802 0x880008280808818 0x84000089a1b016)]),(2,.s 1 0x804048200210040 0x180045800800b202 0x4000289219a46 [(56,.ds 0x1e1765cf70d770dc0e [(15,.c 0 0x1204450208200802 0x100000200008840 0x704000089208006)]),(23,.ds 0x54cbc [(59,.c 0 0x410208013202 0xa00000200800042 0x200010089801a44)])]),(15,.s 1 0x180000080808218 0x110445000900221a 0x84000289808862 [(21,.dc 0x6fcff378ae)]),(24,.ds 0xc6 [(40,.c 0 0x104010200a12802 0x880000281000818 0x2084000081213252),(42,.c 0 0x80040009813002 0x104040200200258 0x4000289203862)])]),(0,c12_24),(5,c12_25),(30,.ds 0x50cf61fc67 [(41,.s 0 0x1088400208209802 0xc40020200800814 0xd0800004920b00e [(9,.c 1 0x40020008a03000 0xc0420200808200 0x24920ba04)]),(54,.s 1 0x2008800200208202 0x3240c50008012240 0x24800024921884e [(28,.c 1 0x4000005100080c 0x1040450010212040 0x8000241218a4e)]),(2,.ds 0x2f016 [(6,.ds 0x31834 [(56,.c 0 0x1000450218209802 0x100000241000840 0xd00000059209006),(28,.c 0 0x100845020020b002 0xc00000210800042 0xc08000051209804)]),(24,.ds 0xc6 [(16,.ds 0x51c83 [(42,.dc 0x1c16655439cbb),(28,.c 0 0x1000410200a11002 0x4908000210000202 0x5108410041001a04)]),(28,.c 0 0x100845020020b802 0x100000251800a00 0x2908000041209206)]),(28,.c 0 0x100845020020b802 0x2300000240810a00 0xe08000050a19006)]),(28,.ds 0xe7 [(51,.s 0 0x1c08050200002808 0x400210009810 0x1e8044004081b048 [(24,.c 0 0x1000450241002818 0x880000210810840 0x88000041819058)]),(24,.c 0 0x1100450241002a18 0x2880000200810840 0x180000051a1925a)]),(24,.ds 0xc7 [(15,.c 0 0x1000450241002818 0x2180800200800a40 0x88000049a0805a),(21,.c 0 0x1180450241002810 0x800000208210848 0x6180800049211250)])]),(15,.s 0 0x1204450209002802 0x6148820210800a10 0x630c80010920820e [(55,.s 0 0x280030200202840 0x200c840301000802 0x28c02010900824a [(58,.c 0 0xc830300200802 0x400000208002a48 0x48403001820a002),(28,.c 0 0x20c010301200802 0x2000040200002a48 0x28404011100a00a)]),(58,.ds 0x1d6 [(1,.dc 0x394dd0cc1e0580d),(50,.c 0 0x100c00208008a18 0x4030200802840 0x50401001800a21c),(6,.dc 0x75dc36757d5d8e72a836)]),(6,.dc 0x7c59d654e631c7e0cc26)]),(2,.ds 0x658bc19c16 [(6,.ds 0x6d0e631834 [(56,.c 0 0x1000450208201840 0x104008301000802 0xc04000119201046),(39,.c 0 0x1400c00300003800 0x44000219800842 0x140c008019203006)]),(54,.ds 0x6d0e4 [(39,.dc 0x73d9e4f8c72b883),(24,.c 0 0x1008450209002a02 0x6040820210000800 0x6008800109210206)]),(28,.s 1 0x4000210a10002 0x4108458110802200 0x430c018201210a06 [(12,.ds 0x67 [(56,.c 0 0x1000450211001802 0xd00008200000800 0xe04000111211006),(39,.c 0 0x7008400200001a00 0x204008300a10802 0x660c000111211206)])]),(24,.ds 0x19e65d4f378c621c6605c0e [(40,.dc 0x50d06)])]),(28,.ds 0xe7 [(51,.c 0 0x1c00450210002800 0x2c0008200810858 0xec8000011811040),(40,.ds 0x14331cab [(32,.c 0 0x100010300012a18 0x2ac0000200800840 0x7c0010011801258),(12,.ds 0x67 [(50,.c 0 0x184010200800800 0x2200000200010a58 0x2604010011011040)])]),(12,.s 0 0x3c80040200810800 0x104008210200a1a 0x3e04440110201042 [(24,.ds 0xc5 [(6,.dc 0x789df6597255ce6318bb2b40e)])]),(24,.ds 0xc7 [(21,.c 0 0x1000440200212840 0x6900008200000a08 0x61c0000011210250)])]),(24,.ds 0xc7 [(40,.ds 0x14341cab [(12,.ds 0x67 [(50,.c 0 0x184010200800800 0x2000000200010a58 0x2004810001011040)])]),(21,.ds 0x1772ac67 [(42,.c 0 0x80000201212800 0x100040200000a18 0xc0040009001040)]),(12,.ds 0x67 [(50,.dc 0x7ade364577)])]),(12,.ds 0x67 [(50,.c 0 0x4c50208000800 0x380028200810a58 0x3684030008811040)])]
private def c12_27 : Cert := .s 0 0x4108018082084210 0x4a20150016410 0x410d218340092641 [(3,.s 0 0x10242084400 0x8a08380001028 0x2098201c2011420 [(50,.s 1 0x12005028 0x4000838082080008 0x4004018210095420 [(15,.dc 0x5f87e1cc2d)]),(28,.c 0 0x9018200088000 0x200200342010008 0x24120815001d020),(54,.c 1 0x1000202018008 0x4008838082080008 0x4009018340098420),(15,.c 0 0x881028008c000 0x201020202000008 0x209a201c0008420)]),(54,.s 0 0x101c2082004 0x48020310008201 0x2090002c2018245 [(47,.s 0 0x800242002400 0x240000200010044 0x20100804201a405 [(5,.dc 0x6dd7b3282e),(40,.dc 0x6dd7b5086a0dc16)]),(39,.s 1 0x8092000204 0x4008008100092220 0x4009000292080065 [(10,.dc 0x3ec56)]),(10,.c 1 0x40020140000464 0x4040030082000040 0x4008010340008625),(5,.c 0 0x1c2082020 0x241020110010000 0x20900024009a221)]),(12,.s 0 0x209820200090040 0x104208340000634 0x2052201d2011464 [(0,.ds 0x5 [(28,.ds 0x1c2508e3 [(39,.c 0 0x4000110090024 0x301008100001010 0x205000212001025)]),(40,.c 0 0x104010140090414 0x201a00000001010 0x205000342011405)]),(40,.ds 0x142 [(47,.dc 0x17b51cf5328851985509415)])]),(57,.s 1 0x100800092000200 0x104a10140086624 0xc2003d2008425 [(4,.c 1 0x4208140002430 0x8818090088010 0x4a003d200a421),(39,.dc 0x70d9f6597f4f0ff334560b816)]),(15,.ds 0x1f42f [(6,.c 0 0x101010200086050 0x8800092008010 0xda003c0008444),(2,.ds 0x17 [(13,.c 0 0x4200342002004 0x4008830210000200 0x400d2101c0008205)])]),(5,.ds 0x2f [(16,.ds 0x85 [(0,.c 0 0x104800140004030 0x1000212014010 0x5208340010021)])]),(2,.ds 0x17 [(13,.ds 0x6a [(31,.dc 0x7c5865093b430fd3344b0d815)])])]
private def c12_28 : Cert := .s 0 0x21080102000a70a0 0x2002910200dc 0x201030091017034 [(9,.s 0 0x230000a26420 0x400000091024204 0x40120029101a424 [(57,.c 0 0x101028002f000 0x210a20620 0x201200090a09424),(12,.dc 0x19c16)]),(58,.s 0 0x500210000086424 0x400020210a18010 0x120020021846d [(51,.s 1 0x40020001000044c 0x230000817068 0x40801021000f424 [(4,.c 0 0x9010200018010 0x400020010001050 0x40120021001b420)]),(31,.ds 0x3f47d19437 [(3,.c 0 0x401000080a19000 0x400210000004008 0x101028008d420)]),(12,.ds 0x65 [(3,.c 0 0x1020200091000 0x400200210000008 0x401030010a01420)])]),(0,.s 0 0x1002102000a64a4 0x2200020210830090 0x2201220000019425 [(21,.ds 0xaf [(61,.dc 0x7ace731caa1dc27),(24,.dc 0x14b3147f)]),(24,.dc 0x7a9c752d473188a208771bc2f)]),(23,.s 0 0x80102908a00a0 0x22002202000300cc 0x2201020091813024 [(10,.c 0 0x2201020201021080 0x2102008204e8 0x209010081809424),(15,.ds 0x7e [(5,.c 1 0x1020090808000 0x220011882008 0x9200281008028)])]),(10,.s 0 0x9010280229080 0x21000202010240d0 0x10120008100d434 [(57,.dc 0x1cf70c1b),(3,.dc 0x16f434740f41f)]),(15,.ds 0x7f [(21,.s 1 0x20009100005c 0x100230000286068 0x10100029108e034 [(7,.c 0 0x10101028008e000 0x200020210200080 0x20122008120800c)]),(24,.c 1 0x202100000f0 0x103009008e010 0x12002810080ec)]),(21,.ds 0xae [(14,.c 0 0x1030281004080 0x22002002000100c8 0x2201000091210024)])]
private def c12_29 : Cert := .s 0 0x7010500400b60c0 0x6448860010821290 0x620d800240211660 [(59,.ds 0x7c5dd410c7 [(3,.s 0 0x30200a84420 0x808800181005008 0x2098003c1091420 [(28,.dc 0x6790439c77)]),(31,.s 1 0x100010000203230 0x900000080804614 0x801010200213464 [(19,.c 0 0x201010200a01040 0x800000281000010 0x201000081081074),(24,.s 1 0x801000200010040 0x800010080a07020 0x1010201213474 [(9,.c 0 0x1000281213000 0x10200804220 0x801010081805424)])]),(0,.s 1 0x100830010804010 0x820150292424 0x900010240884435 [(62,.c 0 0x340212424 0x800030210804010 0x1030041805435),(12,.s 1 0x20210a00430 0x300820150890014 0x201000341211425 [(40,.ds 0x143 [(47,.dc 0x17c2ec27)])]),(24,.ds 0xc7 [(5,.c 0 0x20140a16430 0x900800011084010 0x101800341082421)])]),(5,.ds 0x76dc7539022a89d2087419824 [(23,.dc 0x1f75290c414f5318ba27c6d),(30,.s 1 0x800000210000410 0x4008820010211210 0x4908800240087620 [(24,.ds 0xc7 [(62,.dc 0x1f51dc6f)])])]),(21,.s 0 0x800030210200404 0x100800201007200 0xa01000051017444 [(19,.dc 0x3dc9f19423),(4,.c 0 0x201030200203040 0x800800211000000 0x201820041011450)]),(2,.s 1 0x1020210810040 0x4108830010887200 0x4009800341011644 [(57,.dc 0x1df679815f90f1984e)])]),(25,c12_27),(45,c12_28),(32,.ds 0x7c5854fd061fc560d41f05805 [(61,.dc 0x7a9474f50c3187d1dc6f0bc1d),(57,.dc 0x73d874f50c1f44d0b81d),(5,.ds 0x850b807 [(12,.c 0 0x20300890420 0x500008110020218 0x4010002110a1421),(24,.c 0 0x3000b6420 0x140020011824210 0x101008201088629)]),(12,.s 0 0x41000183000b0280 0x40002021182009c 0x450101800108124d [(10,.dc 0x1f115c1e)]),(24,.dc 0xc621407)]),(39,.s 0 0x250c8002002a00e0 0x440000011827090 0x5008201207069 [(9,.s 0 0x404000200232400 0x440008090824220 0x245000291815420 [(2,.c 1 0x1008001003200 0x8200a14600 0x401000291233404)]),(16,.s 0 0x408800080a100a4 0x540008011005098 0x49800291005025 [(50,.dc 0x1c265d0f3f4e6314871c865)]),(57,.s 0 0x1488002908a40a0 0x400820022049c 0x245000090a05424 [(13,.dc 0x73db36797e4f4e32ec6a05805),(0,.dc 0xe70bc06)]),(31,.ds 0x3fc6d [(2,.s 0 0x1010002810a7000 0x24400002008200c0 0x2401008081201484 [(50,.c 0 0x401000081827080 0x25040002000200c0 0x5008201083444)]),(10,.c 0 0x2401000081021080 0x504008200200498 0x45000281a05460)]),(10,.s 0 0x2109800201021081 0x400082008240d8 0x45000001a05465 [(58,.c 1 0x40000800080001c 0x10c808200a00430 0x44400020020546d)]),(2,.ds 0x1956193e430e52b43305406 [(58,.ds 0x1d7 [(14,.c 0 0x40c000000204004 0x400808010000000 0xd800210200045)])])]),(31,.s 0 0x4040402002b24a0 0x5400500008242d8 0x145010280a0d430 [(61,.c 1 0x41000080809000 0x44010200a06420 0x500028120943c),(57,.ds 0x1cf70942 [(2,.s 0 0x10102800af080 0x140040200820480 0x205040080209404 [(9,.dc 0x1cf6dd522fc771544b)])]),(2,.c 0 0x5010500810a7080 0x4400402008282c0 0x5000281219604),(24,.ds 0xc5 [(15,.c 0 0x10105008008e080 0x400400018002d8 0x5000281208638)])]),(3,.ds 0x3181e [(16,.dc 0x2142f),(57,.ds 0x1cf66877 [(47,.dc 0x1b75ed0c3d4ba2a87e),(15,.dc 0x3dc7e)]),(15,.ds 0x7f [(61,.dc 0x7adb7430f539cc72e8aa1f877)])]),(0,.s 0 0x25008500000a70a0 0x444060051820494 0x501024100f425 [(16,.ds 0x87 [(21,.ds 0xae [(14,.dc 0x755875ed535090c398c51c816),(24,.c 0 0x8002102100a4 0x141000241000090 0x1850051001025)]),(24,.c 0 0x4840240010004 0x1400102108040b0 0x145010041815025)]),(57,.s 0 0x3040500400a6084 0x40040210a204b0 0x205000240209425 [(47,.dc 0x73db75ed0c2fcaa1dc560b827)]),(21,.ds 0xae [(14,.c 0 0x302102044a4 0x2400840241000080 0x401000051208425)])]),(15,.ds 0x7f [(61,.c 0 0x101020020e010 0x2040000010804030 0x45000251808424),(24,.ds 0xc6 [(6,.ds 0xd417 [(10,.c 1 0x44000200a00440 0x140050041804050 0x410c80024120c414)]),(2,.c 2 0x4044820051880604 0x148030210a0e000 0xc040241208484)]),(2,.ds 0x17 [(9,.dc 0x43c15)])]),(2,.ds 0x17 [(9,.ds 0x65cc62bc8715c4d [(12,.dc 0xf72a866)]),(12,.s 0 0x250c8400410a0484 0x4010402108300c0 0x5030241211444 [(57,.c 0 0x3090102000a1080 0x840210a20080 0x205000050a01404)]),(24,.ds 0x31885 [(6,.c 0 0x1090102410a2000 0x40840200824040 0x45000051a06444)])]),(24,.ds 0xc6 [(16,.dc 0x1f1675875f8f72e8871984e),(6,.dc 0x1f1679875f8f719837)])]
private def c12_30 : Cert := .s 0 0xc0000390a36090 0x4082281210c9 0x61cac000b8885251 [(25,.ds 0x1c33284b0b415 [(10,.ds 0x1f17399a5e8fa33455 [(5,.s 0 0x88001aa001001 0x3c0008120004218 0x2c000020a005421 [(46,.dc 0x1b6675773287419c560b805)])]),(16,.s 0 0x400ac00300010024 0x1c0008280004219 0x40ca80009a005025 [(29,.dc 0x6e9b543cfd3b0cf1d405)]),(32,.s 0 0x2c0000300006040 0x410200820008023c 0x42c200001a085064 [(0,.c 1 0x4102008000080034 0x100008118007010 0x400200021a085025)]),(57,.ds 0x1cf [(0,.c 1 0x2808010000034 0x100008202086010 0x2c0023a001025)])]),(58,.s 0 0x4800001a8807000 0x10a80812008023c 0x40a800208393064 [(28,.s 1 0x1c0008010804218 0x10800810029223c 0xc8000310b04065 [(12,.ds 0x67 [(2,.c 0 0x400000310210004 0x108008200980200 0x508400010081245),(46,.c 0 0x400400010211020 0x508008200880210 0x8000210381269)]),(46,.ds 0x173 [(19,.c 0 0x400400000080024 0x440000210b00050 0x820038006d)])]),(54,.s 2 0x402808000180604 0x2408128312049 0x40040022800044d [(51,.c 0 0x8400228012000 0x40008200100068 0x440400028012464),(31,.s 1 0x4000800030004c 0x404000a8012040 0x240822839242c [(9,.c 1 0x408028012200 0x8280300220 0x400400228312424)]),(5,.dc 0x1d16dd763b8de15c2f07806)]),(0,.ds 0x6 [(13,.c 0 0x400300302024 0x82808220800010 0x480008008b00035),(46,.dc 0x5c8bb1d057),(10,.c 0 0x800300200424 0x180008220904010 0x580008008a05435)]),(46,.s 1 0x100408000012418 0x100008080b05078 0xa400200393660 [(2,.s 1 0xa000200980240 0x400080917040 0xa008280285604 [(56,.dc 0x1c429836)])]),(10,.s 1 0x180008020904018 0x88001a8101248 0x180008208a05670 [(2,.s 0 0x400000288805000 0x108800220100240 0x508808008201604 [(32,.dc 0x75dc24ed0513836)])])]),(60,.s 0 0x10a800301292200 0x40008218904018 0x114a800099885211 [(29,.ds 0x1ce70cee12c3708c16 [(19,.dc 0x1cf4f8eb31cba0cc27),(51,.c 0 0x1240000201007000 0x220810458 0x248008001815414),(10,.dc 0x1e273cfa3b4c52b856)]),(10,.s 0 0x1008000281001001 0x340008208804258 0x248000189a05445 [(47,.ds 0x795ce5e8c72f8ae298670d807 [(2,.c 0 0x1000008200000404 0x200800200b00040 0x240008009b05445)]),(20,.c 1 0x810000061c 0x1240008089005218 0x240000309105445)]),(6,.s 1 0x40008019805010 0x1000808180802014 0x40800399305044 [(19,.c 0 0x1040000198001000 0x8300b00050 0x40000219381044)]),(57,.ds 0x1cf [(28,.c 1 0x40008010b0001c 0x340000110887010 0x20800830030120d),(2,.s 0 0x1008800380003000 0x142008208804201 0x1240000008b07005 [(19,.dc 0x414fe28c9a)])]),(2,.ds 0x16 [(56,.dc 0x1c331ca6),(9,.c 0 0x1040000219007000 0x8280900200 0x40000199b15004)])]),(57,.ds 0x1cf [(0,.s 0 0x3000003002a6084 0xc2008210920490 0x2c0400138a01415 [(47,.dc 0x1be6d57a2ecaf1d46f0bc26),(5,.ds 0x2f [(55,.c 1 0x2008200080420 0x8118222000 0x20002381a1421),(4,.c 0 0x20003002a2420 0x200400238021010 0x202408028181421)])]),(2,.ds 0x15 [(56,.dc 0x70ce529855),(9,.ds 0x1544b [(20,.dc 0x1ce5c8ff394de29c66)]),(10,.dc 0x6697a2b455)]),(10,.ds 0x7199a5e8fa2b45512c2d [(20,.dc 0x739c36fcde2946615c23)]),(5,.ds 0x2d [(9,.dc 0x2944b)])]),(10,.s 0 0x2188808200824090 0x2291212c9 0x180008109a05635 [(54,.c 0 0x8808380320004 0x20400002000206e0 0x4040802930042d),(46,.s 1 0x408001001219 0x8080b24258 0x400201b014e1 [(2,.c 0 0x408200220484 0x21080002009202c0 0x2108008081205605)]),(31,.c 0 0x800002a0925020 0x21000002090202d8 0x10000802930163c)]),(5,.ds 0x31c2d [(9,.dc 0x2944b),(61,.dc 0x7a9052b46d)]),(2,.ds 0xc62ec15 [(56,.dc 0x70ca5),(9,.dc 0x31cbe2944b)]),(24,.ds 0xc6 [(23,.dc 0xbb1981f)])]
private def c12_31 : Cert := .s 0 0x21c88202900a4090 0x6000002411200cc 0x6c06601d1006414 [(9,.s 1 0x400200d0100024 0x240460119007000 0x2000002c910d224 [(17,.ds 0x725b15dd6e418fb2908b1bc56 [(28,.c 0 0x200400300123000 0xc0000211020200 0x2c0200051101024)]),(16,.ds 0x1b75b15439c83 [(55,.c 0 0x480000119011000 0x800240300000200 0x4000002d9101220)]),(45,.ds 0x78dc96ed6e3eca41bc56 [(28,.c 1 0x10103020 0x8000021000c200 0x20020020110b224)]),(55,.ds 0x1d7 [(59,.c 0 0x80020289001200 0xa00000210100000 0x200000149103620),(10,.c 0 0x80060380108000 0x600040109001200 0x600000249109420)]),(10,.s 0 0x4003c0100024 0x240000209005200 0x1e400400c9105424 [(41,.c 1 0x40020009105000 0x420300108200 0x4000024900d624),(15,.ds 0x1523d47e [(5,.ds 0x2d [(58,.dc 0x1d76d4fd3dcde28c7515c4e)])])])]),(16,.s 0 0x488c001800100a4 0xd40240009004098 0x148800389104035 [(60,.c 0 0x108a00340010004 0x40000219104018 0x10402001d9015015),(30,.s 0 0x1c0400209014090 0xc00840210000089 0xd4004004910403d [(51,.ds 0x6cd9e19823 [(14,.dc 0x1db7519f54d0f3981b)]),(12,.ds 0x1c339866 [(4,.c 0 0x400040110030 0x400840019001010 0xc00000259101021)])]),(28,.ds 0xe7 [(56,.c 0 0x500240100000024 0xc00040210110080 0x600301111025),(12,.dc 0x19817)]),(12,.ds 0x66 [(2,.c 0 0x108800280100004 0x800640300010080 0x400600189111005)])]),(59,.ds 0x77507 [(0,.s 0 0x100c00340082020 0x800020210100404 0x900000059087425 [(55,.s 1 0x20040182420 0x820119101000 0x800000259083421 [(62,.c 0 0x80020340002420 0x800000218100000 0x800000159003421)]),(4,.ds 0x774f738cc72989f19823 [(57,.dc 0x1ce1bc2f)]),(57,.c 1 0x800150000424 0x300c00018087000 0x200400348101425)]),(46,.s 1 0xa00020010101040 0x80040005100201c 0x20002024118147c [(14,.ds 0x7757652cfb318a41cc340bc1c [(28,.c 0 0x200400241004000 0x800000210100048 0x4a08000051004024)]),(31,.dc 0x3fc1c)]),(12,.s 0 0x108800209080018 0x8000003d0000024 0x2000201c910107c [(55,.ds 0x6f8e61581b [(27,.ds 0x1023e8f637c9f [(5,.s 0 0x880020288000000 0x241180408 0x808800149081420 [(57,.dc 0x1cf)])])]),(10,.dc 0x1c63e857)]),(27,.ds 0x6fd4b418f6374770b82707416 [(10,.ds 0x56 [(31,.c 0 0x380000209004010 0x800000280100048 0xa00000089000434)])]),(5,.dc 0x1db53d053d4c629c2d)]),(60,.ds 0x1e55bd07 [(0,.s 1 0x40020018007010 0x340a20151080014 0x20020034910f005 [(62,.dc 0x7d8731ac57),(10,.dc 0x73857)]),(12,.ds 0x1ce3f4e5378c619457 [(41,.dc 0x52c1e)]),(15,.ds 0x7e [(14,.ds 0x19e5f94a39472 [(27,.c 0 0x400882008800c000 0x1000000200104448 0x5208200349008404)]),(41,.c 0 0x5108000208082000 0x40020200108018 0x410820014918840c),(54,.ds 0x6dcf537c16 [(32,.c 0 0x240000209082000 0x1000000210100448 0x1240000119008404)]),(27,.ds 0xde [(31,.c 0 0x300000009082010 0x1000200200000458 0x1200000289108404)])]),(27,.s 0 0x1108800240082400 0x22030010004c 0x124020014900641c [(31,.c 0 0x1100000288086000 0x240200201100048 0x340200009086414)])]),(0,.s 2 0x40c20210108011 0x140220150086434 0x2403401284a5 [(55,.s 2 0x4400800009181001 0x2000260140102420 0x4002003490234a1 [(28,.s 0 0x26800400410a0080 0x4000401100230a0 0x28000034110b021 [(45,.c 1 0x2000000030a0 0x802000110a0000 0x8000021110b0a1)]),(15,.s 1 0xa400400004a0 0x80a60009082000 0x24918a4a1 [(32,.dc 0x4183c)])]),(12,.c 0 0x2500a401400a04a4 0x600460019021090 0x200600349101425),(27,.c 0 0x5002001400a64a4 0x2640860009020090 0x240200349108435),(24,.ds 0xc7 [(5,.c 0 0x61008600400a4020 0x40600111026410 0x410060034118a421)])]),(5,.ds 0x3d4df19c2d [(42,.ds 0x7d5c567d523189d1fc6a [(10,.ds 0x7c5ce709ba5510d3fcde [(30,.c 1 0x4008000008109008 0x200040041104018 0x420800024900d430)]),(57,.dc 0x1c26dd9a54ca52687e1dc6d)]),(46,.ds 0x177 [(58,.s 0 0x400400200108000 0x540020090005018 0x400202d018f420 [(51,.ds 0x1d66750c3d8a31b86515827 [(15,.dc 0x7519e438f51b455)])]),(15,.s 1 0x40020010108008 0x404200d1006010 0x2c118c438 [(57,.ds 0x1cf [(31,.dc 0x1b13f81c)])])]),(15,.ds 0x1bf6dd4b3fce73787e1dc1e [(57,.dc 0x1be3f8e637c1b),(58,.ds 0x1d453d0e09c1b [(27,.s 1 0x20008108018 0x4088201c0102000 0x40000024808a438 [(14,.c 0 0x882028000c000 0x400000208100008 0x408a00148008420),(45,.c 0 0x580020088008018 0x408000200180000 0x10820020808a438)])])])]),(12,.s 0 0x2108e403000a0480 0x800202901200dc 0x680660199001414 [(30,.ds 0x1d65d4f6 [(42,.dc 0x1cf554f7398de31c6615415)])]),(15,.s 0 0x2108e40300082480 0x2400002091040c8 0x2c064019900e414 [(41,.s 0 0x1c0020200086090 0x20034110048c 0xc0620149008414 [(51,.ds 0x19d5c876 [(58,.ds 0x1d7 [(45,.c 0 0x480020008006018 0x8000200108010 0x40820020800a40c)])]),(58,.s 0 0x480020040084404 0x540600100002018 0x60034018a40c [(27,.c 1 0x400020008000018 0x2020018e010 0x40020034810840c)])]),(58,.ds 0x1d7 [(14,.ds 0x6757d39c72 [(30,.c 0 0xc0001800c000 0x8000200104048 0x408000258008404)]),(54,.s 1 0x40000009010004c 0xc00140182448 0x4080002d008a404 [(27,.dc 0x3ecde1b817)]),(30,.dc 0xf73787e1bc55)]),(30,.ds 0xf6 [(42,.s 0 0x300000240186040 0x8004021100041c 0x288000059108454 [(54,.c 1 0x40000018100048 0x804020010a048 0x48000259088404)]),(46,.c 0 0x23080002400840c0 0x40400211002490 0x20040004110e44c)])]),(27,.ds 0xdf [(2,.c 0 0x23488002080a4080 0x2603001224c0 0x6402401c9006404),(30,.c 0 0x61088602080a0080 0x2c00002001240d8 0x47c8000049086410)])]
private def c12_32 : Cert := .s 0 0x12c0000282824090 0x102e40320002288 0x2c064016088643c [(51,.s 0 0x12c0400200826090 0x8240228029088 0xac800001a80d414 [(5,.s 0 0xc8000210824010 0xa0044022a021008 0x2c0600078807430 [(15,.ds 0x6fdb73b8de2fc7e1dc27 [(46,.dc 0x17638c1e)])]),(30,.ds 0xf6 [(54,.c 0 0x8400228028088 0x1040040212022480 0x120044006a00a40c)])]),(59,.ds 0x1dd408f6394df [(19,.c 0 0x800002c0880024 0x200400330001010 0xa0040016808102d),(0,.ds 0x6a19c07 [(5,.c 0 0x180000140806430 0x202c00038001010 0xa00400348003421)]),(12,.s 0 0x1808003c0800010 0x80200021000042c 0x382400078801434 [(9,.c 0 0x2804002a8801000 0x800000210000200 0xa00400178001424)]),(5,.c 1 0x102800038000218 0x802c00330002400 0x9000002c8804638)]),(28,.s 0 0x640340022024 0x1100000212021288 0x12c02000528050b4 [(19,.s 1 0x20015000009c 0x1000440012009091 0x60034008902d [(23,.ds 0xbc [(7,.c 0 0x20034008000c 0x200000210800080 0x20060014080900d)])]),(15,.c 0 0x1200240342002084 0x1400002108042b8 0x2c060015080c025),(0,.c 0 0x100200340026024 0x2c0000212820090 0x12c0640140801035)]),(12,.s 0 0x1080040282821081 0x1028002000a02bc 0x1202e40122081025 [(30,.ds 0xf737457 [(47,.c 1 0x4282001c 0x10008002008004b0 0x100000024a0214ad)]),(27,.s 0 0x820402808a04a0 0x30024010002029c 0x20220030a081425 [(47,.c 1 0x282001c 0x10008002008004b0 0x100000020a0214ad),(60,.c 1 0x10020010080001c 0x1102000280880410 0x220030808160d)]),(10,.ds 0x57 [(47,.dc 0x1bd5e8bd)])]),(0,.s 0 0x10020002420a24a4 0x2c0a40220824090 0x2c240004888c435 [(56,.dc 0x70d6e549063b48a),(32,.c 1 0x20000020804a4 0x24000010a806090 0x2420002088ac435)]),(27,.ds 0xde [(55,.c 1 0x4000a028088 0x2840382080280 0x22002480aa628),(15,.ds 0x7f1b417 [(42,.dc 0x18d548ff1a82306c15),(45,.ds 0x16d [(19,.dc 0x1cf5ac7e06c15)])])]),(15,.ds 0x7f [(42,.c 0 0x4028000a000 0x3c0000200804218 0x2c20000c088c424),(45,.ds 0x16d1b417 [(19,.dc 0x1cf5ac7e06c15)]),(13,.dc 0x3f46a)])]
private def c12_33 : Cert := .s 0 0x4003400b24a4 0x21c2820210824090 0x1cc0060052884435 [(29,.s 0 0x3c000002020b2080 0x1c0020241804010 0x3d8000006302d091 [(2,.s 0 0x100000240096404 0x3c40020202820080 0x3c000000620b9485 [(24,.ds 0xc5 [(15,.dc 0xc62683c)])]),(5,.s 0 0x20000202000b4020 0x540000043826410 0x40000026308b421 [(59,.c 0 0x20240092420 0x980000200804010 0x180000061887431),(55,.dc 0x7adba)]),(10,.dc 0x1ea22856)]),(45,.ds 0x16e26865 [(15,.s 0 0x30002002020004a4 0x100020219886090 0x18020000908e425 [(49,.ds 0x62cbd1a827 [(58,.dc 0x75dba6396b5290d2e8721bc24),(41,.ds 0x1bf53cdd [(24,.c 0 0x1082000200008084 0x2202008020b0 0x220000900e025)])]),(58,.dc 0x75dc226872)]),(24,.ds 0x374c5 [(60,.c 0 0x1000200200012404 0x4102020210880010 0x4102200009095405)]),(27,.ds 0xdd [(60,.dc 0x7dde271d8f52cbb27c861d423)])]),(12,.s 1 0x400020019801011 0x4002c60150880034 0x7c0200024b0a10a5 [(16,.s 0 0x180400340810010 0x8028402120000a4 0x582800059801035 [(60,.dc 0x789c762d7b418e32fc8609c16)]),(10,.ds 0x57 [(62,.c 0 0x80020340800424 0x1800040202020090 0x180044014b021425)])]),(15,.s 0 0x70028402020800a4 0x1c0020251804090 0x4182c0004908c035 [(58,.s 0 0x580000240806400 0x42820210080034 0x402c0004808a425 [(32,.dc 0x1d76390d410df2786f0b816)]),(13,.s 0 0x10c0060212802090 0x20028003400000a4 0xc0420158808035 [(24,.ds 0xc7 [(5,.c 0 0x4002440340002020 0x20c0820211000010 0x40c2000059808031)])]),(32,.s 0 0x3180000302804080 0x42020110080434 0x300200020a0884a5 [(24,.ds 0xc7 [(5,.dc 0x1ea6fd8e2ec9a1dc560b827)])]),(10,.dc 0x7c5be6dd7b3d8c62fc560bc26)]),(27,.s 0 0x1c0000300816090 0x20028602400804a4 0xdc200004a8a4435 [(60,.c 0 0x1000000340012404 0x4142820200880010 0x4102800149094405),(24,.ds 0xc6 [(23,.dc 0x1062e86e)])]),(24,.ds 0xc6 [(5,.s 1 0x20050882420 0xc0c60111804010 0x8c00002410a6431 [(16,.dc 0x17c550e72f883)])])]
private def c12_34 : Cert := .ds 0x1533742e [(9,.s 0 0x80020208039200 0x800640323022000 0x406001b980f220 [(58,.s 0 0x480020290805000 0x400228018200 0x40060017801b020 [(54,.c 0 0x40040002801a000 0x440020210000200 0x4003e8008220)]),(30,.ds 0xf5 [(54,.dc 0x176548f73b8cf2184b),(28,.dc 0x6f972548f738cbe2186d1944f)])]),(12,.ds 0x23065 [(59,.ds 0x1db3b4c5 [(30,.c 0 0x80420229811000 0x800000250000018 0x410ac00069081038)]),(30,.s 0 0x21888002408b0010 0x40006020b020008 0x48200007b811038 [(46,.c 0 0x400400243030008 0x610a0202108a0010 0x650a000043081028)]),(24,.ds 0xc5 [(61,.dc 0x1ea5d506)])]),(15,.s 0 0x2108c00228088000 0xc0060292804018 0xc06201f880e030 [(49,.s 0 0x8046018800c008 0x440040143802010 0x40240024b00a028 [(45,.dc 0x16b2e824)]),(58,.ds 0x75db352cbb08c1e [(14,.dc 0x1d467d7b5290f3e8eb38c72),(55,.dc 0x751ba67d7b5290f3e8eb38c9f)]),(24,.ds 0x14b31c1e [(23,.dc 0x5dd6f41cfd398bd1bc1f)])]),(30,.s 0 0xa440220092020 0x2c4006003a820010 0x2d8a00024b0a4020 [(47,.c 0 0xc0000209834010 0xc00800202022008 0xc4000004b006038),(3,.ds 0x1f [(61,.dc 0x7a977)])]),(24,.s 0 0xc0020288834010 0x2800640321022008 0x414ae00129092038 [(28,.dc 0xe620876)])]
private def c12_35 : Cert := .s 1 0xb40120500048 0xc0003080a104049 0xc00a419ba408101 [(39,.s 1 0x108008104049 0x809893300008 0x801099414541 [(29,.s 1 0x4000020210448 0x4000018a3004048 0x404009803610500 [(0,.c 0 0x2000008000414500 0x4001820204000 0x404009803600501)]),(32,.c 0 0x2000000911410500 0x402009102100008 0x40000101b404549),(58,.s 1 0x400801018000009 0x801890314040 0x400008808710549 [(49,.dc 0x197)]),(50,.c 1 0x100013500508 0x480188a110048 0x4008819414541)]),(30,.s 1 0x921018004041 0xc08871812200008 0xc0004004a414549 [(29,.s 0 0x801082020c001 0x2800021002014048 0x2000020061418541 [(58,.dc 0x75d4b49c850cc1e)]),(20,.s 0 0x40097101000c000 0x408140809100049 0x8801859418501 [(61,.c 0 0x110011404500 0x2000101040100008 0x2000000859408501),(59,.c 1 0x100040510548 0x831011104048 0x800801859410501)]),(24,.ds 0xc5 [(16,.dc 0x19951883),(15,.ds 0x7f [(42,.dc 0x5512739c1c)])]),(15,.ds 0x6791e2b87e1cc07 [(6,.c 0 0x400150808204040 0x440a941012008000 0x400a800848608540)])]),(50,.s 0 0x404170808014040 0x402940023500008 0x68018b9418140 [(61,.c 1 0x101411500500 0x4011c80104000 0x4010839408509),(10,.ds 0x1d747d173accf318b615c33 [(47,.c 0 0x80000040c100 0x4010c00104440 0x40401080b408509),(0,.c 0 0x400170001004500 0x404141c02100000 0x4000829408501)]),(0,.s 0 0x4170028414000 0x2141430108100 0x40400181b418101 [(47,.dc 0x1975e94747cdf32c7e1d046)]),(34,.ds 0x113 [(3,.dc 0x1463e8e72141e)])]),(34,.ds 0x4501f [(16,.s 0 0x150500314000 0xc0294012a000009 0xc0000049b710109 [(51,.c 0 0xc00150038004000 0x8140023500008 0xc08000419410100)]),(21,.s 0 0x170028204048 0x28021404a0008001 0x800000099608549 [(47,.c 0 0x400010001404500 0x400800400200040 0x800000409608549),(58,.c 0 0x400030400004500 0x402000038200048 0x488608549)]),(10,.s 0 0x897018040c000 0x2c0014002a100048 0x2c0880058b408500 [(0,.c 1 0x403500500 0x970522104000 0x800940129408501)]),(24,.dc 0x3147f)]),(21,.ds 0x314af21c7f [(58,.ds 0x1d16396c [(0,.c 0 0x2101021c100 0x2a10020404400 0x402011818408501),(10,.dc 0x1263f8ec2d455)]),(59,.s 0 0x120028214041 0x802111820000408 0x2010899404541 [(47,.c 0 0x10801604500 0x800000014040 0x800000009410549)]),(0,.dc 0x5f12415406),(10,.c 1 0x340828200048 0xa710a000c008 0x801889608540)]),(16,.ds 0x31486 [(47,.dc 0x17c478b52981f),(42,.dc 0x154378a7)]),(10,.ds 0x3b056 [(47,.c 0 0x10001404500 0x800000108048 0xc0080080b408501),(24,.dc 0x3147f)]),(24,.dc 0x3147f)]
private def c12_36 : Cert := .s 1 0xa40020040849 0x20a79822200000 0x20038040052d49 [(19,.s 0 0x619b2201100 0x20040128108049 0x200284d8089101 [(45,.c 0 0x20010090089100 0x20221000300048 0x2189b309101),(40,.ds 0x1473147e [(50,.dc 0x1ac65d42498eb3349a19405)]),(50,.s 0 0x4040828080048 0x20049422108001 0x24028098009149 [(24,.ds 0xc5 [(41,.dc 0x52d15)])]),(24,.ds 0xc5 [(39,.dc 0x4ec37)])]),(32,.ds 0x12445103394cc314a420c6b [(12,.s 0 0x2020020108010041 0x2019102100c08 0x22018019001d41 [(35,.ds 0x11a [(41,.dc 0x534c7)])]),(15,.s 0 0x20030108000041 0x2000d03100c08 0x22001c19008d41 [(61,.c 0 0x1901002500 0x2020000518008000 0x2001001910ad09),(13,.c 0 0x11200a100 0x2020d01100840 0x22010c19008901)]),(35,.dc 0x4781c),(27,.ds 0xde [(11,.c 0 0x8500012900 0x2000021003000848 0x2000940b000109)])]),(31,.s 1 0x20248008018008 0x258082303008 0x2001040931b500 [(29,.s 0 0x20000c03212400 0x24010020040048 0x4010c83049500 [(39,.c 0 0x2020000883041000 0x24000020210048 0x4008081253500),(61,.c 0 0x2020000880049000 0x24010020202008 0x401048124b508)]),(18,.ds 0x11f25c36 [(13,.c 0 0x20010808242040 0x2022048402100000 0x200004088b040140),(20,.c 0 0x2000040881050000 0x20050008100048 0x20018489040500),(21,.c 0 0x20000808250048 0x2022058400000400 0x58089040548)]),(11,.s 0 0x2000080a218800 0x258400002848 0x2005808901b108 [(61,.dc 0x7a9974ecaf),(50,.s 0 0x2005008000a800 0x400080a010848 0x24000c89019140 [(39,.dc 0x4ecca)])]),(6,.s 1 0x20018400100040 0x4200c03302440 0x2421808100b500 [(42,.c 0 0x24040808200040 0x22000480109000 0x400088920b540),(27,.c 0 0x2000008a209000 0x26208400100040 0x420000920b540)]),(35,.c 0 0x2024000802212400 0x22248000108008 0x600008131b500),(50,.ds 0x1eb63153450fd37ca41941f [(10,.dc 0x1461fc56)])]),(28,.s 0 0x2020040002040849 0x2c218c00200000 0xc010810249949 [(16,.s 0 0x2c010811240000 0x20248002101009 0x4000453151101 [(11,.dc 0x65d6f4f4f732c871985d11805)]),(30,.c 0 0x28010841202100 0x2020040012049000 0x5114b949),(20,.ds 0x19a5b9574fd1a318a31bc33 [(50,.dc 0x1961b807)]),(13,.ds 0x6a [(61,.dc 0x11a398c52547e1bc5d11805),(24,.c 1 0x248401000100 0x2025801020a000 0x20000c11048941)]),(24,.ds 0xc5 [(15,.dc 0x11d454e61f85d1183306c05)])]),(34,.ds 0x54d4b50d1437ccc314a421c7f [(29,.ds 0x7b0ee [(18,.c 0 0x8010020212500 0x2020020422000040 0x20020001052549)]),(47,.ds 0x17b [(21,.c 0 0x10401202d00 0x20800000010840 0x20000409058549),(40,.ds 0x146 [(6,.ds 0x34 [(25,.c 0 0x20800000040840 0x24010402002400 0x401000004ad40)])])]),(21,.c 0 0x70001202500 0x2022040408018000 0x2000000905ad49),(50,.ds 0x7b0a6 [(49,.c 0 0x2005000001a100 0x26020400000040 0x402000b018149)])]),(50,.s 1 0x1003102508 0x407180a110048 0x2400880901a541 [(29,.s 1 0x4010020002448 0x2000020823010049 0x401080300b501 [(36,.c 1 0x1020008140 0x2020018020010440 0x20019003009501),(39,.dc 0x13d46c67)]),(47,.ds 0x17b [(40,.s 1 0x20800000018000 0x810000100849 0x2000000111b949 [(10,.c 0 0x20800000009100 0x24010000100440 0x4010003009509),(25,.c 0 0x2000000200b100 0x24800000010040 0x4010000019949)]),(12,.s 0 0x24800808010040 0x20008002100c08 0x4008809011d40 [(0,.c 2 0x800b101101 0x4808800110400 0x400080b011c01)]),(11,.c 0 0x800001002900 0x400080a010848 0x2400880901a141)]),(11,.s 0 0x70001003900 0x20009002008809 0x2400880901b141 [(61,.dc 0x7a945)]),(12,.ds 0x66 [(10,.dc 0x1eb6bd9151d3f474dd15c35)])]),(20,.s 1 0x200009041049 0x271800108048 0x184915b501 [(39,.c 0 0x2028000800012500 0x20809001100008 0x801009053541),(47,.c 0 0x20010840012500 0x20800001100048 0x80004905b501),(61,.dc 0x1eb518c5),(51,.ds 0x19e [(18,.c 0 0x8050809040000 0x20061000100048 0x20020049052540)])]),(27,.s 1 0x20068008018000 0x69002242849 0x20000049058d49 [(47,.ds 0x17c [(12,.c 0 0x20008040210500 0x20800000000848 0x804b001d49),(39,.dc 0x13d31c36)]),(45,.s 1 0x20000b003048 0x20221000208049 0x2000000b01b501 [(11,.dc 0x14e37ccb314871ac5d11805)]),(12,.s 1 0x2000100a000049 0x29042210c08 0x20008049001d41 [(42,.c 0 0x1040210d00 0xa040001001808 0x2a000049011541)])]),(12,.ds 0x66 [(3,.ds 0x17e3181c [(11,.s 0 0x28010841200800 0x2020248002001008 0x2000060043011900 [(47,.dc 0x1ae5fd464f8f532cc52085c)])]),(11,.s 0 0x20019802200801 0x2020a60040010040 0x218041011941 [(51,.c 0 0x20021802010840 0x8258000001800 0x28030041011140)]),(24,.ds 0xc5 [(16,.c 0 0x20001840210100 0x22a58020000000 0xa018041011101)])]),(15,.ds 0x3147e [(6,.s 0 0x28801802208000 0x22210020000840 0xa81004100ad00 [(42,.dc 0x1af6698e551253d87f17856)]),(11,.s 0 0x28010800208801 0xa40043002808 0x2002104300a109 [(61,.dc 0x7ad6f)])]),(24,.ds 0xc5 [(16,.dc 0x12620c07)])]
private def c12_37 : Cert := .s 0 0x21081421000c0849 0x152112b03000 0x18440343949 [(45,.ds 0x16e2d4851f45c [(24,.c 1 0x200010009148 0x210000b92048 0x10811b09901),(35,.ds 0x11a [(56,.c 0 0x812209100 0x100200000410000 0x200010519941)])]),(50,.s 0 0x104152000492040 0x14a012900809 0x4008401511949 [(61,.c 1 0x2000100401003100 0x2000002c10c08000 0x18011d0b909),(35,.ds 0x11e [(15,.dc 0x318b51f437),(22,.c 0 0x100140010083100 0x4140802110048 0x4008810411941)]),(15,.dc 0x197398c728c7e174460d405)]),(16,.ds 0x1424f91a31cb72a8a625c85 [(56,.c 0 0x140911211100 0x100148542100000 0x100018051441901),(12,.dc 0xb5)]),(15,.ds 0x11e458b51f41f [(24,.s 0 0x2108142110a88000 0x152900100849 0x10c51b08901 [(13,.dc 0x44c6d)]),(30,.ds 0x679422b87e1a85f0dc07 [(61,.c 0 0x112840202100 0x2000102010c08000 0x50d0a909)])]),(35,.ds 0x1c34ed1a394cf314b5 [(30,.ds 0x38ccb [(56,.c 0 0x140813201100 0x100140040100000 0x100000051441941)])]),(24,.ds 0xc5 [(39,.dc 0x4fc65)]),(22,.ds 0xb5 [(34,.c 0 0x108150110080100 0x2000140502302008 0x12742949)])]
private def c12_38 : Cert := .s 1 0xb42401001100 0x4a43142612040 0x4018541411949 [(41,.ds 0x16f52d14314bb2d47e1bc1f [(25,.ds 0x14e46cb61f46517845 [(0,.ds 0x5b11d374b71ac6617c46 [(32,.c 0 0x20100402900 0x100000402001800 0x20c0a409101),(50,.dc 0x1f771191454df2d87f19c5d)]),(27,.ds 0x5b0df [(32,.c 0 0x410000010800a800 0x20002400808 0x4100020408409100),(30,.c 0 0x10810200a002008 0x122040400800 0x4a40b908)])]),(35,.c 0 0x8020800600900 0x104200141802808 0x432014140b109),(27,.ds 0x5b0df [(32,.c 0 0x501003900 0x100020000000808 0x20409c09101),(30,.c 0 0x20041e00900 0x100102000002808 0x810004940b109)])]),(35,.ds 0x46c6e [(23,.s 0 0x2000140900010849 0x4008948100809000 0x400880004100b949 [(45,.c 0 0x1813900 0x2008000800008800 0x820080100b149),(50,.c 0 0x2000840001003900 0x4008800810840 0x410080101b149)]),(15,.dc 0xc72d87e1bc35)]),(23,.ds 0xbb [(13,.ds 0x1434546e [(15,.s 1 0x310400000841 0xa40508808040 0x1004980a901 [(50,.c 0 0x2000840401000900 0x4010008802840 0x411040900a101)]),(27,.ds 0x3d8df [(32,.c 0 0x101002900 0x2000008400000840 0x8409800101)])]),(36,.ds 0x5bd434f1261f46517845 [(0,.ds 0x5b145374c720c7e17c46 [(32,.c 0 0x1101010900 0x2000008000808800 0x19009809101),(50,.dc 0x1f77b1914f4df3187f19c5d)]),(27,.ds 0x5b0df [(32,.c 0 0x6000000108011800 0x8000808840 0x6000009009009100),(30,.c 0 0x2008140008810040 0x141041000800 0x49819940)])]),(15,.ds 0x143454c51f81f [(27,.s 0 0x2008840008008801 0x4200140800848 0xc200549008109 [(44,.c 0 0x441800900 0x200c000008000840 0xc100449008109)])]),(27,.ds 0xdf [(32,.c 0 0x500011900 0x2000008000800840 0x8409801109),(30,.dc 0xf520c07)])]),(15,.ds 0x2d47d1784507c06 [(40,.ds 0x16f50d24 [(25,.s 1 0x312400000849 0x4108a0340200a040 0x4108810040408909 [(32,.dc 0x1f170507)])]),(27,.ds 0xdf [(32,.dc 0x12440ccc),(30,.dc 0x3d807)])]),(27,.ds 0xdf [(32,.dc 0x12440ccc),(30,.c 0 0x143042612100 0x2100942000000848 0x8000049411949)])]
private def c12_39 : Cert := .ds 0x11b37ca41bc0f [(47,.ds 0x785b95ed1e0b416 [(11,.s 1 0x80800000080c 0xe0800802810040 0xe000800981384e [(5,.s 0 0xe0800000810002 0x40000800b00300a 0x4e000000bc13820 [(35,.s 1 0x8000400828 0x400808003003008 0x400000803413822 [(23,.c 0 0x40000080101200a 0x808000801002 0x400800001003828)])]),(22,.s 1 0x800000084c 0x1400800002003040 0x140000800a41380e [(35,.c 0 0x800800410002 0x4000800000084a 0x1400808002403808)])]),(16,.s 1 0x60008000904028 0x400808003101008 0x46000080b815022 [(2,.ds 0x2d417 [(12,.c 0 0x142100000a001000 0x420008000d10002 0x1800009411006)]),(22,.dc 0x11f2d466)]),(10,.ds 0x56 [(17,.s 1 0x80800010002c 0x60008808920048 0x60800009c00466 [(12,.dc 0x4fcdd2dc6515c34)]),(22,.dc 0x2dc65)]),(22,.ds 0xb5 [(14,.dc 0x1d75f93d47ccf1cc340b80d),(54,.c 1 0x40800000000064 0x41008802122048 0x180800850202e)])]),(29,.s 1 0x100008020400068 0x11e0009082824008 0xe00000a0c16462 [(19,.s 1 0x2008006c 0x10000090a2c00048 0x8001c81026 [(58,.s 0 0x8800c80002 0x4000002000106a 0x440008080c01064 [(55,.dc 0x759bf4fd223e8b5274660cc2d),(36,.c 0 0x400001020001060 0x440000000c00002 0x8020481066)]),(35,.c 0 0x821480002 0x100000808200100a 0x10600000a3c01060)]),(2,.ds 0x3ecc60dc16 [(12,.c 0 0x3420001082021040 0x520008000c10402 0x2000000021411446),(22,.c 0 0x100008020406402 0x14400010a2000040 0x3400009082430406)]),(12,.s 1 0x20008020c00448 0x14800018a2030048 0x1420009083c21402 [(5,.c 0 0x2400000883031002 0x1a000900080040a 0x4a00080a3c01420)]),(24,.c 0 0x2000000821032402 0x1e0008020804048 0x10e0001081806462),(35,.c 0 0x3400000802032402 0x10000802040004a 0x14600000a2c06460)]),(46,.s 1 0x60008000904068 0x40040808213200c 0x460000093c24466 [(19,.s 0 0x20408000c00002 0x40000009310104a 0x420008093c81024 [(36,.s 2 0x408001d80000 0x40009002901060 0x40400001401062 [(2,.ds 0x1d76c4c70d817 [(12,.c 0 0x420401002001000 0x420000001d00042 0x408001481006)])]),(54,.dc 0x6cd3d2949e0b81d)]),(11,.s 0 0x160400000812022 0x2400001093000042 0x56000909380082c [(22,.s 0 0x400401092012002 0x14000800000100a 0x440001092401860 [(61,.dc 0x7adb65dd3d488b71982e07415),(2,.c 0 0x500001082003002 0x40400010410042 0x400408082411844)]),(12,.ds 0x67 [(36,.c 1 0x9002000804 0x20401002810060 0x20008001801866)])]),(36,.ds 0x127 [(12,.s 1 0x2408000510400 0x22009002920060 0x20400001c11462 [(2,.ds 0x18f2f0570d817 [(53,.c 0 0x2020000001031002 0x20401002100040 0x2408001001446)])]),(2,.s 1 0x2009002100004 0x60401002814040 0x62008001d04446 [(17,.c 0 0x401001420402 0x4060000000800042 0x4022408001500404)])]),(12,.ds 0x2d865 [(10,.ds 0x56 [(6,.c 0 0x100400001801002 0x20008000500442 0x420408083421404)])])]),(11,.s 1 0x10010801900100a 0x11e000b002812048 0xe0002099811866 [(35,.ds 0x46cb5 [(13,.c 0 0x1420100803002002 0x2420108000400840 0x40008891c00822),(60,.c 1 0x40108000800848 0x1040000890c10040 0x100000809140180a)]),(22,.ds 0xb5 [(2,.c 1 0x4010a000000844 0x1440003092003040 0x400008098411806)])]),(48,.ds 0x1eb7102d [(62,.s 0 0x8800030406 0x40002090805062 0x100909100742c [(25,.ds 0x4f522478fa32886 [(22,.ds 0xff2d46a [(3,.dc 0x1b74b81b)])]),(22,.ds 0xb6 [(2,.c 0 0x3080027002 0x41002010414040 0x1008000413446)])]),(10,.s 1 0x101108080001008 0x16000b802824068 0x61002081c05462 [(2,.ds 0x1ee759813ecce23816 [(12,.c 0 0x521103081001000 0x420108000c00442 0x2001008083421406)])]),(22,.ds 0xb7 [(13,.c 0 0x2400108802420002 0x441102000002040 0x1008090402026),(12,.ds 0x65 [(37,.c 0 0x20000000900b1022 0x100a000400042 0x40100809240102c),(2,.c 0 0x401101082021040 0x500108010400002 0x2001000010491046)]),(2,.c 1 0x2040102000030044 0x540003092084040 0x2400009092430006)]),(2,.ds 0x16 [(36,.ds 0x127 [(12,.c 0 0x421101003021000 0x420108000800042 0x2001008001091006)])])]),(10,.s 1 0x8010800010044c 0x1160003082924068 0x1e000a009c04426 [(35,.c 1 0x40108000904068 0x3400008882121008 0x1440000081c05462),(12,.ds 0x65 [(22,.s 1 0x6400008008101008 0x100010b082120068 0x6400102008401462 [(2,.c 0 0x340010108a021040 0x500102000400402 0x2000008008501446)])])]),(2,.ds 0x16 [(36,.s 1 0x4002109002100004 0x600010029b4040 0x4062008009c10046 [(12,.dc 0x2dc65)]),(60,.s 1 0x4002108000180044 0x1000002090d04040 0x5002008099483006 [(16,.c 0 0x1020100099005000 0x160102000c10002 0x2008019515006)]),(22,.ds 0x2dc6b [(12,.c 0 0x2100102008081002 0x210a000510040 0x40000009a431046)])]),(5,.ds 0x2d [(55,.dc 0x1bb2d49d),(22,.s 1 0x40101092105028 0x380a5b0008 0x400080984b7022 [(58,.s 1 0x2008000580028 0x40000b890101008 0x402000098493022 [(14,.dc 0x12747473)])])]),(22,.ds 0xb7 [(13,.c 0 0x240010080a022002 0x4c210a000100040 0x10c0002098402042),(12,.c 1 0x108000580048 0x1480003882130048 0x140000909a4a1002)])]
private def c12_40 : Cert := .ds 0x11f40cab17c17 [(47,.s 0 0xe0000800a10841 0x1400008002003898 0x14e08000028030e5 [(22,.s 1 0x1400008002003098 0x4808808210018 0x140400080a6138e0 [(2,.c 0 0x1404000002212084 0x400808000400880 0x44008008611845),(0,.ds 0x5 [(5,.ds 0x75db46457e4f4cf2ac831ac2e [(55,.c 0 0x80800000410820 0x4008000202800 0x40480000a603021)])])]),(24,.ds 0x3142f [(50,.s 0 0x10008000000038a0 0xa0008000800859 0x10a40008098030e1 [(2,.ds 0x37c15 [(16,.ds 0x87 [(0,.dc 0x6)])]),(16,.c 0 0x10a00000008110b0 0x24800809000010 0x10040088090018a9)]),(27,.ds 0xde [(55,.dc 0x6fd7b4fcdd1a8660f82e07405)])]),(50,.ds 0x1ba6591e378ba [(53,.ds 0x789955fd1d328851a82f [(7,.c 0 0x400080001080c 0x800008003880 0x2400800800308d)]),(0,.s 0 0x84000808012800 0x808000800834 0x140480000a013025 [(7,.dc 0x6f57a4f51e37cbd1bc670ec16)])]),(27,.ds 0xde [(55,.c 0 0x800000000108e0 0x808000202808 0x40000800a2030e9)])]),(46,.ds 0x173 [(21,.s 1 0x100009010200238 0x21004080000132d8 0x20000010916018e1 [(54,.s 1 0x40400001400041 0x400010902120e0 0x4090914008ad [(9,.c 0 0x408000412a00 0x440001091000800 0x400009091600224)]),(2,.ds 0x16 [(36,.c 0 0x420001000210004 0x2420008000400ac0 0x408001411805)])]),(5,.ds 0xb70b407 [(12,.ds 0x1af494fd39cc62fc6617406 [(50,.s 0 0x2400400002011800 0x120008080c00a19 0x2424001092c01021 [(24,.dc 0x1ea65975498e6314650b805)])]),(50,.s 0 0x20400081412811 0x2520008002000218 0x2404001093400821 [(23,.c 0 0x400400090812020 0x2404001001000200 0x4009091800829)])]),(22,.s 1 0x6108008000001218 0x500409092012098 0x6408001092401ac1 [(2,.ds 0x13016 [(12,.ds 0x67 [(36,.c 0 0x40c400000010004 0x24000010020012c0 0x200c008000401a45)])])]),(50,.s 0 0x120408000810810 0x2400000092001ac0 0x524009093803098 [(0,.s 0 0x4400000012804 0x120009010800890 0x524008003811015 [(61,.dc 0x7ad75488e6)]),(2,.ds 0x1a815 [(36,.c 0 0x24204000000112c0 0x424001003800000 0x2004009001001ac4)])]),(12,.ds 0x66 [(36,.ds 0x127 [(2,.c 1 0x9002000884 0x204010028100c0 0x28008001801a45)])])]),(5,.s 1 0x40010800b001209 0x1e000a100a12218 0x5e000308b801831 [(35,.ds 0x7051e39cb5 [(50,.s 2 0x4120108090c00238 0x2500008803011219 0x420000093c01821 [(13,.c 0 0x424100012002020 0x6420108800800210 0x6004000891400a21)]),(12,.c 0 0x2428100900211020 0x520108012800218 0x8000193e01821)]),(50,.s 0 0x4a0102080c10801 0x52010800b003218 0x400109b403821 [(61,.ds 0x7bcc6 [(13,.c 0 0xa0102080802030 0x2024002019400010 0x4108019402821)])]),(22,.ds 0xb5 [(36,.ds 0x48c87 [(32,.c 0 0x80001100010820 0x244000010a001010 0x240000900a401a21)]),(28,.c 1 0x108000400a38 0x400008112213218 0x4c0002012401821)]),(28,.c 1 0x108000000a38 0x400008113213218 0x4e0002013801821)]),(50,.ds 0x1c4 [(61,.s 1 0x2000108008001018 0xa000b810800018 0x20a0000099c01801 [(2,.c 0 0x24103010002004 0x202010a008801000 0x2004000099401805),(13,.c 0 0x2024102808002000 0xa010a010800010 0x84008089402801)]),(62,.s 0 0x80008800410811 0x10000020928010d0 0x1004009093403889 [(2,.ds 0x1a815 [(36,.c 0 0x1004001002010804 0x8000c008c0 0x4008009c11005),(27,.c 0 0x8000012884 0x4002009c000c0 0x100400808b401805)]),(27,.c 0 0x84003001812800 0x80084008d8 0x100400108b4030c1)]),(22,.s 1 0x4108008012218 0x140000b892001298 0x140400009a4138c1 [(2,.c 1 0x10010b000000804 0x1500003092013080 0x140000809a401ac5)]),(27,.s 1 0x120108008000259 0x158000a002813298 0x142000108b0038c1 [(2,.ds 0x15 [(36,.c 0 0x1424101002010004 0x4201080088012c0 0x4000009011ac5)])]),(12,.ds 0x66 [(36,.c 1 0x108000000a94 0x10a00010028102d0 0x4a0008001811845)])]),(27,.ds 0xdd [(37,.c 0 0xa00021280c 0x20080020094002c0 0x140800808b40180d),(55,.ds 0x7b9bf3f4de314b521c6617437 [(36,.c 0 0x88100108211000 0x24001011030002c0 0x40800900b601801)]),(22,.s 1 0x140100008400251 0x1540000182213090 0x140000808a401acd [(36,.ds 0x127 [(12,.c 1 0x109002000094 0x400800110a211280 0x4008008008401a55)])]),(12,.ds 0x66 [(36,.ds 0x127 [(2,.s 1 0x101003001281 0x2800110aa100c0 0x20008009811a45 [(62,.c 0 0x1000001102210804 0x80008008c0 0x8109a11005)])])])]),(22,.ds 0xb7 [(2,.s 1 0x140102000400241 0x1540002192213080 0x1400008092401ac5 [(36,.c 0 0x101102210804 0x34400000000018c0 0x3408108100411285)]),(35,.dc 0x1f77bdb167cb51985d),(12,.dc 0x6ed2b41cb52bc5d)]),(12,.ds 0x66 [(36,.ds 0x127 [(2,.s 1 0x108000801241 0x1400009102a10080 0x1400001003001ac5 [(53,.c 0 0x20008100210804 0x30200010020002c0 0x1008009003001805)])])])]
private def c12_41 : Cert := .s 0 0x25098000810a1081 0x46000a0008242f8 0x65002181a17461 [(36,.ds 0x49815 [(25,.s 0 0x28009002484210 0x60100100004474 0x9108100481625 [(16,.c 0 0x2c101102000024 0x21108000410210 0x4d000100415025),(50,.ds 0x197 [(44,.c 1 0x108000080634 0x4009002400210 0x4000000485465)])]),(44,.s 1 0x108000090614 0x40009000824270 0x41000001895465 [(61,.dc 0x1b56598731cbc2dcab1d42e),(7,.c 1 0x109000080484 0xc001001e10080 0x4c008001485405),(21,.ds 0xb52ac67 [(17,.c 0 0x101000220424 0x1108001400210 0x41000001601465)]),(22,.dc 0x2d467)]),(0,.ds 0x820b407 [(22,.s 0 0x24040001002b04a4 0x440001000024090 0x45008100604435 [(12,.dc 0x7bd3b488b727c8719423)]),(12,.c 0 0x24040001002b04a4 0x420009000800090 0x25008101a01435)]),(22,.ds 0x2d467 [(21,.ds 0x185488aa2788615816 [(61,.c 0 0x40001000205020 0x2001000000400000 0x41008000405434)]),(2,.s 1 0x20040001004106c0 0x20400010000252c0 0x404c008100495404 [(58,.ds 0x75db4679954f905278851544e [(14,.c 0 0x1001000414040 0xc008100004200 0x40d000100410444)])])]),(12,.s 0 0x242c0001002b0024 0x421009001800010 0xd0011012012e4 [(10,.c 0 0x401001001021000 0x24200080008206d0 0x2d008101a01434)])]),(25,.s 1 0x108908180001238 0x16000a000096259 0x68802192005465 [(62,.c 0 0x4002902012404 0x4000a190005038 0x45000890415465),(50,.ds 0x658fd2d856 [(47,.c 0 0x24000802016404 0x20808000404038 0x5800800411465),(35,.dc 0x1c36b99747ce621c7319405),(12,.c 0 0x24102092000424 0x12010a000490218 0x5000010491465)]),(35,.ds 0x11b [(13,.c 0 0x28900182002020 0x60100810000250 0x9808980400261),(22,.dc 0x2d867)]),(22,.ds 0xb6 [(12,.c 0 0x108902110080424 0x110a100410258 0x1000092411465)])]),(44,.s 1 0x101108001003018 0x21000088004b0259 0x41000091c07261 [(7,.ds 0x39c570fc05 [(21,.c 1 0x10880021040c 0x100008010486088 0x40000891611485),(2,.c 1 0x8108010000084 0x100000010c96480 0x9008081c11405)]),(2,.s 1 0x140108091805000 0x2108008000c80241 0x44000091615645 [(13,.c 1 0x2000100090020244 0x2009000001202240 0x1008091c22005),(17,.c 1 0x44100010a00444 0x41008080c20040 0x5008011601605)]),(10,.c 1 0x100108000a00638 0x2101008881420218 0x41000081e05461),(21,.c 0 0x20001008002b3020 0x140108091004218 0x41000091607061)]),(2,.ds 0x15 [(13,.s 0 0x401008100622081 0x64488020008202c0 0x600d808011400205 [(53,.c 0 0xc800190220004 0x20010000010222c0 0x25008011202005),(31,.ds 0xfd [(50,.dc 0x7c5eb61d3f4a8fe2f86f12c3b)])]),(22,.ds 0xb6 [(28,.s 0 0x50800a0004a4280 0x4410000100210c1 0xd008100691245 [(61,.dc 0x1ea4b074)]),(12,.c 0 0x250c8001002b0484 0x40000a0004202c0 0x5008180611605)]),(28,.ds 0xe5 [(16,.c 0 0x40c002100a10084 0x560008010004280 0x6d000111205005),(32,.dc 0x1c36150639c8a1943505805)])]),(28,.ds 0x1c3468e7 [(37,.s 0 0x40800a0004b0280 0x4000000102230a0 0x9008000683269 [(61,.dc 0x1ef6593b4b0e6314aa1a82e),(50,.c 0 0x4000020000b20e0 0x404008010420288 0x5002011401061),(24,.c 0 0x20002b0060 0x100a010002088 0x9008001203269)]),(6,.ds 0x1b835 [(22,.c 0 0x40c000900620040 0x5400080100a4010 0x105008100487040)]),(22,.dc 0x2d867)]),(22,.ds 0xb6 [(12,.ds 0x11d41c67 [(37,.ds 0x4b4af [(50,.dc 0x659854bcfd22882194560b805)])]),(35,.ds 0x70d1a [(47,.s 2 0x1808000400059 0x4008800212438 0x4050000006224e1 [(14,.c 0 0x4040008006104a0 0x400808000004080 0x5008000404469)])])]),(35,.ds 0x70d1a [(47,.ds 0x1966151e314ae2186515805 [(13,.ds 0 [(0,.c 1 0x4008000a02030 0x400808800820090 0x4050008012220a1)])])])]
private def c12_42 : Cert := .ds 0xab [(19,.s 0 0x20502829480001 0x142010b090000098 0x14004010b96010e1 [(55,.c 0 0x801000a0201060 0x109030480080 0x400008009681069),(54,.c 0 0x40010880028000c 0x14401010900000e0 0x10004090b96000ad),(2,.c 0 0x420109000280004 0x14201020b04000c0 0x1000408099481085)]),(35,.ds 0x11b [(13,.ds 0x6f [(47,.c 0 0x14000008002220a0 0x400808001420090 0x1060800001402061),(5,.c 0 0x422100030602020 0x2420108800020210 0x20420008b1420021),(22,.c 0 0x2108020602200 0x20401008300000d0 0x34020088804202c1)]),(10,.s 0 0x3400100820220080 0x140108020005259 0x34600000004254e1 [(47,.c 0 0x14000008006204a0 0x400808001021018 0x10608000014054e1),(31,.ds 0xfe [(61,.dc 0x7bdb631876),(24,.c 0 0x60000801204400 0x1120008080024298 0x10401000a10214e0)]),(24,.ds 0xc7 [(6,.dc 0x1c76b13d3acad228660cc27)])]),(5,.c 0 0x2420100810230020 0x522908020400218 0x428000b1605021),(22,.c 0 0x2002900820610000 0x15001080b0020298 0x34428000904250c1)]),(2,.s 0 0x1420103090026080 0x2122d02028400241 0x14004090b86204c5 [(16,.ds 0x31c82 [(14,.c 0 0x4000900000214004 0x1402009090004280 0x5400d010b9400085),(54,.c 1 0x4002908000000204 0x1402009090210280 0x5400d010b9400085),(12,.c 0 0x520903000210004 0x1422108090400280 0x10004000b9611085)]),(54,.ds 0x1b75c8ec [(24,.ds 0xc7 [(6,.c 0 0x10005010a9022000 0x42900030000040 0x2c08019202404)]),(22,.s 1 0x2002d00028400241 0x3402801090222280 0x14004080b84204c5 [(62,.c 0 0x9000222484 0x1040000090020080 0x10004080b8400445)])]),(12,.ds 0x488fa22866 [(24,.c 1 0x2908030200404 0x30028010b80212c0 0x200040a0092016c5)]),(24,.ds 0xc7 [(6,.c 0 0x1120003089026000 0x22d02030004040 0x100508009202444)])]),(10,.s 1 0x1e010a000004218 0x409028201249 0x11e04020284054f1 [(47,.s 0 0x1480800001420080 0x4400080080250d9 0x40800009605461 [(53,.dc 0x6bc66)]),(17,.c 0 0x20103080221020 0x1e010a001000618 0xc0400029601461),(31,.ds 0x710fe [(37,.c 0 0x400002089001000 0x200000a0002002c8 0x1400008009601428),(24,.ds 0xc6 [(53,.c 0 0x10204000a9001000 0x20200080000002c8 0x408029201428)])]),(24,.c 1 0x10001080000006b8 0x409029201218 0x10e04020290054e1)]),(27,.ds 0xdf [(47,.c 2 0x40808009005019 0x20008000612078 0x4600000094250e1),(5,.ds 0x1d7715233fcde2d8860b407 [(55,.dc 0x745bf63465)]),(22,.dc 0x1232dc8f21c66)]),(5,.ds 0x2d [(55,.c 0 0x402901030203020 0x2400108000430208 0x20828000b1431021),(0,.ds 0x7 [(47,.c 0 0x400800000632020 0x420008000020010 0x60800001405031),(22,.ds 0xb7 [(12,.c 0 0x2400101010230020 0x50210a000400010 0x2409030601021)])]),(22,.c 0 0x2402801000622000 0x50050a020030218 0x2042d020b0415020)]),(22,.ds 0xb7 [(12,.s 0 0x502020610041 0x150010b0b0020098 0x7402c010904212c1 [(55,.c 1 0x4001010b00200c8 0x6002800020211048 0x6402809090421281)])])]
private def c12_43 : Cert := .s 0 0x35288030900a4090 0x2050a100116418 0x14005011980336c1 [(55,.s 0 0x24089001000b2480 0x480008091120088 0x80100199013641 [(36,.s 0 0x24880000084b0280 0x4001081001210e0 0x200c101109481260 [(0,.ds 0x1bd65d222dc8615c05 [(44,.c 1 0x1010005004a0 0x20800090001b0000 0x800080094014a1),(12,.c 0 0x24040001004b04a0 0x480009000100080 0x84008109401421)]),(10,.c 0 0x480101001020400 0x24001080081012c0 0x208c0001094016e0)]),(5,.s 0 0x24001000094b0201 0x480108010100408 0x88800199401621 [(13,.s 0 0x6488800080020200 0x404008019520000 0x600c900119402220 [(0,.dc 0x7c5ea6f57a599063146e0b805)]),(50,.s 0 0x4801000810b0001 0x6400908000101208 0x6084800091401621 [(27,.ds 0xdf [(47,.dc 0x6e996374c52d88c194560b805)])])]),(50,.ds 0x196 [(44,.c 1 0x4108001102408 0x20000080905b0088 0x40000994036c1),(22,.ds 0xb5 [(12,.dc 0xb6)])]),(22,.ds 0xb5 [(12,.ds 0xb6 [(44,.dc 0x1be675644f8b7228820fc33)])])]),(54,.s 1 0x108008500249 0x6008c0810019200c 0x74088010984a02c5 [(5,.s 1 0x8008009500209 0x20005089001b2408 0x8d01199412621 [(62,.c 0 0x40001910020420 0x408108112008 0x40400099412421),(58,.ds 0x7599b [(9,.c 0 0x400001808400200 0x400408100112400 0x40400198412620),(22,.ds 0xb5 [(36,.dc 0x19d48c9d)])])]),(10,.s 1 0x3400108000120088 0x809888100249 0x34004009094206c1 [(51,.c 1 0x8100009500048 0x14004018001200c8 0x1408009009420484),(62,.c 0 0x1000001880020484 0x408101500088 0x40400909400445),(2,.ds 0x2dc15 [(46,.c 0 0x400408000020484 0x24000010005202c0 0x2040008081400645)])]),(35,.s 0 0x34001009000b2080 0x8108100500249 0x1448008091402281 [(47,.c 0 0x14400000000320c0 0x400808000520088 0x40800801410041)]),(24,.ds 0xc6 [(6,.c 0 0x1040500108002040 0x109190120000 0x488010990a0044)])]),(35,.ds 0x11d [(5,.s 0 0x20280008014a4211 0x20108100116418 0x8900191413621 [(56,.c 0 0x4100910430420 0x100108100100000 0x504000091401421),(58,.ds 0x1d7655053fce72086d19c55 [(47,.dc 0x5f807)]),(50,.ds 0x197 [(44,.c 0 0x20041008104b0420 0x108001006218 0x4000091507421)])]),(12,.s 1 0x108908181400218 0x31000088100b0698 0x10088001915014c1 [(50,.ds 0x1963fc56 [(47,.s 0 0x1004000800030490 0x200080005000d9 0x24800801411441 [(58,.dc 0x7517f468b62943508c05)])])]),(22,.ds 0xb6 [(58,.s 1 0x8800100249 0x108808090184018 0x4000990414651 [(13,.c 0 0x40c000100402000 0x400808090000210 0xc800990500041)]),(50,.ds 0x197 [(44,.c 1 0x4108800010610 0x1000080904a6290 0x40008905304c9)])]),(24,.ds 0xc5 [(6,.ds 0x19515437 [(13,.c 0 0x28900980100040 0x1020108010020010 0x1004000811122040)]),(50,.ds 0x197 [(44,.c 1 0x1100108000002690 0x21000088910b4210 0x1000000091106489)])]),(50,.ds 0x197 [(44,.c 1 0x4108800010610 0x1000080900a6290 0x40008901304c9)])]),(2,.ds 0x17 [(13,.ds 0x19f5fd72590c72d46a [(61,.dc 0x7b997408fd39cdf31416),(50,.ds 0x197 [(47,.dc 0x789d46b5963188c0f016)])]),(46,.ds 0x65d75 [(9,.s 0 0x420400080434400 0x424001011000200 0x4409011510404 [(12,.c 0 0x420001080021200 0x420408000510000 0x4400011411604)]),(22,.ds 0xb5 [(12,.ds 0x23066 [(36,.c 0 0x404001000030484 0x24080080005a0080 0x200c400000491445)])]),(24,.ds 0xc5 [(6,.dc 0x6557649cff3948f198550d815)])]),(24,.ds 0xc5 [(6,.c 0 0x128902008085040 0x102010b090120000 0x1004001199025444),(50,.ds 0x197 [(44,.c 1 0x4108000110404 0x10000090901a4080 0x1004001099011685)])]),(22,.ds 0xb5 [(50,.ds 0x197 [(44,.s 1 0x1000108090520080 0x100008008185241 0x10040000984316c5 [(36,.c 1 0x20001080001002c4 0x30000010004b06c0 0x8008595405)]),(12,.ds 0x66 [(17,.dc 0x12a4888c),(36,.c 0 0x1404001000010484 0x2400008000580080 0x2004000008491645)])]),(12,.ds 0x66 [(17,.c 0 0x10890a100000404 0x103190520000 0x8098421645),(36,.c 0 0x1400101100010484 0x2408008000580080 0x2008100108491645)])]),(50,.ds 0x197 [(44,.c 1 0x4108000110404 0x10000090901a4080 0x10040010980116c5)])]),(5,.ds 0x3142e [(58,.ds 0x1d5 [(9,.c 0 0x400402108017000 0xb080104200 0x404001098501420),(50,.s 0 0x104002000496410 0x40000a008101019 0x404801098411421 [(46,.c 0 0x4400010416430 0x100009000184018 0x504008090481421)]),(22,.ds 0xb6 [(36,.dc 0x19e4889e)])]),(17,.ds 0x19d5f9222d88a [(56,.dc 0x1c765975591043e856),(50,.ds 0x658fa [(47,.dc 0x1ae65d7a37cc72948c15823)])]),(50,.ds 0x196 [(31,.dc 0x70cfd378c62d8a52084b0b423),(22,.ds 0xb5 [(12,.s 2 0xd08008101209 0x4008010590428 0x4002018401631 [(36,.c 0 0x2004100000490420 0x109000100210 0x4408008401631)])])]),(22,.ds 0xb5 [(12,.ds 0x66 [(36,.c 0 0x2000100100090430 0x8009000500210 0x8508108401621)])])]),(50,.ds 0x197 [(44,.s 1 0x108008101249 0x10000090901b2088 0x10040010994216c1 [(14,.c 0 0x1000101080014400 0x20040000194042c0 0x4108019510409),(4,.c 1 0x108000092410 0x4009099420010 0x4000019593441)]),(46,.ds 0x175 [(9,.c 0 0x20400000117000 0x420009080024200 0x404001091521400),(22,.ds 0xb5 [(12,.c 0 0x24040000104b0480 0x500009080100098 0x4401090501441)]),(24,.ds 0xc5 [(6,.c 0 0x120400000087050 0x20009080120010 0x4401091021440)])]),(22,.ds 0xb5 [(12,.c 0 0x2104802000490410 0x140000b090120098 0x14040010984316c1)]),(24,.ds 0xc5 [(6,.c 0 0x120802008085050 0x102000b090124010 0x1004001099023440)])]),(22,.ds 0xb5 [(12,.ds 0x164410b7 [(4,.ds 0x107 [(44,.c 1 0x108000490410 0x1000009098020010 0x18591441)])])]),(24,.ds 0xc5 [(6,.ds 0x1b437 [(10,.c 0 0x1020003088025050 0x12880a001104010 0x108d00109001440)])])]
private def c12_44 : Cert := .s 1 0x908121001218 0x14000088020b2698 0x14608001b38074a0 [(6,.s 0 0xa9009214a0000 0x15001081b2001010 0x146a800093c85040 [(13,.ds 0x6f [(28,.c 0 0x140c000803022000 0x440100110820050 0x2c108901400040),(31,.c 0 0x1420108082022000 0x464100800800050 0x6008821402040),(50,.dc 0x6b1953b8bb)]),(10,.s 1 0x140108000805050 0x11008081a2c20010 0x44800921405440 [(51,.c 0 0x1020100020025040 0x68008000c04010 0x408108823401440)]),(50,.c 0 0x4229000214a4000 0x524108800800050 0x10068008b3401040)]),(0,.ds 0x6d1664f4e42f0b50b805 [(14,.s 0 0x3400100922010080 0x6108130400420 0x34040000134044a1 [(47,.dc 0x1d55e91d334b621c741582e)]),(24,.ds 0x5882f [(50,.ds 0x1972f43c [(60,.c 0 0x24100801092400 0x122908030800010 0x1006800831001401)])]),(50,.ds 0x1eb7118e588e6 [(62,.c 0 0x4000030412420 0x8820820090 0x10040008124214a1)])]),(22,.ds 0x2d865 [(50,.s 0 0x4100820032420 0x15001080b2001098 0x34068000924836a0 [(14,.dc 0x7bdd4478fa3b4e52187212c2d)])]),(50,.ds 0x19619c56 [(47,.c 0 0x24000801036008 0x1420008002804490 0x14048000030034a8),(29,.c 0 0x20040008210b2400 0x1500008022001298 0x14240000838074a0)])]
private def c12_45 : Cert := .s 0 0x60502128816041 0x150010b0b2020280 0x746a80109a8a40c5 [(12,.s 0 0x212c902100090004 0x142210b092020280 0x14044011ba0310c5 [(23,.s 0 0x500128811041 0x1400109190020280 0x740ac010b80a10c5 [(50,.s 1 0x2508029001201 0x1402009090830280 0x7400c010b90a1085 [(6,.c 0 0x14005010a8021040 0x4402908000880000 0x4006c00039081044)]),(24,.ds 0xc6 [(6,.dc 0x7c5e24fd223e8ec38cc52ec8a)])]),(22,.s 0 0x14001021b2031080 0x2102d02128400241 0x540840809a4810c5 [(36,.c 0 0x1404101102030004 0x240a1080004802c0 0xe408128491005),(50,.ds 0x1f17b5975e9724ed2a23485 [(0,.c 1 0x410290a000000004 0x35008020120b1080 0x540240803a401085)])]),(24,.ds 0xc5 [(6,.dc 0x65576414ee378660d815)])]),(22,.ds 0xb6 [(14,.ds 0x3b874 [(44,.c 1 0x4101012010084 0xa009092004080 0xe008008410245),(50,.c 0 0x2004800000014004 0x1402009092004280 0x14044010ba4100c5)]),(54,.c 1 0x600a908000080204 0x1402409192032280 0x74088010ba4a00c5),(50,.ds 0x196 [(0,.s 0 0x1404001012022084 0x25020080084b0080 0x2004502038490005 [(47,.dc 0x17f37486)])])]),(24,.ds 0x7c4c5 [(61,.ds 0x7b9b76bd9548904394bf1dc07 [(46,.dc 0x6d5ac65d273f4e72ec7505805)]),(50,.ds 0x6558b [(47,.c 0 0x1004000000032084 0x808001020080 0x24800009814045),(19,.c 0 0x24102001080004 0x102010b090800080 0x10044010b90000c5)])]),(50,.s 1 0x12010a000804241 0x1500409092032280 0x74228030928a40c5 [(29,.c 0 0x104000020096004 0x34000010a20202c0 0x1424009082830005),(27,.ds 0xde [(37,.c 0 0x400200a000092004 0x20040020080002c0 0x540600808a020005)])])]
private def c12_46 : Cert := .s 0 0x340010318a021080 0x10a90a101480218 0x24ea800009c850c1 [(13,.s 1 0x1400108002002290 0xe080a180800251 0x14e400200bc020c1 [(17,.c 0 0xa902180420020 0x410a109002210 0xee800009c02061),(5,.c 1 0x4108000400230 0x40080818b002210 0x4e400200bc02021)]),(16,.s 1 0x410a908000801030 0x150000b182810090 0x540a80108b0012a9 [(14,.ds 0x751301c [(22,.ds 0xb6 [(62,.dc 0x7c596)])]),(22,.ds 0x2d41c [(50,.dc 0x1bb)]),(50,.ds 0x1bb [(53,.c 0 0x10208010800010a0 0x26008000010200 0x100400000b0110a9)])]),(5,.ds 0x2f [(24,.ds 0xc6 [(61,.dc 0x7a99749cfd),(50,.c 1 0x4102908000080238 0x1a000b080820218 0x40a2802009885021)]),(50,.c 1 0x102908000480238 0x650000908a021218 0x64a2802008c85021)]),(50,.s 1 0x1400108002020298 0xa080b080804259 0x14a400200bc240c1 [(19,.c 1 0x108009480018 0x1400009082001098 0x14a000200bc810c1),(12,.ds 0x66 [(17,.dc 0x5f88b)])])]
private def c12_47 : Cert := .s 0 0x2400041480c02 0x160021010804022 0x2d62000043ca4c24 [(20,.ds 0xa3 [(28,.s 1 0x840000050100024 0x8404000114a4000 0x400041509026 [(58,.dc 0x1c3),(61,.c 0 0x202000000000d002 0x60400011404000 0x400041509026)]),(31,.s 1 0x2800000080100024 0x28004000014a4400 0x400081509426 [(58,.dc 0x70db4),(62,.dc 0x1b4)]),(12,.dc 0x7a9c25d8f72dc9a19857),(15,.dc 0x7a9c25d8f53149a1f855)]),(31,.ds 0x7acfd [(12,.s 0 0x2102000000480c22 0xc00000082820006 0xc02400083421c24 [(53,.c 0 0x20000083021002 0x2820400000000000 0x2400001081c26)]),(15,.ds 0x32c7d [(58,.c 0 0x10040000048c002 0x440000080800002 0x402400080408c24)])]),(12,.s 0 0x2d00000002820006 0x2021050480c22 0x2c024000434a1c24 [(53,.c 0 0x20200200000a1002 0x820401013000000 0x2420041001c26)]),(15,.ds 0x1eb751253947d0580d [(25,.c 0 0x20021012404002 0x16040000000c000 0x2420050488c26),(22,.c 1 0x42020050000c24 0x140420010484000 0x2401040408c26)])]
private def c12_48 : Cert := .s 1 0x2c00b42022020004 0x1000a620e0c04420 0x3c0000004a429426 [(36,.ds 0x1e348cbf [(14,.s 2 0x301042100424 0x100102a50c000 0x1000068408426 [(42,.c 0 0x4000840c002 0x1001001104000 0x1000049408426),(24,.c 1 0x300060100424 0x1000029104000 0x1201049008426)]),(48,.ds 0x1b46bd56 [(24,.dc 0x1ec771b75b9543d8c622c56)]),(20,.ds 0x16f558a4 [(24,.c 0 0x3020140008029002 0x860301000100020 0x80001049109426)]),(24,.dc 0x7a5e1765be6ddaf3d8c622c56)]),(48,.s 1 0x1b42080009000 0x2c00a62002824004 0x2c01000083429406 [(30,.ds 0xf7 [(59,.c 1 0x800920000000404 0x120822040c04020 0x820000041401426),(5,.s 1 0x20920040c00420 0x2140862003024000 0x160002041c0d422 [(58,.c 0 0x50000200080d002 0x401820040400000 0x41000040409422)])]),(5,.s 1 0x160922000804020 0x2001860082029000 0x161002081c0d422 [(45,.ds 0x16c [(41,.ds 0x14f [(15,.c 0 0x1020000408002 0x400200003000402 0x521000003c0c420)])])])]),(20,.s 1 0xb60001400400 0x1808620c0104024 0x2000c9509426 [(53,.s 0 0x3020040008028002 0x820081101002 0x20a000c9009424 [(59,.dc 0x77dac5e94a3e8c61980e)]),(54,.dc 0x1b62d48b),(17,.dc 0x705b95ecf6314b72908f0b816)]),(24,.ds 0xc5 [(15,.c 0 0x10801020a8008002 0x2160962020804020 0x16020004980c426)])]
private def c12_49 : Cert := .s 0 0x4a0d42110000414 0x3c20121000520080 0x38c0000019425495 [(56,.ds 0x709755b954418f639c2e [(15,.dc 0xc61f42f)]),(45,.s 0 0x30200000104a44b0 0x20221001104014 0x10002000194094a5 [(58,.dc 0x1d46f8b71c82f09816),(55,.dc 0x6fd6e39c3c)]),(19,.ds 0x3d8e72782e [(55,.c 0 0x80160140480020 0xc00141119000080 0x400000049589021),(4,.c 1 0x121010100030 0x460151480010 0x1049589021),(15,.ds 0xc61f42f [(54,.s 0 0x140140180024 0x1440161110000080 0x14004010485080a5 [(24,.c 1 0x121041180004 0x10004611101000a0 0x10000000590880a5)])])]),(15,.s 1 0x10001210401004a0 0xc0c63111104010 0x10e000005940c4b1 [(2,.s 1 0x121010108004 0x1000c63150400480 0x106000004850c485 [(24,.ds 0xc5 [(53,.c 0 0xc40111000484 0x3000021040100080 0x3020000059008405)])])]),(5,.ds 0x2e [(55,.c 1 0x121010101020 0x80861141100400 0x880000059421421),(4,.c 1 0x121010101020 0xc61141100410 0x800000059421431),(30,.c 1 0x20121040500420 0x800c63018120000 0x860000059425421)]),(30,.ds 0xf6 [(28,.dc 0x6e95738ca60ec23)])]
private def d12_0_ch0 : List (Nat × Nat × Cert) := [(8,0x40100,c12_4),(53,0x420000000000000,c12_10)]
private def d12_0_ch1 : List (Nat × Nat × Cert) := [(1,0x5000000000802,c12_11),(26,0x4000000,c12_12),(20,0x300000,c12_13),(39,0x18c00012048,c12_14),(2,0x9024,.s 0 0x30020421630a0404 0x148002128c08201 0xa08004948d605 [(59,.ds 0x1db708ba [(46,.c 0 0x800480000004004 0x102000041c84400 0x80a080041481605)]),(45,.c 0 0x21082000010a4404 0x1002080002025280 0x100028000bc09485),(46,.s 0 0x21480800008a4080 0x2400000029281 0x4048004380d405 [(22,.dc 0x2dc66)]),(7,.dc 0x1c83d)]),(0,0x48000401,.s 0 0x180442129c04001 0x18400c0122020090 0x380248004b4a0081 [(45,.c 0 0x2000014a4490 0x3182080000000090 0x108028000bc00401),(10,.ds 0x55 [(61,.dc 0x1eb6dc25)])]),(22,0x1400000,.c 0 0x39080800020a0080 0xc2002000004210 0x18c06c2122424090)]
private def d12_0 : D1Cert := .o 1 0xc00804008042d0 0x602d210b02c0 0x1cc06c2123806018 (d12_0_ch0 ++ d12_0_ch1)
private def d12_1 : D1Cert := .o 2 0xa420200c0392 0xe631b4012000 0x21094024b92 [(54,0x18c0000000024090,c12_17),(3,0x18c00012048,c12_18),(48,0x5000000000802,.s 0 0x210c8252100c0002 0x1246280009003 0x50210d4049425 [(32,.s 1 0x25210040001 0x2100021110089000 0x4304049425 [(9,.c 0 0x200024100041000 0x11001200008200 0x211025214049424)]),(9,.s 1 0x242000009200 0x4267280040000 0x4004214049624 [(30,.dc 0x54d4c4ad243d4e42584f)]),(52,.ds 0x1a6 [(41,.c 1 0x202044000424 0xc2220000c0000 0x4020044049427),(28,.dc 0x1a73dc7d1942e05805)]),(57,.s 1 0x242090049000 0x10ca43200080002 0x40012d4049426 [(0,.ds 0x6 [(28,.c 0 0x1040002100c0024 0x201242240000000 0x205000054049025)])])]),(33,0x210004200000000,.s 1 0x200220000520 0xe40128049001 0x2029c049525 [(9,.s 0 0x6603a0000000 0x218049200 0x64017c049424 [(57,.ds 0x1ce [(42,.dc 0x1523fcde)])]),(19,.s 0 0x200600320080000 0x602c0000124 0x2006001fc009124 [(0,.ds 0x5 [(28,.ds 0xe3 [(42,.dc 0x1cf398460b816)])])]),(30,.ds 0x73d4f3d4e42587e154470b406 [(27,.ds 0x14b [(8,.ds 0x25c46 [(0,.c 0 0x2000860240000500 0x302000200040000 0x20000004c049501)])])]),(57,.ds 0x73c7d [(0,.c 1 0x200200030040004 0xc40330000520 0x20020020c049525)])]),(2,0x9024,.s 0 0x80631b00c0000 0x2102c42128009201 0x4210dc049405 [(45,.c 0 0x2021090000404 0x2108200000080200 0x210a00001c089605)]),(0,0x48000401,.s 1 0xa42064000400 0xe63130000100 0x2105c040501 [(19,.c 0 0x40080100 0x663130000000 0x64216c000101)])]
private def d12_2_ch0 : List (Nat × Nat × Cert) := [(8,0x40100,c12_21),(11,0x802,c12_26)]
private def d12_2_ch1 : List (Nat × Nat × Cert) := [(48,0x5000000000000,c12_29),(39,0x18000000000,c12_30),(20,0x300000,c12_31),(57,0x200000000000000,c12_32),(0,0x401,c12_33),(5,0x8020,c12_34),(27,0x48000000,.ds 0xdd [(42,.c 0 0x410a000200087200 0x40040208810048 0x40ca0000c9811254),(60,.s 0 0x510a800280080200 0x4022034080001c 0x410aa0014908720c [(6,.c 0 0x1040000288005040 0x100200340802010 0x4aa00149087044),(16,.c 0 0x100a800281001000 0x140000208804218 0x4aa00149815004)]),(30,.s 0 0x2d0000020a0a6080 0x4002024180005c 0x6c0a80004b02129c [(16,.c 0 0x148800209005080 0x82000240810290 0xcc000004b81501c),(55,.c 0 0x480020241022080 0x480a8002020a0088 0x640a800049083240)]),(2,.s 0 0x610a8202808a4280 0xc4020020b023080 0x650a80010b093204 [(6,.c 0 0x100000380825000 0xc4020020a022040 0xc0a80018b083004)]),(12,.ds 0x23065 [(59,.dc 0x76c35)])]),(2,0x1004,.ds 0xf015 [(60,.c 0 0x10a800201087200 0x1040020290800040 0x100aa001b1011204),(12,.c 0 0x4203208310c0 0x690aa402000a0280 0x650ac001b3081244)])]
private def d12_2 : D1Cert := .o 0 0x10ac00301092202 0xc02202b080405a 0x3dca8600938a4290 (d12_2_ch0 ++ d12_2_ch1)
private def d12_3 : D1Cert := .o 2 0x2084400d2500 0xa29482b00000 0x142162b12500 [(14,0x840000000024000,c12_35),(53,0x420000000000000,c12_36),(28,0x90000000,c12_37),(11,0x4000000000800,c12_38),(12,0x9000,.s 0 0x2108942128081041 0x143162510508 0x38048e11541 [(49,.s 0 0x143943400100 0x216a100a10040 0x30049e11141 [(45,.c 0 0x21802210100 0x2200001001048 0x2030009c11101),(3,.c 0 0x122109a11000 0x2152902000008 0x2018849401100)]),(45,.s 1 0x220001900048 0x3180ab01041 0x210009411509 [(19,.c 0 0x30800081100 0x100ab00048 0x220009e01141)]),(35,.s 0 0x2108940923080001 0x168120b01040 0x20843611541 [(3,.c 0 0x6008900920091000 0x168122b00008 0x4008828041f01500)]),(24,.ds 0xc6 [(6,.dc 0x14649cf531cbb2b85511433)])]),(3,0x10800000048,.s 0 0x200a962120e90000 0x15292a140008 0x200a818c484c0500 [(45,.c 1 0x2000ab00008 0x230801d80000 0x20000b610508),(24,.dc 0x4ecc5)]),(0,0x8000001,.s 2 0xb0140b540001 0x29442b12500 0x4a169442501 [(19,.c 0 0x14a560080100 0x16312ab00000 0x20844be00101)]),(22,0x1400000,.dc 0x2d86f)]
private def d12_4_ch0 : List (Nat × Cert) := [(1,c12_39),(11,c12_40),(48,c12_41),(21,c12_42),(20,c12_43),(35,c12_44),(10,.s 1 0x410810100061c 0x158000b082824298 0x14044011ab4204c5 [(47,.s 0 0x4e08000008240c1 0x40000800b021098 0xe400000b805465 [(60,.c 0 0x2480000100400c 0x1020008000c04410 0x104400000940144d),(22,.c 0 0x480808000020494 0x4040000024200a8 0xc4008008405475)]),(53,.ds 0x1eb66c65 [(5,.dc 0x3142e)]),(54,.ds 0x6d903 [(5,.dc 0x3142e),(2,.s 1 0x508120400200 0x1040009088020241 0x44040012b400445 [(7,.c 0 0x81081a0000404 0x40101020000080 0x40408009400405)])]),(5,.dc 0x314b61942e),(12,.ds 0x65 [(22,.ds 0xb6 [(2,.s 0 0x34001031a2021080 0x10050a128400241 0x340440000a4014c5 [(51,.dc 0x1e27559f5d93f378ca0ec33)])])])]),(2,c12_45),(27,c12_46),(50,.ds 0x1c4 [(61,.c 1 0x20108090400038 0x8400b000806018 0x244010b1403021),(62,.s 0 0x10004030a3024019 0xa0008070b0 0x44000214130e9 [(55,.c 0 0x840010000320a0 0x8093021088 0x40010b3403061),(28,.c 0 0x4020000170e0 0x400a011c04010 0x10040000134210e9)]),(49,.ds 0x63d73 [(5,.ds 0x2f [(22,.ds 0xb7 [(12,.dc 0x1bb4ac65)]),(24,.c 0 0xa2502000011020 0x24109001802018 0x6001081027029)]),(22,.ds 0xb7 [(12,.dc 0x1bb4ac65)])]),(22,.ds 0xb7 [(5,.ds 0x2f [(46,.dc 0x17327c65),(12,.c 1 0x100808000480238 0x58000b092030218 0x4009010b24a1021)]),(12,.dc 0x1bb5cd654aced27c65)]),(5,.ds 0x2d [(55,.c 1 0x4901030002020 0x8080300b0208 0x404009083003229),(0,.ds 0x7 [(47,.c 0 0x20800000034020 0x24008000806010 0x404800003003021)])])])]
private def d12_4_ch1 : List (Nat × Cert) := [(5,.ds 0x2d [(55,.s 0 0x80100120033020 0x400009093020208 0x240a9011b3483020 [(0,.c 0 0x24001001200b3020 0x402901013400000 0x82808121403021)]),(0,.ds 0x6 [(36,.s 1 0x42100000480030 0x40401123021010 0x22408121c85021 [(16,.c 0 0x422500120410020 0x420109002800010 0x42001023405021)]),(28,.c 0 0x60502110017020 0x212010a000ca0010 0x24400000134a5021),(22,.c 0 0x40502120017020 0x210290a020480010 0x24428000024a5021)]),(22,.c 0 0x240a8010024a2000 0x50050a120030218 0x204ad021b0495020)]),(22,.ds 0xb7 [(12,.c 0 0x208ad02120490000 0x15001091b2020298 0x340a8010924a10c1)])]
private def d12_4 : D1Cert := .plain (.s 1 0x1400109092020298 0xc08121093218 0x14e0c031b38250c1 (d12_4_ch0 ++ d12_4_ch1))
private def d12_5 : D1Cert := .o 1 0xb62030001002 0x11e0a430a2824000 0x1e3020050905802 [(46,0x400000000000,c12_47),(19,0x80000,.ds 0x53cde2747e0b415 [(48,.s 1 0x800340041080004 0x860263080800020 0x60002051889026 [(58,.ds 0x75db44b0b519c2e [(23,.dc 0x494bb)]),(25,.c 0 0x21101082009000 0x60322010400002 0x1020050489026),(22,.c 0 0x163090009002 0x841342000400000 0x1000050489026)]),(20,.s 1 0x342040080024 0x263080109000 0x59589026 [(58,.ds 0x1b4 [(55,.c 0 0x400000018089002 0x480021080100000 0x802000d8409022)]),(59,.c 0 0xa0122099001002 0x820103000500000 0x800000059481026),(60,.c 0 0x1020101098009002 0x60302041480000 0x20059589006)]),(24,.ds 0xc5 [(5,.c 0 0xa01630a0808000 0x840342039001002 0xa0000059889022)]),(22,.ds 0xb5 [(2,.c 0 0x14001630a2001000 0x840342038408002 0x140000005a489006)])]),(62,0x4000000000000000,.s 0 0x8102008880d002 0x1800243032020002 0x180100105a129824 [(54,.c 0 0x100104002a428002 0x40021091100002 0x410000f9408c24),(22,.ds 0xb6 [(10,.ds 0x55 [(20,.dc 0x16d5512c48cb728c0e),(12,.ds 0x795222d417 [(55,.dc 0x127)])]),(12,.s 0 0x1880062020420000 0x30e2100824 0x18000400d8421826 [(48,.c 0 0x1021082021002 0x800242010400002 0x801020050401024),(45,.c 0 0x80020098021802 0x1000001002520800 0x1000200018401026)])]),(24,.ds 0xc6 [(15,.ds 0x7f [(60,.c 0 0x100000309800c002 0x222020904000 0x200079008c06),(10,.dc 0x29c55)]),(10,.ds 0x55 [(20,.dc 0x5b5544b12328c0e)])]),(10,.ds 0x55 [(20,.dc 0x5b5544b12328c0e)])]),(10,0x400,c12_48),(27,0x8000000,.ds 0x3787e0b415 [(41,.s 1 0x2302040100824 0x1c80222002824000 0x1c0200004a129826 [(22,.ds 0xb5 [(12,.ds 0x67 [(17,.dc 0x624a72382f),(59,.dc 0x765c4)])]),(24,.ds 0xc5 [(15,.dc 0x785c76e5b46bc7f)])]),(24,.ds 0xc6 [(15,.ds 0x7f [(14,.dc 0x1e149c73),(54,.dc 0x7b1b1)])]),(22,.ds 0xb6 [(12,.s 1 0x3800b42000420000 0x2a030c2100824 0x3802040048521826 [(58,.c 0 0x480000088001002 0x100a03040400002 0x402200048501824)])])]),(22,0x1400000,.ds 0xb5 [(20,.s 1 0x2c00161000120004 0x11800230c0504020 0x3c000400d0429026 [(47,.ds 0x6e57b [(14,.c 0 0x1000000040404022 0x800000108002 0x1c00800040408024)]),(45,.dc 0x7a5e15bcfe)]),(15,.s 1 0xb420e0000824 0x183a4202040c000 0x30210d0408826 [(54,.c 0 0x34011400c2400800 0x440121010008002 0x38010e0408826),(25,.c 0 0x830200c0404802 0x100003012008002 0x103b02060408824)]),(2,.ds 0x7addf75dc16c4ff39c17 [(14,.dc 0x1e97852633c73),(36,.dc 0x1ef)]),(5,.ds 0x2d [(48,.c 1 0x140b42000004020 0x1a430c2420000 0x141020050405022)])]),(15,0x9000,.s 1 0x1e0b02020804000 0x3000a41032008002 0x1e00030d090c826 [(41,.ds 0x1e16354b [(25,.ds 0x1895392c3dc7d17c2f05c0d [(56,.dc 0x70586)]),(58,.c 0 0x583002020904800 0x440020000008002 0x3200060108826)]),(58,.c 0 0x5810020c0904800 0x440201000008002 0x38010f0108826)]),(2,0x24,.ds 0x15 [(48,.c 1 0x2c00b40002020004 0x1a420c0804000 0x2c010210d2020006)])]
private def d12_6 : D1Cert := .o 2 0xe0321090104010 0x4108c63108180200 0x45e80000980a4290 [(0,0x40000001,c12_49),(2,0x9024,.s 0 0x2128c0200808d000 0x1c20023090124080 0x1c00741198029484 [(9,.s 0 0x1c20542190420000 0x420121008109200 0x1800200099429604 [(54,.c 0 0x1400440008428200 0x440021091120000 0x40100199408604),(14,.c 1 0x1008508200 0x761180104000 0x740119408604)]),(54,.s 0 0x24088410801a8080 0x440460019420080 0x501189508404 [(60,.c 0 0x1008100109480000 0x40121100100400 0x48800099488404)]),(24,.ds 0xc6 [(15,.s 0 0x3020742100004400 0x128021009184000 0x108f42199088404 [(7,.c 0 0x120102018084080 0x20723001100400 0x8e00199008484)])]),(22,.ds 0xb6 [(12,.c 1 0x1400121090101080 0xc631085a0000 0x1c002000984a1484)])]),(10,0x8000400,.s 0 0x2508f42100020480 0x4e0021080124090 0xe0742189404610 [(59,.c 0 0x1a8022089004210 0x20d03100100010 0x908d00109400600),(60,.dc 0x789c76757d3e8df)]),(22,0x1400000,.s 0 0x5c0d42100004010 0x6408121000180200 0x79c80000904a4290 [(45,.c 0 0x1580000090024090 0x221000100090 0x34082000904a0200)])]
private def d12_7 : D1Cert := .o 0 0x2108b42161080404 0x62142128804201 0x1c602010db824485 [(46,0x400000000200,.s 0 0x25084000000a9081 0xc60021092824080 0x624200c180d405 [(9,.c 0 0x2040108202d000 0x60020051c04200 0xc00400041409604),(22,.dc 0x2d867)]),(41,0x20000000000,.ds 0x6cd9f6394b4a8ba2787f1c867 [(53,.ds 0x6b19a408ef [(45,.c 0 0x22020001080404 0x1020200002020080 0x100a00000b0a9485)]),(45,.c 1 0x220001000404 0x14000200020a5080 0x140020000bc09485),(22,.ds 0xb7 [(12,.dc 0x1e777d9a4b0dd23c650fc05)])]),(22,0x400000,.s 1 0x1c00b430b2020080 0x100a4202848c001 0x1c000011da428485 [(54,.c 0 0x29411e0080404 0x3440140132020080 0x340a00004a4a8485),(12,.ds 0x1df23c66 [(36,.c 0 0x14021010420a0404 0x2c00340120400080 0xa200168481405)])]),(12,0x1000,.ds 0x67 [(53,.ds 0x1ac418eb [(42,.dc 0x63953)]),(23,.ds 0xbb [(49,.c 0 0x340140800004 0x1802141180020080 0x1c002010c9021085)])]),(15,0x8000,.s 1 0xb42161000404 0x20a4202888c001 0x14200011db808485 [(54,.c 0 0x29411e1080404 0x3440140132000080 0x340a00004b088485)])]
private def d12_8 : D1Cert := .o 0 0x21c89621b0084010 0x1c02143122020280 0x1cc0621092424091 [(10,0x48000401,.s 1 0x1400000042000690 0x880020088424211 0x1c00f4216a420481 [(54,.c 0 0x14001411e2020480 0x6048960120000200 0x6408c00048400681),(36,.s 0 0x1080101160024010 0x280814012a000281 0x88600048404611 [(58,.dc 0x1d4414eb)])])]
private def d12_9 : D1Cert := .o 1 0xe0021010804090 0xf431200a0080 0x1ce0f62132804011 [(10,0x400,.s 1 0x80300060000410 0x1c00e43122020080 0x1ce000104a824491 [(41,.c 0 0x4a0320140804400 0x1d60102002020090 0x180060016a020481)]),(27,0x8000000,.s 1 0x6002120040880010 0x1c00863102800090 0x7c0200104a0a4081 [(45,.c 0 0x6182020000884090 0x1000201002020090 0x752200100a0a0001)]),(30,0x40000000,.c 0 0x6102d42060080000 0x1c40121032820090 0x7da20010420a4081)]
private def orbs_12 : List (Nat × Nat × D1Cert) := [(43,0x80000000000,d12_0),(26,0x4000000,d12_1),(33,0x210004200000000,d12_2),(8,0x40100,d12_3),(39,0x18c00012048,d12_4),(1,0x5000000000802,d12_5),(20,0x300000,d12_6),(2,0x9024,d12_7),(22,0x1400000,d12_8),(0,0x48000401,d12_9)]
set_option maxHeartbeats 8000000 in
private lemma modes_12_ok : checkModesOk5 l4_12 cands_12 modes_12 badCols_12 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_12_ok : checkVmCompatOk cands_12 0x3ff 0xffc00 0x7f00000 0xfffff8000000 0x3000038100c00 0xc0001c0200003 0x1f0003e00c0701c 0x3e0007c0030380e0 0x4630184205400000 0x844208440049000 0x1081410808000124 0x631a8a1090092649 0x7deff42126be4b92 compat_12 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_12_ok : checkCandsComplete l4_12 cands_12 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_12_ok : checkAutsOk5 l4_12 cands_12 auts_12 orbs_12 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_12_nodup : cands_12.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_12_ok : chkMode_12 1 (0x7fffffffffffffff - (0x7fffffffffffffff &&& foldOrbsD1 orbs_12 0)) 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_0_ch0_ok : checkD1OrbsG chkMode_12 compat_12 1 0xc00804008042d0 0x602d210b02c0 0x1cc06c2123806018 (1 <<< 43) 0x3def65ad6fffffff d12_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_0_ch1_ok : checkD1OrbsG chkMode_12 compat_12 1 0xc00804008042d0 0x602d210b02c0 0x1cc06c2123806018 (1 <<< 43) 0x39cf65ad6ffbfeff d12_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb12_0_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 43) 0x3def65ad6fffffff d12_0 = true := by
  unfold d12_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb12_0_ch0_ok ?_
  rw [show peelOrbsC 0x3def65ad6fffffff d12_0_ch0 = 0x39cf65ad6ffbfeff by decide]
  exact orb12_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb12_1_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 26) 0x3bdfe7fff80fffff d12_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_2_ch0_ok : checkD1OrbsG chkMode_12 compat_12 0 0x10ac00301092202 0xc02202b080405a 0x3dca8600938a4290 (1 <<< 33) 0x7fcfe781fbbfffff d12_2_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_2_ch1_ok : checkD1OrbsG chkMode_12 compat_12 0 0x10ac00301092202 0xc02202b080405a 0x3dca8600938a4290 (1 <<< 33) 0x7fcfe781fbbbf6fd d12_2_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb12_2_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 33) 0x7fcfe781fbbfffff d12_2 = true := by
  unfold d12_2; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb12_2_ch0_ok ?_
  rw [show peelOrbsC 0x7fcfe781fbbfffff d12_2_ch0 = 0x7fcfe781fbbbf6fd by decide]
  exact orb12_2_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb12_3_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 8) 0x6d6eb7bdfbfffc49 d12_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_4_ch0_ok : checkChG chkMode_12 compat_12 1 0x1400109092020298 0xc08121093218 0x14e0c031b38250c1 (1 <<< 39) 0x75efd039bbfb7eff 6 d12_4_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_4_ch1_ok : checkChG chkMode_12 compat_12 1 0x1400109092020298 0xc08121093218 0x14e0c031b38250c1 (1 <<< 39) 0x75ead031b3cb72f9 6 d12_4_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb12_4_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 39) 0x75efd039bbfb7eff d12_4 = true := by
  unfold d12_4; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb12_4_ch0_ok ?_
  rw [show peelCh 0x75efd039bbfb7eff d12_4_ch0 = 0x75ead031b3cb72f9 by decide]
  exact orb12_4_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb12_5_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 1) 0x7de3f630fbdadc24 d12_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_6_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 20) 0x7de8f631d94ad6b5 d12_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_7_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 2) 0x7d6af631fbcad681 d12_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_8_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 22) 0x7dcaf631fa0a4691 d12_8 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb12_9_ok : checkD1Cert chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 (1 <<< 0) 0x7de2f6317a8a4490 d12_9 = true := by decide
private lemma orbs_12_ok : checkOrbsG5 chkMode_12 compat_12 1 0xe00204908042d0 0xf42d200b02c0 0x1ce0f631b2806018 0x7fffffffffffffff orbs_12 = true := by
  unfold orbs_12
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7fffffffffffffff - (1 <<< 43)) &&& compat_12 43 = 0x3def65ad6fffffff by decide]; exact orb12_0_ok
  rw [show 0x7fffffffffffffff - (0x7fffffffffffffff &&& 0x80000000000) = 0x7ffff7ffffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7ffff7ffffffffff - (1 <<< 26)) &&& compat_12 26 = 0x3bdfe7fff80fffff by decide]; exact orb12_1_ok
  rw [show 0x7ffff7ffffffffff - (0x7ffff7ffffffffff &&& 0x4000000) = 0x7ffff7fffbffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7ffff7fffbffffff - (1 <<< 33)) &&& compat_12 33 = 0x7fcfe781fbbfffff by decide]; exact orb12_2_ok
  rw [show 0x7ffff7fffbffffff - (0x7ffff7fffbffffff &&& 0x210004200000000) = 0x7deff7bdfbffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deff7bdfbffffff - (1 <<< 8)) &&& compat_12 8 = 0x6d6eb7bdfbfffc49 by decide]; exact orb12_3_ok
  rw [show 0x7deff7bdfbffffff - (0x7deff7bdfbffffff &&& 0x40100) = 0x7deff7bdfbfbfeff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deff7bdfbfbfeff - (1 <<< 39)) &&& compat_12 39 = 0x75efd039bbfb7eff by decide]; exact orb12_4_ok
  rw [show 0x7deff7bdfbfbfeff - (0x7deff7bdfbfbfeff &&& 0x18c00012048) = 0x7deff631fbfadeb7 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deff631fbfadeb7 - (1 <<< 1)) &&& compat_12 1 = 0x7de3f630fbdadc24 by decide]; exact orb12_5_ok
  rw [show 0x7deff631fbfadeb7 - (0x7deff631fbfadeb7 &&& 0x5000000000802) = 0x7deaf631fbfad6b5 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deaf631fbfad6b5 - (1 <<< 20)) &&& compat_12 20 = 0x7de8f631d94ad6b5 by decide]; exact orb12_6_ok
  rw [show 0x7deaf631fbfad6b5 - (0x7deaf631fbfad6b5 &&& 0x300000) = 0x7deaf631fbcad6b5 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deaf631fbcad6b5 - (1 <<< 2)) &&& compat_12 2 = 0x7d6af631fbcad681 by decide]; exact orb12_7_ok
  rw [show 0x7deaf631fbcad6b5 - (0x7deaf631fbcad6b5 &&& 0x9024) = 0x7deaf631fbca4691 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deaf631fbca4691 - (1 <<< 22)) &&& compat_12 22 = 0x7dcaf631fa0a4691 by decide]; exact orb12_8_ok
  rw [show 0x7deaf631fbca4691 - (0x7deaf631fbca4691 &&& 0x1400000) = 0x7deaf631fa8a4691 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x7deaf631fa8a4691 - (1 <<< 0)) &&& compat_12 0 = 0x7de2f6317a8a4490 by decide]; exact orb12_9_ok
  rw [show 0x7deaf631fa8a4691 - (0x7deaf631fa8a4691 &&& 0x48000401) = 0x7deaf631b28a4290 by decide]
  rfl
private lemma solve_cls_12 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_12)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_12_ok vm_12_ok comp_12_ok auts_12_ok cands_12_nodup
    root_12_ok orbs_12_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd0 hd2
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero hd0)
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw1
  have hd_eq := disjOrd_eq_of_masks hcid hL4_eq
  have hne0 : (maskDisjOrd (n45TargetMasks cid) != 0) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd0)
  have hne2 : (maskDisjOrd (n45TargetMasks cid) != 2) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd2)
  have hcase : cid = 11 ∨ cid = 12 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) != 0 && maskDisjOrd (n45TargetMasks c) != 2) ||
      ([11, 12] : List Nat).contains c) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hne0, hne2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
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
  · exact False.elim (solve_cls_11 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)
  · exact False.elim (solve_cls_12 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
