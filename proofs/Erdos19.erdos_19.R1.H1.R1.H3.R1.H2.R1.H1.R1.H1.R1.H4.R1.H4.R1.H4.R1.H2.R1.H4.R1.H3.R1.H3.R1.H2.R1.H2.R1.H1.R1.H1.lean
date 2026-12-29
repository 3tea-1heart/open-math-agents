import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H1.R1.H1`
(isomorphism classes `['3', '4']`) via finite orbit-reduced 7-coloring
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

private def l4_3 : List Nat := [0xf,0xf0,0x311,0xc21,0x1540]
private def cands_3 : List Nat := [0x1081,0x412,0x812,0x1012,0x122,0x222,0x1022,0x242,0x842,0x182,0x282,0x482,0x882,0x1082,0x902,0x602,0xa02,0x1202,0x1802,0x414,0x814,0x1014,0x124,0x224,0x1024,0x244,0x844,0x184,0x284,0x484,0x884,0x1084,0x904,0x604,0xa04,0x1204,0x1804,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x188,0x288,0x488,0x888,0x1088,0x908,0x608,0xa08,0x1208,0x1808,0x1810,0x1220,0xa40,0x980,0x680,0xa80,0x1280,0x1880,0x1a00]
private def compat_3 (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x9ffdffff7fffdffe else 0xffffffdffff777f1) else (if i < 3 then 0xff7fffbfffeaaef1 else 0xff7fff7fffd9dfb1)) else (if i < 6 then (if i < 5 then 0xfffffeffffbfbd8f else 0xfefffdffff7c7b0f) else (if i < 7 then 0xfefffbfffef9df87 else 0xfdfff7fffdfc7a5f))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xfdffeffffbfaae7b else 0xfbffdffff7ff81ef) else (if i < 11 then 0xc7ffbfffeffc415f else 0xf7ff7fffdfff41fd)) else (if i < 14 then (if i < 13 then 0xabfeffffbffa80fb else 0x9ffdffff7ff9c1b6) else (if i < 15 then 0xfbfbfffefffaaceb else 0xf7f7fffdfffc735d)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x6deffffbfff82a5b else 0x5edffff7fff85b17) else (if i < 19 then 0x3f3fffeffff88eb3 else 0xffffffdddfc7fffd)) else (if i < 22 then (if i < 21 then 0xff7fffaabbc7fffb else 0xff7fff677ec7fff7) else (if i < 23 then 0xfffffefef63fffef else 0xfefffdf1ec3fffdf))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xfefffbe77e1fffbf else 0xfdfff7f1e97fff7f) else (if i < 27 then 0xfdffefeab9effeff else 0xfbffdffe07bffdff)) else (if i < 30 then (if i < 29 then 0xc7ffbff1057ffbff else 0xf7ff7ffd07f7f7ff) else (if i < 31 then 0xabfeffea03efefff else 0x9ffdffe706dfdffe))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xfbfbffeab3afbfff else 0xf7f7fff1cd777fff) else (if i < 35 then 0x6defffe0a96effff else 0x5edfffe16c5dffff)) else (if i < 38 then (if i < 37 then 0x3f3fffe23acbffff else 0xfff77f1ffff7fffd) else (if i < 39 then 0xff2aef1fffeffffb else 0xff1dfb1fffdffff7))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xfffbd8ffffbfffef else 0xfec7b0ffff7fffdf) else (if i < 43 then 0xfe9df87ffeffffbf else 0xfdc7a5fffdffff7f)) else (if i < 46 then (if i < 45 then 0xfdaae7bffbfffeff else 0xfbf81efff7fffdff) else (if i < 47 then 0xc7c415ffeffffbff else 0xf7f41fdfdffff7ff)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0xaba80fbfbfffefff else 0x9f9c1b7f7fffdffe) else (if i < 51 then 0xfbaacebeffffbfff else 0xf7c735ddffff7fff)) else (if i < 54 then (if i < 53 then 0x6d82a5bbfffeffff else 0x5e85b177fffdffff) else (if i < 55 then 0x3f08eb2ffffbffff else 0x3f3fff2fffcbfff3))) else (if i < 60 then (if i < 58 then (if i < 57 then 0x5edff9f7fe7dff9f else 0x6defe7fbf9fefe7f) else (if i < 59 then 0xabfadffeb7ffadff else 0xc7f73ffdcfff73ff)) else (if i < 62 then (if i < 61 then 0x1eebffbaffeebff else 0x6ddbff76ffddbfe) else (if i < 63 then 0xb3cffef3ffbcffe else 0xc0fffe3fff8ffff))))))
private def modes_3 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,0],[0,1,2,3,4]]
private def badCols_3 : List (List Nat) := [[0x7fffffffffffffff,0xbfbc6bef1afbc6bf,0xdfdd977765ddd977,0xefeebdbbaf6eebdb,0x0,0x0,0x0],[0xefffffffffffffff,0x7f83ffe0fff83fff,0xbfbc6bef1afbc6bf,0xdfdd977765ddd977,0x0,0x0,0x0],[0x7fffffffffffff,0x7f83ffe0fff83fff,0xbfbc6bef1afbc6bf,0xdfdd977765ddd977,0xefeebdbbaf6eebdb,0x0,0x0]]
private def auts_3 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,2,3,1,4,5,6,7,8,9,10,11,12],[0,3,1,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,7,10,11,8,9,12],[0,2,1,3,5,4,6,7,10,11,8,9,12],[0,2,3,1,5,4,6,7,10,11,8,9,12],[0,3,1,2,5,4,6,7,10,11,8,9,12],[0,1,2,3,8,10,6,12,4,9,5,11,7],[0,1,3,2,8,10,6,12,4,9,5,11,7],[0,2,1,3,8,10,6,12,4,9,5,11,7],[0,2,3,1,8,10,6,12,4,9,5,11,7],[0,3,1,2,8,10,6,12,4,9,5,11,7],[0,1,2,3,10,8,6,12,5,11,4,9,7],[0,2,1,3,10,8,6,12,5,11,4,9,7],[0,2,3,1,10,8,6,12,5,11,4,9,7],[0,3,1,2,10,8,6,12,5,11,4,9,7]]
private def chkMode_3 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x1 0x7fffe 0x1ffff80000 0x7fffe000000000 0x8000e00038000e 0x100070001c00070 0x200180006000180 0x7c03e000f8003e01 0x404210108404210 0xbb384a0e128384a0 0x808802220088802 0xd6d5105544155104 0xe1e2049881262049 badCols_3 m U b0 b1 b2
private def c3_0 : Cert := .s 1 0x1000012202a250 0x502042807807300 0x590012821c054d0 [(5,.s 1 0x2010202902400203 0x2240807007300 0x2080042121405123 [(58,.c 0 0x92040024000120 0x410002803002000 0x2480012821400023),(40,.ds 0x5192f [(32,.c 0 0x90010021001100 0x2010002802002202 0x2082012920000023)])]),(61,.s 0 0x2010042104400042 0x410200003805280 0x2480012121c05212 [(8,.s 2 0x2000210102408210 0x400242023800302 0x2410012001c00012 [(6,.c 0 0x90200022800300 0x2410002100000040 0x480212102c08242)]),(15,.ds 0x3a8d62d47d12c26 [(32,.c 0 0x80050001809040 0x2000202102801200 0x2090012120008010)])]),(45,.ds 0x16c [(13,.ds 0x1ac47 [(1,.c 1 0x80200122004090 0x10240006402180 0x190000821c02012),(42,.c 1 0x20290280c080 0x10240006402180 0x90002820c06010)]),(1,.s 1 0x90200002400480 0x100240823805140 0x180000905c05583 [(17,.dc 0x695023b8d32d48a10c26),(4,.ds 0xf026 [(10,.c 0 0x90040022000110 0x110200801800400 0x180200907800013)])]),(0,.ds 0x6f9a5470470f83309405 [(10,.s 0 0x90040020400440 0x110200803804100 0x180002005c04511 [(32,.dc 0x5bd1f414ce14c26)])])]),(0,.s 1 0x80010102028490 0x5000428218256c0 0x590012803c05213 [(8,.ds 0x43 [(6,.c 0 0x90010020008500 0x410000902000240 0x480012100c08443)]),(26,.c 0 0x90050020400050 0x510002801825680 0x580012805c0d213)]),(1,.ds 0xf [(12,.dc 0x6f9a5631463143c0cc0d),(14,.c 0 0x110040821804040 0x90010000422480 0x182010807c04082)])]
private def c3_1 : Cert := .s 0 0x89001000440ac00 0x512200002085280 0xd800120d848d602 [(32,.s 0 0x10002080083700 0x892210212000090 0x980012310083e12 [(15,.c 1 0x80210112008210 0x102a02000081300 0x190012092083111),(47,.ds 0x17a3eccf [(0,.c 0 0x90810212000110 0x110000000081680 0x180010312081213)]),(0,.ds 0x1884b0f806 [(10,.dc 0x5bccf14c26)])]),(33,.s 1 0x11020204c000202 0x2200208007a11 0x182012244404493 [(58,.ds 0x1d65ecfc34c6c [(8,.dc 0x17443)]),(31,.s 0 0x100802004005700 0x10000080401c82 0x190012200404a12 [(45,.c 1 0x10200280004090 0x80200000401d80 0x190002084400c12)]),(47,.s 0 0x11080004c000102 0x90010000402680 0x180010248404093 [(12,.c 0 0x80810204001010 0x100000008001080 0x190010200400013)]),(8,.ds 0x47 [(4,.ds 0x25 [(10,.c 0 0x82000200000510 0x100202048000400 0x190002240000013)])])]),(47,.ds 0x5e86b1083e [(4,.s 0 0x500800044001502 0x10000088083481 0x590000052082013 [(15,.c 0 0x8080005c008100 0x500000052083000 0x590000088089011)]),(0,.ds 0x38cdb33405 [(30,.dc 0x3dccb2747512c0f)])]),(8,.ds 0x5bc6b17842 [(0,.c 0 0x880010010408d00 0x50020205a000602 0xd90012048488813),(4,.ds 0x940f [(27,.dc 0x37c9d)])]),(4,.ds 0x6952f3d0e41882503c05 [(27,.dc 0xdf27464),(26,.ds 0 [(12,.dc 0x690e61f4670980d)])]),(0,.ds 0xf236ccd17805 [(28,.dc 0x16e38cb51683e)])]
private def c3_2 : Cert := .s 0 0x92010216000110 0x100001080286a0 0x480012b1382d4b0 [(22,.s 0 0x412000204085300 0x100028520200a0 0x4800022404adea0 [(1,.s 0 0x82000054000120 0x400000a52025680 0x490000a02405222 [(6,.ds 0x18b438f2398ce15032 [(8,.dc 0x18a46cf7390cb12c37)])]),(6,.c 0 0x90000044408c40 0x412002002081280 0x480002a1048df00)]),(30,.s 0 0x10002041000170 0x12000a02804280 0x80012a4280ce70 [(17,.ds 0x6998a4bd0d3d0c622c5e0940e [(19,.dc 0xcd31c9e17426)]),(1,.s 0 0x900000010004e0 0x12000a02804300 0x820102408045a2 [(4,.c 0 0x82000242000110 0x10000040000480 0x90000a03800012)]),(19,.c 0 0x82010040008d20 0x8438042a0 0x9001080188ce50)]),(11,.ds 0x1d74bc5d0ec37 [(14,.ds 0x18f4b49f22c5a [(6,.dc 0x6352f47d0d39ccf2fc9d17832)]),(19,.ds 0x9f [(32,.c 0 0x20001118001a0 0x80010812820800 0x920101020808f0)])]),(6,.s 0 0x41200210c000140 0x10000a12805200 0x48001230880d6c0 [(1,.s 0 0x92000204800300 0x4100001080004c0 0x480010b1a800242 [(12,.c 0 0x10000a02801040 0x90010018000080 0x82010b16801002),(14,.dc 0x6fd8d51d1e398db3387615c32)]),(19,.c 1 0x40000091a80d200 0x8201001c000580 0x4900108028856c0)]),(1,.s 0 0x82010216800130 0x4000008018256a0 0x490010a1b005212 [(32,.c 0 0x90010211001110 0x100009020206a0 0x820103108204b2)]),(19,.ds 0x9f [(15,.c 1 0x40000091980d000 0x8201001e000100 0x490010803885210),(32,.c 1 0x2000912820020 0x80010813001580 0x920100008806b0)])]
private def c3_3 : Cert := .s 0 0x80200206803c00 0x24000009d8029480 0x49020034a8a8091 [(1,.s 0 0x10800084001511 0x2080200a12801400 0x4902403ca800013 [(13,.c 0 0x90000214002010 0x10a00803800180 0x480a40b59800112),(17,.ds 0x16b39c8b [(24,.c 0 0x90800213000110 0x410200048021000 0x480000356001013)]),(7,.s 1 0x90000298000090 0x20000401cc001081 0x2480200b15800013 [(47,.s 0 0x90040250001010 0x10800889800080 0x2080800b15800013 [(58,.dc 0x7add76957a55d1b38cd22f03f)])]),(24,.ds 0xc2 [(26,.c 2 0x201020000c000003 0x80a00219000010 0x2080000214001413)])]),(24,.s 0 0x10800041083101 0x20014c029c80 0x9000031608ac11 [(58,.c 0 0x90800216000810 0x241000000102a400 0x480002213088191),(61,.ds 0x1ee6912e3dc6216846 [(47,.ds 0 [(12,.c 1 0x200000030c008080 0x8080000b001080 0x2090800106080010)])]),(37,.ds 0x12f [(15,.c 0 0x80200049009100 0x10000052000010 0x9020210c00a011),(11,.dc 0x6f9a74b50e414e4354ce09805)])]),(8,.ds 0x54842 [(13,.s 0 0x10802000082100 0x410240948008000 0x48004235a08a010 [(23,.c 0 0x410040148008100 0x90a00000802000 0x480a02148888010)]),(11,.ds 0x6912f4345e [(45,.ds 0x16b4b50f3f4f53949f22c07 [(61,.ds 0x1ed3dc9d [(33,.dc 0)]),(32,.dc 0x157438fa3989d17c05)])]),(47,.ds 0x17a [(42,.ds 0x157 [(17,.dc 0x1a45f952434db)])]),(37,.ds 0x12f [(15,.dc 0x6912d)])]),(37,.ds 0x12f [(15,.dc 0x691574b4d533462),(42,.ds 0x152 [(13,.c 0 0x40004215c800080 0x10200812802000 0x490002308002090)])]),(47,.ds 0x17a [(13,.c 0 0x41004014c00a080 0x90800812800000 0x480840348888090),(42,.ds 0x157 [(17,.c 1 0x8080019a820000 0x4000402dc001000 0x490800202881011)])]),(42,.ds 0x152 [(13,.c 0 0x40004015c80a080 0x80200a12800000 0x490040348088090)])]
private def c3_4 : Cert := .ds 0x17a [(26,.ds 0xd2 [(24,.s 0 0x10800201083200 0x201001001c000003 0x208001020408b6a3 [(17,.dc 0x1d63948b),(58,.c 0 0x90800211000000 0x24100000000824a0 0x4800102140880a3)]),(0,.s 0 0x80840004c01440 0x4000008180294a0 0x490800008ca80a3 [(33,.dc 0x5e9575190f36c8b19c4f0ec2c),(9,.c 0 0x808400148000e0 0x100008108a0200 0x908100004882a3),(40,.dc 0x5e9462f07e1583e)]),(42,.s 0 0x400840214881200 0x2010000098822402 0x4900402880892a2 [(35,.c 0 0x8080000c0094a0 0x10000800403600 0x49004000848a0a2),(22,.ds 0xb5 [(5,.dc 0x6fda53ece70b00d)])]),(1,.s 0 0x9080000c0000e0 0x2410000a00823600 0x480010a988012a2 [(22,.ds 0xb6 [(5,.c 0 0x400800a04001220 0x2080000090002020 0x490000a10401202)])]),(19,.c 0 0x10800004883200 0x2400000898821060 0x4900100084aa6e0)]),(8,.ds 0x42 [(6,.ds 0x1f835 [(0,.ds 0x3806 [(10,.s 0 0x90810000400440 0x41000094a000002 0x480010348c00503 [(19,.dc 0x9d)]),(19,.c 0 0x80810010c08100 0x40000095a800240 0x490010148488041)]),(1,.ds 0xe [(10,.s 1 0x90000202800400 0x400800148000540 0x480010bca800042 [(22,.dc 0xb5)])]),(19,.ds 0x9e [(22,.dc 0x75dbd698f42d47d15436),(15,.dc 0x7d11832)])]),(0,.ds 0x3806 [(10,.s 0 0x90810001400500 0x410040948000002 0x48005034ac00403 [(19,.dc 0x694cb2f09d)]),(19,.s 0 0x90840001c00100 0x41000095a028020 0x480810148ca8021 [(9,.ds 0x4b [(28,.dc 0xe7)])]),(42,.s 0 0x80840050c00100 0x40000095a028220 0x490800108c28023 [(33,.dc 0x5e957438f72d48b1382c)])]),(42,.ds 0x1552380d [(5,.ds 0x2782e [(13,.s 1 0x80800a02402000 0x10040002082102 0x490800148480022 [(28,.c 0 0x10040010000100 0x10002000 0x90800000000020)]),(22,.dc 0x1d66957f5490e3d0b51382c)]),(19,.ds 0x9e [(22,.s 0 0x80800050408500 0x2400040852020000 0x49004000248a600 [(31,.dc 0xfb)])])]),(19,.ds 0x9e [(22,.ds 0x2dc4e [(25,.dc 0x7b97f3e8cb1ac4b)])]),(1,.ds 0x2380d [(5,.ds 0x6f9a7438f4338b51bc2c [(58,.dc 0xb7)])])]),(0,.s 0 0x80800213801440 0x4000009480296a0 0x49000035a8a80a3 [(22,.s 0 0x808000500084e0 0x400040a52021200 0x4900402024096a3 [(19,.ds 0x9f [(25,.dc 0x2d89d14c2c)])]),(42,.ds 0x157 [(5,.c 1 0x80800118000020 0x400040a5a001200 0x490800a02080223),(17,.c 1 0x8080011a820000 0x400040258001200 0x490800202881203)]),(40,.ds 0x146 [(23,.dc 0x2f053)])]),(42,.s 0 0x10040040083620 0x24000009980284a0 0x490800108caa280 [(33,.c 0 0x4100402c0001200 0x20908000000224a0 0x4808403084012a2),(25,.ds 0xcd [(1,.c 0 0x908000c0000020 0x2410040002023600 0x48084010a401222),(22,.ds 0xb7 [(58,.c 0 0x410040000080020 0x2090800082002000 0x4808000024a8420)])]),(1,.c 0 0x90840040c01000 0x4100001080226a0 0x2480800998c200a2)]),(1,.s 0 0x90800203800240 0x24100001480224a0 0x480010bda8202a2 [(12,.dc 0x1a55191b3ece3374bc2d464),(22,.s 0 0x808000500004e0 0x2400000ad2002200 0x490000a024006a2 [(17,.dc 0x1d66fd7f438fa3c8ce22c4e)])]),(19,.ds 0x9e [(22,.ds 0x2dc4e [(25,.s 0 0x80800040409400 0x100000c2003200 0x4900000804a8460 [(61,.c 0 0x10800040080060 0x2400000042001220 0x490000002489200)])])])]
private def c3_5 : Cert := .s 0 0x10050001403c40 0x2090200a92800200 0x48021034ac2bea0 [(29,c3_0),(56,c3_1),(59,.s 0 0x880050001c01050 0x40020294a8212a0 0xc900121c84220b1 [(14,.s 0 0x10040044882061 0x880210008c200a0 0x890012881486001 [(49,.ds 0x628f42f40e [(25,.c 1 0x200204a024060 0x882010003400000 0x8900120484a0062),(6,.dc 0x1a46352e478f22f89d1d80d)]),(25,.s 1 0x2020ca004002 0x10240003082041 0x8900120c8482003 [(17,.ds 0x2380f [(31,.c 0 0x10040082004000 0x890210000420000 0x880052002484002)]),(5,.ds 0x2e [(1,.c 0 0x800100c2002020 0x800240049004020 0x890050003404003)])]),(1,.c 2 0x210808426081 0x102400cd0200c2 0x10010081c02023)]),(49,.ds 0x18a3489d1080d [(6,.ds 0x35 [(1,.ds 0xf [(7,.c 0 0x890010044000040 0x412000800801280 0xc80010908c01202)])]),(24,.ds 0xc5 [(19,.ds 0x755a462cd7308621343b [(27,.dc 0x1df6fd8d36cd63388b0b425)])])]),(26,.ds 0xd2 [(24,.dc 0x36cc72748b1a86713c3b0b00d),(19,.ds 0x9d [(31,.dc 0x16f3ec4d)]),(1,.ds 0xd [(13,.dc 0x1571a82c)])]),(8,.ds 0x10837 [(1,.ds 0xd [(13,.dc 0x1d56916d474cd2f46b)]),(19,.ds 0x9d [(31,.ds 0xfa [(42,.c 2 0x10200102420210 0x400240082080300 0x410040000c80030)])])]),(1,.ds 0xd [(13,.dc 0x55cc51a82c)]),(19,.ds 0x9d [(31,.ds 0x3e835 [(42,.c 2 0x10200102420090 0x400240082081280 0x410040000c81230)])])]),(49,c3_2),(14,.s 0 0x80050256000460 0x102000880224a1 0x90812a93806001 [(15,.s 0 0x20100500c4002041 0x9000081a408000 0x2080812089c0e001 [(45,.s 1 0x2010000890086001 0x20000408d5408040 0x90200003c8a001 [(37,.dc 0x1be69d6e4b47e1b405)]),(19,.ds 0x9e [(31,.dc 0x3eccd)])]),(61,.ds 0x1ed31cbc2dc9d17c0f [(47,.s 1 0x10000203404080 0x20000500460800c2 0x2090810001c80022 [(27,.ds 0xdc [(25,.c 0 0x840001084060 0x2080010002000020 0x9005000a084002)])])]),(11,.ds 0x3f4bc2dc5f [(19,.ds 0xc727405 [(31,.c 0 0x90050004400800 0x102000800a00e0 0x80210002ca4060),(35,.dc 0x6916f46cdf2d85e0fc2f)]),(0,.c 1 0x80210a1a024080 0x1024004d4208c0 0x90012013c00821)]),(22,.s 1 0x2a900a44a0 0x80a408d6000040 0x90a020024a24a1 [(1,.c 1 0x80a00a120040a0 0x40056422440 0x90a000804224a3)]),(1,.ds 0xf [(13,.c 0 0x10800a13804000 0x902000080020a0 0x80250a5e8040a2)]),(19,.ds 0x9f [(31,.dc 0x5e96e554bc27453)])]),(4,c3_3),(47,c3_4),(0,.ds 0x4b47e03806 [(10,.s 0 0x90050001400440 0x41020294a000002 0x480012348c00503 [(26,.dc 0x47cdb348c72fc9d),(19,.dc 0x1a52f09d10837)]),(12,.s 0 0x42109c210a0 0x80210a12808020 0x902123084a8083 [(6,.c 0 0x80210204809040 0x291ac01080 0x90212308488083),(26,.s 0 0x80050011c09000 0x102000188a0082 0x90012004488023 [(33,.dc 0x438b7),(35,.dc 0x1a54bd1f3489d19c3e0b00d)])]),(11,.ds 0x168460f835 [(26,.ds 0xd2 [(24,.c 0 0x80010214000820 0x4002020090200a0 0x490012211080001),(19,.c 0 0x80050014c00840 0x4002008188200a0 0x4902100084808a1)]),(19,.ds 0x9e [(22,.c 0 0x90040040400840 0x410200812020020 0x4802000004a09a1)])]),(26,.ds 0xd2 [(24,.c 0 0x90000211000000 0x4102020080a02a0 0x4800122140a80a3),(19,.c 0 0x80050014c00040 0x4002008188282a0 0x4900100084a80a1)]),(19,.c 0 0x80050011c08180 0x40020095a820260 0x4900101484a80e1),(8,.dc 0x10835)]),(8,.ds 0x42 [(6,.ds 0x12d1f835 [(1,.ds 0xe [(10,.ds 0x3e853 [(35,.dc 0x16e478b7)])]),(19,.ds 0x7b5d76f94547cf236c9d11432 [(32,.dc 0x1eb5b51b41cce2f87f15c4e)])]),(1,.ds 0x2380d [(5,.ds 0x1be69d6e438f4338b51bc2c [(58,.dc 0xb7)])]),(19,.ds 0x9e [(22,.c 0 0x4102400400a0020 0x2010000892002300 0x24802008904a8d20),(11,.dc 0x5b85f)]),(37,.ds 0x12d [(15,.ds 0x7e [(13,.c 0 0x400042159800100 0x10200812802000 0x49001214840a000)])])]),(1,.s 0 0x80240206801640 0x24000009d80214a0 0x49020034bc202a2 [(13,.dc 0x157518bc1a82c),(40,.s 0 0x90000203801200 0x4100001480204e0 0x2480010bda800262 [(26,.s 0 0x900000010004e0 0x410000a98801200 0x2480010a048016a2 [(17,.dc 0xfa3988b)])])]),(19,.ds 0x9e [(11,.ds 0x5a0f835 [(22,.c 0 0x90040044400840 0x2010000892000080 0x24802008904a0820),(26,.ds 0xd2 [(24,.dc 0x37cc52382f)])]),(22,.c 0 0x4102400440a0060 0x2010000892003200 0x4802000024ab6a0),(26,.dc 0x7b9d76f56d47cdb348c723867)]),(26,.ds 0xd2 [(24,.dc 0x51d2e3186a1684e),(37,.ds 0x12d [(15,.c 0 0x410042804801240 0x2010000098402000 0x2480212800c0b200)])]),(37,.ds 0x12d [(15,.ds 0x7e18835 [(13,.c 0 0x400042159800000 0x10200812802000 0x49001214840a000)])])]
private def c3_6 : Cert := .s 0 0x1000900045c03140 0x10240001480096a0 0x84810313c085b0 [(14,.s 0 0x10809000140024e0 0x10200100d8008402 0x808102c280c0a3 [(57,.s 0 0x80800041408460 0x2200100c8002021 0x280010290c0e401 [(1,.c 1 0xa0000210806400 0x8000c9002460 0x2800102d8c00023),(19,.c 1 0xa0000010c04400 0x8000d9008460 0x2800100c8c8a021)]),(24,.s 1 0x2001001e004003 0x900219082000 0x8011020608a4a3 [(30,.dc 0xf633007)]),(22,.s 1 0x200000d2006002 0x900006082061 0x801000d04884a3 [(33,.c 1 0x800002800064a0 0x208000c4002040 0xa01000404004a3)]),(19,.c 1 0xa0800012804400 0x1000dc00a4e0 0x808100ca8880a1)]),(31,.s 0 0x1004110080081102 0x1220800006001250 0x2848100060884f2 [(22,.ds 0xb5 [(5,.s 1 0x204100202400002 0x20000082081300 0x2a0900000481222 [(26,.c 0 0x1080800204001200 0x1004000080081020 0xa4000200480222)]),(33,.c 0 0x1080100204001440 0x1220800000401780 0x284800280400182)]),(23,.ds 0xbc [(60,.c 1 0x201001800800d0 0x80800084800380 0x84110000888252),(32,.ds 0x51506 [(19,.dc 0x735be519072747e1583e0d425)])]),(33,.s 0 0x1200900084001140 0x10240001000016a0 0x2841103800005b0 [(1,.ds 0xe [(8,.dc 0x5410837)])]),(32,.ds 0x6f97e51d053389f0980f [(6,.c 1 0x80800102008680 0x20100000081740 0x2a0810082081182)])]),(57,.s 0 0x200810041081051 0x20000148403602 0x2a0010318c80013 [(5,.s 0 0x200000051403002 0x24010258080201 0x284810201480023 [(32,.c 1 0xa0800100002220 0x211003200 0x280810210080023)]),(15,.c 1 0xa4800108c08200 0x20000059001250 0x280810050c82051),(50,.ds 0x73dab658db1b85609c07 [(1,.ds 0 [(4,.c 0 0x80800050001410 0x220000019000402 0x284800201802013)])])]),(19,.ds 0x9f [(32,.s 1 0xa0800102802600 0x1000100b781 0x809100028880f1 [(28,.c 0 0x80810011001110 0x20100000083240 0x8011011008a0f1)]),(15,.s 0 0x1004100041083101 0x102080004e001250 0x8481000648a051 [(28,.dc 0x16639062),(23,.c 0 0x80810004809100 0x1020000048801250 0x108411004008a051)]),(0,.ds 0x7 [(10,.dc 0x1673c854)])]),(1,.ds 0x3c07 [(10,.ds 0x54 [(30,.dc 0x59cf2)]),(5,.ds 0x2c [(12,.c 0 0x80810216001000 0x20100009401002 0x84110313400023),(60,.c 1 0x84800200002220 0x20100109402300 0xa081010e400023)]),(7,.ds 0x3e [(23,.dc 0x418bf)])]),(0,.ds 0x7 [(10,.ds 0x54 [(30,.dc 0x59cf2)])])]
private def c3_7 : Cert := .s 0 0x10051002f2805100 0x108120004800b6a0 0xa420031ac0c8a2 [(58,.s 0 0x420100004082462 0x802091c00520 0xca0812021c80902 [(15,.s 1 0x420002091800000 0x2009000b4080150 0x680112021c88050 [(25,.c 1 0xa0800022002010 0x400102083082140 0x480812020488051),(13,.ds 0x6c [(28,.c 0 0x80110011408100 0x420000010082000 0x6a0812004488010)]),(0,.s 0 0x80810011c08100 0x420002010880040 0x680112004488051 [(29,.dc 0x3a8c7)])]),(33,.ds 0x73d0d0ec25 [(11,.s 0 0x2001020840009a1 0xa0010000400030 0x6800122804001d1 [(24,.c 0 0x80110201000830 0x4200000000000a0 0x6a0012204000111)]),(0,.s 0 0x80100204000470 0x420002001000422 0x680012201400193 [(47,.ds 0x17a [(44,.dc 0x595460fc0d)])])]),(25,.s 1 0x420002002082002 0x9000a3002170 0xc80812020480c72 [(0,.ds 0x17b59c07 [(29,.c 0 0x80110020400530 0x420000001000460 0x480012003400053),(6,.dc 0x11c33)])]),(7,.s 1 0x420002080080082 0x900085c028c0 0xc80812031c80812 [(0,.ds 0x17b59c07 [(11,.c 0 0x80110011c00840 0x420000010880080 0x4a0012004480811),(24,.dc 0x35cc3)])]),(57,.s 0 0x420800020880822 0x880010090802420 0xea0012010480413 [(6,.dc 0xe317c32),(24,.dc 0xef30853)]),(4,.c 0 0x8809000b1800900 0x420000010882402 0xca0802024080813),(0,.ds 0x7 [(47,.c 0 0x80900011c00500 0x420000010080460 0x480810004c80063),(24,.dc 0x35cc2)])]),(59,.s 2 0x24002109c04202 0x22011000c0823c1 0x201012041c81183 [(4,.s 0 0x201102081883101 0x2120014c801082 0xaa0002144082013 [(25,.ds 0x37ccb [(50,.c 0 0x8800000c1001110 0x2400004a003000 0x884002002082013)]),(50,.ds 0x6ad973f8f4348c72fc6a1183e [(19,.c 0 0x880000044801010 0x220000089801180 0xa84000081082191)])]),(31,.ds 0x6a9965b9464bcff330bd2782d [(12,.ds 0 [(5,.s 1 0x8a0210102400000 0x200202002081002 0xa84112080480022 [(26,.c 0 0x880000004401000 0x20002080001020 0x884212080480022)]),(22,.c 1 0x884200002400080 0x203000060810c0 0xaa0002080481002)]),(22,.s 1 0x220002006004082 0x53000820801e0 0xa85202004480062 [(9,.ds 0x4c [(7,.c 0 0x881100004400040 0x25000080000280 0x884002080480082)])])]),(45,.c 2 0x220202102084083 0x300007c031c0 0x200002041c81123),(5,.ds 0x2d [(12,.c 1 0x8a4010108400000 0x20100009081020 0xa80112006480023),(25,.c 2 0x24010102086203 0x10200b402300 0x5012048480023)]),(25,.c 2 0x24010102086203 0x110200b402340 0x4012048481103)]),(47,c3_6),(57,.ds 0x1ce4b8f22f09e09806 [(28,.s 1 0x220002100406203 0x5200001083a60 0x285212010480073 [(15,.c 1 0x84210110008210 0x21200001085240 0x2a0012010487011)]),(14,.s 0 0x81010041408c60 0x2012020c8002021 0x2a00120a048ec01 [(1,.c 1 0xa0200200806400 0x10000e9002460 0x2802102e8c00023),(23,.dc 0x3c8bc),(33,.ds 0x6ad0d [(45,.c 1 0xa0200200006400 0x200000041402c40 0x280202281400821)])]),(33,.ds 0x51d0f3f8f430832 [(27,.c 0 0x80010200003c30 0x25000009000460 0x285012201000053),(50,.s 2 0x24000200403e00 0x200002081002643 0x2200020c0401823 [(4,.dc 0x6309c0e)]),(5,.dc 0x1882c)]),(50,.ds 0x1bd6ad9736c550d82c03c07 [(13,.dc 0xc71b825),(12,.c 1 0xa4000008c08000 0x20000029081070 0x2800020a0c80073),(24,.dc 0x31c06)]),(24,.s 1 0x220202108080203 0x1200069001230 0x280012060088c33 [(13,.dc 0x73dbe4bcf53b89f1bc2e0980d)]),(40,.s 0 0x10021e0801021 0x221000008883240 0x28001210008ac61 [(1,.c 0 0x81000060801060 0x21000108003600 0x2a0010188800023)]),(6,.c 0 0x810000e0809c00 0x221200008881240 0x280202100488c43)]),(4,.s 0 0x100530000500bc02 0x108000029a801480 0xa5200273808012 [(8,.s 1 0x8420030280a400 0x20d9002502 0xa02022fa880012 [(11,.s 1 0xa0000198000800 0x520029b800100 0x85202202880811 [(30,.c 0 0x80000043800900 0x24200240000000 0x84202202880811)]),(48,.s 1 0x2100010100a402 0x800002b2802500 0x81002213888013 [(27,.c 0 0x81000203800110 0x21002008882400 0x8000220208a413)]),(0,.ds 0x3d4e427c07 [(27,.c 0 0x80000203800110 0x1020002008880400 0x1084002202088413)])]),(19,.s 0 0x1081300046803800 0x10050001d8009480 0xa4200102888490 [(0,.ds 0x7 [(10,.ds 0x1ab608f735cc215005 [(50,.dc 0xf2348c7)]),(24,.dc 0x6ad6f414e6354c227c7d09805)]),(24,.ds 0xc7 [(32,.c 0 0x1080200011009c80 0x1020000112002400 0xa1300100088090)])]),(32,.s 0 0x1021100181001802 0x1001002002803481 0xa0002332802813 [(15,.c 1 0xa0200130000010 0x1300081009000 0x801020b280a011),(45,.dc 0x5ac54)]),(0,.s 0 0x1081100274001810 0x1025000049009480 0x84002233808493 [(45,.ds 0x16f [(10,.dc 0x6bd6b3dcd730854)])]),(37,.s 0 0x1081300206803800 0x1025000009009480 0x842022d3808490 [(29,.c 0 0x100530000500b480 0x1020002002801400 0x85202023808090)])]),(26,.s 0 0x1000002015c02c02 0x1024010238080600 0x84212221c880a2 [(12,.s 1 0x20002091c01000 0x40102b4080040 0x84212229c890a0 [(1,.s 1 0xa00102b8000080 0x20008d0010e0 0x80210234c00063 [(50,.c 0 0x80000234001040 0x20000009c01002 0x840002b1c000a3)]),(0,.ds 0x7 [(29,.dc 0x16c3b47f)])]),(31,.s 1 0x2401028000c202 0x200020040806e0 0x84012080c88ca2 [(45,.c 1 0x200020800844a0 0x80200284800040 0x80202200c88ca2),(48,.s 0 0x1002004880062 0x210000808042a0 0xa001200048ce02 [(33,.c 1 0x22800046a0 0x81010000400640 0xa00120844008a2)])]),(48,.s 0 0x1000234802860 0x21002008880223 0x800122304884c3 [(24,.ds 0x31c76 [(19,.c 0 0x810000110084a0 0x2001001c002e00 0x8001000408e8a1),(0,.c 0 0x81010001008ca0 0x21000238004220 0x8001223400c483)]),(14,.ds 0x76 [(6,.ds 0x32 [(11,.dc 0x1743f)])])]),(6,.ds 0x514770c806 [(11,.dc 0x1be5bd464b4bd1d43e0dc05)]),(14,.ds 0x77 [(40,.ds 0x145 [(5,.dc 0x1e63b4e50b007),(0,.ds 0x6 [(24,.c 0 0x1080010211008c00 0x1020000038084480 0xa001222408c003)])]),(0,.ds 0x6 [(24,.c 0 0x1080200019008ca0 0x1020000230084400 0x8020222c08c0a3)])]),(0,.ds 0x6 [(24,.dc 0x6f96e4b4d53087e0f82e03405)])]),(19,.s 1 0xa021010240c680 0x2000da003a00 0x851100d84884e0 [(23,.ds 0x370bf11c07 [(30,.c 0 0x8010004000ac40 0x24210040080280 0x8421000088cd81),(31,.dc 0x3ec6717c43)]),(8,.s 0 0x1080010091408d00 0x102000015a002600 0xa5210148488860 [(0,.s 0 0x1080010051400d00 0x1021200058080240 0x85210100488c61 [(25,.ds 0xcf2747e [(32,.c 0 0x1081000001008460 0x1020200102000e00 0xa0010100088921)])])]),(24,.c 1 0xa020011a00c0a0 0x1100053001e00 0x8431000908aea1),(0,.dc 0x18359cf31783d0dc05)]),(24,.s 1 0x20010330006700 0x510004100be02 0x843102390089a2 [(25,.s 0 0x1021100061005900 0x1005010042003603 0xa421002a00c123 [(32,.s 0 0x81310020008120 0x1001002003003620 0x10a0212101009c02 [(0,.c 0 0x1080110022001d00 0x1021200001009602 0x81212103008823)]),(37,.s 0 0x1081100060009c20 0x102501004a003201 0x8401200300e521 [(45,.dc 0x6bd6e3bccd3086b17c5310805)])]),(0,.s 0 0x1081110271001800 0x10250001480096a0 0x8401233000c5a1 [(45,.s 0 0x1080300241009800 0x1020000070005500 0xa020232000c1a1 [(1,.c 1 0xa0200310004400 0x710015a0 0x803002600000a3)]),(1,.ds 0x1080d [(14,.dc 0x1825150f3bce41dc560f82e)])]),(37,.s 0 0x100510014000bca0 0x10a1010278001200 0x8401233100c5a0 [(45,.dc 0x6f96e4bd0d41ced394c21bc57)])]),(6,.s 0 0x10811100e0409580 0x1021002148005201 0x8401231240c4c1 [(11,.c 1 0xa021039a004000 0x51000d8800840 0x84312202c00981),(45,.s 1 0x2010018000c483 0x20604015c0 0x80302282c09103 [(28,.dc 0x3903d)]),(23,.ds 0x414bf [(1,.c 2 0x24100108804203 0x210100e80003c0 0x10001100a0801583)]),(1,.ds 0xf [(14,.c 0 0x1081010252000440 0x10200000b8004480 0xa0110222404003)])]),(40,.ds 0x1be6ad4541cdb1b46515407 [(14,.s 0 0x10011100f0002800 0x10a10000080084a0 0x800102f280c4a1 [(1,.c 1 0xa0000212806400 0x11000680024a0 0x800102fa8000a3),(37,.ds 0x12d [(33,.dc 0x10e3f4f4)])]),(1,.ds 0x6415c05 [(13,.c 0 0x1001110270002100 0x10810000428000a0 0xa0010338800122)]),(37,.ds 0x12f [(15,.dc 0x7d1bc64)])]),(37,.s 0 0x10813000e80091a0 0x1025000252805200 0x8420231ac0e4a0 [(11,.s 0 0x1081300242800800 0x10250001480000a1 0x842023928041a1 [(22,.ds 0x43ce733cb51dc3d0b805 [(31,.c 1 0x24200202404180 0x81300002000880 0xa0002080400920)])]),(0,.ds 0x5 [(10,.dc 0x16f36cb61d456)])]),(0,.ds 0x6 [(28,.c 1 0xa0000110004a00 0x52000100011a0 0x85300000408aa3)])]
private def c3_8 : Cert := .s 0 0x505260045801042 0x8800b0042403210 0xd87210081c000b3 [(14,.ds 0x1d42c [(57,.s 0 0x881050041400060 0x2030020c0082023 0xb80032000c84003 [(27,.ds 0x609575312d37cbc27405 [(56,.dc 0x735c76298436c771a80d)]),(45,.ds 0x5bd4c4b4f231cbc27405 [(56,.dc 0x735c75acfa3d0771a80d)])]),(27,.ds 0x598db2743b [(25,.c 0 0x881130001000060 0x10206000a002022 0x980052008084003),(13,.c 0 0x801140005806020 0x810b00088000a0 0x980072001084002),(37,.c 0 0x882070004800020 0x1011a00098000e0 0x981112001004041)]),(44,.ds 0x18b5892d1a83b [(42,.dc 0x16b558fa2f49e),(19,.ds 0x9d [(31,.dc 0xfa2f036)])]),(7,.ds 0x18b4b4fb2743b [(13,.dc 0x1845ad55535454b8761a80d)]),(19,.ds 0x9d [(31,.dc 0x1c53ecce)]),(37,.c 0 0x882070044400020 0x1012a00c1002060 0x981212003c04041)]),(27,.s 0 0x105160001880062 0x2000a200e8020a1 0xb85112006082013 [(8,.s 0 0x101042009800160 0x30a0002882023 0x9800b2008080113 [(50,.ds 0x65d4c [(43,.ds 0x15b [(49,.c 0 0x2002000080170 0x880080008000000 0x984002001880072)])])]),(49,.s 0 0x202022005801002 0x1041a00088810e0 0xb84112001080072 [(25,.c 0 0x880030001001030 0x10202200a000060 0x984112008080052)]),(12,.dc 0x620d80f)]),(32,.ds 0x105 [(57,.s 0 0x881030001801030 0x202022080882023 0xb80052100080053 [(9,.ds 0x55d2d13c3203405 [(56,.dc 0x735c76298441cfa2744b)]),(45,.ds 0x5bd524b43703405 [(56,.dc 0x735c75ad073e89d1a864)])]),(31,.ds 0x5892d3e8bc27842 [(6,.c 2 0x290102080202 0x11820820003c0 0x232080881182),(42,.c 2 0x202182000082 0x3c0002081390 0x1182080880232)]),(44,.s 0 0x880070001801050 0x100120002883202 0x9801121000800b3 [(49,.dc 0x7158b5886713c3b0b00d),(45,.c 2 0x2021020800b1 0x1003400030020c2 0x100062001881033)]),(8,.s 0 0x882070000800130 0x1012a0003802260 0x981212101000053 [(19,.dc 0x18d3089f)]),(19,.dc 0xc22f09e),(37,.c 0 0x882070000801010 0x1012a0003803240 0x9812121010000f1)]),(8,.ds 0x18a4b442 [(6,.c 0 0x8820300c0000100 0x4052a0042080240 0xc85212000c80043),(19,.ds 0x9d [(31,.dc 0x1553e82c)])]),(44,.s 0 0x122000882063 0x5022600038012a0 0xd80052001481213 [(31,.dc 0x1de6f9464b4fd2d89f0980d),(30,.ds 0xf4 [(23,.dc 0x2f89f)])]),(57,.ds 0x1cd [(5,.ds 0x3089e1882c [(37,.ds 0x12d [(49,.dc 0x62c4d)])]),(19,.ds 0x9d [(31,.dc 0x3ec4d)]),(37,.ds 0x12d [(49,.dc 0x62835)])]),(19,.ds 0x9d [(31,.c 0 0x4052200808810a0 0x1000e0006801240 0xd852500044800f0)]),(37,.ds 0x12d [(49,.c 0 0x406020001801080 0x1000a2046801260 0xd840120454000f0)])]
private def c3_9 : Cert := .ds 0x19a5b92d1f82e [(33,.s 1 0x2200002180406003 0x2100240081003860 0x380202200400073 [(10,.c 1 0x80200200404400 0x100260141000042 0x3800221c0400413),(30,.s 0 0x200060041400862 0x2000022000006031 0x280202201404813 [(56,.c 0 0x80000240002810 0x100200040004000 0x380002200404013)]),(41,.s 0 0x200020001001850 0x2000022180402003 0x280202300400053 [(14,.c 0 0x80020200002040 0x200220001400802 0x2280002281404803)])]),(41,.s 0 0x22140403803 0x2200020070081450 0x280202120488053 [(31,.c 1 0x200202100084050 0x80200000409c00 0x280022080488452),(24,.s 0 0x200220041081802 0x2000022140006401 0x280202130084013 [(15,.ds 0x7bd6d3b8e31f46f19026 [(14,.c 0 0x80200070008000 0x2200002011002000 0x28022200108c001)])]),(14,.s 0 0x8002004040ac40 0x200222040080003 0x28000203048cc03 [(61,.dc 0x7b4ea)])]),(19,.ds 0x9d [(31,.c 1 0x108200180804020 0x80040080409c00 0x380200000c88470),(22,.dc 0x16f18c5e0dc2f),(4,.c 2 0x220800010008a411 0x2100240001803c00 0x300200050880011)]),(22,.ds 0x1cf4bcff2d4651745503c07 [(56,.ds 0x1c66f47d1bc0e [(12,.c 0 0x880000a0009000 0x100200010001000 0x388202000408003)])]),(1,.ds 0x1cf7156d3fcc52f46f03407 [(12,.ds 0x3b863 [(6,.c 0 0x88000020801040 0x2200200090801000 0x288200100000003)])]),(4,.ds 0x25 [(13,.dc 0x73dc66f56f4b8e5318be1e86c)])]
private def c3_10 : Cert := .s 1 0x2084410110404410 0x2100440071801e40 0x382010081c03a11 [(27,.s 1 0x2206402200084003 0x2003c10001003c40 0x28001200808bc23 [(41,.ds 0x6fd4d1fc6c0980d [(12,.dc 0x73dbe5f92f37c9d1e8630dc05)]),(56,.ds 0x71d9d62c54 [(13,.ds 0x1464bc6c0980f [(46,.dc 0x735be5d9453709d1e8771ac0d)]),(4,.ds 0x26 [(1,.dc 0x1cd6f99e6357e37c6303405)]),(40,.ds 0x146 [(37,.dc 0x1cd6f98d4bcdf1f86317805)])]),(51,.s 1 0x2204050000006c02 0x2003000001082471 0x28a050008080833 [(12,.c 0 0x88040001801030 0x2202000008800060 0x28c010008080053),(23,.s 0 0x201050000800842 0x2003000000886411 0x28a010008084813 [(50,.c 0 0x88040008000c00 0x2202000000082450 0x28c000008880053)])]),(42,.s 1 0x2204402200084411 0x200044000800bc02 0x280842008888033 [(48,.c 0 0x81040008808820 0x2001000200806430 0x28000220808c013)]),(23,.s 0 0x5010000883803 0x2201c02000801450 0x284812008088053 [(49,.c 1 0x204002008084050 0x80010008009c00 0x282012000888452),(14,.s 0 0x8101000080ac40 0x201002008880003 0x280c1200008cc03 [(61,.dc 0x7b57a)])]),(4,.c 1 0x208400020800a400 0x2003c00001003c10 0x283c02008080013)]),(45,c3_9),(58,.ds 0x75d9a4bd0a1e80f [(5,.s 1 0x240a002280082000 0x2202050081402803 0x680812020480023 [(28,.c 0 0x88840011400800 0x402002010002020 0x688812000480023),(46,.c 0 0x80450221000800 0x400400080082020 0x680012220480023)]),(41,.s 1 0x20820202a000a800 0x2402802081082042 0x680022020480813 [(10,.c 0 0x80800221000450 0x402020080080400 0x680022220480013),(28,.c 0 0x80800011408840 0x402020010002002 0x680022000488813)]),(11,.s 1 0x220a400290000001 0x2500442011080840 0x782012080480051 [(23,.dc 0x631462f426)]),(47,.s 0 0x500840011880042 0x2200010010c02411 0x780050200488013 [(31,.c 1 0x200010280008410 0x80840000c00440 0x780810080c80012)]),(19,.c 0 0x8a000080c0a000 0x2500440011800440 0x788050001488051)]),(48,.s 0 0x81050231800070 0x201002000882621 0x280012330488813 [(56,.s 1 0x20800210040a611 0x101000000082e02 0x381012230480013 [(31,.c 1 0x208002280084210 0x81010080408400 0x380012100488e12),(14,.c 1 0x8801021040c400 0x101000030000c02 0x38101200048a003)]),(41,.s 0 0x201002011400443 0x20000002b0086410 0x280022220484a13 [(15,.c 1 0x2080000190008210 0x20010200b1084040 0x280022020486211),(32,.s 0 0x81020201000250 0x2200022090080003 0x280002300082e13 [(29,.dc 0x1ed3b84b)])]),(31,.s 0 0x201040000880062 0x8002080804230 0x28805208048cc12 [(33,.ds 0x146435073ecb71785413425 [(14,.c 0 0x1042080004060 0x81000200000420 0x280012280404802)]),(32,.c 1 0x8002180008630 0x81000000800e40 0x280052080880832)]),(61,.ds 0x7ac4f [(14,.s 0 0x81010000c08860 0x2200002001800022 0x28005222148c802 [(51,.dc 0x679473085f)]),(51,.dc 0x739bf67c9e)]),(51,.s 0 0x201050001c00862 0x81000030802630 0x288010130404813 [(19,.c 1 0x88000110804e00 0x1040011080470 0x281010000c82a31)]),(14,.c 0 0x81050001c08860 0x1000230806420 0x28001223048c803)]),(47,.ds 0x5f9451e877 [(5,.s 1 0x2204010190404003 0x2000040291083200 0x280810200483223 [(30,.c 1 0x84800200006220 0x200040041402200 0x2280810001480023)]),(41,.s 2 0x20400010008a603 0x2000800091006650 0x22000200d0085013 [(22,.ds 0x428b6 [(19,.c 0 0x80820040409040 0x2200020050083600 0x28400008048e201)]),(33,.c 0 0x80820241001050 0x2004020140007600 0x2284000380004013)]),(33,.ds 0x10a1b00d [(32,.c 0 0x80040201001250 0x2100800100003400 0x380810380000213)]),(1,.ds 0xd [(13,.dc 0x73dc55fd46398c52f4b71c86c)]),(19,.ds 0x9d [(31,.dc 0x2f89f13025)])]),(5,.s 0 0x88440041401820 0x22020020c0082023 0x28c412230480003 [(9,.s 0 0x200042041080023 0x20064100f0000020 0x28c0122b0080203 [(22,.c 0 0x88440270000200 0x2006400090080020 0x28c002200480223),(32,.s 0 0x88440211000200 0x2202410090080002 0x288012300080223 [(29,.dc 0x5ccef0b00d)])]),(14,.ds 0x75 [(40,.c 0 0x80010260002820 0x20084020d1004020 0x28a0122a1084003)]),(32,.dc 0x19d5d546439053b8e6)]),(41,.s 1 0x20860201a000a000 0x2202002081403803 0x280022220484213 [(10,.s 1 0x206002280084010 0x820000e0400440 0x280022100480413 [(24,.c 1 0x84020100000400 0x200002061000402 0x282022201084013)]),(28,.ds 0x1ce6fd4d4b8e72d82703806 [(6,.c 1 0x84020110008a00 0x2010085040 0x282022000485a03)]),(30,.dc 0x1ed6350a3ccc71784c0cc05),(6,.dc 0x6517833)]),(33,.s 1 0x2206010280406011 0x21020421c1002042 0x380012140400e13 [(12,.c 0 0x80450201001010 0x2106400180000040 0x384012300400053),(46,.dc 0x735be5d9453f45b1303703405)]),(51,.ds 0x19a [(50,.s 0 0x88040060001650 0x2202000090083401 0x38e000001882a13 [(22,.ds 0xb6 [(9,.dc 0x1ef735c765d8d3f4e412c05)])]),(19,.ds 0x9d [(31,.dc 0xfc15825)]),(1,.ds 0xd [(13,.dc 0xe62d46c)])]),(15,.ds 0x12f1e877 [(19,.ds 0x9d [(31,.dc 0x176514fc)])]),(1,.ds 0xd [(13,.dc 0x176514e62d46c)]),(19,.ds 0x9d [(31,.dc 0x1553ec35)]),(37,.ds 0x12d [(49,.dc 0x18c398b515825)])]
private def c3_11 : Cert := .s 0 0x108858000c402c00 0x1502602002085680 0x5880920f8485210 [(48,.s 1 0x108082188084002 0x108008c40a880 0x181012212488092 [(9,.s 1 0x109080202088202 0x821a6000301 0x181012104480083 [(28,.dc 0x394d32dc3f)]),(10,.s 1 0x101080102084002 0x80820a6000111 0x189012004480413 [(27,.dc 0x6690a370cf),(33,.c 0 0x81010004400500 0x101082180000002 0x180012300404413)]),(29,.c 0 0x81010020408180 0x101080106002002 0x18801210440c093),(8,.c 1 0x8809039a008010 0x101080088082802 0x181012212480113),(0,.s 1 0x8809031a004090 0x10108000c080880 0x181012212480013 [(15,.c 0 0x81010004408000 0x10100211a000000 0x18009210848c011)])]),(47,.s 0 0x1504800144005100 0x10001800da003202 0x58411019840c482 [(4,.s 0 0x1500800144001502 0x1004180088083481 0x584100352082013 [(15,.c 1 0x8408019a008010 0x5008000dc001100 0x580180042083011)]),(33,.s 0 0x150080014c001102 0x1080090040403680 0x584010308404483 [(31,.c 1 0x84090180400480 0x400880284005380 0x580110200405602),(44,.ds 0x165 [(14,.dc 0x1c76f967518df2d8530f80f)])]),(19,.ds 0x9e [(32,.c 0 0x1080810012001500 0x1100180080083600 0x180110112088281),(0,.s 0 0x1080810054408500 0x1500080052005280 0x58411000048d601 [(27,.dc 0x59cdf1d4641503e)])]),(0,.ds 0x7 [(27,.c 0 0x108010000c001400 0x1100880002005580 0x18481000800c103),(28,.c 1 0x84090110004080 0x500880004001380 0x580110010409203)])]),(32,.s 1 0x10a602100088002 0x27000a0003f00 0x180012212083e12 [(7,.ds 0x18f3fced1ac6616c4e0fc07 [(1,.ds 0x59863 [(9,.c 0 0x10885002b0000200 0x1102400110000080 0x188010300000203)])]),(43,.ds 0x15f [(10,.c 0 0x800102a0000510 0x102202100000400 0x180092300080013),(0,.c 1 0x80090330008210 0x100280000001b00 0x180212230080113)]),(0,.s 1 0x108600100009a00 0x80710232000110 0x180012212081a13 [(10,.dc 0x5b854)])]),(50,.s 1 0x1040022dc008002 0x2000098083981 0x18a482044480193 [(10,.s 0 0x880800a8400500 0x102002046000402 0x18c08224c480003 [(4,.ds 0x26 [(27,.dc 0x37cd2)])]),(29,.ds 0x3accc1b04c [(12,.dc 0x35c660f00f)]),(9,.ds 0xfb3304c [(28,.c 0 0x8a000014400100 0x100082010080280 0x18c002000488203)]),(25,.ds 0x378cc [(31,.dc 0x3fc9e)])]),(33,.ds 0x43405 [(30,.s 1 0x102602240004002 0x2710000402981 0x180092040400393 [(10,.c 0 0x80010240000410 0x102202000004500 0x180192200404113)]),(8,.s 0 0x1502402080000502 0x1000680008402e00 0x580092200402812 [(0,.dc 0x1d771dbe5792f2d85e03c05)]),(31,.ds 0x16d3ec26 [(1,.dc 0x755c556d4643c0d)]),(1,.dc 0x18a5955d5190e36cb50980d)]),(15,.s 0 0x15001020f0085300 0x1002610056002001 0x58001200e48f201 [(4,.s 0 0x108070001c008100 0x1502402012083000 0x5802820e8089010 [(0,.dc 0x17356cf43a8d533405)]),(43,.ds 0x6296d57d453ece336cd22dc64 [(29,.c 1 0x80280020008200 0x502202004005300 0x580092020407001)])]),(8,.s 0 0x15004020f8000102 0x1002480012082211 0x582012048480c13 [(45,.c 0 0x10800800f2000900 0x1100200050082402 0x188282002480813),(51,.ds 0x19f [(49,.ds 0x19d62d472dc5f1504d0940f [(19,.c 1 0x50800005a000000 0x82010012400d00 0x580010048480e10)]),(19,.ds 0x3d09e [(27,.dc 0x71dbe6789d17c5409405)])])]),(1,.ds 0xd [(4,.s 0 0x10885800f0000010 0x1002000056002481 0x58a68000e002013 [(12,.dc 0x1c7635745acdb354cd19c05)]),(29,.ds 0xea35405 [(13,.dc 0x759c56fd6d56d472dc761ac3f)]),(0,.ds 0x39005 [(30,.dc 0x19d59d5d518f21d44b0f80f)])]),(0,.ds 0x3a8e435405 [(30,.dc 0x675735b95d518f4338b514c3e)])]
private def c3_12 : Cert := .s 1 0x200a580101404800 0x24076400440800e0 0x485380213c808a0 [(27,.s 0 0x3001442001084901 0x10035000060000f0 0x20881a200c084171 [(23,.s 0 0x1001102004880850 0x2003450000800180 0x10880d20080801d0 [(50,.c 0 0x1082440004800900 0x10084820080000d0 0x208c002000880851),(14,.ds 0x1e76f95e4b4de27c750f805 [(6,.ds 0x37 [(40,.s 1 0x88090008004880 0x358000c0800c0 0x83412000880801 [(61,.dc 0x1ef)])])]),(0,.c 0 0x1081500004800840 0x10014d0008080180 0x88052000880991)]),(33,.s 1 0x2006430204004101 0x2003540001000870 0x811b000c0001f1 [(37,.ds 0x12e [(41,.dc 0x1ee5343c),(40,.c 0 0x1081510201000800 0x100148200c0000e0 0x2082012204004161)])]),(40,.c 1 0x8809000a000880 0x20035800090841c0 0x2082412006084921),(50,.ds 0x6592f [(8,.c 1 0x2086480002000800 0x200a460009000140 0x880a200a080931)])]),(31,.s 1 0x4230182004180 0x4003020060808e0 0x4884b2080480170 [(48,.s 1 0x9080382804080 0xc20840801f0 0x81012202c80870 [(41,.ds 0x14d [(22,.c 0 0x81020000400840 0x22086000080 0x80002206484900)])]),(23,.s 1 0xc4801800040d0 0x1d0084080980 0x88650000880150 [(58,.c 0 0x400140080880180 0x80490000800800 0x4880520040808d0),(37,.ds 0x12e [(46,.dc 0x5d4be17c460cc25)])]),(33,.dc 0x156429073ecd617843),(42,.dc 0x59953)]),(41,.s 0 0x1001120145000840 0x3003202040084181 0x2080022316084911 [(58,.ds 0x759675312e35c9e16836 [(22,.dc 0x348b7)]),(50,.c 1 0x84020212000800 0x20574001c0 0x2082022001480991),(22,.s 0 0x80120256000800 0x10032200400800c0 0x3081002212480141 [(14,.s 0 0x1081100050400040 0x1002220056000880 0x2080022004484801 [(33,.dc 0x7bd845392f434d22dc5e)])])]),(40,.s 1 0x208a400312804000 0x2403500044000860 0x4810102528801e1 [(43,.s 0 0x3003000041084901 0x1001082144000060 0x2082012314084161 [(58,.dc 0x75cd62f09f),(23,.c 1 0x80090100004800 0x3080044800040 0x2083012000880901)]),(37,.s 0 0x1003100244804901 0x3081410052000080 0x4820123028041e1 [(24,.c 1 0x2082410312004000 0x24035000410008a0 0x4810122560001a1)]),(24,.ds 0xc3 [(26,.dc 0xd527c3f)])]),(4,.ds 0x25 [(23,.s 0 0x1401042044800800 0x2003300000880181 0x3488582040080111 [(50,.c 0 0x108a440044000100 0x1004080040800880 0x208c402000880811),(32,.c 1 0x8a680100000090 0x3340000800880 0x2089582000880111)]),(8,.ds 0x795be4b50f3d4ce30c43 [(0,.ds 0x1e139005 [(30,.dc 0x67d925b10a3dc9d)])]),(0,.ds 0x1be594e4338c727405 [(37,.s 1 0x84680200000800 0x401740141000080 0x4800c2146000891 [(28,.ds 0xe4 [(45,.c 0 0x80040011000810 0x380010000080 0x80182104000011)])])]),(37,.ds 0x6492f [(48,.c 0 0x2001042105000800 0x1080002000080 0x2080002314000010),(45,.dc 0x1ef5b03c)])]),(8,.ds 0x1be634e430c430dc05 [(30,.s 0 0x42041c00121 0x2006600240080060 0x84282202c80841 [(51,.dc 0x678bd)]),(37,.s 0 0x1081440213800800 0x1407600100000060 0x2484002312c00161 [(43,.s 0 0x10800c0011400900 0x3007200210800000 0x485282300c00860 [(0,.dc 0x1d756cbe0dc05)])])]),(0,.ds 0x5b007 [(48,.c 0 0x810c0001c008a0 0x9002116800060 0x880823044840c1),(58,.c 0 0x88500011c00800 0x4000c02128800c0 0x488442204480061),(37,.dc 0x6492f)]),(37,.ds 0x6492f [(48,.c 0 0x1040005c00860 0x810802128000a0 0x2080002311404800),(45,.dc 0x6fd2d43ce433cbf0f42d)])]
private def c3_13 : Cert := .s 0 0x3000460011800122 0x80a2146800260 0x30884121544080c2 [(31,.ds 0x619623e89e [(33,.ds 0x791845d156539464344d0ec2f [(50,.c 0 0x80460204000300 0x44a00800000e0 0x1084002200400262),(22,.c 0 0x80460204000300 0x15a00800000e0 0x1081102200400262)]),(50,.s 0 0x884e0004c00040 0x1000022002880202 0x108c4820804880a2 [(8,.dc 0x15b108370b00d)]),(42,.ds 0x61156 [(46,.dc 0x1be55505354b627c4f0ec0d)])]),(33,.s 1 0x2007500200400002 0x2002442145000160 0x811a2144400262 [(40,.s 0 0x1001502145000160 0x3003480000000203 0x2082012344000063 [(7,.dc 0xd70f832)]),(7,.c 1 0x2086400200000200 0x2003560045000042 0x80062144400283),(0,.ds 0x6 [(48,.c 0 0x81020001400060 0xe0200000320 0x80042304400103)])]),(48,.s 0 0x1070011880140 0x2000082116800203 0x20800721040881a3 [(22,.s 0 0x2001022004000063 0xe00020803a0 0x2088042004488183 [(28,.c 0 0x890e0004000260 0x10020100801a0 0x880a2000488383)]),(51,.c 0 0x89040001800260 0x10100128801a0 0x2088010104080383)]),(49,.ds 0x1e76598a598e73489e [(32,.s 1 0x8082112808202 0x21800010803c0 0x82032012880182 [(5,.c 0 0x1088180011000300 0x1002002112000020 0x88092100080222)]),(51,.s 0 0x1002000055c00102 0x10041000520800e0 0x8c100001c80262 [(40,.c 0 0x88100011800300 0x20000568000e0 0x1088010044080262)]),(24,.c 0 0x1082030054000100 0x10000820520802a0 0x841320010880a2)]),(44,.s 1 0x2008470010088002 0x20005021510000e0 0x800721428802a2 [(22,.s 0 0x560040080061 0x3000422012000202 0x30801020104880a3 [(51,.c 0 0x1088040050400040 0x10000000520002a0 0x20881000004800a3)]),(0,.c 1 0x88400112808200 0x570051000042 0x800720428802a3)]),(50,.s 0 0x1000042045c00042 0x30884a0050000200 0x8c0a2001c082a3 [(25,.c 1 0x84020002008220 0x8440043400340 0x2088422001480123),(19,.c 1 0x208c4a0010008200 0x2000440055c00140 0x880a0001c803a1),(8,.c 1 0x208c4a0010008200 0x2000440051000160 0x880a2040c00263)]),(0,.s 1 0x880a0112008200 0x42057c00042 0x800b2001c80383 [(5,.c 0 0x1088440051400100 0x1000082156000220 0x88412104480023),(46,.dc 0x5d0ce)]),(19,.ds 0x9e [(28,.dc 0x14e3902e)])]
private def c3_14 : Cert := .s 0 0x1001500213804441 0x30024700d4002402 0x8007024680c0a3 [(43,.s 0 0x81050001c08460 0x3001082090802022 0x308201221048c403 [(30,.dc 0x7b58f4b50f3d0bf1dc0d),(26,.ds 0xd2 [(24,.dc 0x7ad8a5750e38cc71a853)])]),(51,.s 2 0xb100003c04082 0x20020500c60020c1 0x3001110091c02403 [(5,.c 1 0x208a010092006000 0x20031400c5402002 0x81110013480023),(19,.ds 0x9f [(31,.c 0 0x1081100004c00040 0x1001050002080480 0x88050080c84400)])]),(37,.ds 0x12e [(33,.c 1 0x2082400280406400 0x20031700c5002040 0x804720444004a1),(22,.ds 0xb5 [(5,.c 0 0x81500044400020 0x1003040052002020 0x3080442090404001)])]),(19,.s 0 0x10804400540084e0 0x3003500091c02000 0x81120001c8c4a1 [(25,.s 0 0x81130041408460 0x30004200c0082020 0x308245000248c400 [(0,.dc 0x17355c05)]),(40,.ds 0x146 [(5,.dc 0x6096251cf735cc2)])]),(22,.ds 0xb5 [(5,.c 0 0x1081440044000020 0x3003400292006000 0x80100212404023)])]
private def c3_15 : Cert := .s 0 0x28464120900820 0x4000014218880038 0x4228c32301580010 [(9,.s 0 0x4004014230800028 0x28424900900220 0x22cc32331500008 [(19,.s 0 0x4000814001c08020 0x28424110800028 0x4228070100488200 [(35,.c 0 0x4200070000080020 0x8c20900400228 0x20cc54100488008),(50,.c 0 0x200860001880220 0x24420010800028 0x420c040010488208)]),(42,.s 2 0x4400b10808208 0x200c42030400008 0x200806a00d00220 [(51,.c 0 0x4004004810900020 0x200044020100220 0x20c040930c00008)]),(15,.s 2 0x4006911808208 0x4000810030400008 0x4000436801d00200 [(53,.c 0 0x4200806011c00000 0x24014030800208 0x204812121508008)])]),(10,.ds 0x5aca41d854 [(23,.s 0 0x4000004100900400 0x8a06008804018 0x208852120184410 [(50,.c 0 0x4004000000900408 0x220040028180400 0x20c842020880018),(53,.dc 0x6b8bf2907615025)]),(50,.c 1 0x24060a00180400 0x200800029000408 0x4228062028580018),(35,.s 0 0x4000074020180400 0x8a06800104410 0x208872028484018 [(32,.c 0 0x8824120000408 0x200254800000400 0x4208072100080018)])]),(45,.s 2 0x28204b10804008 0x4000242001080838 0x4000026a10980030 [(15,.s 0 0x4200006011c00000 0x20204030884018 0x22004212158c010 [(35,.s 1 0x26092008c000 0x4000206800400010 0x200066020484018 [(20,.c 0 0x4000060020508000 0x200220000100008 0x420000280040c010)]),(41,.ds 0x14f [(4,.c 1 0x220100188008 0x4200202001000008 0x200026031180010)])]),(22,.ds 0xeb2dc2d [(19,.dc 0x19f53935468e52782e)]),(29,.dc 0x3acc6)]),(35,.s 0 0x4000822800104030 0x8420108508028 0x20885292840c810 [(50,.s 2 0x4004002808080038 0x8c40028400808 0x4008c22000580030 [(15,.c 1 0x4420808180008 0x4000040028008008 0x4200c22000588010)]),(38,.ds 0x134 [(41,.c 1 0x2012808c008 0x4000004808000808 0x200824820484810),(19,.ds 0x9d [(11,.c 0 0x4008004108400028 0x200054800000820 0x208450108484818)])]),(19,.ds 0x9d [(11,.c 0 0x4008020108400028 0x200070800000820 0x208450108484818)])]),(15,.s 2 0x4006119c08008 0x4020000038084018 0x20426021d84010 [(40,.s 1 0x2000411810c008 0x4000802019800008 0x200816021988000 [(46,.c 0 0x4000004108108000 0x200414020180008 0x20001212988c000)]),(42,.s 0 0x4200806010c00010 0x4404030884008 0x20484212848c010 [(20,.c 0 0x4000440020108000 0x4400018904008 0x4204802000c0c010)]),(47,.ds 0x17e [(38,.c 0 0x4000804001c08000 0x20024118804008 0x422002010048c010)])]),(50,.s 0 0x200c60021500800 0x4020422008180030 0x4204802211c80038 [(51,.c 0 0x4040001900820 0x200000038180008 0x420c000020c80030)]),(14,.ds 0x76 [(20,.ds 0xa4 [(23,.dc 0x739ab67d74518bd1d41e)])])]
private def c3_16 : Cert := .s 2 0x208203100408019 0x240a11805808 0x200006a10d04431 [(30,.s 0 0x40060a40804020 0x224041408c28 0x200006a01c8cc11 [(53,.s 1 0x20204001c04808 0x200040008428 0x200006001c88c31 [(33,.c 0 0x20004041000c20 0x200206000400428 0x220002240404011)]),(51,.s 0 0x240044001400c20 0x2000204800084431 0x2208000041484019 [(23,.c 0 0x48044040800808 0x2200204000800400 0x208200040084019)]),(61,.dc 0x7b5cf6d9363c8bc1f875)]),(53,.s 1 0x20006110c04009 0x201011109828 0x200207020d88031 [(10,.c 2 0x20202100c04009 0x201221080018 0x6220d80411),(33,.dc 0x12d438b5)]),(41,.s 1 0x200202a00084019 0x40200021401c08 0x200023101581c11 [(28,.s 1 0x240003010408018 0x200011181808 0x200222100584011 [(38,.c 0 0x5111408800 0x224010005008 0x20002010048d811)]),(61,.s 2 0x4020122008c018 0x2000202101401808 0x2000022320584010 [(38,.dc 0x4dd02)]),(38,.ds 0x4dc7f [(12,.c 0 0x25a01001010 0x200220020081008 0x200004b20488011)]),(15,.c 0 0x40023801105000 0x200220020180018 0x20000292148d011)]),(29,.dc 0x6cceb31c67),(19,.ds 0x9e [(22,.c 0 0x240205000000c28 0x2000044810085420 0x20824000048d009),(54,.c 1 0x2208200110008408 0x2040000811805c00 0x200200801885039)]),(54,.ds 0x1b2 [(32,.c 1 0x2008200b10808008 0x2040000811001c20 0x240202200800439),(51,.c 0 0x200200001101c28 0x2040000810d00420 0x248200000c04019)])]
private def c3_17 : Cert := .s 0 0x9045141909820 0x2063404010880430 0x26a001168188018 [(31,.s 0 0x45064200809820 0x8e22100c00028 0x24d816380408010 [(9,.s 2 0x4cc02300408008 0x20460080180208 0x29866100d80220 [(40,.ds 0x6b19f5fd77519072989e1301f [(37,.s 0 0x1010280808020 0x21400100900028 0x220412300108200 [(54,.c 1 0x240010200008208 0x400180100200 0x200412100900028)])])]),(10,.s 1 0x28250100184408 0x45204280800008 0x245856200d80410 [(41,.c 0 0x24180104400 0x45204200180408 0x245822300484010)]),(14,.s 0 0x200870000180820 0x41624000508028 0x24905608048c000 [(53,.s 0 0x201806080c00020 0x1214000908828 0x22081200058c800 [(33,.c 0 0x200814000500828 0x21204200100020 0x201212280404008)]),(33,.c 1 0x200e02200404008 0x670080100808 0x241876000500820),(23,.c 2 0x40650000188008 0x8e02080004808 0x9056080984000)]),(53,.s 0 0x21004000981820 0x5214080808028 0x224812080588010 [(32,.ds 0x739ab5bd2e43d053f89f0981d [(15,.c 1 0x20a00100808008 0x21006080001000 0x200a16080880018)]),(33,.dc 0x1ab659865b90e2901e)]),(20,.ds 0xa4 [(23,.dc 0x6c99e65d845f5474b4ff29864)]),(19,.s 1 0x4d604100808028 0x200e00080000818 0x245074080881030 [(22,.c 0 0x200260000081820 0x8c20080400028 0x24de04000488008)])]),(62,c3_15),(45,c3_16),(47,.s 0 0x861041181620 0x4024a58900028 0x204054a10c81611 [(32,.s 1 0x20000b10801208 0x40804011008428 0x240014a00889631 [(41,.s 1 0x2200800110008408 0x2000004a11001610 0x200824a00080219 [(54,.dc 0x735b25ed4e4710a4186715c25)]),(42,.c 1 0x2200800110008408 0x2000044a10801600 0x200804a00880239),(61,.c 2 0x2040010200088210 0x800101001208 0x2000814100880038)]),(14,.s 1 0x40004a1800c428 0x20861019180008 0x260074000588421 [(23,.ds 0x1aa2f89d1fc57 [(30,.dc 0x7b1b75f9534dcf31501e),(61,.c 0 0x40055000908000 0x200804008800008 0x220085000018c000)]),(61,.c 0 0x40825049108020 0x2200030040500008 0x24005420848c028),(30,.ds 0xf7 [(19,.dc 0x1cf6a97f54d4d3ccc72dc9d)])]),(53,.ds 0x1ae [(10,.c 0 0x200805040500408 0x24004009900400 0x204810201c80019),(15,.ds 0x38c7f [(23,.dc 0x739ab5f8f22f0a52746412c1e)])]),(54,.ds 0x1b638c67 [(61,.c 2 0x2040010208088210 0x800009c01208 0x2000830040d80038),(15,.dc 0x2d89d1f84f)]),(61,.ds 0x7bd0e [(23,.dc 0x518f62f0a62747e1904d),(15,.s 0 0x200821041401008 0x2000030048181210 0x2204014000588018 [(42,.c 1 0x200801008408008 0x2004044048001008 0x2204804000580210)])]),(15,.ds 0xa61f864 [(9,.dc 0x1ce2907d),(19,.c 1 0x200801018408018 0x4044859801008 0x204834801c80011)])]),(35,.s 0 0x40046820105e20 0xa424148100428 0x208032948405219 [(48,.s 0 0x9040128400028 0x1010800108e20 0x208012108588c19 [(41,.dc 0x73982531073b8b729075),(14,.s 0 0x201050020100c20 0x8000008508429 0x20805282040c801 [(19,.c 1 0x808084428 0x201050008000808 0x208050000488c21)])]),(50,.s 1 0x4420868000408 0x2440000109c21 0x202022068188239 [(51,.c 0 0x8040048101c28 0x4000820180620 0x20e000068480019),(22,.c 2 0x6400800408009 0x442020081e08 0x2022040589621)]),(15,.s 0 0x242070040180011 0x422840105208 0x20001290848d211 [(29,.ds 0x634ea [(38,.ds 0x134 [(41,.c 1 0x2010000d208 0x4820000008 0x202024800405211)])]),(38,.ds 0x135 [(32,.c 0 0x424800001210 0x200470000080008 0x202054900088211)])]),(19,.ds 0x9d [(22,.ds 0x6d98d5dd1b3c8b61885e1584b [(14,.dc 0x6c99e538f62d49f1dc5a1501e)])])]),(33,.s 0 0x243022040500031 0x2020460041101e20 0x204052201401e19 [(32,.s 0 0x41044201001c30 0x2222410000000428 0x241016300000019 [(41,.c 0 0x243020001001a00 0x2000022100001408 0x2200006301000e11),(9,.dc 0x6104e)]),(14,.ds 0x18d5492f49cde1d45a07805 [(48,.s 1 0x2020070200104800 0x2021003001000420 0x200073008500c28 [(0,.c 1 0x3208004428 0x21060009100808 0x220073000500c21)]),(38,.dc 0x6bd5753d464d1223dcdf30853),(40,.ds 0x146 [(27,.c 0 0x2062401000104c20 0x200002009100428 0x2222412201004001)])]),(36,.ds 0x6bd8453d3448853 [(49,.c 0 0x4031200001808 0x26008001620 0x206016208400038),(27,.ds 0x37c5a [(12,.c 0 0x4031200001008 0x2220460008001000 0x204056208000039)])]),(38,.dc 0x18b54937378c21882507805),(27,.s 0 0x200050001101c31 0x2022420008100428 0x245030208000019 [(37,.ds 0x12e [(40,.c 1 0x2262400208000008 0x2023410001101c00 0x200012008100c29)])])]),(9,.s 1 0x4d405110808028 0x20460070180208 0x265066001d80220 [(49,.s 0 0x2026001800220 0x8021150108028 0x208017161988200 [(22,.s 2 0x8007000408200 0x6000030000208 0x4026070500028 [(19,.c 1 0x20a000010408008 0x21050080208 0x206024000480220)]),(50,.c 0 0x6020020880020 0x200022011800228 0x20c003061188200)]),(61,.s 1 0x2008011100188008 0x45044060800028 0x2245016001980220 [(41,.s 1 0x2204002100088200 0x2041005001400000 0x241026060480208 [(20,.c 0 0x240022020100200 0x2004020000100008 0x2205002001408200)]),(22,.ds 0x2d89d [(20,.c 0 0x48042020100200 0x2200000000500008 0x20d002000408228)])]),(40,.s 0 0x241006021800220 0x9405150808028 0x208013141188201 [(53,.c 0 0x1015071800028 0x221006000880220 0x200012170188009)]),(0,.ds 0x5 [(24,.c 1 0x228402111000208 0x45404070008008 0x245026001188221)])]),(50,.s 1 0x202e401000088420 0x2022440079001808 0x204002078480439 [(41,.s 1 0x2204002011408400 0x2002000010181c11 0x202022069580019 [(36,.c 1 0x2004020038008408 0x2000003010081c00 0x202022028481019)]),(23,.ds 0x2f89d [(10,.c 0 0x4040060900408 0x28003008100400 0x20e003000880019),(20,.dc 0x1ce675924bcee378bf2941e)]),(20,.c 0 0x4040031101c28 0x202a400008108420 0x20c002038408019)]),(41,.s 0 0x43004041409c00 0x1021158101008 0x200027101588c11 [(29,.s 1 0x2200003100408411 0x2043000001005400 0x200022021405019 [(38,.c 0 0x200021021001010 0x24000409408 0x220200412040c411),(20,.c 0 0x201020021101008 0x2042020000508400 0x24000202040c419)]),(61,.c 2 0x200000310808c018 0x41004009401808 0x2041026040584010),(14,.c 1 0x401940cc08 0x43021058100008 0x200027041588c01)]),(40,.ds 0x145 [(27,.s 0 0x201006001881021 0x2022404008804028 0x222241300018cc01 [(54,.s 0 0x48002001805820 0x2000400008980428 0x2208412001185401 [(15,.dc 0x1ee73d764bcc72949e1f464)]),(51,.c 0 0x2001015001980c20 0x9004008805028 0x220a010000185401)]),(37,.s 0 0x1010071801808 0x2023401100908420 0x200013170108429 [(54,.c 0 0x240010060001808 0x2000402051805400 0x20001210190c029),(14,.s 0 0x1011060908c20 0x201402011800028 0x220201300110cc01 [(53,.ds 0x1ad [(0,.ds 0x7 [(24,.dc 0xc2)])])])]),(0,.ds 0x1b23a8c72746717c5706c05 [(53,.s 0 0x1014071801808 0x21005100908420 0x200011170188429 [(14,.c 2 0x20010010184009 0x1071008c08 0x1015001988c21)]),(14,.ds 0x1dc5a [(10,.ds 0x2fc54 [(48,.c 0 0x201010021080400 0x8001000100408 0x208011020984001)])])]),(14,.ds 0x77 [(54,.c 2 0x2008410010088408 0x40400031804808 0x2000010041984420)])]),(22,.s 0 0x40045070108c20 0x2222406010080401 0x201003040588029 [(12,.c 1 0x48405030008028 0x2022440010181008 0x2262006020580021),(51,.c 0 0x241044020400828 0x2009005050100420 0x20a001040584009),(14,.s 0 0x1045060108c20 0x201406010400029 0x222200300058cc01 [(54,.dc 0x6c8f4)])]),(14,.ds 0x77 [(54,.ds 0x1b24bc07 [(24,.dc 0xf4318a4)]),(37,.s 0 0x201042060800021 0x1001018908c28 0x222240300010cc01 [(24,.ds 0xc6 [(0,.c 0 0x20400021104c00 0x1400058108428 0x22100206000c021)])]),(0,.ds 0x7 [(53,.c 2 0x20000018184009 0x1079008c08 0x1005001988c21)])]),(0,.ds 0x4b4f73bcdf274560b82506c05 [(54,.dc 0x6c8f63a8de31cbf290671502c),(51,.dc 0x67cf23a8db31c671782c)]),(37,.s 0 0x41040078801808 0x2023401100909420 0x200003178108438 [(24,.c 0 0x41000160109c20 0x201002059001008 0x2222402101108430)])]
private def c3_18 : Cert := .s 0 0x1050e13800070 0x2001000180c2a4a0 0x280b0f1a428494 [(36,.s 0 0x1021000880874 0xb0002c2a684 0x10582304a84f0 [(53,.s 0 0x3010c00c84 0x2001021a802205 0x10122024824f1 [(15,.c 1 0x20001038088010 0x100201a802240 0x20012022c82215),(29,.c 0 0x10030008004e4 0x20000022802204 0x200130204004b1)]),(51,.s 0 0x2000050030c22c04 0x10080188800f4 0x20090110004a2670 [(25,.c 1 0x9009008080270 0x2000058028422e00 0x20010100024a2475),(0,.c 0 0x10400308a00e4 0x19018800e04 0x90110004a0cb1)]),(61,.s 2 0x1081202088250 0xca02a000aa0 0x102a2088800f4 [(22,.ds 0xb7 [(5,.c 0 0x2001001000400824 0x108a002000220 0x200004a220480004)]),(40,.s 0 0x2001002000880044 0x8802a8002a4 0x200001b0280888a0 [(33,.c 0 0x100b008000a20 0x20010900000000a4 0x200001a208000244)])]),(27,.s 0 0x1031000808c44 0x6820a820084 0x5b202088c31 [(13,.c 0 0x1068008808084 0xa3002802024 0x5b2080880b0),(43,.ds 0x15b [(17,.dc 0x6115d5592f4890e16816)])]),(37,.ds 0x5152f [(15,.c 0 0x1040030808044 0xb1012802204 0x1033000408011),(0,.c 0 0x1050232800064 0x10a1000820ea0 0xb3212400a15)]),(0,.ds 0x7 [(10,.c 0 0x1021000800444 0x78222880004 0xd1220480411),(17,.dc 0x23827)])]),(29,.s 0 0x62c22800254 0x20280a0100c22404 0x29082d026082b0 [(24,.s 1 0xa02000010002a4a1 0x200100a407002610 0x3a5260082b5 [(43,.ds 0x15d [(40,.s 0 0x1008105008424 0x82400002205 0x800001a524028421 [(61,.dc 0x7bd8451d2e458ea3147d0b017)])]),(51,.ds 0x6688c [(63,.c 0 0x10081010004a4 0x10022002204 0x80181240004b1)])]),(39,.ds 0x13e35807 [(35,.c 0 0x100810400a4e0 0x1030820000204 0x80b81204084b5),(40,.s 0 0x10000208280e4 0x8088100802604 0x909050602a0a1 [(61,.c 0 0x2001010400800044 0x884228002a0 0x20080181240080a4)])]),(40,.s 0 0x1000420a080e0 0x2020082504822600 0x200101290622a4a4 [(51,.ds 0x19f2ac8e14c07 [(61,.dc 0x1ed32cae)]),(0,.ds 0x5 [(35,.dc 0x61d464b51f414d61583d0b414)])]),(26,.c 0 0x1060020a080e4 0x2020022804822604 0x200908200462a4b1),(0,.c 0 0x1040120c284e0 0x290a0800a00224 0x280a2502428495)]),(21,.s 0 0x1060004a088a4 0x20200a2108c22604 0x200100271262a4f0 [(51,.s 0 0x1040014800874 0x10412a02605 0x901050a402071 [(17,.dc 0x23827),(61,.c 0 0x9040108800860 0x2001010000e000a4 0x200801050e400254),(7,.dc 0x60956418de35c5f0f83209405)]),(40,.ds 0x14539005 [(6,.ds 0x32 [(11,.ds 0x17407 [(33,.dc 0x7ad84578df1783f05405)])])]),(0,.ds 0x5 [(28,.c 0 0x10001104280c4 0x200e0010200a04 0x200621044288b1),(6,.ds 0x32 [(11,.dc 0x6b9825390637cd62f4ab1783b)])])]),(11,.s 0 0x21068105800844 0xa0000a20888a0084 0xa02005af160a0810 [(5,.s 0 0x1050407000804 0x2028080998400004 0x280d250e480821 [(33,.c 0 0x1050201000824 0x2108808c000020 0x202001a304400005),(39,.dc 0x1ed611454f9063e8cb0b017)]),(22,.s 0 0x1040216000844 0x20280a0890020005 0x90aa2824000c1 [(34,.c 0 0x1068400000844 0x20200a00800a0084 0x202804a4004a0801),(19,.ds 0x9e [(25,.dc 0x1ed6b53b32c8e)])]),(51,.s 0 0x1048403800844 0x2000010898820094 0x2008058d96000811 [(19,.ds 0x3909f [(35,.c 0 0x8040104000844 0x1008808000084 0x9010904080051),(31,.dc 0x1ff418fd358cb23c25)])]),(0,.ds 0x5 [(35,.dc 0x47c9d),(28,.c 0 0x10021110200c4 0x20078014000804 0xf21040a0891)])]),(9,.ds 0x1ab4ecfd12c05 [(61,.s 1 0x90802020882a0 0xca507000240 0x200101a5044800a4 [(23,.c 0 0x2001010000880044 0x8082004800204 0x200805a104088080),(41,.c 0 0x1020201080244 0x200002a406000004 0xa706488280)]),(37,.s 0 0x1060001c280c4 0x200b0e12800204 0x1012f164280a1 [(31,.dc 0x1573e835)]),(26,.ds 0xd2 [(24,.c 0 0x290a0011000204 0x80140280a4 0x280b02040a8221),(19,.s 0 0x80e0004c00045 0x20038890800204 0x90908904a00a1 [(15,.dc 0x6114e514b52787d05c05)])]),(19,.ds 0x67d8557d4c2748d0f42d05007 [(15,.s 0 0x1070411880040 0x80c92800205 0xf8180488005 [(53,.dc 0x1ae51c05)]),(31,.c 0 0x280c0500c00040 0x38482800204 0x290b01804a00a4)])]),(19,.s 0 0x48111c084c4 0x20280a0890822005 0x90a818048a4b1 [(25,.ds 0x531474ecfa36ccf23835 [(61,.dc 0x1ef678de32c32),(42,.dc 0x19e611573788b1a85305c05),(51,.dc 0x679823f4de32c9f23c570c805)]),(34,.s 0 0x280e0409000004 0x200001048042a480 0x290b00084a84f4 [(0,.dc 0x6ad3b36c06),(39,.ds 0x13f3e88b [(40,.c 0 0x1010401080040 0x2008080488022404 0x80980880880a4)])]),(27,.s 0 0x1028005808464 0x280a0008820094 0x202809800408a431 [(35,.c 0 0x104800400a4e0 0x90a0808000024 0x80f8008088495),(42,.c 0 0x804000c808004 0x20010000008224a4 0x90800080880b1)]),(40,.dc 0x609453583d0b805),(26,.ds 0xd2 [(24,.dc 0x1af6095d35c6b0b805)])]),(26,.s 0 0x10500118084c4 0x20280a0890822005 0x80fa08400a4b1 [(22,.s 0 0x80e0094002045 0x202000a810020424 0x90aa08040a4a1 [(33,.c 0 0x100a0044024e0 0x2021040200020020 0xea280400485)]),(33,.s 0 0x620040204a4 0x20200b0088002005 0x20010122800224f1 [(24,.dc 0x1825153e35cc223c05),(39,.c 0 0x1028200000044 0x20000b0088022484 0x2000018204022431)]),(27,.ds 0xdb [(61,.dc 0x530df),(35,.c 0 0x1002804002070 0x10580080084a0 0x80f2800008495)])]),(39,.dc 0x6094c4fcfd37c8b14c05),(37,.ds 0x12f [(15,.s 0 0x2001022101c02045 0xa0c9a800014 0x2000052d1240a011 [(53,.dc 0x6acfd)]),(0,.dc 0x1ab36c05)]),(0,.dc 0x1ab36c05)]
private def c3_19 : Cert := .s 0 0xc69009008884 0x2022420e02822005 0x214860a88a0f1 [(10,.s 1 0x8020058c08080400 0x28909009200050 0xa851202a80415 [(41,.c 0 0x121001200444 0x82ac0a000004 0x2803e02280411),(37,.c 0 0x111801200450 0x22040208000404 0x2053e02a00015)]),(51,.s 0 0x110c03800844 0x20020000088a2085 0x200a011c02282811 [(5,.c 1 0x800a009c0a000004 0x2148003200820 0x2008110008282025),(42,.c 0 0x1008041400200810 0x1000000c0a820084 0x2008101802a82015),(39,.c 1 0x8008009c080000d0 0x20001180090a2880 0x20080100028a2055),(60,.c 1 0x118082a0090 0x81000090228c0 0xa010003a80055)]),(21,.ds 0xad [(6,.ds 0x4b87d17432 [(60,.c 1 0x20802208008080 0x20130008200840 0x2832002a00885),(40,.dc 0x62d7351cbc)]),(60,.s 1 0x2000202a28081 0x9020002028b0 0x2286220a800035 [(40,.c 0 0x100011000020a880 0x1020802008020020 0x2812202a080a5)]),(40,.dc 0x18b5cd474b8bc2387d),(37,.ds 0x5492e [(15,.c 0 0x16000880a004 0x2022420000a00004 0x202204240a008011)])]),(60,.s 1 0x22018a020a2081 0x290a0030008f0 0x872208082075 [(23,.s 1 0x110080a8091 0x201480080228c0 0x22858000880815 [(37,.dc 0x1aa51d2e4988a1fc05)]),(15,.dc 0x1ad4891f1e833),(36,.c 1 0x2206900a000084 0x290a0020228e0 0x208722080a0075)]),(37,.s 0 0x1200098280e4 0x2022430202802005 0x13e0a02a0b1 [(42,.c 0 0x503000002834 0x2000440808028084 0x4360a8080b1),(11,.dc 0x1ff5152e49d1f434cd17c05)]),(40,.ds 0x147 [(49,.dc 0x62d1f2f08d),(23,.dc 0x1732f08d)])]
private def c3_20 : Cert := .ds 0x5ec9f [(42,.ds 0x558d32bc27 [(5,.c 0 0x1010040e06000004 0x1010881408200020 0x2004801a02282025),(50,.s 1 0x8004881c08028090 0x20000c000c082480 0xa000801e02882415 [(21,.ds 0x15d45d0f374cf2fcac15007 [(61,.dc 0x116428ce2f827)])])]),(21,.s 2 0x740800082084a0 0x2089060e002041 0x30602a0a4a5 [(17,.dc 0x15e23026),(4,.ds 0x27 [(13,.c 0 0x44820004808084 0x200a060a802004 0x105400060220a090)])]),(40,.ds 0x145 [(23,.c 2 0x70089008082001 0x2081800c0284c0 0x100900008aa485),(26,.ds 0xd3 [(24,.c 1 0x807008800c0084a0 0x20008800090a2080 0x20000182040aa425)])]),(4,.ds 0x27 [(41,.s 2 0x4000e06022411 0x4080900902a480 0x4002840e008095 [(19,.s 1 0x44008c0a008090 0x200080900c0a2480 0x2000020c020a2415 [(63,.c 0 0x4820005008484 0x2800a002004 0x4008009088491),(24,.dc 0x358c3)])]),(26,.ds 0xd3 [(24,.c 1 0x8074008208088090 0x200080800d022480 0xa0300800040a2415),(50,.ds 0x192 [(63,.c 0 0x80800c808084 0x4000200802404 0x4088208088091)])]),(50,.s 1 0x8020088e0a020090 0x2004881009082480 0x2004008602882415 [(15,.c 2 0x2408800808a001 0x20809c0b000010 0x80c02882015)])]),(26,.ds 0xd3 [(24,.ds 0x1aa31407 [(33,.s 2 0x7000800c0204a0 0x4808209002081 0x4020204022425 [(43,.c 0 0x104080800c000020 0x3000080001022404 0x44088209000025)]),(50,.c 0 0x30048000010a2400 0x10200a8008000484 0x20240a00040aa025)]),(50,.c 2 0x24080a080a2001 0x2080800c0284e0 0xa800088a4a5)]),(50,.s 0 0x1000801e03800004 0x10200a8408082001 0x40a0a028aa4a5 [(61,.c 0 0x2004820001080044 0xa860a800084 0x2004009602888020),(6,.c 1 0x80200a9c08080000 0x248080080084c0 0x40a0202888485)])]
private def c3_21 : Cert := .s 0 0x44060000208ca4 0x2202060a822005 0x1e480602a0a4f1 [(61,.s 0 0x580e0008800844 0x2000030602800014 0x1c09060a2080f0 [(26,.s 2 0x5c0a0208208080 0x420042008f0 0x180a2008800074 [(40,.c 1 0x40082200a080a0 0x1808000c2008c0 0x2018012008800064)]),(37,.s 2 0x540820082000e0 0xd0602200890 0x3260a800074 [(15,.c 0 0x44070000a08004 0x20100a0008800004 0x1409240a208050)])]),(60,.s 1 0x40020042280f0 0x42040202a02881 0x2a0a220e802075 [(40,.s 1 0x80822082280e0 0x62080004202880 0x6201200a020065 [(23,.dc 0x6c9aa6798d51cbd23c7f)])]),(40,.s 1 0x8050010008228c80 0x200060e8220c1 0x2a490602a0ac05 [(5,.c 1 0x8070482008200020 0x2490406202800 0x801260e002825),(37,.s 0 0x40410000208c84 0x2248060a802005 0x2012606a2a4c1 [(52,.c 0 0x1001000420ac40 0x10002008020080 0x2012202a08c05)])]),(26,.ds 0xd2 [(54,.c 0 0x4002000480ac44 0x4a2008a200a4 0x48002208028cb1),(37,.ds 0x12f [(49,.s 0 0x2020204800014 0x40a0000a08c84 0x6002208028c70 [(52,.dc 0x1a54bcdf23c7e168530bc25)]),(33,.c 0 0x304e0004000814 0x4220082204e4 0x34082208022071)])]),(37,.ds 0x12f [(49,.s 0 0x2020602800014 0x40a0000a08c84 0x400260a028c70 [(52,.c 0 0x10000000208c80 0x1200020a820004 0x2002202a084f4)]),(33,.c 0 0x704e0000000814 0x4220082204e4 0x34082208022071)])]
private def c3_22 : Cert := .s 0 0x2021606800815 0x20384a0801820044 0x5a4c860b0000d1 [(5,.s 1 0x6008e02080021 0x807200900e000800 0x807c480009080025 [(61,.s 1 0x2054002000080020 0x2000049407000800 0x80ca40e080824 [(33,.dc 0x7bd5c5553e434dc3585b)]),(42,.ds 0x1fa6899f5d15c5552f434cd [(35,.c 0 0x10184c000c000804 0x1014400800000000 0xc082008080025)]),(37,.ds 0x12e [(50,.c 0 0x1004001e03000800 0x1022480408000004 0x6402a06000025)])]),(60,.s 1 0x640c8808020080 0x808300d0008d0 0x6a04a206800055 [(41,.c 1 0x400a80e0200d0 0x42009209080880 0x42022206080055),(19,.ds 0x9e [(39,.dc 0x5793c)])]),(37,.ds 0x12d [(54,.c 0 0x404a0001800844 0x20e0a820084 0x2000482e07000051),(42,.c 0 0x10443404000810 0x2014480808020080 0x2004003e06820015),(50,.s 2 0x408280c0200d0 0x208160b800881 0x2422606800055 [(53,.c 0 0x4001201800844 0x20000008800084 0x24002606000051)])]),(50,.s 0 0x84a1009000844 0x2022468c04020004 0xe0c860e800041 [(7,.s 1 0x8004009c09800880 0x204820c0800d1 0x2e420201880815 [(61,.c 0 0x2004060001880804 0x802900c800084 0x200c001604080050)]),(4,.ds 0x27 [(42,.c 0 0x40e06800814 0x8481008820004 0x200c481e02080011),(19,.ds 0x33c9d [(23,.c 0 0x4001004820804 0x28488008800004 0x200e4800000a0011)])]),(19,.ds 0x33c9d [(23,.dc 0x6759662d73574df348bc2788e)])]),(19,.ds 0x9e [(34,.c 0 0x484e0001000844 0x20204280080a0084 0x202a0804010a0051),(25,.c 0 0x18421001000844 0x6046800a020004 0x205a048002080051)])]
private def c3_23 : Cert := .s 1 0xa040009c0802a4a0 0x20384e0001022440 0x7a4a820a8080a5 [(62,.s 1 0x4000002e000a04b0 0x14140005220cc0 0x403c1a2009280834 [(15,.s 0 0xc62c06800044 0x40204b0008080014 0x4004912c03a88010 [(52,.s 0 0x10800001280054 0x400000a00a800004 0x4010052006a88010 [(35,.c 0 0x4000050004008004 0x80a808000004 0x4010812800088050)]),(39,.ds 0x13b [(43,.c 0 0x4800005808044 0x18c08800004 0x4004090c01088010)])]),(23,.s 0 0x304c0004880044 0x4010008a20c84 0x403c492000280c10 [(39,.c 0 0x49000048a0c04 0x4000018008800084 0x401c5900000a0450),(44,.dc 0x1f66ad7d5d56255d2e2b43e),(47,.dc 0x1ab6597a575572b83f)]),(25,.s 0 0x45600010a0c24 0x28c2a008000044 0x400c9120020a0470 [(52,.c 0 0x10850003000804 0x10008008220440 0x400005200a0a0074),(21,.dc 0x2b88b)]),(46,.s 0 0x4540005200844 0x410e08020094 0x4004112e01280830 [(39,.dc 0x1625193f4790e35cc217c25)]),(40,.s 1 0x4000018e00280480 0x90a005220ce0 0x402889200c0a0064 [(52,.c 0 0x10800805000804 0x1000a0082204e0 0x4000012a090a0064)]),(39,.ds 0x5ed3c [(17,.c 1 0x14008608020010 0x40001a000c0a0800 0x40088a8601080014)]),(47,.ds 0x17b [(42,.ds 0x155 [(43,.dc 0x5782f)])])]),(44,c3_19),(47,c3_20),(21,c3_21),(40,.ds 0x1aa6314548cd331c8a16c37 [(10,.ds 0x6b18b4f12e488dc27856 [(54,.c 0 0x40000001880444 0x90e0a800004 0x48012e06080401),(23,.c 0 0x3004800444 0x3a088008800004 0x1809300c080401)]),(34,.s 0 0x42408001008884 0x204820080a0064 0x4201a4000aa0e1 [(61,.ds 0x7bc5d0c82e [(51,.c 0 0x48000401000804 0x2000018408000080 0x2008010001080064)]),(51,.c 0 0x40000408020860 0xa008401000084 0x80100090a2065)]),(23,.s 0 0x1808100c800844 0x202200a000882005 0x20180920080aa0c1 [(46,.c 0 0x41100400a844 0x40408008820084 0x4001b004888801),(54,.c 0 0x400020008a2844 0x3000090008800084 0x30080120040aa041),(60,.s 1 0x200190080a8080 0x2808800c002840 0xa0900008a00c5 [(37,.dc 0x5712f)])]),(37,.ds 0x12e [(15,.c 1 0xa060083808008000 0x103248000d002040 0xb010412803000045),(54,.dc 0x1ed6c91c428cc2386b)]),(19,.ds 0x9f [(51,.s 1 0x80020098020a00e0 0x2002018007002881 0x200801000c0a2065 [(54,.c 1 0x2048000808020004 0x2000010807022840 0x801000e0828a5)]),(24,.c 1 0x8072488003000084 0x200800e02a8a0 0x20004900090a8025)])]),(11,c3_22),(26,.ds 0xd3 [(24,.s 2 0x7c488209008000 0x2200a00c0a24a0 0x184a20010a04a4 [(0,.s 1 0x4400a20c0284a0 0x30408009080090 0x384a20040a0435 [(63,.c 0 0x428001008424 0x44a0208080084 0xc00a204088431)]),(4,.s 1 0x460082080a8090 0x200000a00d002480 0x206a4a2204082414 [(52,.c 0 0x2008201008004 0x200000200c022484 0x201200a20408a410),(63,.c 0 0x2428201008004 0x44a0008082484 0xe00a20408a410)])]),(37,.s 0 0x124e0004800054 0x640200088284a4 0x205448200000a4f1 [(35,.s 1 0x54402800000410 0x240000400a4e1 0x20628080080b5 [(43,.dc 0x1b762d5d55d1a37c360b805)]),(60,.c 1 0x6608020000a010 0x204200c0220e0 0x200a20088200b5),(33,.s 0 0x52462004000070 0x20144a0008022480 0x2004002204022475 [(53,.dc 0x1ab1a83f)])]),(4,.ds 0x19262d4d42827 [(63,.c 0 0xa46000c008004 0x4428200802484 0xc08020888a011),(19,.ds 0x9f [(51,.c 0 0x30460400000a2400 0x1000008808800484 0x200c0008048a2015)])]),(19,.s 1 0xa0344008000a2401 0x20424480040084e0 0x5e0a800808a0a5 [(23,.s 1 0x7c488008008080 0x200004800c0a24c0 0x203a4800008a2405 [(63,.c 0 0x4040004882444 0x8488008800004 0xe48000008a481)])]),(50,.c 0 0x10024480040084e0 0x30284a0808020404 0xe0a820880a0a5)]),(50,.s 1 0x80040098080284a0 0x204860b802041 0x2e4a060282a4a5 [(61,.s 2 0x40c860a008080 0x830090800f0 0x6a602880074 [(51,.c 0 0x2004040401880040 0x800840a800084 0x200c001008080034)]),(37,.s 0 0x44600010284e4 0x224a020a802005 0x6003e0282a4b1 [(60,.s 1 0x220038020200b0 0x60402038020c1 0x40a3208802035 [(15,.dc 0x1ad4787a)])]),(4,.ds 0x27 [(23,.s 1 0x8028489008020090 0x6048008082480 0xc481000882415 [(15,.c 0 0x2481000802014 0x1020048008880004 0x10044c1000088011)]),(13,.ds 0x19747916438ce27c7a0f026 [(63,.c 0 0x8460009008004 0x4428202002084 0xc08020808a010)]),(19,.ds 0x9e [(15,.c 1 0x8024009c08008010 0x204e8009080000 0x80024a1c02080015)])]),(19,.ds 0x9e [(15,.ds 0x7a [(35,.c 0 0x100244800000a040 0x10004a0808000004 0x60e8008088005),(63,.c 0 0x2460001880044 0xa800a802004 0x6408008088001)])])]),(37,.ds 0x12e [(54,.s 1 0x2000002e02022411 0x204000000902a4e0 0x404a200a0080b5 [(23,.c 0 0x1040400000800054 0x2000082008822484 0x300040200002a451)]),(15,.ds 0x1fe6311e458df1e826 [(46,.c 0 0x4000880a044 0x401803800004 0x443409008011)]),(4,.ds 0x27 [(41,.dc 0x63d4d43ccf)])]),(4,.ds 0x27 [(41,.ds 0x63d4d43c9f [(25,.c 0 0x40029009008004 0xb0000200000a2404 0x904200800a088011)]),(19,.ds 0x9f [(51,.s 1 0x800940a000091 0x20420480080a2480 0x2000000c038a2415 [(63,.c 0 0x8040009000004 0x8002802484 0xa00000a882011)])])]),(19,.ds 0x9f [(51,.dc 0x1b76793f33cbf2743d0b416)])]
private def c3_24 : Cert := .s 1 0x8004009d020286a0 0x403a488002402210 0x3c4f01204284b4 [(61,.s 1 0x5c181120208080 0xca4072002d0 0x205411a426400214 [(41,.s 0 0x41200212080c4 0x2040028002000214 0x4400b507208290 [(22,.c 1 0x4400a406208280 0x1290202000c0 0x2000023406400204)]),(23,.ds 0x34cbf [(4,.c 2 0x808b100208090 0x541c0024200080 0x5410a020800014)]),(5,.ds 0x2e [(52,.c 0 0x43124000020 0x10008003200220 0x2010013105600004)])]),(54,.s 1 0x40002c02828680 0x84800042224d0 0x84b2c22a00214 [(5,.c 0 0x1048480421400004 0x1000002d00200220 0x8492107402025),(22,.c 0 0x1040402426002440 0x1000400800628680 0x80a240642a0c5),(24,.c 1 0x84a010002a604 0x40002021002680 0x84b2407000095),(32,.ds 0x1b3408eb2286c13005 [(7,.c 0 0x1040420020800054 0x30800a00284 0x10084121000020d1),(6,.dc 0x2b037)]),(0,.s 0 0x1040410020028480 0x1000402c06200250 0x80b24060284d5 [(23,.dc 0x79d7756d2d354bc09414)])]),(23,.s 1 0x400400a100a2a601 0x12148024200650 0x4038582020802055 [(63,.s 0 0x21c0024800054 0x800a100a02604 0xc19212000a0d1 [(46,.c 0 0x10a004802254 0x450020a00004 0x405a120008291)]),(36,.s 1 0x38489000008610 0x41180200226c0 0x3e490020820095 [(42,.s 1 0x400300002a680 0x184c0020002210 0x18483000800495 [(44,.c 0 0x1008503020000210 0x100044000002a480 0x8043000808295)]),(37,.ds 0x1aa6895c4b9263ac7f1b057 [(46,.c 0 0x41100208280c4 0x401000802204 0x4413000028091)])]),(7,.ds 0x3c [(40,.s 0 0x1010500020a00044 0x2a00a004802204 0x5018412004202281 [(32,.ds 0x107 [(9,.ds 0x4b [(49,.dc 0x18e)])])]),(9,.s 1 0x1e008100200280 0x400210a0048000c1 0x4038042020a00205 [(46,.c 0 0x440124800044 0x4108000a00204 0x4004502104000081)])]),(40,.ds 0x1af67d8e5dd6357d453b433 [(37,.ds 0 [(49,.dc 0x18b59c37)])])]),(24,.s 0 0x305a0024002014 0x64281020284a4 0x3c0821210286b0 [(34,.s 0 0x400242000100a484 0x245a0020020024 0x410a4210286b0 [(51,.c 0 0x4006100020022024 0x8008001000684 0xc110421020231),(40,.ds 0x16651c3f [(5,.dc 0x7dd8b579454ed2f3a86d13805),(0,.c 0 0x510021020084 0x20488000008604 0x1a420028481)]),(0,.c 0 0x45200010280a4 0x204a8020000604 0x240824200280b1)]),(60,.s 1 0x2e0a810002a200 0x2210a005000031 0x80b2024002235 [(7,.dc 0x1ae67d4d3b86f13c3c09805),(25,.ds 0xcc [(53,.dc 0x1ad5184c)])]),(62,.s 0 0x45001010284a4 0x400840a002000214 0x403c0a21200284b0 [(26,.s 0 0x4008422001000014 0x244b0020020284 0x400c01a0240284b0 [(52,.dc 0x1a75153b2343e0b827)]),(40,.c 1 0x3800a1020206a0 0x4000118022008200 0x40004921010284a4)]),(0,.s 0 0x305a0021000014 0x42a006020604 0x3408a1260082b1 [(51,.c 0 0x41001010204a4 0x18022000204 0xc0101240204b1),(40,.c 0 0x510005028404 0x30488022000204 0x300921240284a1)]),(40,.ds 0x147 [(5,.c 0 0x510021000004 0x3a480002002204 0x3809a124000220),(32,.s 1 0x8002018122028080 0x210a003002680 0x8028492020022604 [(52,.c 0 0xa120000004 0x12000003002204 0x1001a101028680)])])]),(6,.s 1 0x8014108c20200640 0x4002009004608681 0x403e5a00204080c5 [(25,.s 1 0x3c428100208600 0xc00010b020200640 0xc03a423002000005 [(40,.ds 0x145 [(49,.c 0 0x1018103020000040 0x1010010002200604 0xa013102008004)]),(22,.ds 0xb6 [(41,.dc 0x1fe53d2e)])]),(32,.ds 0x689634f92e471063ac560f833 [(40,.ds 0x147 [(49,.c 1 0x8008002900208680 0x121800002004c0 0x8010192820000244)])]),(40,.ds 0x18b51d22 [(37,.s 0 0x4002411000208484 0x30580820000244 0x101934242084c1 [(60,.c 0 0x1000103820000240 0x1022080000200084 0x22013804008205)])]),(37,.c 1 0x344a0020200404 0x8000503c04200640 0xc0220a3c20408285)]),(26,.s 1 0x8038488800620610 0x600800420a6a1 0x3c4f00204080b5 [(62,.ds 0x7dd92 [(37,.ds 0x12f [(15,.dc 0x4707a)])]),(37,.ds 0x12f [(15,.c 1 0x344e0020200004 0x8002482804202210 0x8020072820408215),(50,.ds 0x192 [(63,.c 0 0x64600240000a4 0x4a0000202604 0x40820204020b1)])])]),(44,.ds 0x163 [(49,.ds 0x6312f [(9,.ds 0x18b5991c41cae23c3f [(51,.dc 0x63163469063acb52bc8e13c3e)]),(21,.ds 0xae [(17,.c 0 0x122120420004 0xa020002200004 0x1008012500620010),(32,.dc 0x1ff66902)])]),(62,.s 1 0x400000a1002286a0 0x118c22200610 0x4028432c020000b4 [(42,.c 0 0x5001200284a4 0x440c02200204 0x40080425024284b0),(22,.c 0 0x522422000204 0x4028420800420004 0x400800a4026086a0)]),(0,.s 1 0x8028429c02000204 0x1081220286a0 0x284301004284b5 [(42,.ds 0x19d5592d338ac [(46,.c 0 0x4411200080a4 0x500800620204 0x1035024280b1)]),(21,.ds 0xac [(25,.s 2 0x10102228605 0x28500020600610 0x28430002400035 [(37,.ds 0x1aa5d52f33cb61f815 [(5,.dc 0x2e)])]),(37,.ds 0x12d [(40,.c 0 0x10001025200200a0 0x1020400400200604 0x204121000280a5)])]),(37,.ds 0x12d [(40,.c 0 0x10005000200284a0 0x1020403d00000600 0x135020280a5)])]),(21,.ds 0xac [(25,.ds 0x6a9744b9073388a1fc5413826 [(5,.c 0 0x150022000024 0x1020400000200220 0x1008452102602004)]),(37,.ds 0x12e [(15,.dc 0x7f9164087a)])]),(37,.ds 0x12e [(15,.dc 0x1fe471164087a)])]),(0,.s 1 0x8000078820220604 0x38489000600610 0x3c4f01204080b5 [(34,.c 0 0x40700200280a0 0x284a8000600624 0x2c492400428095),(25,.s 1 0x900400a100628610 0x38468020200600 0x9038432002400015 [(5,.c 0 0x1038440020400004 0x101040b100200220 0x2c013102400025),(36,.c 0 0x1014411000028400 0x1030468022000204 0x2c072020428415)]),(37,.s 1 0x80344801002284a0 0x4c3820200210 0x40339000286b5 [(22,.ds 0xb5 [(41,.dc 0x1ff6494e2287a1503c)])])]),(21,.ds 0xac [(25,.ds 0x1f66492e408ce2287a1b854 [(5,.ds 0x1f36a9a26592f41cee3346b [(46,.c 0 0x4440020200024 0xc000410002002204 0xc004012100600020)]),(63,.c 0 0x2060120408004 0x4430002202404 0xe01210240a210)]),(37,.s 1 0x8030482400200210 0x400648010022a4a0 0x40725200286b4 [(22,.ds 0x1ad448b6 [(9,.ds 0x4c [(46,.c 0 0x8000442420000004 0x4000400000600204 0xc0040024004280a0)])])])]),(37,.ds 0x12e [(15,.dc 0x1fe64926471164087a),(50,.s 2 0x40838020226a0 0x224c0022402210 0x224230004004b4 [(34,.c 0 0x44600200204a4 0x224a0400002204 0x40060024004224b0)])])]
private def c3_25 : Cert := .s 1 0xe072008012080011 0x410811602aca0 0x600e4801010a84b5 [(34,.s 0 0x4520001028ca4 0x60224a0000082205 0x600600a4000aa4b1 [(51,.s 0 0x6042100400082801 0x40084000206a0 0x600e0000010a24a5 [(4,.dc 0x6f0ec26),(40,.dc 0x7ddb763d463088e14c05)]),(54,.dc 0x6d94723c05),(40,.c 0 0x20005100010a2c04 0x2048a400000204 0x600201a4000aa4a1)]),(41,.s 2 0x4400831202a610 0x102001082e81 0x4002a212080095 [(49,.s 1 0x4020104028680 0x9000102001080c90 0x9002022206080214 [(28,.c 0 0x2020105008804 0x4120010020084 0x6102114088210)]),(26,.c 2 0x440202000aa481 0xa005020e90 0x2a014082215)]),(33,.ds 0x4384c [(61,.dc 0x6495c5193f4bd0d358c3),(40,.ds 0x5192f [(49,.c 0 0x1000010201000404 0x1012180000000e80 0x10192304020a24)]),(37,.ds 0x12f [(50,.c 0 0x4400004022ca4 0x1020482001000204 0x50060022010204b1)])]),(9,.ds 0x4c [(28,.s 0 0x404a002011000004 0x30188010080205 0x1c1821010a80a1 [(26,.s 0 0x4002002014080025 0x24018010028284 0x401c0920010a80a1 [(54,.c 0 0x10011028084 0x40080010080224 0x480120040a80a1)]),(40,.ds 0x145 [(5,.dc 0x7fdf76998b5895e51d2d13805),(32,.ds 0x1f667d62518c727806 [(49,.dc 0x1a662d66579454bd073084e),(37,.dc 0x4b47e)])])]),(37,.ds 0x12e [(49,.c 0 0x1010102105000020 0x1012080002000204 0x60121040280a4),(40,.c 0 0x3010502105020000 0x50704800000082a0 0x60400121060280a5)]),(40,.ds 0x146 [(49,.c 0 0x9000110001080004 0x1a080002000284 0x90180901040a8220)])]),(40,.ds 0x146 [(49,.s 0 0x10101020010a0ca0 0x1012080104008000 0x20121160a84a4 [(51,.c 0 0x100115020824 0xa000012000084 0x10080101040a0420)]),(37,.c 1 0x8070490012000004 0x2000582105022c00 0x600001211602a4a5)]),(37,.ds 0x12e [(49,.dc 0x630e6)])]
private def c3_26 : Cert := .s 0 0x10705a0010080e00 0x1002400a92a00405 0x3a0a2302880245 [(61,.ds 0x7ad472f0ae [(15,.c 0 0x50120000880044 0x20000a2102800204 0x2050112100288000),(7,.ds 0x7b5b65994c2ac9f1783b0c814 [(51,.c 0 0x48100100800844 0x2000000000800204 0x20080101002800c0)])]),(62,.s 1 0x38480100280640 0x4000110000208e80 0x4010490a128880c4 [(41,.c 0 0x4000120200080804 0x22812200244 0x40000023120884c0),(37,.ds 0x12f [(15,.c 1 0x4000002900a08200 0x30580800200240 0x4030492012800004),(40,.ds 0x145 [(23,.c 0 0x4000110000800884 0x30480000a00604 0x40304921000000c0)])])]),(15,.s 0 0x50580010880044 0x30892a00204 0x124b0180288041 [(53,.dc 0x79dab4b8fa3389f),(60,.dc 0x1e656d4c4b91f),(37,.s 0 0x10522000800240 0x104b0892200004 0x2012912808205 [(54,.c 0 0x40002012800044 0x4a0910a00204 0x4b2182008041)])]),(7,.ds 0x3b [(35,.c 0 0x1058502100000840 0x1010430800000204 0xa0321000800c5),(40,.ds 0x147 [(49,.ds 0x62cae [(23,.c 0 0x8002100800044 0x12100000800a84 0x1018112100280a00)]),(23,.c 0 0x48102100800844 0x1030400000a80204 0x10184121802800c1)])]),(40,.ds 0x147 [(49,.ds 0x62966 [(23,.c 0 0xa002100800044 0x10180000a00e04 0x9018192100080840),(11,.c 0 0x1008002110000840 0x1002010a12000004 0x18192b02280044)]),(23,.ds 0x5ccff2f053 [(60,.dc 0x1e66ad5b2b84b)])])]
private def c3_27 : Cert := .ds 0x6916241ce6 [(39,.s 2 0x18b12028604 0x18588000002e50 0x184b0a12800074 [(7,.s 0 0x4000130000882885 0x2000028a90800214 0x40084183000802d1 [(52,.c 0 0x81008020c4 0x2010000890800a04 0x4010018300080a91),(60,.c 1 0x8008300080290 0x1088008028c0 0x30a80880a15)]),(31,.ds 0xfb [(11,.s 1 0x488302820000 0x580000080870 0x38282880074 [(52,.c 0 0x100820864 0x10008082800004 0x100103800a0070),(51,.c 0 0x100100820864 0x8008082800004 0x90080101800a0070),(63,.c 0 0x5a0100800844 0x28082800024 0x490380080070)]),(19,.c 0 0x120180828424 0x184a8002800244 0x90184901000a8470)]),(0,.ds 0x6 [(28,.c 0 0x18180010000854 0x8110028224 0x180b01000a8071),(35,.c 1 0x18480900080250 0x108800008e20 0x104b8000088475),(19,.ds 0x9f [(51,.c 0 0x100100820864 0x1000018002880604 0x10080101000a0471)])]),(19,.ds 0x9f [(51,.c 1 0xf008018100080610 0x108000022e60 0xf0000108128a0074)])]),(6,c3_26),(9,.s 0 0x40020001908080a5 0x2060100a108a0204 0x585a03002882a1 [(25,.s 1 0x1001022a8220 0x407a420002000200 0x2038530080280025 [(63,.c 0 0x530080280004 0x8422002000204 0xa012100288021),(37,.c 1 0x6022402180028020 0x2072520000200200 0x4010032082200225)]),(60,.s 1 0x100b80a28200 0x420028802800a1 0x281a22008802a5 [(40,.c 1 0x280821000a82a0 0x60190880200200 0x2012a80aa00a5)]),(37,.ds 0x12e [(15,.s 0 0x6040102090800005 0x304a0810a00204 0x60324a2180008001 [(40,.ds 0x1f5515063f405 [(49,.dc 0x62967)])]),(40,.s 1 0x80304821002200a0 0x4042580a00a00200 0x2000112b808202a5 [(28,.c 0 0xc042010010020004 0x30180010200204 0x80101121002200a1)])]),(40,.s 0 0x52100010a80204 0x6020490090800005 0x60101101802a82a1 [(35,.c 0 0x58500100008000 0x10490800000204 0x400a0109000880a5),(33,.c 0 0x2070500100020000 0x40124800802002a0 0x60220103800200a5),(51,.dc 0x19e62d623ec9f)])]),(21,.s 2 0x38480100228490 0x110212202c84 0x384b0212800034 [(49,.ds 0x6698b598ae2305e09c15 [(5,.c 0 0x1010110212000804 0x1012080000200020 0xa012312000024),(37,.ds 0x12f [(33,.c 0 0x1010102100020c00 0x10100b0000200084 0x2032300020414),(40,.s 0 0x110010a08804 0x9012000012800084 0x9010012100228c00 [(43,.dc 0x18a56d454b9062ac8e1f45d)])])]),(54,.s 0 0x48022000802805 0x4b0212a00014 0x801231202a4b1 [(61,.dc 0x7b52d4187e0ec2c09417),(60,.c 0 0x1040030000a00814 0xa21028220a4 0x10080123002280b1)]),(0,.ds 0x7 [(28,.s 1 0x38082010200090 0x1801002288a0 0x32110028035 [(63,.c 0 0x8100110008804 0xb0010200084 0x8032100008031)]),(37,.s 2 0x490302208011 0x582000220ca0 0x322028204b5 [(52,.c 0 0x10000000a00814 0x21028204a4 0x10012300228431),(53,.c 1 0x200021002004b0 0x110000208c80 0x12202808035)])]),(37,.s 2 0x30490212200010 0x582100222ca0 0x323128204b4 [(15,.s 1 0x2112a08000 0xe000110000202010 0xe0204b2012800014 [(52,.dc 0x7cded69d45)])])]),(4,.s 1 0x384801000a8490 0x6042100080022c81 0x6032480a92882015 [(63,.s 0 0x8520110002c00 0x2480292800484 0xa022302880015 [(15,.dc 0x6397757d4c3e8e332cbc1f814)]),(41,.c 0 0x1040122000080814 0x2000020990028484 0x50020023020aa491),(37,.ds 0x12f [(49,.c 0 0x1010100100028c00 0x1012080202800084 0x2002b10828414)])]),(37,.ds 0x12d [(49,.s 2 0x2b120284a0 0x12180812000800 0x101a2100820ca4 [(40,.s 0 0x1010110a12000800 0x1012080000800004 0x2012b128204a4 [(15,.dc 0x635474b8cb2f87d)])]),(15,.c 2 0x2048210280a001 0x60590890000004 0x10032892802005),(40,.c 0 0x1050102100020ca0 0x3030490890000004 0x6000012b928224a5)]),(19,.ds 0x9d [(31,.s 0 0x40100100828ca4 0x384a0080800004 0x90384b01000a84a0 [(25,.ds 0x69174530ff32c17 [(53,.dc 0x1e46b547)])]),(15,.c 1 0x2022400912808004 0xf062510000000000 0xd0100b0812882005),(40,.ds 0x146 [(23,.c 0 0x1078580100000800 0x1012400000820484 0x602a090100882005)])]),(40,.ds 0x146 [(23,.dc 0x18e5d145)])]
private def c3_28 : Cert := .s 0 0x1000402014082c70 0x3062408810428480 0x4a0aa0804880f5 [(52,.s 1 0x10018000628680 0x400200a084202270 0x12a14c284f4 [(61,.s 1 0x100082002880d0 0xa004a00a80 0x2010012000c80254 [(5,.dc 0x1302f)]),(0,.ds 0xcc07 [(11,.c 0 0x20148a0864 0x18a10a00084 0x10012a004a0071),(19,.c 0 0x10014c284c4 0x8810800224 0x100180004a84b1)]),(11,.ds 0x1783c [(17,.c 0 0x2014c20804 0x12008090a00004 0x40100122806a0010),(19,.c 0 0x10000014c00844 0x2018890800084 0x4010010880480830)]),(19,.c 0 0x4002010090c2a484 0x8814800224 0x100180044a84f0)]),(62,.s 0 0x284a0004c00054 0x38a10a00604 0x4028490a104080b0 [(17,.c 0 0x84a0014200a04 0x40a010c20004 0x40080ba200e80210),(11,.ds 0x12d2745a [(6,.ds 0x36 [(53,.dc 0x6bd454b90d3905f0ec32),(22,.c 0 0x40a014400884 0x40084a0810200004 0x40080aa2004800c0)])]),(19,.c 0 0x80148084e4 0x4020030810880204 0x40084b80004884b0),(37,.c 0 0x4200042084e4 0x40204a2000c00204 0x4000012a10e084b0)]),(23,.s 0 0x42408080802a04 0x2028402004020054 0x4801a004a08ed0 [(0,.s 0 0x40010000828c84 0x1020480000880254 0x10084120040a84d1 [(39,.dc 0x15d4ecd214c25),(21,.ds 0xab [(53,.dc 0xd22b825)])]),(43,.c 0 0x4200808080ac04 0x2000090004a20204 0x304001a0040a8c50),(60,.s 0 0x1002010080a82004 0x60008000820a84 0x106801a004280a50 [(15,.dc 0x1ab1fc4b)]),(19,.c 0 0x42000080808884 0x20200180008a2604 0x200a4100840aa4d0)]),(33,.s 0 0x430204002805 0x4a20802204a4 0x6201a2004204b1 [(61,.dc 0x7b9b74fd2d43cb613c3b0d42d),(9,.s 1 0x4000a204220260 0x2018080600281 0x204b20044200e5 [(63,.c 0 0x2428204000044 0x4a2080200224 0x201a2804000a1)]),(60,.c 1 0x62088280600090 0x820842228e0 0x6203a000420075),(6,.ds 0x32 [(11,.c 0 0x422004000844 0x624a8080600084 0x6201a200400041)])]),(9,.ds 0x2384b [(61,.c 0 0x2000030004080044 0x80a2000600204 0x204801a0004880a0),(21,.c 0 0x1042402014020060 0x10284a0010200204 0x280b20044280e5),(40,.ds 0x145 [(51,.dc 0x1ff6d98e51d3b47c8f0f832),(43,.c 1 0x8000090890020204 0x42088004008240 0x4201a090088025)])]),(21,.ds 0xae [(6,.ds 0x14617832 [(37,.ds 0x18b4bc7e [(54,.c 0 0x40420004008c44 0x10004b0010200084 0x3040012010408c01)])]),(40,.c 1 0xa0604020100204a0 0x200241001420ac00 0x80920002288a5),(37,.s 0 0x42000402a824 0x624a0000600094 0x3062002010428430 [(0,.c 0 0x1040400010428c80 0x10204a0010200404 0x200a20044280b5)])]),(40,.ds 0x145 [(51,.c 0 0x10400000100a0c60 0x3002018890000484 0x20080108840a2065),(43,.ds 0x5782f [(37,.c 0 0x1040002010022c40 0x3000090890000404 0x200201288402a065)])])]
private def c3_29 : Cert := .s 0 0x4042428602800204 0x20204218802280a4 0x18089682e082a1 [(28,.c 0 0x40400030100a0064 0x3a0a8010200204 0x180b20006a82e1),(60,.s 1 0x28080a02a00204 0x42089080608280 0x4200aa02ca80e4 [(41,.s 1 0x40029000288201 0x200a080620280 0x22a024a0085 [(6,.c 0 0x1000023080080044 0x40028a02200204 0x104200a2024880c1)]),(40,.ds 0x146 [(23,.s 1 0x6a089000808200 0x200820000a02c0 0x4201a0808a0085 [(21,.c 0 0x1042002000800044 0x28080000a20204 0x10080920002082c1)]),(0,.ds 0x6 [(35,.c 1 0x4000a0000882a0 0x18800000240 0x80928000800a5)])]),(0,.ds 0x6 [(35,.dc 0x6791a)])]),(37,.ds 0x12e [(33,.s 0 0x100230800200a0 0x20324a0000600204 0x60224122004200a5 [(54,.c 0 0x40420200000044 0x20004b0000620204 0x20400122804200a1),(6,.c 0 0x104310802000c0 0x324a0200000204 0x6002013280600085)]),(6,.ds 0x51c35 [(0,.c 0 0x40023402800044 0x304a0800a00204 0x304924024080c1),(22,.dc 0x6d5a76355f488fa1f44f0f436)]),(40,.ds 0x147 [(5,.c 0 0x6072400800000004 0x10483080200220 0x2020013c82000025)])]),(19,.ds 0x7dd8f4889d0d407 [(51,.s 0 0x4008001480c00005 0xa000018c02820200 0xa04a0108004a00a5 [(6,.c 1 0xe002011c80080080 0x420080828002c0 0x6048018002c80205)]),(40,.ds 0x147 [(49,.c 0 0x12080000880044 0x8000011c02800204 0x80100914000a80e0),(5,.c 0 0x6050011c80000004 0x30488402000200 0x2020490880080025)]),(22,.ds 0xb7 [(31,.c 0 0x100004800a0060 0x304a0402000204 0x604280004a80e4),(5,.dc 0x1f269d8d57c2d)])]),(40,.ds 0x147 [(5,.c 0 0x4078481000000020 0x2000018880200224 0x203a490e82000005),(6,.ds 0x35 [(0,.c 0 0x58481000800044 0x20008800a08284 0x184986022080c1)])]),(6,.ds 0x35 [(0,.c 0 0x184a1400200040 0x70008c00408280 0x484a9202e08085),(22,.c 0 0x4000421682000044 0x20384a0800200204 0x5a0886026082c0)])]
private def c3_30 : Cert := .s 0 0x4042030602802005 0x2000020010a084a4 0x3849060260a4b1 [(17,.s 0 0x42000612800805 0x5000010010420014 0x501a4b0602e00011 [(37,.ds 0x12f [(40,.c 0 0x1050002400020800 0x1010490410200004 0x4002012212820005)])]),(60,.s 1 0x80822002080f0 0x400b0000202880 0x2032000c02075 [(53,.dc 0x6a90d334b71fc6b),(25,.c 0 0x40022000000874 0x1002030002202004 0x1008012000608071)]),(6,.s 0 0x6000002010c00045 0x3a4a0012800084 0x60384b2000608c01 [(33,.s 0 0x42422000000044 0x304a0000600c84 0x4030092200400841 [(61,.dc 0x1ef6995b4bc5a)]),(34,.c 0 0x40022400000844 0x2022430000208484 0x40080924006084c1),(54,.c 0 0x40022002800844 0x20084a0010a00404 0x80920026080c1)]),(11,.s 0 0x7a4a0010800004 0x6000002010e00095 0x60384b2402400811 [(33,.c 0 0x50430200000804 0x20324a0000600080 0x6022012200400035),(5,.ds 0x2d82f [(61,.c 0 0x40002402000820 0x18080000200020 0x2018092402400004)])]),(37,.ds 0x7d5ed6ad7356d2d3986d09805 [(52,.s 0 0x4012000212802004 0x2010010000600481 0x2000012212c00035 [(15,.dc 0x7b47f)])])]
private def d3_0_ch0 : List (Nat × Nat × Cert) := [(52,0x10000400010000,c3_5),(53,0x20000800020000,c3_7),(59,0x800000000000000,c3_8)]
private def d3_0_ch1 : List (Nat × Nat × Cert) := [(57,0x200000000000000,c3_10),(56,0x100000000000000,c3_11),(11,0x800020000800,c3_12),(9,0x200008000200,c3_13),(14,0x4000100004000,c3_14),(8,0x100004000100,.s 0 0x1081410213000450 0x3402460090082402 0x480072202c80113 [(5,.s 0 0x1401042041080122 0x200b4800c0402020 0x1488492212480002 [(0,.dc 0x5cc07)]),(51,.ds 0x19d [(30,.c 0 0x80050042800050 0x2008000001c02500 0x8a010003480113),(23,.c 0 0x8b000080800110 0x3401040000802440 0x1488050000080053)]),(30,.ds 0x15f548f231407 [(15,.c 0 0x804e0001c00050 0x203004280a000 0x2080492040488111)]),(15,.s 1 0x20024a008008a000 0x2002042081c02141 0x804b2012c80111 [(48,.c 0 0x80070013800050 0x10a0080c0a000 0x2081012012488111),(58,.ds 0x1d6 [(46,.c 0 0x80440001c00110 0x400002002882040 0x480412080488051)])]),(43,.ds 0x15f [(42,.dc 0x7b58756d5243cbf2d89d1080d)])]),(4,0x10000400010,.ds 0x27 [(41,.dc 0x799825312e43ce733c9e1880e),(19,.ds 0x9d [(31,.c 0 0x1088440000009400 0x1400480082800480 0x489000002888010),(15,.c 0 0x1081000052803000 0x14014c0041008000 0x2482040013888011)]),(37,.s 0 0x100304004100b480 0x1081480252801000 0x2080042293808491 [(58,.dc 0x75854)]),(1,.c 0 0x10804c0052001480 0x3403400091802402 0x489080203800093)]),(1,0x2000080002,.ds 0xd [(5,.c 0 0x8b0002c0002020 0x3401440051001020 0x14880c0203001003),(7,.ds 0x7b43b [(13,.dc 0x1553146a)])])]
private def d3_0 : D1Cert := .o 0 0x1401040e53801040 0x30884a0450022400 0x48b4a0a828190a1 (d3_0_ch0 ++ d3_0_ch1)
private def d3_1 : D1Cert := .o 0 0x4041001a50841000 0x2028420050026404 0x22b420a80805007 [(3,0xa48029200a48,c3_17),(5,0xc02430090c024,.s 0 0x4023404140500022 0x2008004a90145024 0x22a4023004c7007 [(36,.s 0 0x29005000005024 0x2005414210082020 0x22c012200487007 [(49,.ds 0x18b [(28,.dc 0x1454b8e40bc14)])]),(54,.ds 0x6c8f4 [(40,.ds 0x145 [(37,.c 0 0x40010a40101024 0x22004000d0102020 0x200012b80007005)])]),(50,.c 0 0x4004000a50143020 0x202a4000c0500024 0x22c402a10480007),(40,.ds 0x145 [(37,.dc 0x1471d862)])]),(4,0x12000480012,.dc 0x63d2d27c27)]
private def d3_2_ch0 : List (Nat × Nat × Cert) := [(48,0x1000040000000,c3_18),(27,0x200008000000,c3_23),(29,0x800020000000,c3_24),(24,0x40001000000,c3_25)]
private def d3_2_ch1 : List (Nat × Nat × Cert) := [(32,0x4000100000000,c3_27),(26,0x100004000000,c3_28),(9,0x200,c3_29),(21,0x8000200000,c3_30),(22,0x10000400000,.ds 0xb7 [(41,.s 0 0x5040021400080801 0x3002000e92002004 0x4000020a124a8485 [(6,.c 0 0x40021602000844 0x3000022890080404 0x50020026024884c1),(37,.c 0 0x9040023000400804 0x2000020e12022404 0xd002002e92408081)]),(6,.s 0 0x1050001602000840 0x7012400490008481 0x402a0802824080c5 [(35,.c 0 0x58480000000844 0x1000002800080404 0x501a4820004884c1),(19,.ds 0x9e [(25,.c 0 0x1050401000080c40 0x3022400002400404 0x603a000080488045)]),(37,.ds 0x12e [(33,.c 1 0xe040403080000480 0x2030480000400c40 0x4032082280400885)])]),(37,.c 0 0x3050003400422c00 0x1030480e12000004 0x6002002a9242a4a5),(19,.dc 0x7b9a446ce332c9e2386e15817)]),(6,0x40,.ds 0x37 [(53,.dc 0x1e76ad2f458bc27c570d814),(41,.c 0 0x1040023000080844 0x2000020e12000404 0x5002002e820880c1),(19,.ds 0x9f [(51,.c 1 0xe042001c10080480 0x2000000012800c40 0x404a000082880885)]),(37,.s 0 0x1010000e12800044 0x3052401400008c00 0x4040003a92808c85 [(43,.ds 0x7b55b [(49,.dc 0x18e474e4)])])]),(4,0x10,.ds 0x27 [(41,.c 0 0x9040023000080814 0x2000020e12022404 0xd002002e92088091),(37,.ds 0x12d [(49,.c 0 0x1010001400028c00 0x1012080602800084 0x2002a10828414),(15,.c 0 0x505000148000a000 0x1030480c12800004 0x2040003812808015)]),(19,.ds 0x9f [(51,.dc 0x7b4ff2746f0ec25)])]),(19,0x2000080000,.ds 0x9f [(51,.dc 0x6758f0fc2f)])]
private def d3_2 : D1Cert := .o 0 0x1040201e52800804 0x30384a0450022400 0x403a6a0a828080a5 (d3_2_ch0 ++ d3_2_ch1)
private def d3_3 : D1Cert := .o 1 0xa030580818400408 0x6003e00456001400 0x12b904ae410188 [(36,0x40001000000000,.s 0 0x1001851020091980 0x3001402012001411 0x101d202a490199 [(49,.ds 0x18f [(9,.c 0 0x1010181010400008 0x1002002012000280 0x10192020490308),(37,.c 0 0x1002002008411180 0x1000011012001c08 0x10193028410d90)]),(45,.c 1 0x2000301012000408 0x302c0022081818 0x2030182030490591),(9,.s 0 0x3001c03000400001 0x1001450032090188 0x20300d2020490381 [(44,.c 1 0x20402012000208 0xc51030090088 0x2000152022490281)]),(53,.ds 0x1ad51d2e3b4cb2dc561141b [(44,.c 0 0x1020100028411c00 0x1000803012011418 0x20813008480091)])]),(9,0x200,.s 0 0x50114500e0090180 0x3031580800400008 0x1d2426490388 [(28,.c 0 0x13140014400108 0x20882011010200 0x4011912001490089),(49,.c 0 0x1012100445400100 0x9000082c42000208 0x8010112821490280),(47,.s 0 0x1010840445410180 0x7010090482010009 0xe020810881400381 [(44,.c 0 0x10009004c3000008 0x1020040c40090280 0x6000850002490089),(19,.c 1 0x8030080c02080208 0x8c0047410188 0x6030810081490381)]),(24,.c 0 0x1011110461010008 0x3030480406010300 0x6020412064080189),(0,.dc 0x1523a806)]),(24,0x40001000000,.s 0 0x5011500050081411 0x1020c82019010580 0x10b12407090199 [(61,.c 0 0x11180069001808 0x2001210040090180 0x10b9242e090198),(49,.c 0 0x1002002045011580 0x100001045a001808 0x10192423090c90),(29,.ds 0xee [(0,.c 0 0x9031100021011410 0x1000690406011408 0x8030212426000191)]),(11,.s 0 0x1001310041090180 0x100100245e000019 0x30292406090891 [(46,.c 0 0x100449010980 0xc000402440080008 0xc00001200e090191),(62,.c 0 0x102415010980 0x400021041a000008 0x4030092003090190)])]),(11,0x800,.ds 0x51d2d17c05 [(49,.c 0 0x100200244c410180 0x1000010c52000808 0x1019280a490990),(45,.s 0 0x1030180444400810 0x1000200452090188 0x6030282080490191 [(35,.c 0 0x1010100844010800 0x5010280000410018 0x4000182800480991)]),(4,.s 0 0x1031580044080110 0x10010020d8010089 0x30482c82090891 [(61,.c 0 0x10044c010980 0x11080442000008 0x2011002008090190),(62,.dc 0x7dc84)]),(19,.ds 0x9d [(31,.dc 0x186570fb)])]),(0,0x1,.ds 0x27405 [(29,.c 0 0x1001610406001408 0x1030580820000410 0x10392426410199),(4,.c 0 0x1001e00456001408 0x1020402818010580 0x10b8240e090199),(37,.dc 0x51d2d)]),(4,0x10,.s 1 0xa020e00c16000408 0x60014020d8011580 0x10b824ae090198 [(49,.c 0 0x1002002044091580 0x1010180068001008 0x10182c3a090490)]),(19,0x2000080000,.ds 0x9d [(31,.c 0 0x1001900080411508 0x1000290406011480 0x31e10404480008)])]
private def d3_4 : D1Cert := .o 0 0x1003002cd2000102 0x1031480040420410 0x6030492c12482013 [(36,0x41001040000000,.c 1 0x2000011012022402 0x2033480000422410 0x30492012480113)]
private def d3_5 : D1Cert := .plain (.dc 0x61146458e62dc6409c0e)
private def orbs_3 : List (Nat × Nat × D1Cert) := [(55,0xd80000000000000,d3_0),(57,0x200000000000000,d3_1),(2,0xc02430090c024,d3_2),(3,0xa48029200a48,d3_3),(8,0x180006000180,d3_4),(1,0x12000480012,d3_5)]
set_option maxHeartbeats 8000000 in
private lemma modes_3_ok : checkModesOk5 l4_3 cands_3 modes_3 badCols_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_3_ok : checkVmCompatOk cands_3 0x1 0x7fffe 0x1ffff80000 0x7fffe000000000 0x8000e00038000e 0x100070001c00070 0x200180006000180 0x7c03e000f8003e01 0x404210108404210 0xbb384a0e128384a0 0x808802220088802 0xd6d5105544155104 0xe1e2049881262049 compat_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_3_ok : checkCandsComplete l4_3 cands_3 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_3_ok : checkAutsOk5 l4_3 cands_3 auts_3 orbs_3 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_3_nodup : cands_3.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_3_ok : chkMode_3 0 (0xffffffffffffffff - (0xffffffffffffffff &&& foldOrbsD1 orbs_3 0)) 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_0_ch0_ok : checkD1OrbsG chkMode_3 compat_3 0 0x1401040e53801040 0x30884a0450022400 0x48b4a0a828190a1 (1 <<< 55) 0x3f3fff2fffcbfff3 d3_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_0_ch1_ok : checkD1OrbsG chkMode_3 compat_3 0 0x1401040e53801040 0x30884a0450022400 0x48b4a0a828190a1 (1 <<< 55) 0x370fff23ffc8fff3 d3_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb3_0_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 55) 0x3f3fff2fffcbfff3 d3_0 = true := by
  unfold d3_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb3_0_ch0_ok ?_
  rw [show peelOrbsC 0x3f3fff2fffcbfff3 d3_0_ch0 = 0x370fff23ffc8fff3 by decide]
  exact orb3_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb3_1_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 57) 0x606fe7fbf9fefe7f d3_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_2_ch0_ok : checkD1OrbsG chkMode_3 compat_3 0 0x1040201e52800804 0x30384a0450022400 0x403a6a0a828080a5 (1 <<< 2) 0xf07fffbfffeaaef1 d3_2_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_2_ch1_ok : checkD1OrbsG chkMode_3 compat_3 0 0x1040201e52800804 0x30384a0450022400 0x403a6a0a828080a5 (1 <<< 2) 0xf07e5bbf96eaaef1 d3_2_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb3_2_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 2) 0xf07fffbfffeaaef1 d3_2 = true := by
  unfold d3_2; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb3_2_ch0_ok ?_
  rw [show peelOrbsC 0xf07fffbfffeaaef1 d3_2_ch0 = 0xf07e5bbf96eaaef1 by decide]
  exact orb3_2_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb3_3_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 3) 0xf073fd3cff491f91 d3_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_4_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 8) 0xf073493cd24a2413 d3_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb3_5_ok : checkD1Cert chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 (1 <<< 1) 0xf073411cd0473411 d3_5 = true := by decide
private lemma orbs_3_ok : checkOrbsG5 chkMode_3 compat_3 0 0x5441001e52841000 0x30384a0450022400 0x43b4a0a828190a1 0xffffffffffffffff orbs_3 = true := by
  unfold orbs_3
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffff - (1 <<< 55)) &&& compat_3 55 = 0x3f3fff2fffcbfff3 by decide]; exact orb3_0_ok
  rw [show 0xffffffffffffffff - (0xffffffffffffffff &&& 0xd80000000000000) = 0xf27fffffffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf27fffffffffffff - (1 <<< 57)) &&& compat_3 57 = 0x606fe7fbf9fefe7f by decide]; exact orb3_1_ok
  rw [show 0xf27fffffffffffff - (0xf27fffffffffffff &&& 0x200000000000000) = 0xf07fffffffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf07fffffffffffff - (1 <<< 2)) &&& compat_3 2 = 0xf07fffbfffeaaef1 by decide]; exact orb3_2_ok
  rw [show 0xf07fffffffffffff - (0xf07fffffffffffff &&& 0xc02430090c024) = 0xf073fdbcff6f3fdb by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf073fdbcff6f3fdb - (1 <<< 3)) &&& compat_3 3 = 0xf073fd3cff491f91 by decide]; exact orb3_3_ok
  rw [show 0xf073fdbcff6f3fdb - (0xf073fdbcff6f3fdb &&& 0xa48029200a48) = 0xf073593cd64f3593 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf073593cd64f3593 - (1 <<< 8)) &&& compat_3 8 = 0xf073493cd24a2413 by decide]; exact orb3_4_ok
  rw [show 0xf073593cd64f3593 - (0xf073593cd64f3593 &&& 0x180006000180) = 0xf073413cd04f3413 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xf073413cd04f3413 - (1 <<< 1)) &&& compat_3 1 = 0xf073411cd0473411 by decide]; exact orb3_5_ok
  rw [show 0xf073413cd04f3413 - (0xf073413cd04f3413 &&& 0x12000480012) = 0xf073401cd0073401 by decide]
  rfl
private lemma solve_cls_3 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_3)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_3_ok vm_3_ok comp_3_ok auts_3_ok cands_3_nodup
    root_3_ok orbs_3_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7
private def l4_4 : List Nat := [0xf,0xf0,0x311,0x1c01,0x522]
private def cands_4 : List Nat := [0x812,0x1012,0x242,0x842,0x1042,0x282,0x882,0x1082,0xa02,0x1202,0x414,0x814,0x1014,0x224,0x824,0x1024,0x144,0x244,0x444,0x844,0x1044,0x184,0x284,0x484,0x884,0x1084,0x904,0x1104,0x604,0xa04,0x1204,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0xa20,0x1220,0x940,0x1140,0x640,0xa40,0x1240,0x980,0x1180,0x680,0xa80,0x1280]
private def compat_4 (i : Nat) : Nat := (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xfffffffefffff6b4 else 0xfffffffdffffed6c) else (if i < 3 then 0xf8ffffbffffdfcc3 else 0xfdbffefffff7fea2)) else (if i < 6 then (if i < 5 then 0xfb7ffdffffeffd61 else 0x1ffff7ffffbffc1b) else (if i < 7 then 0xb7ffdffffefffe16 else 0x6fffbffffdfffd0d))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xbdebffffdffffc92 else 0x7bd7ffffbffffc49) else (if i < 11 then 0xffffffff6f7be3ff else 0xfffffffedaf7a3fe)) else (if i < 14 then (if i < 13 then 0xfffffffdb5ef63fd else 0xffcffffb8fbd1fff) else (if i < 15 then 0xffeffff7daf717ff else 0xffdfffefb5ef0fff)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xff3fffdff3c0ffff else 0xf8ffffbf8fa0dffb) else (if i < 19 then 0xfeffff7fef60fbff else 0xfdbffeffdae0b7f7)) else (if i < 22 then (if i < 21 then 0xfb7ffdffb5e06fef else 0xe7fffbfff01effff) else (if i < 23 then 0x1ffff7ff8c1ddfdf else 0xdfffefffec1bfbff))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xb7ffdfffd817b7bf else 0x6fffbfffb40f6f7f) else (if i < 27 then 0xf7bf7fffd2d6b7ff else 0xef7effffb1ce6fff)) else (if i < 30 then (if i < 29 then 0xdefdffff8f39dbff else 0xbdebffff8ab596ff) else (if i < 31 then 0x7bd7ffff85ad4dff else 0xfffdef7c7ffffbff))))) else (if i < 48 then (if i < 40 then (if i < 36 then (if i < 34 then (if i < 33 then 0xfffb5ef47ffff7fe else 0xfff6bdec7fffeffd) else (if i < 35 then 0xffc1f7a3ffffdfff else 0xffeb5ee2ffffbfff)) else (if i < 38 then (if i < 37 then 0xffd6bde1ffff7fff else 0xff3e781ffffeffff) else (if i < 39 then 0xf8f1f41bfffdfffb else 0xfefdec1f7ffbffff))) else (if i < 44 then (if i < 42 then (if i < 41 then 0xfdbb5c16fff7fff7 else 0xfb76bc0dffefffef) else (if i < 43 then 0xe7fe03dfffdfffff else 0x1ff183bbffbfffdf)) else (if i < 46 then (if i < 45 then 0xdffd837f7f7fffff else 0xb7fb02f6feffffbf) else (if i < 47 then 0x6ff681edfdffff7f else 0xf7ba5ad6fbffffff)))) else (if i < 56 then (if i < 52 then (if i < 50 then (if i < 49 then 0xef7639cdf7ffffff else 0xdef1e73b6fffffff) else (if i < 51 then 0xbde156b2dffffeff else 0x7bd0b5a9bffffdff)) else (if i < 54 then (if i < 53 then 0xbdcbfff3dfff9eff else 0x7bc7ffebbfff5dff) else (if i < 55 then 0xf53f7edffbf6fff7 else 0xeb3efddff7eeffef))) else (if i < 60 then (if i < 58 then (if i < 57 then 0xd8fdff3feff9fffb else 0xb8abfebfdff5fef3) else (if i < 59 then 0x7857fdbfbfedfdeb else 0xa7bf5bfffadfffbf)) else (if i < 62 then (if i < 61 then 0x677ebbfff5dfff7f else 0x1efde7ffef3fffdf) else (if i < 63 then 0x15ebd7ffdebffe9f else 0xbd7b7ffbdbffd5f))))))
private def modes_4 : List (List Nat) := [[0,0,1,2,3],[0,1,2,1,3],[0,1,2,3,4]]
private def badCols_4 : List (List Nat) := [[0xffffffffffffffff,0xffff8c67fc633f27,0xfffff39bff9cdfdb,0x39f394bc9ca5e7ff,0x0,0x0,0x0],[0xfffffffffffff,0xffffffffffffffff,0xffff8c67fc633f27,0x39f394bc9ca5e7ff,0x0,0x0,0x0],[0xfffffffffffff,0xfff07fff83fffcff,0xffff8c67fc633f27,0xfffff39bff9cdfdb,0x39f394bc9ca5e7ff,0x0,0x0]]
private def auts_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,12,11],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,12,11],[0,1,3,2,4,5,7,6,8,9,10,11,12],[0,10,11,12,4,5,6,7,8,9,1,2,3],[0,10,11,12,4,5,6,7,8,9,1,3,2],[0,10,11,12,4,5,7,6,8,9,1,2,3],[0,10,11,12,4,5,7,6,8,9,1,3,2],[0,10,12,11,4,5,6,7,8,9,1,2,3],[0,10,12,11,4,5,6,7,8,9,1,3,2],[0,10,12,11,4,5,7,6,8,9,1,2,3],[0,10,12,11,4,5,7,6,8,9,1,3,2]]
private def chkMode_4 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x0 0x3ff 0x7ffffc00 0xfffff80000000 0x380001c03 0x30001c0000e000 0x7c003e0001f001c 0xf8007c0003e000e0 0x18c184200c210000 0xe73e084470422324 0x2102108090840400 0x4a54a10925084949 0x94a942124a109292 badCols_4 m U b0 b1 b2
private def c4_0 : Cert := .s 0 0x8200120108109810 0x8000001d10a50c00 0x20210981d84d402 [(45,.s 0 0x820020a20010d800 0x20200068c213000 0x800300b09ca54c00 [(41,.ds 0x14d [(18,.c 0 0x8000220084044800 0x20002040800b800 0x820200008c20d003),(1,.s 0 0x8200020000804c00 0x8002000488218800 0x20220009880a402 [(26,.dc 0x1ff7318d5a94e398d51e86b)]),(0,.c 0 0x200220010809400 0x8200000484007000 0x800202009ca14401)]),(55,.s 0 0x820020828400d000 0x200001210843400 0x8082009494844c01 [(1,.c 1 0x8080200010000c00 0x800000908084e800 0x8220849420e402),(21,.ds 0xab [(13,.dc 0x1bf5bd3d488921bc56)])]),(1,.s 2 0x200a40c216002 0x1201410b58400 0x800100b010846c02 [(31,.s 0 0x8200200088148800 0x8001001410a10800 0x20100309880e002 [(26,.dc 0x4ad153546b)])]),(4,.ds 0x22 [(15,.c 0 0x201200210848400 0x202000684210010 0x800300a094840c11),(0,.c 0 0x201201210841410 0x820000a284007000 0x800300949ca54401)]),(0,.c 0 0x201201210949400 0x820000a284007000 0x800300949ca54401)]),(47,.s 0 0x8200029201005840 0x202100608319001 0x800290801894cc01 [(31,.ds 0x7f57e3f4e62e8751b8370980e [(55,.ds 0x7fdbd2f8961e86d17c32 [(24,.dc 0x1be5fcfe394c62546b03405)]),(18,.ds 0x1cf530c42486717032 [(0,.c 0 0x200020089205010 0x8200800400043000 0x8000801088248001)]),(11,.c 0 0x8000021088108840 0x8200000400a10800 0x20080009890a012)]),(55,.s 0 0x28210821000d041 0x200000601a03002 0x8082800011a40443 [(11,.dc 0x7f1cf5992743ce52f45c0c80d),(36,.c 0 0x8200801001841400 0x202108000205002 0x8082908010046443)]),(13,.ds 0x7f5ce4e926438be2b8871ac5c [(1,.ds 0xe [(36,.ds 0x122 [(39,.dc 0x7f1262ac6d1580d)])]),(4,.s 0 0x200101201803010 0x202008208211041 0x8002908008042451 [(11,.c 0 0x8000808000040850 0x8200001200a02800 0x202901208a10010)])]),(1,.ds 0xd [(10,.dc 0x73d8d5f94c4f4c52907a1d456)]),(4,.ds 0x25 [(18,.c 0 0x8200900200045010 0x200001601201800 0x8002801409048841)])]),(48,.ds 0x61d1a [(31,.s 0 0x201000810941011 0x8200000404215800 0x880100009484e841 [(24,.c 1 0x200000081001010 0x200000c00159002 0x1000c91052013),(1,.s 1 0x880000008000a840 0x8001000810844800 0x801000494a5a042 [(20,.ds 0xa3 [(14,.c 0 0x8200000080104040 0x201000400a00000 0x8801000090804002)])])]),(13,.s 0 0x8000000900150851 0x8802008105202802 0xa03008005b50443 [(12,.c 0 0xa02108005a01010 0x8200000900053000 0x8803008905250041),(44,.ds 0x162 [(35,.ds 0x1662889209c0e [(6,.dc 0x73d8659cd52b496214560880d)])])]),(0,.s 0 0xa0210840520d010 0x8200000800011400 0x8803000c15a40411 [(20,.c 1 0x8000000800100400 0x802108405304000 0x8803000c15a00401)]),(59,.ds 0x1dd [(14,.c 0 0x8001108110844400 0x8802000500110010 0xa03000410941412)]),(6,.ds 0x37 [(23,.dc 0x6193a47d172f8a71e8670c825)])]),(33,.s 0 0x200000a10948440 0x202042608212001 0x8002008c1ca54c01 [(24,.s 0 0x202108209008011 0x280042e00112000 0x8082108c08158401 [(28,.c 1 0x280000e00110000 0x200042211000010 0x8014ac18118001)]),(55,.s 0 0x820010820400c800 0x200040a10842400 0x8082000c14840c41 [(21,.dc 0x11e2ac961bc5d15837),(59,.c 1 0xa00000210040400 0x200108a0080e000 0x88210841004ec01)]),(59,.s 0 0x820000aa00804810 0x20210060810a001 0x880210a01814cc01 [(16,.c 0 0x8200000800804c10 0x8800000610012800 0xa0210821080a401)]),(44,.s 0 0x20010220010a051 0x200000e10250400 0x800000281404ec41 [(27,.dc 0x12d3786b)]),(4,.ds 0x26 [(18,.c 0 0x202000e04240010 0x8200042200006800 0x800200040c20c851)])]),(37,.ds 0x7752b454fe308ad1c86b [(12,.s 0 0x200003011803041 0x202100484205010 0x8002102994046051 [(59,.c 0 0x8200100980004010 0x8802002500003000 0xa02101490841001)]),(20,.ds 0x31432 [(14,.c 0 0x8200101100004400 0x8802000580300040 0xa02003090900443),(0,.c 0 0x200101810900400 0xa02000485202000 0x8802003895a00401)]),(0,.ds 0x5 [(26,.c 0 0x200001810848400 0x202100484002010 0x8002102894840411),(59,.ds 0x77d1a [(23,.dc 0x1de73d8e494df2f47f)])]),(6,.ds 0xc825 [(14,.c 0 0x8000003110840440 0x8200000588200000 0x202102098a04412)])]),(42,.ds 0x156 [(27,.c 1 0x8000001d00840c00 0x8002028189004850 0x2049c98842443),(55,.ds 0x1bf488921ac32 [(0,.ds 0x11a3f407 [(10,.c 0 0x280001c00008400 0x202048005006000 0x8082008c05004401)]),(31,.c 0 0x820000108400d040 0x280040401003800 0x8080000c95844802)]),(0,.s 0 0x8200028085005010 0x200041810843400 0x8002009c94954401 [(15,.ds 0x13d2187d [(34,.dc 0x7fd5644cff398d72e89621c56)])]),(31,.ds 0xfd0c825 [(13,.c 0 0x8000001880950840 0x8000060005002810 0x200020085111052),(1,.dc 0x1fe73555530fe358c41e876)]),(13,.s 0 0x2020005101852 0x200041000803c00 0x8202001905850412 [(39,.ds 0x13a [(20,.dc 0x7f1ce4f51f410d5314be1580d)])]),(6,.ds 0x32 [(4,.dc 0x4e825)])]),(55,.ds 0x6fd2224832 [(31,.s 0 0x280001810841041 0xa00000401203002 0x8880000095204043 [(11,.dc 0x7f1dd73cfe394ab1fc6d1700d),(15,.c 0 0x8800000805a40002 0x8200000480008000 0xa80000095208043)]),(13,.c 1 0x8800000100001c40 0x8002009905a40802 0x882108005203443),(0,.c 1 0x200001810841400 0xa0010800520d000 0x882001c15a40401),(59,.c 1 0x8000001910840c00 0x820010810000c800 0xa02001c10841402)]),(59,.ds 0x1dd3f865 [(13,.ds 0x6b [(0,.c 0 0xa00021800841410 0x8200008080003000 0x8802128088110411),(16,.dc 0x1df5954f4891a2e86f15827)]),(14,.ds 0x72 [(20,.c 0 0x8200109100004400 0x8802000580100000 0xa02001090900403),(0,.c 0 0xa00021010841410 0x8200008480005000 0x8802109098054401)]),(0,.c 0 0xa00021810841410 0x8200008480011000 0x8802128098108411)]),(31,.ds 0xfd0c825 [(13,.s 0 0x200001801a41012 0x200000008103041 0x800000008db10053 [(11,.c 0 0x8200001888840800 0x8000020000310840 0x200020088102052),(41,.c 0 0x20002008d211040 0x8200000800003000 0x800000088ca50003)]),(1,.dc 0xfe),(0,.c 0 0x8200020085805010 0x200001c10251000 0x800000189c14c001)]),(0,.s 0 0x202120009109011 0x8200008404215000 0x800210981c94c401 [(13,.ds 0x2186b [(21,.c 0 0x8200100800141410 0x200021000003000 0x8002029800240401)])]),(6,.ds 0x32 [(13,.ds 0x2b46b [(16,.dc 0x5954f4fd22468ba1bc560dc25),(4,.dc 0x4e825)]),(4,.dc 0x4e825)]),(13,.ds 0x2b46b [(16,.dc 0x594c22e88719456)])]
private def c4_1 : Cert := .s 0 0x208221205141840 0x200802a00811232 0x1008821985802a12 [(44,.ds 0x5889708805 [(6,.ds 0x15836 [(11,.c 0 0x1208120000100800 0x8023200052840 0x1200801a00050252),(26,.c 0 0x208021200141440 0x1200002b00003000 0x1008101904040612)]),(10,.ds 0x57 [(1,.c 0 0x1208021001000400 0x8802900102020 0x1200900904110422)])]),(39,.ds 0x15b4f405 [(32,.s 1 0x8000100900600 0x2000088105110060 0x2008080004812632 [(12,.c 0 0x1200009001003040 0x2200080100801030 0x3008008104812210),(36,.c 1 0x2000080104110020 0x1101900650 0x2000088004812632)]),(10,.ds 0x57 [(1,.s 0 0x1200288001100440 0x2000281800112020 0x3200801804010422 [(51,.c 0 0x1208200801100400 0x8008001012060 0x3200808004002442)]),(61,.c 1 0x8a00a01000610 0x2008001205110000 0x2000a09804012651)]),(61,.ds 0x1ef [(9,.c 2 0x1000808004002a01 0x201801112040 0x1200208a00111801)])]),(43,.ds 0x15b [(10,.s 0 0x2000a1201110041 0x200802204002212 0x1000880804110613 [(32,.dc 0x799ce57d04354a4214561340d)]),(0,.s 1 0x80280111000 0x81805941210 0x22285012211 [(47,.c 0 0x200021281801210 0x200880200151000 0x1000800080142211)]),(37,.ds 0x7395c438d731cbe1ac5c [(35,.dc 0x7991d43cfe2f44d0940d)])]),(10,.ds 0x15c05 [(1,.c 2 0x2008002004012002 0x823801002460 0x2000a00904110422),(61,.c 2 0x2000802104012201 0x203800102450 0x2008021301010441)]),(0,.ds 0x5 [(61,.s 2 0x2000803004012001 0x202880142210 0x2008021281010211 [(12,.s 2 0x8802004052201 0x2000023801002010 0x2008201800051001 [(31,.s 0 0x1200200880043000 0x200002005011210 0x3000021085002211 [(47,.dc 0x17f),(51,.dc 0x19f)])])]),(31,.s 0 0x200021085811220 0x200a02800103010 0x1000a00884150231 [(51,.s 1 0x8000084010020 0x8a00801901010 0xa02884113021 [(18,.dc 0x5f96b4b91b3fcd731c9319827)])])]),(61,.ds 0x1ef [(9,.s 0 0x1200000280143040 0x2200023204011800 0x3000a21984002a00 [(24,.dc 0x488c229c95)])])]
private def c4_2 : Cert := .s 0 0x1200300a10149400 0x228081600411061 0x1028001c15054e51 [(30,.s 0 0x12002281c1000040 0x203d40850420 0x3202181c84844412 [(11,.ds 0x5d [(33,.s 0 0x20010a240800050 0x2202080200010820 0x300208ac40040840 [(45,.c 0 0x1200208040040000 0x2000202240810020 0x3202000600800810),(47,.c 0 0x1202008600040840 0x200180240010020 0x3002900440800810)]),(47,.c 2 0x2002980440010012 0x89480850060 0x2002128080000872),(1,.ds 0xf [(36,.c 0 0x10022090c0040040 0x2000282040010820 0x3202188080800822)])]),(33,.s 0 0x20030a240000051 0x202080205014020 0x100200ac45044441 [(23,.ds 0xba [(45,.dc 0x5b93f4ac05),(47,.dc 0x1e75f93d45cf52f8720d405)]),(61,.ds 0x7bcc2 [(47,.dc 0x5fc72)]),(47,.c 1 0x800201040420 0x108241004050 0x2888440050461)]),(47,.ds 0x17f [(34,.ds 0x5f4bd1c8560dc07 [(44,.c 1 0x20001000460 0x920041004010 0x800440050463)]),(0,.s 2 0x1000888040050021 0x21a1081814030 0x1202108080044011 [(10,.c 1 0x800040000420 0x20021a8041004010 0x2002981000010431)]),(36,.ds 0x122 [(39,.dc 0x1ef56d3d15827)])]),(0,.ds 0x15807 [(35,.c 0 0x1200020881840400 0x20020a2005010030 0x32021880c4000411)])]),(49,.s 0 0x200a21b01801210 0x200002200553060 0x1002a00900154a70 [(15,.s 2 0x1002002104010821 0xa02800818272 0x1000820b01c00a13 [(10,.ds 0x57 [(1,.c 0 0x1200220000408440 0x822900410020 0x1202800905000402)]),(18,.c 1 0x820b01440220 0x2220205408850 0x2802904040a33)]),(1,.s 0 0x1200201100140440 0x2202105114820 0x1202800805c04c02 [(13,.s 1 0x2200105100800 0x221900940460 0x2823005002c62 [(16,.dc 0x63d6d52d23478c321c5c1582e)]),(41,.c 2 0x2800804c10022 0x20220001054460 0x20a00900c40c42),(53,.s 1 0x20802000800c00 0x200900150860 0x22802905814422 [(22,.dc 0x63d1d410d72d0851dc5f)])]),(26,.s 2 0x22002104c42200 0x223800502470 0x220021300841660 [(0,.c 0 0x220200a00941610 0x200023204403020 0x1022021004840621)]),(0,.ds 0x15805 [(14,.c 0 0x220a20200141610 0x1202002200015020 0x1022a01000c44601),(53,.dc 0x1ae47c22)]),(10,.ds 0x10715832 [(53,.c 0 0x202020201114050 0x1200002b00400020 0x1022a00900110440)]),(53,.c 0 0x1202020201805810 0x220002200411060 0x1022a02900154840)]),(13,c4_1),(32,.s 1 0x2000080100509020 0x128105404252 0x200018101494d632 [(51,.s 2 0x8002014050460 0x200010a000c1c032 0x2000000110d40452 [(24,.c 0 0x1008108011048400 0x2008002101110030 0x3200000110141412),(12,.dc 0x4f90739c650b823)]),(53,.s 0 0x1200028011041440 0x2200182004405032 0x3020180114054412 [(23,.dc 0x4f8bd28883),(20,.c 2 0x2000182014404022 0x120000a001400460 0x3200180104104402)]),(16,.s 0 0x220012900040d020 0x200080401811212 0x3000021111c00232 [(10,.c 0 0x1200028101400440 0x2000081500418020 0x320010100000c632),(6,.dc 0x59cbe1dc32)]),(34,.ds 0x115 [(28,.c 0 0x1200100110109000 0x20002a400001060 0x100002a115004272),(37,.ds 0x12e [(20,.c 1 0x2100400620 0x501d00040 0x2000102405804622)])]),(37,.ds 0x4b523 [(18,.dc 0x31493)])]),(41,.s 0 0x2000120011c0c803 0xaa0c01050a00 0x3200a00890c40603 [(5,.s 1 0x20011840803 0x2012008501c800 0x20900894851423 [(45,.s 0 0x220010845003 0x20200404011820 0x1220000494840c03 [(15,.c 0 0x1200220080008c00 0x20404010820 0x1200000494850403)]),(34,.ds 0x116 [(28,.ds 0x16339cd621807 [(31,.c 2 0x800414010003 0x2048101c020 0x90009823)])])]),(26,.s 0 0x1200020810041440 0x2200080400c01003 0x3020100894c40603 [(45,.s 1 0x2000020010401001 0x20200400849400 0x2020020414c40603 [(31,.dc 0x1ad3f40f)]),(15,.s 1 0x20810840400 0x20000a0000408043 0x2000180894c40603 [(34,.dc 0x458e7)])]),(12,.c 1 0x380080005200 0x2000aa0811c01040 0x2020900c90c54201),(6,.ds 0x1af47832 [(44,.c 1 0x20020400000c40 0x92081040c800 0x20800c10450642),(14,.c 0 0x220020000040640 0x1200080480014000 0x3020800090c44602)]),(53,.c 1 0xa80800040c00 0x201a0081014800 0x2020b00890c50403)]),(23,.s 0 0x228001600909041 0x200a80a00011232 0x1028a09c80804213 [(11,.ds 0x5d [(37,.s 1 0x28081400000800 0x8280880108870 0x20003480908262 [(33,.c 0 0x1200200600108840 0x220082200000020 0x1020002c00800a10)]),(31,.c 0 0x1200200080108840 0x28081400010820 0x1228801c80800212)]),(26,.ds 0x5a8d7 [(35,.c 2 0x8082004800223 0x20088880108070 0x2000a280809043),(37,.ds 0x12b [(43,.c 1 0x20000284001200 0x81200109050 0x20082084900213)])]),(37,.ds 0x12b [(43,.c 0 0x200002a00901212 0x1200080280005000 0x102000308080c243)])]),(61,.s 1 0x2000002200011003 0x200a05145a10 0x2028003405014e53 [(15,.s 1 0x8000605000810 0x8a08a00048640 0x2000a02c05050e13 [(31,.ds 0x3f85c [(34,.c 0 0xa00005040a52 0x1200000481010800 0x3200802084008213)])]),(47,.s 1 0x228001600001c00 0x200008201155041 0x2028801400150c53 [(9,.ds 0x49d172944e [(31,.c 0 0x200001081045240 0x2200800400111000 0x3000800081104a01)]),(31,.c 1 0x80101810 0x2000800001005802 0x2028801480150053)]),(39,.dc 0x4fc23),(31,.dc 0x3fc5c)]),(39,.ds 0x13d [(1,.ds 0xd [(11,.c 0 0x228201400108840 0x1200088000010020 0x1028809c10400802),(47,.dc 0x1ce5f53a394c72d4a420c72)]),(4,.ds 0x22 [(15,.c 1 0x80205400820 0xa08a11408410 0x8a80c14010c71),(47,.c 0 0x200800211005410 0x1200088200401820 0x1028809410010c41)]),(47,.ds 0x5f53a308a51f4721945e [(9,.s 0 0x120000820010d840 0x200081610411001 0x1000809010404e01 [(24,.c 1 0x8201001200 0x801210009400 0x888411110601)]),(28,.c 1 0x880000109820 0x88211005800 0x28801610118061)])]),(31,.ds 0xfd [(11,.s 0 0xa80800108a52 0x28083400450820 0x1228a01c80050212 [(28,.ds 0xe6 [(9,.c 0 0x201810108840 0x1200080480010800 0x1200803890000200)])]),(1,.ds 0x1ce6715c4ad1f3f8970c80d [(47,.c 1 0x80080510060 0x2808140140c000 0x28801491150062),(53,.c 0 0x220200085140040 0x1200080800014020 0x1020002895404002),(28,.ds 0x39c83 [(34,.dc 0x79dcc394d631876)])]),(47,.c 2 0x28881410450061 0x8008140c230 0x28001481151251),(37,.ds 0x12b [(43,.c 1 0x80085101210 0x2008280010d000 0x20003095048251)])]),(1,.ds 0x5955d4acc72145f0c80d [(14,.c 0 0x28381400144440 0x1200282000110020 0x1228801410440442),(47,.c 0 0x28101401148c40 0x1200080001010820 0x1228801410440442)]),(47,.s 0 0x200900210109410 0x1200080200405820 0x1028801410054c51 [(9,.s 1 0x80400111841 0x18120140d800 0x801601550641 [(28,.c 0 0x200101201005a40 0x200880600119000 0x100090001010ca01)]),(24,.dc 0x795af67d2745ce531c83)]),(37,.ds 0x12b [(43,.s 0 0x220002200109041 0x200080205005a10 0x1020002815044e51 [(36,.c 0 0x81005104a50 0x200082000101400 0x1200000014045e11)])])]
private def c4_3 : Cert := .s 0 0x20000a25000f041 0x200800a00241282 0x80882850042ed3 [(41,.s 1 0xa0010003841 0x88080004da82 0x208209902422c3 [(30,.s 0 0x2000200c00004c0 0x800940200000 0x200880980040483 [(11,.dc 0x971740f),(14,.dc 0x730f71c836)]),(10,.c 0 0x820900004680 0x200080100200002 0x22080080020a6c3)]),(20,.s 1 0x8a000004a82 0x1080810102841 0x100a3902062c3 [(36,.ds 0x1271b84d [(10,.c 1 0x882000100680 0x89000106042 0x80a100206683),(47,.dc 0x5fd253f86f1383303c05)]),(47,.ds 0x6b97e4ed0f290731583b03405 [(11,.dc 0x6bd0d3986e17c4f0cc0e),(31,.c 0 0x220000080204200 0x200880010002082 0x208000903022c3)]),(10,.s 0 0x8a800104282 0x20080000202041 0x22100a0000066c3 [(32,.dc 0x41c32),(33,.c 0 0x80800104680 0x200080200300000 0x22000a2000026c1)]),(53,.ds 0x1ad [(33,.dc 0x43c05)])]),(36,.s 0 0x200009000045282 0x200002050203041 0x8008a050006ed3 [(32,.dc 0x12e41c32),(31,.s 2 0x8000c0204290 0x80003010242041 0x80082090007ad1 [(1,.dc 0x1be0cc0f)]),(47,.s 0 0x280081000041c50 0x200008000205282 0x80888050006e92 [(0,.s 0 0x200808040005280 0x280080000201410 0x80881050040611 [(13,.dc 0x1cf6f55c49c921b4560f826)])])]),(32,.s 1 0x2008014000b000 0x8108a0100414c0 0xa100215020a612 [(14,.c 0 0x28100a0100414c0 0x220000140201200 0xa1082150004612)]),(48,.s 0 0x200080800005892 0x200880c020b800 0x2210080d004a4c2 [(9,.dc 0x1cf4e91e2587a1b45613805),(0,.dc 0x15805)]),(53,.ds 0x6b8e7 [(31,.c 1 0x200080080201800 0x882810005892 0x2208020902400c3)]),(31,.s 1 0x82050003841 0x88080004da82 0x8028d02422d3 [(55,.c 1 0x880800041a82 0x20008008020d800 0x2008008d02422c3)])]
private def c4_4 : Cert := .ds 0x13f15407 [(32,.s 0 0x201409040109440 0x440305292 0x281401110006692 [(51,.c 0 0x20800800000d440 0x2280000100301020 0x20880001101024f2),(53,.s 0 0x2010080100054c0 0x2280000000101030 0x20a1000110300450 [(1,.c 1 0x81000100100460 0x20408100304000 0x20a1008010200462),(46,.dc 0x7b9be5d1062ac67154370bc26)]),(5,.dc 0x39c721bc2d),(61,.ds 0x1ed [(13,.dc 0x1ef6fd072b46b1343a0940d)])]),(28,.s 1 0x200e00a10000012 0x20040820010cae0 0x28a09c10204ab3 [(48,.dc 0x6a5865ad1d1902503406),(12,.ds 0x64 [(46,.c 0 0x200c00800005220 0x280000410201010 0xa0808810000271)])]),(5,.s 0 0x228401e00004c10 0x200e00240109020 0x28a09440309c03 [(48,.c 0 0x201200000109c20 0x200000c00205012 0x21008840006c33),(13,.c 1 0x8c00000001c20 0x208601a00300810 0x200809200203423),(55,.ds 0x6f53a475132ac550b406 [(1,.ds 0x1e80f [(30,.dc 0x73dbe5f5775b5273d0560b80d)])])]),(47,.ds 0x17e [(14,.s 1 0x200c00240101000 0x2284096000044c0 0x28801440301652 [(0,.c 1 0x800040101690 0x200408240105000 0x228c01600200691)]),(55,.s 1 0x22080024000b000 0x208409200001cc0 0x28c0144020ac03 [(9,.c 0 0x200c01200001600 0x20000860020b040 0x208080800000ae41)]),(61,.ds 0x1ee [(9,.dc 0x172488a613437),(7,.dc 0x2983a)])]),(55,.ds 0x1bd5c837 [(36,.ds 0x7b5ce5b1263d0751583a0c80f [(9,.dc 0x7bdcc5b93a49c721b45f0d405)]),(51,.c 1 0x208000000001c00 0x20020080000f0c0 0x820800020ac43),(61,.ds 0x1ed [(10,.c 1 0x200400a00000680 0x22060824000e040 0x20200c402026c3)])]),(61,.ds 0x1ee [(9,.s 0 0x220140920000c801 0x200600600003440 0x2001201800201e41 [(20,.c 0 0x200600a00100640 0x200408600206000 0x2001009800006e01)]),(7,.ds 0xa61c83a [(45,.c 0 0x209009200005c80 0x220200640203000 0x202920104010ac01)])])]
private def c4_5 : Cert := .ds 0x1af479132aca22486f [(43,c4_3),(49,.ds 0x6397f [(9,.s 0 0x28200020010d041 0x201421200201c00 0x83e21900140e41 [(37,.ds 0x16a4acad2487e1ac32 [(14,.ds 0x28876 [(0,.dc 0x635725b8af294961c85613805)])]),(13,.ds 0x5a8ad2486b [(47,.c 0 0xc21000041e00 0x200000200203800 0x282800200340641)])]),(35,.ds 0x12f468550dc07 [(55,.c 0 0x280400a00040ca0 0x202400200201002 0xa200004000bc63),(5,.c 0 0x201420a00141c00 0x202002200201032 0x2342004020ac13)]),(55,.ds 0x1bd5bd22 [(46,.ds 0x18d5d07a1c866178560d42e [(1,.dc 0x1be1fc750c80d),(18,.c 0 0x200c00100045020 0x282000000201800 0xa280014004a861)]),(10,.c 1 0x200001200000460 0x220a0034000e080 0x22a0114020a463),(5,.dc 0x750b406)]),(37,.s 0 0x200602200141c60 0x22040034020a001 0x2200214000fcb3 [(36,.c 1 0x202140101c20 0x2011401460d0 0x2002000207cb3)]),(10,.ds 0x1741542d [(0,.c 0 0x2014212000044b0 0x220e00240202000 0x23a2104010a421)]),(5,.ds 0x2d [(46,.c 1 0x800000141820 0x2400000205812 0x2280014034a033),(0,.c 0 0x220a20240007010 0x201001200241020 0x23a0104014a021)])]),(44,.s 0 0x28112220000dc20 0x200800e00201292 0xa9823800040ef3 [(30,.ds 0xf525c22 [(32,.c 0 0x81023140040460 0x200100540200000 0x2811220000044f2),(36,.c 1 0x8020400004a0 0x80101040044850 0x80902000204cb3)]),(20,.ds 0xa2 [(32,.ds 0x1071d86e1542f [(1,.c 0 0x28101500104440 0x1002110102020 0x229003410202442),(28,.c 1 0x28001500300000 0x1102110104040 0x290034102002e0)]),(13,.c 0 0x900800100ea0 0x200002200202802 0x209801a002006e3),(14,.ds 0x76 [(10,.dc 0x61d2f454571383e0bc0e),(28,.ds 0xe7 [(9,.dc 0x6144e)])]),(28,.ds 0xe7 [(9,.dc 0x6144e)])]),(13,.s 0 0x9121000001851 0x802800043ea0 0x209821a002406e3 [(32,.s 0 0x2001001000410a0 0x209023000003440 0x90211002406f2 [(55,.c 0 0x80010000406e0 0x88000100202000 0x2801001000436a2)]),(55,.c 0 0x8801800040ee0 0x208000200201802 0x280900a000436a3)]),(32,.ds 0x107 [(1,.c 0 0x8112211000c440 0x28001500040020 0x2a9023410240442),(28,.c 0 0x28112201000d040 0x228001400201020 0xa90235102002d0)]),(28,.ds 0xe7 [(9,.dc 0x1bd615665352d488e51d84e)])]),(39,c4_4),(28,.s 0 0x20000220010d2c2 0x209421600201801 0x9e23910004a93 [(53,.s 0 0x220400380205080 0x280022200101061 0xa0a20990300053 [(48,.s 0 0x220200900101811 0x2000000802050a0 0x210001900048e1 [(1,.dc 0x61d1d3f8ae17c320ac0d)]),(11,.dc 0x1745a92f2aca217c3d0c82f)]),(55,.ds 0x1bd [(5,.c 0 0x28000038000d020 0x200a00e10201002 0x88e01990000823),(47,.ds 0x17e1c835 [(31,.ds 0x6f97d3f83d0d80d [(9,.c 2 0x801410200241 0x20040048020c000 0x200001090009841)])]),(31,.ds 0xfe [(1,.dc 0x1cf6f99c5d1221700d)])]),(5,.s 0 0x209421200005811 0x200000780309020 0x9e21990108823 [(37,.ds 0x4b51a [(45,.dc 0x16a28877)])]),(31,.ds 0x3f80d [(37,.ds 0x16a4b426 [(35,.dc 0x675754ad1f39cae1743f03c05)])])]),(5,.ds 0x6f92e4682e [(47,.ds 0x5fcfe [(1,.s 1 0x88020080100820 0x28c2104004a800 0xa08004c030a022 [(10,.s 1 0x80000040100420 0x28421440304000 0xa8801400202422 [(15,.dc 0x1745307b)]),(14,.dc 0x67d7d52d2745cf42bca425473)]),(4,.dc 0x5f8ff2587215822),(10,.dc 0x1ad5d14e2b4a71e8721ac56)]),(4,.ds 0x9517822 [(10,.dc 0x15407)]),(10,.ds 0x15407 [(1,.s 0 0x201621140104400 0x2020214010a020 0x221401c0020a402 [(51,.dc 0x735bf6791f29c7a1ac2f),(55,.c 0 0x280401800008420 0x220600540200000 0xa0200940006422)])]),(1,.s 1 0x202001c010a000 0x81623140144820 0xa1022c8020e822 [(51,.dc 0x6716b418a3)])]),(37,.ds 0x12e [(35,.ds 0x46837 [(4,.dc 0x1ed679764b49615822),(10,.c 1 0x8400a00000680 0x208400200308002 0x2200028402026c3),(61,.ds 0x1ed [(51,.c 0 0x208000880240880 0x800200010b840 0x2200000080309043),(46,.c 1 0x840301202 0x204000c014b040 0x202000288020aa43)])]),(10,.s 0 0x20060034010a011 0x200402600204282 0x2800314000e6c3 [(61,.ds 0x1ee [(30,.c 0 0x2001400044d0 0x200601740200000 0x2200403200000443),(13,.ds 0x6f [(9,.c 0 0x200601200000640 0x200402200202000 0x2000200100300601)])])]),(4,.ds 0x7b89517822 [(6,.c 0 0x2200402200005810 0x208401600240040 0x20280035c004b840)]),(61,.ds 0x1ed [(51,.ds 0x19f414971e86e [(31,.dc 0x1cf6712d3f8921fc671700d)]),(46,.ds 0x174 [(12,.dc 0x6b9774b5063f8ae1dc6b)])])]),(47,.ds 0x17e [(10,.s 1 0x200400200006092 0x208421200308041 0x28821000206693 [(30,.c 1 0x200421200000440 0x200c00240004090 0x821440200443),(34,.c 0 0x200c002001086d0 0x280420600204000 0x2080820000004693)]),(14,.c 1 0x800040101292 0x2004202c0305000 0x2288016802402d3),(55,.ds 0x1ed6f57248837 [(51,.c 0 0x2080000800488c0 0x2008800000201802 0x228080008000b003)]),(61,.ds 0x1ed [(51,.c 1 0x8000080200810 0x20088000001498c0 0x200080008030b013),(46,.ds 0x174 [(12,.dc 0x7bdad5fd72454fe1b435)])])]),(10,.ds 0x15407 [(55,.ds 0x6f5745b522 [(51,.c 0 0x882008000044c0 0x208000000202002 0x2280200100208443),(61,.ds 0x1ee [(7,.dc 0x1261c83a),(9,.dc 0x1ed5b9051e87715805)])]),(61,.ds 0x1ee [(9,.c 0 0x200201800008640 0x201420600206000 0x2001620b00106601),(7,.c 0 0x209021a00004480 0x28220640202000 0x222120114010a401)])]),(55,.ds 0x7b5bd [(36,.dc 0x1cf5b122414fe3d0af1ac0f),(51,.ds 0x1ce6711a41477 [(6,.dc 0x11d1985c),(12,.dc 0x1983f)]),(46,.dc 0x17241437)]),(61,.ds 0x1ed [(51,.ds 0x73d9c414fe2947d1b8671700f [(35,.ds 0x11a [(6,.dc 0x7e0d825)])]),(46,.ds 0x174 [(12,.dc 0x7bdad5c91f455063f8771b435)])])]
private def c4_6 : Cert := .ds 0x13e468ba20c22 [(34,.s 0 0x280420388800030 0x200408604014282 0x8802081cc10d2e2 [(48,.ds 0x6185e [(0,.dc 0xff0bc06),(32,.c 0 0x20100814090c000 0x800000540111060 0xa010004048012d2),(31,.ds 0xff [(1,.c 0 0x8002000c4108040 0x1000440014820 0xa01000084804822)])]),(47,.ds 0x5f436 [(0,.dc 0xff0bc06),(11,.c 0 0x2004082c81080c0 0x280420600010820 0x808200c8908a32)]),(37,.ds 0x12f [(11,.dc 0xf62987e17c4d0d82f0940d),(0,.c 0 0xa00400284005290 0x200202248109020 0x8002004cc908211),(26,.c 0 0x2002003c0109240 0x2004022040010a0 0x4005c4800292)]),(11,.ds 0x5f [(1,.c 0 0x80620408110800 0x8000280c0008860 0xa800084c8918042)]),(0,.dc 0xff0bc06)]),(45,.ds 0x5bd2b [(55,.ds 0x1bd6bd8d4886f [(51,.c 0 0x820808400c8a0 0x208000000003802 0x2800080848050a3),(31,.ds 0xfe [(1,.c 0 0x802000c000c020 0x20201044002800 0x2a0001084800822)])]),(53,.ds 0x1ad6394a [(48,.c 1 0x80840058a0 0x201200000901810 0x2030080848140a3),(31,.dc 0x1cf5b0a4)]),(13,.ds 0x21c6b [(31,.ds 0x3f82e [(1,.c 0 0x8220088100820 0x209023000802800 0x20100108c910022)]),(49,.s 0 0x200221200801212 0x2000022040038a0 0x220000c110ab3 [(48,.c 0 0x200200004101ab0 0x202000000013002 0x3000004810aa3)]),(5,.c 1 0xc011820 0x9221200901810 0x902b20c812023)]),(31,.dc 0x1cf5b0f429026),(49,.ds 0x18e [(9,.c 0 0x221004905a00 0x201202200111000 0x20300020c00ca01)])]),(47,.s 0 0x2000082c810d0c0 0x2084a1200011821 0x8c210c8908a53 [(53,.ds 0x1be6b58e [(1,.dc 0x1cd6bd7f5d14a2185c),(4,.dc 0x4f822)]),(55,.ds 0x6f86e [(15,.c 0 0x8c082008002c2 0x208480280008020 0x282800080808a03),(30,.ds 0x639744fd223dcba1d85e0f437 [(31,.c 1 0x80480080004820 0xc81000800882 0x808000c00040e3)]),(49,.c 0 0x200801200801242 0x2004002000070a0 0x82c00000806a83)]),(13,.ds 0x63d725293e488df29c871b83e [(51,.c 0 0x2000080881110e0 0x200800000803012 0x8800088910873),(11,.dc 0x639744fcde2e8a62186d13c3d)]),(49,.c 0 0x200c21200801212 0x2020002000158a0 0x280004890cad3)]),(53,.s 0 0x281022a00805090 0xa02088280011060 0x8a302a180800841 [(20,.ds 0x775743f4d72887717c3f0d406 [(32,.c 0 0x201400100900080 0x82000a100100060 0xa23088004804042),(1,.c 0 0x820480880100840 0x201482000800820 0xa23008084804042)]),(27,.ds 0x5d0df [(1,.s 1 0x202408088000040 0x200422800800820 0x20aa088004862 [(32,.c 0 0x24a0108004000 0x82000a100000060 0xa22088008800042)]),(59,.c 1 0x2004003800000a0 0x20042aa00804810 0x20aa1880048a1)]),(26,.s 1 0x281422200000001 0x200408a808000f0 0x830aa0840000e3 [(32,.s 0 0x220020100801010 0x281082000001060 0xa300a1040000c2 [(46,.dc 0x5d12b41cd62fc650c827)]),(12,.c 0 0x220408884000090 0x202480000001060 0xa302a084801041)]),(1,.s 0 0x220400980800000 0x2814a2000014820 0x8a302a180004802 [(6,.c 1 0x20480180010800 0x814a2800800840 0xa302a180014042)]),(46,.c 0 0xa02408080005040 0x280002800811030 0x8a2008980800851)]),(55,.s 1 0x2000003800012a0 0xa00009a4080b040 0x8084881c400eae0 [(1,.dc 0x725be6718d5d15c4f4ff1780d),(0,.s 1 0xa004082c000a000 0x200401a048042a0 0x80a0880c400e2a1 [(12,.c 1 0x84880840042a0 0x80a481800801000 0x8820080840072a1)]),(49,.dc 0x18f5d0f61f86e19c4d0f42d)]),(37,.s 0 0x200001a04805292 0x208482200001821 0x84800cc10cad3 [(32,.ds 0x18f5d10537ca71fc6d19c37 [(51,.c 0 0x200000108909020 0xa08002000003040 0x80800010c10c0f2),(43,.s 0 0x3140902040 0x80144104292 0x20000200c00f2d2 [(59,.dc 0x1df1d83e)]),(59,.ds 0x1df [(27,.dc 0xdd1ac2d)])]),(13,.ds 0x1ac2d [(49,.s 0 0x200401a08901060 0x200402204002a80 0x80200000c101af2 [(0,.c 0 0xa00001a04801210 0x2004022000030a0 0x80240000c102291)]),(59,.ds 0x1de [(7,.dc 0x1df7395c43cfe17005)])]),(49,.dc 0x1df63d7419c5e03c05),(59,.ds 0x1dd [(27,.s 0 0x808481200800800 0x482800004ab2 0xa08001a88004292 [(0,.c 0 0x200401a80804290 0xa08402200000020 0x808080088004291)])])]),(49,.ds 0x18e [(9,.s 0 0x20200020811d041 0x201421200003800 0x3421908910a41 [(26,.c 0 0x200000b00909240 0x202000204003000 0x3421904800201),(59,.s 1 0x202000008109001 0x201421a00807000 0x342030810ea01 [(16,.ds 0x85 [(11,.c 0 0x201421200808800 0x802420000002800 0xa03000a00810200)])])]),(6,.ds 0x37 [(13,.ds 0x2186b [(32,.c 0 0x20108901050 0x201401100002000 0x20340100c111042)]),(32,.c 0 0x21148909040 0x201400100010000 0x20340004c10d052)]),(13,.ds 0x861ac2f [(59,.ds 0x77887 [(7,.c 0 0x802020800001880 0x201021200802800 0xa03001308911001)])]),(59,.c 0 0x802420800005892 0x201421200810820 0xa03001348909003)]),(6,.ds 0x37 [(32,.s 0 0x200008148109040 0x80144114212 0x20902100c80d212 [(46,.c 0 0x200400108910000 0x20040804000b040 0x814c11d252),(13,.s 0 0xa8004101252 0x80108113000 0x20100110c810212 [(51,.dc 0x7399f410de35c660940d)])]),(13,.ds 0x21c6b [(43,.s 0 0xa8800001a52 0x8008c013800 0x201001a8c810212 [(20,.dc 0x4fca2)])])]),(13,.ds 0x6e [(9,.c 1 0x800088084001a00 0x14a1a00803800 0x80142838c112201),(26,.s 0 0x209421a00900011 0x200480200003002 0x90a90848010a3 [(32,.ds 0x15d4e90729c640e82f0940d [(46,.dc 0x1724f426)])]),(59,.ds 0x1de [(7,.c 1 0x800088080003800 0x90a1a00801880 0x809029388912001)])]),(59,.ds 0x1de [(7,.c 1 0x8000880c0009800 0x90a1a00805880 0x8090293c8918001),(14,.ds 0x75 [(36,.dc 0x488fd09407),(0,.dc 0x3f807)])])]
private def c4_7 : Cert := .s 2 0x18a0015404830 0x802889085500e0 0x28022090f115810 [(33,.ds 0x6390d [(25,.s 0 0x2202080a06004810 0x280002210010061 0x28a2a82014044c51 [(39,.c 1 0x2200080204004820 0x200a08a12000410 0x2080a80814014c71)]),(61,.s 0 0x200008a05004890 0x2280002208110001 0x28a020800d144c41 [(47,.c 0 0x2208082000404c0 0x200000201004810 0x20a0800009114c11)]),(37,.c 0 0xa00200a100444d0 0x220002205400820 0x82228001d140c41),(10,.c 0 0xa20a00a00000490 0x202088205404020 0x8a2a0800d114441),(0,.c 0 0xa20008a05004090 0x200a80210440020 0x8a2a0801d150001)]),(46,.s 1 0x280000088111060 0x2200c00910441010 0x208280899d514870 [(10,.s 2 0x2802804400430 0x208000a109514021 0x2280c00908110411 [(6,.c 0 0x220c0a000000440 0x280400908510000 0x20a280290c114412),(1,.c 0 0xa20c00000000400 0x2280002908510020 0x28a280890d114402)]),(0,.ds 0x3f406 [(37,.c 0 0xa20000885005010 0x2202002008501020 0x282240009d140001),(5,.ds 0x6382d [(24,.c 0 0x220408081041000 0x200800810001030 0xa2808899110011)])]),(37,.s 0 0x200400804145800 0x2202002010401032 0x2822400095004852 [(27,.s 1 0x2200402010400002 0x202400001044850 0x2002002199404832 [(35,.dc 0x46c35)]),(32,.c 1 0x200402000001060 0x2200400110540000 0x2002002115405072)]),(1,.c 1 0x280400188010020 0x202408005144840 0x208280899d414822)]),(37,.s 0 0x2200202812141003 0x2020800064058b0 0x28220020950048d3 [(10,.s 0 0x2202080804004092 0x20000210a500021 0x282228010e100443 [(24,.c 0 0x220002800000480 0x202080001000032 0x2022002109100413)]),(32,.s 0 0x20000010a1410c0 0x2202082000405032 0x282208010f104012 [(28,.c 1 0x20000010a101020 0x200080007005050 0x8211c1040b2)]),(27,.s 0 0x8202008010448d0 0x2002082001400823 0x2a22280088040043 [(28,.dc 0x15c39cc6)])]),(1,.s 0 0xa20a20002140440 0x2280080912410020 0x28a2a08915444402 [(27,.s 0 0x2000828911404802 0x200080188000820 0x2a20a00898440442 [(49,.c 2 0x2000808404022 0x820a20001440460 0x820a00900044c02)]),(11,.s 0 0xa20208882140040 0x22810a0002010820 0x28a1828090400862 [(49,.c 1 0x201800002400020 0x282020002100840 0x83a00800450822)]),(31,.c 0 0xa20200087140040 0x2810a0002014020 0x28a1820895404002),(48,.ds 0x18746836 [(32,.c 2 0x2003080014410022 0x820088001444460 0x2822000106150442)])]),(10,.s 0 0x200828903104010 0x2281080002410021 0x28a1a00900500451 [(26,.s 0 0x202208806100090 0x220080102400021 0xa30281040004c1 [(61,.c 1 0x281020002000440 0x200208806100090 0x20810281040004c1)]),(27,.dc 0x63cdf2cc3e),(7,.c 1 0x201020001400400 0xa28901404080 0x2283a80900110401),(49,.ds 0x18f2cc87 [(48,.c 0 0x201000902404410 0x820200103410020 0xa23200001100441)])]),(31,.s 2 0x81880098510060 0xa08054448b0 0x28002008f115850 [(45,.c 1 0x20000008e011020 0x200200002145890 0x208102009c4148b1),(61,.s 1 0x2281020002001001 0x200000807045890 0x208102008d114851 [(47,.c 1 0x28000008a111040 0x200820003045090 0x20808000881508c1)]),(0,.ds 0x77db96bcff2587308c06 [(27,.c 0 0x200020889004090 0x8208a0001400020 0xa20800098040001),(41,.c 0 0x200000887045080 0xa20880002011020 0x820820095404001)])]),(49,.ds 0x18e [(41,.s 0 0x220a00902041080 0x200020007405820 0x22a2010d014841 [(59,.c 0 0x802020800004880 0x20002000a401820 0xa2200010a051001)]),(0,.ds 0x46c07 [(45,.dc 0x5ac3e)])]),(61,.s 1 0x200a00902101010 0x2000280070458c0 0x2081a2890d104811 [(16,.dc 0x1874ec85)]),(0,.ds 0x7 [(45,.c 1 0x800e101020 0x20200002155090 0xa122801c450021),(35,.ds 0x11b [(39,.dc 0x4f823)])])]
private def c4_8 : Cert := .s 0 0x200a089520410c0 0x2280080002407820 0x288aa80d55004820 [(33,.ds 0x10c [(25,.ds 0x1bd35cca258560d405 [(59,.c 0 0x200008802044620 0xa00000612002000 0x2882080a10040e21),(9,.dc 0x1133944e)]),(15,.ds 0x961e8560ac07 [(7,.ds 0x3e [(45,.dc 0x7b5bd63d6a4fd13394d72d405)]),(9,.ds 0x4e [(28,.c 0 0x200208a05000a00 0xa00880600008000 0x880808015008a41)])]),(9,.s 1 0x280000210402001 0x2202088205004840 0x2082a80814446e01 [(34,.c 0 0xa00a08201040640 0x200000604004800 0x2880a00014444e01)]),(10,.ds 0x56 [(30,.s 1 0x2000200244004000 0x82288441000041 0x2082880e040044a1 [(59,.c 0 0xa00000e00004480 0x2282080200000020 0x2882008440000401)]),(0,.ds 0x1c807 [(5,.dc 0x1bc2b)])]),(0,.s 0 0x202008a05044080 0xa00a80250402020 0x882a08455006001 [(61,.dc 0x7b513)])]),(46,.ds 0x5d00d [(10,.s 0 0xa0240840500c002 0x200c00940402200 0x882800d45000662 [(0,.c 1 0x200c00800000620 0xa0240840500c000 0x802800c45402621),(61,.c 1 0x200400400000440 0x200c0094000e000 0x80080854500a642)]),(12,.s 0 0x200408085045000 0x200800900403220 0x2082808995004221 [(6,.dc 0x1ef44cb713835),(59,.dc 0x77d8f4fd1e44d053fcb51382e),(34,.dc 0x44cb5)]),(0,.s 0 0xa0240808500c000 0x200c00c00042220 0x2882808895440221 [(30,.c 2 0x800440040021 0x802008885004020 0xa02408485040001)]),(15,.s 0 0x202408405008840 0xa00c00000040222 0x2882800d15440a02 [(31,.s 1 0x2080400000400820 0xc00810048842 0x2880800895440222 [(34,.s 0 0x200400005008a40 0xa00c00410040002 0x880800095440a22 [(61,.dc 0x1ee3144f)])])]),(31,.ds 0x44cfd2d84d [(1,.ds 0xe [(30,.ds 0xf530896 [(26,.dc 0x11f35892)])])]),(9,.dc 0x1ee63d132d84d)]),(36,.s 0 0x2000090070052c2 0xa00a80052403020 0x2880a08154006a83 [(10,.ds 0x18e15c4f [(30,.s 1 0x2208145004002 0x2080281140000041 0x20828880050044a3 [(59,.c 0 0x200001040004480 0x802088040000022 0x2a82009100000403)]),(13,.ds 0x6d [(61,.dc 0x7797e5b93f35c6b1584e0fc0f)])]),(49,.s 0 0x280001103003041 0xa00a00002441222 0x882a00104046a83 [(30,.c 1 0x2001440048a0 0x800a01141040002 0x8828000040448e3)]),(31,.ds 0xfe [(1,.c 1 0x2000080046404820 0x800010c3440040 0x2880a80095006822),(18,.ds 0x92 [(24,.dc 0x574f625c6b0fc2f)])]),(18,.ds 0x92 [(24,.dc 0x5f896)])]),(15,.s 0 0x2280200110408041 0x2008808000402a2 0x208a800d15440a83 [(59,.ds 0x7753a [(10,.c 1 0x80808000006a0 0x80a088400008002 0x2882000d004006a3),(31,.ds 0x1173f44d [(51,.c 0 0x208000880008080 0x808000010440022 0x2a80000090048803),(11,.c 1 0x80080000aa0 0x2080080810408800 0x2880000c904402a2)]),(11,.c 1 0x8080800040aa0 0x2088088010408800 0x2882000c104402a2)]),(31,.s 1 0x2088080001400801 0x8a00811048842 0x2080a808944402a3 [(34,.ds 0x1162d05e [(61,.c 0 0x200200085008240 0x200800400040082 0x2080800085040a83)])]),(10,.s 2 0xa880c040006a0 0x2080088500408041 0x2080a009014006a1 [(1,.c 1 0x80280100000420 0xa208505008040 0x208a880c05400422)]),(39,.ds 0x13a [(45,.c 0 0x8208004008aa0 0x208000400000002 0x2280008014400aa3)])]),(31,.ds 0x3f44d [(1,.ds 0xe [(30,.ds 0x44cf530896 [(26,.dc 0x16a468d624835)]),(34,.dc 0x16a44cb6),(51,.s 1 0x200000082000060 0x208200807044800 0x8800095406862 [(59,.dc 0x774b6)])]),(34,.ds 0x113 [(22,.c 0 0x2000000840452c0 0xa00a00000401000 0x880a00484004a01),(0,.c 1 0x2000000860012a0 0xa00a00053005000 0x800a004d40402a1)]),(51,.s 0 0x208200807045800 0x2280000012403001 0x20880000954048e1 [(59,.dc 0x7746d0e82b),(47,.s 0 0x22008000120410c0 0x208000002403801 0x2088800091004801 [(5,.dc 0x1b82b)])]),(0,.c 0 0x200000887045280 0xa00a80042403020 0x2880a000d5006201)]),(9,.s 0 0x200a08803041640 0x280000512403001 0x2082a80914446e01 [(59,.dc 0x1ef779bd47d152cc721ac05)]),(10,.ds 0x56 [(30,.s 0 0x8022081450000c2 0x2080280d40004020 0x2a82008805004422 [(47,.c 0 0x200008041004480 0x2000880040000022 0x22828004000004c3),(0,.c 1 0x2008400004a0 0x800208445004000 0x2882080c040004a1)]),(32,.ds 0x6795e41c0d [(14,.dc 0x15b1c836)]),(0,.ds 0x1c807 [(5,.dc 0x1bc2b)]),(1,.ds 0xd [(51,.ds 0x6796a4f51f [(47,.dc 0x17d4e8c2)])])]),(1,.ds 0xd [(51,.c 0 0x2280008902440060 0x208000007004800 0x2888a00915406822)]),(0,.ds 0x7 [(5,.ds 0x1bc2b [(14,.dc 0x18f25472)]),(14,.dc 0x18f25472)])]
private def c4_9 : Cert := .ds 0x1de4f91a258720e822 [(28,.s 0 0x20000098a10d0b0 0x2094a1402011801 0x809421398108823 [(9,.s 0 0x201421a12001001 0xa00080680119000 0x80142b09010ca01 [(27,.ds 0x5d14f49d0f418fe39cde [(0,.dc 0x779775753e4ad153747213805)]),(32,.c 2 0x108a410014200 0x4a1500118000 0x20000a10210d200)]),(37,.ds 0x12b [(34,.c 0 0x20040038a10d080 0xa00002210001032 0x80000059a108813),(43,.c 1 0x8018a109800 0x800081a00005890 0x80000339a108003)]),(39,.ds 0x13a [(35,.c 1 0x200080208111020 0x200008a12009092 0x94808181108b3),(4,.ds 0x25 [(33,.c 0 0x80000801000c810 0x200080200010820 0xa0000061a000011)])])]),(49,.ds 0x6392b15407 [(9,.s 0 0x202000a0a10d001 0x201423200403800 0x80342100a148e01 [(16,.ds 0x77d724750521457 [(11,.dc 0x7398f6197453126438ca1e85c),(48,.s 0 0x201000800406001 0x202000002019000 0x80300000240b601 [(32,.dc 0x1df414cc2cc851e86b19056)])]),(32,.dc 0x1cf5c94a41066)]),(13,.s 0 0xa00000a00043092 0x201423200011c20 0x80342100a102c13 [(32,.c 0 0x2014210020414a0 0x20000210a113000 0x803021108110432)]),(16,.ds 0x83 [(22,.c 1 0x1421300400c00 0x800000b0040d090 0x803421000019c03)]),(18,.ds 0x24826 [(14,.c 1 0x201022200401020 0x202401200045092 0x302214a4040b3)])]),(34,.ds 0x44c83 [(5,.ds 0x12d1542d [(46,.s 1 0x200400400050003 0x2004081c810c000 0x25c8159c23 [(4,.c 0 0xa00400080041410 0x20000a400015820 0x80000a1c800cc31)]),(0,.c 0 0x201020200045410 0xa0000a2c0019020 0x8010084ca148401)]),(10,.s 0 0x20040834a10c081 0x2201422600410000 0x280102214a508611 [(1,.c 0 0x201428142404400 0x200000214a518000 0x2a01400408108402)]),(22,.ds 0x4b4b5 [(11,.ds 0x5d0a21e85f0fc27 [(27,.c 0 0x428408040880 0x200422280400800 0xa00000688000212),(31,.c 0 0x800420080108a10 0x201422000400800 0xa01000480050292)]),(46,.ds 0x172 [(4,.c 0 0x20000818800d000 0xa00002400401010 0x800400588050011)])]),(37,.ds 0x7b52d [(46,.ds 0x172 [(4,.c 0 0xa00400080041010 0x2200002400005800 0x28000021c800c811)])]),(61,.ds 0x1ed [(46,.ds 0x172 [(4,.dc 0x7bd053f8f5374921f47717c27)])])]),(13,.ds 0x4ac6b [(5,.ds 0x21c2f [(10,.c 0 0x209421a00100410 0x80842a200012022 0xa0100910a002403),(25,.c 0 0x200000b82002010 0xa0000a002050022 0x809029380042803)]),(10,.s 0 0x200408a02000292 0x2200402308112001 0x2808021908110693 [(48,.c 0 0x800008902100290 0x201000102102400 0x2a01088000010603),(43,.ds 0x15f [(32,.c 0 0xa00021002000610 0x20008010a110000 0x80000a108112692)])]),(16,.s 0 0x200000b82003090 0x2094a1002011801 0x809429380002a03 [(61,.ds 0x1ef [(46,.c 0 0x200400800001212 0xa00008080013000 0x2800008980002a13),(51,.c 0 0x208000882000890 0x808008000003802 0x2a00008182011003)])]),(43,.ds 0x15d [(41,.c 1 0x80900041a80 0x2000a008a001800 0x20000098a042283),(48,.c 0 0x200000982141290 0xa00088002003002 0x801008180002a93),(36,.c 1 0x80100101a90 0x20008108a141000 0x20000a18a002a93)]),(61,.ds 0x1ed [(46,.c 1 0x800000080001a10 0x2000400908141800 0x280000a988102213),(51,.s 0 0x220000890a141080 0x208002002003801 0x2808000908100813 [(31,.c 0 0x808000880140890 0x20800200a003800 0x2a0000008a101013)])])]),(10,.ds 0x15407 [(37,.ds 0x7b9dd5d15e4acb6 [(9,.c 0 0x200402802004600 0xa00481202400000 0x2800003308108601)]),(16,.ds 0x83 [(22,.c 1 0x800000300400610 0x8b0041c082 0x809421800010693),(61,.ds 0x1ef [(25,.c 1 0x8020a00004212 0x209029202000400 0x2201001900014613),(30,.c 1 0x940000490 0x201429340004000 0x2201401a00010493)])]),(61,.c 1 0x808428200000202 0x209421a00004490 0xa0100914a108603)]),(61,.ds 0x1ed4ac83 [(46,.ds 0x174 [(12,.dc 0x7bd753f895)]),(51,.ds 0x1ef7759e4f4cc2545e03406 [(31,.c 1 0x8a109800 0x808000800045890 0x280800208a158003)])]),(16,.ds 0x83 [(22,.c 1 0x200000a00011282 0x20000838040d010 0x9421980410a93)]),(37,.ds 0x12b [(43,.ds 0x15d [(36,.c 1 0x82000005a82 0x800081080041810 0x8000021ca104293)])])]
private def c4_10 : Cert := .ds 0x5f96e4e91e44ce620c3a [(24,.ds 0xf82f [(9,.ds 0x1865f576539264750513406 [(37,.dc 0x1754b92246907394c613805)]),(37,.ds 0x15d4ad22 [(34,.c 0 0x200000389109010 0x2004022100010a0 0x400598108083)])]),(26,.s 0 0x200600a12108012 0x2094a1600000041 0x92298940002f3 [(12,.ds 0x17241864 [(37,.c 0 0x2002009800012b0 0x208481404001000 0x84031940002e1)]),(32,.s 2 0x8080414000292 0x4ab400008060 0xa1121080f2 [(48,.dc 0x1874ec7b)]),(37,.ds 0x4ad17 [(43,.c 0 0x2000012840082d0 0x200080a02100000 0x2896100293)])]),(9,.ds 0x4fd062887a1dc4f [(27,.s 0 0x200421208000041 0x200a80f10000000 0xa0a918004a41 [(31,.ds 0xfe [(0,.dc 0x15d4ad153747613805)])]),(25,.s 0 0x1221b10000041 0x200080782010000 0x20102b092004a41 [(47,.c 2 0x8a1410010241 0x88682014000 0x21290004841)]),(37,.ds 0x12f [(31,.dc 0x5a92e468e529c7f1d85e13837)])]),(14,.ds 0x72 [(37,.ds 0x5c92b45435 [(43,.c 0 0x20000018a105090 0x200081202001040 0x3398100043)]),(6,.ds 0x35 [(46,.dc 0x5c93d)]),(5,.ds 0 [(34,.s 0 0x20000818a105020 0x200a00402011012 0x1e20398100032 [(0,.ds 0x5 [(33,.dc 0x5f96e4550c398dd334a50ac26)])])])]),(37,.ds 0x12b [(43,.dc 0x15d4883e),(34,.ds 0x115 [(46,.c 0 0x200400088109060 0x200000500001810 0x2198108873)])]),(5,.c 0 0x20000838a119020 0x200a00e10001012 0x9e21998110833)]
private def c4_11 : Cert := .ds 0x1ed44c6b [(46,.ds 0x1744e92d31892 [(12,.dc 0x1ef5fd724f51f3f8831b435),(16,.ds 0x478c220c6f [(10,.dc 0x17e1d45603407),(47,.dc 0x17e1c837)]),(10,.ds 0x17e478c21d45603407 [(26,.ds 0xd5 [(37,.ds 0x12b [(34,.dc 0x7bd2e414f535ca51f42703c05)])])]),(35,.dc 0x4fd1a28837),(47,.ds 0x17d1780d [(0,.dc 0x3f807)])]),(51,.s 0 0x2080080070458c0 0x200a02802011012 0x2008a0090d10c813 [(10,.ds 0x57 [(1,.ds 0x41cd529c851e8721ac560d80d [(24,.dc 0x1ce6717d474df31087),(27,.dc 0x5f4df)]),(13,.dc 0x2146b)]),(31,.s 0 0x20820000b149840 0x2008802005010802 0x220080008e00f092 [(0,.s 0 0x20020088b004090 0x2000a0200110b000 0x220880008a159001 [(26,.dc 0x35ca41f864)]),(35,.dc 0x11a0d427)]),(13,.dc 0x2146b)]),(47,.ds 0x5f93a [(10,.s 0 0x2200029203014000 0x20000044a10a041 0x20008012481186d1 [(1,.ds 0xe [(36,.dc 0x1ed738f4290871580d)])]),(14,.c 1 0x200800200001292 0x2000282ca105000 0x8014ca1502d3),(18,.ds 0x92 [(24,.dc 0x528961f422)]),(16,.dc 0x13f328831bc37)]),(35,.ds 0x13a4ad1e [(16,.ds 0x4fd1a328c620c6f0e837 [(10,.s 0 0x2201028203000040 0x20000004201a001 0x2001020a4000a691 [(1,.c 0 0x201000042008400 0x28041002040 0x2201028801010442)])]),(10,.s 1 0x20000024a108001 0x200008a05000292 0x102a04f108643 [(13,.s 0 0x220000820b100001 0x200002a00002292 0x20010208081006d3 [(26,.c 1 0x200000200000690 0x200008a06100002 0x102a0040026d3)])]),(18,.ds 0x468c62483a [(6,.ds 0x37 [(25,.dc 0x43ccc)])]),(26,.dc 0x13f4b51a328a21bc37)]),(37,.ds 0x12b [(10,.ds 0x7b92d1544d0f407 [(36,.c 0 0x2000471042d2 0x200003042102400 0x220000110c004693)]),(18,.ds 0x92 [(24,.ds 0x3183a [(34,.dc 0x7bd2f414fe3d4dd1f40f)]),(34,.dc 0x12d1780d)]),(34,.dc 0x12d1780d)]),(16,.ds 0x83 [(13,.ds 0x4f90d3306e17c5713c3f09c06 [(32,.c 0 0x2010290020014c0 0x2200000102013000 0x2001021101010612),(31,.dc 0x5d)]),(10,.s 1 0x2000000142010003 0x102934300c040 0x20010212010106d3 [(45,.s 0 0x2201029200004080 0x200000442018001 0x2001221242008611 [(1,.dc 0x1ef7356c3d0ca1e8771580d)]),(34,.ds 0x115 [(9,.c 0 0x20000800200c600 0x201020603010040 0x2001020301000641)])]),(39,.ds 0x13a [(45,.dc 0x5bcca)])]),(10,.s 0 0x201029203000440 0x220000070810a001 0x200102110c10c6d3 [(30,.c 1 0x200540000490 0x2000228345004002 0x20010016040044d3),(45,.ds 0x16a4f422 [(25,.c 0 0x200208002000610 0x200000604006002 0x2001221204004613)])]),(18,.ds 0x92 [(24,.dc 0x3183a)]),(39,.ds 0x13a [(45,.dc 0x5bcca)])]
private def c4_12 : Cert := .ds 0x20c6e [(9,.s 0 0x2014a9201001840 0x8200a103801 0x201601b0a150201 [(10,.c 0 0x228903000640 0x201403302002000 0x201681a08110601),(31,.c 0 0x280801151240 0x20008208a103000 0x20142188a050a01)]),(10,.s 0 0x9221b03100050 0x8a102012023 0x20942b2010024c3 [(27,.s 0 0x8220b090000c0 0x80aa201002023 0x20060b908002403 [(4,.dc 0xdc22)])]),(18,.ds 0x92 [(24,.ds 0x4ad1a3186b0e82f [(43,.c 0 0x200000b88001090 0x201023201003000 0x10a1189040003)]),(35,.ds 0x11a [(6,.c 0 0x20008008a041840 0x94a2200003800 0x209420a8a000012),(37,.dc 0x5752b)]),(37,.ds 0x12b [(43,.dc 0x57522)])]),(37,.ds 0x12b [(43,.c 0 0x20000138b101040 0x200002a00003092 0x8098a100893),(35,.c 0 0x200000a8a1010e0 0x200002201003012 0x8400089100873)]),(39,.ds 0x4e91f [(45,.dc 0x5b83a)]),(35,.ds 0x11f [(31,.ds 0xfe [(1,.c 0 0x848088a110860 0x94a0001002800 0x201020089110062)])])]
private def c4_13 : Cert := .s 1 0x200a1000f24 0xc210310c2892 0x28004980027ff [(51,.s 1 0x18008021086882 0x89000118c0c18 0x108080b80465a6 [(6,.c 1 0x8100088080804 0x88080108c0c40 0x109000b8806416),(0,.c 0 0x88000118c4490 0x181080a1082024 0x21109080b8842401)]),(23,.ds 0x5d14b2ec9c [(14,.s 1 0xc20200000292 0x20429600804009 0x208014888003fb [(2,.c 0 0x2428288004080 0x820200800006 0x22809488800043),(49,.c 0 0x20c21200800200 0x24002000040b2 0x228000080043db)]),(33,.s 2 0x102808408002241 0x60080213c 0x102008228080965 [(7,.dc 0xbf0ec1f)]),(39,.c 0 0xc01020880a92 0x10408028080924 0x308084080023db),(56,.ds 0 [(52,.c 0 0xc21000880a1a 0x100200800008a0 0x1108000888002d3),(53,.c 0 0x204200a0880810 0x100c000200808a2 0x1208000880001cb)])]),(33,.s 1 0x2000629080049 0x100221084734 0x1028004180407ed [(11,.ds 0x5f [(8,.c 2 0x2002100408002910 0x100808410042080 0x2102900210000810),(61,.c 2 0x800408002214 0x20000086000420c8 0x2000800200000a1c),(39,.dc 0x13b1b425),(13,.c 0 0x102100208000058 0x800200042080 0x102800008040ae4)]),(13,.c 1 0x201080724 0x8082010c20d0 0x290000800273d),(61,.c 1 0x800221080614 0x300086210c4080 0x3080040804075d),(39,.dc 0x4ec25)]),(39,.ds 0x4f41b [(14,.s 1 0x2000c00010000012 0x4080000047a4 0x200080041800077f [(36,.ds 0x127 [(9,.dc 0x1e939c4e)])]),(34,.c 0 0x408021080f64 0xc00430080892 0x20008000180007bf),(61,.s 1 0x800021080a12 0x409021080dc4 0x2000c0100800071f [(13,.c 0 0x808001080ad2 0x401001082d04 0x2000c0100800071f)])]),(44,.ds 0x58c73 [(18,.s 0 0x821021040ad2 0x30020421002824 0x3090040800239b [(14,.dc 0x16249c971c835)]),(36,.ds 0x126 [(9,.c 2 0x100800008002241 0x101010086408 0x100001039000c49),(56,.dc 0x69d7e59d23270771143e)]),(56,.ds 0 [(52,.c 0 0x920001080ea8 0x10020001000812 0x1108000080006f3),(53,.c 0 0x20020021084c50 0x1008000200808a2 0x1209000080005cb)])]),(14,.s 0 0x20c20000044690 0x2102420010000027 0x212280009804074b [(36,.ds 0x127 [(1,.c 0 0x1000044540 0x200008800002c 0x210280109804054a),(49,.dc 0x63447)]),(34,.c 1 0x420080000724 0xc20010044092 0x80049804076f)]),(56,.ds 0 [(52,.c 0 0xc21001080a9a 0x10020081000c20 0x1108000880006d3),(53,.c 0 0x204200a1080c10 0x100c000200808a2 0x1208000880005cb)]),(61,.ds 0 [(52,.c 0 0xc210010c0ac2 0x10400080080c14 0x201080008804069b),(53,.c 0 0x204200a10c0c80 0x2000820021000816 0x202080008800055b)])]
private def c4_14 : Cert := .s 0 0x1810a02188689a 0x80000010c0965 0x1021a9280461c3 [(28,.s 0 0x8310911080810 0x1800a0010848a6 0x1021a9180041cb [(54,.s 1 0x8200911000810 0x181480010048c2 0x10340998004136 [(0,.c 0 0x10308889004090 0x48200001000024 0x58148098000001)]),(59,.s 1 0x8010910080880 0x1810a00008481a 0x1001a9980041a6 [(0,.c 0 0x10118888084090 0x808010000080024 0x81810a098000001)]),(42,.c 0 0x8018089080968 0x18040801004896 0x100089980041f3),(31,.c 0 0x8210889080948 0x180000010848b4 0x100020980041db)]),(10,.ds 0x15315c2f [(0,.ds 0x7b5c55a94747c05 [(54,.dc 0x6d9a759d3f468ef1dc6f1582e),(59,.c 0 0x808010800080494 0x1810a020086020 0x2910108028006415)]),(54,.c 1 0x8000001000524 0x1082089090000c0 0x110340928006536),(59,.c 1 0x8000000080524 0x2008110908080018 0x201001a9280065a6),(56,.c 0 0x80100010805c8 0x108202909000020 0x11034092800655a),(61,.dc 0x1ed5a81f)]),(54,.s 0 0x2048300801840802 0x180000a10068b4 0x20501080a88061d3 [(32,.ds 0x715574e9050e832 [(8,.c 0 0x8008009004190 0x108040101042000 0x2140108108840102)]),(56,.s 1 0x480000810008a0 0x18340821006812 0x501400a80061e3 [(23,.ds 0xbb [(45,.s 0 0x48200000800802 0x180000a00068b0 0x1500000a8806093 [(8,.c 0 0x8000088004990 0x108200000002800 0x140200088800102)])])]),(42,.ds 0x153 [(5,.dc 0x55cfe2e80f)])]),(56,.s 1 0x18140021086812 0x82109810808a0 0x101401a80061fb [(23,.ds 0xbb [(45,.c 0 0x180000a0886890 0x108202000080822 0x1102000a800619b),(37,.dc 0x4b823)]),(37,.ds 0x4b823 [(44,.dc 0x58d1f)])]),(59,.s 1 0x810008008081c 0x1800a0208c6882 0x201011a9a80060be [(8,.c 0 0x8100888084990 0x2008012100882800 0x2800118188840102),(0,.s 0 0x8080008808c0014 0x1800a0200860a0 0x28101080a8006095 [(40,.dc 0x1df6999f510ee1d86e0f813)])]),(61,.ds 0x7b553 [(45,.c 1 0x800008808090c 0x182000200c6890 0x1000a0a800619f),(31,.c 0 0x180008a10c6890 0x2008052001080806 0x20100120a80061db)]),(31,.s 0 0x80008898c0824 0x8042001082949 0x100000a80041ff [(40,.dc 0x50897),(45,.dc 0x5a8bf)]),(42,.dc 0x54c2d)]
private def c4_15 : Cert := .s 0 0x6518188084040 0x2004073310002000 0x2032029698840440 [(35,.s 0 0x60520a808c0200 0x2000462210002012 0x2162108098080252 [(10,.c 0 0x60428200080640 0x100442a08082004 0x2162100808000616),(2,.ds 0x6bd674b8fd3989f1b85f04c0e [(61,.c 0 0x428888040840 0x20462000002804 0x206004a288082042)]),(11,.ds 0x5c [(33,.c 2 0x102042218042040 0x2014a800802210 0x120108210040a40)])]),(56,.s 0 0x34431500800400 0x4152100006212 0x130100408804652 [(33,.c 0 0x14100408084810 0x100042200082840 0x174010608800640),(19,.ds 0x9a [(41,.c 0 0x34020180800400 0x104000508002040 0x130140088080642),(31,.c 0 0x100401008080040 0x20442080082200 0x134000488800212)]),(31,.s 1 0x104450000004800 0x14031400802012 0x110440488006852 [(37,.s 1 0x20402000002840 0x401080804a10 0x34002488006250 [(1,.c 0 0x14401408800800 0x20402080002840 0x134000488006042)]),(9,.c 0 0x14031088000040 0x104450400006800 0x150440088804a00)]),(11,.c 1 0x4400408000800 0x60433000800a40 0x74152408802212),(54,.c 0 0x64421100800600 0x104000508002040 0x170140008804652)]),(11,.s 0 0x2040433210840002 0x560600002a14 0x204215a098000a56 [(53,.s 2 0x6142088000014 0x200004a210840042 0x2000520290800816 [(40,.c 1 0x540200000814 0x2400288040040 0x2002150098800816)]),(52,.c 1 0x560200000a14 0x2429288040040 0x204215a098800a16),(50,.ds 0x1945c92b438be [(41,.c 0 0x4020008040840 0x160080002a04 0x2044100098800206)])]),(4,.ds 0x6dc22 [(19,.ds 0x9f [(28,.c 0 0x401310080050 0x2054a280080000 0x34108598000010),(46,.dc 0x1ee6bd3f3fc9a0dc25)]),(46,.ds 0x177 [(61,.ds 0x1ed6d5a74b51325c57 [(53,.c 0 0x4418108040040 0x2000402000004010 0x2064010188004410)])])]),(9,.ds 0x4d [(34,.s 0 0x2000428308040040 0x40432610800400 0x2040112198884600 [(42,.ds 0x155 [(31,.dc 0x7bcfe)])]),(52,.ds 0x1b56996624837 [(49,.dc 0x1a75152243036),(61,.c 0 0x2000431308080040 0x1044a2000c0000 0x2050018188040600)]),(54,.ds 0x1b5 [(18,.dc 0x5952224877)])]),(2,.ds 0x13 [(13,.s 0 0x44213000c2040 0x2044052100800006 0x204213a288802042 [(10,.c 0 0x429300000444 0x4052308002000 0x2046511008080406)]),(37,.s 2 0x2006002018800006 0x5014000c4444 0x2000003710840442 [(31,.c 0 0x14400088084000 0x24001400040044 0x2030003498840042)]),(54,.s 0 0x2044420310804002 0x24041500040444 0x2062109698840442 [(52,.c 0 0x10461300040440 0x2108388000004 0x2052548098840402)]),(1,.ds 0xd [(10,.c 0 0x24431500004440 0x14058108000004 0x2032109408080442),(53,.ds 0x7b5af39497 [(41,.ds 0x5289f [(44,.dc 0x59c95)])])])]),(54,.s 0 0x24421500044440 0x2044040310802002 0x2062109698840442 [(52,.c 0 0x10461300040440 0x2108388000000 0x2052548098840402)]),(1,.ds 0xd [(10,.c 0 0x24431500004440 0x1405a108002000 0x2032109408080442),(53,.c 1 0x6018188000040 0x2004532100884000 0x200206a098840042)])]
private def c4_16 : Cert := .s 1 0x400088080924 0x40432011084c90 0x400124988405a7 [(9,.s 0 0x630109084800 0x424018c0801 0x840210588840601 [(28,.s 0 0x210509084001 0x672310000000 0x840420698000201 [(11,.dc 0x16a5085c)]),(33,.c 1 0x42201084a00 0x2106018c0400 0x2100042408844e01),(56,.ds 0x1c6 [(40,.c 0 0x800010081800600 0x450400004800 0x900440088004e01)]),(61,.ds 0x1ee [(45,.c 0 0x402000800c0600 0x222400004800 0x2040022088004e01)])]),(32,.ds 0x106 [(61,.s 2 0x442008000504 0x624010c4092 0x4005000c0486 [(59,.dc 0x1de5cc26)]),(42,.s 0 0x40020401884410 0x1000400110c0082 0x1400005188404a6 [(8,.c 2 0x40040408080182 0x60011844410 0x400005108c0482)]),(8,.ds 0x1c66c4bf11c3d [(28,.c 0 0x400108084180 0x800020501000010 0x840022019000112)])]),(45,.ds 0x16b [(33,.ds 0x10c [(11,.dc 0xbf24c5d0f425),(14,.s 1 0x600840001 0x22000045b0 0x100202408840525 [(28,.c 0 0x40200210004090 0x200408000024 0x40002618000101)])]),(41,.s 1 0x100220010040802 0x20080084da4 0x100200498040527 [(23,.dc 0x1c75bcfe378bd1182e0580d)]),(14,.dc 0x5b03b)]),(33,.ds 0x10c [(11,.ds 0x7bcbb24c5d0f425 [(42,.dc 0x7a5c76c55750c97)]),(61,.c 0 0x8000006010c4490 0x2040052201080004 0x2840012408040501),(42,.c 0 0x40010201884490 0x609080124 0x140050018840525)]),(42,.s 0 0x1000400010c4893 0x30411880c00 0x100070098840527 [(61,.c 1 0x30088000104 0x30401084c90 0x40488040d97),(54,.dc 0x6dd4c)]),(61,.ds 0 [(59,.ds 0x1dd [(0,.c 0 0x8004304000c4480 0x32080000014 0x2800000488040415)])])]
private def c4_17 : Cert := .s 2 0x6042018002025 0x8008447b4 0x422118c2701 [(40,.s 0 0x900000211044890 0x20050001802e00 0x920010218840724 [(61,.ds 0x7b9df5090c25c7617826 [(0,.c 0 0x20010000044690 0x800050201002004 0x2820000209040605)]),(49,.s 0 0x20010200840680 0x2040201006810 0x22010009804f34 [(0,.c 0 0x820050201840600 0x2010060b4 0x822040008046691),(59,.c 0 0x2010200804890 0x820000200042600 0x822000008044fb4)]),(0,.ds 0x7150c394de2542e05805 [(59,.c 0 0x20010000844690 0x800010210002024 0x920000218842601)])]),(45,.s 0 0x2040000210884890 0x202020000c2e00 0x2060200218840724 [(56,.ds 0x719b75a90c2fc761783e [(0,.c 0 0x20200000804690 0x40202200082020 0x160000208880621)]),(49,.ds 0x18e430ba278761783e [(0,.c 0 0x602022008c0600 0x2000860b4 0x62002008806691),(54,.dc 0x1b75a8bf24826)]),(0,.ds 0x5 [(5,.ds 0x2b [(13,.dc 0x2e86e)]),(2,.c 1 0x200208000004 0x200002008c4480 0x20202018842405)])]),(11,.ds 0x1544b10e2f8961b05d0bc17 [(56,.c 2 0x440020080021a0 0x20040800800a30 0x60042200002a80),(61,.c 2 0x804040008002114 0x20002800040a84 0x820042200002a10)]),(56,.dc 0x1b76b842),(61,.dc 0x1df6b842)]
private def c4_18 : Cert := .ds 0x1b65d13f2f4770fc22 [(55,.ds 0x6f5ae5b922431063f4ba1ac5f [(12,.s 0 0x902618100085080 0x251d00802000 0x982009c80801100 [(51,.dc 0x19c5b95651d3a41c9c),(53,.ds 0x1af [(35,.dc 0x1744689c)])]),(1,.ds 0x5c [(42,.ds 0x153 [(34,.c 0 0x80018000880900 0x5c0088800 0x1800401c080c102)]),(59,.ds 0x1df [(14,.c 0 0x804101c0004100 0x28011540800000 0x9aa009480800102)])]),(42,.ds 0x153 [(34,.c 0 0x100050300084880 0x87c0008000 0x1800480c080c900)]),(59,.ds 0x1de [(32,.c 0 0x10240814008c080 0x828001540002000 0x9aa00900080c100),(40,.ds 0x142 [(36,.dc 0x498f4)])])]),(53,.s 1 0x1000610100084880 0x102238100801012 0x1102408080195982 [(33,.c 1 0x1102008200084880 0x250a00980010 0x110224a000114990),(37,.ds 0x12d46ca4 [(31,.c 1 0x80101900 0x20402000885880 0x20202880900112)]),(42,.ds 0x156 [(35,.c 0 0x20800901910 0x60040080091800 0x162028080890182),(7,.c 0 0x102038100804880 0x60040180090800 0x162008080195180)]),(35,.dc 0x5311b)]),(32,.s 1 0x140106092 0x4a021540990000 0x4a00a40009f192 [(46,.dc 0x17608c0f),(42,.c 0 0x60140909110 0x48001540192000 0x14a04900009d182)]),(13,.s 1 0x4a400080090880 0x861a800182812 0x4203b280812182 [(42,.s 0 0x48021a00800890 0x10a068000003802 0x142009280911102 [(19,.dc 0x5389c),(40,.ds 0x142 [(4,.dc 0x1c667d8e51127434ba1985e)])]),(12,.s 1 0x210080003090 0x4a211800891000 0x4a02a080092190 [(46,.c 0 0x42010880891010 0x90001a000003000 0x942408080090100)])]),(42,.ds 0x153 [(34,.s 0 0x40038440901002 0x40040105890 0x40000680814992 [(19,.c 0 0x280c0809110 0x100040240001000 0x100008680088182),(15,.c 0 0x28280008190 0x100060600010800 0x140058080808902),(56,.c 0 0x202c0901110 0x100040440115800 0x140050280004982)]),(31,.s 0 0x8021800884892 0x48050040089800 0x400108c011d192 [(56,.ds 0x1c6 [(4,.c 0 0x48011840891010 0x100050040005800 0x14800108009c900)])]),(16,.c 0 0x8021a00810910 0x8070040009800 0x10201924001d182)]),(60,.ds 0x1e7 [(1,.ds 0xe [(15,.c 0 0x1008038880800900 0x108222000018800 0x1142208480088102),(30,.c 1 0x2180c0000100 0x233840804800 0x4202a480094902),(31,.ds 0xff [(56,.s 1 0x8020080100900 0x8231c00090800 0x40003480990102 [(14,.c 0 0x1000230080100100 0x48213400810000 0x1148001480804102)])])]),(31,.c 1 0x48211440091000 0x232840805810 0x4802348019c900)]),(59,.ds 0x1de [(40,.ds 0x508a6 [(4,.c 1 0xa010440001800 0x100c080d010 0xa40168001c900),(31,.c 1 0x100c0109100 0x8411040805800 0x840048011c982)]),(37,.ds 0x12b45cfe2987219c3a [(56,.ds 0 [(34,.c 0 0x402000884990 0x4004c0188800 0x9000022c0909102)])]),(31,.c 0 0x8421800884990 0x84004c0198800 0x9000210c0909102)]),(31,.ds 0xff [(1,.ds 0x1fc0e [(30,.s 0 0x421080880900 0x40412440090800 0x1402128c0000102 [(14,.dc 0x5b075)]),(56,.s 0 0x8630880108900 0x48423400810800 0x14000148090c102 [(19,.dc 0x16d53d2f489132e89c)])]),(56,.s 1 0x8630040009800 0x48421c00804890 0x402114c0919100 [(19,.s 0 0x108600800089090 0x84004c0080000 0x1002220c0809100 [(36,.dc 0x4ad25)]),(37,.c 0 0x100600840905890 0x8203440101000 0x10840148000c980)])])]
private def c4_19 : Cert := .s 0 0x2008021a11084890 0x80005c318a800 0x20000613d2109500 [(49,.s 1 0x2010142090002 0x5094210d190 0x2061001199902 [(33,.s 1 0x2000201084890 0x20010a4318a000 0x2205004000ed90 [(16,.c 0 0x2010a03004890 0x2000024101a000 0x2204004000ed90)]),(13,.s 0 0x42031103090082 0x80010902102010 0xc2040800191592 [(11,.c 0 0x80030802110980 0x40061000002800 0xc2001000110112)]),(53,.c 1 0x50102001500 0x80030903104810 0xc2060001095d82),(10,.c 1 0x50142108100 0x31943004410 0x2041800198582)]),(53,.s 1 0x20040002101c00 0x813185092 0x20040a90010d92 [(32,.c 1 0x40102101500 0x20020103194010 0x120040010091582),(40,.ds 0x1c751023 [(20,.c 0 0x81104980 0x20050001000c00 0x2120010290100502)]),(41,.ds 0x71d4b [(19,.dc 0x27855)]),(56,.ds 0x1c7 [(4,.c 0 0x60000001084c10 0x100040802081800 0x160000a82011500)])]),(40,.s 0 0x2100010250005092 0x8051441003800 0x2108001693108902 [(10,.ds 0x57 [(55,.s 1 0x804004000e000 0x108010243000082 0x10004120100e502 [(34,.c 0 0x80010003000580 0x40441008000 0x218004024000c502)]),(24,.s 1 0x8001241100000 0x1044010a092 0x8041601002592 [(16,.s 1 0x8000600010082 0x801024100a010 0x5044001a582 [(36,.c 0 0x11041000510 0x2000050040012000 0x2100001000010582)])]),(16,.c 0 0x8050042008500 0x2108001640010000 0x2100041200006592)]),(55,.ds 0x6f4cc [(15,.c 0 0x88010081000980 0x8040401008800 0x2180040290008102)]),(16,.ds 0x33085 [(15,.c 0 0x8010081008980 0x2108000601010800 0x2100040290008112)])]),(55,.ds 0x1be [(33,.c 1 0x40251082000 0x80000e01084c80 0x8004045200ad00),(36,.s 0 0x2100001153081000 0x40042007082 0x2180000190006582 [(11,.dc 0x39c5e)]),(1,.c 0 0x800001c200c500 0x8040543082800 0x2188000c91080d02),(56,.c 0 0x10000094200d080 0x8040443083800 0x188000d81080d80)]),(1,.s 0 0x48021543194000 0x401c2102500 0x2148001c90090502 [(15,.c 0 0x8020081008d00 0x2108060911000800 0x2140000d90090502),(11,.c 1 0x8020082100900 0x8061850002800 0x400404d2112102)]),(54,.ds 0x6d94c [(56,.s 0 0x108060a01005890 0x48021601002400 0x140041082109d00 [(30,.c 1 0xd40000490 0x100061141004800 0x100040e80004d90),(32,.c 0 0x48021101004410 0x100000502002080 0x148041002109580)])]),(16,.ds 0x1c653083 [(13,.dc 0xca1bc27)]),(56,.dc 0x1c65594d4950c1985e)]
private def c4_20 : Cert := .ds 0x1a55b144454951e83d [(44,.ds 0x162 [(59,.ds 0x77c85 [(19,.ds 0x4309c15c06 [(32,.dc 0x1a627456)]),(0,.s 0 0x808030e20040480 0x90022220010004 0x898102400058401 [(50,.dc 0x77dbd659624b4851e83e)]),(10,.ds 0x56 [(29,.c 0 0x808120620008400 0x80020b20010004 0x888012d00010482)])]),(6,.ds 0x15836 [(11,.c 0 0x109c120c00008800 0x8020200250844 0x10d4012e00050042),(29,.s 0 0x32220008042 0x1000020e20240404 0x10c0112c00050402 [(32,.dc 0x6fd9e5892d45907258560d80d),(51,.c 0 0x1080100820008400 0x8000020250044 0x10c8012800050442)]),(60,.ds 0x1e5 [(1,.ds 0xf [(51,.c 0 0x48012000088440 0x10080009000c0004 0x1050112900050402)])])]),(0,.s 0 0x8130221088000 0x101c020e01240484 0x1094102c200d0481 [(54,.dc 0x1b6674ec)]),(60,.ds 0x79455 [(1,.ds 0xf [(51,.ds 0x7992b418ec3109c214570580d [(40,.dc 0x67165508ed25c8317056)])])]),(10,.ds 0x55 [(1,.ds 0xf [(51,.dc 0x1a64b51e3b4c51580d)])])]),(59,.s 1 0x2080422020880801 0x14418c200d8882 0x2094022f80850087 [(51,.ds 0x19c [(10,.dc 0x1ed6f52f478ef2145605805),(29,.c 1 0x800010180008004 0x1a920840082 0x80800a0a0018087)]),(10,.ds 0x43055 [(32,.c 1 0x400120088004 0x800428420080400 0x810002500018486)])]),(23,.ds 0xbd [(0,.s 0 0x1c438e00808000 0x10084602a0080084 0x1094002ca0890081 [(45,.dc 0x799b75a93e45cfe3b8bd21c3e),(54,.dc 0x1b669d9d65d1f454fe3b0bd)]),(7,.ds 0x6f43e [(41,.dc 0x16a531063fcec),(31,.c 0 0xc210c00888800 0xc8042000090804 0xd4002ca0810080)]),(60,.s 0 0xc210800888842 0x1802a420090800 0x101403a9a0800006 [(33,.c 0 0x40212220888040 0x1000008220080804 0x105401ac00810800),(54,.c 0 0x10182280a0008840 0xc020900000804 0x1054008da0800002)]),(31,.c 0 0x86200a0088840 0x9c460c00010804 0xd4012ca0890002)]),(60,.ds 0x79455 [(0,.s 1 0x10000002a1080404 0x14210e210d8000 0x101402ac80050405 [(51,.ds 0x19c [(29,.dc 0x19d4fd2f46c952147f)])]),(31,.c 0 0x10082200a1088840 0x2048032001000804 0x3054012ca00d0002),(1,.ds 0x7bc0f [(51,.c 1 0x200921080804 0x80180210c8c40 0x2048202900050446)]),(61,.ds 0x1ef [(51,.c 1 0x2040002021090800 0x80180210c8c40 0x2048202900050444)])]),(31,.ds 0xff [(46,.c 1 0x4000a1280804 0x14410c200c8802 0x14002c81250047),(51,.s 0 0x82500010c8803 0x20c8002001290804 0x20d00420a0050083 [(6,.dc 0x6f95351d1d3f8ee254850c80d),(35,.c 0 0x480008810c8880 0x88040021280804 0x20c00020a0018003)]),(0,.dc 0x7b96a508ec31006),(61,.c 0 0xc02000a1088840 0x2000072021280804 0x20d4032c80050082)]),(10,.ds 0x55 [(0,.ds 0x7b94231006 [(29,.c 0 0x48438620000480 0x80660a20210004 0x20c8202c00018401)]),(1,.s 0 0x90428c21080440 0x4650120288004 0x20d4212d00018402 [(51,.c 0 0x48210001088440 0x2088040901290004 0x20d001a920010402)]),(61,.s 0 0x8c628b01090040 0x2048452200288004 0x20d4212d00018480 [(29,.dc 0x1ee6d59d5a94c4fcec1e83f)])]),(0,.ds 0x7b94231006 [(29,.c 0 0x204043a220048080 0x80660a20210004 0x20c8212c00018001)]),(61,.ds 0x1ee [(24,.dc 0x6d99c5d14a51d0c41cc22187f),(29,.s 0 0x4043a220018082 0x8460620240044 0x20c8002d000500c2 [(45,.c 0 0x20c8222200008000 0x8028220200004 0x20c000a420050082)])])]
private def c4_21 : Cert := .ds 0x6506d [(23,.s 0 0x1004238180900080 0x4c640300190004 0x10c840a2800920c1 [(59,.s 0 0x88430180990800 0x840a000082803 0x88000a380111007 [(50,.s 0 0x402a000903003 0x4400000191880 0x80040a280082887 [(55,.c 0 0x800400280081880 0x84000000801804 0x884008280802003)]),(7,.c 0 0x8018180190880 0x808000200083804 0x880022380911005)]),(11,.s 0 0x8c620000900840 0x48460280010804 0xc401a280812082 [(60,.ds 0x7940e [(37,.dc 0x1e76552b438fe2f46b0580d)])]),(12,.dc 0x14d5113a418bd1b8640e832),(1,.c 0 0x1088428180082040 0xc640000190004 0x10c4212180912002)]),(44,.ds 0x59405 [(12,.s 0 0x48132001081000 0xc020101250084 0xc40121000530c1 [(59,.c 0 0x8040101000c1084 0xc032100002000 0x888120000011005),(60,.c 0 0x44130001081000 0x1004012100003004 0x10481001000d0045)]),(40,.s 0 0x88110003110881 0x1808000001240c04 0x1880100200152403 [(6,.c 0 0x1080010002140c40 0x8010202210004 0x1088100200212c02)]),(59,.ds 0x1df26856 [(16,.dc 0x19e6594f328851bc5c)]),(60,.s 0 0x41001001d0003 0xc022301002040 0x1008020201050c47 [(54,.c 0 0xc020201140440 0x48120201002006 0x1044100100002c03)]),(10,.ds 0x56 [(24,.dc 0x6fdb6671975310c41cc229c3e)])]),(59,.s 0 0xc4183021d0080 0x2088422200082801 0x2884022100151c05 [(1,.s 0 0x8040181821c2000 0xc430102000c04 0x280842a080012c02 [(55,.c 0 0x808418082080c04 0x2088400100082800 0x2884000180040406)]),(31,.c 0 0x8044100820c1084 0x2084012002113000 0x2888020080110805)]),(60,.s 0 0x42381011d0040 0x2044212300003002 0x30400002001d1c06 [(0,.ds 0x3f49f19006 [(51,.dc 0x19e51ca4)]),(31,.c 0 0x1008020081182840 0x2048012001081804 0x3044212080053002),(51,.dc 0x19e51ca4)]),(12,.ds 0x7b56c535444b5063f86e19005 [(24,.dc 0x7bdbf675755292f308952143e)]),(31,.s 0 0x20c42120001d0000 0xc670000200805 0x20c84220800128c1 [(24,.c 1 0x8420081000004 0xc430000150080 0x4042081152007),(25,.ds 0x1bd3300e [(45,.c 0 0x482000820c0800 0x88020000082804 0x20c0022082012003)]),(1,.dc 0x6f40e)]),(10,.s 0 0x8423a1021020c1 0x2044240300390006 0x20c8422200092443 [(24,.c 0 0xc438201000400 0x48442200002086 0x20c4012100112483)]),(0,.c 0 0x4421a003002080 0xc6502002d0004 0x20c84222001d2081),(61,.ds 0x1ee [(24,.dc 0x6d4c225c3d)])]
private def c4_22 : Cert := .ds 0x5b0bd [(12,.ds 0x1ad699945110519005 [(59,.s 1 0x403a000001001 0x944100a0081080 0x9002a1a0800005 [(51,.c 0 0x180180a0080080 0x808002000011004 0x8900081a0801005),(16,.c 0 0x144380a0001080 0x804010000011004 0x8300081a0800085)]),(60,.ds 0x1e6528fe [(37,.dc 0x19d4ad072fc9a0d417)]),(31,.ds 0x4b4fe [(41,.dc 0x5283e)])]),(59,.s 1 0x88400100190801 0x843a020880882 0x88000a3a0110087 [(50,.s 0 0x4420200890082 0x2040a200080805 0x82400a0c0110883 [(55,.c 0 0x8204082c0880000 0x4400200080086 0x8a40080c0000883)]),(30,.c 0 0x8004382c0880000 0x10402200090086 0x89000a1c0010883)]),(60,.s 0 0x44230380990000 0x2c200140100045 0x10680082e0090841 [(37,.s 1 0x2020880803 0x28200060180840 0x280023c0800007 [(50,.c 1 0x280000804 0x4000000980802 0x240022c0800047)]),(52,.ds 0x1a53f40e [(11,.dc 0x6716f29c5c)]),(1,.ds 0xe [(31,.c 2 0x4010060800006 0x60200080190044 0x6c030080890802)])]),(0,.ds 0x1a550806 [(29,.c 0 0xc06202a0110000 0x47a220000084 0xe801a080810081),(53,.c 0 0x44600280190080 0x24258000100004 0xe003a280890001),(31,.c 0 0x14610080190080 0x4c250040000004 0xd80220c0910001)]),(53,.ds 0x6b594 [(31,.c 0 0x606000a0190840 0x80462020880804 0xe4032080810082),(1,.c 0 0x20428020080840 0x84240120190804 0xe421a100910042)]),(31,.s 2 0x4c042000010086 0x700c0900044 0x404020e01908c2 [(45,.c 0 0x480200c0880800 0x88200000190804 0xd02020e0110082)]),(52,.ds 0x1a5 [(40,.dc 0x144434a62185f)])]
private def c4_23 : Cert := .s 0 0x1018438003040c80 0x808260041301844 0x38506002401d1442 [(37,.ds 0x12d27005 [(33,.dc 0x4305d),(32,.c 0 0x8080001431c0440 0x1010400142300084 0x38184020000414c2),(31,.dc 0x5c8fe33892)]),(32,.ds 0x14a410cc3083e [(55,.c 1 0x800040142001404 0x84001430c00c0 0x818048001201446),(51,.c 1 0x800040102101404 0x80081033400c0 0x2848040001291406)]),(55,.s 1 0x808200040081840 0x184580020c0c80 0x8106402c1241444 [(1,.s 1 0x8400083280804 0x8086480000c0c40 0x2800250083200406 [(30,.c 0 0x906000810c0c00 0x800048041280844 0x28900180c0000442)]),(0,.s 0 0x186002810c0480 0x8058243281004 0x20900180c2001481 [(59,.c 1 0x8000000c0001404 0x84182420c1080 0x28084002800c0405)])]),(31,.ds 0xfd [(0,.s 1 0x1010610042001080 0x8002300c1301004 0x1818400083250085 [(19,.c 0 0x10106000c2081080 0x808260040201004 0x3818020082000001),(42,.c 0 0x100200c3101080 0x2040050042101004 0x2058010080050081)]),(1,.s 0 0x86200c3000840 0x18460000350804 0x20500100c21d0002 [(59,.dc 0x778ca),(60,.dc 0x79d42310a621436)]),(61,.s 0 0x10182000831c08c0 0x848040041281804 0x38500300c2001080 [(46,.dc 0x7b9b669572518fd2949a21437),(16,.dc 0x5314221437)])]),(0,.ds 0x43005 [(19,.dc 0x5349c),(54,.dc 0x1ef6dd6a4f4f5334a22483e)])]
private def d4_0_ch0 : List (Nat × Nat × Cert) := [(63,0x8000000000000000,c4_0),(60,0x1000000000000000,c4_2),(21,0x40000200000,c4_5)]
private def d4_0_ch1 : List (Nat × Nat × Cert) := [(23,0x100000800000,c4_6),(53,0x20000000000000,c4_7),(55,0x80000000000000,c4_8),(59,0x800000000000000,c4_9),(28,0x2000010000000,c4_10),(61,0x2000000000000000,c4_11),(47,0x800004000000,.ds 0x5f9745293a454952147219c35 [(11,.ds 0x32 [(13,.ds 0x5349220c6e [(9,.c 2 0x80808a002200 0x21200152040 0x48928a050800)]),(16,.ds 0x83 [(22,.c 0 0x208421280008840 0x8428400410800 0x200808280400292)]),(18,.ds 0x92 [(41,.c 0 0x2000000ca4480c0 0xa0442400820 0x200820088008a22)])]),(13,.ds 0x6e [(9,.s 0 0x20008800b111041 0x200421202003000 0xca1208150601 [(31,.c 0 0x200c21002041200 0x200000083003040 0x880089150241)]),(10,.dc 0x8315407),(31,.c 0 0x20002008b101050 0x2008800020030a2 0x8c010881520c3)]),(10,.ds 0x56 [(1,.dc 0x19e5f526458cc2d4830d80d)]),(31,.ds 0 [(12,.dc 0x17231c64)])]),(13,0x400002000,c4_12),(16,0x2000010000,.ds 0x47883 [(22,.ds 0x2dc7a [(10,.dc 0x73d775b93a410b41c8570fc35),(39,.dc 0x5bd3a2cc87)]),(10,.ds 0x15407 [(39,.ds 0x13a [(45,.dc 0x16e1c83a)])]),(39,.ds 0x13a [(45,.dc 0x5bcca)])]),(10,0x80000400,.ds 0x11e15407 [(39,.ds 0x13a [(45,.dc 0x16e1c83a)])]),(35,0x800004000,.ds 0x4e91e [(18,.ds 0x92 [(24,.dc 0x17231407)])]),(18,0x8000040000,.c 0 0x2002002010412d2 0x2094a1200401820 0x962114b008a13)]
private def d4_0 : D1Cert := .o 0 0x2002002050052d2 0x2000803ca509020 0x94211ce10ca93 (d4_0_ch0 ++ d4_0_ch1)
private def d4_1 : D1Cert := .o 1 0x200a1000f24 0x4631929080808 0x2106210998000727 [(47,0x800000000000,c4_13),(51,0x8000020000000,c4_14),(6,0x108000000048,c4_15),(34,0x10000400000000,c4_16),(33,0x200000800,c4_17),(14,0x1000004000,.ds 0x5d0730ec23 [(18,.s 1 0x4210100004292 0x2004633100040001 0x20000220880043b7 [(42,.ds 0x15649c3b [(49,.c 2 0x2040008040125 0x210000042b6 0x50100044393)]),(49,.c 2 0x2022008000125 0x4010000442b6 0x232100004393)]),(23,.s 1 0x4210100004292 0x104671100800001 0x1004400880043b7 [(37,.ds 0x12e49c23 [(49,.c 2 0x2002008800125 0x4010000042b6 0x202100804393)]),(49,.c 2 0x2440008000125 0x210008042b6 0x650100004393)]),(37,.ds 0x1945cd6c4bd04374770fc0f [(4,.ds 0x12e3fc27 [(28,.dc 0x398450b406)]),(28,.dc 0xfd3984f1142d05406)]),(42,.s 1 0x4050100004212 0x4031180000524 0x2102040088004737 [(7,.ds 0x63c77158460fc16 [(28,.dc 0x3984505406)]),(28,.dc 0x3f4e71142d05407)]),(36,.s 0 0x42101880041b4 0x2106210100000003 0x2942001098000527 [(9,.dc 0x7b9c6638ff13c06)])]),(37,0x840042000000000,.s 2 0x2002088002724 0x20004028108c2092 0x2004200990800736 [(24,.s 0 0x4000901040690 0x2106002110002003 0x21020008980407a7 [(53,.s 2 0x4002089000134 0x21024020100400a3 0x2102000191000017 [(10,.ds 0x18a5d91b3145611823 [(32,.c 1 0x108000124 0x20402100000480 0x22002009000536)]),(35,.dc 0x5d51b)]),(46,.s 0 0x2102400011000013 0x402080002724 0x2106000998000727 [(18,.ds 0x17231092 [(4,.c 0 0x6000981000010 0x2004002108002020 0x2002400089040121)])])]),(0,.ds 0x7 [(4,.c 0 0x46008108c0410 0x824202080002020 0x2922000898802411),(35,.c 0 0x8204008808c0600 0x4020100820a4 0x2922002098002681),(53,.c 0 0x46020108c0480 0x824200080000024 0x2922002098800401)]),(53,.ds 0 [(56,.c 1 0x4200188000120 0x24602100880480 0x20002888800532)])]),(13,0x20000000002000,.s 0 0x21066101000c0083 0x4210900802610 0x2102000888800737 [(24,.s 0 0x4030901040690 0x2106010100002003 0x21020008880407a7 [(46,.s 0 0x400081040724 0x2102000001002003 0x2106010988000727 [(4,.s 0 0x2102400001000011 0x400000042520 0x2106010908040521 [(31,.c 0 0x4010081002010 0x2104010808000020 0x2100400888042101)])])]),(41,.s 0 0x200800c07a4 0x2102020000002003 0x2106200988000727 [(23,.ds 0x14a2e89c [(7,.c 0 0x6200980080080 0x104200108002004 0x102020088880105)])])]),(4,0x840090,.ds 0x17430cbb27023 [(18,.c 0 0x6210981000010 0x2004010108000020 0x2002400089040101)])]
private def d4_2 : D1Cert := .o 0 0x821a8431c9800 0x210a000411290802 0x210243b252009102 [(23,0x108000840000,c4_18),(42,0x42000210000,c4_19),(55,0x1080000000000000,.s 0 0x2100210b52001080 0xa200441087800 0x218a000391084d00 [(15,.s 1 0x8410910080880 0x80a600401088802 0x882010d91000582 [(33,.dc 0x779c66e58e50d1f434c415c3f)]),(36,.ds 0x7bdde6fd6e51122330c22680e [(32,.c 0 0x1042085580 0x2080000152003000 0x2982001111000502),(7,.c 1 0x800200050003800 0x82010081085880 0x8822010d1006500)]),(46,.s 0 0x2102400001085802 0x10d51082800 0x21820109d0001502 [(53,.c 1 0x80000080001d00 0x2000410910085800 0x2982010991000502),(59,.c 1 0x80400080080d00 0x410950086800 0x8820105d0003502)]),(53,.s 1 0x2100210310000002 0x2210903084880 0x2182000291084d02 [(12,.dc 0x41864)]),(1,.c 1 0x800101c2000500 0xa010d43084800 0x88a200491082d02),(59,.s 1 0x800010252003000 0xa010c42085880 0x88a000690082d00 [(32,.c 0 0x2100000152085080 0x80a000442003000 0x298a000110000500)])]),(10,0x80000400,.s 1 0x8421201080500 0x28210b4318a000 0x2263114000e592 [(34,.s 1 0x542100490 0x21014318c002 0x420601084592 [(56,.ds 0 [(54,.dc 0x6d827)]),(61,.ds 0 [(59,.dc 0x7783f)])]),(56,.ds 0 [(54,.s 0 0x68000942104490 0x100200143102002 0x168621201000502 [(15,.dc 0x6d59c5d94c431073107f1180d)])]),(61,.ds 0 [(59,.s 0 0x828000942104490 0x2000010142182002 0x2828431200080502 [(15,.dc 0x7759c5d14e431072707f1180d)])])]),(32,0x100000800,.s 1 0x2100000152101000 0x2000443185092 0x2102421510000192 [(15,.c 0 0x8420001080190 0x2108000501088000 0x2942420110008102),(51,.dc 0x19c334a51bc65),(13,.c 1 0x421102100100 0x2102000103181000 0x2102421000003192)]),(13,0x400002000,.ds 0x1b61ac670f822 [(59,.c 0 0x8431a02080180 0x2008400200182010 0x2902021000101112)]),(53,0x20000000000000,.s 1 0x430202001100 0x2000010803185010 0x2102420a10100192 [(45,.dc 0x1ed71d6c33ca40fc25)]),(54,0x840000000000000,.s 1 0x8621201000000 0x2102200811004092 0x210a421212109102 [(30,.dc 0x1753d0c6)]),(14,0x800004000,.c 0 0x210042105190 0x8631240001000 0x210a421212100102),(4,0x90,.dc 0x22)]
private def d4_3 : D1Cert := .o 0 0x8002a1631448c0 0x48441342390004 0xcc633a21095802 [(15,0x180000c000,c4_20),(13,0x400002000,c4_21),(23,0x100000800000,c4_22),(52,0x30000000000000,c4_23),(59,0x1800000000000000,.ds 0x1ee775423f4971905505406 [(32,.c 0 0x8084200421c1480 0x2080000142111004 0x288802a120010402),(29,.s 1 0x43a220001002 0x420222150081 0x80001a080151407 [(51,.c 0 0x808018002141480 0x800000a0101004 0x28880020a0050403)]),(1,.c 1 0x808420080000c04 0x843a0421c0800 0x80401a0c2010406),(50,.ds 0x194 [(30,.ds 0x5c94f4f4f5268922185f15c13 [(33,.ds 0x21c5e [(10,.c 0 0x4000200080480 0x800008240000004 0x288400a040010401)])])])]),(10,0x80000400,.ds 0x55 [(0,.ds 0x7b806 [(24,.dc 0x3083d),(29,.c 0 0x48438222000480 0x660220300004 0x20c8202000110401)]),(1,.ds 0x5280e [(55,.c 1 0x650142000404 0xc018143200040 0xc640020280406),(61,.ds 0x7b8c2 [(29,.c 0 0x8630102100440 0x2040050102210004 0x204842a020010402)])]),(61,.ds 0x1ee [(24,.dc 0x3083d),(29,.c 0 0x20c043a222010080 0x660320300004 0x20c8202100110440)])]),(0,0x3,.s 0 0x4001a2630c1080 0x84240221390004 0xcc632042111001 [(61,.s 2 0x405a062201004 0x4400003d0085 0x803a243111001 [(45,.c 0 0x482002421d1000 0x8062201084 0x20c802a220090081)])]),(61,0x2000000000000000,.ds 0x1ed [(45,.c 0 0x228062101880 0x80202202c0804 0x20c82022401d1000),(50,.c 0 0x208002a043101840 0x4040042341084 0x20c44022000d0880)])]
private def d4_4 : D1Cert := .o 0 0x48710042189818 0x8463201a80800 0x50031243a5908a [(55,0x1080000000000000,.s 1 0x808600000081c40 0x8418203a80882 0x800340241a0944b [(32,.ds 0x12641ccf24c65 [(24,.c 1 0x8401100000408 0x140141009000 0x854904004948a),(1,.c 1 0x8000142840400 0x541142088048 0x808548000ac0402)]),(31,.ds 0x15649cfd0d40e [(0,.c 1 0x8000100c3201000 0x650042089080 0x808241081a48001),(18,.ds 0x96 [(12,.dc 0x67d7351064)])]),(18,.ds 0x96 [(12,.c 0 0x90710000041080 0x800250001201000 0x898101001000049),(36,.c 0 0x100110420400ca 0x800250043200000 0x890300001040883)]),(36,.ds 0x127 [(1,.c 1 0x201040000440 0x350042880808 0x800149001280c42)])]),(59,0x840000000000000,.ds 0x1df4f483 [(10,.s 0 0x8511342188008 0x1001a142010082 0x81842920008049a [(0,.c 0 0x18438202080490 0x808403200090000 0x810121040108411)]),(31,.s 0 0x8431042889808 0x184020000d0882 0x8100100c214909a [(0,.c 0 0x104100c21c1090 0x800012042019000 0x818021080908011)]),(32,.c 1 0x100142109008 0x84211429d0010 0x1850b0000d908a),(0,.c 1 0x1001a042001080 0x84312428d1010 0x1850b2001d8081),(23,.c 0 0x8439200880808 0x808402040199800 0x81000124090909a)]),(39,0x108000840000,.s 0 0x208143109048 0x8641300390000 0x1840124209909a [(11,.c 0 0x84092020008c8 0x8640040318800 0x1024124090805a),(0,.c 0 0x18401201880490 0x8640200391000 0x10248042109491),(23,.dc 0x2f43a),(10,.ds 0x55 [(1,.c 0 0x8209142108448 0x10640140310000 0x1844100108044a)])]),(6,0x48,.s 0 0x84213c2188040 0x8402200091c00 0x100401c2309c12 [(40,.c 0 0x8411042109c40 0x102c2211000 0x18441280000c12)]),(32,0x100000800,.c 0 0x8421103180400 0x42142319000 0x18463040009492),(0,0x1,.s 0 0x610242199000 0x100420c2101490 0x18421280290491 [(24,.c 0 0x100100c1001490 0x8433240011000 0x18461280108491)]),(10,0x80000400,.c 0 0x8431203080480 0x8202241198000 0x10661040308412)]
private def d4_5 : D1Cert := .o 1 0x38163004800 0x8511342810018 0xc629a21015802 [(6,0xc0,.s 0 0x8429240809040 0x100c430b02010000 0x100415896200d850 [(31,.ds 0xfe1700d [(12,.c 0 0xc031800801050 0x1004450000011000 0x10084610a0004040)]),(10,.c 0 0x1004018942008440 0x8431342010000 0x100c561a20004412),(1,.dc 0x1700d)]),(0,0x3,.s 1 0x4210842001410 0x813924380d000 0xc621a01810411 [(42,.s 0 0x382e3005000 0x4040842801410 0xc001aa1814411 [(15,.dc 0x5307a)]),(31,.c 1 0x42000c0009000 0x4230823805010 0x84210e101c011),(29,.c 1 0x420a20800410 0x738222009000 0x8301800811411)]),(15,0xc000,.s 1 0xc220b01010000 0x8578221008800 0x4740920810c18 [(31,.c 0 0xc230801800818 0x1008460021010800 0x18046508a0008000)]),(31,0x80000000,.c 0 0x100c431802800808 0x808660040011800 0x18042508e3001010),(42,0x40000000000,.c 0 0x4038b23800010 0x60261011008 0xc041940801c18),(10,0x400,.dc 0x55)]
private def d4_6 : D1Cert := .o 0 0x2826300d088 0x4220b21140000 0xc601942149c08 [(23,0x100000800000,.c 0 0x4281e010c880 0x8421220800808 0xc201bc090900a),(31,0x80000400,.c 0 0x84210c3048808 0xc220801101800 0x42008e210d08a),(1,0x2,.c 0 0xc621900148808 0x8420042000800 0x4208963144002)]
private def d4_7 : D1Cert := .o 0 0x1142101801 0x4210000001c00 0x4210163184403 [(31,0x80000002,.dc 0x3f40f)]
private def d4_8 : D1Cert := .plain (.dc 0x176334c426856)
private def orbs_4 : List (Nat × Nat × D1Cert) := [(57,0xc600084000420000,d4_0),(27,0x180000c000000,d4_1),(8,0x2000010000300,d4_2),(2,0x2100000000000024,d4_3),(52,0x30000400002000,d4_4),(16,0x18c0042000210000,d4_5),(3,0x1080008400d8,d4_6),(36,0x180000c000,d4_7),(10,0x80000403,d4_8)]
set_option maxHeartbeats 8000000 in
private lemma modes_4_ok : checkModesOk5 l4_4 cands_4 modes_4 badCols_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_4_ok : checkVmCompatOk cands_4 0x0 0x3ff 0x7ffffc00 0xfffff80000000 0x380001c03 0x30001c0000e000 0x7c003e0001f001c 0xf8007c0003e000e0 0x18c184200c210000 0xe73e084470422324 0x2102108090840400 0x4a54a10925084949 0x94a942124a109292 compat_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_4_ok : checkCandsComplete l4_4 cands_4 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_4_ok : checkAutsOk5 l4_4 cands_4 auts_4 orbs_4 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_4_nodup : cands_4.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_4_ok : chkMode_4 0 (0xffffffffffffffff - (0xffffffffffffffff &&& foldOrbsD1 orbs_4 0)) 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_0_ch0_ok : checkD1OrbsG chkMode_4 compat_4 0 0x2002002050052d2 0x2000803ca509020 0x94211ce10ca93 (1 <<< 57) 0xb8abfebfdff5fef3 d4_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_0_ch1_ok : checkD1OrbsG chkMode_4 compat_4 0 0x2002002050052d2 0x2000803ca509020 0x94211ce10ca93 (1 <<< 57) 0x28abfabfdfd5fef3 d4_0_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb4_0_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 57) 0xb8abfebfdff5fef3 d4_0 = true := by
  unfold d4_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb4_0_ch0_ok ?_
  rw [show peelOrbsC 0xb8abfebfdff5fef3 d4_0_ch0 = 0x28abfabfdfd5fef3 by decide]
  exact orb4_0_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb4_1_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 27) 0x297ef7bfb18c6fff d4_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_2_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 8) 0x39ea77bfd3bdfc92 d4_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_3_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 2) 0x38fc77bfe3bdfcc3 d4_3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_4_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 52) 0x18c877b3c3bd9cdb d4_4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_5_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 16) 0x180c779be380dcdb d4_5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_6_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 3) 0xc729be394dc82 d4_6 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_7_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 36) 0x42101e3185c03 d4_7 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb4_8_ok : checkD1Cert chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 (1 <<< 10) 0xc630363180003 d4_8 = true := by decide
private lemma orbs_4_ok : checkOrbsG5 chkMode_4 compat_4 0 0xa42022718c800 0x4eb4e20001002 0xea109554a7803 0xffffffffffffffff orbs_4 = true := by
  unfold orbs_4
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xffffffffffffffff - (1 <<< 57)) &&& compat_4 57 = 0xb8abfebfdff5fef3 by decide]; exact orb4_0_ok
  rw [show 0xffffffffffffffff - (0xffffffffffffffff &&& 0xc600084000420000) = 0x39fff7bfffbdffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x39fff7bfffbdffff - (1 <<< 27)) &&& compat_4 27 = 0x297ef7bfb18c6fff by decide]; exact orb4_1_ok
  rw [show 0x39fff7bfffbdffff - (0x39fff7bfffbdffff &&& 0x180000c000000) = 0x39fe77bff3bdffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x39fe77bff3bdffff - (1 <<< 8)) &&& compat_4 8 = 0x39ea77bfd3bdfc92 by decide]; exact orb4_2_ok
  rw [show 0x39fe77bff3bdffff - (0x39fe77bff3bdffff &&& 0x2000010000300) = 0x39fc77bfe3bdfcff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x39fc77bfe3bdfcff - (1 <<< 2)) &&& compat_4 2 = 0x38fc77bfe3bdfcc3 by decide]; exact orb4_3_ok
  rw [show 0x39fc77bfe3bdfcff - (0x39fc77bfe3bdfcff &&& 0x2100000000000024) = 0x18fc77bfe3bdfcdb by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18fc77bfe3bdfcdb - (1 <<< 52)) &&& compat_4 52 = 0x18c877b3c3bd9cdb by decide]; exact orb4_4_ok
  rw [show 0x18fc77bfe3bdfcdb - (0x18fc77bfe3bdfcdb &&& 0x30000400002000) = 0x18cc77bbe3bddcdb by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x18cc77bbe3bddcdb - (1 <<< 16)) &&& compat_4 16 = 0x180c779be380dcdb by decide]; exact orb4_5_ok
  rw [show 0x18cc77bbe3bddcdb - (0x18cc77bbe3bddcdb &&& 0x18c0042000210000) = 0xc739be39cdcdb by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xc739be39cdcdb - (1 <<< 3)) &&& compat_4 3 = 0xc729be394dc82 by decide]; exact orb4_6_ok
  rw [show 0xc739be39cdcdb - (0xc739be39cdcdb &&& 0x1080008400d8) = 0xc631be318dc03 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xc631be318dc03 - (1 <<< 36)) &&& compat_4 36 = 0x42101e3185c03 by decide]; exact orb4_7_ok
  rw [show 0xc631be318dc03 - (0xc631be318dc03 &&& 0x180000c000) = 0xc6303e3181c03 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0xc6303e3181c03 - (1 <<< 10)) &&& compat_4 10 = 0xc630363180003 by decide]; exact orb4_8_ok
  rw [show 0xc6303e3181c03 - (0xc6303e3181c03 &&& 0x80000403) = 0xc630363181800 by decide]
  rfl
private lemma solve_cls_4 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_4)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_4_ok vm_4_ok comp_4_ok auts_4_ok cands_4_nodup
    root_4_ok orbs_4_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw0 hd4 hp34
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero (by rw [hd4]; decide))
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw0
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd4
  have hp := (hasP34_iff_of_masks hcid hL4_eq).mp hp34
  have hcase : cid = 3 ∨ cid = 4 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 0 && maskDisjOrd (n45TargetMasks c) == 4 && maskHasP34 (n45TargetMasks c)) ||
      ([3, 4] : List Nat).contains c) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hd, hp, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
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
  · exact False.elim (solve_cls_3 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)
  · exact False.elim (solve_cls_4 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
