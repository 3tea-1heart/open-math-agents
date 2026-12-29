import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H4.R1.H1.R1.H2`
(isomorphism classes `['15b']`) via finite orbit-reduced 7-coloring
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

private def l4_15b : List Nat := [0xf,0x71,0x381,0x492,0x524]
private def cands_15b : List Nat := [0xc01,0x1401,0x1801,0x222,0x822,0x1022,0x142,0x242,0x842,0x1042,0x902,0x1102,0xa02,0x1202,0x1802,0x214,0x814,0x1014,0xc4,0x244,0x844,0x1044,0x884,0x1084,0xa04,0x1204,0x1804,0x118,0x218,0x818,0x1018,0xa8,0x228,0x828,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0x910,0x1110,0xa10,0x1210,0x1810,0x8a0,0x10a0,0xa20,0x1220,0x1820,0x8c0,0x10c0,0x940,0x1140,0x640,0xa40,0x1240,0xc40,0x1440,0x1840,0x1880,0x1900,0xe00,0x1600,0x1a00,0x1c00]
private def compat_15b (i : Nat) : Nat := (if i < 38 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xdeffffefffffffffff8 else 0xbdffffdfffffffffff8) else (if i < 3 then 0x63fef7bfffffbffbff8 else 0x1ffff3fffffeffffcf47)) else (if i < 6 then (if i < 5 then 0x1fffeafffffdffffaac7 else 0x1fffe5fffffbffff95c7) else (if i < 7 then 0x1ffe7fffffeffffff03f else (if i < 8 then 0x1ff1ffffffdffff7cc37 else 0x1fab5fffff7fffefa82f)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x1f96bffffeffffdf941f else 0x1eff7ff7f7ffffffa2af) else (if i < 12 then 0x1efeffefefffffff919f else (if i < 13 then 0x15fbfbdfbffffeff8a67 else 0x13f7f7bf7ffffdff8557))) else (if i < 16 then (if i < 15 then 0x63fef7bfffffbff80cb else 0x1fffff9fffffecf47fff) else (if i < 17 then 0x1fffff57ffffdaac7fff else (if i < 18 then 0x1fffff2fffffb95c7fff else 0x1fff9ffffff7ff03ffff))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x1ff1ffffffdffcc37f7f else 0x1fab5fffff7ffa82feff) else (if i < 22 then 0x1f96bffffefff941fdff else 0x1f7fdefffdfffa2affff)) else (if i < 25 then (if i < 24 then 0x1f7fbdfffbfff919ffff else 0x15fbfbdfbffff8a66fff) else (if i < 26 then 0x13f7f7bf7ffff8555fff else (if i < 27 then 0x63fef7bfffff80cbffb else 0x1fffffe7e7ef87ffffff)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x1fffff9f1fde87ff7fff else 0x1fffff52b57d87feffff) else (if i < 31 then 0x1fffff296afb87fdffff else (if i < 32 then 0x1ffffcfff9f07fffffff else 0x1ffff3ff1fd86ffffff7))) else (if i < 35 then (if i < 34 then 0x1fffeafab5785fffffef else 0x1fffe5f96af83fffffdf) else (if i < 36 then 0x1fff9ffff8077ffbffff else (if i < 37 then 0x1ffe7fffe607f7ffffbf else 0x1ff1ffff1e06eff7ff7f)))))) else (if i < 57 then (if i < 47 then (if i < 42 then (if i < 40 then (if i < 39 then 0x1fcdfffcde07ffffffff else 0x1fab5ffab405dfeffeff) else (if i < 41 then 0x1f96bff96a03bfdffdff else 0x1f7fdefab1755fbfffff)) else (if i < 44 then (if i < 43 then 0x1f7fbdf968f33f7fffff else 0x1eff7ff2a56dd7fffbff) else (if i < 45 then 0x1efeffe962ebb7fff7ff else (if i < 46 then 0x19fdfffc1f9eefffffff else 0x15fbfbda155cceffefff)))) else (if i < 52 then (if i < 49 then (if i < 48 then 0x13f7f7b90adaadffdfff else 0xdeffff8953ddffffffe) else (if i < 50 then 0xbdffff84abbbffffffd else (if i < 51 then 0x63fef7820799bffbffb else 0x1eff7f47f7ffd7fefbff))) else (if i < 54 then (if i < 53 then 0x1efeff27efffb7fdf7ff else 0x15fbfb17bfffcefe6fff) else (if i < 55 then 0x13f7f70f7fffadfd5fff else (if i < 56 then 0x63fef03ffff9bfcbffb else 0x1f7fc8fffdfd7fbfffef))))) else (if i < 67 then (if i < 62 then (if i < 59 then (if i < 58 then 0x1f7fa4fffbfb7f7fffdf else 0x15fbe2dfbffcfeffefe7) else (if i < 60 then 0x13f7e1bf7ffafdffdfd7 else (if i < 61 then 0x63fe07bfff9fbffbfcb else 0x1f2b1efffd77ffabfeff))) else (if i < 64 then (if i < 63 then 0x1f169dfffaf7ff5bfdff else 0x1eaa5ff7f76fffeffabf) else (if i < 65 then 0x1e963fefeeefffdff5bf else (if i < 66 then 0x19c1ffffdf9ffff7ff7f else 0x15a15bdfbf5ffee7ee7f)))) else (if i < 72 then (if i < 69 then (if i < 68 then 0x1390b7bf7edffdd7dd7f else 0xd895ffeff3fffeffefe) else (if i < 70 then 0xb84bffdfebfffdffdfd else (if i < 71 then 0x6020f7bfe7ffbcfbcfb else 0x63f8c7bf9fffb3fbffb))) else (if i < 74 then (if i < 73 then 0x63e6f63e7fffbffb3fb else 0x1e9fbde9ffffeffeffe) else (if i < 75 then 0x1d5f7bd5ffffdffdffd else (if i < 76 then 0x33e31b3ffff8ff8ffb else 0xfef78fffffbffbff8)))))))
private def modes_15b : List (List Nat) := [[0,1,2,3,4]]
private def badCols_15b : List (List Nat) := [[0x7ffffffffffff,0x7ffff801fff83f83ff,0xf8fef78fe399bccbccf,0x16b263fb2648f8c7fffb,0x17339f1b38578fff8c7b,0x0,0x0]]
private def auts_15b : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,2,1,3,5,4,6,8,7,9,10,11,12],[0,2,1,3,5,4,6,8,7,9,10,12,11],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,2,3,7,8,9,4,5,6,10,12,11],[0,2,1,3,8,7,9,5,4,6,10,11,12],[0,2,1,3,8,7,9,5,4,6,10,12,11],[0,4,5,6,1,2,3,7,8,9,10,11,12],[0,4,5,6,1,2,3,7,8,9,10,12,11],[0,5,4,6,2,1,3,8,7,9,10,11,12],[0,5,4,6,2,1,3,8,7,9,10,12,11],[0,4,5,6,7,8,9,1,2,3,10,11,12],[0,4,5,6,7,8,9,1,2,3,10,12,11],[0,5,4,6,8,7,9,2,1,3,10,11,12],[0,5,4,6,8,7,9,2,1,3,10,12,11],[0,7,8,9,1,2,3,4,5,6,10,11,12],[0,7,8,9,1,2,3,4,5,6,10,12,11],[0,8,7,9,2,1,3,5,4,6,10,11,12],[0,8,7,9,2,1,3,5,4,6,10,12,11],[0,7,8,9,4,5,6,1,2,3,10,11,12],[0,7,8,9,4,5,6,1,2,3,10,12,11],[0,8,7,9,5,4,6,2,1,3,10,11,12],[0,8,7,9,5,4,6,2,1,3,10,12,11]]
private def chkMode_15b (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x7 0x7ff8 0x7ff8000 0x7fffff8000000 0xf8000078038000 0x1f00000780000038 0x7fe00001f8003c03c0 0x806300060880c40000 0x1018018181008000c40 0xe0e0c60e0211308b088 0x16320003204000000003 0x1bd4b5ad4a8225515515 0x1de95ad6950446a26a26 badCols_15b m U b0 b1 b2
private def c15b_0 : Cert := .ds 0x52 [(0,.s 0 0x1400000242840409 0x1420000285118200 0x20200200c1048209 [(56,.dc 0x971dc4b487),(57,.ds 0x25c949a953d0f3d4c4 [(37,.ds 0x12e [(18,.c 0 0x4000000002046040409 0x200002205018200 0x200020041058009),(3,.ds 0x14d4b10b3d8d731ca721c4b [(75,.dc 0x25d),(15,.dc 0)])])]),(37,.ds 0x12c [(58,.dc 0x1e975cfe3dc971f84d),(33,.ds 0x9490b3d4d42f887 [(20,.dc 0x945ad43cf32e84d)])])]),(48,.s 0 0x8000020000087818604 0x800200100004414000c 0x20200020c1158208 [(59,.dc 0x7a5df4b0f512c0e),(57,.c 0 0x400200000200614040e 0x201002005018204 0x220000004115800a),(74,.c 0 0x400000100200084040c 0x20002085118204 0x20210000c1858208),(1,.dc 0xc412c0e)]),(74,.s 0 0x220002085818404 0x101400002244140004 0x1620020281058200 [(3,.ds 0x7901f [(33,.s 0 0x10200000204490040c 0x200002205018204 0x102220000041118008 [(18,.dc 0x94a21725af4b50c34c9613c15)])])]),(1,.s 0 0x8001d00020282808402 0x8003c00000044150008 0x21200202c004820a [(24,.c 0 0x200000000184040a 0x1001000202c1000200 0x210002228004020a),(37,.ds 0x6a52d29c4b [(26,.s 0 0x420002004040402 0x100022284008200 0x25200200c0048002 [(73,.dc 0x1ef77dc65390e3f8971f81f),(3,.dc 0x2237b9a943cf31341e)]),(68,.dc 0x25d765d76b52c)])]),(18,.ds 0x97 [(24,.c 0 0x800000001040408 0x1000000202c1000200 0x80002228004020c),(3,.c 0 0x100000204404040c 0x1100022286018204 0x80001200202c2048008)]),(3,.s 0 0x10300000204690040c 0x1200002285018204 0x1022000200c1118008 [(56,.dc 0x71d2d310a420c15)])]
private def c15b_1 : Cert := .s 0 0x10011010a2286808204 0xb001420002005111004 0xa0025200202c1009200 [(71,.s 0 0x6000020080083101400 0x401000240140218 0x28004200020c1041018 [(16,.ds 0x4308319c06 [(48,.dc 0x9452c2180e),(1,.dc 0x925fc7715c438cc1880e)]),(51,.s 0 0x2000401000041141018 0x100000000283108201 0x9004000020c2049019 [(1,.dc 0x22343cf3330a313c0e)]),(0,.ds 0xce3107e19c06 [(53,.dc 0x1fc771a9)]),(15,.dc 0x925fc7707e19c0e),(1,.dc 0x925fc7700e)]),(76,.ds 0x98c52 [(22,.s 0 0x400080242401018 0x10000000080282008400 0x4200000c0009618 [(37,.ds 0x12f [(15,.s 0 0x2280408200 0x8a08082040000410 0x8a08080280009600 [(58,.dc 0x7f9d47392d1584f),(3,.c 0 0x82040400408 0x10000000002280008000 0x2c0408208)]),(31,.s 0 0x8028080082400200 0x10008000080042000018 0x10000028002080000208 [(10,.dc 0x6b52c3fcca2d8521341e),(12,.dc 0x2617719f1984f)])])]),(16,.ds 0x2617f1dc2fc9709c1f [(57,.c 0 0x400080242041418 0x10000000082202010200 0x10002400022040040018),(37,.ds 0 [(59,.s 0 0x10000000082000800410 0x1000a0280010200 0x1000222c0801410 [(18,.dc 0x985fc7715a4b4f625866)]),(63,.c 0 0x10000400002000841018 0x100022282010200 0x5000202c2841018)])]),(20,.c 0 0xc00080042901418 0x10000900020280108200 0x5000222c0009218),(4,.dc 0x2676b94d3ccc625c23),(3,.ds 0x25c1f [(24,.c 0 0x2000080041840408 0x10000100020281000200 0x21000222c0040208),(53,.dc 0x7b9c76b54f43cff3d8961341e)]),(18,.ds 0x97 [(24,.dc 0x1c75794f43cff308961584f)])]),(22,.s 0 0x5101000002082408005 0x1009a09082200000604 0x108a080800c2009401 [(4,.s 0 0x4000820080082408200 0x2100a01080042000011 0xa100221000080008205 [(1,.ds 0x971ad6095a4b8ff2d87f1340e [(73,.dc 0x9295c)]),(37,.ds 0x12d [(75,.dc 0x899ce57d2c13c06)])]),(3,.ds 0x7c0f [(10,.dc 0x25d885c96b4f7328b71480e),(57,.ds 0x1c9 [(75,.c 0 0x200040000b 0x100001082240008200 0x800000108020000820b)])]),(1,.ds 0xe [(25,.s 0 0x1001400082000400402 0x109401000282000200 0x1080000020c2401002 [(73,.dc 0x19f)]),(68,.c 0 0x9001c00082000400402 0x8101e00000280008200 0x1002000020c0409002)])]),(4,.s 0 0x10000010a2087110006 0xf000000002044040014 0xe000020000081150202 [(0,.ds 0x945ce2fc07 [(75,.s 0 0x8000080080908201 0x8208002040110010 0x2208022080018201 [(18,.dc 0x975f9725995292c3fc961fc4f)]),(51,.s 0 0x85908201 0x4002800020047100010 0x4002800022082008201 [(18,.dc 0x14a32897)]),(15,.dc 0x14d2e8a71f806)]),(51,.ds 0x534ba [(61,.dc 0x97251929cf67d2f330c41f816),(68,.dc 0x25a9499f2fc7e),(15,.dc 0x976569294f3fc961fc4f)]),(23,.c 0 0x1000021082081818006 0x110a800002040100014 0x10a820020081118202),(15,.ds 0x96a52929ef6195e538a71f80f [(31,.ds 0x25c95de96095a4b44e [(73,.dc 0x926427f9ef77d2c1340e)])]),(57,.ds 0 [(61,.dc 0x96a56925ed6a58757cd23084f)])]),(51,.ds 0x223 [(0,.s 0 0xc000000000087108201 0x1400000245141008 0x24000200c0049209 [(56,.c 0 0x8000000002005841009 0x100002046108000 0x100000002848209),(23,.ds 0x972517bdd42e8a71884d [(37,.ds 0x12e [(31,.dc 0x4b44e),(15,.ds 0x791df53d2d430f328c4e [(75,.dc 0)])])]),(37,.ds 0x12c [(24,.dc 0x95de453d0f3fcf53089612c1e),(20,.ds 0x790a3 [(33,.dc 0x43cf31fc6513c1e)])])]),(74,.ds 0 [(57,.c 0 0x4000400020045141008 0x102001000205108200 0x10240000204004900c),(18,.dc 0x60cc225c1f),(3,.c 0 0x102001000041900008 0x1100020285108200 0x1021000222c000820c)]),(3,.s 0 0x800100800200784000c 0x1101022284008206 0x21080200c084800a [(20,.dc 0x9758243cf32e8a313c0e)]),(18,.dc 0x969833dcd2308971340e),(1,.ds 0x534f31340e [(61,.dc 0x60d0b3d4d23184b)])]),(10,c15b_0),(74,.s 0 0x510a0000a200410000c 0x1000221002285018204 0x10a2200000c1119008 [(0,.ds 0xbe25806 [(20,.s 0 0x1000200002080809001 0x50000000a2240100000 0x40002200a0280008201 [(3,.c 0 0x50010000a2000800009 0x10011000022c0108000 0x100000280808209)]),(61,.ds 0x1ed [(12,.c 0 0x200080280809001 0x1001000082204010200 0x10012000020c4008001)]),(63,.ds 0x1fc [(26,.dc 0x1ff6b4f6),(37,.ds 0x12e [(3,.ds 0x95df9791c971d4f4b10f30883 [(15,.dc 0x251),(53,.dc 0x2527fda9)]),(18,.s 0 0x1000002001041001 0x4001100022280010200 0x40001000202c0040001 [(58,.dc 0x949ff),(53,.dc 0x949ff),(15,.dc 0x25125c7e)])])])]),(18,.ds 0x96 [(63,.ds 0x1f9791d6 [(56,.dc 0x945fc4b4f6348c219815)]),(68,.ds 0x221791d6 [(56,.dc 0x9464288cf31984d)])]),(23,.ds 0xbe [(20,.c 0 0x100140108200080100c 0x10011000222c0108004 0x520020280009208),(61,.dc 0x7b466)])]),(0,.s 0 0x9008000080001841009 0x10081000a0284118200 0x21000202c0848209 [(25,.s 0 0x16000a0282000001 0x3400000240150208 0x22200000c0141009 [(56,.dc 0x2447f12e),(37,.ds 0x12e [(31,.dc 0x2447a5d74b0a319c4d)])]),(53,.ds 0x1e47795a4b0f3350ba [(63,.dc 0x1f9765ad2f84d)]),(57,.ds 0x1f957d2c [(58,.dc 0x75d5a528971f84e)]),(37,.ds 0x12c [(43,.ds 0x15f [(56,.dc 0x975de7055a3ccd431cba21c65),(31,.dc 0x2593f8bf25c7e1381f)]),(63,.ds 0x7e5e4 [(58,.dc 0x75d4a3f8d42fc971f84b)])])]),(18,.ds 0x97 [(24,.dc 0x18357cc207c0f),(3,.s 0 0x10010010a204204000c 0x1001100002284018204 0x80001200002c0048208 [(73,.dc 0x9295e53cf5350cf12c0e),(1,.dc 0x7190e3f8f7350971f84b07c0e)]),(1,.dc 0x5286512c0e)]),(1,.s 0 0xb001421082007801000 0x1001100022284018202 0xa0025200202c1009002 [(20,.s 0 0x10001010a2282808002 0xb000420002040101000 0xa000520020280009202 [(3,.c 0 0x100100108200280000a 0x10011000222c0108200 0x800010002028000820a)]),(3,.ds 0x249899fe6a41e [(24,.dc 0x22160d5e308be),(75,.c 0 0x10a2280808002 0x10a000002040010208 0x810a0000202c000800a)])]),(3,.s 0 0x1001200082087818004 0x110900100224410020c 0x10a2000200c1118008 [(56,.c 0 0xb008001080006800008 0x8100020000047118200 0x100802008200101820c)])]
private def c15b_2 : Cert := .s 0 0x4002003002006c40006 0x100400002404100204 0x4802406060000440202 [(76,.s 0 0x400140480d00000 0x10002440100002028000 0x2040060482128200 [(18,.ds 0x1523fc96 [(37,.ds 0x989d6599554b04b [(34,.dc 0x1d76d94e4b514338972387e)])]),(37,.ds 0x1524b8b6 [(31,.c 0 0x2440100002c28000 0x408100080100200 0x2048002082028200),(34,.c 0 0x2440020002c28000 0x10000400002400100000 0x10002040022002028200),(20,.dc 0x2676d92f338a32387e)])]),(17,.ds 0x60d622988b [(34,.c 0 0x800400022000400007 0x102401000400160000 0x2000002400140207),(31,.c 0 0x406100080000201 0x4102401000000560002 0x4802000002080540207),(0,.c 0 0x800604062000000001 0x2402100000560000 0x2202102000540201)]),(0,.s 0 0x400100086808201 0x4002446100400540000 0x4802040060080548201 [(37,.ds 0x12d [(42,.dc 0x5584b),(41,.ds 0x6d94f28c961fc4f [(74,.dc 0x949d75994a4b0d42fc971f84d)])])]),(44,.s 0 0x400120086808200 0x4102401100000540002 0x4802000022080548206 [(54,.ds 0x1b7 [(1,.s 0 0x400102004440002 0x100041002084100200 0x902440020080140002 [(23,.dc 0x7bdd4609645392d3f8ba)])])]),(54,.ds 0x1b6 [(49,.dc 0x8e9ed759b553cff348b2),(31,.c 0 0x800400000004d40002 0x40d000080000200 0x8002080140206),(1,.c 0 0x800400000404d40002 0x209002400100200 0x60c062000040002)]),(31,.s 0 0x400000086808200 0x2407000000540002 0x802000002080548206 [(68,.c 0 0x800402002004c40006 0x100000002082008204 0x100406000082048002)]),(15,.s 0 0x800406040404808000 0x4102401000000540002 0x4002006060400548202 [(2,.dc 0x18f619525392d44ca313815),(37,.s 0 0x100206042404008000 0x401002004840200 0x902600020400848000 [(22,.dc 0x655552c80f),(20,.dc 0x949d173d9f655554bd142900e),(1,.c 0 0x800400002004840002 0x102001002400008200 0x102404060400048002)])])]
private def c15b_3 : Cert := .s 0 0x4021c0402818400 0x11900485000004020004 0x11800086160424018204 [(51,c15b_2),(22,.s 0 0x50080061c0400408000 0x11080410800a2020201 0x1000c6142482028005 [(76,.ds 0x98dce5895e450ed3787f15c4d [(42,.c 0 0x84400c0002028400 0x410000028400200 0x805008200a428000),(37,.ds 0x7fd2c [(34,.c 0 0x8040082002428400 0x410002408000000 0x845008002a028600)])]),(1,.ds 0x19258952378b61fc0e [(34,.dc 0x9095a45052),(10,.ds 0x19459052 [(57,.ds 0x221759955892c2c857 [(52,.dc 0x1d469d2f328b71f852)])]),(57,.ds 0x885f97599461d6457cb2 [(52,.dc 0x751a7655825692f3b4ca2dc7e)])]),(27,.ds 0x899ff739956292c3787f15c06 [(34,.c 0 0x1108041000402028401 0x4008000000408400200 0x41000c100200a428005),(42,.c 0 0x1108041040002028401 0x5008000000008400200 0x41000c100200a428005)]),(57,.dc 0x7f9ce6518a59056),(10,.dc 0x19459056)]),(20,.s 0 0x4000006140400900402 0x451a0422028200 0x48000c30a2002128006 [(76,.s 0 0x10000040100482128400 0x200180428900200 0x2400e00aa828400 [(37,.ds 0x12d [(42,.dc 0x985d769d5e5492c3b4a31484d),(41,.ds 0x14e [(10,.ds 0x57 [(27,.dc 0x2665352c378a31484d)])])])]),(72,.s 0 0x5000002002002900002 0x10002010424a0008201 0x4000242060480108003 [(17,.dc 0x9498a3b4de29c8b13406),(27,.c 0 0x1000201042082808001 0x1000402002408100002 0x600060088008203)]),(57,.ds 0x949ce628de [(1,.ds 0x759c9649835694a29057 [(52,.dc 0x1d173d956092f3b4ca1f856)]),(0,.ds 0x57007 [(41,.dc 0x29006)])]),(0,.s 0 0x400100082808601 0x4000402180428100000 0x48000040e00a8008201 [(17,.ds 0x7458a549142908b [(37,.ds 0x949554b84f [(31,.dc 0x1945712d3aca72384b)])]),(37,.ds 0x1524b4cf [(50,.dc 0x25175da74b0ca),(41,.dc 0x25275d664b0ca2fc4d)])]),(27,.ds 0x1833fcde [(49,.c 0 0x40022082828404 0x402002008100004 0x440020088028200)]),(31,.dc 0x60d5a3fcca)]),(52,.s 0 0x4008001082086800406 0x402002024050204 0x4808406060080040402 [(76,.c 0 0x2000c2482818400 0x10000410002000040000 0x6100604a0058200),(34,.ds 0x1161f80f [(0,.dc 0x2517e5a714806),(74,.dc 0x252899ed745872fc52)]),(57,.ds 0x949ce618ed1f85203c06 [(63,.ds 0x95dfc745926094a4b4eb33015 [(26,.dc 0x949f975dc969d8a60d4d4b00e)])]),(0,.ds 0x7e14806 [(63,.dc 0x2527fdd1628ff33cbe2587f),(74,.dc 0x948bf)]),(15,.dc 0x89dff7b9d1639833fc961fc52)]),(27,.s 0 0x100040404000c840406 0x11100005000004018205 0x10900481002008048003 [(17,.s 0 0x11800404000008040007 0x100601040480020400 0x200060488040607 [(49,.c 0 0x1000002002080020405 0x1000400002008040204 0x802400020088060001),(37,.ds 0x2447592c05007 [(10,.ds 0 [(0,.ds 0x2528f5ed7445213806 [(50,.dc 0x195),(18,.dc 0x97)])])])]),(49,.ds 0x628ff33cbe [(41,.c 0 0x1000042002002008405 0x100048000200c850004 0x44002000a848201),(57,.ds 0x1cf [(25,.dc 0x885d7739bb63d2c3289713406)])]),(41,.ds 0x94a216d54a4b0ca2f80f [(10,.ds 0x26695a27745cf535172e80e [(55,.c 0 0x100200002402808401 0x4000080002008040002 0x4100200020408048203)]),(34,.ds 0x117 [(76,.dc 0x985ff),(1,.dc 0x6edb1534d22e8871340e)])]),(25,.s 0 0x1000040000000a040403 0x601040480010200 0x10800284040488050007 [(72,.dc 0x24489ded745824b083),(37,.ds 0x12d [(50,.dc 0x75dce4b0fe37c9720c0f)])]),(34,.ds 0x117 [(76,.dc 0x2622f857),(48,.dc 0x60857)]),(57,.ds 0x1cf [(76,.dc 0x98857)]),(31,.ds 0xff [(48,.dc 0x60857)])]),(0,.ds 0x1ce590fe20c06 [(49,.ds 0x62d2f [(17,.c 0 0x1000000082080020401 0x402002020040200 0x802402020080060001),(18,.ds 0x1c96d896 [(15,.dc 0x90a3d75dbb63d2c3acd425c4e),(31,.c 0 0x1008042080000040401 0x10080000800a6010200 0x8000c0002086040001)])]),(18,.ds 0x34c97 [(71,.dc 0x23d75db64b5143acce2384b),(37,.s 0 0x5000000182406040401 0x10080400020a4038200 0x8044160480068001 [(55,.dc 0x1cf6f55752857),(57,.dc 0x1f975db659c972387e)])]),(37,.ds 0x12f [(50,.dc 0x19323c87)])]),(1,.s 0 0x400180006840402 0x6011404a0018200 0x8002040e0480058402 [(55,.ds 0x6f52d [(41,.dc 0x75dc9539142fc971f852)]),(72,.dc 0x244759824b0ed22c4d),(17,.c 0 0x404182000040002 0x108201042480020400 0x86000604a0040602),(37,.ds 0x7595a5552c35052 [(44,.ds 0x167 [(57,.dc 0x1ed725b5),(31,.dc 0x1d73f8972187e)])])]),(57,.s 0 0x50000450a0006028404 0x1000406100024050204 0x4c31a2000068000 [(76,.dc 0x2627f9ed5352c33856),(61,.s 0 0x4002440180002028400 0x1000487102004000004 0x10020c0002026028204 [(16,.c 0 0x1000205180002000400 0x1000406100000010200 0x603002000000004)])]),(31,.ds 0x590fe [(49,.c 0 0x1000000082086838404 0x1000402002024040204 0x800482000080078000),(18,.s 0 0x5000400182006040404 0x10000010020a4038204 0x800484100080078000 [(76,.dc 0x1ff6d483)]),(37,.dc 0x6f5954bc4e)]),(18,.ds 0x97 [(26,.c 0 0x4108040082004008400 0x3102424040200 0x108042160400048000),(71,.dc 0x94a3d8858f59d2d45ceb2384b),(37,.s 0 0x11000486140000040404 0x4011a0022038200 0x110000850a2002068004 [(34,.ds 0x98a426f51615815 [(74,.c 0 0x1108001082400008004 0x5000080002000070404 0x4108000020420048600)]),(74,.c 0 0x100405160000028000 0x4000400180020050600 0x4100081082000068404)])]),(37,.ds 0x12f [(50,.dc 0x65887)])]
private def c15b_4 : Cert := .s 0 0x1000100042004809600 0x13100003002404100001 0x1a100185000000008205 [(43,.ds 0x24a77dc157c9707c06 [(76,.dc 0x98d2d450a4),(74,.dc 0x223698961fc4f07814),(1,.ds 0x88c0f [(59,.dc 0x249885c64b4a412c0e)]),(68,.dc 0x221779c7578961fc4f07814)]),(44,.ds 0x24a88d6225c1f [(1,.ds 0x22167d834b4ef2fca412c0e [(75,.ds 0x969fe705643ac56 [(68,.c 0 0x800202084040a 0x100000102000008200 0x810000810002004800a)]),(10,.ds 0x3ac57 [(3,.dc 0x925c759cba2587f1481e)])]),(10,.ds 0x98e59925df60d644b4a4 [(26,.c 0 0x4000801002000040409 0x100102004008000 0x901100020048209),(29,.c 0 0x80000200084040d 0x100100102000108004 0x900100020048209)]),(29,.s 0 0x1e100000100004108001 0x24941208 0x10000010200084900d [(59,.dc 0x93dfc770d2),(63,.c 0 0xa00000000200084100d 0x10000100102004008004 0x100100020848209)]),(23,.c 0 0xa000000100000901009 0x10100101100000108200 0x18000200080820d)]),(29,.s 0 0x8902040400909402 0x19008800000424100204 0x19000102002004008006 [(74,.c 0 0x100001004200084140d 0x1108000002404108004 0x108010000420048209),(0,.ds 0x9664169c9707c07 [(26,.c 0 0x800002000041409 0x8002042404008000 0x8802040420048209)]),(18,.s 0 0xb008002042404009400 0x1110000000200404000e 0x1000800204042004860e [(59,.c 0 0x1000102042000009406 0x13000010002004040004 0x2000110000020048202)]),(3,.c 0 0x1b008000002004008406 0x110000204240490000c 0x10800004002080860a)]),(27,.ds 0xdf [(48,.ds 0x18329c9707c0f [(34,.c 0 0x100000000200c94140e 0x1008001002404008204 0x800808000040814800a)]),(1,.ds 0x8849707c0f [(73,.ds 0x24a [(10,.c 0 0x80004040894040a 0x984000404008200 0x10000200814820a)])]),(18,.ds 0x22362897 [(3,.ds 0x1f [(73,.c 0 0x300000000200c04000c 0x1008002042404008604 0x8086040408048408)])]),(3,.ds 0x1f [(73,.c 0 0x100800004000c900408 0x1008106000400008200 0x18000200c10820c)])]),(1,.ds 0x88c9707c0f [(73,.s 0 0x2008800040400908402 0x100888c000404140008 0x100000800000004860a [(37,.ds 0x12f [(18,.ds 0x911fe77dbd6552c3504b [(34,.dc 0x117)]),(3,.c 0 0x100800804200480040a 0x1000100002404108200 0x818c00000000820a)])]),(52,.ds 0x885a760ca712c0e [(34,.dc 0x2277fdc168517298961fc1e)]),(48,.ds 0x60ca7 [(34,.s 0 0x9008000000404108402 0x1000400941208 0x808000200084940a [(51,.c 0 0x100200494000a 0x100002404008200 0x800010000000014920a)])])]),(52,.ds 0x1a7 [(76,.dc 0x985fc7712d25c1f),(18,.ds 0x22362897 [(3,.ds 0x1f [(73,.c 0 0x8002040400040408 0x8104000404008200 0x10000200004820c)])]),(3,.ds 0x1f [(73,.dc 0x925fe71da164ca61fc4d07814)])]),(18,.ds 0x22362897 [(3,.ds 0x1f [(73,.c 0 0x100800a040400040408 0x8184000404008200 0x100010800200004820c)])]),(3,.ds 0x1f [(73,.dc 0x925fe71d9e1fc4f07814)])]
private def c15b_5 : Cert := .s 0 0x19000084140400901404 0x400080b18040a100000 0x1d0008ac08002a000204 [(73,.s 0 0x300000e1c0400800400 0x1000804180028100208 0x88a04240810040c [(17,.s 0 0x30008081c0400100400 0x80000040812000e 0x100000808002800060e [(50,.dc 0x925c76552f3788f1484b0780e),(49,.c 0 0x100080a08202800040c 0x3000000002000120004 0x2000808080028020208),(37,.ds 0x12e [(43,.dc 0x57c16)])]),(25,.s 0 0x20000081c2002000402 0x100008608040210000c 0x100008c00202000060e [(27,.ds 0x1934bcde2981e [(10,.dc 0x24f6f58a4b45213c15)])]),(1,.dc 0x1de5480f)]),(1,.ds 0x8b07c0f [(25,.c 0 0x418040a10040a 0x105102420000200 0x12004200810100a),(59,.dc 0x241719b9665945712e29c0e),(37,.ds 0x12e [(50,.dc 0x64c8e),(75,.dc 0x965c769d9e5792f3b8de0780e)])]),(17,.ds 0x9458a22c1f [(0,.ds 0x24464d8b5712e44ca723806 [(51,.dc 0x971d971d996518a5892f28c1e),(75,.dc 0x965c76292f378a323c1e)]),(37,.ds 0x12e [(50,.dc 0x765c7665944bcde2981e),(75,.dc 0x965c76795e4bcee3781e)])]),(0,.ds 0x25c911945995644ca307806 [(55,.dc 0x945dc6fd5c5492f378cc),(37,.ds 0x12c [(50,.ds 0x648de2f857 [(12,.dc 0x1dc71db7665934b4ba2904e)]),(75,.dc 0x975a6548ef3784f)])]),(3,.ds 0x1e [(75,.dc 0x25f6798a5792d3acde2f84b),(37,.c 0 0x100001118200a90000c 0x1100008e042400000404 0x3a140428100608)]),(37,.ds 0x64d2e [(75,.dc 0x25f6798a5792d3acde2f84b)])]
private def c15b_6 : Cert := .ds 0x928bf07c0e [(25,.s 0 0x418040a04140a 0x100009d102420000200 0x10000b804200804100a [(63,.c 0 0x800500000a04100a 0x2008020140422010200 0x20000a014240804100a),(16,.s 0 0x100000108200a04100a 0x3100000142400010200 0x210000414040804100a [(10,.ds 0x52 [(48,.dc 0x61d645492d450cf)])]),(73,.dc 0x24f911bd6859e55d2d45cee),(68,.ds 0x24189dc66e5994b8df1941f [(18,.s 0 0x100000008200a04140a 0x1100084142420000000 0x10002014040804120a [(51,.dc 0x19e651625492d450cf1884b)])])]),(27,.s 0 0x900000404000c84140a 0x9000104002004030200 0x1e000200806100a [(24,.ds 0x2426c59560d55450c4 [(55,.dc 0x152),(23,.dc 0x247719974b41f)]),(73,.ds 0x929ff77dc16edb145c8b15c4d [(37,.ds 0x12c [(50,.dc 0x1fc771954bcbf23c4b)])]),(48,.ds 0x183 [(16,.ds 0x976477f1dc7058245057 [(42,.c 0 0x100800004000001140a 0x9008801000008040200 0x800080000200805000a)]),(34,.dc 0x25d909fc7051435cbf)]),(34,.s 0 0x100000000200884140a 0x1108080002404030000 0x10802000040804020a [(75,.dc 0x976217e5c74bd1423c4b)])]),(59,.ds 0x1df [(23,.s 0 0x1000104182000801402 0x3100015180000010200 0x21001b1002020000002 [(24,.dc 0x905ff77db96859560d5a3acc4)]),(18,.ds 0x96 [(63,.dc 0x1fc771c66e5974b8ef34c97),(37,.ds 0x12c [(50,.dc 0x221765c769d2f)])]),(37,.ds 0x12c [(50,.dc 0x249885ff7199f4b857)])]),(34,.ds 0x9692c44c8f [(55,.c 0 0x800008040084140a 0x2108001000401000200 0x200008008200104020a),(18,.ds 0x96 [(63,.dc 0x7f1834bd1435c8b21c1e)])]),(18,.ds 0x96 [(63,.dc 0x7e5c669d2e34c97),(37,.ds 0x88dbf67d834bcee21c1e [(10,.ds 0xed [(3,.ds 0x25d6f5af6552c3b8c71484f [(73,.dc 0x24f),(44,.dc 0x1644b44b)])])])]),(37,.ds 0x12c [(50,.dc 0x7fd2e23c4b),(75,.c 0 0x81c000081040a 0x111182020020200 0x800011800200003000a)])]
private def c15b_7 : Cert := .ds 0xdf [(48,.s 0 0x900000100200f001004 0x1008080042404030404 0x8008020040409001600 [(59,.ds 0x77d551944e [(18,.ds 0x97 [(63,.c 0 0x1042001041004 0x18000200c030004 0x121000008040200)])]),(3,.ds 0x2581e [(75,.dc 0x965fc71d865492d450df1484f),(24,.c 0 0x100008004040104040c 0x101000409020200 0x100018000200804020c)]),(18,.ds 0x96 [(24,.c 0 0x1000000040401040400 0x101000409020200 0x1000180002008040204)])]),(34,.ds 0x25a9464a4b1132381f [(55,.c 0 0x800000000a041409 0x2108000000403000200 0x2000080002009040209),(18,.ds 0x97 [(68,.dc 0x22645cde348ca22c6715c1e)])]),(3,.s 0 0x900008604000304040c 0x1a10000000000f030001 0x131000a400000804020d [(63,.ds 0x999c76ed924bcde23c06 [(73,.dc 0x929966392c37ccf22c14)]),(37,.s 0 0x1910000604000c00040d 0xb0000a4000005030204 0x12100020002009000209 [(25,.ds 0x1bd62cca [(42,.dc 0x89dad55d2c2584b),(18,.dc 0x939ad65d8f4b09712c1f)]),(18,.ds 0x96 [(68,.dc 0x2236f487)])])]),(37,.ds 0x12c [(75,.dc 0x885f971d2f3789614806),(50,.s 0 0x2000800002009041001 0x8000002002030600 0x880400000a060401 [(53,.c 0 0x400000400000a040401 0x104002000020000 0x120002008040201),(68,.dc 0x256765c74bccc31052)]),(18,.ds 0x97 [(68,.dc 0x945df34ccf25866)])]),(18,.ds 0x97 [(68,.dc 0x9464677d9634ccc3109614816)])]
private def c15b_8 : Cert := .s 0 0xd00880e1c0007001404 0x1b100085000004030005 0x16108829080022000601 [(15,c15b_4),(20,c15b_5),(1,c15b_6),(23,.ds 0xbf [(76,.dc 0x999fc7719f5712f44cde15c1e),(27,.ds 0x251458df [(48,.ds 0x18219c1f [(24,.c 0 0x800000409800408 0x1008001000401000200 0x100888000200800000c),(37,.c 0 0x100000100200080140c 0x1000100002408010204 0x80001a1000008000208)]),(3,.ds 0x24a6381f [(37,.ds 0x9692c [(50,.ds 0x193 [(16,.dc 0x86)])])]),(37,.s 0 0x1100800002008801401 0x3000022002401010200 0xa1008a4000009000205 [(63,.c 0 0x2008806000408800001 0x8008820000401011200 0xa0000a0002009801005)])]),(34,.ds 0x25a9292c44c1f [(55,.c 0 0x108001080000801409 0x2008000080401000200 0x2100081002401000009)]),(3,.ds 0x1f [(73,.c 0 0x100800a08200080040c 0x3000000102020010204 0x200808e100000000008),(37,.s 0 0x110000710200080000d 0x5008008082020010604 0xc1080a9080000800409 [(24,.dc 0x654c2)])]),(37,.ds 0x12c [(75,.c 0 0x100003180000800401 0x110182020010200 0x8100111002000800001),(50,.ds 0x193 [(16,.dc 0x945fc771a66552e2e85212c06)])])]),(27,c15b_7),(34,.ds 0x25a9292c44c1f [(55,.c 0 0x8001080002041409 0x2108000080403000200 0x2000081002001040209),(17,.ds 0x25191a2360d1425c17 [(37,.ds 0x7f12e [(43,.dc 0x9995f05806)])]),(18,.ds 0x97 [(68,.c 0 0x9000010080007041408 0x8100028000427010200 0x3800202005120c)])]),(3,.ds 0x1f [(73,.dc 0x24a65d8f4b097),(37,.ds 0x12c [(50,.ds 0x192 [(24,.ds 0x2578999f654972385712c1e [(0,.ds 0x6 [(63,.dc 0x1ff)])]),(18,.ds 0x97 [(68,.dc 0x252885c76512f328961481e)])]),(75,.s 0 0x8000002142000010008 0x108009082000020400 0x800a1c0020010608 [(0,.c 0 0x21c0000040409 0x110182020030200 0x8000110002000060009),(18,.ds 0x97 [(63,.c 0 0x8000003140020040008 0x8000110002000030000 0x111002020040208)])]),(18,.ds 0x97 [(68,.c 0 0x500008808202604040c 0x1100022142005030004 0xaa140021050208)])]),(18,.ds 0x97 [(68,.c 0 0xd00008c08002604040c 0x9100026140005030004 0xaa140021050208)])]),(18,.ds 0x97 [(68,.ds 0x975bd6552c3accf2588f12c15 [(53,.dc 0x64814)]),(37,.ds 0x12c [(75,.c 0 0x31c0000040401 0x110182020030200 0x8000111002000060001),(50,.s 0 0x2008828000003041000 0x8810002002030201 0x3c002000060001 [(10,.c 0 0x4000800002002040401 0x2000020002001030200 0x2000824000001040201)])])]),(37,.ds 0x12c [(75,.c 0 0x1000131c0000020401 0x100182020010200 0x8100111002000020001),(50,.s 0 0x2000004002001021001 0x400880c000002010600 0x4008868002002020401 [(68,.dc 0x88db16b9954b0c622c861484e)])])]
private def c15b_9 : Cert := .s 0 0x101046140087029005 0x180d000604040204 0x902848020482068001 [(22,.ds 0x73d552c865 [(1,.ds 0x11407c0f [(59,.s 0 0x102000401012 0x100001002280028200 0x100004040080029012 [(73,.dc 0x93c7e)]),(57,.ds 0x9722172426 [(37,.ds 0x12d [(12,.dc 0x2276dd995912e33c8f1fc0e)])]),(4,.ds 0x3fc26 [(68,.s 0 0xc102400400002 0x100004100482028010 0x100008002082028202 [(42,.dc 0x1573308b)]),(37,.ds 0x12d [(42,.dc 0x6dd9e4b0cf23c7f09c0e)])]),(37,.ds 0x12f [(3,.s 0 0x100810200040000a 0x101041002282028200 0x10004c04008202800a [(34,.dc 0x1874b514)])])]),(4,.ds 0x1954b026 [(0,.dc 0x975d9739b766556458cf23c27),(68,.dc 0x975d9739b766556458cf23c27),(31,.dc 0x98e5f93dd9665933fc4d)]),(3,.ds 0x1954b01f [(34,.dc 0x12d45015),(57,.dc 0x26296a52929c96658f59cb7)]),(37,.ds 0x12c [(50,.dc 0x25293dd97259964c4f)])]),(23,.s 0 0x200000a10040190100a 0x10100001100681108201 0x1810000e00008000800f [(60,.s 0 0x2001000002080809201 0x103003102000100008 0x102040120080108209 [(24,.dc 0x7b58a61d62308bf12c0e),(1,.dc 0x14e12c0e)]),(41,.ds 0x25962d4d13423 [(2,.c 0 0x200000210200080101c 0x100000002401108204 0x42120001008218),(37,.ds 0x12e [(3,.ds 0x1f [(15,.c 0 0x2102000008003 0x100008002400900008 0x802000080820b)])])]),(4,.ds 0x67d8b6092f3f87e1382303c06 [(76,.dc 0x2664b44f),(68,.ds 0x221 [(74,.dc 0x227665944b4c6)])]),(37,.ds 0x12d [(75,.ds 0x259 [(61,.ds 0x25d7b9995992c4587e07c0f [(31,.dc 0x1fc1e)])]),(50,.ds 0x194 [(24,.dc 0x2578859f6552c308be03c06),(20,.dc 0x67d954b0fe28c7e1381f03c06)])])]),(57,.ds 0x73d2f [(1,.s 0 0xa00000000000514101a 0x102041000207128200 0x10204402000206801a [(44,.ds 0x25c88dee5890f308a613427 [(37,.ds 0x12c [(75,.dc 0x969ef59d0e29c9722c7e0981f)])]),(37,.ds 0x4b0c2 [(20,.dc 0x29827)])]),(20,.s 0 0x16000002100000101018 0x41100202128201 0x800004600000202901d [(41,.c 0 0x1e000040002002028005 0x210200010101c 0x42120002029219),(37,.ds 0x9692d [(50,.ds 0x192 [(73,.dc 0x9259e4b0a313427),(74,.dc 0x945ce4b0a31f8671342707c06)])])]),(4,.s 0 0x8102046100007008004 0x1a000005000004060015 0x12102041020002048201 [(74,.ds 0x739976192c05c06 [(61,.dc 0x7b5cf6512f13814)]),(37,.ds 0x12c [(50,.ds 0x192 [(24,.dc 0x2217a5cf6c59f6512f25806)]),(75,.dc 0x25a7bd8f6196723806)])]),(18,.s 0 0x1e000002100005041004 0x8100045000206028005 0x14100042020002068201 [(3,.ds 0x1e [(74,.c 0 0x4100000020005028001 0x5100205040208 0x10000410200006800d),(37,.ds 0x12c [(75,.dc 0x96966)])]),(37,.c 0 0x100042102007029005 0x1e000001002204040204 0x1e100044020002068001)]),(3,.ds 0x6d41e [(25,.dc 0x266885c96492c33c16),(15,.c 0 0x1e10000000200400000d 0x2003102204008204 0x102006120000008009)])]),(20,.ds 0x77195450a407c0f [(60,.dc 0x24a6658f4b0a7),(2,.c 0 0x200000114200000101c 0x42022682128004 0x40160282029218),(4,.ds 0x3fc26 [(0,.c 0 0x800004160482128001 0xa100400100210 0x8002082028201),(37,.ds 0x12f [(31,.dc 0x6dd9e6492d3f8cf23c7f09c0e)])]),(37,.ds 0x12f [(3,.dc 0x8e99263d645292d)])]),(1,.s 0 0xa00100414000504101a 0x8101045000286028200 0x90204002008206801a [(34,.ds 0x96914 [(26,.dc 0x88def6094f4b1131984d),(37,.ds 0x7bd2d [(41,.dc 0x88d2c44c4d)])]),(37,.ds 0x885e96c59e53d2d [(4,.ds 0x27 [(41,.dc 0x966275352c13423),(31,.ds 0xfe [(18,.dc 0x976276dd996552c3fc26)])])])]),(4,.ds 0x2679724f89dd9664ff09807 [(34,.ds 0x9692c [(76,.dc 0x26167cca),(18,.ds 0 [(68,.dc 0x25c94a2167d4a4b4ca31015)])]),(18,.s 0 0x1a000007140005040005 0x8100044000086028014 0x12100041020082048201 [(71,.c 0 0x2100040002083028001 0x3102000040210 0x900042100082068011),(37,.ds 0x12c [(75,.c 0 0x100000062080028001 0x3102000040210 0x8100002100080068011),(50,.dc 0x24a899b665cfe338972387e)])]),(37,.ds 0x12c [(75,.dc 0x2598999f6184f08c06),(50,.dc 0x226648fe31c4f08c06)])]),(3,.ds 0x1f [(34,.s 0 0x1a00000100200504000d 0x102040002406028004 0x10002041020002068209 [(71,.dc 0x23d89d2d4504b)]),(37,.ds 0x12c [(50,.dc 0x929ef66595)])]),(37,.ds 0x12c [(50,.dc 0x24a7a595)])]
private def c15b_10 : Cert := .s 0 0x1001002182008400204 0x1009200042680028414 0x82840c04a8008600 [(54,.s 0 0x1009042182000400404 0x100100000222800021e 0x80440c000800041a [(34,.c 0 0x100000008200840040e 0x2000000002400000014 0x200000000042840020a),(31,.c 0 0x100100418200840000e 0x9042002080000414 0x80400000a840060a)]),(59,.ds 0x1dc3b815 [(72,.dc 0x1df548fe3b4df2dc7e1340e),(1,.ds 0x7f192571524b4eb2d88f12c0e [(4,.ds 0x27 [(31,.s 0 0x8004182080008002 0x800002008420010 0x88000000a8408202 [(55,.dc 0x24f770b2)])])]),(37,.ds 0x12d [(50,.c 0 0x8004002080028400 0x800002008400010 0x8800000088428600)])]),(25,.s 0 0x20082021c0482400000 0x801008022a000218 0x200021404048800001c [(10,.s 0 0x1016140608400408 0x10040006a2000200 0x9010208a40000c [(1,.s 0 0x100000200a40040a 0x20012000026a0000200 0x200020404048840000a [(44,.dc 0x1e15912d)])]),(1,.ds 0xf [(52,.ds 0x1a1 [(60,.c 0 0x100008202040000a 0x9000002082000200 0x80000c00a200000a),(37,.ds 0x12d [(50,.dc 0x2494b80e)])]),(37,.ds 0x12d [(50,.dc 0x93df9725933fcde13c260780e)])]),(37,.ds 0x12d [(50,.dc 0x93df9725a664cff3784f0981e)])]),(3,.ds 0x1c96f9a66512d3ac8e12c1e [(43,.dc 0x1cf6eda14b08b1340e),(27,.ds 0x6f40e [(17,.c 0 0x100000204200840040e 0x3001004002680020004 0x200000000008842020a)]),(1,.ds 0x24a905b968552450b623c0e [(57,.c 0 0x1008000102000408402 0x1000010002220020208 0x809400000002840a)])]),(1,.ds 0x92a41785b96515c430b61340e [(52,.dc 0x78d2e),(37,.ds 0x12e [(27,.s 0 0x1001000002008400012 0x1009000042680008600 0x8084040488008412 [(17,.dc 0x1cf649522d88b13423)])])])]
private def c15b_11 : Cert := .s 0 0x3001040142086028400 0x10010020a2624110200 0x8000c40a02a2028604 [(22,c15b_10),(23,.ds 0x1b12e80e [(44,.ds 0x5912d [(60,.c 0 0x200200012000090000a 0x80401000a0118600 0xa04002208000840a),(4,.dc 0x1bf5352f3b4a42184d08c17),(3,.c 0 0xa00010000090040a 0x401202a0018200 0xa0c002228010800e)]),(52,.s 0 0xb80208040090040a 0x1804020620018200 0xa00602220010800e [(4,.c 0 0x2000004080080808006 0x16082400110010 0x100220a0008216),(31,.dc 0x64cff21c4f)]),(4,.ds 0x26 [(27,.dc 0xff3787f),(31,.dc 0x6518e5712d3fceb29c4b)]),(27,.ds 0xdf [(33,.s 0 0x3008000000008800400 0x100800200020011020a 0x200008200200811000e [(15,.dc 0x92a417b9dc6e4a41fc570780e)]),(41,.c 0 0x300100000200890000e 0x1009082002400018404 0x800202040810860a),(3,.s 0 0x300300400000880000e 0x1009006000480118404 0xa00000048800860a [(37,.ds 0x12c [(50,.dc 0x925b7654a61484b)])])]),(3,.ds 0x15e3fcee1fc1e [(10,.c 0 0x300600060090040a 0x10440206a0018200 0x20c202208010800e)])]),(52,.ds 0x1fe [(57,.s 0 0x8200082006008404 0x200222011020e 0x82060a000011840a [(61,.c 0 0x6080206008412 0x2014080220010208 0x201200200000841e),(4,.ds 0x9720c27 [(20,.dc 0x73d8e5694a0980e)]),(18,.ds 0x97 [(16,.c 0 0x800208000204040e 0x8200082202010200 0x20402200005000e)])]),(59,.s 0 0x20088040e0080000200 0x8802080004118412 0x2800002002080008616 [(33,.c 0 0x2040004118402 0x2000010000204140200 0x2800010002000058006),(29,.c 0 0x808000042084008406 0x2802002004140014 0xa8000000a0148602),(18,.c 0 0x808806080004040412 0x88000e0080018200 0x2062080048416)]),(4,.s 0 0x8080040c2004008006 0x2002484110014 0x80000a04a0118202 [(61,.dc 0x93d956395a554eb3288312c26),(25,.c 0 0x20a2002040016 0x80000024a0110204 0x808006040480140012),(18,.c 0 0x60a2004040016 0x80000024a4018204 0x808002040480048012)]),(18,.s 0 0x80100000060404000e 0x9000080622018600 0x80040e000204840e [(31,.dc 0x8f58e5692c3fcd414814),(49,.ds 0x8f5a66292c35014 [(33,.dc 0x7f1a16392d43cd33285213c15)]),(37,.ds 0x23d5692c45d0b350ca21c52 [(63,.ds 0 [(16,.dc 0x651575292d4510c20c15)])])]),(3,.c 0 0xb00208200610040e 0x10000026a4018204 0x80a00606068010800a),(1,.c 0 0x1000082086018402 0xb000002624100200 0x80a004060480118002)]),(61,.ds 0 [(57,.s 0 0x100000618200c000204 0x1000080002026038414 0x204008000a028610 [(33,.ds 0x1b743c4b0780e [(55,.dc 0x1ee6f58f59d0b32852),(10,.ds 0x52 [(44,.dc 0x10b21857)])]),(1,.c 0 0x100200418000e00000a 0x1000044180020038610 0x20c000200802841a),(3,.dc 0x7bdbd6dd955985212c1e)]),(4,.ds 0x37c26 [(1,.ds 0x1b16512d22c8608c0e [(25,.c 0 0x100000418000a000012 0x30000041c04a0010200 0x2000080042488000012),(34,.ds 0x5792c45cee378871fc4d [(55,.dc 0x7b5b957d1337c7e13c26)])]),(31,.ds 0x6c4cf22c8613823 [(49,.dc 0x24f568ed3288e13c14)])]),(27,.ds 0xdf [(33,.s 0 0x100280204200c00040c 0x1000000002204038204 0x28c0000008038008 [(25,.dc 0xce07c0f),(1,.ds 0xe [(59,.c 0 0x1000000042200008402 0x300008000200c030000 0x2000000000208008202)])]),(1,.ds 0x6c4ff378cf23c7f15c4b0780e [(34,.dc 0x249909ee6dd2d450d2)]),(3,.s 0 0x100300204200c000408 0x1001040002086038200 0x20c400008a02800c [(34,.dc 0x2424b51434857)])]),(3,.s 0 0x300100214200401000a 0x1001040082226028600 0xc608000203840e [(34,.dc 0x249909ee4b51434883),(31,.dc 0x249909ee6d592568ff20c14)]),(1,.s 0 0x1001004080286008402 0x3001004140424010200 0x2000080142680008002 [(17,.dc 0x242649624b10b3b48b1584d)])]),(27,.s 0 0x200000404060804000e 0x8044000686138400 0x804002008a06860e [(57,.ds 0x7e427 [(55,.c 0 0x800200000814041a 0x8000020202108200 0x8002220a04801a),(72,.dc 0x9118b4b10f),(49,.ds 0x9258a53d2c43c5209814 [(63,.dc 0x24a62cd4)]),(37,.ds 0x2497fd925292c09814 [(33,.dc 0x4b4d2328a612c15)])]),(59,.s 0 0x8804060008140012 0x8800000280138200 0x800080002088078016 [(26,.c 0 0x2062084008402 0x200000000220c040010 0x2000000020088048202),(72,.c 0 0x1000002042080018002 0x1000800002208160010 0x800020088158202),(49,.c 0 0x8802020280128400 0x8800000008150210 0x800080022288068014),(10,.ds 0x57 [(16,.c 0 0x2280000406 0x2000000002008050204 0x2800004060288040002)])]),(4,.ds 0x26 [(2,.dc 0x62d2c44c14),(49,.dc 0x18b4b0d4),(37,.ds 0x12c44cd4 [(50,.dc 0x925fc6492d2904b)])]),(49,.ds 0x18b [(26,.dc 0x2496292c42cd41484b),(37,.ds 0x12c [(33,.c 0 0x1008002000008140408 0x1008040000202038200 0x8000c000220a16800c)])]),(37,.ds 0x12c44cd4 [(50,.dc 0x249654a61484b),(33,.ds 0x10b29814 [(16,.c 0 0x100000000020a04040a 0x2000000040202010200 0x280000004200804000e)])])]),(4,.ds 0x26 [(31,.ds 0xff [(43,.s 0 0x80086118200 0x840000004160010 0x8008c0002080058204 [(1,.ds 0x24f765b113c0e [(18,.dc 0x24a578ff3309621c7f)]),(49,.ds 0x18b [(17,.dc 0x93e397792c3fca62588f13414)])]),(29,.s 0 0x3008000102086028004 0x1000842002004140014 0x88400000a2168200 [(1,.ds 0x22c0e [(25,.dc 0x905ff3fccf29896)])]),(1,.s 0 0x3000004100084110002 0x1000004000006028210 0x800080002082138012 [(18,.dc 0x6552c3fc9620c26)]),(18,.dc 0x6c58f59cfe25c4b09c14)]),(1,.s 0 0x2008800100400140012 0x8840080422138200 0x440e0002068012 [(26,.dc 0x7e5d95492c44ced350971f84d),(57,.dc 0x249909bd6495a53d2d),(37,.ds 0x12e [(18,.ds 0x97 [(17,.c 0 0x88041c0420040002 0x1808800002400020010 0x18000000a2020040202),(15,.dc 0x926478e9bd649675494a4b47e),(25,.dc 0x15c45ccc)])])]),(18,.s 0 0x10000021a2006040014 0x3000200042424010204 0x2800286140400040010 [(17,.c 0 0x3000006142400040004 0x1008800082000020014 0x20088000a0420040200),(15,.c 0 0x18000040e2004008204 0x3000002102404040014 0x2000080180420048200)])]),(18,.s 0 0x18061c042004000a 0x1800020684038200 0x8000800a22a004820e [(72,.c 0 0x300000004200004000a 0x1000042002682038000 0x400202a206820a),(54,.ds 0x7fdb75554d4b10e3505712c14 [(34,.dc 0x24f7e5b1569131484f),(3,.ds 0 [(33,.dc 0x24a7e58e5490b25c86)])]),(25,.ds 0x1fc44ccc [(60,.dc 0x1ff5352c3accf15c4b),(10,.dc 0x194591143accf1484b)]),(63,.ds 0x1fc [(60,.dc 0x24a7e58e5352c3b48f21c4b)]),(10,.ds 0x52 [(50,.dc 0x24a765954b08f15c4b),(44,.ds 0x24a764eb3508f1584b [(3,.s 0 0x100010200404040c 0x1080002284038006 0x1202a004820a [(71,.dc 0x23d5912d42ceb23c8712c0e)])])])]),(3,.s 0 0x30090001c2006028404 0x100100200222411020e 0x8080060a000213840a [(34,.c 0 0x18080000a040410000a 0x8040000422138600 0xc00a200202840e),(31,.c 0 0x100900618200410000e 0x10400020a6038604 0x8080c200008212840a),(57,.ds 0x1b6 [(55,.c 0 0x21a000010040a 0x8000100202108200 0x80800a200200800a)])]),(1,.ds 0xe [(17,.c 0 0x1008804182000100402 0x2008800040680120000 0x20000000624a0000602),(25,.c 0 0x10090000a2082000402 0x1001000142620110200 0x808084140480110402),(54,.c 0 0x3000000142084110002 0x1008044082604000400 0x80400a00a0110602)])]
private def c15b_12 : Cert := .s 0 0xc000006080007510406 0x800001500022404121c 0x201202000155101a [(76,.ds 0x989fc570cc [(10,.c 0 0x10002002540408 0x220002221018200 0x2230020001558008),(15,.c 0 0x2010002000541008 0x8200082200008010 0xa2100a0020548208),(37,.ds 0x12d [(41,.c 0 0x8010000003141018 0x10008000002000110200 0x10000010022000041018),(61,.dc 0x2676992f430c220c620981e)])]),(53,.s 0 0x40082000a2006000404 0x200700220454000e 0xa22208000054060a [(0,.ds 0x56806 [(63,.c 0 0x4000014020202040009 0x6002204400010 0x30002004440209),(10,.dc 0x725a9699955345212c1e),(4,.dc 0x1944b823)]),(4,.c 0 0x40020070a0006540006 0x14002004000214 0x4002032002000540012)]),(0,.ds 0x7 [(12,.s 0 0x14082200001001 0x4002006080204550000 0x4002012022020440201 [(25,.dc 0x6558a3accc29c4b),(15,.s 0 0x2040a2004008001 0x4002002002224540200 0x4002202000000549001 [(63,.dc 0x945a76558a53462)])]),(4,.s 0 0x80002040a0007008001 0x8000012000007540010 0x210000020548201 [(16,.dc 0x949cf699944bcca25887),(37,.ds 0x12e [(15,.ds 0x25a7bd4d4b0d2 [(43,.dc 0)])])]),(15,.ds 0x7bdce6859563d2c2dca71f806 [(63,.dc 0x966517fdcf6998a2c8961fc1e),(75,.ds 0 [(37,.ds 0x12d [(41,.dc 0x14a)])])]),(37,.ds 0x12c [(50,.dc 0x1ef699954b8c42dca420c06),(75,.ds 0x25a [(43,.dc 0x975ef6998f2dca72588307806),(10,.dc 0x2597398a4b90c2dca720c06)])])]),(15,.s 0 0x60a2004008416 0x201100222454020c 0x800201200000054941a [(74,.ds 0x252 [(50,.ds 0x194 [(37,.ds 0x12d [(12,.dc 0x67)])])])]),(37,.ds 0x12c [(50,.ds 0x195 [(61,.dc 0x1e973da14bcc420c660981e)]),(75,.ds 0x25a [(43,.dc 0x975ef2dca7258830981e),(10,.dc 0x975ee61d4f43c9620c1e)])])]
private def c15b_13 : Cert := .ds 0x1ed6a452 [(75,.ds 0x970df03c07 [(4,.ds 0x58827 [(0,.s 0 0x200182008000001 0x2002002000028010 0x2200000028028201 [(16,.dc 0x971e94bc87)]),(37,.ds 0x12f [(27,.c 0 0x2003002008000002 0x200002000038010 0x2200000008018202)])]),(44,.ds 0x162 [(10,.ds 0x25d7b9835910b [(16,.dc 0x1e973d2f21c1e03806),(37,.ds 0x12f [(3,.dc 0x1e)])]),(37,.ds 0x12f [(3,.ds 0x975ef60d2c42c8f1fc1e03806 [(16,.dc 0)])])]),(37,.ds 0x12f [(27,.s 0 0x200200200800040a 0x1002200038200 0x800200000000803800a [(0,.ds 0x7 [(16,.dc 0x83)])]),(3,.s 0 0x200200200000040a 0x1082220038200 0x800200308020002800a [(0,.dc 0x965ef7398a5712d4307e07c06)])])]),(12,.s 0 0x500200210200c001002 0x1000041082226038200 0x40020c508020a028006 [(76,.dc 0x2676d95c4b50c37cce2387e),(0,.dc 0x2517a5ce6c406)]),(1,.s 0 0x100000418000f00001a 0x81002227030200 0x20c000200803001a [(15,.dc 0x1ef6f59559d2c1fc52),(10,.ds 0x7b9bd6b457 [(16,.dc 0x1b7651875912d43ccf20c52)])]),(0,.s 0 0x204080203008001 0x8418020c030018 0x220100028008219 [(72,.ds 0x9112c [(33,.s 0 0x500000000200a000009 0x1000020002201038200 0x2060000009018209 [(49,.dc 0x1b76a58a43ccf3088f20c4b)]),(49,.c 0 0x1000002002009000009 0x1000040002022038210 0x204000000a028019)]),(49,.ds 0x628cc [(10,.s 0 0x42000007028401 0x200000022d000208 0x20c000200a028009 [(16,.dc 0x43083)]),(37,.ds 0x12e [(15,.ds 0x7bdc96f52c42cd413823 [(43,.dc 0x1e97398b5684d)])])]),(10,.ds 0x52 [(24,.dc 0x73dbd5912d42ceb31c8e12c1e),(37,.ds 0x12e [(15,.c 0 0x400000010200c000409 0x2000002224008200 0x2084100008008009)])]),(37,.ds 0x12e [(15,.dc 0x6f5925912d42ceb3484b)])]),(4,.s 0 0x1100000718200c000004 0x1000200002005038014 0x220180029018200 [(55,.dc 0x2577bdce6196237ccf3087e),(25,.c 0 0x100000118200a000014 0x11000006002020010204 0x10002006100008000010)]),(27,.s 0 0x500000200200d000400 0x1002041002202028200 0x20c400000f028004 [(76,.c 0 0x1000000000200a000408 0x220002201038000 0x10000220000009018208),(16,.dc 0x7b98743c8307814),(3,.ds 0x1e [(24,.c 0 0x100008600200000040c 0x201002209020000 0x100028400000900020c)])]),(37,.ds 0x12c [(24,.c 0 0x1100008610200100000c 0x1000201082200020404 0x10000284080020000608),(44,.ds 0x1b56b9835990b32886 [(17,.dc 0x1ee6a5644b41e)])])]
private def c15b_14 : Cert := .ds 0x25d6d81f [(52,c15b_12),(61,c15b_13),(10,.s 0 0x4000042000007528400 0x1000000100022d14020b 0x180000c400000a06840f [(16,.s 0 0x1c00000600000804040f 0x8000045020202010204 0x1000004102220a04000b [(44,.ds 0x59015 [(75,.dc 0x1835994d4bd0b21c0f)])]),(41,.ds 0x2636edad5914e34c5213417 [(75,.ds 0x970a3 [(44,.ds 0x966237394d2908b [(37,.ds 0x12e [(15,.dc 0x7f)])]),(37,.c 0 0x800000000200804000b 0x2002000128400 0x2000806860b)]),(37,.ds 0x12c [(24,.c 0 0x1400000210000904040f 0x100200102001020000 0x1000020002200804020f),(20,.c 0 0x1400000210000810040b 0x40120002128200 0x100000c002200a02800f),(44,.ds 0x59c14 [(1,.ds 0xca22c0e [(54,.dc 0x1b55914d4b84b)])])])]),(68,.ds 0x97226651674b4b714814 [(24,.ds 0x59015 [(50,.c 0 0x400000904000a 0x100204002000020400 0x20000200804060a)]),(1,.c 0 0x410200c44000a 0x2226028600 0x80000e000000a46840a)]),(44,.ds 0x162 [(74,.dc 0x5992d2588f1fc5707806),(37,.ds 0x12d [(75,.ds 0x25c [(20,.dc 0x9696423c7f15c1e03806)])])]),(37,.ds 0x12c [(24,.ds 0xc2 [(74,.dc 0x3b4de31c9622c5213c1e05806)]),(20,.ds 0x988a7 [(0,.dc 0x14806)])])]),(0,.s 0 0x8000204080207008001 0x6180208151018 0x200120028049219 [(55,.s 0 0x40000001a0003108001 0x100209141218 0x8000200a049019 [(22,.dc 0x18a570b2),(49,.ds 0x18f [(27,.ds 0xde [(15,.dc 0x1fc6294f2587f1884f08c1e)])])]),(53,.s 0 0x10000040a2006020001 0x100000010220c540018 0x2010000a560209 [(49,.dc 0x63cde3289622c1e),(74,.dc 0x2526512e)]),(72,.ds 0x911c96d98a4b0ce2c88e [(33,.ds 0x42ca71944b [(16,.dc 0x95db743cde33c961881e),(74,.dc 0x1ce2dc8b1884d)]),(74,.ds 0x252 [(24,.dc 0xc72588b08c1e)])]),(22,.s 0 0x4000046180002428001 0x4180228000218 0x800004000000a029019 [(37,.ds 0x4b467 [(75,.c 0 0x2102008400009 0x8200082200028010 0x8200080028008209)])]),(17,.s 0 0x40000001a2001120001 0x100229141218 0x8000004002008061019 [(49,.c 0 0x8000000080209041009 0x2082200120010 0x22028060219)]),(37,.ds 0x12e [(15,.ds 0x252725955692c3504e [(33,.dc 0x25d6290b29c65),(75,.ds 0 [(43,.dc 0x57d2d290961fc4f08c1e)])])])]),(1,.s 0 0x10000051a0207128000 0x2d15121a 0x80000e10a020a06901a [(22,.ds 0x2444b0b2 [(50,.c 0 0x200840101a 0x108040002002028200 0x10804400000a02901a)]),(37,.ds 0x12c [(24,.dc 0x911b6654c2),(20,.c 0 0x900000410000810101a 0x411a0222128200 0xc00a200a02901a)])]),(4,.s 0 0x190000850a2006040004 0x2102005530010 0x190000a6100021550204 [(54,.ds 0x98a4473d92629665794d37814 [(22,.dc 0x57cb6)]),(15,.c 0 0x1d0000010a2004008204 0x100000210200c540014 0x851a0028548200),(74,.dc 0x256911bb648df34c8309814),(27,.ds 0xdf [(16,.dc 0x26797e446518b4b89721814),(49,.dc 0x976446f58e2d8a613c14)])]),(27,.ds 0xdf35097 [(50,.ds 0x648b7 [(74,.s 0 0x4000004000008441008 0x24000001038200 0x20002009059208 [(20,.ds 0xa3 [(17,.dc 0x25173d924b0a619c4d)])]),(37,.c 0 0x2009541008 0x108040002002038200 0x10804400000a568008)]),(55,.dc 0x1bd4b467),(72,.ds 0x2444b0a7 [(24,.c 0 0x1000002002009040008 0x1100201002200020000 0x100200020008040208)]),(37,.ds 0x12c [(24,.c 0 0x1000000200200904000c 0x108201002200020000 0x1010820002000804020c),(20,.dc 0x26229c14)])]),(18,.ds 0x97 [(26,.dc 0x1674b0d4),(37,.s 0 0x1100008610200104100c 0x10a2222038200 0x190000e50a020206800c [(74,.c 0 0x50000001a200004100c 0x1000021002201038204 0xa4100021059208)])]),(37,.ds 0x12f [(50,.ds 0x648b7 [(74,.c 0 0x4000000002000421008 0x20002001118200 0x24000001039208),(3,.c 0 0x8004000001500008 0x108040000002138200 0x100044002002028008)]),(3,.s 0 0x1d00000210200451000c 0x10000410a2206028204 0xe21a0022538008 [(24,.dc 0x99e576d58a5895e538eb3088e)])])]
private def c15b_15 : Cert := .s 0 0x10010a2222000604 0x100200240015101e 0x8000050e022004121a [(22,.ds 0x6b5932dc65 [(4,.s 0 0x5082002400006 0x8006040480000014 0x80200424a0400202 [(0,.dc 0x1f969d5c5592f458fe2dc06)]),(0,.s 0 0x8002080002400009 0x90040c0682001400 0x200404a0001609 [(37,.ds 0x12e [(3,.ds 0x1564bd13 [(31,.dc 0x4b44b)])])]),(31,.c 0 0x100208200240040e 0x10150020a0001004 0x3200008040120a),(63,.ds 0x7f1e3628cc2c817 [(37,.ds 0x12f [(3,.c 0 0x100200200240000e 0x9005042620000004 0x802204040040020a)])])]),(63,.s 0 0x800200000204100f 0x80210406a2010200 0x80002406048005000f [(60,.c 0 0x1011022082000001 0x100200202005120a 0x3204008004100b),(4,.s 0 0x8005060482010000 0x8002000002040017 0x200404a0050207 [(71,.c 0 0x8011000482000001 0x8002000420050212 0x800012002080040013),(37,.ds 0x12f [(18,.ds 0x7fd574b1173fcca2581603806 [(50,.dc 0x196),(16,.dc 0x1f96988312c26)])])]),(37,.ds 0x12d [(50,.dc 0x19220c67),(41,.dc 0x63d4a20c67)])]),(31,.ds 0x1ae6518f60d5a4b4fe3ac86 [(0,.ds 0x20c06 [(20,.ds 0x8e5e16b5a762d2c3b44d [(50,.dc 0x1a96544e)]),(53,.c 0 0x1014082000040009 0x1002002082000410 0x30000082040609)]),(20,.c 0 0x100208200200141e 0x10110020a0100204 0x80001600008010101a)]),(0,.s 0 0x10040a0602040009 0x1006040620011610 0x800002042000041419 [(20,.ds 0x8e5e16b5a662d5c44ced28c4d [(37,.ds 0x12e [(3,.dc 0x14f1481f)])]),(53,.dc 0x23978dad699934b11342c4d)]),(53,.ds 0x1ad [(50,.dc 0x2277bd9329c96134260780e),(71,.c 0 0x208040214041a 0x21000600100200 0x80002200200004001a)])]
private def c15b_16 : Cert := .s 0 0x4001000082404510404 0x100100222484121c 0x800004060400d51018 [(63,.ds 0x7f8fe2c87e [(16,.ds 0x1945594a4b50c20c15 [(48,.c 0 0x101100200084101c 0x1000002480010204 0x800010040480041018),(0,.dc 0x9463a7e5a66495245006)]),(53,.ds 0x1af [(4,.s 0 0x4000005020004c40005 0x8004040484000014 0x8021040480840201 [(71,.dc 0x2518e9f96992c),(37,.ds 0x12c [(50,.dc 0x196)])]),(0,.c 0 0x800010002004c40009 0x1004022680000200 0x30060280040209),(3,.c 0 0x11002004c4000c 0x1024002684000204 0x800030060080440208)]),(0,.dc 0x2518e9f969cd22e806)]),(53,.ds 0x6b8fe [(22,.ds 0xb7 [(4,.dc 0x899ad65d8757d562c84d08c06),(0,.dc 0x1e36b5935591313406)]),(20,.ds 0xa7 [(4,.s 0 0x800010040480900001 0x50a0400100010 0x350a0080000201 [(2,.dc 0x25768582569564b11629814),(37,.dc 0x8f5af65582569555352e3fc4f)]),(0,.s 0 0x140c0200800409 0x40000040a0680100000 0x4000030020080000209 [(37,.ds 0x12e [(3,.dc 0x2526a52d2904b)])]),(23,.c 0 0x10050a200080040c 0x4001000002680100004 0x4000025020280000208)]),(0,.ds 0x7 [(4,.s 0 0x800014080004840001 0x240c0480000010 0x30060480040201 [(37,.ds 0x12e [(18,.dc 0x97)])])])]),(31,.ds 0xfe [(22,.s 0 0x4000000002080408205 0x100508202000001c 0x50800a0009209 [(10,.dc 0x899e4655833fceb1fc5712c1e)]),(0,.ds 0x831f806 [(20,.ds 0xed28c4e [(71,.dc 0x23969c4d)])]),(15,.ds 0x7e [(20,.ds 0x1934b4a413815 [(60,.dc 0x945a64b0ff2e8a61fc6512c1e)])])]),(0,.ds 0x7 [(4,.ds 0x831f826 [(22,.dc 0x65d5f558ed2c84d08c06),(20,.dc 0x12f450a4),(34,.dc 0x7b54a09c06)]),(12,.s 0 0x1014040004841001 0x10040a0624110200 0x8000100a2220040201 [(22,.c 0 0x4001000042400408001 0x1004082220000200 0x40c0400009001),(15,.dc 0x95da16554d4b0971f84e)]),(15,.dc 0x945ef69cba2dca71f806)]),(15,.ds 0x7e [(22,.c 0 0x4001004040400401018 0x1005080620008600 0xc200000941c),(20,.ds 0x7991429016 [(37,.s 0 0x40010050a2200008404 0x100004240090101c 0x50e0220809218 [(71,.dc 0x699875690f1fc660981e)])])])]
private def c15b_17 : Cert := .ds 0x6 [(4,.s 0 0x88088040c0484008001 0x8802080000950010 0x604a0848211 [(22,.dc 0x25c7e5d96b5a75692f2dc23),(53,.ds 0x1ad [(41,.dc 0x6a5a64bd142e8a425823),(37,.ds 0x12f [(18,.ds 0x1ff779574b0ff25823 [(43,.dc 0x15a)])])]),(37,.ds 0x12f [(18,.s 0 0x8800014002004040001 0x2042480018010 0x100604a0058201 [(43,.c 0 0x82084008201 0x12002404050010 0x800010040080048211)])])]),(10,.s 0 0x1002042484008401 0x3010002024550208 0x802014020480548009 [(33,.s 0 0x802040000940409 0x800800002204500200 0x8800020002004c40009 [(16,.dc 0x8f487),(15,.ds 0x2fc7e [(18,.dc 0x8f5df4b0d425c1f),(3,.dc 0x8f5ef63d2c350ba29c1f)])]),(23,.ds 0x7858b44ced2e84e [(53,.dc 0x1e9791de6bda13fca313c1e)]),(59,.ds 0 [(53,.dc 0x77da6)])]),(31,.ds 0x25d77da13f8d225c7e1381f [(63,.ds 0x1fc77197 [(60,.dc 0x7fd8a4b0ff3acbe2587f12c1e),(37,.ds 0x25a7e5d969d924b0ed19c4d [(22,.dc 0x1932dc62),(23,.ds 0x25d6999763ceb1944b [(15,.dc 0x7f)])])]),(37,.ds 0x12c [(50,.ds 0x197 [(59,.ds 0x7bdd969d952dca71884b [(53,.dc 0x69992)])])])]),(15,.ds 0x7f [(29,.s 0 0x8001800040404c08001 0x8001802000020041208 0x800002042400049009 [(20,.dc 0x29c62),(63,.c 0 0x801800002004c40009 0x9002042420008200 0x8008802040400049009)]),(37,.ds 0x12c [(50,.c 0 0x8800000000109201 0x8804000000d40008 0x2000c48209),(75,.ds 0x25d [(42,.dc 0x69d5a5590b2dca725c7e12c1f)])])]),(37,.ds 0x12c [(50,.dc 0x12f2fcb71884d),(75,.ds 0x25d [(42,.c 0 0x80000000c0200000009 0x10080220550200 0x10042000540009)])])]
private def c15b_18 : Cert := .s 0 0x8801014000004c4001c 0x80010070a0624110204 0x310e0220041218 [(76,.s 0 0x88000e0622901400 0x10008820000481118200 0x200a22a3018200 [(22,.s 0 0x8810080002401018 0x88000806a2008600 0x30040480009418 [(37,.ds 0x55d2d [(53,.ds 0x1af [(10,.dc 0x2d852)])])]),(18,.s 0 0x8810080002041418 0x88200006a3018200 0x30060481059018 [(37,.ds 0x55d2d [(41,.dc 0x98df97652c3284d)])]),(4,.c 0 0x88200c0483918000 0x10008800002400100010 0x100000200620a1018200),(3,.c 0 0xa0100a0002900408 0x80200406a1118200 0x2030062481018008)]),(24,.s 0 0x48088040e0401000400 0x300062104021a 0x400880208200004041e [(60,.s 0 0x30c2021840008 0x4009000002080000402 0x40080010a00a084060a [(0,.c 0 0x1010082000840409 0x1002042081000000 0x100600a1040209)]),(31,.ds 0x95dfc77193570fe318ba15c4e [(0,.ds 0x94a3d628bf14807 [(4,.dc 0x945f9765a6650c212c06)]),(3,.dc 0x2568f5fe65d5a3105212c0e)]),(0,.c 0 0x10082401800401 0x2000621040218 0x800016062000040019),(23,.s 0 0x4000002080401800412 0x11020621000208 0x400001702000000001e [(37,.ds 0x12d [(50,.dc 0x946274b856)])])]),(25,c15b_15),(74,c15b_16),(0,c15b_17),(1,.s 0 0x88010040e0204808002 0x8001014000404151018 0x300a022004921a [(22,.s 0 0x800180508000040000a 0x80098000006a0008600 0x802004048040940a [(4,.dc 0x975fc6bd9560d5c55d2e2c826),(37,.ds 0x12e [(3,.dc 0x25d55d2c)])]),(48,.ds 0x1823f856 [(71,.c 0 0x880000040014141a 0x8821000480118200 0x80002000208005801a),(42,.s 0 0x800180100000004101a 0x8009800040004118400 0x802004000004961a [(37,.ds 0x12c [(75,.s 0 0x8000042000110402 0x8001000000140218 0x800000000200005001a [(15,.dc 0x7f)]),(59,.c 0 0x1002004008412 0x10002004150200 0x30040000149412)])]),(37,.ds 0x12c [(75,.ds 0x965fe [(61,.c 0 0x200080041a 0x1002480018200 0x800000000048001801a)])])]),(31,.ds 0x3f856 [(43,.c 0 0x800180008000084101a 0x8001820000084118200 0x80002000208004921a),(37,.ds 0x23d6b92d3ac621484b [(20,.ds 0xa7 [(4,.dc 0x9663a771a96552f3b4a4)])])]),(10,.ds 0x52 [(71,.c 0 0x80000040014040a 0x820000620018200 0x80002000200015800a),(37,.ds 0x12c [(50,.dc 0x19329c86),(75,.dc 0x25d6854f43cee2587f13c1e)])]),(37,.ds 0x12c [(50,.c 0 0x880000000094101a 0x8824000000118200 0x2000200005921a),(75,.ds 0x25a7f1a14b5143acbf2904b [(42,.ds 0x157 [(18,.dc 0x15c42c9621c7f0981e)])])])]),(31,.s 0 0x8001020080084818604 0x800101500002404101c 0x800030002080059218 [(20,.ds 0x1dc6859262d822fca315c15 [(29,.c 0 0x80001000200080101c 0x2002080108404 0x100000a0009618),(3,.c 0 0x100308200080040c 0x1020002080108204 0x8800027000080008208)]),(22,.ds 0x628b2 [(43,.c 0 0x12080000401018 0x100020080080008200 0x3000208000921c),(10,.c 0 0x1200200040040c 0x1000050020a0008004 0x100030000080408208)]),(49,.ds 0x18b [(29,.c 0 0x8801802000004841018 0x80098000000a0008600 0x800200208004941c)])]),(10,.s 0 0x8001804000004d4040c 0x8001027040604018004 0x822060420558208 [(71,.dc 0x23d7718a4b5143ac4b),(37,.ds 0x64d2c [(75,.ds 0x12d3ac4b [(41,.dc 0x966236992c28c4d)])])]),(15,.ds 0x7f [(29,.ds 0x3b466 [(42,.c 0 0x201004200454100c 0x108000002004008014 0x10a010000020548208),(37,.dc 0x966277fdef7852c3484d)]),(37,.ds 0x1954b066 [(75,.ds 0x25d [(42,.c 0 0x2011082000540008 0x108000042200008010 0x10a010040000548208)])])]),(37,.ds 0x12c [(50,.dc 0x1971984d),(75,.ds 0x25d [(42,.ds 0x152 [(22,.dc 0x2d823)])])])]
private def c15b_19 : Cert := .s 0 0x1d001004000008801406 0x90010070a0600118204 0x140000a10a0228008202 [(24,.s 0 0x1001002182401800400 0x1100100100222800020b 0x1000008610040900000f [(41,.s 0 0x11001080002401800404 0x100002100409000019 0x1110108012200800020d [(1,.dc 0x2215900f)]),(74,.ds 0x22759cfe [(4,.dc 0x226651645712d308bf09c06)]),(4,.ds 0x62d82591143fcee378c413823 [(72,.dc 0x45ced31c4d03806),(37,.ds 0x12d [(50,.dc 0x12c31c4f03806)])]),(31,.ds 0x98d8b3f8ed13817 [(44,.c 0 0x110200180000d 0x10001080002080000406 0x10000a080060b)])]),(44,.s 0 0x1000002080819604 0x10300110222010000c 0x81020e0100080118208 [(76,.ds 0x2677a5b16b964534ed29023 [(37,.ds 0x12f [(3,.c 0 0x102000910408 0x10000040022280008000 0x601202a0118208)])]),(4,.ds 0x60823 [(29,.c 0 0xc000000100080108007 0x102000900010 0x20a0808207),(0,.c 0 0x122000900001 0x100080118210 0x80000a0002080818201),(41,.c 0 0x4000000120000108006 0x102000910210 0x80000a0002000808016),(1,.dc 0x2217a5b15912f2904b09c0e)]),(41,.ds 0x538a320c07 [(1,.dc 0x885b129c8712c0e)]),(0,.dc 0x1e921c06),(1,.dc 0x2217a5b112c0e)]),(0,.ds 0x25107806 [(4,.s 0 0x1008000080480808001 0x500a802080008100010 0x40028000204a8108201 [(50,.c 0 0x4000008900001 0x20000080118210 0x20002088818201),(16,.c 0 0x10000000a2080000201 0x1000002002408810010 0x8000000000088800211),(37,.ds 0x5692c [(63,.dc 0x949dc5292d450ef2fc4e)])]),(31,.ds 0x18a3f8df2fc7e1381f [(37,.ds 0x25d4b0ef [(50,.dc 0x1af654ff378ba21c7f13c1e)])]),(37,.ds 0x12c [(50,.dc 0x6bd95),(75,.ds 0x25d [(29,.dc 0x965ff7bc4d)])])]),(4,.ds 0x26 [(76,.dc 0x15a5292c3f8df2fc7e13427),(31,.ds 0x182568ff [(37,.ds 0x1af6552c [(75,.ds 0x25d [(29,.dc 0x25989dff7bcfe29c7e13423)])])]),(37,.ds 0x12c [(50,.dc 0x6bd95),(75,.dc 0x25f6095a534df1f84d)])]),(31,.ds 0x2636bd835792d3fcee21c1e [(74,.ds 0x94623 [(20,.c 0 0x4000000080008901408 0x250000a0108200 0x2000208880920c)]),(20,.ds 0 [(76,.dc 0x261779b74b04d),(48,.dc 0x259905e1771b96dca412c16)])]),(3,.ds 0x1e [(74,.ds 0x94626 [(37,.ds 0x12c [(50,.dc 0x6bd95)])]),(37,.ds 0x12c [(50,.dc 0x6bd95),(75,.dc 0x974ee)])]),(37,.ds 0x12c [(50,.dc 0x6bd95),(75,.dc 0x974ee)])]
private def c15b_20 : Cert := .s 0 0x1d0000050a000e040006 0x9000006100405530014 0x14000022100429550202 [(55,.s 0 0x40000021e0403108010 0x1000409140203 0x82142008048013 [(22,.c 0 0x1088021c0482408001 0x400880108000a000212 0x4100000042488008013),(31,.dc 0x95d8b609643f84e08c06)]),(71,.ds 0x23a570cc2987f [(48,.dc 0x2518f5af5912d450ff3284f),(0,.s 0 0x800000000483128001 0x2180409140010 0x201800aa068201 [(16,.dc 0x8f5645692d3fcde3289621c4f),(37,.ds 0x23f6d9625692f [(27,.c 0 0x8802000483128001 0x4008800000408140210 0x480000000208a068011),(18,.s 0 0x4008802180402040001 0x8800080083028210 0x800000102481048201 [(29,.c 0 0x100483028001 0x2100420040210 0x800002002080068011)])])]),(31,.ds 0xfe [(27,.dc 0x94a3d6bd8a4b4ff3104f),(18,.dc 0x8f5af629625792d3fcee3104f),(37,.s 0 0x4108040180083128000 0x2102001110012 0x1080600020a2038202 [(59,.c 0 0x22100081118002 0x80021120210 0x8000200820a0018202)])]),(37,.ds 0x12c [(25,.dc 0x23f62d644bd13328a320c26),(43,.dc 0x23d6bd8e5692d4504f)])]),(42,.ds 0x157 [(15,.s 0 0xd000000040004408014 0x1900000100002c040207 0x10000000042008048013 [(20,.c 0 0x11000000080008100007 0x1040020108210 0x10000000042008008017),(43,.ds 0x15a [(22,.c 0 0x10000000082000400007 0x1000000c0000008010 0x10100000042000008207)])]),(22,.ds 0x2d807 [(76,.dc 0x985ff77db757d524b0cf),(37,.ds 0x12c [(75,.ds 0x96627 [(63,.dc 0x971835552f3acb223c4b09c06)])])]),(0,.ds 0x94406 [(37,.ds 0x12c [(75,.ds 0x25a [(43,.ds 0x259 [(61,.dc 0x97d56)])])])]),(37,.ds 0x12c [(75,.dc 0x5552f3aca623c8312c27)])]),(15,.s 0 0x19000004180084008005 0x4000002180408140012 0x40000000200a8048217 [(48,.s 0 0x1008001002484008004 0x100200000200c540016 0xa000000488548202 [(44,.dc 0x59c0e)]),(22,.ds 0x99a4464cb2 [(75,.dc 0x259899fc629624b5163ac4b),(37,.ds 0x5892c [(43,.dc 0x261949dc5692f450b708c0e)])]),(37,.ds 0x12c [(43,.dc 0x7715f4b5142904e08c15),(44,.dc 0x25259cd429c230500e)])]),(0,.ds 0x94406 [(31,.s 0 0x1000006180083420001 0x500000408000c150010 0x40000200000aa060211 [(75,.ds 0x25c [(43,.s 0 0x82080000201 0x2002000530010 0x2002000080510201 [(18,.dc 0x18b3fc9623c4d)]),(37,.ds 0x12f [(18,.dc 0x9698b5992c3fcde2588f21c23),(27,.dc 0x25d4b0ff378a722c8713823)])]),(37,.ds 0x12c [(43,.ds 0x25162d5a35cc72dca721c23 [(18,.c 0 0x800080087000201 0x4000802080000070010 0x4000002002080040211)]),(50,.ds 0x192 [(22,.dc 0x945af654ff3788b13c23),(24,.dc 0x2513fcde31c9622c23)])])]),(37,.ds 0x12c [(50,.ds 0x192 [(25,.ds 0xce [(18,.dc 0x1944bcca)])]),(75,.ds 0x25a5994d [(43,.ds 0x259 [(61,.dc 0x25c62d2f4588f)])])])]),(31,.ds 0xfe [(18,.s 0 0x1d000006180004040012 0x211800a1010200 0x4000022002081050216 [(25,.dc 0x912277fda962982378cf20c4b),(17,.s 0 0x5000000182008040016 0x11108007002080020004 0x41080200000a8060212 [(24,.c 0 0x15000007180028040002 0x1000000180081020210 0x40000000020a9040206)]),(27,.dc 0x62cde)]),(27,.s 0 0x1100000700200d500006 0xd000040002086020014 0xc00006000008b500202 [(16,.dc 0x25e6c4ce21c0f)]),(37,.ds 0x12c [(75,.dc 0x9758a61d6257cef2c8a62184f),(50,.dc 0x1923380f)])]),(37,.ds 0x12c [(50,.dc 0x4bcc22d8a620c27),(75,.ds 0x25e [(1,.dc 0x25f5912e450df2d8a425c86)])])]
private def c15b_21 : Cert := .s 0 0x400100000200e54040a 0x1023142625018200 0x88000a614040955800e [(76,.s 0 0x40160683108400 0x2800100409570008 0x28600202aa448208 [(37,.ds 0x4b11329c8e [(24,.c 0 0x2800140409040408 0x401206a1020200 0x2840022088060008),(44,.ds 0x167 [(59,.s 0 0x2800100000540400 0x1202a0038200 0x2800022280568000 [(53,.dc 0x98dd96b5664b04d)])])])]),(41,.s 0 0x400180000200e04040d 0x101002002404138004 0x100800020008068209 [(24,.c 0 0x400000210040904040f 0x1080102401020000 0x100002200804020f),(1,.ds 0xe [(59,.dc 0x221765bb6bd672988b),(44,.dc 0x1672988b)]),(44,.dc 0x22677d6634ca725c8b1f81f)]),(17,.s 0 0x100002140401020409 0x4002001100629540202 0xc90200400000856000f [(31,.ds 0x2523f81f [(53,.ds 0x6512d [(60,.dc 0x223791674b08b1340e),(59,.ds 0x1df [(1,.c 0 0x4102080000402 0x100801002008560000 0x820000088540602)])]),(37,.ds 0x12c [(24,.s 0 0x4001002002081000406 0x10100110200806000d 0x1000a904020b [(50,.dc 0x221654ff378c72584f07806),(59,.c 0 0x2100009040403 0x11000a1020200 0x800000002088060007)]),(44,.dc 0x9652d)])]),(53,.ds 0x6512d [(60,.dc 0x25188de46b5674b08b1340e),(59,.ds 0x1df [(1,.c 0 0x4140008540402 0x800005102200020000 0x800020002008540202)])]),(37,.ds 0x9652d [(50,.c 0 0x400000000000954000b 0x2001120600 0x400200806040b)])]),(0,.ds 0x6 [(22,.s 0 0x1006040482008401 0x1004100628400208 0xa010008a408009 [(37,.ds 0x12d [(53,.dc 0x1e364d2c44c4d)])]),(20,.ds 0x1df6a5665591637ca71f81f [(49,.dc 0x18a3f8ce),(31,.dc 0x965e36e5935912d3f8ef2904e)]),(31,.ds 0x598ff [(49,.dc 0x965ed779b96a58a33c83)])]),(31,.ds 0x1663fc0f [(49,.ds 0x18a [(25,.dc 0x2277b5b96a4cf20c14)])])]
private def c15b_22 : Cert := .s 0 0x9001006100085039004 0x1910100500000c54000e 0x200000a857820a [(55,.dc 0x2267f1ef6f55c4b4ce12c06),(71,.s 0 0x8022100081119200 0x400880108002a120000 0x48008200820ab018200 [(0,.s 0 0x8042080083029001 0x8000180028150208 0x80004010208a168009 [(53,.dc 0x949dc)]),(1,.ds 0x7649707c0f [(25,.c 0 0x118000a14100a 0x1080001000a0110200 0x90800000208804100a)]),(3,.ds 0x9462325c1f [(25,.c 0 0x118200a040008 0x108002002080110000 0x1080201000a8040208)]),(18,.dc 0x33097)]),(25,.s 0 0x11001005080082000007 0x100100610000815100c 0x100000201000a804120b [(22,.ds 0x1934b0b7 [(12,.ds 0x98c66 [(0,.dc 0x2416296257ceb33cb21944e)])]),(37,.ds 0x12c [(50,.dc 0x648ce29c6512c0f)])]),(43,.ds 0x25d8995f4b0b220c6512c06 [(76,.ds 0x985ed77db56b95a318b722c4e [(12,.dc 0x7bdb7)]),(20,.dc 0x9658b568a323c671340e)]),(0,.ds 0x20c06 [(37,.ds 0x12d3ac4b [(53,.dc 0x1924b0d322c4d)])]),(37,.ds 0x12c [(75,.c 0 0x210200854000a 0x10020a0038200 0x800000000008857800a),(50,.c 0 0x200954100a 0x100020002080038200 0x2400008855820a)])]
private def c15b_23 : Cert := .s 0 0x8061c0209041009 0xa044080206138000 0xa84002002a068209 [(22,.s 0 0x10080021c0002029001 0x1009004080608400008 0x2000002a428209 [(55,.dc 0x7e5bd5592d4590c330b219c4b),(37,.ds 0x12c [(43,.ds 0x771574b8cc2c867 [(15,.c 0 0x4000000002000400009 0x2082400008200 0xc0000009209)]),(63,.ds 0x1f9 [(75,.dc 0x7fd8f5995745cde2c88b1fc1e)])])]),(53,.c 0 0x180100416200c040009 0x1001002082606120000 0x2018020a060209),(34,.s 0 0x9800000000407128001 0x80080429150008 0xa000a068209 [(12,.ds 0x67 [(43,.c 0 0x80002009201 0x2080080406170000 0x802000002400148201),(37,.s 0 0x1000040002006029001 0x500200000240c150000 0x400204002002a068201 [(63,.s 0 0x2404041001 0x22026038200 0x800080020402068001 [(27,.c 0 0x20402008201 0x8000040c071000 0x800000002008049201)])])]),(37,.dc 0x6f54f4b4de33c9623c7f12c1e)]),(74,.ds 0x25729c8b [(15,.s 0 0x10010041c2004008001 0x100100000222c041208 0x802000160008049009 [(55,.dc 0x1e96f54a4b4a4),(20,.c 0 0x40000000a2000008201 0x4102228100008 0x140008109209)]),(37,.s 0 0x100100414000d041009 0x10010040a0224030200 0x8000801a2208060009 [(20,.c 0 0x40000000a2000120001 0x100228101208 0x4142008021009)])]),(37,.ds 0x12c [(50,.c 0 0x40002003029001 0x800002008150208 0x84400000a168009),(43,.ds 0x15f [(61,.dc 0x1ed3504b)]),(33,.s 0 0x1000002142007029001 0x100000000220c140208 0x880008000000a168009 [(16,.dc 0x97e478fd2d430de3309620c1e)])])]
private def d15b_0_ch0 : List (Nat × Cert) := [(30,c15b_1),(58,c15b_3),(56,c15b_8)]
private def d15b_0_ch1 : List (Nat × Cert) := [(51,c15b_9),(73,c15b_11),(57,c15b_14)]
private def d15b_0_ch2 : List (Nat × Cert) := [(52,c15b_18),(23,c15b_19),(4,c15b_20),(10,c15b_21),(31,c15b_22),(0,c15b_23),(27,.s 0 0x1d80100400200c540006 0x1023042601038004 0x4000022060409558202 [(55,.c 0 0x200204000b44100a 0x100001020602108200 0x208102220844820a),(25,.s 0 0x200406020a54000a 0x11801002002602010004 0x1180302000200854020e [(48,.c 0 0x200100200a54000e 0x8000042400010204 0xa02004040854100a),(12,.ds 0x53462 [(50,.dc 0x64c87)])]),(12,.ds 0x67 [(16,.c 0 0x15001002042008041006 0x1001001002600010204 0x14800005020208040202),(15,.dc 0x62d875554f44d0f1944f)]),(3,.ds 0x1e [(74,.ds 0x251 [(68,.ds 0x223 [(33,.dc 0x2529123d885553504f)])])])]),(1,.s 0 0x900100414000554100a 0x90010050a0226038200 0xe10a020256800a [(71,.ds 0x8f5b14b514 [(53,.dc 0x23f609645692f42cca22c4d)]),(34,.ds 0x1b14b1133b4d22c8a31984d [(55,.dc 0x4b5142d8a61884b),(75,.dc 0x968b6)]),(37,.ds 0x9752c [(50,.ds 0x1b164865 [(24,.dc 0x19722c4d)])])]),(3,.s 0 0x50010000a200654000c 0x1001023142625018204 0x88000a6140401558008 [(76,.s 0 0xa000140401540008 0x80000a0622038200 0x20600a0202568008 [(37,.ds 0x6dd2d [(53,.c 0 0x20001a2002540008 0x8000042600020000 0xa020140400540208)])]),(17,.ds 0x15e2c88e [(20,.dc 0x6a4a7),(18,.ds 0x9719462986589525392d30897 [(74,.ds 0x251 [(68,.s 0 0x50010040a200004000c 0x1001000142601020004 0x24140421040208 [(71,.dc 0x23f5992f450c4)])])])])]),(18,.s 0 0x19001086142005041004 0x10a2606038000 0x190010a50a0222068204 [(71,.c 0 0x4000000080003038000 0x23100621041200 0x800022102400079000),(68,.ds 0 [(74,.ds 0x223 [(16,.dc 0x15c5352f43087)])])]),(37,.ds 0x12f [(50,.dc 0x94626648b7),(75,.dc 0x25d548b7)])]
private def d15b_0 : D1Cert := .plain (.s 0 0x40000031a0603528000 0x19801084100425110204 0x198010a50e0206029004 (d15b_0_ch0 ++ (d15b_0_ch1 ++ d15b_0_ch2)))
private def d15b_1 : D1Cert := .o 0 0x13000001002084028440 0x5300002002004410022 0xce00086000080438446 [(0,0x1,.ds 0x1c72e88314806 [(18,.dc 0x94629705a767d8a37c97),(27,.dc 0x946297058a37cbf)]),(23,0x10000000800000,.ds 0x67cba [(76,.dc 0x998df20c52),(27,.c 0 0x1000007002080008446 0x3100000002008810024 0xa500080000088808442)]),(56,0x100000000000400,.s 0 0x1300000900200c040020 0x1000002002004038442 0x840008e000008048466 [(68,.dc 0x22321c52)]),(18,0x8040000,.c 0 0x11000007002084018046 0x310000000200c060024 0xac00080000088058062)]
private def d15b_2 : D1Cert := .plain (.c 0 0x100100100200c04000e 0x1001000002084008044 0x8c0008000008804c04a)
private def d15b_3 : D1Cert := .plain (.dc 0x12c)
private def orbs_15b : List (Nat × Nat × D1Cert) := [(9,0x1ec601e0663303300,d15b_0),(5,0x318000000c30c30,d15b_1),(48,0x6300003000000000000,d15b_2),(37,0x2000000000,d15b_3)]
set_option maxHeartbeats 8000000 in
private lemma modes_15b_ok : checkModesOk5 l4_15b cands_15b modes_15b badCols_15b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_15b_ok : checkVmCompatOk cands_15b 0x7 0x7ff8 0x7ff8000 0x7fffff8000000 0xf8000078038000 0x1f00000780000038 0x7fe00001f8003c03c0 0x806300060880c40000 0x1018018181008000c40 0xe0e0c60e0211308b088 0x16320003204000000003 0x1bd4b5ad4a8225515515 0x1de95ad6950446a26a26 compat_15b = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_15b_ok : checkCandsComplete l4_15b cands_15b = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_15b_ok : checkAutsOk5 l4_15b cands_15b auts_15b orbs_15b = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_15b_nodup : cands_15b.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_15b_ok : chkMode_15b 0 (0x1ff1ffff1e26eff7ff7f - (0x1ff1ffff1e26eff7ff7f &&& foldOrbsD1 orbs_15b 0)) 0xcf4000f 0x8033c150 0x40200a807804f = true := by decide
set_option maxHeartbeats 8000000 in
private lemma init_inv_15b_ok : checkInitInv cands_15b auts_15b 0x1ff1ffff1e26eff7ff7f = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15b_0_ch0_ok : checkChG chkMode_15b compat_15b 0 0x40000031a0603528000 0x19801084100425110204 0x198010a50e0206029004 (1 <<< 9) 0x1f90bfff1e26efd7941f 6 d15b_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15b_0_ch1_ok : checkChG chkMode_15b compat_15b 0 0x40000031a0603528000 0x19801084100425110204 0x198010a50e0206029004 (1 <<< 9) 0x1f90baff1e26afd7941f 6 d15b_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15b_0_ch2_ok : checkChG chkMode_15b compat_15b 0 0x40000031a0603528000 0x19801084100425110204 0x198010a50e0206029004 (1 <<< 9) 0x1d90b8f71e26afd7941f 6 d15b_0_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb15b_0_ok : checkD1Cert chkMode_15b compat_15b 0 0xcf4000f 0x8033c150 0x40200a807804f (1 <<< 9) 0x1f90bfff1e26efd7941f d15b_0 = true := by
  unfold d15b_0; refine checkD1Cert_plain_s_of (by decide) ?_
  refine checkChG_append_of orb15b_0_ch0_ok ?_
  rw [show peelCh 0x1f90bfff1e26efd7941f d15b_0_ch0 = 0x1f90baff1e26afd7941f by decide]
  refine checkChG_append_of orb15b_0_ch1_ok ?_
  rw [show peelCh 0x1f90baff1e26afd7941f d15b_0_ch1 = 0x1d90b8f71e26afd7941f by decide]
  exact orb15b_0_ch2_ok
set_option maxHeartbeats 12000000 in
private lemma orb15b_1_ok : checkD1Cert chkMode_15b compat_15b 0 0xcf4000f 0x8033c150 0x40200a807804f (1 <<< 5) 0x1ff0019f00208cc78447 d15b_1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15b_2_ok : checkD1Cert chkMode_15b compat_15b 0 0xcf4000f 0x8033c150 0x40200a807804f (1 <<< 48) 0xde0108000208c04c04e d15b_2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15b_3_ok : checkD1Cert chkMode_15b compat_15b 0 0xcf4000f 0x8033c150 0x40200a807804f (1 <<< 37) 0x19c0108400008c04c04f d15b_3 = true := by decide
private lemma orbs_15b_ok : checkOrbsG5 chkMode_15b compat_15b 0 0xcf4000f 0x8033c150 0x40200a807804f 0x1ff1ffff1e26eff7ff7f orbs_15b = true := by
  unfold orbs_15b
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff1ffff1e26eff7ff7f - (1 <<< 9)) &&& compat_15b 9 = 0x1f90bfff1e26efd7941f by decide]; exact orb15b_0_ok
  rw [show 0x1ff1ffff1e26eff7ff7f - (0x1ff1ffff1e26eff7ff7f &&& 0x1ec601e0663303300) = 0x1ff0139f00208cc7cc7f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff0139f00208cc7cc7f - (1 <<< 5)) &&& compat_15b 5 = 0x1ff0019f00208cc78447 by decide]; exact orb15b_1_ok
  rw [show 0x1ff0139f00208cc7cc7f - (0x1ff0139f00208cc7cc7f &&& 0x318000000c30c30) = 0x1ff0108700208c04c04f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff0108700208c04c04f - (1 <<< 48)) &&& compat_15b 48 = 0xde0108000208c04c04e by decide]; exact orb15b_2_ok
  rw [show 0x1ff0108700208c04c04f - (0x1ff0108700208c04c04f &&& 0x6300003000000000000) = 0x19c0108400208c04c04f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x19c0108400208c04c04f - (1 <<< 37)) &&& compat_15b 37 = 0x19c0108400008c04c04f by decide]; exact orb15b_3_ok
  rw [show 0x19c0108400208c04c04f - (0x19c0108400208c04c04f &&& 0x2000000000) = 0x19c0108400008c04c04f by decide]
  rfl
private lemma solve_cls_15b {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_15b)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_init : ∀ u < cands_15b.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_15b.getD u 0) → (0x1ff1ffff1e26eff7ff7f).testBit u = true) : False :=
  solve_class_of_orbs5_gen modes_15b_ok vm_15b_ok comp_15b_ok auts_15b_ok cands_15b_nodup
    init_inv_15b_ok orbs_15b_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 hS_init (Or.inl root_15b_ok)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw2 hd0 hpm15
  have hK5 := K5_of_D4_eq_zero hd0
  have hd3 : ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card := by
    by_contra h; push Not at h
    obtain ⟨τ, hτ⟩ := n45_classify_k5_deg2 hlin hn4 hK5 (fun v => Nat.lt_succ_iff.mp (h v))
    have h3 := (w0_card_eq_of_masks (by decide : 16 < 17) hτ).symm.trans hw2
    exact absurd h3 (by decide)
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_star hlin hn4 hK5 hd3
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw2
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd0
  have hcase : cid = 15 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 2 && maskDisjOrd (n45TargetMasks c) == 0) || c == 15) = true := by decide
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
  have hnd15 : (n45TargetMasks 15).Nodup := by decide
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
  have hdeg15 : ∀ v : Fin 13, ((mapFam σ L).filter fun a => a.card = 4 ∧ v ∈ a).card = maskDeg (n45TargetMasks 15) v.1 :=
    deg4_eq_maskDeg hnd15 hL4_eq
  have hpm15_eq : ∀ t : Block13, (t.filter fun v => d4 v = 1).card = pop13 (blkMask (mapBlk σ t) &&& 0x248) := by
    intro t
    rw [← show blkMask ({3, 6, 9} : Block13) = 0x248 by decide, ← blkMask_inter, pop13_blkMask]
    have hfeq : mapBlk σ t ∩ ({3, 6, 9} : Block13) = (t.filter fun v => d4 v = 1).map σ.toEmbedding := by
      ext y; obtain ⟨v, rfl⟩ := σ.surjective y
      simp only [mem_inter, mapBlk, mem_map, Equiv.toEmbedding_apply, mem_filter]
      constructor
      · rintro ⟨⟨v', hv', hvv⟩, hy⟩; obtain rfl := (σ.injective hvv).symm
        refine ⟨v, ⟨hv', ?_⟩, rfl⟩
        change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1
        rw [hdeg_map v, hdeg15 (σ v)]
        exact (by decide : ∀ z : Fin 13, z ∈ ({3, 6, 9} : Block13) → maskDeg (n45TargetMasks 15) z.1 = 1) (σ v) hy
      · rintro ⟨v', ⟨hv', hv1⟩, hvv⟩; obtain rfl := (σ.injective hvv).symm
        refine ⟨⟨v, hv', rfl⟩, ?_⟩
        change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 at hv1
        rw [hdeg_map v, hdeg15 (σ v)] at hv1
        exact (by decide : ∀ z : Fin 13, maskDeg (n45TargetMasks 15) z.1 = 1 → z ∈ ({3, 6, 9} : Block13)) (σ v) hv1
    rw [hfeq, Finset.card_map]
  refine False.elim (solve_cls_15b hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7 fun u hul hu3 => ?_)
  obtain ⟨b', hb'3, hbm⟩ := hu3
  obtain ⟨hb'L, hb'c3⟩ := mem_filter.mp hb'3
  obtain ⟨t, htL, rfl⟩ := mem_image.mp hb'L
  have ht3 : t.card = 3 := by simpa [mapBlk_card] using hb'c3
  have hne2 : pop13 (blkMask (mapBlk σ t) &&& 0x248) ≠ 2 := by
    rw [← hpm15_eq t]; intro h2; exact hpm15 ⟨t, htL, ht3, h2⟩
  have hall2 : (List.range cands_15b.length).all (fun i =>
    (pop13 (cands_15b.getD i 0 &&& 0x248) == 2) ||
    (0x1ff1ffff1e26eff7ff7f : Nat).testBit i) = true := by decide
  have h := List.all_eq_true.mp hall2 u (List.mem_range.mpr hul)
  rw [← hbm] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h2 | hok
  · exact absurd h2 hne2
  · exact hok

end
