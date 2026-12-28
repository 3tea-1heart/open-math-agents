import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H4.R1.H1.R1.H1`
(isomorphism classes `['15a']`) via finite orbit-reduced 7-coloring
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

private def l4_15a : List Nat := [0xf,0x71,0x381,0x492,0x524]
private def cands_15a : List Nat := [0xc01,0x1401,0x1801,0x222,0x822,0x1022,0x142,0x242,0x842,0x1042,0x902,0x1102,0xa02,0x1202,0x1802,0x214,0x814,0x1014,0xc4,0x244,0x844,0x1044,0x884,0x1084,0xa04,0x1204,0x1804,0x118,0x218,0x818,0x1018,0xa8,0x228,0x828,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0x910,0x1110,0xa10,0x1210,0x1810,0x8a0,0x10a0,0xa20,0x1220,0x1820,0x8c0,0x10c0,0x940,0x1140,0x640,0xa40,0x1240,0xc40,0x1440,0x1840,0x1880,0x1900,0xe00,0x1600,0x1a00,0x1c00]
private def compat_15a (i : Nat) : Nat := (if i < 38 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xdeffffefffffffffff8 else 0xbdffffdfffffffffff8) else (if i < 3 then 0x63fef7bfffffbffbff8 else 0x1ffff3fffffeffffcf47)) else (if i < 6 then (if i < 5 then 0x1fffeafffffdffffaac7 else 0x1fffe5fffffbffff95c7) else (if i < 7 then 0x1ffe7fffffeffffff03f else (if i < 8 then 0x1ff1ffffffdffff7cc37 else 0x1fab5fffff7fffefa82f)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x1f96bffffeffffdf941f else 0x1eff7ff7f7ffffffa2af) else (if i < 12 then 0x1efeffefefffffff919f else (if i < 13 then 0x15fbfbdfbffffeff8a67 else 0x13f7f7bf7ffffdff8557))) else (if i < 16 then (if i < 15 then 0x63fef7bfffffbff80cb else 0x1fffff9fffffecf47fff) else (if i < 17 then 0x1fffff57ffffdaac7fff else (if i < 18 then 0x1fffff2fffffb95c7fff else 0x1fff9ffffff7ff03ffff))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x1ff1ffffffdffcc37f7f else 0x1fab5fffff7ffa82feff) else (if i < 22 then 0x1f96bffffefff941fdff else 0x1f7fdefffdfffa2affff)) else (if i < 25 then (if i < 24 then 0x1f7fbdfffbfff919ffff else 0x15fbfbdfbffff8a66fff) else (if i < 26 then 0x13f7f7bf7ffff8555fff else (if i < 27 then 0x63fef7bfffff80cbffb else 0x1fffffe7e7ef87ffffff)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x1fffff9f1fde87ff7fff else 0x1fffff52b57d87feffff) else (if i < 31 then 0x1fffff296afb87fdffff else (if i < 32 then 0x1ffffcfff9f07fffffff else 0x1ffff3ff1fd86ffffff7))) else (if i < 35 then (if i < 34 then 0x1fffeafab5785fffffef else 0x1fffe5f96af83fffffdf) else (if i < 36 then 0x1fff9ffff8077ffbffff else (if i < 37 then 0x1ffe7fffe607f7ffffbf else 0x1ff1ffff1e06eff7ff7f)))))) else (if i < 57 then (if i < 47 then (if i < 42 then (if i < 40 then (if i < 39 then 0x1fcdfffcde07ffffffff else 0x1fab5ffab405dfeffeff) else (if i < 41 then 0x1f96bff96a03bfdffdff else 0x1f7fdefab1755fbfffff)) else (if i < 44 then (if i < 43 then 0x1f7fbdf968f33f7fffff else 0x1eff7ff2a56dd7fffbff) else (if i < 45 then 0x1efeffe962ebb7fff7ff else (if i < 46 then 0x19fdfffc1f9eefffffff else 0x15fbfbda155cceffefff)))) else (if i < 52 then (if i < 49 then (if i < 48 then 0x13f7f7b90adaadffdfff else 0xdeffff8953ddffffffe) else (if i < 50 then 0xbdffff84abbbffffffd else (if i < 51 then 0x63fef7820799bffbffb else 0x1eff7f47f7ffd7fefbff))) else (if i < 54 then (if i < 53 then 0x1efeff27efffb7fdf7ff else 0x15fbfb17bfffcefe6fff) else (if i < 55 then 0x13f7f70f7fffadfd5fff else (if i < 56 then 0x63fef03ffff9bfcbffb else 0x1f7fc8fffdfd7fbfffef))))) else (if i < 67 then (if i < 62 then (if i < 59 then (if i < 58 then 0x1f7fa4fffbfb7f7fffdf else 0x15fbe2dfbffcfeffefe7) else (if i < 60 then 0x13f7e1bf7ffafdffdfd7 else (if i < 61 then 0x63fe07bfff9fbffbfcb else 0x1f2b1efffd77ffabfeff))) else (if i < 64 then (if i < 63 then 0x1f169dfffaf7ff5bfdff else 0x1eaa5ff7f76fffeffabf) else (if i < 65 then 0x1e963fefeeefffdff5bf else (if i < 66 then 0x19c1ffffdf9ffff7ff7f else 0x15a15bdfbf5ffee7ee7f)))) else (if i < 72 then (if i < 69 then (if i < 68 then 0x1390b7bf7edffdd7dd7f else 0xd895ffeff3fffeffefe) else (if i < 70 then 0xb84bffdfebfffdffdfd else (if i < 71 then 0x6020f7bfe7ffbcfbcfb else 0x63f8c7bf9fffb3fbffb))) else (if i < 74 then (if i < 73 then 0x63e6f63e7fffbffb3fb else 0x1e9fbde9ffffeffeffe) else (if i < 75 then 0x1d5f7bd5ffffdffdffd else (if i < 76 then 0x33e31b3ffff8ff8ffb else 0xfef78fffffbffbff8)))))))
private def modes_15a : List (List Nat) := [[0,1,2,3,4]]
private def badCols_15a : List (List Nat) := [[0x7ffffffffffff,0x7ffff801fff83f83ff,0xf8fef78fe399bccbccf,0x16b263fb2648f8c7fffb,0x17339f1b38578fff8c7b,0x0,0x0]]
private def auts_15a : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,2,1,3,5,4,6,8,7,9,10,11,12],[0,2,1,3,5,4,6,8,7,9,10,12,11],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,2,3,7,8,9,4,5,6,10,12,11],[0,4,5,6,1,2,3,7,8,9,10,11,12],[0,4,5,6,1,2,3,7,8,9,10,12,11],[0,5,4,6,2,1,3,8,7,9,10,11,12],[0,5,4,6,2,1,3,8,7,9,10,12,11],[0,4,5,6,7,8,9,1,2,3,10,11,12],[0,4,5,6,7,8,9,1,2,3,10,12,11],[0,5,4,6,8,7,9,2,1,3,10,11,12],[0,7,8,9,1,2,3,4,5,6,10,11,12],[0,7,8,9,1,2,3,4,5,6,10,12,11],[0,8,7,9,2,1,3,5,4,6,10,11,12]]
private def chkMode_15a (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x7 0x7ff8 0x7ff8000 0x7fffff8000000 0xf8000078038000 0x1f00000780000038 0x7fe00001f8003c03c0 0x806300060880c40000 0x1018018181008000c40 0xe0e0c60e0211308b088 0x16320003204000000003 0x1bd4b5ad4a8225515515 0x1de95ad6950446a26a26 badCols_15a m U b0 b1 b2
private def c15a_0 : Cert := .ds 0x39cdf2fc520ac14 [(14,.s 0 0x10400000581888000 0x10410108148000089 0x101004d908c089 [(53,.ds 0x6b836 [(19,.ds 0x9f [(3,.c 0 0x10100448880009 0x4000100100480084040 0x40001100080c8000049)])]),(16,.ds 0x21836 [(19,.ds 0x9f [(3,.c 0 0x100408884009 0x4000000108480090040 0x40000000000d8810049)])]),(6,.ds 0x36 [(19,.ds 0x1c727c06 [(3,.c 0 0x100408884009 0x4000100108480080040 0x40001000000d8800049)]),(56,.ds 0 [(51,.c 0 0x108101800009 0x100008450008040 0x10000011080c049)])]),(56,.ds 0 [(51,.c 0 0x100501884009 0x10100108411088000 0x10100000150808089)])]),(52,.s 0 0x4000000008401881400 0x10000004810800f5 0x40000200080900002c5 [(3,.c 0 0x1010000400880409 0x1020008481098240 0x3000009101824d),(15,.dc 0x1041fc3d),(32,.c 0 0x10000100881485 0x1020000101010274 0x300080010902c1),(16,.ds 0x79083 [(4,.c 0 0x40000000004800800c5 0x410890210 0x80908000d5)])]),(58,.s 0 0x10400100010808e41 0x10104801004800900a4 0x1000080008090088ac5 [(30,.c 0 0x1010000000080888e45 0x5000008008000090024 0x40100080000c0018ac1),(27,.s 0 0x10400000008880485 0x10400008080018a60 0x80000088098ac5 [(72,.c 0 0x5000000000480088041 0x10000000000088902a0 0x84888080c1),(34,.dc 0x94a07745142f89c0f415)])]),(44,.s 0 0x4000000108001881400 0x1000100181080075 0x40000000081800002c5 [(3,.ds 0x2516f9ad6793b394861fc1e [(60,.dc 0x1e46656631c8713c06)]),(15,.c 0 0x8180801641 0x1100108000008030 0x1801001800082c5),(16,.dc 0x9453d418e621c4f0fc3605806),(28,.c 0 0x1000818816c1 0x1100108011080030 0x11800000900002d5),(56,.dc 0x25771d3b4183605806)]),(51,.s 0 0x8081889800 0x1000008510000065 0x191088ac5 [(3,.s 0 0x40188000d 0x10100008481088a40 0x101000000d0008a4d [(60,.dc 0x790c7)]),(4,.c 0 0x10000008110800a41 0x84c1088010 0x10000000591088ac5),(56,.c 0 0x511880045 0x10100008401088a20 0x10100000150009ac5),(64,.c 0 0x1000000510880005 0x11000008481088020 0x100000001d1009085),(30,.dc 0x7913b3d4c22fc9c1383605006)]),(3,.ds 0x3949c07c07 [(34,.ds 0x45015 [(56,.s 0 0x40988040d 0x100a0000411098a40 0x10020008018008a4d [(72,.dc 0x909ad4ece52f887)])]),(56,.ds 0x244 [(55,.dc 0x1bd398c4)])]),(34,.s 0 0x409881485 0x100a0000411098a40 0x10020008018008ac5 [(72,.s 0 0x1000020000401899040 0x1000000000008080291 0x200084090182c1 [(28,.dc 0x11339cc22fc831383e09c06)]),(4,.ds 0x23 [(16,.c 0 0x10000008010800a41 0x8408090010 0x10000000018080ad5),(55,.c 0 0x4010000000411088a41 0x409880090 0x10000008018808ac1)])]),(56,.s 0 0x1010000000110881e45 0x1000020008001098024 0x100a0000151018ac1 [(27,.dc 0x2076b5043789e17c4f0f837)]),(19,.ds 0x9c [(32,.ds 0x94644791bd6b5063dcba18806 [(16,.c 0 0x1000000000048881405 0x1011000000100090a74 0x10000008148010a41)]),(0,.ds 0x7 [(4,.c 0 0x5000000000018880001 0x10100000000c0090a50 0x10000008098810a41)])]),(0,.ds 0x7 [(4,.s 0 0x4000000008008800081 0x800081c0010050 0xa00001988102c1 [(11,.ds 0x945bd6bce63087f1683d [(32,.dc 0x949b96a53d410c717c3e)]),(15,.c 0 0x4010000000180008241 0x148800090 0x100000080888082c1),(24,.c 0 0x10100000001810002c1 0x1010080000158800010 0x80988002d1)])])]
private def c15a_1 : Cert := .ds 0x2b [(60,.s 0 0x40050000001002c0409 0x1000008001490240 0x40000401016512c9 [(15,.ds 0x3fc7f [(22,.c 0 0x4000000000180208641 0x10008100600088 0x40100400804092c9)]),(53,.c 0 0x40000000400802804c1 0x100081006c0008 0x40300401804402c9),(28,.ds 0xe6 [(3,.ds 0xe5 [(42,.ds 0x25169952 [(21,.dc 0xaf)]),(31,.ds 0xff [(22,.dc 0xb2)])]),(31,.ds 0xff [(22,.dc 0xb215807)])]),(31,.ds 0xff [(22,.dc 0x1f5785a73f8ac1383e0d81f)])]),(71,.ds 0x23d450af [(12,.ds 0x39467 [(19,.dc 0x2574fd164189c20c6212c06),(0,.ds 0x6 [(16,.dc 0x13c4590620c4b)])]),(3,.dc 0xe52705207c07),(28,.ds 0xe53103e [(0,.ds 0x6 [(16,.c 0 0x40000000084000c0421 0x80802102d0 0x8000000004900d02e1)])]),(0,.ds 0x14807 [(4,.s 0 0x40000000084000c0001 0x20008081218250 0x8000200004810d82c1 [(32,.ds 0x106 [(19,.dc 0x9f)])])])]),(57,.ds 0x1ce [(3,.ds 0x394751341f05c07 [(19,.c 0 0x400001000000008040d 0x8004490044 0x10000014414249),(10,.ds 0x52 [(22,.c 0 0x400000000800040000d 0x200008010208600 0x22000001000840d)])]),(9,.ds 0xe513414 [(12,.ds 0x13c41ce735c9e20c4b05c06 [(18,.dc 0x2574f504398d418814)]),(0,.ds 0x2576b53c348c22788312c06 [(32,.c 0 0x4000010000105440001 0x5098610 0x100081000c8411)])]),(2,.ds 0x2bc14 [(28,.dc 0x39c9c)]),(28,.ds 0xe7 [(19,.dc 0x13d398d32708319c06),(0,.ds 0x13c394d32bc831d4670f806 [(24,.dc 0x4f4e73107314823)])]),(0,.ds 0x6 [(24,.dc 0x4f507310af1cc520f823),(16,.c 0 0x4100001000c5401 0x6000001002100d0 0x2100080000d00c1),(53,.dc 0x6b43e)])]),(34,.s 0 0x40000000004054900c0 0x84010c5410 0x40200000144556d0 [(15,.ds 0x116350b22b07e0f406 [(3,.c 0 0x400400000000464000d 0x40400c644 0x4000008400248449),(2,.dc 0x1f72bc14),(62,.dc 0x4f0d72dc73194520fc23)]),(21,.ds 0xaf1481f [(14,.c 0 0x4000000008000400089 0x20008401210040 0x200004110140c9),(2,.ds 0x15 [(53,.dc 0x45cb72b83f0dc2607814)]),(0,.ds 0x4f11731cb72ac870dc2307806 [(12,.dc 0x39865)])]),(3,.ds 0x5207817 [(6,.dc 0x257348b7258871c83705806),(0,.dc 0x945a635cb7258871c806)]),(2,.dc 0x257458c218814),(0,.ds 0x2c806 [(16,.ds 0x4f11320c4e [(19,.dc 0xe627c65)]),(26,.ds 0x7dd3c458d3 [(19,.dc 0x95df54ed14398d21944e)])])]),(62,.ds 0x7d414 [(3,.s 0 0x4000000000005490408 0x8081088045 0x402000009441804d [(14,.dc 0x7d9af2c8871d406)]),(7,.ds 0x6b4e51fc3e [(24,.dc 0x7dd3d41ce7310731482305806),(0,.ds 0x6 [(16,.dc 0x13c41cff21c7314823)])]),(28,.ds 0x958ff394c42d8721885205c07 [(4,.c 0 0x4000000015480005 0x4000000000080090054 0x4004000008090010041)]),(0,.ds 0x1ad418c41fc06 [(16,.c 0 0x4000000100085401 0x4000000000080090070 0x4004000008180010041)])]),(3,.s 0 0x100000056c0009 0x20008080298240 0x3000009005c24d [(10,.ds 0x15231c52 [(22,.dc 0x949ad685574f0ab27c5712c16),(26,.dc 0x949ad685574f0d327c4d)]),(42,.ds 0x157 [(9,.dc 0x13414)])]),(2,.ds 0x2bc14 [(28,.dc 0x39c9c)]),(28,.ds 0xe7 [(19,.s 0 0x4000000040000481410 0x8084090060 0x40094015650 [(0,.ds 0x7 [(26,.ds 0x25175da73f8d219c3609c06 [(10,.dc 0x949a14f4e634c52)]),(16,.c 0 0x40010081641 0x4000000000080094030 0x4000000008090010241)])]),(0,.ds 0x156394c42bc7519c4d0f806 [(16,.c 0 0x4000000008010240401 0x80800142f0 0x400902512c1)])]),(0,.ds 0x6 [(24,.dc 0x2575493d308730f823),(16,.c 0 0x4100401002c1401 0x4000001802142f0 0x100080800d02c1),(53,.dc 0x6b43e)])]
private def c15a_2 : Cert := .ds 0 [(55,.ds 0x6f564398c42bc9c19c06 [(3,.ds 0x37c1f [(10,.c 0 0x4010000100009640009 0x10200108001088400 0x2000000182c8609)]),(58,.ds 0x7509f [(27,.ds 0xdf [(10,.dc 0x811ce6e4b72b09e1484d)])]),(32,.ds 0x106 [(15,.ds 0x95e046ed3d410df2dcac18852 [(7,.ds 0x945cf6f5624ecb21685609807 [(18,.dc 0x949c9)]),(44,.ds 0x251739622c8af19c57 [(9,.dc 0x4f)]),(4,.dc 0xb2)]),(27,.ds 0xdf [(10,.dc 0xb614807)])]),(27,.ds 0xdf [(10,.dc 0x20473db9378ae278961fc4d)])]),(72,.ds 0x24437caf [(58,.ds 0x75c9c [(28,.c 0 0x50000000000006c0001 0x10002000080000300c0 0x2000000102d02c1),(0,.c 0 0x40004000000486c0001 0x600008000238040 0x2000000480d82c1)]),(28,.ds 0x39c9c [(3,.dc 0x394c72dcae2588713c3707806),(0,.ds 0x7 [(4,.s 0 0x4000200008000080081 0x8001630050 0x2000000114902c1 [(18,.dc 0x97)])])]),(3,.dc 0x9c07c07),(0,.ds 0x7 [(4,.s 0 0x5000000000148480081 0x1000000000101238250 0x80490982c1 [(18,.ds 0x96 [(7,.dc 0x3f)])])])]),(58,.s 0 0x40104001000482c0401 0x104000080006302c0 0x1000584d42c5 [(11,.ds 0xb21fc5f [(26,.ds 0xf53589f0f807 [(18,.c 0 0x200008010008801 0x40000804c040000 0x600000058048081)]),(7,.dc 0x3983d)]),(26,.dc 0x25173d6439cd21fc571343d),(15,.ds 0xb61fc07 [(7,.c 0 0x1060000000020c401 0x10400108048640000 0x200100048448085)])]),(44,.ds 0x166 [(3,.s 0 0x40000001000002c0409 0x80056b0040 0x100015454249 [(15,.dc 0xd42d87f05c07),(2,.dc 0xb613c15)]),(9,.ds 0xe513414 [(12,.ds 0x5913e41ce72708e20c4b05c07 [(26,.dc 0x945ce5893d4109e18806)]),(0,.s 0 0x4000000100111480201 0x1000050f0410 0x8110040611 [(15,.dc 0x167410d42dc7e14823)])]),(6,.ds 0x945ce5890739cc22707505c07 [(26,.c 0 0x1001040c1001 0x220000114008050 0x2200080100c8041),(4,.c 0 0x40000001001114c0005 0x1000012b8050 0x8110078045)]),(2,.ds 0x2bc14 [(28,.dc 0x39c9c)]),(28,.c 0 0x200108001480081 0x8004271410 0x2000000102c5491),(0,.ds 0x6a406 [(16,.c 0 0x1001000c5401 0x200000100210090 0x2001080000d0081),(24,.dc 0x95d644fd06310ab2587214823)])]),(2,.ds 0x2bc14 [(28,.ds 0x39c9c [(3,.c 0 0x40000000000006c0408 0x100000080012b0a40 0x10000000011450a4c)]),(3,.c 0 0x40000000000484c040c 0x100000000012b8a44 0x10000008049458a48),(27,.ds 0xdf [(10,.ds 0x52 [(22,.dc 0x2046a4b72b09e13c15)])])]),(3,.ds 0x3dce537c7507c07 [(10,.s 0 0x40000000000486c0408 0x100000000142b8201 0x10000008058448209 [(24,.dc 0x310ab)]),(19,.ds 0x9c [(26,.dc 0x6a4f535c06)])]),(28,.ds 0xe7 [(19,.dc 0x13d398d32708319c06),(0,.s 0 0x2000080014008c1 0x8004271410 0x2000000102456d1 [(64,.ds 0x8113b34877 [(16,.c 0 0x4000000008010040401 0x10000008000014010 0x10000000010051081)])])]),(27,.ds 0xdf [(10,.ds 0x14807 [(22,.dc 0x811a92dc9e13406)]),(0,.ds 0x7 [(14,.ds 0x75 [(7,.ds 0x3f [(18,.dc 0x96)])]),(4,.s 0 0x20000010d480081 0x10020000100238a50 0x10220008008098ac1 [(18,.ds 0x252725a94f0c72583d [(26,.dc 0xd7),(32,.dc 0x107)])])])]),(0,.ds 0x6a406 [(16,.c 0 0x40000000080002c0401 0x10000008100014a50 0x100000001402d1ac1),(24,.dc 0x95e043d8c21d45a1343e)])]
private def c15a_3 : Cert := .s 0 0x8010801080054000c4 0x4400008000245038 0x8054a00000142412cc [(16,.s 0 0x4000108000241018 0x4000000008080010660 0x480400000009024445c [(7,.s 0 0x500108000004410 0x4000008110250021 0x804500100110240095 [(60,.c 0 0x4004000100110240401 0x100080010080 0x4000008190240081),(31,.dc 0x8e9d45913d3f8570f82705806)]),(32,.ds 0x41806 [(4,.c 0 0x40000001001000c0005 0x100210254 0x1080000d0241),(19,.dc 0x2397d5644fc9c1c8520d816)]),(19,.s 0 0x140010000008541c 0x4001100000080090264 0x4000500108080000058 [(0,.ds 0x6 [(4,.dc 0x588e621c4e0d823),(58,.dc 0x8f5f5745644fcfe39436),(28,.dc 0x1f5785c15913b394871342e)]),(28,.dc 0x1f5785c14ece521c4d)]),(0,.ds 0x6 [(4,.dc 0x2517d48713c23)])]),(15,.s 0 0x50010010020d410 0x8014800081042000e4 0x8051801000040082d4 [(3,.s 0 0x500010000464000d 0x1100008084008244 0x80418000008024c249 [(10,.ds 0x70457 [(9,.c 0 0x4000000008080008405 0x80108004440008 0x10008044820d)])]),(22,.ds 0x7d9bd588ff2c8751584f05407 [(60,.c 0 0x1000100080408241 0x5008008100200400 0x40080001802096c1),(12,.dc 0x95df56e53f3f86512c3605806)]),(18,.s 0 0x10000018400c640 0x400108104041030 0x8005801000800492d4 [(60,.dc 0x9499f5910719406),(0,.ds 0x6 [(56,.dc 0x1c7598961fc6213c37)])]),(31,.s 0 0x108080008241 0x5000008000205430 0x8040800000802096d5 [(26,.c 0 0x4400100000009601 0x4001000840000f0 0x40000080840082c1),(58,.dc 0x1d45913b1c852)]),(0,.ds 0x6 [(4,.c 0 0x100104208241 0x4000000008104200010 0x48000800080000082c1),(56,.ds 0x1c1 [(51,.dc 0x7dd9f59107348af1944e0f436)])])]),(56,.ds 0x10718807 [(10,.s 0 0x1001012c0401 0x801080050800ac 0x40a000011424028d [(17,.dc 0x1f66bce722c4f0f42f07815)]),(19,.ds 0x7d5644ed062708b1c82f [(51,.ds 0x19f [(0,.c 0 0x1001040a4009 0x100108010080260 0x4100000110021249)])]),(17,.dc 0x7d5c74189623c4b0fc3707806),(51,.c 0 0x400010010524100d 0x1000080040002e4 0x41000001102442c9)]),(17,.s 0 0x400100101445410 0x4000081800200c5 0x40200000900456d5 [(3,.ds 0x8f5f6791af2707513c1e05406 [(10,.dc 0x95e397d5e16b45713416)]),(60,.c 0 0x10001000814802c1 0x50000081100e0400 0x40200001900416c1),(5,.s 0 0x4001001814200c1 0x4000400008100040420 0x48000000000900604c5 [(12,.dc 0x418b727062),(19,.dc 0x7459f4189c)]),(71,.ds 0x8f49e1884f [(53,.c 0 0x4000000008180000641 0x1080000e0010 0x8000001001800c02c1)]),(19,.ds 0x9e [(12,.dc 0x95df1418e6270651383605006)])]),(19,.s 0 0x4004400100000081418 0x108180080261 0x80440000019000525d [(60,.c 0 0x1000000180081441 0x1000108000480008 0x4020100190400249),(26,.ds 0x35c4d [(0,.s 0 0x100184080041 0x400108000081038 0x4420000190001259 [(10,.dc 0x252745a941cff35c520b81e)])]),(22,.ds 0xb2 [(10,.dc 0x7d5d44189f15c4d05806)])]),(10,.ds 0x1d45913b41cc414807 [(22,.c 0 0x40010010060008d 0x4000400008180200420 0x400402000009000068d),(31,.c 0 0x4000400100001240409 0x4001080850000a4 0x402000009424028d)]),(32,.ds 0x41c07 [(12,.dc 0x23d791bd4ed063504e05006)]),(31,.ds 0x78cfe [(71,.dc 0x94a3d751a95913b3104e09c06),(0,.ds 0x7d5bb34c4e09c06 [(5,.c 0 0x4400100015640001 0x4000400108080000060 0x40040000000902410c1)])]),(0,.ds 0x7 [(12,.dc 0x8f5e46f53b398d413806),(58,.dc 0x8e9d46f5644ece73487513806)])]
private def c15a_4 : Cert := .ds 0x67caf0ac14 [(17,.ds 0x911f56b48e0f806 [(24,.s 0 0x10101000401810200c0 0x1014000008108040021 0x8041000000980600c5 [(10,.dc 0x704e71583d)]),(58,.ds 0x8f601 [(27,.dc 0x95df1548df2dc9c14815),(28,.ds 0xe5 [(42,.ds 0x157 [(18,.dc 0x945d45489622c2e)])])]),(28,.s 0 0x10101000400800214c0 0x10100000080000c0025 0x8041000000900e00c5 [(22,.dc 0x2072dc9c05006)]),(64,.ds 0x201 [(71,.c 0 0x40100000001080c0401 0x100000081800210a0 0x8000000000880e1081),(27,.c 0 0x10000040180081485 0x10000008108460020 0x200000884c00a5)]),(27,.ds 0xdf [(10,.dc 0x2dc9e22c520bc16)])]),(28,.ds 0x9123d805f5558e5 [(55,.ds 0x1be3109c19c3e [(42,.c 0 0x4000400012c1401 0x10500008011400060 0x101800000106c00c1),(0,.s 0 0x104000000012c1401 0x104800080810000e0 0x40800000902c00c1 [(22,.c 0 0x4000000000010680041 0x8080281420 0x800000900014c1)])]),(12,.s 0 0x10000000400042c1005 0x1010000008004410064 0x8140000000106d0041 [(56,.ds 0 [(51,.dc 0x67807)]),(31,.dc 0x8e9f63fce6348b227065)]),(7,.ds 0x95df6554ff398c22b89621c06 [(10,.ds 0x56 [(0,.dc 0x4f0d220c57)])]),(0,.ds 0x94647811d4348c22b006 [(16,.c 0 0x18040000400102c0001 0x5000000000080090460 0x4004000008090240441)])]),(58,.ds 0x95a448ea0137c56 [(55,.dc 0x949bd558b72b09c14806),(16,.c 0 0x10104000000082c0405 0x4010400008080210060 0x40000000400c80d00c5),(15,.ds 0x678ff2587f0dc07 [(21,.c 0 0x4000400000080208445 0x400008048600020 0x8000000400c84080c5),(27,.dc 0x95e428f4fe2dc971f8520d806)]),(0,.ds 0x7 [(51,.dc 0x946047d5d4664f7348ac0f806)])]),(62,.s 0 0x5000000000104411444 0x1000000008185088024 0x40000800000c14980c0 [(27,.s 0 0x100000000010d480085 0x1000000008184008464 0x40200000880894c1 [(16,.dc 0x21c52),(55,.ds 0x1bf [(10,.dc 0x7d9bd27c3d),(15,.dc 0x7ddbd3f8df1f8670f436)])]),(56,.ds 0x1c6 [(16,.dc 0x945f77053d41cf6270830f806),(0,.ds 0x7 [(24,.dc 0x95e4271d0631006)])]),(0,.ds 0x7 [(24,.dc 0x30856)])]),(56,.ds 0x24437c52 [(55,.c 0 0x100000401092c1001 0x10000008100208460 0x800000080c84c1),(0,.ds 0x7 [(51,.dc 0x944d230806)])]),(27,.ds 0x37c07 [(10,.ds 0x52 [(22,.dc 0x257811a9548b72b09e05806)])]),(0,.ds 0x7 [(51,.dc 0x9463a66507348c427006),(10,.ds 0x52 [(22,.dc 0x1a93fcb62b07f)])])]
private def c15a_5 : Cert := .ds 0x11439c9c [(26,.ds 0x1a9398df35c5207c06 [(4,.dc 0x2573484d),(58,.ds 0 [(18,.s 0 0x408000404040400 0x10400008010008841 0x10008000410048ec1 [(27,.c 0 0x8400008c41 0x400000000800c040000 0x40000000004080482c1)]),(51,.dc 0x2517ddd73484d)]),(56,.ds 0x1c6 [(18,.s 0 0x8008004040400 0x10020008410008a40 0x10028000010049ec0 [(3,.c 0 0x4000000000408040409 0x10100000414008a40 0x10100008018048a49),(27,.ds 0x37806 [(10,.dc 0x57)]),(0,.c 0 0x10000008010008e41 0x28008404040000 0x100280004100492c1)]),(0,.ds 0x2517d5c16b59f3483f [(10,.c 0 0x4000000008008000489 0x8404088000 0x4020000418088289)])]),(18,.s 0 0x800c041008 0x8410008c40 0x18049ec8 [(53,.ds 0x6b406 [(7,.dc 0x2576a53f450d316852),(64,.dc 0x949a94f51434c52)]),(64,.ds 0x81c07 [(10,.ds 0x94a014f514398d31483f07c06 [(15,.dc 0)])]),(0,.ds 0x6 [(12,.dc 0x1944f)])])]),(21,.s 0 0x4000000000401414c40 0x180008000040120009c 0x58000800080004100cc [(12,.s 0 0x8400411000 0x8010208841 0x800080000410418845 [(72,.c 0 0x10209041 0x4000100000408610000 0x4000100008018408041),(56,.dc 0x67d13398df2bc831f85e0d806),(27,.c 0 0x4000000000000408845 0x408211004 0x8008209841)]),(58,.s 0 0x100000000840000cc00 0x4000000000400610040 0x48000800080004180c4 [(51,.c 0 0x400000400608841 0x800400008010204004 0x80000000041000c0c5),(28,.dc 0x2517513b45ce62b03605806),(27,.s 0 0x4000400000008600085 0x400000400218c40 0x8008008cc5 [(14,.dc 0x25137cb71f8720fc36)]),(0,.dc 0x4f1160d806)]),(56,.ds 0x251909be6b99e39c7f0dc07 [(7,.ds 0x6f53c458df3187e0f415 [(51,.dc 0x1c76653b450e6310af05806)]),(27,.dc 0x6edaf45cde31cac21c1e05806),(3,.ds 0x1e [(53,.dc 0x1af05806)])]),(15,.c 0 0x100000000840000cc41 0x8008600098 0x8000800004084080cd),(28,.ds 0x946428f53c458e53187505407 [(55,.c 0 0x4000000000401400089 0x411200c50 0x8010000cc9)]),(27,.s 0 0x1000000008008204c18 0x8401410040 0x8000800000096100dc [(53,.ds 0x1af [(0,.dc 0x8fdad458df2ac3e0d82307c06),(22,.dc 0x1ad4ed170fc14)]),(0,.dc 0x1172ac3e08c06)]),(0,.ds 0x2426e407 [(71,.c 0 0x8000000c89 0x20008401210050 0x8000200004010100c9)])]),(2,.ds 0x15 [(12,.ds 0xe537c67 [(56,.dc 0x945f767c62)]),(58,.ds 0 [(51,.dc 0x67ce6),(27,.dc 0xdf2dc52)]),(3,.ds 0xe537cb71481f [(56,.dc 0x7dd9f)]),(56,.ds 0x1f737c52 [(51,.dc 0x19f398c4)]),(27,.ds 0xdf [(10,.dc 0x2dc52)])]),(51,.ds 0x31006 [(58,.ds 0x8f5d6 [(15,.dc 0x257805d167d3c458731684b),(0,.dc 0x95e017459f394751683e)]),(56,.c 0 0x40000004010c5009 0x101000084110a8840 0x14100000010048ac9),(3,.dc 0x8f4e51d41f),(71,.dc 0x23d39867)]),(58,.s 0 0x100000000800002cc41 0x4000000008408450000 0x48000800000084680c1 [(9,.ds 0x3984e [(17,.c 0 0x4000400000008080401 0x400008400460000 0x4184c0201),(19,.dc 0x13b450de27087)]),(19,.dc 0x4ed14398de2708b21c37),(28,.dc 0x1bb458e522c3e)]),(62,.ds 0x1f5 [(7,.ds 0x6b4c41fc3e [(11,.c 0 0x4000008019400801 0x20008400038010 0x40a0000418018081),(56,.c 0 0x1004000000418004401 0x20008401038000 0x40a0000019018081),(27,.ds 0x37806 [(16,.dc 0x95e427c53d21c7214823)]),(0,.ds 0x6 [(16,.dc 0x2519093c458e521c7214823)])]),(3,.ds 0x394df07c07 [(10,.c 0 0x8009400009 0x800084000b8400 0x4020000418088409),(14,.c 0 0x4000000409480009 0x200084000b8040 0x402000001801c049),(56,.c 0 0x1004000000409080009 0xa00004110b8840 0x4020008018008849)]),(56,.s 0 0x8001029041 0x1000000008400094c00 0x10040200000100acc41 [(55,.c 0 0x411088c41 0x4000100008409080000 0x4004100000018009041),(27,.dc 0x242458df31c8b1c86516852)]),(27,.ds 0xdf [(10,.dc 0x7c5bb6a53d31cb72788314806),(0,.ds 0x7 [(14,.dc 0x2577c5a94f4c42dc831c806),(4,.c 0 0x4004000000409480001 0x200004010b8850 0x4020008008018841)])]),(0,.ds 0x1ad31006 [(16,.dc 0x2447c53d44ce620c67)])]),(3,.ds 0xe537c7507c07 [(10,.ds 0x52 [(22,.dc 0x1a92dc06),(56,.c 0 0x4000000008008040409 0x800084010b8000 0x200004190c8209)]),(56,.c 0 0x10000000004090c4009 0x100a00004110b8a40 0x10020008018048a49)]),(56,.ds 0x247 [(55,.dc 0x1bd398df3106714806),(27,.c 0 0x10000000004080c4c01 0x10020008401038240 0x100200000090d92c1),(0,.c 0 0x10000000004110c4c01 0x100200084010b8240 0x100200000100592c1)]),(27,.ds 0xdf [(10,.ds 0x14807 [(22,.dc 0x1a92dc06)]),(0,.ds 0x7 [(14,.ds 0x75 [(7,.ds 0x3f [(18,.dc 0x96)])]),(4,.s 0 0x4000000000409480281 0x100200004010b8850 0x10020008008018ac1 [(18,.ds 0x2584f [(7,.dc 0x3f)])])])]),(0,.ds 0x31006 [(16,.dc 0x13c44ce627c83),(53,.ds 0x1ad [(7,.c 0 0x1000000008400004c01 0x4000000008000460010 0x4800000000400440081)])])]
private def c15a_6 : Cert := .s 0 0x5001000000114404c04 0x1001000008085038044 0x1d101dcc0 [(55,.ds 0x1bd3f8df3109c19c3609c1f [(15,.ds 0x4107e [(56,.c 0 0x4000000000108000489 0x100008100008840 0x41000000080098c9),(0,.ds 0x6 [(10,.dc 0x2dc52)])]),(28,.ds 0x945f56f8e53085a15c3e [(3,.ds 0x7 [(10,.dc 0x6ed3c3fc9f07806)]),(0,.ds 0x2576e406 [(12,.dc 0x71cb71885e),(56,.dc 0x1c731052)])]),(56,.c 0 0x9080c89 0x80008101080040 0x40800001080010c9),(0,.ds 0x6 [(10,.dc 0x2dc52)])]),(4,.ds 0x410de17c26 [(19,.c 0 0x5000000000180480845 0x100000000005c0b0014 0x81d8000851),(0,.ds 0x4f4f608c06 [(7,.ds 0x3e [(28,.dc 0x251909f54f0fe394d72dc5a)])])]),(3,.ds 0xf6394de1d45f07806 [(10,.ds 0x2517d5ad35cb727052 [(15,.dc 0xd42d807),(31,.ds 0 [(22,.dc 0x2d807)])]),(56,.ds 0x251909f56b4d23109c1c816 [(51,.ds 0x7d99e3d45a05c07 [(26,.dc 0x5f)]),(30,.dc 0x31c14)]),(19,.ds 0x9c [(26,.dc 0x2517d9af3d4d2)])]),(56,.s 0 0x100000000010501dc44 0x100000000814c0a0085 0x40200000590988c1 [(51,.s 0 0x4000100000011088840 0x81050a4004 0x10000015400d8c4 [(0,.dc 0x2517ddc167cd21c806)])]),(19,.ds 0x35c9c [(27,.c 0 0x1001000000180085c45 0x500100000000c4b0004 0x4000000008188400841),(0,.ds 0x2573f8e52dc72188520d806 [(26,.dc 0x4fcd3)])]),(27,.ds 0x799043785f [(10,.ds 0x52 [(22,.dc 0x7d5e16b4fe37cb72387e0fc06),(0,.dc 0x7d9e16bc06)]),(0,.ds 0x750f806 [(60,.dc 0x7d9e16bc3d)])]),(0,.ds 0x2517d9af1c85a14806 [(22,.dc 0x2527c5a941c7e1dc5e15c36)])]
private def c15a_7 : Cert := .s 0 0x4010020000185618a40 0x81042e4410 0x100200400c10dded0 [(23,c15a_0),(52,c15a_1),(57,c15a_2),(44,c15a_3),(5,c15a_4),(34,c15a_5),(58,.s 0 0x580000000800008c404 0x408000801c230201 0x180400004005828c285 [(11,.ds 0x3f8b225c5e [(71,.s 0 0x400000080238800 0x4000080482c0001 0x8000000000d80f8001 [(7,.dc 0x39c3d)]),(2,.s 0 0x44000000086c0804 0x480800b8004 0x44000400d8258000 [(7,.c 0 0x4000400000080618800 0x400008018260004 0x400d8058884)]),(51,.dc 0x2517513b34806)]),(6,.s 0 0x4000000040080698040 0x80582e0001 0x8000800400d805c045 [(26,.dc 0x2517d5d4394d227c06),(72,.dc 0x2443d4af),(51,.dc 0x19f4f0f3394af27c06)]),(51,.s 0 0x814400000014608201 0x4000080802a4004 0x140000400d008c285 [(18,.dc 0xfe39c97)]),(22,.ds 0x3f8b2 [(10,.c 0 0x4000000000018600205 0x480800a8404 0x800400d8288681)]),(18,.ds 0x97 [(9,.ds 0x3dc4d [(42,.dc 0x95e445493d3984e05006),(31,.dc 0x2418e5d76e4fe39406)]),(31,.dc 0x23d3f8f7)]),(31,.ds 0xfe [(71,.c 0 0x4000000000058280401 0x100000080802b8200 0x8100000000d8018281)])]),(62,c15a_6),(51,.s 0 0x801000000015684804 0x101000080802a8240 0x8111000400d400d2c4 [(4,.ds 0xd22b89617c2605007 [(71,.ds 0x8e8c4 [(32,.c 0 0x10000000101208a41 0x100000081402e0010 0x8000000000400c8ad1)]),(32,.dc 0x4109e)]),(3,.ds 0x8f5563d8e53487517c1e05406 [(60,.ds 0x1e4 [(21,.dc 0x55cf52b85a),(18,.dc 0x54896)]),(18,.dc 0x15235096)]),(18,.ds 0x8e9e4418d431c961c85f05006 [(56,.dc 0x31016)]),(32,.ds 0x1043509e [(0,.ds 0x7 [(56,.c 0 0x1000000000508ca41 0x80081012a0000 0x10008040140209ac1)])]),(0,.ds 0x7 [(56,.dc 0x818d2310af1f8721784e0d806)])]),(2,.ds 0x2bc14 [(28,.ds 0x39c9c [(3,.c 0 0x400006c0408 0x100000080812b0a40 0x10000000091450a4c)]),(3,.c 0 0x400484c040c 0x100200000812b8a44 0x100200080c9458a48),(27,.ds 0xdf [(10,.ds 0x52 [(22,.dc 0x811a9558b72b09e13c15)])])]),(56,.ds 0x2476fc52 [(28,.ds 0x39806 [(16,.s 0 0x1000000048000001c88 0x80002d0001 0x400102c5289 [(6,.c 0 0x10000000000002c5009 0x1000000048000090040 0x40010250049),(64,.dc 0x949572789619c3f07c06)]),(24,.ds 0x94604558e5308751684d0f81f [(10,.dc 0x81dbd548e7310ae2584f0f41e)]),(3,.s 0 0x1000080040004280408 0x100000080002a0841 0x1010080000014004a49 [(18,.dc 0x35096)])]),(3,.s 0 0x4000000008048040409 0x20008005238a40 0xa000004905ca49 [(72,.dc 0x251909554ecf52b09c),(19,.ds 0x6edad27c831dc4d [(6,.dc 0x2516bd574f4d227072),(42,.ds 0x155 [(9,.dc 0x945524fc9c)])]),(42,.dc 0x25181dbb554ae1c85a)]),(27,.ds 0xdf [(55,.c 0 0x401082c1401 0x10000008101008a40 0x100800000092c8ac1),(72,.dc 0x2442bc07),(0,.c 0 0x10c2c4c01 0x10020008105238240 0x100200400090d92c1)]),(0,.s 0 0x10000000001042c4401 0x10020008105038a40 0x100200400412d9ac1 [(55,.dc 0x1bd54862)])]),(3,.ds 0xdf07c07 [(14,.dc 0x805563dce527075),(10,.ds 0x52 [(22,.c 0 0x4010000000048600009 0x100000480802a8400 0x200400d8088609),(19,.ds 0x9c [(26,.c 0 0x4000000008048000409 0x48084080000 0x200400d8080209),(28,.dc 0x55ce5)]),(28,.ds 0xe5 [(42,.c 0 0x10000040001240409 0x4010000008005030000 0x4000000008010240209)])]),(19,.ds 0x9c [(26,.ds 0x1a935c06 [(28,.dc 0x94607558ff394d217c4f0dc1e)]),(28,.dc 0x55ce5)]),(28,.ds 0xe5 [(42,.c 0 0x1001000040001240009 0x1011080000014430a40 0x10000008010640a49)])]),(27,.ds 0xdf [(10,.ds 0x14807 [(22,.dc 0x811ad558b72784f0fc06)]),(0,.ds 0x7 [(14,.ds 0x20155875 [(7,.ds 0x3f [(18,.c 0 0x10000000108044001 0x10020048181038000 0x20040089058081)])]),(4,.s 0 0x80000000800c6c0001 0x10020008081038a50 0x100200400892d8ac1 [(55,.ds 0x252 [(32,.ds 0x945bd54907308b7 [(15,.dc 0x949b94f50437c7e)])]),(72,.ds 0x948ab [(32,.ds 0x251911524f504308b72b83f [(15,.dc 0),(53,.dc 0)])]),(32,.ds 0x23d41cc2 [(15,.c 0 0x810000000104408a41 0x8108240010 0x10000040008248ad1),(53,.c 0 0x4010000008100400a41 0x800c2e0010 0x8100000401080c0ad1)])])])]),(28,.ds 0xe7 [(19,.ds 0x9c [(26,.dc 0x945524f4ff398d71885208c06),(0,.ds 0x6 [(16,.dc 0x95d524f4ff398871cc6214823)])]),(0,.ds 0x6 [(16,.c 0 0x4000000008010240401 0x10000008080014a50 0x10000040090251ac1),(24,.dc 0x25781156394c21d45a1343e)])]),(0,.ds 0x6 [(16,.c 0 0x40000000080002c0401 0x10000008180014a50 0x100000401c02d1ac1),(24,.ds 0x418c4 [(21,.dc 0x2574fcab1c85a14823)]),(53,.ds 0x1ad [(7,.s 0 0x800000008180620001 0x4001000008004044410 0x40000000401c0260491 [(72,.dc 0x2422dc23),(11,.dc 0x2516bcd217c23)]),(30,.ds 0xf7 [(14,.dc 0x6a53c418f52bc73)])])])]
private def c15a_8 : Cert := .s 0 0x1180000230050548000c 0x1004018d1610 0x1180004000810484141c [(58,.ds 0x75cdf [(42,.c 0 0x100004000400080c0407 0x20400200004410200 0x1002004020800c4d0007),(1,.dc 0x8e8fe348ba1580f),(31,.s 0 0x1820008200084c00404 0x100000010000c0d0205 0x200481080880c0401 [(76,.dc 0x99d64),(49,.ds 0x18a2fc9e [(71,.dc 0x239825d467cff3789614806)])]),(0,.c 0 0x80060030000cc00001 0x4021004000d0600 0x2420084080c0401),(10,.dc 0x2397518f45cde348ba27896)]),(42,.ds 0x15734896 [(73,.ds 0x2447919e0500e [(56,.dc 0x24f6c55237cd31484f),(27,.dc 0x15241cde35cb714826)]),(51,.ds 0x3806 [(60,.dc 0x790c7),(56,.dc 0x98dc75bd5234cc21884f)]),(0,.ds 0x6 [(72,.c 0 0x10000000400090c1009 0x1000000200100490210 0x40208108450209),(27,.ds 0xde [(32,.dc 0x1043089e)])]),(1,.ds 0x2422d80e [(27,.ds 0xde [(32,.dc 0x244410c22c89e)])]),(27,.ds 0xde [(72,.dc 0x9116f54907308b718826),(32,.dc 0x1043089e)])]),(73,.ds 0x79162 [(56,.s 0 0x30000021005048c0004 0x100000800010c01020e 0xa1084080c000a [(10,.ds 0x56 [(44,.dc 0x1622fc0e)])]),(51,.s 0 0x801002100004cc001c 0x2001200000480080204 0x2000242108480040018 [(32,.dc 0x925c96798f59d0609c0e),(1,.dc 0x78dc95911413c0e)]),(31,.ds 0xfe [(71,.dc 0x24f8e5643fcde258520980e),(1,.dc 0x9116737cd22e85607c0e),(27,.dc 0x2443fcde350be27c9609814),(3,.dc 0x9118e598ff35cba2d89614814)]),(27,.ds 0xdf [(1,.dc 0x90a3f41cde35cb7258520980e),(10,.dc 0x2dc52)]),(1,.c 0 0x10010001004000c0412 0x801000000504c10208 0x800040008104cc041a)]),(31,.ds 0x9063a63cfe348ba03806 [(60,.ds 0x18a37cbf2dc621481f [(51,.dc 0x1e363cba2c8671380f),(45,.dc 0x3fcde2e8b22586715c1e)]),(27,.ds 0x37c1f [(10,.dc 0x239628d42fcb727852),(49,.dc 0x239628d42fc9e)]),(3,.ds 0x1f [(10,.dc 0x8e567350b727852)])]),(51,.s 0 0x801002300405c80004 0x1000100000010404020f 0x100000421085010c000b [(56,.ds 0x1c6450d231017 [(12,.s 0 0x100200104801204 0x100000021005040c0005 0x1403084000c0201 [(1,.c 0 0x83005048c0002 0x40108400080200 0x48008100041002)])]),(4,.dc 0x114348c409817),(12,.dc 0xd227066)]),(0,.ds 0x8e406 [(26,.dc 0x1664590437cd4278961481f),(72,.ds 0x904df [(56,.dc 0x91d6f41cde308be25862),(57,.c 0 0x10000020000090c1009 0x1000000200100490210 0x40208108450209)]),(27,.c 0 0x20004098c1409 0x200501490210 0x40208108c50209)]),(1,.c 0 0x10000001004090c141a 0x300505c90200 0x4020810cc4101a),(27,.ds 0xdf [(10,.dc 0x2dc52)])]
private def c15a_9 : Cert := .s 0 0x11800080208006c0000c 0xa00040000840b011000 0x1b8004a000001d00120c [(15,.ds 0x6e4d225c7e [(4,.ds 0x972448e93e45cd408c1403807 [(76,.dc 0x99d14),(27,.ds 0x25d905bd450d213c15 [(18,.dc 0x926424f11612c2703c06)])]),(0,.ds 0x2418e806 [(10,.ds 0x25d8e5bd69d162dc5212c1f [(26,.dc 0x1d46993d45cde2587f15c1e),(58,.dc 0x1d46e53d44c4e)]),(56,.dc 0x975c7378be2587f1944f),(3,.dc 0x25c4fcde2587f)]),(10,.s 0 0x208400008402 0x408c40208 0x8800080008008c4800e [(26,.dc 0x1d671d3d378d32587f13c1e),(76,.c 0 0x10000400200008c40008 0x400000400008600 0x10000000008408048408),(73,.dc 0x71d3c44cde2e8b62587f13c1e),(65,.c 0 0x800400008008c4000a 0x8400008600 0x800048000040804840e)]),(56,.s 0 0xb000000200404808004 0x900000800000c04020e 0x800840804800a [(55,.dc 0x6ed3f450de2587f1984d0780e),(76,.c 0 0x200408841008 0x10000100000400008200 0x100008008849208),(12,.c 0 0x20800c840006 0x100008400008200 0x100000008049206)]),(3,.ds 0x7c0f [(75,.dc 0x25c4fcde2587f0780e),(73,.ds 0x9259f [(55,.dc 0x6ed3f450de2587f0780e)])]),(1,.dc 0x2418e80e)]),(17,.s 0 0x18000002004010c1410 0x100000000084090a000f 0x1000000000001804161f [(22,.s 0 0x9020008200400480404 0x900040000800802101e 0x2042800041808161a [(0,.ds 0x20966406 [(10,.c 0 0x408080409 0x200002084004a0000 0x20000200018400209)])]),(51,.ds 0x25c92a397519e4589e [(12,.c 0 0x100000000004000c1007 0x800100208410020000 0x108001002000100c0207),(4,.c 0 0x1a0000000004110c0007 0x82004000a0210 0x10000008208010040207)]),(56,.dc 0x97a4e6b452),(65,.ds 0x83897 [(12,.dc 0x2418e462)])]),(4,.ds 0x25e27c9709c0f [(24,.c 0 0x10800000200419840007 0x8401000010 0x10000000008018040207),(73,.c 0 0x80000000800ecc0012 0x2000000008402010200 0x20000000004180c0016),(0,.c 0 0x1020800ecc0001 0x20008008402010010 0x200380004180d0201)]),(19,.s 0 0x1000000208004c8000e 0x3000410000408091004 0x200043000801800120a [(51,.ds 0x97e3a [(76,.dc 0x262759c75bd3b450be2dc66),(0,.dc 0x975d167d3b450e61944e07c06),(56,.dc 0x9764a71d6f450e734c6213c15)]),(0,.s 0 0x200418880601 0x1800080008404080008 0x98000a000001c001209 [(22,.ds 0xb2 [(10,.dc 0x2596f5a96996f39cb713c1e)]),(16,.s 0 0x10000008881409 0x100200410090200 0x110208018000209 [(58,.dc 0x90a3f6856a450e62fc4b)])]),(10,.s 0 0x1080008020040488040c 0x100000418490202 0x1080018000801c40000e [(52,.ds 0x979c16b53b394871341f [(73,.dc 0x23d71d3e34c8313c1e0540e)])]),(56,.s 0 0x1b000080200404880004 0x840808100a 0x190000a000001c00120e [(16,.ds 0x13d20c4b [(28,.dc 0x99e5f91d3e1881e05c0e)])])]),(10,.ds 0x52 [(22,.s 0 0x20000208402400400 0x1000008000800a00000f 0x2002000041840020f [(52,.c 0 0x1000000000800200040f 0x20010208400400000 0x1002001020001040020f)]),(0,.ds 0x8e5a625806 [(26,.dc 0x20f744d7),(55,.dc 0x20f745bf5bd3b450de328c4)]),(1,.ds 0xf [(75,.dc 0x25e2581f),(73,.dc 0x2396eda74f91434cca25c0e),(18,.ds 0x97 [(24,.dc 0x23f71db94ed14378c42580e)])]),(18,.ds 0x97 [(24,.dc 0x99e396fda6378c607c17)])]),(0,.ds 0x9063a6e4d225806 [(56,.dc 0x969c75bce7378ca308be1944f)]),(56,.ds 0x34896 [(51,.c 0 0x1a00000000000784100e 0x8000100200417000200 0x1000010020801004020e),(1,.s 0 0x800010020001f800002 0xa000020000403051200 0x2000120008418041002 [(3,.s 0 0x200000020800780000a 0x9000080000407050000 0x90000a000801004020a [(27,.s 0 0x100000020040d04000a 0x8403810200 0x80000a000800a84000a [(73,.dc 0x24a)])])])]),(1,.dc 0x2418e9d66e4de348961980e),(18,.dc 0x9063a6e4de34896)]
private def c15a_10 : Cert := .ds 0x17 [(15,.ds 0x3fc961fc23 [(32,.s 0 0x102140100809414 0x10008148440004 0x112100048448210 [(73,.ds 0 [(51,.dc 0x24a63d674f44b)])]),(3,.ds 0x5f56a554f52e8b612c1e [(49,.ds 0x73dc76853d2f814 [(73,.ds 0x249 [(51,.dc 0x19e)])]),(56,.ds 0 [(51,.dc 0x929c759c16),(73,.dc 0x24971d7c591524ecf613c15)]),(73,.ds 0x249 [(51,.dc 0x679622f8b2)])]),(45,.ds 0x5a8ba [(42,.ds 0x6855537cb225c7e1945612c26 [(58,.dc 0x1d169d9f55815),(56,.dc 0x69d9f14816)]),(56,.dc 0x719a13d4df25c7e1944b),(22,.c 0 0x200080408404 0x410100048001214 0x4101080c8009410)]),(56,.ds 0 [(51,.dc 0x24f719623cc971f86713815),(23,.c 0 0x902108000809400 0x800008008000204 0x102900048008004)]),(23,.ds 0x62cba [(47,.dc 0x93dd76857d3f8df1f86213c16)]),(22,.ds 0xb2 [(42,.c 0 0x800048000408410 0x2000c00008008001200 0x2000400040008009414),(10,.c 0 0xa02808080008400 0x20810108048400200 0x202101000c8408004)])]),(23,.s 0 0x2000400300049881404 0x808808100090004 0x2000c28900159011200 [(3,.ds 0x63c1f [(47,.c 0 0x880000888040c 0x2000020000081090204 0x2000028008089800008),(31,.ds 0x19959cfe [(27,.dc 0x925af6293d3fcc72f88312c1e),(30,.dc 0x925af67d3e3fcf33104f07815)])]),(4,.s 0 0x2000800208180800004 0x802108049080010 0x20100199080204 [(47,.c 0 0x2020000800008880004 0x20000081090214 0x2020020008089810200),(16,.c 0 0x2020010308008880000 0x20081c0010210 0x20010100198090204)]),(49,.s 0 0x2000820008081801600 0x2081a008008090000 0x2020038000099080204 [(32,.c 0 0x20018000108881404 0x2000022000101010204 0x2020038008009080200)]),(31,.c 0 0x2000c10308009801400 0x20800008080090204 0x20204109000d9081004)]),(3,.ds 0x2d81e [(24,.s 0 0x1014800102000c 0xaa00000040604 0x1aa08050060408 [(27,.c 0 0x2a0000804040c 0x48081020004 0x40089040208),(31,.c 0 0x2b00041040408 0x8081020004 0x1000d004020c)]),(19,.ds 0xff3949f [(45,.dc 0x6bd9f5a9574ec9c21c14),(56,.dc 0x93da7679674ecf737c9c21814),(73,.dc 0x24973d9f4ec9c21c14)]),(73,.ds 0x249 [(51,.c 0 0x2000002940042440008 0x100808082020200 0x1020000d044020c),(31,.dc 0xff39496),(56,.dc 0x93da159d573dce525816)]),(56,.dc 0x83dc76a4e52588f12c15),(31,.dc 0x5a8ff39496)]),(19,.s 0 0x2a40110480604 0x5101080480a0014 0x530300158401210 [(16,.ds 0x86 [(28,.c 0 0x2000800148080011200 0xa02008000080410 0x200000090090604),(31,.c 0 0x2000012b00048081404 0x80090214 0x20000101080c8011200),(73,.c 0 0x112940148080414 0x2000000000100010204 0x2000110108048080010)]),(31,.ds 0x24e5a8fe39467 [(22,.ds 0xb2 [(10,.dc 0x93dd16bda6598ff3d4de2d84f)])]),(73,.ds 0 [(51,.dc 0x24a63d7f5893d3cc23),(59,.dc 0x93dc64f4f337823)])]),(22,.ds 0x2c823 [(42,.dc 0x9260e745a967ce52d86213c15),(31,.ds 0x16a3fce5 [(10,.dc 0x9260e745a93ccb613c15)]),(10,.dc 0x9260e75da95a8f3394b613c15)]),(4,.ds 0x23 [(16,.ds 0x249739a1588fe3cc86 [(27,.dc 0x7256a554ff2588713c16)]),(31,.c 0 0x802b0800a040000 0x20008200080c3020210 0x2000020100099040204)]),(56,.ds 0 [(51,.dc 0x9299e6397e588f330862)]),(31,.dc 0x1af6856a3fce531c9613c15)]
private def c15a_11 : Cert := .ds 0x1c7 [(45,.ds 0x16a2e81e [(51,.s 0 0x100308004808000 0x1000000000800004020b 0x1000010014004004900b [(75,.ds 0x25c4ec4e [(44,.dc 0x167)])]),(42,.s 0 0x1000800208000008600 0x1000088000800c04000b 0x4000804920b [(75,.dc 0x25c4fcde2587f12c1e03806)]),(0,.dc 0x25d6846513c06)]),(51,.s 0 0xa000902108000009000 0x1000080000810004020b 0x1000010294014004800b [(23,.ds 0xba [(75,.ds 0x25d [(30,.dc 0xf7)])]),(26,.ds 0xd2 [(73,.dc 0x925c76798f59d062587f0780e),(12,.c 0 0x802148100041003 0x900008004008200 0x100800140048203)])]),(32,.s 0 0x1000000048104809402 0x1300000200010c000201 0x2000080008048008203 [(44,.ds 0x929bb5893d34c9715c4e03c06 [(75,.dc 0x25d5913f418961fc5212c0e),(23,.c 0 0x10000000100100801403 0x100108000008200 0x10000180000100008203)]),(75,.ds 0x974f3 [(18,.dc 0x6998a4fcf6378961fc4b03c06)]),(18,.c 0 0x1100000204010c041403 0x1000180000144008200 0x10000100008008048203)]),(0,.s 0 0x8000802840000009601 0x800089090004c040008 0x10108048048209 [(72,.c 0 0x800008008841009 0x902008040008200 0x100840008848209),(23,.c 0 0x8000800900008801409 0x8000902800040008200 0x100108008008209)]),(3,.ds 0x1e [(23,.ds 0x62cba [(47,.ds 0x99a4a919c16f9a15f13d15c4b [(27,.dc 0)]),(73,.ds 0x24a [(10,.dc 0x9244b)]),(65,.ds 0x263 [(75,.dc 0x971c14f44b)])]),(73,.ds 0x925bb [(72,.dc 0x9298b5f4f313c0e)]),(65,.c 0 0x9000002848004008402 0x1900009010004c040008 0x1010804804820a)]),(23,.c 0 0x902008000809402 0x2020810108048000200 0x2020112900048008002),(65,.ds 0x263 [(75,.c 0 0x8000002040000008402 0x8000010100048040200 0x10108048048002)])]
private def c15a_12 : Cert := .ds 0xff2587f03c07 [(56,c15a_11),(57,.s 0 0x1000002a08100008402 0x1100049010014c041018 0x41010804804921a [(75,.ds 0x25c08c07 [(32,.ds 0x9698b4f4b713806 [(1,.dc 0x5612c26),(10,.dc 0x25d6293b)]),(22,.c 0 0x12308048400009 0x8000008612 0x800001010004800841b)]),(51,.ds 0x9993d350b212c06 [(73,.c 0 0x890010444000a 0x2908040008010 0x800810004820a)]),(0,.ds 0x4f4d412c06 [(55,.ds 0x5f04e [(22,.ds 0xb2 [(10,.dc 0x57)])]),(22,.ds 0xb2 [(10,.dc 0x751a6598f63787f15c1e)])]),(22,.ds 0xb2 [(10,.dc 0x750b7)])]),(32,.s 0 0x1000000048104809402 0x300000200014c000211 0xa800080008008008203 [(76,.ds 0x26659d3d3dcb725c4b [(4,.ds 0x27 [(22,.dc 0x588f313c23)])]),(60,.ds 0x1a759cf725c4d [(51,.ds 0x24a67d623ccbf [(0,.dc 0x791996293d41cb713806),(22,.dc 0x2497918a555073d4b21944b)]),(22,.ds 0x18a554b21944b [(10,.ds 0x639624ecf51584f [(52,.dc 0x78da14fc4d)])])]),(44,.ds 0x249588bf2c89719c5712c27 [(0,.dc 0x6e53b13806),(51,.dc 0x8e99e59d3c418d22e8961fc65)]),(22,.ds 0xb7 [(73,.dc 0x2416e58e5553b3d4b215826),(0,.s 0 0x100408201 0x2048140001410 0x8000002040040009611 [(27,.dc 0x9660f629524f4df2dc6214823)])]),(18,.ds 0x628f725c4b [(4,.ds 0x23a6e58b3cc4d [(75,.ds 0x25a [(42,.dc 0x259)])])])]),(4,.s 0 0x18800800a00084c08003 0xa000802800048000210 0x12000000008088008203 [(42,.ds 0x156 [(76,.dc 0x98d3c2dc9713426),(1,.dc 0x97d554f09712c26),(18,.dc 0x97d3c25c4d)]),(44,.ds 0x25d8f5bd59d3c25c4e [(76,.dc 0x16f588bf2dc4d),(1,.ds 0x25c8e9b94f84d [(31,.ds 0x9753c12c27 [(73,.dc 0x249)])])]),(18,.ds 0x99e4225c4e03c07 [(73,.ds 0 [(1,.ds 0x905a75f53c3dc4b0980e [(31,.dc 0x24913423)])])])]),(23,.s 0 0x8000800a00080808601 0x18001c82900040001008 0x4021080c0009209 [(73,.ds 0x24a [(27,.ds 0x37c0f [(49,.dc 0x926476293c3fcde2f87f1341e),(10,.dc 0x2493fcde1fc4f0780e)]),(10,.c 0 0x1802900080008402 0x1800008000800208 0x800080c080840a),(1,.dc 0x1e46e57d5893f3d4bf12c0e)]),(27,.c 0 0x10000802a08080008403 0xc00008008801208 0x1800040000008880900b),(1,.ds 0x975e16e5a75f53c12c0e [(51,.ds 0 [(60,.dc 0x6797c5913b3fcf51fc6513c1e)])])]),(45,.s 0 0x800208084408003 0xc10108048041208 0x4101400c804900b [(51,.s 0 0x8801c00200084408200 0x18001c0000800004000b 0x100000000400c004920b [(44,.dc 0x26659d3d19c4b03806)]),(10,.ds 0x56 [(0,.c 0 0x80001030804c440009 0x48080008600 0x901400c8048409)])]),(51,.s 0 0x18800800008084008003 0xc02108000041208 0x4029400c004900b [(60,.dc 0x24a791625493b2dc621380f),(73,.ds 0x929d95893b350b71380f [(71,.c 0 0x80a90800004000a 0x8000080c0008200 0x80000800008004820a)]),(22,.c 0 0x18000c0290000040000b 0x8000c00008080008200 0x100000000400c000920b)]),(3,.ds 0x2d81e [(73,.ds 0x2499123d791bd6853f3504b [(31,.ds 0x1a64ec4f [(1,.ds 0x6840e [(30,.dc 0xf5),(44,.dc 0x162)])])]),(65,.c 0 0x18000002840084008403 0x800001010004c440208 0x100000101080c844800b)]),(22,.s 0 0x18001c00900080408003 0x8001c02048040001400 0x100000020400c0009603 [(73,.dc 0x93de169d8a5553c3d4df1584b),(27,.dc 0x1e16297d548df2dc621484f)]),(65,.ds 0x263 [(75,.c 0 0x2048080008403 0x10108048040200 0x80000101000c8048003)])]
private def c15a_13 : Cert := .ds 0x98a5a909bb5fcd2 [(49,.s 0 0x100009a0001020c1408 0x80074b0000 0x10000b8000115450208 [(75,.ds 0x25c665073789e07c06 [(4,.c 0 0x2008110400201 0x100080080f0010 0x80000100001180c0211)]),(58,.s 0 0x402008002000400 0x49000000c0f0001 0x1000801a0c0201 [(72,.dc 0x75dce4f0de330b227806),(22,.dc 0x739b96858f4ecde328b727806)]),(4,.s 0 0x80008107430000 0x1200800a0c0011 0xb00001180f0201 [(72,.ds 0x9198a398cf2588b [(16,.dc 0x24262d07394de3309e21c06)]),(73,.dc 0x19f)]),(27,.ds 0xdf [(16,.dc 0x2474f5073788312c06),(0,.c 0 0x20200000f081401 0x8107460008 0x2200001084c0209)]),(0,.ds 0x66406 [(55,.dc 0x6f4e73104f),(72,.dc 0x2417393c41cc22789720c1f)])]),(4,.ds 0x23 [(55,.ds 0x925bf5e962394b22780e [(0,.dc 0x739b95fce730806)]),(16,.c 0 0x11000000208112040003 0x1010804a090210 0x180000109001580c0013),(19,.ds 0x27806 [(73,.c 0 0x100000890010c480002 0x1000200008144020010 0x208008018080202),(1,.c 0 0x9000000a00114400002 0x900001010804c0a0010 0x10100158080212)]),(0,.ds 0x6 [(24,.dc 0x69d7e5a967418f3398df31c96)]),(1,.ds 0xf [(47,.c 0 0x80000d440012 0x2000220008005020000 0x2000220000008040212),(45,.c 0 0x900000020000f040012 0x8000010108043420000 0x10100048440212)])]),(10,.s 0 0x8000000a0800300040a 0x800009010004f0f0001 0x301080580c020b [(58,.ds 0x1d4 [(25,.c 0 0x1000000010801a440003 0x20200208002010600 0x10020280200058040403),(76,.c 0 0x410b08048440000 0x202000080000b0400 0x206101000580c0600),(22,.c 0 0x908008480003 0x20280208040020400 0x20200200018080603)]),(76,.ds 0x98cb72708e [(16,.dc 0x99da65993d41cf639cde2584b),(32,.dc 0x99da65993b41cf6378b62588b)]),(32,.ds 0x975bd4ed04350ca318b62184e [(1,.ds 0x4f10631c9620c4b [(26,.dc 0x83da94f5043789e),(17,.dc 0x25a5913b41cde3089c15c4d)])]),(22,.ds 0x6997c5993b3d8de2d80f [(55,.c 0 0x90000a08040b 0x308010480200 0x8020001840020b)])]),(19,.ds 0x6a5644ece527087 [(55,.c 0 0xb00110480201 0x40010800808100a 0x48000011800120b),(3,.ds 0x7806 [(73,.c 0 0x100000090800048000a 0x300001000004c0b0000 0x200001000805800020a),(1,.c 0 0x9000000a0800040000a 0x900001010004c0b0000 0x1010805808020a)]),(0,.ds 0x6 [(58,.c 0 0x400b00048480001 0x600008004030000 0x200108058080201),(12,.c 0 0x200908008480001 0x208114030200 0x200200158081201)]),(1,.ds 0xf [(47,.c 0 0x400808008401002 0x10000180080040b0000 0x1000418000008081202),(45,.ds 0x16a [(75,.dc 0x971a759d3e3dcdf2c89f20c0e)])])]),(3,.ds 0x7806 [(24,.c 0 0x10000000b0000904000b 0x200108041020000 0x1000020000801804020b),(73,.ds 0x249 [(51,.dc 0x19e59cf33940e),(1,.c 0 0x100000090800200000a 0x100009010004c470000 0x1000805844020a)]),(1,.dc 0x971a75f16a59d3e3dce537c0e)]),(1,.ds 0xf [(47,.c 0 0x400808008441002 0x2000220008005030000 0x2000620000009041202),(45,.ds 0x16a [(75,.dc 0x25c69d674f8f737c0e)])]),(0,.ds 0x7 [(22,.s 0 0x90801a400201 0x1000090208142020000 0x9000030200118001201 [(58,.c 0 0x400b0000a400001 0x600108040020000 0x20000801a000201)]),(45,.dc 0x97dd76a56a31c9619c06)])]
private def c15a_14 : Cert := .ds 0x20e7199f3949e [(24,.ds 0x30857 [(47,.c 0 0x1000000000000984040b 0x100808001020000 0x1000010080000804020b),(1,.ds 0xf [(23,.s 0 0x100300019800402 0x800100101000208 0x90000811800000a [(30,.dc 0x247771c167d3c3d4c6)]),(45,.c 0 0x100080820800804040a 0x880148041020000 0x814000904020a),(3,.c 0 0x4000904040a 0x100108041020000 0x10010005804020a)]),(3,.ds 0x1f [(45,.c 0 0x10000000140009840409 0x100300041020200 0x10000100208008040209),(10,.c 0 0x2040009840409 0x20110108041020000 0x20110100058840209),(0,.dc 0x66407)]),(0,.c 0 0x802148019840001 0x1000888208140020400 0x1000008200118840601)]),(73,.ds 0x2496ec1f [(72,.ds 0x247 [(23,.c 0 0x200080080810080000a 0x902800148090000 0x10000805808020a),(1,.ds 0xe [(30,.c 0 0x30000000001000c000a 0x1000800008002090200 0x80000814204000a)])]),(1,.ds 0xf [(23,.ds 0xba [(47,.dc 0x6fda15f48712c0e)])])]),(12,.ds 0x62 [(47,.dc 0x99a0971da16657f2e89603806),(1,.ds 0x2e80f [(45,.s 0 0x8002080068c0002 0x90010800a010200 0x1001400480c1002 [(17,.c 0 0x8081400080c1002 0x1000800208000020000 0x10000082000080c0202)])]),(0,.ds 0x66407 [(45,.dc 0x1c7684ba25806)])]),(0,.ds 0x7c07 [(51,.s 0 0x8000800a00106840009 0x80009029080420a0000 0x1021001500c0209 [(42,.dc 0x83dde7059f55cd4)]),(45,.ds 0x16a [(42,.ds 0x157 [(18,.dc 0x71d6f5489607806)])])]),(1,.ds 0x7c0f [(23,.c 0 0x808a0010081040a 0x20910908148080000 0x2013810005809020a),(45,.ds 0x16a [(42,.s 0 0x100080820800a0c0402 0x880008006030208 0xa804000c0f000a [(75,.dc 0x9756f5493b2708b13c1e)])])]),(3,.ds 0x1f [(45,.ds 0x16a [(42,.ds 0x157 [(18,.dc 0x71d9e5bd522581e)])])])]
private def c15a_15 : Cert := .ds 0x67d6a558e52c81f [(4,.s 0 0x80a9480020c0002 0x800800208146c20010 0x800008200114cc0202 [(24,.ds 0x2678e57e5b9063fcc203c07 [(23,.c 0 0x10000002108181000003 0x20000208000800210 0x10020000a001d0800013)]),(0,.ds 0x239839563f8b225c07 [(26,.c 0 0x800a40184000001 0x8029081400c0010 0x21400d00c0211),(45,.dc 0x16a59cba)]),(65,.ds 0x83d06 [(31,.c 0 0x18800800800086c00002 0x8000802908042060010 0x100000021000d0040212)]),(31,.dc 0x8e98f5fd6a59cfe348ba2c897)]),(19,.ds 0x27806 [(58,.c 0 0x10800400200084c80003 0x402948040020000 0x100000029400d0080203),(73,.s 0 0x2001000140180080200 0x801000008004ca0008 0x8000008001d4c00208 [(49,.dc 0x24f8f98a3fcd62f8b21341e),(1,.ds 0xf [(23,.dc 0x7859f5913e41cff2e84b0780e),(26,.dc 0x4f9073fc4b0780e),(71,.c 0 0x200080090810000000a 0x8088001c00a0000 0x800809008020a)])]),(12,.ds 0x5bc62 [(47,.dc 0x5f13b3f8d22e86513c0e),(22,.c 0 0x10001002200180480003 0x10001480400a1000 0x100000001401d0001203),(1,.c 0 0x801000200184880002 0x10001480400a1000 0x1401d0001202),(31,.c 0 0x10801000200084880001 0x10021080400a1000 0x100000021000d0001201)]),(1,.c 0 0x800008a00184c80002 0x948140020008 0x81400d008020a),(31,.ds 0xfe [(30,.dc 0x3ccd2),(44,.dc 0x99a3a765644ecff348ba2701e)])]),(0,.s 0 0x8000800800187400201 0x8000c02908042061008 0x8004021401c0041209 [(23,.ds 0x1e45f56a394ba [(24,.ds 0xc7 [(3,.c 0 0x2b00001800009 0x8108081000200 0x80000d0800209)])]),(45,.c 0 0x800000300007440009 0x8008083020200 0x81400c0041209),(60,.ds 0x1e46297d589523d4e52dc62 [(25,.dc 0x78d3c3dc4d)]),(28,.ds 0xe5 [(42,.dc 0x55c961341e)])]),(1,.s 0 0x8800c00a00106c4000a 0xa000800948043021000 0x200040014015104120a [(60,.s 0 0x200100014010144100a 0x1000008002820200 0x808152c6000a [(45,.ds 0x7859e5a964554c42c865 [(31,.c 0 0x8200083c00002 0x108043061008 0x81000c004120a)]),(31,.ds 0x7859e4f0fe330b725c1f [(17,.dc 0x67d7c5913b3fcb62588b1341e)])]),(31,.ds 0x75cfe31897 [(3,.ds 0x1f [(73,.dc 0x249678b7)])])]),(65,.ds 0 [(75,.c 0 0x2148100c40008 0x80000000080c0020000 0x8000000000190c40208),(76,.s 0 0x10000800108113440000 0xc00008002821208 0x10000400840150861008 [(31,.ds 0x3f8e5 [(18,.c 0 0xc00900043041008 0x10000800808082020000 0x100004001000d0040208)])]),(31,.dc 0x17d588ff3d4c22f89613c1e)]),(31,.s 0 0xa800800a00087c01000 0x8000c02908042060008 0x20004021000d1041208 [(60,.ds 0x1e4 [(47,.dc 0x5e8bf),(25,.dc 0x24f78d8a5993c3fcf62581e)]),(76,.ds 0x99867 [(24,.c 0 0x808300001840008 0x108081020200 0x8088000d0040208)])])]
private def c15a_16 : Cert := .ds 0x23 [(26,.s 0 0x800948184000000 0x8020080480c0013 0x2000019c0c0203 [(45,.c 0 0x800208084000003 0x8101080080c0210 0x101400c80c0013)]),(16,.s 0 0x802948182010002 0x81000804a0c0011 0x100001d80d0203 [(45,.dc 0x16a59d553d4ba20c4b09c06),(73,.ds 0x24a62d673ccba [(47,.c 0 0x8000000080088c0012 0x2000000008080010200 0x20000008000880c0012)]),(23,.ds 0x18b59cba [(47,.dc 0x2666857d3fcde2788713c06),(65,.dc 0x83c8309c06)]),(65,.c 0 0x1000080294801a040003 0x8000081c2010210 0x18800000000198050203)]),(19,.ds 0x27806 [(73,.ds 0x24991a3f6f9a1588fe3ccdf [(32,.c 0 0x2000002040100880012 0x10108148420000 0x12100048480212),(1,.ds 0x92a416e40e [(47,.dc 0x24f8e97c4ecff378ba2c826)])]),(1,.ds 0x588f33940e [(52,.c 0 0x8800800a00180c00002 0x8000800848000080010 0x20040190080212),(31,.dc 0x5f16a59d3b3f8f737cba2c827)]),(31,.ds 0x1623f8f3 [(27,.dc 0x5a8df)])]),(1,.s 0 0x8800800a0000ac40012 0xa000800948043020000 0x2000020140059040212 [(32,.dc 0x24a8e5a75490637cc42d827),(31,.ds 0x23969cfe37cc625c27 [(73,.ds 0x24a [(22,.dc 0x93da15e9624f0ff3cce637823)])])]),(0,.ds 0x6 [(24,.ds 0xc2 [(47,.dc 0x1a73fcc72f896),(31,.ds 0x1623f8f3 [(27,.dc 0x16a3fcc72f896)])]),(31,.s 0 0x80030800ac40001 0x208120080c2020010 0x20030100098060201 [(47,.dc 0x5e8be)]),(65,.dc 0x20f69d62418f3394df2f896)]),(65,.ds 0x20e [(24,.ds 0xc2 [(47,.dc 0x98a3a825a15f4ff31cbe2584f),(31,.dc 0x588fe3ccdf)]),(31,.dc 0x588fe3ccdf)]),(31,.ds 0x1623f8f3 [(27,.dc 0x5a8df)])]
private def c15a_17 : Cert := .s 0 0x800a00086c80003 0x2000c1090804b021000 0x20004301000d9081203 [(16,.ds 0x18a5e93c25c831481f [(73,.ds 0 [(23,.ds 0x18b [(47,.c 0 0x100100000000888040a 0x1001000008080090200 0x80008801020a),(3,.dc 0x92856)]),(3,.s 0 0x200001010800a040008 0x8082090602 0x109000d80c040a [(49,.dc 0x18b33c4d)])]),(65,.ds 0x266 [(75,.ds 0x9698b15807 [(23,.ds 0x25e68452 [(1,.dc 0xf)])]),(23,.ds 0x18b [(47,.dc 0x24783dd15f4ff3786212c1e)])]),(23,.ds 0x18b [(47,.dc 0x99a477457d3fcde27c6212c1e)])]),(49,.ds 0x971a6628c22fc97 [(26,.dc 0x925df350621481f),(3,.s 0 0x200000bcc0408 0x20200100080830a0000 0x2020030000098c60208 [(0,.c 0 0x8000012000083080401 0x800000000800bc60008 0x30000098cc0209)]),(10,.ds 0x52 [(24,.dc 0x1a73fce6378c72f896),(22,.dc 0x249791d46f5a139cce2dc4f)])]),(18,.ds 0x2669724a308971881f [(26,.dc 0x9257a4f0d319c52),(45,.ds 0x19c52 [(24,.c 0 0x810308008040409 0x8000080c1020002 0x1010008904020b)]),(10,.ds 0x52 [(73,.dc 0x56),(24,.ds 0x5e8c4 [(59,.s 0 0x800108009040003 0x20800008080020600 0x200000000d8060403 [(52,.dc 0)])])])]),(3,.ds 0x5607c07 [(24,.s 0 0x10b00049000408 0x10000000108081020003 0x100000100000d800020b [(23,.ds 0xba [(47,.dc 0x999a75f0c703806)])]),(73,.ds 0x928b7 [(26,.dc 0x2495f53c3d44b)]),(65,.ds 0x20e [(1,.dc 0x97209)])]),(65,.ds 0x99a5c [(10,.ds 0x52 [(26,.dc 0x20f765d15e8d4),(22,.dc 0x9660f765d16ed7a4f0f3328b7)])]),(10,.ds 0x56 [(0,.ds 0x7 [(24,.dc 0x699663fcf53785213c06),(58,.c 0 0x800000b0001cc00201 0x809000c20a0400 0x809a080601)])])]
private def c15a_18 : Cert := .s 0 0x2000c1294804b001400 0x800208116c70000 0x2000430300159c41200 [(54,c15a_8),(34,c15a_9),(2,c15a_10),(15,c15a_12),(57,c15a_13),(56,c15a_14),(51,c15a_15),(4,c15a_16),(31,c15a_17),(3,.ds 0x7806 [(24,.s 0 0x2308001820408 0x10000000100019040203 0x1000000084805886000b [(52,.ds 0x1a6 [(23,.dc 0x98de36857a4fce52fc4d03806)])]),(73,.ds 0x24f394b6 [(19,.ds 0x69d644ecf737cd627086 [(23,.c 0 0x2000002008000880402 0x10108008010208 0x1290005808040a),(1,.ds 0xe [(26,.dc 0x2496853e39cd3)])]),(1,.ds 0x69d7d59d3e3d4df350ba12c0e [(17,.dc 0x5e9644ecde2584d),(22,.dc 0x17a4f0de)])]),(19,.ds 0xe52d89f03c07 [(23,.dc 0x18b5f16a5913f2e89e07c06),(45,.ds 0x16a [(42,.ds 0x157 [(1,.ds 0xe [(52,.dc 0x1a1)])])])]),(65,.ds 0 [(75,.dc 0x9718f4ece52e89621c0f),(76,.dc 0x83d57394ca2d896),(1,.dc 0x1a75f1674f8f7394df2e80e)]),(1,.ds 0xf [(23,.c 0 0x100100020800080040a 0x1001010100008010200 0x1090805800000a),(45,.ds 0x16a [(42,.dc 0x1a75bcb62580e)])])]),(19,.ds 0x27806 [(58,.ds 0x75d6a55ce5 [(22,.c 0 0x11000002940018080403 0x10000803000404a0200 0x10000000208018400203),(1,.ds 0xf [(42,.dc 0x247745bb69d6f5480e),(23,.dc 0x1a15f5673d4ba12c0e)])]),(73,.ds 0x24a2e80f [(47,.c 0 0x1001000808000080402 0x180108000000ccb0000 0x800000008008c00202),(49,.s 0 0x180100200001cc80400 0x10010900001000b0200 0x80009000811cc20000 [(59,.dc 0x1df6eda14fcd322c4d)]),(10,.ds 0x57 [(22,.dc 0x1a75893b410f7394df1580e)])]),(12,.ds 0x62 [(47,.dc 0x69d7c4fcd22e8b223c6512c0e),(1,.ds 0x2e80f [(45,.s 0 0x800208004c00002 0x810108008090200 0x10140048081002 [(17,.c 0 0x1000000140008081002 0x18000002080004a0000 0x800000200008400202)])])]),(1,.ds 0xf [(23,.c 0 0x800a08100800402 0x810900148090200 0x30108058080002),(45,.ds 0x16a [(42,.dc 0x1a75bc0e)])])]),(1,.ds 0xf [(23,.c 0 0x8000800a00100810402 0xa000c10908049001000 0x2000430100159011202),(45,.ds 0x16a [(42,.dc 0x247765d16eda75bcb61880e)]),(65,.ds 0 [(75,.dc 0x83da759d063dce637cb62580e)])]),(0,.ds 0x7 [(22,.ds 0x9717c5a9574ece52c86715c06 [(58,.c 0 0x40294000a000401 0x400300050420200 0x20801a400201),(32,.dc 0x548b718852)]),(45,.dc 0x1d76bd6a55cc72e89619c06),(65,.ds 0 [(75,.dc 0x83da759d063dce637cbe25806)])]),(65,.ds 0 [(75,.dc 0x83da759d063dce637cbe2d896),(76,.ds 0x263 [(17,.dc 0x999df7517f5913b394c425862),(16,.dc 0x17f394ba25887)])])]
private def c15a_19 : Cert := .s 0 0x2880800840116800044 0x818028000024140ba 0x8000020081144120ce [(57,.s 0 0x20080800208a400 0x2000020080044100d0 0x20000001449c4c4 [(67,.ds 0x8718a4ed0725c861483607c0f [(26,.c 0 0x200010404001a 0x200008110008440 0x8020200001004845a),(4,.c 0 0x2008110440006 0x200008000018050 0x80200000110058046)]),(3,.s 0 0x108000024c040c 0x20000200000409c006 0x20001200800045800a [(28,.s 0 0x20000200000641040a 0x100080060c0000 0x2000100000104d400e [(6,.c 0 0x16084046 0x2000120000024d0008 0x1000801044004e)]),(6,.ds 0x37 [(69,.ds 0x22b [(26,.dc 0xd2),(14,.dc 0x72)])])]),(32,.ds 0x107 [(1,.ds 0xd21cc6d0f40f [(18,.dc 0x25c8615c36)]),(7,.dc 0x348cc2c8972187715c3d),(18,.dc 0x4f50435097218771b4520d814)]),(1,.ds 0x73cd3330b2258830980e [(15,.dc 0x1c969c971cc3d0d827)]),(18,.ds 0x25c830d827 [(26,.dc 0x17f398d21b43d),(7,.dc 0xe61dc3d)])]),(62,.s 0 0x802808106402004 0x10000001840140f6 0x48000080920120c2 [(3,.ds 0x4f0d3330b62187f1481e05c0e [(56,.c 0 0x102800002088442 0x10008004090008 0x11200801000c04e),(19,.c 0 0x1002800080480446 0x101000800409000c 0x1000809000444a)]),(15,.ds 0x1fc57 [(56,.ds 0x71c52 [(7,.c 0 0x80280010400c402 0x2004800808100000020 0x2004002000000008486)]),(7,.ds 0x7d9dc4f10734c7e1583d09817 [(5,.dc 0x1f74ed043f8d40500e)])]),(56,.ds 0x71c52 [(19,.ds 0x9f [(6,.dc 0x77dc66397f4ed07278721a80e),(16,.c 0 0x902808000082002 0x4800008100010420 0x4102000110084406)]),(16,.c 0 0x9028080020020c2 0x4800008110010420 0x41020001100044c6)]),(19,.ds 0x41c9c [(26,.dc 0x7718e4f0d72786a1580e),(10,.dc 0x1e477d3f418fe20c6f1580e)]),(10,.ds 0x52 [(22,.c 0 0x802808182400006 0x5800008012000420 0x4000000190002486)])]),(19,.ds 0x8bc9c [(47,.ds 0x17e15814 [(26,.ds 0x9262e5f53b3fcd215c370981e [(56,.ds 0x1c6 [(3,.dc 0x1f)])]),(71,.c 0 0x20000080000008041a 0x8080090060 0xa0000000008001005a),(31,.ds 0xff [(3,.c 0 0x1000800080480446 0x20100000800089000c 0x808080444a),(22,.dc 0x2d857)])]),(59,.c 0 0x800900008084c00042 0x200802048000090410 0x100040090084456),(10,.ds 0x925e44ec52 [(56,.c 0 0x100040104880406 0x20000200810401202c 0x10000801008202a),(31,.c 0 0x801000000084c80406 0x20100200800009202c 0x809000242a)]),(31,.c 0 0x801000000084c90046 0x20100200800008203c 0x809001606a)]),(31,.s 0 0x80800008086c12080 0x201802008002008432 0xa8000200009001e486 [(47,.ds 0x17a35836 [(23,.ds 0x2fc7e1483f07c0e [(69,.ds 0x22e [(6,.dc 0x37)])]),(3,.ds 0xd32dc7e1481f [(18,.ds 0x97 [(69,.dc 0x22b)])]),(18,.s 0 0x1000800004044414 0x1000008084018066 0x80000000008005c4d2 [(69,.ds 0x22f [(6,.dc 0x22b4f0fe25c36)])])]),(3,.ds 0x8ea2b8718b4f8ff20c370780e [(60,.ds 0x790cf [(18,.ds 0x24a785a64eccc2580f [(69,.dc 0x22f),(49,.dc 0x93d8a),(16,.dc 0x87)]),(67,.ds 0x21d [(28,.dc 0x24a871e16993b)])]),(18,.ds 0x13c33c961c816 [(67,.ds 0x21d [(28,.dc 0x8713b)])])]),(18,.ds 0x97 [(15,.s 0 0x80180000008400c046 0x1802008000040430 0x8000200008004a4d6 [(69,.ds 0x23d8ad3c1dc6f1582f08c15 [(60,.dc 0x1e7)])]),(69,.s 0 0x1000000016046414 0x201000008084010024 0xa00000000090054490 [(59,.c 0 0x8000080840144c0 0x200800008000040010 0x8000000000940500c4),(6,.c 0 0x8086012040 0x2001010008000044030 0x2800010000094050044)]),(6,.c 0 0x800800008086004046 0x1802008012050030 0x81000000090042076)]),(6,.c 0 0x800800008086c00046 0x20180200801201c030 0x8100000009000e076)]),(18,.s 0 0x80284810204040a 0x801800008016004074 0x8810000001140420ce [(15,.ds 0x1c71fc16 [(26,.ds 0x8b9df7198e41cd325c7e0981f [(5,.c 0 0x2800104008442 0x2000010808100040020 0x20000120400000484c2),(6,.c 0 0x2000802840100008042 0x810800104040018 0x1200800004a05a)]),(69,.ds 0x22b [(14,.ds 0x75 [(7,.dc 0x971f872)]),(5,.c 0 0x840100008444 0x2000010008100040024 0x28000100000000484c0)])]),(56,.ds 0x71c16 [(26,.ds 0xd3 [(5,.c 0 0x28401040004c2 0x2000010008104040020 0x20000100000100400c2),(69,.dc 0x24a705a65fc57)]),(69,.s 0 0x2000800048002046020 0x200800808112010440 0x8001100464e4 [(3,.dc 0x1d41e)]),(16,.ds 0x83 [(14,.c 0 0x208080080010204000a 0x808028480020100c0 0x20401100540ca)])]),(69,.ds 0x22b20c770b826 [(32,.dc 0x1e641c76),(6,.dc 0x75)]),(16,.ds 0x83 [(14,.dc 0x21c63d7c55d3b394871c83f),(4,.dc 0x41c26)])]),(15,.s 0 0x2200802048000808402 0x8018000080040040f4 0xa8100280000400a4c6 [(3,.ds 0x21c5f13d34cb61fc1e [(10,.dc 0x249875e471d7d4ecd414814)]),(22,.c 0 0x802848000008446 0x201800008100404030 0x28000000010040a0c6),(32,.dc 0x1e341c3d)]),(69,.ds 0x22f [(7,.ds 0x41c3e [(10,.c 0 0x201100000016c00404 0x1800808104010024 0xa00900840110410080),(28,.dc 0x9263d71d564f0e5348ca21815)]),(10,.s 0 0x200800048100c10408 0x1900808002002020 0xa0010080011241200c [(26,.dc 0x93e2b779c15e93e410d41b82e)])]),(10,.ds 0x92452 [(56,.ds 0x71c83 [(3,.dc 0x18b39c1e)])])]
private def c15a_20 : Cert := .s 0 0x1010002940000442c20 0x121000010800802001a 0xa0000000001844683e [(60,.ds 0x805e467c9c [(67,.ds 0x21d418e625c36 [(44,.c 0 0x200100010010044000a 0x1000008080020440 0x19044044a),(31,.c 0 0x100200000844040a 0x2001000008080020840 0x200000000009844084a)]),(44,.ds 0x16241cff15c1e [(7,.dc 0x3983d),(6,.c 0 0x2001000100180080042 0x10000080004e2008 0x19044204a)]),(7,.ds 0x1063983d [(31,.dc 0x93e2981d993fcde17c0e)]),(6,.s 0 0x2001000040180080042 0x10000080084e2008 0x80019844204a [(49,.c 0 0x100a0000084c2008 0x10000081800a0040 0x8000198042048)]),(32,.dc 0x4186d),(31,.ds 0x22e6797d3f8b725c6f1680e [(49,.dc 0x93e07664ff378b62586e17c1e)])]),(59,.ds 0x805de71c9c [(11,.ds 0x19e554e72c85a0f414 [(49,.c 0 0x8080080084c0800 0x902008080020090 0x8001080000980e0084),(31,.c 0 0x2000800008018440802 0x8000080800a0010 0x8000000000984c0086)]),(6,.ds 0x93a2977162558fe2c89f25c36 [(72,.ds 0x8bdf57649c [(18,.c 0 0x2000800048018040002 0x200902008080020050 0x100000098060042)]),(56,.dc 0x929c667d8e5480e)]),(51,.s 0 0x2000802148000440002 0x9000080800a0090 0x8001020000904c4086 [(64,.dc 0x1c167d57)]),(31,.ds 0x919dc588fe39cb2278761583d [(18,.ds 0x97 [(69,.dc 0x2428b877)])]),(7,.c 0 0x200902148018400002 0x1000800008000064410 0x1a00100000018444486)]),(67,.ds 0x8716241cff3785f15c370981e [(72,.ds 0x21d71d04 [(22,.ds 0xb2 [(42,.dc 0x24a864df2d8360bc2707c0e),(28,.ds 0xe6 [(3,.dc 0x1f)])]),(28,.ds 0xe6 [(3,.dc 0x93e42871c1639573940e)])]),(56,.s 0 0x2000000140110000c40 0x8008008060028 0x8000118044c6c [(49,.c 0 0x200000800010804082c 0x2008100020444 0xa000018044468),(1,.ds 0xe [(11,.dc 0x5545a)])]),(22,.ds 0xb2 [(42,.ds 0x5585a [(5,.dc 0x92a1954904398b623c2b0500e),(27,.dc 0x1522dc5f1480e),(51,.dc 0x92a19549042dc5f0500e)]),(1,.ds 0x418fe37c5a158360bc2707c0e [(51,.ds 0x19e [(6,.dc 0x37)])]),(51,.ds 0x19e [(4,.c 0 0x108180420840 0x2000202008000000010 0x2000200000190020044)])]),(51,.ds 0x19e [(4,.dc 0x929996380e),(1,.ds 0xe [(5,.dc 0x24a8659923c2b)])]),(1,.ds 0xe [(5,.dc 0x1063f8df25c560d82f)])]),(56,.ds 0x20171c9c [(3,.ds 0x6781e [(11,.dc 0x6397d554e716814),(6,.dc 0x24a8a58f5fd62378370500e)]),(6,.s 0 0x1000102940110000046 0x10000080081080e0024 0x1080000180c6062 [(69,.dc 0x929c15f906)]),(7,.s 0 0x301000a940100000c00 0x1010000008118064020 0xa8400180444a4 [(62,.ds 0x1f6 [(47,.c 0 0x1000008800008004c02 0x100808000020020 0x108000008020086),(49,.c 0 0x3000000000108004c24 0xa008100020084 0x200400a0000180000a0),(1,.c 0 0x3000100100108000882 0x1000000008100020420 0x100000018024482)]),(1,.ds 0x5540e [(47,.dc 0x93e428057c3789623c721482b)])]),(32,.c 0 0x300000a1001000c0c06 0x1000000008108026024 0x400a0400080c6422),(51,.ds 0x19e [(11,.dc 0x92a296658f5f5553985a0580e)])]),(7,.ds 0x3983d [(14,.c 0 0x21000a900180400002 0x10000008018064000 0x200008040198044082),(31,.s 0 0x120000a900080400402 0x1000000008018060030 0xa000080000980404b6 [(11,.c 0 0x2808018440002 0x2000000008080020810 0x2800000000098440886)]),(32,.ds 0x104 [(44,.dc 0x679622c857),(51,.dc 0x24a8b98e2dc9717c2f0980e)]),(51,.ds 0x19f [(4,.s 0 0x2010002908000400800 0x8010060016 0x2810000040010040886 [(57,.c 0 0x2000002900000040812 0x210000808010420000 0x210002000010440096)])])]),(32,.s 0 0x3010200040100402840 0x10100020081000e0412 0x28002020400000c4456 [(44,.ds 0x162 [(5,.dc 0x24f6789e2588f158370ac0e),(13,.c 0 0x81001004c0406 0x2200000000100020054 0x20000080080000e2442)]),(5,.ds 0x6295237c8e1482b [(22,.c 0 0x120000a000008480006 0x10000000081000a0464 0x200008040108020442)]),(27,.ds 0x9262f7d5c9554de278961d816 [(6,.ds 0x3709814 [(69,.c 0 0x3800200040100400044 0x10000000001080e4014 0x20002000480080c6040)])])]),(31,.s 0 0x2010002908080400840 0x8008062038 0x281000000009804686c [(72,.ds 0x9117d4ec9c1a827 [(49,.ds 0 [(13,.dc 0x39c6d)]),(1,.c 0 0x10000008000084c201a 0x10000000080800a0060 0x9806005a)]),(10,.dc 0x2498ba015913b2dc9c1480e),(1,.ds 0x9260167c0e [(11,.dc 0x7d57c4ecff3789f2585a0981e),(19,.ds 0x9e [(6,.c 0 0x90000848201a 0x20000001080800a0060 0x280000000009802405a)])]),(19,.ds 0x13b27027 [(13,.dc 0x8fd3d39c6d08c17)])]),(6,.s 0 0x3000202940000480044 0x10000000080080e003c 0x2800200040018044078 [(13,.ds 0x18f5906a0540f [(27,.c 0 0x10000020400084c0006 0x32000000000000a0054 0x2000000008008462042)]),(1,.ds 0xf [(5,.c 0 0x9400184c0002 0x20000000080000a0060 0x2804000000018460042)])]),(19,.ds 0x9c [(64,.ds 0x201 [(57,.c 0 0x1000080000840201a 0x1000a0080000a0400 0xa00001808441e),(51,.c 0 0xa80000048200e 0x80100a4034 0x80000a04001000403a)]),(51,.ds 0x19f [(4,.c 0 0x20000a000000482806 0x9480000a0014 0xa0000a940010000012)])]),(51,.ds 0x19f [(4,.s 0 0x20000a948000000002 0x8000462810 0xa00008000010442806 [(57,.c 0 0xa900000442802 0x210000908000020010 0x21000a000010040016)])])]
private def c15a_21 : Cert := .ds 0x865f15f1524f5043f87e17836 [(57,.s 0 0x1210002100100408c12 0x101008800010c006088 0x20000a00800800a49a [(2,.ds 0x8ad8a5e93c25c5e0f43608c15 [(64,.dc 0x6798f4ecde2587f1a85709c1e),(67,.c 0 0x200000010010844080c 0x202000100008454 0x200008008448448),(32,.ds 0x13d1b414 [(7,.dc 0x92a2e6658e4ecb716826)])]),(47,.ds 0x17a [(11,.c 0 0x880000c44000a 0x200000808000008810 0x8800800804888a),(6,.ds 0x25c36 [(4,.s 0 0x2000200008000008040 0x200000008008440012 0x200800008448042 [(26,.dc 0xd7)]),(69,.ds 0x22f [(18,.dc 0x8ad3c)])]),(18,.ds 0x97 [(7,.ds 0x2064f0520f40f [(72,.dc 0x246)])])]),(67,.ds 0x21f [(3,.ds 0x8719e628de2587f17c570dc1e [(72,.dc 0x9098f4ecb6)]),(6,.ds 0x36 [(4,.ds 0x27 [(51,.dc 0x24a875994f023),(18,.dc 0x8753c25c23)]),(18,.ds 0x24a875994ecd425c77 [(55,.dc 0x1bf)])]),(18,.ds 0x875664ecd425c721480f [(55,.ds 0x92a1c6f56241c5f15c0e [(27,.dc 0)])])]),(6,.ds 0x25c36 [(4,.c 0 0x200000010010c440002 0x200202000104008050 0x20000800844a042),(69,.c 0 0x3000000100108442008 0x100028000010400c040 0x20000800844a048)]),(18,.ds 0x97 [(7,.ds 0x24f909bd665674ecd21c83d [(11,.dc 0xd4)])])]),(23,.ds 0xba [(44,.ds 0x77dbd665644fc6f0f42f0540e [(32,.ds 0x719bb5993d1b43f0dc2605c0f [(5,.dc 0x1c76f5674ec3d0d82b0540e),(10,.c 0 0x200100000100808406 0x2000000108100000004 0x228010010000000a082)]),(56,.ds 0 [(51,.dc 0x1c6)])]),(49,.ds 0x18e [(11,.ds 0x1c66e59962cdf [(60,.ds 0x7859f [(67,.dc 0x21c)]),(67,.ds 0 [(55,.dc 0x1bf)])]),(51,.dc 0x81dd971d993fc7f0f83707814),(31,.ds 0xff [(3,.s 0 0x2090000008000800008 0x90002000080008440 0x8000808000c44c [(27,.dc 0x2494f0de)]),(27,.s 0 0x800008080808444 0x2000802008008000030 0x208000000008800a0e4 [(14,.dc 0x75),(64,.dc 0)])]),(27,.ds 0xdf [(72,.dc 0x244765c6),(55,.ds 0x1bb [(4,.dc 0x26),(5,.dc 0x2f)])])]),(51,.c 0 0x200080080010080008e 0x1190080018000c870 0x1010000808000a8ce),(1,.ds 0xe [(11,.c 0 0x200080080010880001a 0x900808180008800 0x8010000008800889a),(27,.ds 0xdf [(72,.c 0 0x200080080010880001a 0x900808180008060 0x8010000008800a0da),(55,.ds 0x1bb [(4,.dc 0x26),(5,.dc 0x2f)])])]),(27,.ds 0xdf [(72,.c 0 0x2200800800108800018 0x900808180008060 0x28010000008800a0d8),(55,.ds 0x1bb [(5,.dc 0x1bd4ec3d),(4,.dc 0x22b87e066e46f)])])]),(56,.s 0 0x3000000140104008c44 0x100080800810c04202c 0x88800000804acc8 [(14,.ds 0x7dddc6397c1d40e [(7,.ds 0x4f873 [(49,.dc 0x2497c5c64ec72)])]),(47,.ds 0x1f75f05a0540e [(72,.ds 0x246 [(1,.dc 0x926447c5c75e8de2587f0dc1e),(6,.dc 0x911f171d7d378961fc370b81e)]),(26,.ds 0x17d [(7,.ds 0x1f60fc0f [(18,.dc 0x5fd3c34c3d)])])]),(49,.ds 0x6385a [(62,.c 0 0x100080800010c002c2c 0x102008104008044 0x98a00000800a0e8)]),(62,.ds 0x1f51680e [(55,.ds 0x1dc6fc3f [(13,.dc 0x925f171dbd59c6a),(27,.dc 0x925f171dbd3787f1483e0dc1e)]),(7,.dc 0x765c76643f)]),(1,.ds 0xe [(11,.c 0 0x200080800010804080a 0x880008104008000 0x804800804808a)])]),(22,.ds 0xdf2dc0f [(72,.ds 0x926448be1d5e9564ecb20f427 [(59,.dc 0x24f9062b7dd8b5553c08c0e)]),(49,.ds 0x2496f59f4f0b21bc3d0bc15 [(67,.ds 0x871bf4f5070ac17 [(51,.c 0 0x200000200010040000c 0x100000018000c874 0x2008080408848),(27,.ds 0 [(55,.dc 0x1bb),(32,.dc 0x21d4ed04)])]),(32,.ds 0x4f43f0ac14 [(55,.dc 0x18e4ec6a1683d0bc27)])]),(55,.ds 0x1bb [(5,.dc 0x9262f87dbd5e93b0f40e),(4,.ds 0x15616826 [(6,.s 0 0x948080008042 0x280800008008402010 0x8088000008840a042 [(32,.dc 0x107)]),(31,.c 0 0x28080080008040a802 0x80800908008000010 0x200080100088008092)])]),(2,.ds 0x14 [(47,.c 0 0x200008808008400008 0x8080008c70 0x200008000088008ccc),(59,.dc 0x2498ad9f5593c2c85a0f415),(51,.dc 0x81999)]),(51,.dc 0x81999)]),(49,.ds 0x6385a [(51,.ds 0x199 [(64,.ds 0x811d9 [(31,.c 0 0x80080a008004044008 0x1800008080008034 0xa00008004a08c),(18,.c 0 0x80180800010404400c 0x1002008000008034 0x80800810004a0a8)]),(31,.ds 0x18f4f0d325c3d09c16 [(5,.dc 0x2498ea1d67d3b34814),(71,.c 0 0x2000000008000042008 0x2008080008850 0x80000000008004a8c8)]),(18,.ds 0x8f9e67658f3509709c16 [(7,.dc 0x8f5e76393b1dc3d09814)])]),(27,.ds 0xdf [(72,.ds 0x2499121d6293b25c3d0bc27 [(59,.dc 0x24f905f74f023)]),(55,.ds 0x9261d6ed8a4f0971783d0bc27 [(32,.dc 0x92a047ddb96393b1682b)]),(18,.ds 0x9261d6293c34c971783d0bc27 [(2,.ds 0x4ec14 [(59,.dc 0x1df)]),(71,.ds 0x23d1bc23 [(67,.dc 0x8713b),(32,.dc 0x13b)]),(32,.dc 0x79d3b35077)]),(31,.c 0 0x80080200800c00008c 0x180000808000cc70 0x88000000008c00accc)]),(31,.ds 0x9261c6285e [(18,.s 0 0x100080000808400cc40 0x802008000042038 0x80008000008004acec [(60,.c 0 0x1002000000040008 0x1000008080008c40 0x8000000008004acc8),(67,.c 0 0x300000200000404001c 0x1000000008084008c64 0x80008200008004cc58)])]),(18,.ds 0x2498ea1d4f107348971c83d [(11,.c 0 0x200000200010004081c 0x1080008104008004 0x800002008000048098)])]),(51,.ds 0x81999 [(1,.ds 0xe [(11,.ds 0x5a [(42,.dc 0x1d95553f34c961fc3d0981e),(18,.ds 0x23d7653e34c970f427 [(31,.dc 0x13b)])]),(64,.ds 0x811d9 [(47,.ds 0x5f53e [(18,.dc 0x97),(31,.dc 0xff)]),(18,.c 0 0x80080800810404400a 0x1800048080008030 0x804018004a08a)]),(18,.ds 0x34c970bc27 [(7,.ds 0x8f5e77653b1dc3d [(26,.dc 0xd4)]),(71,.c 0 0x200080810810004000a 0x800008080008070 0x8000880018004a04a)])]),(18,.ds 0x97 [(71,.ds 0x23d4ec3d0bc27 [(13,.dc 0x2398ad9f4f423)]),(26,.ds 0xd30bc27 [(7,.dc 0x22e7657f5553b3505a0f42b)]),(7,.dc 0x805df67d7f5593c41c5a0f415)])]),(1,.ds 0xe [(11,.ds 0x8f5bb5553e37cd325c5a0f427 [(31,.ds 0x8e61c7dde16e53b [(26,.dc 0x925f13fcde348961fc5f0981e)])]),(18,.s 0 0x800948080008442 0x188000800c044038 0x8000000008804a4fa [(72,.c 0 0x200080080010804001a 0x800848180008060 0x8000004008804a0da),(71,.dc 0x8e97c59d3b4102b),(32,.ds 0x1e74ed0435077 [(55,.dc 0x92a046e42b)])]),(27,.ds 0xdf [(72,.c 0 0x100080080010800001a 0x800848180008060 0x8000004008800a0da),(55,.ds 0x9261d6ed7a4f03d0bc27 [(32,.dc 0x92a047ddb94ec2b)])])]),(18,.ds 0x97 [(71,.ds 0x9263a875674ecdf0f427 [(69,.ds 0x92a3d5882f [(13,.dc 0x24f8e62b59d3d1a823)])]),(26,.ds 0x37cd30bc27 [(7,.ds 0x24f59d554ecd20f42b [(4,.ds 0x9262b4f823 [(31,.dc 0x13c)])])]),(7,.dc 0x919e76f53b37c760f42f09c15),(27,.ds 0xdf [(72,.ds 0x246 [(6,.ds 0x2445f53b0bc27 [(59,.dc 0x1d9)])]),(55,.dc 0x1bb0bc27)])]),(27,.ds 0xdf [(72,.c 0 0x1200800800108000018 0x800848180008060 0x28000004008800a0d8),(55,.ds 0x22f875f76e53b0f427 [(64,.c 0 0x800800108002038 0x800048180008400 0x800400880084b8)])])]
private def c15a_22 : Cert := .ds 0x7c4fe37cb72780f [(72,.s 0 0x120000280000848001a 0x10000000480800800e0 0x2800400400880020da [(59,.c 0 0x800008008480082 0x2200802048080000050 0x20040000400980800c2),(25,.ds 0x5550433c3d [(28,.c 0 0x100000200800240008a 0x2000200048082000070 0x20002020400904000ca)]),(32,.c 0 0x30000020401004000c2 0x1000200000108080030 0x2420080084820c2),(28,.ds 0xe6 [(3,.dc 0x93e29865cf638e5)])]),(55,.s 0 0x80000900112480c40 0x280802008002082038 0x8808081100024e8 [(42,.ds 0x771bb5553c37c6a09c0e [(67,.c 0 0x200000004800840000a 0x8110000c70 0x80000000118400c4a),(19,.ds 0x9f [(3,.c 0 0x200000004000848000a 0x8010080c40 0x80000018400c4a),(69,.dc 0x929df6e5524f4b72706f17823)]),(69,.c 0 0x200080004800a402088 0x800008112000c70 0x80000118402cc8)]),(57,.ds 0 [(64,.s 0 0x1000280010840008a 0x10080000102080410 0x800a08249a [(28,.dc 0x207638e7330b627052)]),(27,.s 0 0x20000280800a40001a 0x80008102000c40 0x280000000108002cda [(19,.dc 0x4f49c)]),(1,.ds 0xe [(47,.dc 0x17a4ec5f15c370981e)])]),(31,.ds 0x3f80e [(47,.c 0 0x20000080000848001a 0x8080080c60 0x200080000088000cda),(28,.s 0 0x808800000824028c0 0x28080200800200003a 0x2000820000900000da [(10,.s 0 0x280002100082480402 0x80880008002082028 0x20080000809000242a [(7,.dc 0x6f53b39c3d)]),(19,.ds 0x5909c [(59,.dc 0x1df)]),(44,.ds 0x162 [(13,.dc 0x6f)])]),(27,.s 0 0x80000800a402838 0x200802008082000442 0x800000880004fa [(67,.dc 0x93e1d6e58a2d85f1482b08c0e),(19,.ds 0x9e [(3,.dc 0x4ec9c)])])]),(27,.s 0 0x28000000000a48281a 0x80800808102080460 0x2008808001080004da [(49,.ds 0x875dc6ed8a4f06d17c2e [(19,.dc 0x1de6fd8b4f4b61b85a14823)])]),(1,.ds 0xe [(47,.dc 0x17a4f85f15c370ac1e)])]),(49,.ds 0x24941cff378b217c570f837 [(3,.ds 0x21c4f4e72701e [(57,.ds 0x1c9 [(64,.dc 0x73d9f4f0e527c16),(2,.ds 0x16 [(51,.dc 0x19f)])]),(2,.ds 0x16 [(51,.dc 0x93e1981df66c53b39415),(31,.dc 0x4ece5)]),(31,.ds 0 [(28,.c 0 0x1002000002480408 0x2011000008080080840 0x2010002000090404848)])]),(28,.ds 0x3f8e7 [(2,.s 0 0x80a00000082402c40 0x8080a0080020800a0 0x20a0000900804c4 [(4,.dc 0x21f62d3c0f823)])]),(2,.ds 0x16 [(57,.c 0 0x10000000102480c44 0x8000a000008082094 0x900480081084028c0),(51,.dc 0x19f63d063f89f1a85a0fc36)])]),(2,.ds 0x864e51bc15 [(47,.s 0 0x880000848002c 0x200000000080080c54 0x8008088000c68 [(7,.dc 0x93e2e81d994f0b61483d0ac15),(57,.dc 0x24f81d992d852)]),(54,.ds 0x2498bd9f4f4b22703e0d814 [(10,.c 0 0x14000848048c 0x210000008180080024 0x210040100188400088),(32,.dc 0x24a8a5cf549042d89f1783f)]),(32,.s 0 0x80008100108480884 0x200040100000474 0x802080480080824c0 [(25,.s 0 0x108102400844 0x20020800800a000030 0x2080401080000e4 [(10,.c 0 0x10010a400404 0x210000008100000024 0x210000140008400080)]),(69,.ds 0x22b [(5,.c 0 0x100480444 0x2000000108008080024 0x20000001401080004c0)])]),(6,.ds 0x66436 [(19,.c 0 0x204000100008482018 0x2000000148080080060 0x220400004009800005c)])]),(32,.ds 0x41c37 [(7,.s 0 0x10040108102400800 0x211008000108004032 0x20004804800a000082 [(10,.c 0 0x21000000010a400402 0x110001401000000a0 0x200040148008400082)]),(27,.c 0 0x28000004000a480402 0x91000000102084870 0x210040008108402842)]),(6,.ds 0x66436 [(28,.ds 0x24e865df4fce52c89c1bc2f [(1,.ds 0x1f57642b [(13,.dc 0x5906a)])]),(19,.ds 0x24e8bdd97257a4f4b227027 [(62,.dc 0x24977d9f08c0e)])]),(28,.ds 0x864e5 [(13,.c 0 0x200008140080080402 0x11000100010480010 0x210008008090402002)])]
private def c15a_23 : Cert := .s 0 0x200400014800a840008 0x1801002008002094004 0x18050408000188c400c [(57,.s 0 0x108000010000a0c080e 0x280042800012090440 0x4080801804044e [(64,.dc 0x1cf6d57d4fce51c852),(14,.ds 0x72 [(44,.dc 0x1b55980f)])]),(11,.s 0 0x2884000840002800808 0x28000280000a0d0006 0x8040400480088c000e [(28,.ds 0x39c9c [(31,.s 0 0x200000000800004080e 0x280002008082090000 0x8840000000920c000e [(23,.dc 0xbe)])]),(31,.dc 0x8e4ff37896)]),(10,.ds 0xff15c0f [(71,.ds 0x23e [(18,.dc 0x2498f62b87db76297a33c0e)]),(60,.ds 0x8ade1 [(67,.ds 0x21d [(28,.dc 0xe7)]),(64,.ds 0x925e46297a4fccf2fc9c1480e [(31,.dc 0x1e34f086)])]),(2,.s 0 0x94000884040c 0x280102900082090000 0x8014000808a0c000c [(28,.dc 0x5993c39415)])]),(6,.s 0 0x208000014000a0c000e 0x280142800012090040 0x14080801804004e [(62,.ds 0x926447918a5e8ff33c14 [(14,.ds 0x62d7d5913e39472 [(27,.dc 0x13c)]),(28,.dc 0x13b39486)]),(23,.ds 0xba [(44,.c 0 0x2001100100080080046 0x20100000800089000c 0x10000809080404a),(14,.ds 0x2496d57d4f8ff394be1c80f [(27,.dc 0x13c)]),(31,.ds 0x1b55f53e3fce505c0f [(27,.dc 0x9253c)])]),(14,.s 0 0x10800a044008 0x2000002048082010040 0x2000040940098040048 [(19,.ds 0x22b5913e2700e [(27,.dc 0x9253d)]),(1,.dc 0x6c57a589521d40e)]),(31,.ds 0x93db55e8ff [(28,.ds 0x24a4f8e505c0f [(18,.dc 0x9253c)])])]),(31,.ds 0xff [(71,.ds 0x8f80f [(18,.dc 0x9263d8ae1f6dd8a5e80e)]),(60,.ds 0x22b7840f [(67,.ds 0x21d [(28,.dc 0x21f)]),(64,.ds 0x2072e80e [(19,.dc 0x2064f49c)])]),(1,.ds 0x7c40e [(23,.ds 0xba [(44,.dc 0x2495913d)])])]),(1,.ds 0xe [(62,.c 0 0x100000090000209000a 0x1001100100018084000 0x14000801801000a),(23,.dc 0x911644f8df2e89c)])]
private def c15a_24 : Cert := .s 0 0x1880a009400028008c0 0x28180280000a0d4030 0x8012400480088c60f0 [(3,c15a_23),(2,.s 0 0x2004202940008880004 0x180090c64 0x2004240008188802c40 [(59,.ds 0x92a2b62ce625826 [(64,.dc 0x249771c74f0ba27c520f415),(56,.c 0 0x900048010800c40 0x2008021080080d0000 0x1001000180c08c4),(7,.dc 0x1574f05a0f415)]),(25,.s 0 0x100000182000c44 0x200002000118050034 0x10000809a040070 [(42,.c 0 0x2000000048112000c40 0x800a050030 0x118040cf4),(44,.c 0 0x20002001080820100c0 0x4000008112040430 0x42000001900504c4),(57,.dc 0x8193c418cc2183d08c15),(7,.s 0 0x801a040030 0x200002008180010c00 0x198040cb4 [(56,.dc 0x24e81df739ccc16852)])]),(28,.ds 0xe7 [(7,.ds 0x93d3c398961583d09815 [(57,.dc 0x1cf62c5a)]),(4,.c 0 0x2000200140080090844 0x20000108c0014 0x200048090852040),(18,.dc 0xfe25c36),(31,.dc 0x7c4fe2fc5e)]),(7,.ds 0x73d042583f [(11,.ds 0x18b55c5a [(47,.dc 0x8adc94f08717c3d08c15),(4,.dc 0x24a8adb121c23)]),(4,.dc 0x1f121c23),(10,.ds 0x52 [(44,.dc 0x7c5c7598ba)])]),(18,.ds 0x96 [(57,.s 0 0x108008040c10 0x200002008100010044 0x80040900108042054 [(64,.dc 0x81d8a5e93d41014)]),(4,.c 0 0x10002948180010840 0x200000008008040014 0x90040000188052844)]),(4,.c 0 0x10002940180090844 0x2204200000008880014 0x2014200008188812840)]),(10,.ds 0x1c6548fe39cba27852 [(71,.s 0 0x200080290800a040400 0x8000080820900a2 0x28000001000980c0082 [(13,.c 0 0x8000001000180c0002 0x200002100180090400 0x8198042402),(54,.ds 0x9263e8be046d5644f5072783e [(18,.c 0 0x210002100180010402 0x2010000108008040020 0x2a00000000188050082)]),(32,.c 0 0x280002000102010402 0x8000010800a0c0020 0xa000001001080d0082)]),(44,.ds 0x72566 [(31,.ds 0x879e3590ca270860ac0f [(59,.c 0 0x2000000108080080402 0x204000008010850000 0x40000000908c0482),(69,.c 0 0x20010001000028c0400 0x10000080800920a0 0x2000040100090052080)]),(32,.s 0 0x2000000100102840400 0x13000001000900a0 0x20013401080000c2080 [(1,.c 0 0x2000000108002080082 0x4000008102850420 0x840400001008c2482)]),(1,.c 0 0x2000800108002080082 0x4800008012850420 0x840400000108c2482)]),(32,.ds 0x93e1979904378ca [(42,.c 0 0x20000000401020c0402 0x110000000a0900a0 0x1140008108042482),(1,.c 0 0x8102840402 0x13000080080900a0 0x813400001080c2082)]),(1,.ds 0xe [(57,.dc 0x875cf5e93c398de3289f2583f)])]),(32,.ds 0x104 [(67,.ds 0x24a91219 [(1,.ds 0xac0f [(60,.dc 0x871e15553b418bf2180e),(14,.dc 0x21d725524f1062fc861cc0e)])]),(25,.ds 0x23d811c95553e3383d [(56,.ds 0x2447193d3285f0f80e [(44,.dc 0x24a8a5f77053c41ccc1d42b),(42,.c 0 0x1000000008102004842 0x200000000800a050020 0x20000000401080400c2),(27,.ds 0xde [(6,.dc 0x37)])]),(6,.dc 0x4f1063300e),(1,.c 0 0x100000010800a040802 0x11000008102014030 0x810000040108050082)]),(56,.ds 0x7180e [(42,.c 0 0x30000000001080c0802 0x10000000401000140e0 0x400480080d20c2),(23,.ds 0x910ba [(11,.dc 0x3785f),(44,.c 0 0x2000000100100890042 0x40108000084020 0x400081000120c2)])]),(1,.ds 0xac0f [(14,.dc 0x811c959d522e8861cc0e),(60,.ds 0x1e6 [(23,.dc 0x1e3591062fc9c2186a0fc0e),(42,.dc 0x78d573789e258871a83f0dc0e)])])]),(56,.ds 0x7180e [(42,.s 0 0x30008000480020c4800 0x80000801a010022 0x10000000000180c6882 [(54,.c 0 0x30000000000080c0802 0x10000000400000140e0 0x400480080d00c2),(6,.c 0 0x2000900048012000042 0x20080000800a0d4020 0x801000000180c6062)]),(23,.s 0 0x30000021000008800c2 0x1000000100010094820 0x420080100068e2 [(47,.dc 0x93e425f53b37cbf218721682b),(59,.c 0 0x1000800108008080882 0x2000802008000810040 0x20000000000188840c2),(27,.dc 0x24f37cbf1c86a1682b)]),(28,.dc 0x8753c3983d)]),(28,.ds 0xe7 [(19,.ds 0x9c [(59,.c 0 0x2000800048080810042 0x1000802108000080810 0x1800000100090094842),(31,.ds 0x3f80e [(71,.dc 0x23d8bd8f5913b394861a82b),(23,.ds 0x244590ba [(11,.dc 0x5e)])]),(1,.c 0 0x3000000140000890042 0x1011000100010084830 0x10000008010012842)]),(1,.ds 0xac0f [(14,.ds 0x72 [(31,.dc 0x92a194f0fe394bf1d40e),(44,.dc 0x92a1d7d5d97253c2fc861cc0e)]),(60,.ds 0x1e4 [(67,.dc 0x929e15553b3f8bf2180e),(25,.dc 0x1e75553c3f80e),(31,.c 0 0x100001000800128c2 0x2014000108000840000 0x20040000000908500c2)]),(31,.ds 0x23d4ecfe394bf2180e [(13,.dc 0x2445906a)])]),(31,.ds 0xfe [(71,.dc 0x92a3d8a6194f0e52186f17c23),(23,.s 0 0x30100001000808000c0 0x1210002108000012820 0x80900068e0 [(67,.dc 0x1e74f4e72187717823),(4,.dc 0x21823)])])]),(31,.ds 0x3f80e [(71,.ds 0x24a8e61d5f53c [(64,.c 0 0x80280800a0c0012 0x840008082012020 0x8000400000880c2092)]),(23,.ds 0xba [(11,.dc 0x92a1d785d95f53c2fc9e),(44,.c 0 0x20000001000808900c2 0x201000100000084030 0x2000000080800120c2),(72,.dc 0x24a9061d5f53c)])]),(1,.ds 0xac0f [(14,.ds 0x72 [(44,.dc 0x21d725674f0ca2e8861cc0e)]),(60,.ds 0x1e6 [(23,.dc 0x24a865e45f53b2fc9c2180e),(42,.dc 0x78d573789c258871a83f0dc0e)])])]
private def c15a_25 : Cert := .ds 0x864e5 [(13,.s 0 0x102148080002000 0x10010880080040c0400 0x18001080000900c2404 [(57,.ds 0x91a2f6f99e63c9e2586a09c0f [(64,.dc 0x2076ed8e1580e),(44,.c 0 0x2000000100014000442 0x2000800000040c0014 0x800080100c2446),(6,.c 0 0x1000000000014002046 0x120008a0000040c0014 0x880080100c0042)]),(23,.s 0 0x1011100100010800040 0x121000a100080080412 0x1108008090082442 [(2,.dc 0x24a81999588fe39cbf27014),(55,.dc 0x1bf1480e)]),(69,.ds 0x24e705561a836 [(4,.c 0 0x2800000140084080040 0x2000001000100c0014 0x2000000048090042044),(44,.ds 0x1663fc96 [(6,.c 0 0x2001080100084080044 0x10080080000c2004 0x800088000094042040)])]),(4,.s 0 0x2000008148000042000 0x82008084000054 0x804088000094042044 [(1,.c 0 0x18000001400100c0012 0x3010080100084080040 0x2010000008090042052),(19,.c 0 0x800002140014080044 0x1000088000080080010 0x1800088008094002044)]),(1,.ds 0xf [(72,.dc 0x9113b2706f0d80e),(6,.ds 0x1c7678ff25837 [(19,.c 0 0x2000100140080080042 0x1000008004082000 0x804100008090002042)])]),(6,.s 0 0x3001000040084002044 0x10010021080040c0004 0x28040021400900c0040 [(56,.dc 0x925f1719bf67d8a589523986d)])]),(6,.s 0 0x2000a02148082000040 0x1880008006040038 0x280020000009004407c [(72,.ds 0x911f563d564ecca2e89c0ac0f [(59,.c 0 0x2000100048080800042 0x12000020080000c0010 0x10041000000900c0042)]),(23,.ds 0x24a77dc65913f2e89c1cc0e [(4,.dc 0x8add96fd9f62d3d3fce608c16),(49,.ds 0x18e [(31,.c 0 0x200100000800088002c 0x1082000080080044 0x80008090004068)])]),(56,.ds 0x929f56f99f63cd61cc2b0580f [(19,.c 0 0x2000102140000080046 0x88000800408402c 0x90200801000006a)]),(19,.s 0 0x2001080140084080044 0x20100200800008003e 0xa0408200009400005a [(14,.dc 0x93e2e6396455cff1c8370780e)]),(1,.ds 0xf [(5,.dc 0x24a6fd9f4ecd40ac0e)])]),(19,.ds 0x1f53f89e [(23,.ds 0x2e80e [(11,.c 0 0x220180200000080001a 0x1900008080080800 0x20010200009008081e),(44,.ds 0x59c15 [(55,.ds 0x1b9 [(56,.dc 0x1c6),(69,.dc 0x22b)])]),(49,.ds 0x18e [(31,.dc 0x9259f3fc9f1482607815)])]),(49,.ds 0x18e [(57,.c 0 0x100000a000000084c0c 0x10080000014080014 0x1000a008010000018),(31,.c 0 0x1001800008004004c2c 0x108a000084080014 0x800888008090080028)]),(1,.ds 0xe [(57,.c 0 0x1000008100000084c0a 0x10080100014080010 0x1000800801000001a),(42,.ds 0x152 [(11,.c 0 0x200000000800008080a 0x1180000014080010 0x10004801000001a)])])]),(49,.ds 0x62c75 [(60,.ds 0x79c96 [(3,.dc 0x93e1c81de16293b3fc5f1481e),(31,.c 0 0x4002008012840400 0x2011000008082000800 0x2094000000090840880)]),(5,.dc 0x93a3d67d8a4ecff3509614815),(31,.s 0 0x1000880008086000c80 0x80a008002840018 0x180008800009484408c [(67,.c 0 0x2000002008000840018 0x1000080008084004c00 0x1800002000090040c1c)]),(18,.ds 0x96 [(57,.ds 0x21c811c96658e4ec26 [(25,.c 0 0x1000008008002044c08 0x10002008012000010 0x1008800001004008c)])])]),(1,.ds 0x1f52580e [(57,.dc 0x21d81dc96ed99398d30f426),(23,.ds 0x3f8ba [(11,.dc 0x1d9719bb664bf0f827),(44,.ds 0x167 [(55,.ds 0x1b9 [(56,.dc 0x1c6),(67,.dc 0x1bb5913e)])])]),(42,.ds 0x152 [(11,.dc 0x765c76ed99554e734c3d0981e)]),(31,.ds 0xfe [(18,.ds 0x23d3fc1e [(10,.ds 0 [(3,.dc 0x2494ec52)])])])]),(31,.ds 0x7c4fe [(23,.s 0 0x1000880008080800484 0x2011800108000004830 0x3010080100090000884 [(3,.c 0 0x1010000108000804c08 0x2011080100080000000 0x200000000809080000c)]),(18,.ds 0x23d3fc960b81e [(10,.ds 0x2b [(3,.dc 0x24f6ed6634cca14815)])])]),(18,.ds 0x96 [(57,.ds 0x22b72475 [(64,.c 0 0x8008002040408 0x10080008014004010 0x1000800001004009c),(67,.dc 0x91a1f6ecd315c2707815)]),(42,.ds 0x152 [(11,.c 0 0x200000000800204080c 0x201180008016000010 0x20010004001004009c)])])]
private def c15a_26 : Cert := .s 0 0x300000a1001040c0c06 0x18012000401048040f4 0x80024a0480008c24c2 [(55,.ds 0x6ec26 [(5,.c 0 0x2140102080442 0x200400000800a8c0020 0x20040800001088404c2),(25,.s 0 0x10000008102000402 0x210102000100000850 0x1800080000008c2 [(44,.dc 0x719bf5913d41c970f836),(42,.c 0 0x2000000008102000c42 0x8000800a040010 0x401080404d2),(18,.ds 0x24f81dc14ecde25826 [(69,.dc 0x4f10637c97178560d823),(49,.dc 0x2064f10637ccc25c5a0d823)]),(27,.dc 0x805cf4f10637ccc16836)]),(56,.ds 0 [(62,.dc 0x925c659cdf27c520f836),(27,.ds 0xde [(49,.s 0 0x2000002000108840400 0x10100008100000840 0x20901000000088428c0 [(19,.dc 0x9f)]),(10,.dc 0x5493c41cba15c3d)])]),(27,.ds 0xde [(10,.dc 0x15237cba),(49,.s 0 0x2014200000108800800 0x100020081000c0010 0x842020000088c2090 [(6,.c 0 0x80008100800040 0x20080080c0010 0x800800001080c2040)])])]),(25,.ds 0xce [(49,.s 0 0x10101020001020004c0 0x1011000008108044030 0x8011020000080440d4 [(11,.c 0 0x200400800800a040800 0x2008102000010 0x4008000108040084),(51,.dc 0x8fa0178dce67d8f4f47308c14)]),(56,.s 0 0x10101000001020004c2 0x3010000108100040820 0x20001001000000448c6 [(27,.c 0 0x1000000000102004c46 0x200400000800a040020 0x20040000401080400c6),(42,.c 0 0x20000000080020008c6 0x1000008008102044420 0x10000080401000404c6)]),(1,.ds 0x24981164418ca [(11,.c 0 0x200000800800a040802 0x4000008102000010 0x4008040108040082),(27,.c 0 0x10100000001020004c2 0x1011000008108044030 0x8010000400080440d2)]),(27,.ds 0x93e3d7993b378ca1d8520f426 [(11,.c 0 0x200000000800a040804 0x201000008102000010 0x200000040108040084)]),(18,.c 0 0x20002001480020008c0 0x1001008008102044430 0x18002080401000404c4)]),(56,.ds 0 [(62,.dc 0x1c7664df27c36),(27,.ds 0xde [(10,.dc 0x5493b37cba),(49,.dc 0x18b37cbe27c971dc3e0d82f)])]),(27,.ds 0xde [(10,.dc 0x1e75493b37cba),(49,.dc 0x7998b1d82e)])]
private def c15a_27 : Cert := .s 0 0x2090002000082080c40 0x18810800000060840bc 0x38100c00080840028cc [(59,.s 0 0x902008080000c40 0x88800800c0c4000 0x8001080000880c08c4 [(72,.dc 0x929f562cba0f823),(23,.dc 0x24a705bd62cba1d4560fc23),(4,.dc 0x6f58b3585a0f823)]),(23,.s 0 0x100100800000888042c 0x1001102000080080854 0x148008088002868 [(14,.dc 0x24f81dc16c58a4ecbe1d43e),(55,.ds 0x24a705bd4f06e15c3d [(19,.ds 0x9f [(6,.dc 0x71db94f49c1b426)])]),(7,.dc 0x24f81de3705b1628be0f82b),(67,.dc 0x93de37058a2f82b)]),(56,.s 0 0x30000080000080c282c 0x10000820000040840c4 0x4a0080080420e8 [(10,.c 0 0x8200000604040c 0x10000800e0800a0 0x801c00000080c208c),(25,.dc 0x9264271dbd4eccc1c815),(62,.dc 0x249909c71c86d)]),(18,.ds 0x96 [(6,.s 0 0x2000202008082000040 0x800800a046038 0x2080248000088042048 [(26,.c 0 0xc042038 0x2000202000084000040 0x2000240008088040078),(2,.dc 0x2196c415)]),(64,.ds 0x810de [(25,.c 0 0x200800a040438 0x2011080008082004000 0x28100000000880400bc),(31,.s 0 0x100200000c04043c 0x1008008084002084 0x8000880000880460b8 [(54,.ds 0x1b5 [(14,.dc 0x76),(71,.dc 0x24e8e604)])])]),(31,.s 0 0x1000008008008044c28 0x80042008082002010 0x8800c800008a0420ac [(60,.dc 0x93e1978db1628cc1b45f),(26,.dc 0x1b567d3d3506d0fc26)]),(27,.c 0 0x100000000800a044c38 0x801082008006000084 0x8810c000000c0420bc)]),(27,.ds 0xdf [(72,.dc 0x2499098b3fcde0dc2e0981e),(55,.ds 0x1b9 [(57,.ds 0x1cf [(3,.dc 0x24981dc96f53b3785f0dc1e)]),(62,.dc 0x925bf62cff3785a0dc2e0981e)])])]
private def c15a_28 : Cert := .ds 0x3f89e [(62,.ds 0x7c40e [(56,.ds 0x1c6664de [(10,.s 0 0x2000000900008080404 0x88000800408202c 0x2004800108008002028 [(1,.dc 0x925f1719b55913d1b40e)]),(6,.c 0 0x1000100900000080046 0x100088800000c08402c 0x94800800800206a)]),(27,.s 0 0x1001000000008084c1e 0x1001080008084080064 0xc080008c00205a [(59,.c 0 0x1000800008080004c46 0x88000800c080010 0x88080056)]),(6,.ds 0x37 [(72,.c 0 0x100000080800008200a 0x3000000000080080070 0x200400000808000004a),(3,.dc 0x93dbb6657a4f4ff34c9c07816)])]),(23,.ds 0x2e80e [(11,.s 0 0x200100000800088080c 0x201180000008080016 0x20014080800880001a [(31,.c 0 0x2000800800080080806 0x1880800008800018 0x4000808888001e)]),(44,.s 0 0x2000800108000882008 0x1000100080084076 0x8c000808000204e [(10,.c 0 0x2200000100080880402 0x1880108000082028 0x20080000808000242e),(56,.dc 0x77dbb67d3d1bc360bc1f0580e)]),(6,.ds 0xff37837 [(72,.dc 0x2448b9d971db14ec9c0981e),(3,.ds 0x22e791c76e5994ec9c07814 [(14,.ds 0x6dc75 [(47,.dc 0x17f)])])]),(27,.s 0 0x1200100000008880416 0x100188000800008402c 0x20094080800800203a [(31,.dc 0x91ddc6fd3c3fc9f0ac2307817)])]),(6,.s 0 0x3000100140080080046 0x100108000000c08403c 0x14000808800207a [(71,.c 0 0xa0000010000808001a 0x2000000108080080060 0x220004080008800205a),(47,.s 0 0x3001200000084084044 0x20100000800808003e 0x220020080008800005a [(56,.c 0 0x120000800000c08400a 0x100808000080060 0x20018880000800004e)]),(69,.ds 0x22f [(5,.dc 0x71db93582b)])]),(27,.ds 0xdf [(72,.dc 0x2418bdc65480f),(55,.ds 0x1bb09c0f [(5,.dc 0x1520bc0e)]),(1,.ds 0xe [(57,.dc 0x925cf4fcde34c9c1c8520981e),(42,.ds 0x152 [(11,.dc 0x785df6dd554fcde34c9c0981e)])])]),(1,.ds 0xe [(57,.c 0 0x1000000900000004c1a 0x288900004080000 0x24800800008201a),(42,.ds 0x152 [(11,.c 0 0x200000000800008080a 0x11c0000004080010 0x14004800000001a)])])]
private def c15a_29 : Cert := .ds 0x929f67399e5585a1581f [(52,c15a_19),(17,c15a_20),(15,c15a_21),(22,c15a_22),(16,c15a_24),(28,c15a_25),(32,c15a_26),(49,c15a_27),(19,c15a_28),(31,.ds 0x1f13f80e [(23,.ds 0x905b9664df2e85e0d80f [(64,.dc 0x24f81cff378520f81e0580e),(44,.ds 0x8be19765be6c59f5913d0f816 [(10,.dc 0x8b9bb4fc6f0f42f0540e)]),(69,.ds 0x91dbf [(27,.ds 0 [(72,.dc 0x9062b3fcde0dc2e0981e),(55,.c 0 0x2200800800008800018 0x800808080000c60 0x200000000088002cd8)])])]),(6,.ds 0x66436 [(27,.ds 0x24e90a3a864df348971c80f [(55,.c 0 0x80080800a04200a 0x2000800008080000070 0x200008000008804004a)]),(18,.ds 0x2418e5e16f99f358970580f [(69,.ds 0x8ac2f [(14,.c 0 0x800900002044008 0x2000800808082000040 0x2000040100080040048)])])]),(18,.ds 0x2193fcde2581e [(71,.s 0 0x8080090000a042818 0x280808808082000422 0xa0000810008804049a [(54,.dc 0x92a296dd9e5893c08c0e)]),(10,.ds 0 [(3,.dc 0x24f6ed7a5913d34cca14816),(27,.c 0 0x800808082000486 0x200188000800c040020 0x20000400000880420a6)])]),(27,.s 0 0x180080000800e004c8c 0x201800008082000032 0xa8004080008c00208e [(55,.dc 0x8b9bf0fc0e)])]),(18,.ds 0x2580e [(57,.s 0 0x101000810000804680a 0x1090040908002000410 0x800c880000a04049e [(26,.ds 0x3486d [(11,.dc 0x92a1973db56657c4f4d30fc26),(6,.c 0 0x90000804201a 0x2000200100004000040 0x200024000800804005a),(69,.dc 0x8adb567d7a5993d350520fc26)]),(6,.s 0 0x1000080108002000044 0x800800a04401a 0x800c880000804204e [(69,.c 0 0x100000090000a04201c 0x3000280000000004044 0x2000240108008040058)]),(69,.dc 0x2428ad7c4fc6e14823)]),(42,.ds 0x152 [(11,.c 0 0x200080000800a04080e 0x19c0008006000010 0x14004000804009e),(6,.ds 0xde0dc1e [(72,.dc 0x93e4286557)]),(27,.ds 0xde [(10,.dc 0x93e196ecd325c520f82f07816)])]),(6,.ds 0xde0dc1e [(72,.dc 0x24f90a19)]),(27,.ds 0xde [(10,.ds 0x939bb5e8d3328520b80f [(71,.c 0 0x28080080000a00040a 0x80840808002042020 0xa0004000000804208a)])])]),(27,.ds 0x93a195e95237852 [(11,.s 0 0x20080000800a00081a 0x2005a80048006800000 0x2a0420004000880009e [(47,.dc 0x92a397c5c97197c4fc1f)]),(6,.s 0 0x881880840006800044 0x28080080000a00403a 0xa010c000800c00204e [(72,.ds 0x242558be [(56,.dc 0x92a417ddc65493b2e80e)]),(56,.ds 0x1c7 [(3,.c 0 0x200000004800a80000e 0x180008006004040 0x14080000800004e)])]),(1,.s 0 0x80004800a80041a 0x801b80008006004080 0x88034080000800209a [(5,.dc 0x247719bf35c2b),(72,.c 0 0x100080080000a00001a 0x2004a00848002800000 0x200420004000880209a)])]),(6,.ds 0x36 [(62,.dc 0x7c5c66640e),(51,.ds 0x199 [(56,.ds 0x1c65480e [(23,.c 0 0x2000000900000800046 0x808900000006028 0x84800800000206e)]),(1,.dc 0x1d9725574f8d42fc370780e)]),(1,.ds 0x1c95480e [(23,.dc 0x241785c66e5672e827)])]),(1,.s 0 0x200080010800200088a 0x4a08048002804430 0x8424884000080248a [(26,.ds 0xd3 [(5,.c 0 0x8900004000402 0x2014000908000000020 0x2014008040000000482),(4,.dc 0x1f10fc26)]),(64,.s 0 0x80804800080040a 0x1940808002006030 0x8001c880000200208a [(57,.dc 0x1cf6d57a3286a15c3e)]),(56,.ds 0x1c6 [(3,.ds 0x1f [(10,.c 0 0x90800280040a 0x2000080900000000000 0x200400004800000000a)])])])]
private def c15a_30 : Cert := .s 0 0x4400248002c00800 0x1080008000800e0b0084 0x10804440840018880084 [(15,.s 0 0x80200a40080408801 0x84400808008840000 0x804680040088848085 [(76,.dc 0x26672555),(49,.ds 0x21962d3c [(26,.dc 0x875c96293b3505e)]),(26,.ds 0x864d4 [(47,.ds 0x20f7c5d173d9f4f4d30fc0e [(18,.ds 0x20975dce6657d4f00f [(7,.dc 0x1d15fc3d)])]),(1,.ds 0xf [(62,.dc 0x20f7c5d167c0e)])]),(1,.ds 0x7240e [(42,.dc 0x6e555)])]),(49,.ds 0x83df163896 [(23,.dc 0x209751bf62d3d3fce637806),(57,.ds 0x82407 [(67,.dc 0x874e7)]),(31,.ds 0xff [(71,.ds 0x23d82407 [(54,.dc 0x23983dd467d8b4f4de27806),(27,.dc 0x75d8a3f89e25c5e0f406)]),(27,.c 0 0x8000000000a4c0805 0xa00820000860b0080 0x200c000808c060085),(0,.dc 0x21f7459f6289e17806)]),(0,.ds 0x7 [(71,.ds 0x8f609 [(54,.dc 0x751b762d3f3789e0f406)]),(65,.dc 0x825f7)])]),(1,.s 0 0x820800a4c0802 0x820280048006830080 0x8a02488400088c0082 [(28,.ds 0xe5 [(67,.ds 0x21975999 [(31,.dc 0x8f5d73f897)]),(31,.dc 0x23d825f575db9664fe25c3e)]),(31,.dc 0x239825f775db93f8df25c3e)]),(57,.dc 0x99a1d83dd173d9f3989605806),(18,.s 0 0x10080000a0001a040805 0xa0080808086030000 0x1082008004009c050085 [(54,.ds 0x1b567d573503f [(71,.dc 0x2398add44f483)]),(51,.ds 0x19f [(26,.dc 0x21f5f8d4)])]),(0,.s 0 0x80000a0001ac00801 0xa00888400860b0080 0x20048048098880081 [(71,.dc 0x8ea1f5f53c3f8e537c5e)]),(31,.ds 0x3fcde [(71,.dc 0x8fa1d83dd167ce6)])]
private def c15a_31 : Cert := .s 0 0x8080800a08000408802 0x1828088280000400009c 0x1000408004800400908e [(23,.s 0 0x900208080808800 0x1020080200800800108a 0x808010080008800988a [(60,.ds 0x8a61978d8f5f13d41006 [(27,.ds 0 [(49,.c 0 0x2000108801089 0x8180008800 0x80000000088808889)])]),(2,.c 0 0x802a00108801018 0x900008180008800 0x10000008880989c),(32,.ds 0x99d3e4106208c07 [(56,.ds 0x219705bd [(51,.ds 0x98d9f [(0,.dc 0x71d994ec06)])])]),(4,.dc 0x26708c06),(0,.c 0 0x802a08008800089 0x980008080008800 0x8000100000088809889)]),(32,.s 0 0x200102000104408816 0xa000800810c000084 0x2a410a040008009092 [(57,.s 0 0x200008104408804 0x1020000200010c040017 0x10000200008008049083 [(75,.ds 0x25d [(7,.ds 0x3f [(18,.dc 0x25a7253b1783d)])]),(67,.ds 0 [(55,.ds 0x1bd [(12,.dc 0x67)])])]),(0,.ds 0x7 [(65,.ds 0x82497 [(75,.ds 0x25d7dd99 [(42,.dc 0x156)]),(51,.dc 0x7058b4f1073485e08c06)]),(51,.c 0 0x8801000000104440801 0x8001102008000008010 0x102040100049891),(18,.ds 0x25c3d [(67,.c 0 0x204010c041001 0x1000008104008810 0x800080008008048801)])]),(18,.ds 0x25c3d [(67,.s 0 0x102040104008804 0x1000108000010c041016 0x100008008049812 [(71,.dc 0x8e98b)]),(65,.s 0 0x2048100008800 0x1000108000010c041012 0x8800000008008049816 [(56,.dc 0x67c62)])])]),(31,.s 0 0x18080800a00080408803 0x8084800808008041018 0x1080408000008804909f [(60,.ds 0x67c65 [(69,.dc 0x1e46657a3fcde2587f17c1e),(49,.c 0 0x5002000008440009 0x1000008080008800 0x4000000088049889)]),(26,.ds 0x8653c34c65 [(47,.ds 0x5f467 [(7,.dc 0x7c57c4ecd21780f)]),(49,.dc 0x7d98b3fcde348961fc5f08c1e)]),(49,.dc 0x1b96285e)]),(18,.ds 0x98a5a8e8df348971783d03c07 [(55,.ds 0x219739bd5593c19c5a09c06 [(47,.dc 0x7253f378961fc6217c230780e)]),(45,.ds 0x99e5c [(51,.ds 0 [(60,.dc 0x8a5e3),(56,.c 0 0x1800000020000404080f 0x8200100008004008004 0x1020010004000004908b)])]),(51,.ds 0 [(60,.dc 0x22978d8a),(56,.s 0 0x902048000009800 0x1000080000800404000f 0x808010080000004880f [(7,.ds 0x5e83d [(75,.dc 0x25a)])])])]),(0,.ds 0x37c07 [(26,.ds 0x2197d9ce5593c0f406 [(47,.ds 0x5f43f [(12,.dc 0x22f7ddc967cd31885e),(56,.c 0 0x80000c000089 0x100808000008800 0x4100000008008889)]),(56,.dc 0x8a5c763d55378d31fc1e)]),(55,.ds 0x739b9 [(56,.dc 0x8bdf671d8f4ecde1fc3d07806)]),(51,.s 0 0x4a00248000408801 0x1802008000001098 0x8084202840000009089 [(71,.dc 0x8ea1962d7c4fc7f1945f0f41e),(56,.dc 0x25c865c75f13b1fc650f41e)])]),(51,.ds 0x23f8b9e77198e4ec26 [(3,.c 0 0x18200002200004408806 0x800400804800400000c 0x1028400a84000000800a)]),(27,.ds 0xdf [(55,.ds 0x1ce6e40f [(56,.dc 0x8bdc763d3b3787f1983e0780e)])])]
private def c15a_32 : Cert := .s 0 0x8080800a40002801888 0x1828080280000a0d0007 0x100000400480088c108f [(60,.ds 0 [(28,.ds 0x39c9c [(62,.c 0 0x200800200108b 0x20000008082090800 0x2400000009008088b),(31,.ds 0xfe2fc0e [(3,.ds 0x21f6393c3fce527c96 [(23,.dc 0xbe)])])]),(32,.s 0 0x8102040803 0x22100200800a090080 0x250000401080c1083 [(23,.dc 0x87209785b54f4bf27067)]),(62,.dc 0x7d8ff3783f),(31,.dc 0x8757d4f0fe2fc9e19c1f03806)]),(32,.s 0 0x10000000008102040807 0xa2030200800a090080 0x108243000401080c1087 [(23,.c 0 0x10000000008008881087 0x2008100010810 0x18000040000108090887),(4,.ds 0x8f427 [(7,.ds 0x7dc3d [(57,.s 0 0x8000000008102010800 0x10200002008008040013 0x10000000000108050887 [(54,.dc 0x1b7)])]),(57,.dc 0x9761d725b5)])]),(56,.ds 0 [(62,.ds 0x7d83f [(28,.c 0 0x1000000200800200108f 0x20100008002090800 0x1002410000001008088f)]),(28,.ds 0xe7 [(19,.c 0 0x1000000004000088100f 0x200102000010090800 0x1000010000801000080f)])]),(28,.s 0 0x18080800000012040807 0x8284802040002811018 0x1000400004801084101f [(7,.ds 0x8f5f15553c3fcba21c5f0f423 [(75,.dc 0x25d5485e0fc0f)]),(19,.ds 0x23d7d5d94f0fe3949e [(75,.ds 0x259 [(57,.dc 0x7380f)])]),(31,.c 0 0x1000000000800284100f 0x220002008082010810 0x1082400000009005080f)]),(65,.c 0 0x1000080004800a84100f 0x20802008082010810 0x1802004080008805080f),(4,.ds 0x25d8757d4f0fe21823 [(23,.c 0 0x10000000208008880087 0x200002008080010810 0x10000040800088090887)]),(31,.c 0 0x10000800208082080887 0x20080200800a851008 0x180800408000888c108f)]
private def c15a_33 : Cert := .ds 0x27c8b08c17 [(23,.s 0 0x800800109801818 0x20800808180080084 0x2006000009888109c [(45,.s 0 0x808208008800808 0x200820008081001010 0x2800008980108c [(19,.c 0 0x20000888181c 0x200100008080080004 0x200160000088801018)]),(49,.ds 0x1d971d8b4f43e08c14 [(53,.ds 0x87da9 [(59,.dc 0x7713c0fc15)]),(28,.dc 0x4f03f09815)]),(56,.dc 0x825df67d7f41c9c0f814)]),(57,.ds 0x1c9 [(3,.c 0 0x8000020000a4c080c 0x2800220080030a0000 0x20006280001904000c),(69,.ds 0x22b [(17,.c 0 0xa001014c0804 0x2000000080180a0014 0x200000a00118041090)])]),(3,.ds 0x1c625c1f [(19,.ds 0x5e89c [(31,.c 0 0xaa0000848000c 0x80800a0804 0x68000098000808)]),(65,.ds 0x20e [(28,.dc 0x83dc74ecff394c42585f07815),(31,.dc 0x3f8b2)]),(31,.c 0 0x2a0000b44000c 0x8083020800 0x6000009804080c)]),(56,.ds 0x1c6 [(32,.s 0 0x8103020804 0x2a000a000108080084 0xa402804800a0a1080 [(18,.ds 0x866096d897 [(7,.ds 0x3d [(53,.dc 0x1af)])])]),(18,.ds 0x20e39c97 [(7,.s 0 0x80000801b040804 0x20080aa08002000000 0x8a40018040084 [(53,.dc 0x2296bd8f5f16a55d3b22c15),(17,.dc 0x22963c8b)])])]),(31,.ds 0xff [(27,.s 0 0x20000b4c1810 0x200000080830a0084 0xa0040800088041094 [(59,.ds 0x7709f [(24,.dc 0x2097d98a4f0c717c3d08c15),(49,.dc 0x62d3c2788f1943d08c16)]),(49,.c 0 0x800b4c0804 0x20002008082020090 0x240200000880e1084)])])]
private def c15a_34 : Cert := .ds 0x71c9f [(23,.ds 0xba09c0f [(49,.ds 0x63c06 [(3,.dc 0x791b96293b3fce5378be17c1e),(27,.c 0 0x800008008881001 0x802008180000810 0x80000e0000188080801),(31,.dc 0x97de777db962d3c3f8e527823)]),(3,.s 0 0x8208008800808 0x10001080008080080003 0x6800009888000b [(75,.dc 0x971c76653b2e85f03806),(47,.dc 0x1c76a5995f13d2e85f03806)]),(31,.s 0 0x8000800a00080880801 0x8200800808008001012 0x200060000098081813 [(51,.c 0 0x10000800008080881003 0x1800208010000810 0x18000040a00090080803)]),(0,.ds 0x6 [(45,.dc 0x975bd5bd3c3789e17c23)])]),(3,.s 0 0x1820100220000440080a 0x80010000480840a0001 0x1020006204009008000b [(55,.ds 0x6f57c [(28,.c 0 0x48080480801 0x20008200800000000a 0x20400204009008000b),(56,.dc 0x22971dbb63d7d5553c37806),(27,.dc 0x8adbf62d7d5553c37806)]),(47,.ds 0x22973dc76a57d37806 [(71,.dc 0x8bdaf67c9c)]),(56,.ds 0x8a5c763cde03c06 [(42,.dc 0x1c167c0e)]),(51,.ds 0 [(71,.dc 0x22f67d8f3f89c07c06)]),(27,.ds 0xde [(49,.dc 0x975f67858a4f0d317c06)])]),(4,.s 0 0x800a00108480803 0x18a00882800104000010 0x188000c000800c080003 [(28,.s 0 0xa00048080480801 0x10200802008000020012 0x10a04202040090080003 [(26,.dc 0x8add97258b554e735c0e),(75,.dc 0x19f)]),(42,.ds 0x2295588b [(1,.dc 0x1df6e5b75553b35026),(27,.dc 0x99a598adb96c56f5553c41c8f)]),(31,.ds 0x25c6f8fe37cd627c8e03c07 [(71,.c 0 0x802a08080080801 0x200808008008020012 0xa00008000088080803)]),(17,.dc 0x2669763d4fc8f)]),(17,.s 0 0xb00a00180480800 0x800808118020003 0x4320040098081003 [(49,.dc 0x9763f7c5e7725c76a58a17806),(69,.dc 0x25d8fde771da955806),(51,.c 0 0x18000800a00110400803 0x80008088080800a0000 0x10004008040190081003)]),(1,.ds 0x7240f [(71,.c 0 0x800a00108001802 0x808808180080000 0x68000098081002),(31,.c 0 0x808208008480802 0x80018a0008084001000 0x8000068800098081002)]),(31,.ds 0x3fc07 [(71,.c 0 0x800800208080080801 0x200802008008001000 0x40800098081801),(27,.c 0 0x802a08080480801 0x1020580000800c000000 0x204000000088081801)]),(0,.ds 0x6 [(45,.s 0 0xa00208008480801 0x8a01880008004000000 0x88052a004000c081001 [(51,.c 0 0x8001840200004400801 0x8801300008004080000 0x800b40040000081001)]),(22,.dc 0x1ce41ce7378b72785f)])]
private def c15a_35 : Cert := .ds 0x1c7 [(23,.s 0 0x808208008800888 0x102008a2008001001002 0x828006a80000980108a [(28,.dc 0x2298659f398c21943f07c06),(32,.ds 0x8ae19839b16b58b41cc219407 [(55,.dc 0x2096f466)]),(0,.c 0 0x802008009801089 0x220900208000000800 0x80a0140a00008800889)]),(17,.s 0 0x8084800a00111040800 0x1808080280800002008a 0x1000402224011004108a [(0,.ds 0x25d8659f55d0437806 [(45,.c 0 0x8000800200009040809 0x8080100008001020000 0x80900040008041089)]),(27,.c 0 0x1800080284000900108a 0x8000800a08100060800 0x1000402020010804088a),(51,.ds 0x19e [(28,.dc 0x865f5638e725c3e0780e)])]),(1,.ds 0xf [(3,.s 0 0x820800a04080a 0x40a0048007000000 0x808406884000904000a [(28,.c 0 0x808000000000704000a 0x80100008010000800 0x410004001004080a)]),(65,.s 0 0x10000001f000802 0x8000840808007040000 0x8004960840018041002 [(32,.dc 0x25983dc76c5a96790637c96)])]),(3,.s 0 0x828400a84000b000008 0x18080080a00016040800 0x204048208018040808 [(53,.c 0 0x1000000020000e040809 0x2808006000000 0x10004022840008040009),(0,.c 0 0x800400284000f040009 0x8000100208017000800 0x41c0200018040809)]),(0,.ds 0x6 [(45,.ds 0x16f [(7,.s 0 0x800248002000881 0x488800800e040000 0x8004068040008040081 [(24,.dc 0x8adf66fdb15bd55378c22583d)]),(27,.c 0 0x80020000f040801 0x280100008007000000 0x284900040008041001)])])]
private def c15a_36 : Cert := .ds 0x1e722c23 [(76,.ds 0x2677241f [(31,.s 0 0xa0808800081400880 0x80800808008061018 0x24028000098041098 [(45,.c 0 0x4000200009440818 0x10000000008081020080 0x10004020000088041098)]),(65,.c 0 0x4800800109441818 0x20a08848100020000 0x24228040018041018)]),(3,.s 0 0x8080000808001420808 0x8280002800018040003 0x402004801806000b [(45,.c 0 0x800000020000944080b 0x8280008008081020000 0x28402804008804000b),(31,.c 0 0x800100280000844000b 0x8001020008081020800 0x80402000009904080b),(51,.dc 0x8bd9f63d3b3989622c1f03806)]),(1,.ds 0x5bd554ecde2c8651683d0980e [(32,.dc 0x259865f56b59e4f0df0fc23),(31,.ds 0x23d5a8fe39cdf3189719827 [(65,.dc 0x2097d5ae)])]),(31,.s 0 0x8000800800081420881 0x8001800808018040010 0x5020000098061091 [(45,.ds 0x23d879f1791a95a88b19c3d [(24,.ds 0x79cc4 [(59,.dc 0x22f7d9d94f0ff378c725823)])]),(71,.ds 0x23d39467 [(53,.c 0 0x802808008040001 0x820008080020810 0x800020000088040881),(49,.dc 0x18b4f0ff398de2588f0f423)]),(49,.ds 0x7918f39467 [(27,.dc 0x25f79ddf62d3c19423)])]),(0,.ds 0x6 [(45,.s 0 0xa00208008400801 0x8000020008001021010 0x8800a20040009001081 [(60,.dc 0x7913b25865),(18,.ds 0x96 [(57,.dc 0x96a1d6a56f308971885f)])]),(22,.c 0 0x8001802800110400801 0x82a1800008008020010 0x2a0000040118001891)])]
private def c15a_37 : Cert := .s 0 0x8080802a40113441800 0x188a1a8080000e800080 0x820240208118c40880 [(58,c15a_30),(15,c15a_31),(16,c15a_32),(2,c15a_33),(19,c15a_34),(56,c15a_35),(17,c15a_36),(3,.s 0 0x808000080000b44080b 0x1828422a840002800000 0x426804800884000b [(26,.ds 0x2295a8d3 [(28,.c 0 0x200048080000801 0x200800404000a 0x420204009004000b),(49,.dc 0x87e0f7c5c96a5993fcd4),(31,.dc 0x1f63fc0f)]),(28,.ds 0x19e39c07 [(42,.dc 0x15625c0f),(31,.ds 0x9663d87e0f7d59f4f0ff39406 [(23,.ds 0xbe [(1,.dc 0x97219825e36ed994f8c42e85f)])])]),(45,.ds 0x16a [(24,.ds 0x23f8a61978dbb664c4 [(31,.dc 0x23a7c4ff2e85f)]),(31,.dc 0x7d8ff2f80f)]),(31,.dc 0x7d8ff2f80f)]),(1,.ds 0x157378b21985a0980e [(28,.ds 0 [(12,.c 0 0x808048082801002 0x880008016440800 0x84008000090440802),(31,.c 0 0x800008083400882 0x5880008016840010 0x8804000000090840092)]),(32,.ds 0x104 [(75,.dc 0x825f7725554ed0725c3d),(67,.dc 0x8e61d785b96bd9f4ecd4),(25,.c 0 0x8008102440802 0x20000800a001090 0x4228040108041082)]),(45,.ds 0x16a [(24,.ds 0x864c4 [(59,.c 0 0x800208081000802 0x4800008008840010 0x804000040089840082),(31,.c 0 0x208081000802 0x5008008008840010 0x804088000089840082)]),(31,.c 0 0x28208082400802 0x508000800e841010 0x804028000088841092)]),(31,.ds 0xff [(71,.dc 0x23d866096ddaf4ec3d),(23,.dc 0x25d875b95f53c3f8df0f823)])]),(4,.ds 0x23 [(26,.ds 0x22b724d7 [(31,.dc 0x875f662d7d5a93c3fcde16806),(0,.ds 0x6 [(45,.c 0 0x208004040801 0x200208008008000090 0x4228040008040881)])]),(55,.s 0 0x80a00840083400881 0x284802a00112840010 0x4200248190840081 [(27,.ds 0xde [(42,.dc 0x229865bf5553c2583d),(31,.c 0 0x4802a0800ac40001 0x200800008083000810 0x84000000089840881)])]),(76,.ds 0x262 [(42,.dc 0x26187dad67d3c),(31,.s 0 0xa0800008083400880 0x480800800a840010 0xa4068000098840080 [(47,.c 0 0x4000808008c40010 0x10000020008081000800 0x4020000089840890),(45,.c 0 0x400020000bc40810 0x10000000008083000080 0x10004060000088840090)]),(24,.dc 0x9861d7d99f5f53c2f85a)]),(31,.s 0 0x800820208083c00800 0x20480200801a040011 0x8084060800099040801 [(7,.ds 0x2598f5b16a57a2fc3d [(51,.dc 0x8e5b567d7d5bce53085a0f806)])]),(0,.ds 0x8adc92dc06 [(45,.s 0 0x80020800a440801 0x800a00048002800090 0x8800260040008840081 [(24,.c 0 0x4000008009840801 0x200208208000000010 0x804208240008840081)])])]),(31,.s 0 0x8080820a00083401800 0x1008588080001e840001 0x8004060008099841001 [(71,.ds 0x8f62b865b762d7f4f03d [(27,.s 0 0x8080020800a000881 0x200822008083001000 0x80060800089001081 [(18,.ds 0x87496 [(7,.dc 0x23d6c5a96297a17c3d)])])]),(49,.s 0 0xa0808008083400880 0x480200800a840001 0xa4068000098840081 [(26,.ds 0x219664d6 [(12,.dc 0x83df1628ff378d32586217c06)]),(12,.dc 0x219825e36ed996286717806)]),(7,.ds 0x25c6a43e [(24,.ds 0xc2 [(45,.c 0 0x4000200009840801 0x10200088000081000080 0x40c8008088840081)])])]),(0,.ds 0x6 [(22,.ds 0xb7 [(45,.c 0 0xa00208008400801 0x80810c0008002000000 0x8080a4004000a001081),(57,.c 0 0x808112400801 0x20200800a001080 0x80002e0800118001081)]),(45,.ds 0x16f [(7,.dc 0x7796a55cde3105a),(27,.s 0 0x800b840801 0xa01080208006000000 0x8050a024000c841001 [(57,.dc 0x9722973dbd6d56a4ecd431067)])])])]
private def c15a_38 : Cert := .s 0 0x19800002940004080010 0x100802001104b0040 0x10042b48110402050 [(59,.s 0 0x18000a0300084490040 0x11200002100018080013 0x100000a0008098010043 [(42,.ds 0x156 [(55,.c 0 0x800008008480003 0x210800208010000050 0x10000240018080043),(17,.c 0 0x11000800008008080003 0x10800208010420050 0x10000240018480043),(64,.c 0 0x1000080020800c480003 0x808048000010010 0x10000028040018090003)]),(64,.ds 0x206 [(55,.c 0 0x802208018400003 0x800008080080010 0x80000098080003),(17,.c 0 0x10000802208018400003 0x8080080800a0010 0x10800008000098080003)]),(62,.c 0 0x10000802208080400043 0x80010800c0b0010 0x10004020100098080053),(17,.ds 0x8e [(53,.ds 0x9862977d8a22c0e [(71,.dc 0x23d771a959d3c27c06)])])]),(1,.s 0 0x180000030001c480012 0x10000801081800b0040 0x80000c0800198032052 [(42,.c 0 0x9000000040008080012 0x9010000200114430040 0x10040208118482052),(64,.dc 0x67c8b)]),(27,.s 0 0x1900000204000c080001 0x9000000a00104430050 0x10000040a08108492041 [(55,.c 0 0x2a40180400041 0x80000108080010 0x48088082051),(71,.dc 0x23a62d7d5a93c3fc8f),(31,.dc 0x5e96a3fcb2)]),(31,.ds 0x5b9643fc07 [(28,.ds 0x9122b6f98b3f88e21823 [(22,.c 0 0x10002100010480041 0x190000800000800a0010 0x19010080008090002041)]),(22,.c 0 0x1010002b00080480041 0x190000801000000a0010 0x180100c0008080002041)]),(0,.ds 0x7 [(45,.c 0 0x9810000200004400041 0x90000801400000b0010 0x10040148000082051),(22,.c 0 0x1010000900110482041 0x10000021480000a0010 0x80100c2040110000051)])]
private def c15a_39 : Cert := .s 0 0x19801002140008085000 0x1000000a00110090460 0x18801040a08118006440 [(59,.s 0 0x902148008081400 0x10000800008080010043 0x10800100100098084043 [(72,.ds 0x8adf5 [(45,.dc 0x16a55465)]),(45,.ds 0x16a55472 [(12,.dc 0x8e865)])]),(3,.s 0 0x100000010000808440b 0x1200102b00010090040 0x140a0801800004b [(42,.ds 0x81d52 [(14,.dc 0x8a6017056a55d3b39487)]),(64,.ds 0x98a5a8e9e470457 [(31,.c 0 0x10001002a0000808040b 0x11000008080090000 0x1081000000009801400b)]),(62,.ds 0x1f6 [(1,.ds 0x5a80f [(47,.c 0 0x1000000000080094442 0x4000008008080008 0x400080008801004a),(31,.c 0 0x1001000200080094442 0x1000108008080008 0x400010009801004a)]),(31,.ds 0x2415f56a4ecff39487 [(49,.dc 0x244791b162875)])]),(31,.ds 0x17d5a93e3fce503c07 [(27,.ds 0x7913d03806 [(47,.dc 0x8f6295e93b21c75)])])]),(56,.ds 0 [(1,.ds 0x969c6590e61c80e [(42,.dc 0x966076c4871cc52)]),(62,.s 0 0x102b00000085440 0x4000100018090021 0x4142a08018002041 [(32,.ds 0x107 [(27,.s 0 0x19000000000108084021 0x4002000100011400 0x4040008008083421 [(6,.dc 0x418df27036)])])]),(0,.ds 0x25a62d641c86e0b806 [(42,.ds 0x25d91d3c278771b42b [(6,.ds 0x25f9113d418e637c9c1bc36 [(45,.dc 0)])])])]),(1,.s 0 0x1000000940180090442 0x1801000108018084020 0x8801000000198017042 [(54,.dc 0x90a047d5d45a95527c72),(45,.ds 0x16a [(42,.dc 0x97de45546f)])]),(31,.s 0 0x1010002b00080090440 0x11801000108018084020 0x18811000000098017040 [(54,.ds 0x2016d93d20c06 [(12,.dc 0x261906398be067dde16d467)]),(0,.ds 0x1d407 [(60,.ds 0x1e4 [(44,.dc 0x8adf77856f4f48318806)]),(71,.ds 0x2398bdd74f48319c06 [(28,.dc 0x23f8a60174462)])])]),(0,.ds 0x16414807 [(45,.ds 0x5a957 [(12,.dc 0x8e9e459866)])])]
private def c15a_40 : Cert := .s 0 0x10000c02940180080003 0x801c00208114020040 0x18801000200094087043 [(3,.ds 0x98de371db54f4d32dc9c1cc1e [(75,.ds 0x81d3b [(31,.c 0 0x10002300080480041 0x2000081080000a000a 0x21400800009000004b)]),(64,.s 0 0x80100a240004084008 0x100010000080800a0003 0x1000004a84009000000b [(22,.ds 0xb2 [(14,.dc 0x811b167d8a5e95727c7503806)])]),(17,.ds 0x8e [(1,.c 0 0x1100a00080480042 0x10001480000a0008 0x80010014009000404a),(31,.c 0 0x1002b00000480009 0x100010000080800a0040 0x10800000100090004049)]),(31,.c 0 0x10801000200084084043 0x1002108000480008 0x1000004290009040004b)]),(54,.s 0 0x10800000200184480043 0x1402140000085020 0x10000442148180001043 [(56,.c 0 0x10000002140104081003 0x10100200104004060 0x10010140208000080043),(64,.dc 0x811d44109e)]),(5,.ds 0x2042dc2b [(56,.ds 0x20771cd4 [(17,.ds 0x8108f [(28,.c 0 0x18000002140000001043 0x80000080080000a0020 0x10004008000010080063)])]),(17,.ds 0x8f [(71,.ds 0x8f4e5 [(12,.ds 0x62 [(47,.dc 0x17c)])]),(28,.ds 0x39462 [(75,.ds 0x25c [(64,.dc 0x96a072708e),(22,.dc 0xb2)]),(22,.ds 0xb2 [(42,.dc 0x156),(12,.dc 0x67)])]),(22,.ds 0xb2 [(42,.dc 0x9720167d6a5550627c8b0d82f)])])]),(56,.ds 0x81dc7 [(26,.dc 0x5f13d34c62)]),(64,.ds 0x811d9 [(22,.c 0 0x10010002a00110400003 0x100080480800a0000 0x10000008040190087003)]),(22,.dc 0x971e45fd072dc62)]
private def c15a_41 : Cert := .s 0 0x1000802148000081428 0x11801080300114484040 0x8800840a08110402068 [(2,.s 0 0x2b40110081444 0x8000000084a203c 0x840a08118402468 [(16,.s 0 0x902148008081410 0x800208110010064 0x140b00118082054 [(3,.s 0 0x400094000808000c 0x200002200010090444 0x4040208018000448 [(31,.dc 0x8a5f16296a5993b3fce521c52)]),(31,.ds 0xff [(28,.c 0 0x2100080091440 0x800108000082030 0x800008090012044),(45,.ds 0x16a [(12,.c 0 0x10000300080090040 0x204000108008081020 0x214000000088011044)])])]),(51,.ds 0x67cb6 [(56,.ds 0 [(62,.c 0 0x80a10000008302c 0xa081100a0044 0x4808a00110002068)]),(31,.s 0 0x42a000804a0044 0x1040010800008003c 0x10440100080023058 [(59,.c 0 0x10802308010401040 0x8000080800a0010 0x10000200090480044),(28,.ds 0x39467 [(13,.dc 0x2017459f5893d3fce622c23)])])]),(56,.ds 0x7d5ad5e9644ec6514816 [(54,.c 0 0x400214000808100c 0x208100080464 0x4040200108001448)]),(31,.s 0 0x42b000804a0440 0x108008081038 0x4000009802145c [(13,.dc 0x4f4e722c6d08c17),(59,.ds 0x8be067ddae22c57 [(27,.c 0 0x802208080400440 0x8000080080a0014 0x20000088081444)])])]),(4,c15a_38),(16,c15a_39),(51,c15a_40),(56,.ds 0x1c7 [(32,.ds 0x8bd3d418df2383603c06 [(75,.c 0 0x8000002140008080003 0x8000000008100020460 0x40000001080a0443),(5,.ds 0x2678a5c16f9ad4ecd60ac07 [(62,.dc 0x7d5b1)])]),(1,.ds 0xf [(17,.ds 0x17f4ecde22c751940e [(59,.c 0 0x1000000300010084442 0x8001080080a0000 0x4820040018001442),(5,.dc 0x25a7197d554e623c6215c2b)]),(27,.ds 0xdf [(6,.s 0 0x1000100200004084042 0x800008008082028 0x490004000800306a [(47,.dc 0x7dd7d19c2b)]),(45,.c 0 0x1010100200008084402 0x10800008004002028 0x490004800808302a)]),(45,.s 0 0x1000100300000080442 0x1000880108004086028 0x490004800000306a [(64,.dc 0x811b927872)])]),(17,.s 0 0x19000800100008086029 0x2b080000a0440 0x4822a40008003469 [(28,.ds 0xe7 [(49,.dc 0x910e51a862)])]),(27,.ds 0x5fd3d37806 [(75,.dc 0x25a7d5c163d554ec57)]),(0,.ds 0x17f4f406 [(75,.dc 0x13b)])]),(1,.ds 0xe [(59,.s 0 0x1010000300080084402 0x181000010801c420000 0x80402004009c481002 [(55,.ds 0x1bf3fce6378b627037 [(64,.dc 0x9f)]),(6,.dc 0x2428e8d227036)]),(5,.s 0 0x100040010000c481002 0x1000000b08110080460 0x804400a40118001442 [(64,.s 0 0x81040020010c480002 0x10400048180001420 0x40840098081402 [(17,.c 0 0x10400a00180080402 0x10400008118420020 0x20040098481022)]),(17,.ds 0x5e96a3fc8f [(28,.dc 0x8e9d13986515836)]),(31,.c 0 0x1800000300084480442 0x1004400108008081020 0x4400800098001442)]),(17,.s 0 0x900000010000848700a 0x1000000b081100a0440 0x804000a4011840044a [(60,.ds 0x7c5e4589521b465 [(31,.s 0 0x1000a00080480442 0x10001000080a1008 0x10808800344a [(28,.dc 0x5893b3946f)])]),(31,.ds 0xfe2dc56 [(3,.dc 0x97df16bd7a5a8ff394b61d452),(27,.dc 0x9763f7c57a5a8df1d46d19436)])]),(31,.s 0 0x1000000b00080480442 0x100508010000c085008 0x404000808800344a [(71,.dc 0x23a5f53b3946f),(28,.ds 0x969f139cb71a862 [(3,.c 0 0x100084480442 0x14000108000080008 0x1400000009000444a)]),(64,.dc 0x97cff378b61481e)]),(27,.ds 0x91de46fd3b378d72d877 [(6,.ds 0x244 [(14,.dc 0x1f5759b15fd552dc72)])])]),(17,.ds 0x8e [(59,.s 0 0x1000802300008480001 0x10000001480800a0440 0x800040088005441 [(71,.ds 0x23a [(28,.dc 0x23d8be06764fe3946214836),(49,.dc 0x8f60677cfe37c6214836)]),(76,.ds 0x2667d5d96b4e6 [(64,.dc 0x99e04554b627c52)]),(28,.dc 0xe519c36)]),(5,.s 0 0x1000002b001804a0440 0x9000400108008081020 0x8804400040188021440 [(76,.dc 0x2677c5d139c65),(28,.dc 0x9662f81dd1548e52dc6214806),(0,.ds 0x6 [(10,.dc 0x971f17456641cff3789e23c57)])]),(31,.s 0 0x1000002b000804a0440 0x11801000108018084000 0x18801000000098027440 [(3,.ds 0x8f47507c07 [(60,.dc 0x1e459ce5),(28,.c 0 0x10000100080084441 0x2000021080004a0008 0x214002000090400049)]),(0,.ds 0x6 [(10,.ds 0x52 [(22,.ds 0xb7 [(60,.dc 0x1e1)])])])]),(27,.dc 0x2667917a4ecde22c7519406),(0,.dc 0x7917a5993b22c7519406)]),(31,.ds 0x3fc07 [(71,.s 0 0x42b00080080441 0x108008083028 0x800040000098003049 [(59,.ds 0x1df [(12,.dc 0x22f819d9)])]),(28,.ds 0x3946e [(75,.c 0 0x10000100080080441 0x200002108000480028 0x214002000090400049),(22,.ds 0xb2 [(12,.c 0 0x802100000480041 0x210000008080081020 0x214800000090001041),(10,.dc 0x1624f09f15c06)])]),(45,.ds 0x1b75a865 [(22,.ds 0xb2 [(10,.ds 0x77db54f4fe37c560bc1f [(75,.dc 0x13b3fcde15c2e07806)]),(27,.ds 0x267791bd6d53b378b61c86e [(12,.ds 0x6fdb72c806 [(76,.dc 0x261)])])]),(27,.ds 0x267791bf4ecde35c720ac06 [(54,.dc 0x99a4234857)])]),(27,.ds 0x771b75e93c378b22786515c06 [(72,.dc 0x1de4ec9c),(3,.ds 0x1b54f49c [(75,.dc 0x13b)])]),(22,.s 0 0x1001042900080480440 0x11001880008000086028 0x8000860008080003468 [(0,.ds 0x6 [(10,.dc 0x779bd6d5a94ecff1b8570b81e)])])]),(0,.ds 0x5fd3d37806 [(75,.dc 0x13b),(71,.dc 0x5f53b)]),(27,.s 0 0xc0204010c401408 0x11801c80008100084020 0x198010c080000c486008 [(45,.s 0 0x1800800200008480028 0x11001080040004084440 0x840048008002468 [(75,.dc 0x9753b),(12,.dc 0x8f9df5b95237cd62d8620d82f)]),(6,.s 0 0x9000802840100401040 0x1900108000000c084020 0x840808108482060 [(71,.dc 0x23f5f53b41cde270370b81e),(3,.c 0 0x1120100000000c484008 0x1002848000080040 0x204002840008400048)])])]
private def c15a_42 : Cert := .ds 0xfe1f83607c0e [(10,.s 0 0x2208080008407 0x1000188000800c440028 0x808080080008844a02f [(71,.dc 0x8f619811d45e9644ec6f),(42,.ds 0x152 [(65,.ds 0x99a04785d46f53b1bc15 [(26,.dc 0x13d)]),(45,.ds 0x7716f [(3,.c 0 0x20800c44000b 0x10001080048000008400 0x800000004000804840f),(27,.ds 0x5a956348b21581703c07 [(5,.c 0 0x1808000020000c440003 0x8080000048000008420 0x10000080040008048407)])])]),(56,.ds 0x219811bd5e9644f86f05407 [(62,.ds 0x971f56ec14 [(44,.ds 0x9993f05806 [(75,.dc 0x975f74ec7f0ac1e)])])]),(44,.ds 0x77167 [(5,.c 0 0x10000400300084408003 0x4400108000040420 0x18004080000080048407),(65,.ds 0x266971e17513d [(62,.ds 0x7d5df6e5644ec6f [(75,.dc 0x588ff2c87f15c1e),(26,.dc 0x13f)])])]),(65,.ds 0x971dc7517a4f46f [(62,.ds 0x999f5785b94ec2b [(26,.ds 0xd7 [(13,.dc 0x83df17453c34c6d)])]),(64,.ds 0x811df [(75,.dc 0x9753b3fcde2c8961fc570ac1e)])])]),(56,.ds 0x26377dbb67cdf34c970bc16 [(72,.dc 0x244865f55e96a5553b1bc65),(64,.ds 0 [(45,.ds 0x5a865 [(42,.ds 0x5546f [(75,.dc 0x9720771d994ecde2587f0ac1e)])]),(65,.ds 0x83ddc [(3,.c 0 0x284800804000b 0x1001010000800400c000 0x801010000000804800f),(18,.ds 0x82606719b96641703c07 [(5,.c 0 0x1800000204000c041007 0x8010100008004008024 0x10010100800008048003)])])]),(62,.ds 0x7dddc [(5,.c 0 0x18000002a00004008047 0x800010010800c000024 0x10004100100008009043),(45,.ds 0x5a865 [(44,.ds 0x999f577d644ecd21c86f [(75,.dc 0x7c5c76647f0dc1e),(55,.dc 0x13f)])])]),(45,.ds 0x2195a865 [(44,.ds 0x999bd5913b348721bc670ac15 [(59,.dc 0x98ddc6ed6f5893c34c7318816),(51,.dc 0x19416)]),(42,.ds 0x5546f [(75,.dc 0x971c76653b378961fc370ac1e)])])]),(51,.s 0 0x18880800a0008400c047 0x8080c02908000040038 0x1000440214008004905f [(60,.ds 0x219811e36297a5913f2c86f [(18,.dc 0x1564f46d19c0f)]),(13,.ds 0x23d811d45bd642c86a [(26,.dc 0x1f7629625493d34c6d)]),(64,.ds 0x23d818b21d4670540f [(76,.ds 0x811d97517a1942f [(65,.ds 0 [(59,.dc 0x77d524f4b718823)])]),(42,.ds 0x25d811d975156 [(65,.ds 0 [(59,.c 0 0x800008004440007 0x1080000800000c010 0x10000040000049007)])])]),(22,.ds 0xb2 [(14,.dc 0x2196297a4f073)])]),(22,.ds 0x26377dbb37cb70bc16 [(72,.s 0 0x80802a00080408043 0x284c00808008000038 0x20440000008800b05b [(42,.dc 0x875564f06708c0f)]),(4,.s 0 0x18000802a00080408047 0x8020880140000000010 0x1002000014808000a057 [(27,.ds 0xdf [(42,.ds 0x97e2b87e0977db95553c1bc23 [(64,.ds 0x267972067713b0981703c07 [(13,.dc 0x6a)])])])]),(65,.ds 0x83ddc [(3,.s 0 0x290800840000f 0x1001108000808000c040 0x1400004008800804f [(75,.dc 0x9713b)])]),(45,.ds 0x266865dc75d6a59cb21942b [(55,.ds 0x1df751645553f1bc2f [(27,.ds 0x771564f46d19c0f [(5,.dc 0x8be1f811f56e5554ec650ac0e)])]),(42,.dc 0x971e4751574ecde1fc750dc1e)])]),(45,.ds 0x9996f [(3,.s 0 0x181000030000804000f 0x1001108014008400c040 0x4808804804f [(75,.dc 0x25d8053b)]),(18,.ds 0x97 [(71,.dc 0x23a865d75a96737c65),(26,.ds 0xd30bc27 [(27,.dc 0x865d75a95637cd21942b08c0f)]),(27,.s 0 0x9001400200008045016 0x19001080040080008045 0x40004808804b053 [(59,.c 0 0x800208008044007 0x210800008080008050 0x10000040088049047),(5,.c 0 0x1090000240080008041 0x90400008008041022 0x8000480040088049047)])]),(27,.s 0 0x988080024008400c041 0x18081c80000008001012 0x40004808800b053 [(2,.dc 0x87ddf745554f06f1942b08c16),(5,.c 0 0x10400200084008043 0x290400008008000020 0x284000040088009043)])]),(65,.s 0 0x18000c02940080008047 0x8004c00008008040038 0x1000400000008804f05f [(26,.ds 0x75cd4 [(59,.dc 0x819f54f0d319c0f),(64,.dc 0x8180f)]),(64,.ds 0x97604 [(59,.dc 0x1df4f47318823)])]),(18,.ds 0x97 [(71,.ds 0x239819d737c0f [(69,.dc 0x8f57c59d3b1a827)]),(26,.dc 0x37cd30bc27),(27,.ds 0x98dbb37c2f09c16 [(72,.ds 0x9062b [(58,.dc 0x2448a57a4ec2b)])])]),(27,.ds 0xdf [(72,.dc 0x9062f7ddd7),(55,.dc 0x1bb0bc27)])]
private def c15a_43 : Cert := .s 0 0x11000800208082004447 0x204c0200800a051010 0x18084440800088043057 [(42,.s 0 0x1001800248002045404 0x10000800008002010063 0x19081040200000046047 [(4,.dc 0x99a418ae075bcde21c2303806),(65,.ds 0x20e [(18,.ds 0x37c97 [(6,.ds 0x26290a09785d6558720d817 [(12,.dc 0x99a4171d52378960dc1603806)])]),(27,.ds 0xde [(72,.dc 0x9060975dc737c3603806)])]),(27,.ds 0xdf [(6,.ds 0x78c97218730d817 [(72,.dc 0x9096a5588319c06)])])]),(44,.ds 0x167 [(5,.ds 0x2b [(69,.dc 0x8f629745b633815),(62,.s 0 0x20100308002000400 0x10000000008082010067 0x18020100100080001047 [(54,.c 0 0x10000400100080001447 0x4400300000010020 0x10004040208080000047)])]),(62,.ds 0x7456f5887519457 [(54,.dc 0x751644f4871c86214823),(65,.ds 0 [(58,.dc 0x20f7c5644f4ca1dc52)])])]),(64,.s 0 0x821802208002005404 0x1000080000800a050023 0x18821040a00008046007 [(4,.c 0 0x10000802a0800a040007 0x10800008082010010 0x18010040000088052007),(31,.ds 0xff [(18,.s 0 0x18000802a0000a040407 0x8010800808082010020 0x10010000000088057007 [(54,.dc 0x204751b54f4831dc67),(58,.ds 0x23a83e014f4831c857 [(49,.dc 0x8f53c1d46e14815)])]),(27,.ds 0xde [(45,.ds 0x16a [(12,.dc 0x99a3a81de17646703806)])])])]),(5,.ds 0x2b [(69,.ds 0x229 [(71,.dc 0x8f5b65e8ce)]),(49,.ds 0x18a [(72,.dc 0x244865b64f4ce)])])]
private def c15a_44 : Cert := .s 0 0x80284800a040407 0x10821980208006400000 0x88a0140200008442007 [(24,.s 0 0x10842b08001002400 0x10011080100009040007 0x804840048008042007 [(5,.c 0 0x10010002b00009040407 0x100c0108081020020 0x108040c0040088060007),(17,.ds 0x99c8b [(60,.ds 0x83a017c5e65b9524ec6d [(31,.dc 0x83de35a93d3fcde2588f03806)]),(31,.dc 0x999df4ecfe1bc1603806)]),(31,.ds 0xff [(18,.ds 0x8e62b785b96d58b4f4de2586d [(67,.dc 0x21f0580e)]),(27,.ds 0x8fa0e805f1799b54f4de1b416 [(59,.c 0 0x10000802200008000407 0x210800008081000000 0x10214000000089000007)])])]),(44,.ds 0x166 [(2,.s 0 0x80140300082002400 0x800108000460020 0x80940000082442024 [(65,.dc 0x20f779c73fcca2d89623c2b)]),(1,.ds 0x1e76fd6235cb222c56 [(56,.ds 0x1c123c2b [(53,.ds 0x2197d5ad [(13,.dc 0x2097ddae5a9644f4d322c52)]),(62,.s 0 0x308000000402 0x80008c0100006022000 0x8004840008002002002 [(5,.c 0 0x100006000402 0x20100208006020020 0x24100200000020402)])]),(5,.ds 0x2b [(17,.dc 0x9663a7d56a5913b3fcb623c57),(31,.c 0 0x400300004440402 0x8080440108082000020 0x8084060000082040402)]),(31,.ds 0xfe [(18,.c 0 0x800208082000402 0xc20108006060000 0x8080460100080042002)])]),(17,.s 0 0xc00300000442420 0x2a0500108080020000 0x2a4920000080442020 [(0,.ds 0x6 [(22,.c 0 0x800208080020401 0x21800108000400020 0x80a0000100080422001)])]),(5,.ds 0x2f [(71,.c 0 0x40200082000401 0x420108002040020 0x800460100080040001),(56,.dc 0x99a5c865bd6b56a59d3b3502b),(31,.s 0 0x80440300086400400 0x18000480108000040020 0x180840e0000082040400 [(0,.dc 0x975f76f407)])]),(31,.dc 0x8e96a3fcd22c857)]),(17,.ds 0x9988b [(60,.dc 0x1e45a9574ecff2c857),(5,.s 0 0x80a0102a00080020400 0x18080000808008040027 0x10824100040088060007 [(22,.c 0 0x18080002a00008400007 0x80a0000008080020420 0x10020000040088020407)]),(31,.dc 0x2638e98b5f56a3fcb223c57)]),(5,.s 0 0x88a0000a40086400400 0x1808000080800a040027 0x100200e0040088040407 [(49,.ds 0x21e628d4 [(71,.c 0 0x10402000008040401 0x90400008082000020 0x8006000008a040001),(56,.dc 0x219826077dcde2585205806)]),(56,.c 0 0x1800000084000e040407 0x8014000208006000020 0x100140e0200008040007)]),(31,.ds 0x16a3f8df [(18,.ds 0x25c8be1c5f13d3fcde [(71,.dc 0x23a8a61d62d7d4f057)])])]
private def c15a_45 : Cert := .s 0 0x9881880340007005004 0x18080800008082000063 0x118010c0200084006047 [(17,.s 0 0x1801c00300009044020 0x10000400108081020047 0x18001800000088043067 [(42,.ds 0x25c6b555 [(13,.c 0 0x11001000040009040007 0x1001000208000020044 0x10000000200008042043)]),(53,.dc 0x21d)]),(18,.ds 0x96 [(26,.ds 0x21d5a9664f0de34866 [(42,.dc 0x55c0e)]),(71,.s 0 0x80080030800a040001 0xc20008003000062 0x420100009043043 [(54,.c 0 0x800400200081000043 0x400108009041020 0x40100088041043),(31,.dc 0x21c745a94ecff)]),(27,.ds 0xdf [(6,.s 0 0x100080020800a040007 0x10001880048083004040 0x8080040040089042047 [(12,.dc 0x266865bf6dd551942b),(5,.dc 0x99a5c871bd4ec2b)]),(31,.s 0 0x100080020000a044007 0x210820008083001020 0x8290060000089043007 [(58,.dc 0x26691e29872016fc77)])])]),(27,.ds 0xdf [(6,.s 0 0x80c0020000f006000 0x400008081000067 0x8482004008a003047 [(54,.c 0 0x11801400200084004047 0x201400008009000020 0x10204000040089001047),(69,.ds 0x22e771d6330c6 [(13,.c 0 0x1801000240084000045 0x201400008009000004 0x200400040089002041)])]),(31,.s 0 0x180080020800a000007 0x10001880008087005000 0x8080040000089003007 [(5,.dc 0x2669721c6f53b3482b)])])]
private def c15a_46 : Cert := .ds 0x117 [(64,.s 0 0x800008080428dc0002 0x100800044141b8001 0x10008080038049003 [(25,.ds 0x99e3d805ed534ce25c6205c0f [(22,.dc 0x9999f57cef398cf1941603806)]),(76,.s 0 0x10100020400581000 0x80844289f0000 0x121480a0038c40000 [(15,.ds 0x7e [(22,.dc 0x99a012c865)])]),(41,.c 0 0x410989007 0x400008800440c1f0000 0x4000048020018048007),(2,.s 0 0x400989004 0x4000008084428170000 0x40020480800380c8004 [(22,.s 0 0x400040004a8004 0x10000000430080004 0x10040004030029000 [(27,.dc 0x252804df),(43,.dc 0x257805b757d33450e622c16)])])]),(52,.ds 0x1a1 [(41,.s 0 0x4004000020402bc1000 0x10000000004404198047 0x10404000000010a49247 [(63,.dc 0x7f09f)]),(63,.s 0 0x808000000404e41000 0x10008000004400098007 0x100040000000302c9207 [(25,.dc 0x999373ace633c6512c1603806),(74,.ds 0x25234cbe [(71,.dc 0x945f969d162b09e25c7e19c06)])]),(1,.ds 0xd80e [(70,.ds 0x235 [(29,.ds 0xee [(15,.dc 0x7f)])]),(71,.ds 0x23f56914328a42587f19837 [(21,.dc 0x23a571172187e19c36)])]),(0,.ds 0x2578d5160d806 [(71,.dc 0x2528e5a7568ca29067),(29,.ds 0 [(70,.ds 0x234 [(25,.dc 0xcf),(19,.dc 0x9e)])])]),(74,.s 0 0x4004000080400bc1000 0x4404590240 0xc04000000010e51244 [(15,.ds 0x7f [(22,.c 0 0x4400000000400408044 0x404000084020200204 0x4000080420209240),(29,.ds 0x8fced13417 [(70,.dc 0x237)])]),(29,.dc 0x3bcb2)]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.dc 0x231719a7450ce)])])]),(51,.s 0 0x804008000400f80200 0x100000000044141a8047 0x10004008000010209247 [(70,.ds 0x8d5b76654a394cf2f8961985a [(1,.ds 0x71c0e [(23,.dc 0x8cdc16c59f4dce62fc7e19436)]),(56,.c 0 0x12889841 0x80044020e0000 0x400008000410048841)]),(25,.ds 0x2397d54a3385a [(18,.ds 0x97 [(6,.c 0 0x10000000000012001047 0x8004402040000 0x10000008020410040047),(9,.c 0 0x10000000000012041007 0x8004402000000 0x10000008020410040207)]),(9,.dc 0x26667d37398cf12c1603806)]),(18,.ds 0x52896 [(9,.ds 0x999c76dd99534621341603806 [(71,.dc 0x23d4dce523c4b)]),(11,.ds 0x5a [(71,.dc 0x95a396dc0e)])]),(41,.ds 0x5285a [(23,.c 0 0x10000000020410188847 0x8004400980200 0x10000008004010809047)]),(11,.ds 0x2f85a [(71,.ds 0x95a396dc0e [(21,.ds 0 [(1,.dc 0xf),(74,.dc 0x257)])])])]),(41,.s 0 0x8000020402909040 0x1000808000440c1f0007 0x1040400002001a0c8247 [(21,.c 0 0x11000000000410008847 0x80004408211000 0x10000000020018209047),(72,.ds 0x1b6 [(74,.dc 0x2527dd4a398bf2706513806)]),(11,.ds 0x5e [(25,.c 0 0x800002001a040807 0x8000004402110000 0x4000004018041007)])]),(11,.s 0 0xc000000400f41800 0x808008442c1b0002 0xc04000080038ac1006 [(25,.c 0 0x1000800008001a041007 0x8100084402510800 0x10000180004038440807),(76,.ds 0x99ced3787f [(43,.c 0 0x2140000410588800 0x4000084400bf0000 0x6140080010a49000)]),(15,.ds 0x3787f [(29,.ds 0xed05c07 [(70,.ds 0x8d1163bcbf25c7e19406 [(1,.dc 0)]),(71,.dc 0x23f4dceb2ac6503806)]),(0,.ds 0x7 [(43,.c 0 0x80000a09801 0x80084404740000 0xc04000000400548801)])]),(0,.ds 0x7 [(29,.c 0 0x808000000404dc0801 0x8000004420321000 0x4040000040000e1801),(43,.c 0 0x80000ac1801 0x800844047b0000 0xc04000000410540801)])]),(27,.s 0 0x1180000000040cbc1000 0x40001800044005b0042 0x4404100000008e41242 [(2,.ds 0x2517d8ca13c15 [(15,.dc 0x2c87f)]),(25,.ds 0x1fc704cf03807 [(22,.dc 0x261904b2)]),(15,.s 0 0x11808000000404108043 0x8080004408b41000 0x404000000008a49243 [(22,.dc 0x98652904b2)]),(0,.ds 0x2518fdfc704d32fc9e18806 [(72,.dc 0x1f62f89c1944f)])]),(1,.ds 0x906317bdc60d80e [(71,.ds 0x8e5fe [(54,.s 0 0x8000000804001c0002 0x4420110240 0x800200d1242 [(21,.dc 0x57caf20c36)])]),(54,.ds 0x2357a55f450ef2fcb62bca4 [(72,.dc 0x242704ed21867)])]),(56,.ds 0 [(63,.dc 0x7fc961fc06),(6,.ds 0xd806 [(70,.dc 0x8d55f450ef3389f),(72,.dc 0x909f7450ef39cce2fcaf29065)]),(0,.ds 0x7 [(20,.dc 0x91d5f450ce29006)])]),(6,.s 0 0x80402a89041 0x40020400840067f0000 0x4006040000430548041 [(2,.dc 0x945b145c16)]),(0,.ds 0x257906398c5ef6e5b745806 [(63,.c 0 0x800000000406c88001 0x80004400271000 0x40000000322c9201)])]
private def c15a_47 : Cert := .ds 0x1fc7c5dc6d49f [(11,.s 0 0x1000020058180804 0x100010800040040b8007 0x10004000000058109003 [(25,.c 0 0x1000800002001a000807 0x9080004102110000 0x10000000000158111007),(51,.ds 0x1b6 [(32,.c 0 0x10000000020100188807 0x1040004144120000 0x100040400000400a9007)]),(32,.ds 0x107 [(15,.c 0 0x8000020100108807 0x908000414c100000 0x4000000048009007)])]),(74,.ds 0x2447e5f679162418d405006 [(15,.ds 0x78d04 [(5,.ds 0x2b [(55,.dc 0x1bf),(6,.dc 0x37)]),(6,.c 0 0x4000000020100108045 0x100010414c100000 0x4000100048009045)]),(6,.ds 0x959f1538f539cd3270360bc07 [(52,.c 0 0x4000000020110180045 0x1000004004190020 0x5000000114001045),(20,.ds 0 [(0,.dc 0x95d4d29006),(32,.dc 0x104)]),(32,.c 0 0x4001000020104020045 0x100010404c090024 0x40001001480a1041)]),(5,.dc 0x94a417d56752904378d31942e)]),(1,.ds 0xd80e [(72,.s 0 0x1000000000108181002 0x1000000024102038060 0x4002005a1a8042 [(59,.c 0 0x1000000020000188042 0x40581b0000 0x4000020058009042)]),(60,.s 0 0x8008100108181002 0x9000024102128040 0x4802005a0a8042 [(52,.c 0 0x8000020012188042 0x10004100190000 0xc010000110009042),(16,.c 0 0x9000020112080042 0x1000104048090000 0xc000100158001042)]),(5,.ds 0x1fe3502b [(17,.dc 0x7fd6241cde2909c23c37),(55,.dc 0x1fc7d5b95894e410e533ca4),(32,.ds 0x104 [(25,.dc 0xcf)])]),(32,.ds 0x104 [(25,.dc 0x1f56e5a1528ca29065)])]),(0,.s 0 0xc800100118101001 0x88000241061b8000 0x40c002005a088001 [(60,.ds 0x7c5e76994d3d8e727837 [(25,.c 0 0x1000020112000041 0x1010104048110000 0x4010100158101041)]),(5,.ds 0x2f [(25,.dc 0x7d5b959d4a3d8df328650d82b),(6,.c 0 0x10014c181001 0x40024104138060 0x40401200580a8041)]),(6,.c 0 0x840020112008041 0x80010414c1b0000 0x4040100058189041)]),(5,.s 0 0xd01200421a0000 0x10000000104114190064 0x100040d0000154021044 [(15,.c 0 0x11008000020104108040 0x8010104148101020 0x90120048009044),(27,.c 0 0x8040020106020044 0x410c190024 0xc04000000a1a1040)]),(32,.ds 0x24441036 [(25,.dc 0x905f56e5a1528ca29065)]),(6,.ds 0x36 [(72,.c 0 0x10000000200020b8040 0x1000000004058180000 0x4000000058139040)])]
private def c15a_48 : Cert := .ds 0x534e6 [(64,.s 0 0x100000001489c1000 0x10010080004114038007 0x100000400200581c8007 [(25,.c 0 0x1001000002011a040007 0x11200004100110020 0x10001200004058041007),(74,.ds 0 [(60,.ds 0x1e7 [(0,.ds 0x6 [(20,.dc 0x20678ca4)])]),(57,.dc 0x9494a3dcdf29c971f86505806),(5,.ds 0x2e [(30,.dc 0x818f7350a727c971f82b05006)])]),(51,.ds 0 [(60,.ds 0x1e3 [(17,.dc 0x819e4418e629c9f25c06)]),(5,.ds 0x2e [(30,.c 0 0x10000000020104188007 0x8004104940020 0x100000080000408c9007)])]),(5,.dc 0x99a0153cf5394a40bc1603806)]),(62,c15a_47),(11,.ds 0x1b541c5f [(30,.s 0 0x200024000398800 0x104010000001043c0007 0x200004140059007 [(25,.c 0 0x8000020102040807 0x8208004002110000 0x208004140041007),(23,.s 0 0x409008020100800804 0x10401000004000098007 0x10008008000140889003 [(20,.dc 0x1e329017)])]),(1,.s 0 0x4080080201081c0802 0x408080004104b31000 0x48000018ae1002 [(25,.dc 0x2377fd0739ccc29c65),(15,.dc 0x1e3664df25c7e)]),(27,.ds 0xde [(15,.c 0 0x8a00020100108801 0x988000410cb41000 0x400200000008a49005),(57,.c 0 0x104000000201083c0805 0x44000c0004106330000 0x1400004000000a0c1005),(0,.c 0 0x44080000201021c0801 0x40808000410cb31000 0x40000008ac1801)]),(0,.ds 0x7 [(20,.dc 0x95de167d0433ca417806),(57,.c 0 0x4400000020102088801 0x400080004104271000 0x400000102c9801)]),(57,.ds 0 [(74,.dc 0x95e34539043949e17815)])]),(51,.s 0 0x400000120104009244 0x401000004106a20025 0x40020052a28241 [(76,.s 0 0x100000401200021a8040 0x104110bc0020 0x40020152a69040 [(9,.dc 0x267535363ccba1884d)]),(20,.s 0 0x4000040120002128040 0x1000104110100027 0x40000150029047 [(23,.c 0 0x100100901047 0x1000124000108220 0x40020150008247),(9,.ds 0x4e [(54,.dc 0x1b75894d410621341603806),(17,.c 0 0x100110101007 0x1200004000120000 0x1200020110000207)])]),(74,.s 0 0x400000100110a41005 0x4012000041040a8024 0x1200020010ac8221 [(30,.s 0 0x44000000201042c0005 0x401000004104008264 0x402c9241 [(23,.dc 0x2317859f41cbf2707e13836)]),(6,.ds 0x36 [(21,.dc 0x2b016),(18,.dc 0x1ce25c7e)])]),(19,.ds 0x9e0dc0e [(9,.c 0 0x100110881007 0x10401040440a0000 0x40020150020207)]),(1,.ds 0xe [(9,.ds 0x6dd6453d06398d32e8961fc4d [(30,.dc 0x535043dcd2328971f867)]),(18,.dc 0x53c961fc37)]),(18,.dc 0x1b6534f739cce25c8e13406)]),(5,.s 0 0x400000002001a3c0007 0x4104bb0060 0x15c861047 [(54,.c 0 0x10000000000104b01047 0x10410c3d0020 0x100000401200080c0047),(52,.s 0 0x4408000020102b41000 0x10408000004100198023 0x10000000000010ac9007 [(26,.c 0 0x114009043 0x100041040c0020 0x100200100c8043),(6,.ds 0x37 [(19,.dc 0x23541c9c)])]),(15,.ds 0x410df350971f836 [(63,.ds 0x99e516f54e2e86205c07 [(44,.ds 0x162 [(23,.dc 0xbf)])]),(44,.c 0 0x400000100104b41001 0x400000024104308062 0x80020000848047)]),(44,.ds 0x164 [(21,.dc 0x2577fd625350618836),(63,.dc 0x266945bb53d06348ba22c2f)]),(63,.dc 0x99a516ed4f410d22e89f22c2f)]),(57,.s 0 0x110000001000183c0007 0x40000c00240063b0040 0x1400004002005a041047 [(70,.s 0 0x4400000020112008042 0x4000101041080f0001 0x101000580c9043 [(54,.dc 0x6d54d18806)]),(52,.s 0 0x4008200020116308040 0x100000000041043d0007 0x100082000000100c9047 [(9,.c 0 0x14008000020102188007 0x8010004104151000 0x100000100000100c9207)]),(15,.ds 0x1041fc4f [(74,.s 0 0x1000200100100009045 0x100008000410c340004 0x200020008348241 [(30,.dc 0x2527254a3d4d41944e)])]),(9,.s 0 0x100000010010c1c1006 0x10000c0004154030005 0x400200581c0203 [(76,.ds 0x998a4 [(25,.dc 0x418df330a7)]),(25,.ds 0x398cf [(30,.c 0 0x8000020102140007 0x1008000004100110200 0x1000000004040041007)]),(74,.dc 0x1cf3d8e634ca727c06)]),(32,.dc 0x4109e)]),(6,.s 0 0x4000000120112180047 0x10400cbf1000 0xc0000158a41047 [(52,.s 0 0x4000800020002b81040 0x100000000041143d0003 0x14400800020112040047 [(60,.c 0 0x4000000020112bc0001 0x1000004000398042 0x110859043),(15,.c 0 0x10400000000104a09047 0x4400800004104340000 0x14000800020000148047)]),(15,.ds 0x999dc6e5041f865 [(44,.c 0 0x10400000000100a09047 0x401080104104340000 0x10000000120000148047)]),(59,.ds 0x779b9538e52e8ac1881703c07 [(44,.c 0 0x10400000000010a01047 0x4000801040043f0000 0x100000001200101c0047)])]),(1,.ds 0x912347914e394d42780e [(21,.dc 0x2427f9e16d5625350439867),(25,.c 0 0x800002010a141002 0x8010104140110000 0x10100058041202),(32,.ds 0x104 [(60,.ds 0x7f1e1 [(54,.dc 0x1f97914d418a627096)])])]),(0,.ds 0x7 [(20,.ds 0x410a4 [(25,.dc 0x24178db96856239cde33806)]),(32,.ds 0x4109f [(25,.dc 0x2418c5fc784ce)])]),(32,.dc 0x234410d2328a427867)]
private def c15a_49 : Cert := .ds 0x1ef [(64,.ds 0x95e04410f52780f [(54,.s 0 0x12044080300540000 0x1001000000430c090007 0x100020400000085c1007 [(29,.c 0 0x100100000001044c0007 0x10200004100101000 0x100002000040200c1007)]),(25,.ds 0x989925790e3b8e733865 [(2,.c 0 0x200008015a540004 0x10000004320010004 0x12000000278541000),(0,.dc 0x819955710c418ed398cc18806)]),(43,.dc 0x252568f739c6503806),(0,.dc 0x2517399539c06)]),(54,.ds 0x1b55880f [(29,.s 0 0x1400200100104181004 0x11400000004104000047 0x10000200000020180243 [(21,.c 0 0x11000000100100400847 0x1000200004120200004 0x10000200004000001043),(18,.dc 0x266725b53bc9617c4f03806),(11,.c 0 0x10400000000104580807 0x400200004124100000 0x10000200004000081007),(22,.c 0 0x11000000100100480047 0x1000200004020081204 0x10400200004100001043)]),(11,.s 0 0x208004100710800 0x1040000400010c3c0007 0x2080040080d1007 [(43,.dc 0x2675710728c9c),(33,.dc 0x267430a3)]),(9,.ds 0x1b7650de2789603806 [(72,.ds 0x91104 [(33,.ds 0x2417b9cf6d8df2d8a627007 [(1,.dc 0x2426c466)])]),(32,.ds 0x104 [(43,.dc 0x7a5cf6c537418d22c8a327067),(50,.dc 0x6d507270971380f)])]),(6,.ds 0x2356dd954183603806 [(72,.ds 0x2417b5ce6d50427c0f [(22,.dc 0x73d062c89c19c0e)]),(27,.ds 0x1e9739b14109f0540f [(76,.dc 0x1ef725b54189c),(22,.dc 0x73d062c89c19c0e)])]),(0,.ds 0x2418d5ce6dd95410de27806 [(43,.dc 0x8d1e973db157cd22c8a425865)]),(32,.c 0 0x114000041801083c0006 0x402040004104710000 0x100020400000084c1006)]),(11,.ds 0x1073d45f [(27,.ds 0x235654de03806 [(15,.ds 0x2578d996410df2c8651680f [(0,.dc 0x235654b71885e)]),(74,.dc 0x95d0637c9617815)]),(1,.ds 0x1953980e [(70,.c 0 0x400000000130440802 0x4000000843020b8000 0x802720c9002)]),(0,.ds 0x19539806 [(70,.s 0 0x400200000110408801 0x4000000843220b0000 0x200080272089001 [(18,.dc 0x252724ca25c5e)]),(74,.dc 0x1ce)]),(74,.s 0 0x40020c080024480804 0x400084004114370004 0x2080801703c1000 [(15,.s 0 0x4100708804 0x4400084080324340000 0x4000000084260049004 [(61,.dc 0x949ee6fd5a4dd0b3acd417817)]),(33,.c 0 0x40020000002007c0800 0x4000800042142b0004 0x4402000000050541004)])]),(6,.ds 0x36 [(72,.ds 0x95e41738f503c06 [(32,.ds 0x104 [(19,.dc 0x251911e973d063bcb21940e),(25,.dc 0x244724ce)])]),(70,.ds 0x23503806 [(29,.ds 0x9596241cee [(15,.dc 0x2528d167410ed2c867),(0,.c 0 0x4000101001004c0001 0x4400000004122020040 0x40000101000220c1041)]),(32,.ds 0x106 [(15,.dc 0x2528d15a41065),(74,.dc 0x94a34739a157d043d4b227c65)]),(74,.dc 0x738e6)]),(1,.ds 0x1953980e [(32,.ds 0x106 [(15,.ds 0x64962569043d465 [(29,.dc 0xef)])])]),(0,.ds 0x19539806 [(32,.ds 0x1ce6f56241cf5 [(27,.ds 0x25772506 [(15,.dc 0x104)])]),(74,.dc 0x738f5)]),(74,.ds 0x95d95589063d4e6 [(52,.s 0 0x4000200000110708040 0x40843243d0000 0x2040802300c9040 [(2,.ds 0x2bc14 [(20,.dc 0xa7)])]),(15,.ds 0 [(32,.ds 0x104 [(43,.dc 0x15f)])])]),(32,.ds 0x65506 [(15,.ds 0x65962569043d465 [(29,.dc 0x16735062)])])]),(1,.ds 0x909ee6495a418b62989619c0e [(70,.s 0 0x400000100138440002 0x4000000843020b8000 0x8027a0c9002 [(52,.c 0 0x801124c1002 0x200084222098000 0x400200004110458002)]),(15,.ds 0x41097 [(20,.dc 0x438a4),(22,.c 0 0x8004180108400002 0x8200004320208200 0x200004048409002)])]),(74,.ds 0x95d62 [(30,.ds 0x242569043d49e19406 [(70,.dc 0x94a317399f57cb2),(9,.ds 0x4e [(2,.dc 0x9493642d072708612c14),(19,.dc 0x4189c)])]),(52,.s 0 0x4400200000110708001 0x4000040843243d0000 0x2040802300c9001 [(2,.c 0 0x200084000099000 0x100803207c0200 0x210004110558004),(63,.ds 0x1fc [(21,.dc 0x7e5c969d954dd0c3ac67),(9,.c 0 0x204000200089001 0x14004304450000 0x2100001304c8201)]),(9,.c 0 0x204080200089001 0x2014084304550000 0x22100001305c8201)]),(32,.ds 0x2344109e [(43,.s 0 0x4402000080100740000 0x4000800041043b8005 0x40020000000004c9005 [(9,.c 0 0x4000000080000088205 0x20800041045f0004 0x2000000100549201)]),(0,.ds 0x2417399529006 [(9,.ds 0 [(50,.dc 0x1c965106)])])]),(0,.ds 0x9063173806 [(50,.dc 0x1c9654e62904e),(51,.dc 0x235)])]),(0,.ds 0x90a346495a410ce2909e19c06 [(22,.ds 0xb2 [(43,.c 0 0x200080012688001 0x4000000841022a0200 0x400200000150009201),(50,.ds 0x194 [(21,.dc 0x654e6),(32,.ds 0x699934dcde33c8f1fc65 [(9,.dc 0x4e)])]),(72,.s 0 0x100000000010a480001 0x1000000004320228200 0x404a0a9001 [(28,.dc 0xe633c9c)]),(33,.dc 0x235)]),(61,.s 0 0x1000204180212288001 0x8808422e2b0200 0x208000078009201 [(32,.ds 0x911bd6555f410ed350af27862 [(25,.c 0 0x418010a000001 0x200004120011200 0x220000404a001001)])]),(33,.dc 0x90635738e6330a727062)]),(32,.ds 0x106 [(50,.ds 0x6544e [(15,.dc 0x1fc739a14d9042ac4b)]),(15,.ds 0x58904 [(43,.c 0 0x200084104008004 0x2010000144740204 0x2210004040549000)])])]
private def c15a_50 : Cert := .ds 0x204410f52780f [(25,.s 0 0x100000c0382001001 0x200008421a550022 0x120040001f8540003 [(2,.ds 0x3dc15 [(29,.dc 0x805ee71d043fccf2d8a625814),(56,.c 0 0x8011a140004 0x10100004100010024 0x10100040058141000)]),(56,.c 0 0x10000000040118141003 0x8084102110020 0x1000008c08007a040003),(51,.dc 0x98a3a78d9255465)]),(56,.s 0 0x10010804000114108001 0x8880841281f0002 0x100080c00780c9003 [(2,.ds 0xba0bc14 [(59,.c 0 0x440008b9004 0x8080800081c0004 0x808084078078000),(20,.c 0 0x40044100829004 0x4000008080108100024 0x4000048084078028000)]),(23,.ds 0x1bd654ba1882b [(76,.dc 0x263805b54d8e52182e)]),(5,.ds 0x2f [(1,.s 0 0xc0c012c1c0002 0x4144131020 0x480800780e1002 [(55,.dc 0x1bd39cdf29c971f862),(15,.dc 0x19f6555f3d4ed37c971f862)])])]),(51,.ds 0x7b5b5 [(0,.ds 0x819e4651063f89c0bc06 [(71,.dc 0x8f6046d9043dc9f2382b),(15,.dc 0x7bde355507348b21942b)]),(31,.s 0 0x10810004000084088006 0x13040004010540020 0x100020400000d05c9006 [(17,.ds 0x22c2f [(60,.c 0 0x40030000000005c1002 0x110000040800a0000 0x4012000000090540002)]),(23,.dc 0x1952e862)]),(5,.ds 0x2f [(1,.ds 0xe [(71,.dc 0x8e59e4dca32588f1fc2b),(50,.ds 0x1ef654e7 [(54,.dc 0x1921982b)])])])]),(43,.s 0 0x11000080080888005 0x10800041145f0006 0x100000401d0549003 [(71,.ds 0x8f55c39462 [(30,.dc 0x95e39811df56904278650ac0e),(5,.ds 0x2b [(17,.c 0 0x40000000801101c0003 0x40801a1020 0x800000000190061003)])]),(76,.dc 0x99a047bd042782f),(5,.dc 0x2047bd042782f0580e)]),(31,.ds 0x654fe39c2f03806 [(71,.ds 0x23d [(30,.dc 0x3dc2b),(29,.ds 0xef [(20,.dc 0x23a4dced28c8f19c2b)])]),(60,.dc 0x95e017bde46d8e52700f)]),(0,.ds 0xbc07 [(22,.ds 0x654e6378b627c7f [(60,.dc 0x949e16d9553bcdf2c87e19406)]),(20,.ds 0x95e39785df6dd95398de0b806 [(15,.dc 0xdf)])]),(5,.ds 0x2f [(1,.ds 0x19539c0e [(71,.c 0 0x100000003081c1002 0x10000004320038020 0x400040581f8002)])])]
private def c15a_51 : Cert := .ds 0x2357bc36 [(54,.s 0 0x81400043c1002 0x1000004384300a60 0xc0000c0003800c0a46 [(62,.c 0 0x10001004100380480847 0x100c004204180020 0x10004008004180001067),(76,.s 0 0x140200fc1800 0x10000000004380280060 0x10002040100180540840 [(9,.ds 0x26167967418fe2dca725c4e [(56,.dc 0x99db1590a42584d)]),(56,.c 0 0x10000000100100380840 0x8004000bc0020 0x10000008040100841040)]),(22,.c 0 0x1004140380081047 0x401004004200680a20 0x40004180400867),(23,.ds 0x590ba [(0,.c 0 0x1004100380081841 0x100c004200980020 0x400008004180800a41)]),(0,.ds 0x7 [(33,.ds 0x10c34c2e [(20,.dc 0x8fdb56653728c5e138360ac06)])])]),(56,.s 0 0x400000140106a21005 0x400100004114008a64 0x104000052a28a41 [(76,.s 0 0x1001000023a8840 0x100000000041103c0020 0x10000100040152069040 [(23,.dc 0x590ba1784e),(9,.dc 0x590ca22c4e),(62,.ds 0 [(59,.dc 0x989f7590e622c5e)])]),(62,.s 0 0x104100010188840 0x41041a0007 0x4100000110009847 [(25,.c 0 0x4100110000847 0x104004002100024 0x100004152001043),(30,.dc 0x71d043dcd427c5a0ac1603806),(5,.dc 0x16439cd22382b)]),(20,.ds 0xa4 [(1,.ds 0xf [(11,.c 0 0x900000110108802 0x804004142920000 0x100044012829002),(9,.dc 0x771c64dce633cbf23c7e12c0e)]),(2,.c 0 0x100140100009a44 0x4102920024 0x100004052828a40)]),(18,.ds 0x2580e [(25,.ds 0x10633016 [(70,.dc 0x155398cf1945a)]),(17,.ds 0x8b [(5,.dc 0xb80f)])]),(19,.ds 0x2780e [(17,.ds 0x8b [(5,.dc 0xb80f)]),(23,.ds 0xba [(44,.dc 0x1661340f)])]),(1,.ds 0xf [(9,.c 0 0x104100016808002 0x4104100020200 0x100040150009202),(11,.c 0 0x400100000114208802 0x400004004146a20000 0x100044012829002)])]),(11,.ds 0x41c5f [(1,.ds 0x23d3f80e [(50,.ds 0x194 [(21,.dc 0x1ee3fce62c8af1945a),(25,.c 0 0x2004000110540802 0x4004082000000 0x2000000192541002)]),(60,.ds 0x1f178cf5 [(17,.c 0 0x30000001105c0802 0x10000440800a0000 0x2000040190541002)]),(30,.s 0 0x800000380588802 0x808004104b40000 0x80002c0ac9002 [(25,.dc 0xff33c96)])]),(30,.ds 0x8d8f5 [(62,.c 0 0x10000800000180588805 0x4001800004306100000 0x140000000002c2089005),(31,.ds 0x78cfe [(71,.dc 0x8f4f717806),(0,.dc 0x2357b4f717806)]),(0,.ds 0x8f63578d043dc9e17806 [(25,.dc 0x106)])]),(0,.ds 0x23d78cfe23806 [(50,.ds 0x650ce [(21,.dc 0x7a59f3fce62c8af1945a)])]),(31,.ds 0x8f4fe [(60,.dc 0x78c8e),(50,.ds 0x650ce [(21,.dc 0x1ee3fce62c8af1945a)])])]),(31,.ds 0xfe03806 [(71,.ds 0x23d [(9,.ds 0x4e [(1,.ds 0x5880f [(30,.dc 0x8e8661340e)])]),(5,.dc 0x95e3967d623d4ce2908e0ac0f)]),(60,.ds 0x1e3 [(17,.dc 0x1622380f)]),(50,.ds 0x6502f [(21,.dc 0x19539c2b),(25,.dc 0xce0ac0f)]),(5,.ds 0x2b [(26,.dc 0x1ed3509f),(17,.dc 0x7b5622902f)])]),(32,.ds 0x104 [(25,.ds 0x8d1f178d553d4ca290650ac0f [(9,.ds 0x2677993612c07 [(50,.dc 0x6513341cce29c6213406),(22,.dc 0x26679d624dd06330b203806),(61,.c 0 0x10000000140102001007 0x3000004042000000 0x10002000000140000207),(44,.c 0 0x100100141007 0x8004102100000 0x8000002040207)]),(0,.c 0 0x140042001041 0x3000004102540020 0xc02004000140540041),(44,.dc 0x23d8d562418cc29c620540e)]),(19,.ds 0x8e9e465157418b219c1403806 [(61,.c 0 0x10001004140100081047 0x10040040048a0224 0x10002000004144820043),(5,.ds 0x3482b [(17,.dc 0x8f562548b71882f)])]),(1,.ds 0xf [(30,.c 0 0xc02000000104f40002 0x401000004100308260 0x2000000040049242),(44,.ds 0x162 [(23,.dc 0x1e32f8a41fc2b),(5,.dc 0x8f4d42382b)]),(5,.c 0 0x402000040104f41002 0x400000004104328060 0x802004000000468042)]),(0,.ds 0x1e33508e0ac06 [(71,.dc 0x23a29067),(50,.ds 0x2577c595 [(9,.dc 0x22c4e)])]),(5,.ds 0x3502b [(17,.dc 0x98a3a8d1925548e19414)])]),(1,.ds 0xf [(30,.s 0 0x802000000206fc0002 0x405000004202288220 0x406000000040549202 [(6,.s 0 0x202a89042 0x10000040427c0020 0xc06000000240548042 [(26,.dc 0x3509f)])]),(5,.s 0 0x20001402107c1002 0x4206aa0060 0xc02004000016d60042 [(15,.c 0 0x400000040204a09042 0x402000104004740020 0x802004100200548042)]),(44,.ds 0x162 [(23,.dc 0x1e35910e2900e)])]),(5,.ds 0x2b [(26,.dc 0x155398d219406),(17,.dc 0x8f5ed651620bc06),(0,.ds 0x8f406 [(50,.dc 0x95df1654e6)])]),(0,.ds 0x1e323806 [(71,.dc 0x23d22c4e),(50,.dc 0x2577c5df654e622c4e)])]
private def c15a_52 : Cert := .ds 0 [(11,.ds 0x41c5f [(30,.s 0 0xc800080100b40800 0x10008800004104198007 0x10004000080040ac9007 [(25,.c 0 0x10008000080102040807 0x8100084002110000 0x10000100004140041007),(70,.dc 0x233569372e89e21c5f03806)]),(27,.s 0 0x10400000000108340807 0x4001800041063b8000 0x1000410004000a0c9007 [(23,.c 0 0x10008800000100188803 0x8880004108911000 0x10400004000008889007),(50,.ds 0x1fc7d9dc705952b86603c07 [(25,.dc 0x1f564907330a71945f03806)])]),(1,.ds 0x7f80e [(70,.dc 0x8d1c656955410ef39cca27865),(50,.ds 0x7e5c6650e72bc9e1945a [(25,.dc 0x1fc70597418e629896),(23,.dc 0x7f195410a41885f)]),(59,.dc 0x7e5c657d553bce62fca41945a)]),(59,.ds 0x1fc7709f [(21,.dc 0x7e5d971d9539806),(0,.dc 0x8d59757cef2909e17806)]),(0,.ds 0x7 [(20,.c 0 0x112908801 0x84084120120000 0x40040c0030009801),(63,.dc 0x1fc7dd9539cbf2bc9e17806)]),(63,.ds 0x7f09e [(21,.dc 0x155410ef39caf1945a)])]),(59,.ds 0x1fc7709f [(21,.c 0 0x100088001c0010009047 0x8900084008210000 0x10000104000078208047),(1,.ds 0x2448d1f9765c6650d40d80e [(43,.dc 0x8d4d3)]),(0,.ds 0x7 [(20,.c 0 0x1000804180010108241 0x4880004028920000 0x4000040078809241),(6,.s 0 0x10008041c0000881041 0x100008418407c0f0000 0x404800000078040041 [(15,.s 0 0x1000804100000008041 0x488008402c840000 0x40000c0068849041 [(70,.dc 0x237)])])]),(6,.ds 0x36 [(72,.dc 0x244765c6),(70,.dc 0x8c5c63d4e6)])]),(63,.ds 0x1fc27807 [(21,.c 0 0x10000000140110209007 0x110004108210020 0x10000194000078008007),(1,.ds 0xe [(50,.ds 0x1a165d04378ca27c961fc66 [(5,.ds 0x2b [(17,.dc 0x19223c65)])]),(32,.ds 0x104 [(25,.dc 0x7ddbd6856241cf53789613c2b),(5,.ds 0x7ddbd685623d4bf19c2b [(17,.dc 0x8f),(26,.dc 0xd2)])]),(5,.s 0 0x8000100016888002 0x801040600d0020 0xc080040070049002 [(17,.dc 0x7f162548ed394de2789623c62),(27,.dc 0x7f1c66e4df2fc9e)])]),(5,.ds 0x2b [(55,.dc 0x7ddbd5890439cce2fc06),(17,.dc 0x26765d62410de2582e05c06),(26,.dc 0x59956410d219c06),(32,.ds 0x104 [(25,.c 0 0x10000014100148040005 0x100004122010024 0x411014404a041001)])]),(32,.ds 0x104 [(25,.dc 0x7dda16556241cf53789613c06)])]),(1,.s 0 0x10000041c00089c1002 0x1404084184104230200 0x4040000001783c0202 [(25,.ds 0x6f595588e63302b [(72,.ds 0x555043bcca19437 [(62,.dc 0x7d4f7)]),(6,.ds 0x8c5f1719a737ca725c36 [(32,.ds 0 [(27,.dc 0x7050432865)])])]),(15,.s 0 0x400100040104909042 0x40400008410c300220 0x4104080068208242 [(44,.dc 0x588bf25c4d),(18,.dc 0x71d5e378961fc37)]),(5,.s 0 0x140000418012c3c0002 0x400100004154310060 0x41000400780c1042 [(17,.dc 0x1c1398df29c9f25c8b0d82f),(23,.c 0 0x1000004180110881042 0x1400004184008190020 0x400080000178100042)]),(6,.s 0 0x1000004100110380042 0x408008402cbf0000 0x40000c0178841042 [(70,.dc 0x23459d52410ed394ba27c62)])]),(0,.ds 0x7 [(20,.ds 0x911b6650ce238360ac06 [(55,.ds 0x5902f [(32,.ds 0x5895f410a4 [(23,.dc 0)])]),(32,.ds 0x104 [(50,.ds 0x1b1648be29067 [(15,.dc 0)]),(43,.dc 0x1b156956328a423c67)])]),(6,.ds 0x36 [(72,.ds 0x911043389f2382b [(21,.dc 0x3d4af)]),(70,.ds 0x2352382b [(29,.dc 0x234410ce27c06),(32,.dc 0x23456955410f53289f19406)]),(32,.s 0 0x40106a29041 0x18410c2d0020 0x8418006a0e8041 [(62,.ds 0x7dd62 [(19,.dc 0x1f54189c),(74,.dc 0)]),(74,.ds 0 [(52,.dc 0x1a7)])]),(5,.s 0 0x1c00022a9041 0x4000084038ad0020 0x408400007a868041 [(26,.dc 0x1f569d64558f73b4e534867),(74,.ds 0 [(52,.dc 0x1a7)])])]),(5,.s 0 0x5400004080002088021 0x140408400403ca70000 0x4000040078ac9021 [(44,.dc 0x945f559d043b4e5348ba2b067),(32,.ds 0x104 [(50,.dc 0x65467)])]),(32,.s 0 0x54000001c0102088001 0x140408000410ca71000 0x4004140068ac9001 [(9,.s 0 0x100001014014c841001 0x10000800841060b8000 0x1018006a0c8201 [(50,.dc 0x1954dc9e23c4b)])])]),(5,.ds 0x2b [(26,.ds 0x10635836 [(15,.dc 0x5895a5590435067)]),(55,.ds 0x1be41836 [(15,.dc 0x1f76f56257d042fca4)]),(17,.c 0 0x11400004180110100044 0x4000000040281e0020 0x100040000401380c1064),(32,.ds 0x106 [(50,.dc 0x410ca2909f19436),(15,.s 0 0x11400000180100308044 0x4400000004128340020 0x14000000040068049044 [(62,.dc 0x945f569cf73b467),(23,.ds 0xbf [(74,.dc 0x251)])]),(6,.ds 0x36 [(70,.dc 0x95a346855f410f53389f),(72,.dc 0x95a447c5c66d9043d4ce2bc9f)])]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.dc 0x2343389f)]),(72,.c 0 0x1000040000002388040 0x4000004038bd0020 0x404004007a849040)])]),(6,.ds 0x36 [(70,.s 0 0x4400000000132800040 0x4000001841080f0000 0x1c00788c1040 [(15,.dc 0x945a7569563b4ba1f867)]),(72,.ds 0x911043389f [(21,.dc 0x3d4af)]),(32,.ds 0x106 [(50,.dc 0x104328a427c65),(15,.ds 0x1f76856257d043d4bf2bca4 [(74,.ds 0 [(52,.dc 0x1a7)])])])]),(32,.ds 0x106 [(50,.dc 0x949a1410ca2fca427867),(15,.ds 0x1c7410a4 [(18,.c 0 0x14000001c0104009204 0x1540000000410c040004 0x14000080080068048200),(43,.c 0 0x40000c0100809204 0x400110004104300004 0x4190084040008200)])])]
private def c15a_53 : Cert := .ds 0x41c5f [(30,.ds 0xf5 [(62,.ds 0x1f678cff2c8871945a03c06 [(76,.c 0 0x8800000382588800 0xc800084100110000 0x40000802c2089000),(2,.c 0 0x8800000180588804 0x4008800084302110000 0x40000000802c2089004)]),(1,.ds 0x78cfe2180e [(70,.dc 0x8c5dc438bf278831945a),(71,.dc 0x8e5fe77c831945a)]),(0,.ds 0x23d8d5063f8f717806 [(60,.s 0 0x80002ec0801 0x1000084182190000 0x1c0b51001 [(15,.dc 0x3f8ba2dcac25c7e1885e)]),(15,.dc 0x8ea3457d0f410f5348b229065)]),(31,.ds 0xfe [(71,.dc 0x23d3dc9f2185e),(60,.dc 0x78c86)])]),(27,.ds 0x23d8d5bd654de2781503806 [(60,.s 0 0xaec0801 0x1000004182390002 0x4000040188951003 [(17,.dc 0xa423c0e),(15,.dc 0x1042907f)]),(62,.s 0 0x10008000000108500807 0x80800043861b8000 0x1000400000028a089007 [(50,.ds 0x7e59429807 [(32,.ds 0x7f1f6654a41980f [(25,.dc 0)])])]),(15,.ds 0x43d043fca42587f [(22,.ds 0x10c2d807 [(76,.dc 0x99d563f8df2c87e1945a)])]),(31,.ds 0x3fc96 [(22,.dc 0x8d1bb650cf2c8af27c6516814)])]),(1,.ds 0x8e6317f9ef785b93f80e [(50,.ds 0x194 [(21,.dc 0x7e5e93fce62c8af1945a),(25,.c 0 0x2004000110540802 0x8004004082010000 0xa000000192541002)]),(54,.c 0 0xc00000080224fc0002 0x401000004180310800 0x40000c03a00d1802),(59,.s 0 0x8800000080588802 0x8880084224b70000 0x40000c02a0ac9002 [(28,.c 0 0xc0200fc1002 0x800842842b0800 0xc04000000090540802)])]),(0,.ds 0x7 [(20,.ds 0x78d943fcce23806 [(71,.c 0 0x800000180109801 0x4000840084302120000 0x40000400802b2008801)]),(22,.s 0 0xc0282688801 0x401084084202221000 0x40000440b00a9001 [(32,.c 0 0x400000000102628801 0x401084084120280000 0x40040c00220a9001)]),(31,.ds 0xff [(18,.ds 0x8f6347919757cfe3bcd417806 [(25,.dc 0x2317f1e1)])])]),(31,.ds 0xff [(18,.s 0 0x80032041800 0x10000000084086038000 0x10c000840000b0048804 [(60,.dc 0x1e323c87)]),(22,.c 0 0x80082688804 0x10401084084002221000 0x40000040b00a9004)])]
private def c15a_54 : Cert := .ds 0xfe [(50,.ds 0x6503603806 [(21,.ds 0x654b219c2b [(28,.dc 0x3fce6)]),(25,.dc 0x1fc7bda1648e71944e0ac0f),(5,.ds 0x2b [(17,.dc 0x2380f)])]),(71,.ds 0x8e8ce2908e19c360ac06 [(43,.ds 0 [(20,.c 0 0x4000800080082108043 0x810004000121220 0x500040d0029043),(1,.ds 0x3300e [(17,.dc 0x8e5dc3fc9e2588f18837)])]),(1,.ds 0xe [(17,.c 0 0x8001000081c1002 0x8800004080020060 0x80000000b81e0242),(25,.dc 0x2397f8cc29c62)])]),(60,.ds 0x78c3603806 [(17,.dc 0x1622380f),(16,.dc 0x21807)]),(1,.ds 0xd80e [(70,.ds 0x235 [(29,.ds 0x77da13bc2f [(22,.dc 0x1d969d624dceb2c88f19c2b),(44,.c 0 0x1000208c1002 0x104082028060 0x4000000000a20e8042)]),(5,.ds 0x2b [(17,.dc 0x231590ff398de2d89623c37)])]),(72,.ds 0x244 [(21,.dc 0x3d4ef39cb22bc861942b),(25,.dc 0x2417bc2b),(5,.c 0 0x1000000000008dc1002 0x10000400040800b8060 0x400000f8568042)]),(5,.ds 0x2b [(17,.c 0 0x20001800085c1002 0x80001840800a0060 0xa0000000b8560042),(26,.dc 0x1fe685643bce734865),(55,.dc 0x1fe7b5b9)])]),(5,.ds 0x2b [(26,.dc 0x164348670d806),(55,.ds 0x6f836 [(15,.ds 0x1f76f5642c8af19c06 [(20,.dc 0x568a4)]),(0,.ds 0x7 [(20,.dc 0x2576e56457ccf29006),(22,.dc 0x1bb588e70bc06)])]),(17,.ds 0x9108e0d806 [(70,.dc 0x2578c562),(76,.dc 0x2617f9ef),(2,.dc 0x16422c2f)]),(0,.ds 0xd806 [(70,.ds 0x235 [(29,.ds 0x94a316d964338bf2c867 [(52,.dc 0x1a6)])]),(72,.ds 0x910ce [(21,.dc 0x257905ef6d8f5)])]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.ds 0x95a316d8ce2c867 [(15,.dc 0)])]),(72,.ds 0x910ce [(21,.dc 0xf53bce72c8af21865)])])]),(0,.ds 0xd806 [(70,.ds 0x235 [(29,.ds 0x2578c5df6dd643388e [(52,.ds 0x946347649f [(22,.dc 0)])])]),(72,.ds 0x910ce [(21,.dc 0x95e417bddf6d8f5)])]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.ds 0x2578c5df6dd643388e [(52,.ds 0x8d1a1 [(19,.dc 0x9f)])])]),(72,.ds 0x910ce [(21,.dc 0xf53bce72c8af21865)])])]
private def c15a_55 : Cert := .ds 0x2b [(26,.ds 0x418d60d807 [(15,.ds 0x16256955410ef3506503806 [(33,.dc 0x43807),(52,.dc 0x2577f1a157cd2)]),(1,.s 0 0x8000000314080042 0x40000842280c0020 0xc0000c0178041042 [(44,.dc 0x5910f)])]),(55,.ds 0x1be41836 [(15,.ds 0x7bdb9569554106503806 [(63,.ds 0x1fe2c807 [(74,.dc 0x7e5f76f566558af19c06)]),(74,.ds 0x252 [(23,.ds 0x2517a5bd57c62 [(20,.dc 0xa4)])])]),(1,.dc 0x1fe7b5b93980e),(0,.dc 0x6ed62398be0bc06)]),(17,.s 0 0x80041c03000a1040 0x40020040842085c0022 0x400e000000138560042 [(2,.dc 0x945f97a48b0bc16),(0,.ds 0x6 [(63,.dc 0x2518fdf941cde2789622c2e)])]),(1,.s 0 0x8020040c03027c0002 0x1018424a291020 0x6010100178541002 [(23,.s 0 0x1408004180300108042 0x408000004108911020 0x278809042 [(19,.ds 0x9e [(6,.c 0 0x1000004180300881042 0x1000004184078090020 0x402000000378000042)])]),(15,.s 0 0x8000100100708042 0x4084320340020 0x80040c0260049042 [(72,.dc 0x7d5ef5490c3dced37cb729c62),(27,.dc 0x192430df2dca7),(52,.dc 0x23a8d1f5)]),(54,.s 0 0x1c00004080320380002 0x400000104108750020 0x40001c02284c1002 [(6,.ds 0x36 [(43,.c 0 0xc0100401042 0x840003d0020 0xc060000001007c0042),(19,.c 0 0x4140300481042 0x4004004228090020 0x6040000128400042)])]),(6,.s 0 0x1000004180312600042 0x1008420a3d0020 0x100401585c1042 [(29,.dc 0x41cee2dc9c)])]),(0,.ds 0x7 [(20,.s 0 0x1000004180158100001 0x4322900060 0x400004027a801041 [(71,.s 0 0x4000040080112108041 0x10104108101020 0x50100078009041 [(33,.dc 0x2518f5b1430f7394ce29c62)]),(15,.ds 0x1f63d47e [(27,.dc 0x94a417d5972f87f),(74,.ds 0 [(52,.dc 0x1a7)])]),(74,.dc 0x257905f63d4be)]),(22,.ds 0x94a418c5b6650ce2c8670d806 [(21,.ds 0x654e6 [(42,.ds 0x911fc6855f5550f410ef2bc65 [(27,.dc 0xde)]),(32,.ds 0x104 [(43,.dc 0x41865)])]),(42,.ds 0x155398cc [(29,.dc 0x912347f1b1685043bcce27c65),(32,.dc 0x912347f1b16855f410ce27c65)]),(32,.ds 0x104 [(43,.dc 0x8ddf76c5a141cf533065),(50,.dc 0x1fc6c5a165cde2787f19437),(19,.c 0 0x1408010100148081001 0x1408000004100400060 0x4010100068480041)])]),(32,.ds 0x106 [(50,.c 0 0x1000010aac0001 0x4004100218060 0x40140000080c9041),(15,.ds 0x8ea34410670d806 [(72,.dc 0x911f73d4bf2bc62),(43,.dc 0x23d56955)]),(6,.ds 0x36 [(70,.c 0 0x40000018010a8c0001 0x4400000004120010060 0x40000001400680d1041),(72,.dc 0x91155410f63bcca2bc9f19406)])]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.dc 0x8d0ce27c06)]),(72,.dc 0x2427dd563d4bf19c06)])]),(32,.ds 0x106 [(50,.s 0 0x400c000000108f41000 0x8000004102198020 0x400400000aac9000 [(6,.ds 0x37 [(19,.c 0 0x4000100c81040 0x14004008090020 0x6010000108400040)])]),(15,.s 0 0x11c08000100100508004 0xc000084128b40020 0x11c040000c0068a49004 [(6,.ds 0x8d036 [(72,.ds 0x94a41 [(61,.dc 0x1ef)]),(74,.ds 0 [(52,.dc 0x1a7)])]),(74,.c 0 0x1c00000084100b08004 0x400010100168740020 0x1804010144048449004)]),(6,.ds 0x36 [(70,.c 0 0x4400000000122c00040 0x4000001841080d0020 0x40000001c006a0c1040),(72,.ds 0x256911f16d9043d4ce2bc9f [(22,.dc 0x33cb6)])])]),(6,.ds 0x36 [(70,.ds 0x235 [(29,.ds 0xee [(15,.dc 0x8d0ed)])]),(72,.ds 0x2417bdb6 [(74,.ds 0x256 [(15,.ds 0x95cf5 [(62,.dc 0)])])])])]
private def c15a_56 : Cert := .ds 0x2344109e [(25,.s 0 0x1018014a040005 0x2000004100510006 0x6010140048541003 [(50,.dc 0x1fc68592418df3309713836),(29,.c 0 0x8000140102001047 0xa010004002540000 0x6010000120540247),(63,.c 0 0x8000140102041007 0x801000404a410000 0x4010000148440207),(9,.c 0 0x1c0102041007 0x201008404a510000 0x2010000148540207),(6,.c 0 0x80102001047 0x201018404a550000 0x6010140148540047)]),(43,.ds 0x6855f554f52c8a427c650d80f [(62,.ds 0x252 [(30,.dc 0x7c5e4569072dca72701403806),(0,.dc 0x1e16e5b669d5a41cb727006)]),(9,.s 0 0xc0104889006 0x2050004144570004 0x20500800405c8202 [(0,.ds 0x1bd6d55c41cf534c9c13806 [(74,.ds 0 [(71,.dc 0x23d),(60,.dc 0x1e3)])]),(74,.c 0 0x801000080004c88204 0x30900041001f0004 0x20100c0140149200)]),(0,.s 0 0x4000000080100ea0041 0x20500840043d0000 0x2050040140961041 [(15,.c 0 0xc00000000104f08041 0x4401080084100340000 0x40000000c0040049041)]),(74,.ds 0 [(52,.c 0 0xc0000a99040 0x30100841047c0000 0xc02010000100558044)])]),(1,.ds 0xf [(30,.s 0 0x1408000000104dc0002 0x1409000004100018240 0x401d9242 [(21,.dc 0x905fe7b8ac)]),(52,.ds 0x1a1 [(63,.ds 0x1fc [(21,.c 0 0x8000000100418002 0x8010004120201000 0x14044000019002)]),(6,.c 0 0xc00000000104f18042 0x4010040041203c0000 0x40040400200d9042)]),(44,.s 0 0x20001001007c1002 0x80400040043b8040 0xe040000120448242 [(23,.c 0 0x100000999042 0x401080104100180200 0x400000000120018242)]),(6,.ds 0x36 [(72,.ds 0x2442bc9f2180e [(22,.dc 0x554ef2c865)]),(19,.c 0 0x1004040100c81042 0x100400402c0b0000 0xc06000000128400042)])]),(0,.ds 0x29007 [(22,.s 0 0x5408000100100488001 0x140c080004128220200 0x4000140068289201 [(50,.ds 0x7d597378ae1fc37 [(9,.dc 0x27c4e)]),(60,.s 0 0x4008010100148480001 0x8040004120228200 0x40501440480a9001 [(6,.s 0 0x40000401000004a8041 0x5000104100280000 0x4040040140229041 [(27,.dc 0x1e1410df),(29,.dc 0x78537410eb)])]),(6,.ds 0x36 [(44,.dc 0x945f55889f),(19,.dc 0x1f53d89f)])]),(6,.ds 0x27c36 [(72,.ds 0x2446d8f62bca723806 [(15,.dc 0x909f7558f52fcac29067)])])]),(6,.ds 0x36 [(72,.ds 0x244 [(21,.dc 0x1553d4ef2c8af21865),(19,.dc 0x2d89f)]),(19,.ds 0x9f [(22,.ds 0x98656785b62d814 [(50,.dc 0x7c595)])])])]
private def c15a_57 : Cert := .s 0 0x11c010040c0202a89004 0x9018424e7f0000 0x11c05014100078548204 [(34,c15a_46),(41,c15a_48),(57,c15a_49),(64,c15a_50),(51,c15a_51),(56,c15a_52),(11,c15a_53),(31,c15a_54),(5,c15a_55),(32,c15a_56),(6,.ds 0x36 [(70,.ds 0x23503806 [(29,.ds 0xee [(15,.dc 0x8d0ed),(0,.dc 0x2578c5df6dda6598ed25837)])]),(72,.ds 0x24403806 [(25,.dc 0x905ef),(21,.ds 0x438f52bc07 [(22,.ds 0x2425550c398ac19406 [(29,.dc 0x2444dceb2c8ab)])]),(33,.ds 0x10e [(0,.ds 0x909b65550c39865 [(23,.dc 0x95e417bddf6d4f539462)])])]),(1,.ds 0xe [(50,.ds 0x77da1654e6 [(62,.dc 0x64865)]),(71,.ds 0x23d [(29,.ds 0xee [(15,.dc 0x8e8ed29067)])]),(60,.ds 0x7bde1 [(54,.dc 0x1f77b5b55895f3bcbf2d8a4)])]),(0,.ds 0x7 [(20,.ds 0x8f5e3650ce23806 [(29,.dc 0x23a29067)]),(22,.ds 0x1e3650ce23806 [(21,.dc 0x654e6)])])]),(1,.ds 0xf [(30,.s 0 0x80206ec1002 0x1801000084242388000 0x1c05000004000049202 [(16,.c 0 0x88000802028c1002 0xc800084002210200 0x60000002402c0202)]),(44,.ds 0x162 [(23,.dc 0x8dde75910e2900e)]),(52,.ds 0x1a1 [(63,.ds 0x78da72180e [(71,.dc 0x8e867),(50,.ds 0x7f1dc685972c89f258831fc66 [(21,.dc 0x1fe77d944dce62ac871f865)])]),(59,.ds 0x8e6317bddc69d0e2780e [(21,.c 0 0x800004080010408002 0x804084220210000 0x800044010019002),(50,.dc 0x1df6859427086)])])]),(0,.ds 0x7 [(20,.ds 0x1e3650ce23806 [(71,.ds 0x8f562398cc22c4e [(29,.dc 0x8e9b659cce2908e19c4d)]),(72,.c 0 0x1004000000018900001 0x40004222128200 0x404004405a829001)]),(22,.s 0 0x4008844180202480000 0x40040842182a0201 0x400c84004005a201201 [(29,.c 0 0x1401000100002488001 0x1401010004020220200 0x40100440020a9001),(52,.c 0 0x80212688201 0x401014084202280000 0x4010044010009201),(15,.c 0 0x40001c0200209201 0x4001880084208600000 0x4004804000048408201)])])]
private def c15a_58 : Cert := .s 0 0x14000000200280e04 0x20101040085f000c 0x16010140248740388 [(6,.s 0 0x2000000040200ab8040 0x20101042487c0028 0x201010005857804c [(74,.ds 0 [(62,.c 0 0x4000010100248580008 0x42000b8060 0x1010005853804c),(57,.dc 0x7388b)])]),(23,.ds 0x2e87e1782b [(28,.ds 0xe5 [(7,.dc 0x93e077b90c398a617c15),(73,.ds 0x24a [(10,.c 0 0x104000990428 0x2000100200180200 0x200000401001002c)])]),(73,.ds 0x24a [(10,.c 0 0x10000898048c 0x104200198220 0x200000024800828c)])]),(15,.ds 0x1f82b [(21,.c 0 0x2002010100248600808 0x200044200208520 0x221004004840858c),(73,.ds 0x24a [(10,.c 0 0x201014004854040c 0x10000004200008024 0x12010100248548288)]),(74,.ds 0 [(57,.c 0 0x12010100248540c08 0x10200004200008300 0x221010404854808c)])]),(5,.ds 0x2b [(17,.s 0 0x80001402000a0500 0x40020000042085c0020 0x400a000000008560584 [(51,.c 0 0x20020001400105c0024 0x140000042000a0004 0x160000002105401a0),(28,.dc 0x7fdee398b62989622c5711c2e)]),(28,.ds 0x548e5 [(7,.dc 0x24a81162430e62b09615815),(73,.ds 0x24a [(10,.c 0 0x20101402007c0400 0x4200290020 0x2010100010540004)])]),(73,.ds 0x24a [(10,.c 0 0x20101402487c0400 0x4200290020 0x2010100048540084)])]),(28,.ds 0xe5 [(7,.c 0 0x2012010140200740800 0x14200004210230400 0x6210000010540c84),(42,.ds 0x152 [(11,.dc 0x92955430e72b09607816),(73,.ds 0x24a [(10,.c 0 0x20000400005c040c 0x42002b0004 0x2000000210740208)])]),(73,.ds 0x24a [(10,.c 0 0x20101000005c040c 0x100000042002b0004 0x12010100210740208)]),(74,.ds 0 [(57,.ds 0x94a04430ac2789613416 [(11,.dc 0x9c17c1e)])])]),(73,.ds 0x24a [(10,.c 0 0x20101400485c040c 0x100000042002b0004 0x12010100248740288)]),(74,.ds 0 [(57,.s 0 0x40020000002483c0408 0x100101042006b0800 0x1201010004854088c [(8,.dc 0x3d4b211416),(9,.dc 0x1a65984f)])])]
private def c15a_59 : Cert := .s 0 0x19800090100040124088 0x10000104200108860 0x14090000250028ac8 [(42,.s 0 0x1e01000000020810000a 0x1000000421000ca61 0x40018108acb [(10,.s 0 0x10000040208100428 0x10080004210028003 0x181082ab [(52,.dc 0x6982b)]),(17,.ds 0x8b [(14,.dc 0x25181d5243ce5290750f806),(5,.dc 0xb80f)])]),(23,.ds 0xf5378be13c06 [(52,.c 0 0x210808443 0x10004200104028 0x100000101082cb),(55,.s 0 0x10000100200908c40 0x8010400810008b 0x10000000218008acb [(5,.dc 0x811bd59d0c398a70f42b03806)]),(10,.dc 0x261964ba1480e),(51,.ds 0x92873 [(1,.dc 0x2599259e2e80e)]),(1,.dc 0x9664a904ba1cc0e)]),(27,.s 0 0x11000000000008100c8b 0x1000000420010c260 0x188100800002080082cb [(74,.ds 0x7d83d [(57,.c 0 0x101020000020000cc41 0x10080004208120008 0x2000000081082c9),(17,.c 0 0x1010000000200004ec1 0x10000004208120028 0x8040000000081002e9)]),(17,.ds 0x22c72 [(5,.dc 0x20123c3f)])]),(10,.ds 0x2619663d1484f [(0,.ds 0x2526e406 [(57,.c 0 0x4010200000210008401 0x10010104240120008 0x210100050108289)]),(1,.ds 0xf [(9,.c 0 0xa000000100000108402 0x90104200120208 0x9000405002840a),(64,.c 0 0xa010000000210008402 0x10080004200120028 0x501084aa),(57,.c 0 0xa00000010000010008a 0x200104200128400 0x20000405000848a)]),(57,.c 0 0x1e000080100000120088 0x200104200108600 0x280004050028488)]),(51,.ds 0x6 [(73,.ds 0x92a3d1cc4f [(1,.ds 0x2498e9f1678f51c80e [(17,.ds 0x8b [(5,.dc 0x929994388f)])])]),(57,.ds 0x94873 [(1,.dc 0xf522c7213c0e)]),(1,.ds 0x7c4f513c0e [(17,.ds 0x8b [(5,.dc 0x81137438a323c36)])])]),(57,.ds 0x6ec06 [(74,.c 0 0x101020000021000c841 0x10090104240120008 0x2101000501082c9),(1,.s 0 0x101000000021000c842 0x10090104240120008 0x101000501082ca [(75,.ds 0x25a [(11,.dc 0x965cf4dd0b3d4e52907f0f81e)])])]),(0,.dc 0x25994a418e5b91cc06),(1,.ds 0x8040f [(11,.dc 0x2598f45a)])]
private def c15a_60 : Cert := .s 0 0x19800000004204694028 0x2000280040240aa0041 0x2406200044010c10069 [(27,.s 0 0x19800200040204a84041 0x800042086b000a 0x406200040008c0004b [(5,.s 0 0x2002000000208e80020 0x42042b8043 0x6000040008408063 [(74,.dc 0x95def37cd22c88e1f8360ac06)]),(15,.ds 0x7e [(23,.dc 0x2fc0e)])]),(44,.s 0 0x1e000000100200088042 0x4080104004ab0009 0xc04000000210a0c04b [(22,.c 0 0x14000000100010488043 0x81042002a0028 0x1840008800401000c06b),(61,.ds 0x1ed [(14,.ds 0x2517bdce5890c398ac03c06 [(23,.dc 0x1672e80e)]),(5,.ds 0x6e4d723c2b [(0,.c 0 0x100014888041 0x81042002b0020 0x8000088004010018061)])]),(5,.ds 0x7d5b923c2b [(26,.dc 0x25193d67430e634806)])]),(15,.ds 0x8d1f76e533438f51f8360ac0e [(22,.s 0 0x1e000200000200208041 0x420060402a 0x20004004040804b [(70,.ds 0x9263467d3742cb20bc0e [(57,.dc 0x725a7)]),(62,.dc 0x1f53dc0e)]),(74,.ds 0x8d5f5739bf69d56430f707c06 [(23,.c 0 0x4400000000000800009 0x40000000420000c060 0x2000000240808049)]),(3,.s 0 0x9c00098044004800008 0x19400000000204208043 0x1000209800404000804b [(14,.c 0 0x2000000040200a08043 0x10004240204008 0x201000004000804b)])]),(74,.ds 0 [(52,.dc 0x1a620c2b)]),(1,.s 0 0x800020469000a 0x2000200044200a84060 0x200220804005081004a [(17,.s 0 0x9800000000200484042 0x80042000a0028 0x40600800001040006a [(42,.dc 0x9764a912317a5524dd0b39875)]),(62,.dc 0x25a7d5993dcb620c72),(52,.dc 0x96a3a8d4b6)])]
private def c15a_61 : Cert := .s 0 0x200000010020868080a 0x1400000421028c221 0x1400004005840838b [(52,.s 0 0x1400000000020068008b 0x820004420028c520 0x1040c20004001000878b [(75,.ds 0x1f769845 [(63,.ds 0x1f5 [(1,.dc 0x25a684b6)]),(1,.dc 0x25a684b6)])]),(51,.s 0 0x414000100210688a00 0x800420028402a 0x41400804005000838a [(0,.s 0 0x4000000140200680089 0x42402ac820 0x40000014401000cba9 [(64,.c 0 0x800020000021008c021 0x100000042004a0008 0x102000400504081a9),(75,.c 0 0x8000000000210288a21 0x1042006a0088 0x140050408ba9)]),(17,.s 0 0x410000100200480882 0x414208044000020000 0x4208040210084382 [(5,.c 0 0x1e000000100010480002 0x81042000a0020 0x80440104001a2),(3,.ds 0x1f [(57,.dc 0x2356790c27c1e)])]),(57,.s 0 0x1000810020060088a 0x10200004200288000 0x40020800001008c38a [(30,.ds 0x3d473 [(9,.dc 0x1373cc9c),(70,.dc 0x1373cc9c)])])]),(10,.s 0 0x10000140248600488 0x100100800042002a8003 0x1040400010005848828b [(5,.ds 0x2b [(55,.c 0 0x4000000140200288401 0x4218680022 0x80140018408083),(17,.dc 0x2615913742cb72782f03806)]),(57,.ds 0x252 [(75,.ds 0x25d81ce72704f [(1,.c 0 0x8010000000200288402 0x10000104248620088 0x10005848868a)])])]),(63,.s 0 0x4000000100248680089 0x800042102aca20 0x400014005800caa9 [(76,.dc 0x988b6),(75,.ds 0x25d [(42,.c 0 0x40210288a21 0x42086a008a 0x8000000000018408aab),(62,.s 0 0x8000100200488820 0x42480a0089 0xc0000000580080a9 [(1,.ds 0xe [(5,.dc 0x2b)])]),(1,.ds 0x5880e [(30,.dc 0x969373d4b612c2b)])]),(73,.dc 0x24a589524dcf3394b61340e),(1,.dc 0x589524dcf3394b61340e)]),(17,.s 0 0x1d000000104000480820 0x10000001002080a008b 0x400000004018404bab [(42,.ds 0x157 [(1,.c 0 0x201000004020840008a 0x100000042000a0820 0x18484baa),(27,.c 0 0x1010000040200084881 0x10000004208420028 0x4000000400084803a9)]),(57,.c 0 0x1010200100208080881 0x1000000420042000a 0x40020000001848438b)]),(74,.ds 0x256 [(57,.c 0 0x4000000100248680089 0x101008000421028c800 0x1410000100058008b89),(3,.ds 0x2518d9f66ecb22b85f [(72,.dc 0x948ac11c06)])]),(57,.ds 0x1cf [(9,.c 0 0x19000000000200088003 0x80104248400008 0x10005848820b),(64,.dc 0x926046ece52c89f0f806)])]
private def c15a_62 : Cert := .s 0 0x19804208040200a84400 0x20100901042042b0801 0x2014218140000800f81 [(2,c15a_58),(20,c15a_59),(18,.s 0 0x19810010100248044009 0x10080004214038c40 0x10100058048fc9 [(70,.ds 0x24a8d552 [(5,.ds 0xac0f [(17,.dc 0x24e5910f394520fc2e),(7,.ds 0x938e51483f [(15,.dc 0x23443c3d)])]),(1,.ds 0x8c5cf67962554f51680e [(52,.ds 0x2498d5a155ce51483f [(15,.dc 0x8d1c969d52438971f83d0d81f)])]),(7,.ds 0x24e73d573945a1483f [(15,.dc 0x8d1554dd0b3d43d)]),(74,.dc 0x1cf589573945a)]),(5,.ds 0x24e7fda1554f50b80f [(44,.ds 0x23d58847 [(76,.dc 0x9859e),(75,.ds 0x259 [(51,.dc 0x19e11407)])]),(74,.ds 0 [(52,.dc 0x1a63482b)])]),(42,.ds 0x155 [(9,.dc 0x25292a417fdb9685573940e),(73,.dc 0x2017fda16785a1480e),(1,.c 0 0x1800000021000cc42 0x1001800420c070008 0x80180400180481ca)]),(73,.ds 0x24e [(3,.ds 0x2499119e5910f3d4e53484f [(10,.c 0 0x2010000000210008402 0x1009010424c070008 0x1010005804860a),(63,.c 0 0x2008000100210008802 0x9000424c070008 0x801000005804c20a),(1,.ds 0xe [(52,.dc 0x1cf6850c21c4d)])]),(1,.ds 0xf [(11,.dc 0x23d16847)])]),(74,.dc 0x8fdcf16852),(1,.ds 0xf [(11,.dc 0x2598e5ff73db9678f51680e)])]),(6,c15a_60),(22,c15a_61),(30,.ds 0x3d4d213c2b [(74,.ds 0x7f [(70,.dc 0x94a347259943c9f1483e07806),(3,.ds 0x8f9f77b5993585a1481e [(57,.dc 0x8113735c9e21c7e12c4307c06)])]),(1,.ds 0x1fe7c40e [(23,.s 0 0x200000800020089008a 0x40000000420008ca20 0x200800404001c9aa [(10,.dc 0x9263781d3320c5213c2b),(75,.ds 0x81d3313c2b [(63,.dc 0x1fe20c3d)])]),(57,.s 0 0x941800800000401408a 0x418000004200208e00 0x2008004040018d8a [(19,.ds 0x9e21c56 [(3,.ds 0x1f [(11,.dc 0x5a)])])]),(3,.s 0 0x980000800020409400a 0x400000004200288e00 0x2008004040018d0a [(63,.dc 0x7f887)]),(15,.ds 0x7e [(51,.c 0 0x2000008000004200882 0x1400000420420c220 0x16008000240008382)])]),(15,.ds 0x7f [(73,.s 0 0x1810000000204a08c00 0x41a000004200204028 0x140a000000040008d88 [(9,.c 0 0x1008008000004800408 0x1800200004204008200 0x80a208004040008008),(51,.c 0 0x2c00000000004a00888 0x41000000420420c020 0x812000000240808188)]),(3,.c 0 0x19814000000204a04009 0x410000004200208f00 0x6000004040808c09)]),(3,.s 0 0x8008000200a84c08 0x2014000004204290201 0x201e008000040800309 [(57,.ds 0x26691a367e599 [(75,.dc 0x25f8193712c06)])])]),(27,.ds 0x24e554de1fc4f [(5,.ds 0x20427c2f [(74,.ds 0x8f852 [(70,.dc 0x8d8ba)]),(10,.c 0 0x10000040208a80483 0x10080004204238020 0xc060000000080880a3),(1,.s 0 0x40208a80182 0xa0000042042b8020 0x8c0a0800000080081a2 [(72,.dc 0x929f5)])]),(10,.s 0 0x810000040208a0008b 0x102800042042b8400 0x40420000000808868b [(61,.dc 0x1ef738df2787e1483d07c0f)]),(74,.ds 0 [(70,.dc 0x8d5cf55c9f1683e07806),(3,.dc 0x23f811cf55c9f1684d07806)]),(1,.ds 0x2017bc0f [(9,.c 0 0x200200004020888000a 0x82000042040b8000 0xa20000000800820a),(11,.ds 0x966397fc5a [(3,.ds 0x1f [(15,.ds 0x929f57b9cf6e4470780e [(23,.dc 0x2e85f)])])]),(3,.ds 0x1f [(15,.c 0 0x2010000040208a0000a 0x1820000420420c100 0xe20000000800810a)])]),(3,.ds 0x1e [(57,.ds 0x2357b5c9 [(73,.dc 0x92a418c6017b9cf21c751684d)]),(73,.dc 0x24a91e3e811522e89f1d44d)])]),(5,.ds 0x3482b [(55,.ds 0x7f9f76f562548e62bc7e1180e [(23,.dc 0x59cba)]),(17,.s 0 0x1b810000000200020001 0x100001442000800a0 0x24020001400100a0181 [(62,.s 0 0x10000001002000a0180 0x8008004200080422 0xc008000010020582 [(0,.dc 0x96a52905f9665662788f11c06)]),(10,.c 0 0x10000140000080483 0x10000104200020020 0xc020000002100a0083),(1,.c 0 0x2010008140200080082 0x18000004200020020 0xa0080000100a0182)]),(15,.ds 0x7e [(23,.s 0 0x13010000100000808003 0x10100101042000000a0 0x10402010000200008183 [(75,.c 0 0x10000100200800481 0x1a000004200008122 0x800a000100000008183),(10,.dc 0x92452)]),(51,.ds 0x8d9ee66555 [(1,.dc 0x97e4a8fe37811f15895235c0e)]),(74,.dc 0x8d6047dda6599571fc570f806),(1,.dc 0x7f9f15540e)]),(74,.c 0 0x810000140204a80081 0x4018000004200210520 0x440e000140010080581),(1,.ds 0x7f9f15540e [(23,.c 0 0x2018008100000800402 0x100101042000900a0 0xa018000210080582),(28,.dc 0x92635805f57b5a155ce511c3f)]),(28,.c 0 0x19800010100204280081 0x8008044200a90420 0x40a018140010800581)]),(15,.ds 0x7e [(23,.s 0 0x2010000100200808801 0x11400098004200004008 0x1010018104000008b89 [(75,.ds 0x7fd331480f [(52,.dc 0x25c7e53742c0e),(61,.ds 0x1ef [(51,.ds 0x976047b9990fc07 [(9,.dc 0x4f)])])]),(10,.c 0 0x10010100200800489 0x12080004200008002 0x40201010000000828b),(1,.c 0 0x201a000100200008802 0x10000004200800088 0x40a00000000080c38a)]),(51,.s 0 0x2010000144200208800 0x1001000000020020038b 0x18c0000000400000c88b [(26,.c 0 0x2014200140200008801 0x1200000420400000a 0x620004000000838b),(61,.ds 0x98a5a949ef5915542cab1d83d [(0,.dc 0x1ed559371fc7717c3e07806)]),(74,.c 0 0x10000100200204889 0x410200004200208300 0x804200144000008089)]),(74,.c 0 0x1010010100200204c89 0x814280044204208000 0xc04210140000008389),(1,.s 0 0x201a00014020020000a 0x141008000420420cc00 0x100a000004000008f8a [(75,.ds 0x7ddcf55d331f85a [(52,.dc 0x25a7fdf57a47f11c3e),(3,.dc 0x7d5554dc7f12c43)]),(52,.c 0 0x40a00000000400c502 0x400010004204200208 0x80a01004400000818a)]),(3,.ds 0x1f [(11,.c 0 0x2004000000200200809 0x8200044204008000 0xe200040000208109),(73,.dc 0x92635805fe7c5ef)])]),(1,.s 0 0x1004208140200a80c00 0xa0000042142b0102 0x8c0e288040010804502 [(9,.ds 0x6ece51341f [(71,.dc 0x93e397f9a759c520780e),(75,.c 0 0x8000000040200880402 0x8002010104000030008 0x201010021008020a)]),(7,.ds 0x3e [(62,.dc 0x1f169857),(10,.c 0 0x12000040210a00402 0x10090104204230080 0x8c02010100010000082)]),(3,.ds 0x1e [(10,.dc 0x7ddee73dbb548bf15c0e),(57,.c 0 0x900000000020428400a 0x20100901042002b0800 0x241201010001000090a)])]),(74,.ds 0 [(70,.dc 0x8d4e5168520f81f),(3,.ds 0x3941f [(11,.dc 0x23f7b5cf6645a07806)]),(28,.ds 0xe5 [(7,.dc 0x8f5f51483e)])]),(28,.ds 0xe5 [(7,.c 0 0x1010010100200204c81 0x18288044204a30000 0xc0e218140010800081),(3,.ds 0x1e [(10,.c 0 0x1a010010100200280009 0x280044204ab0400 0x10210140010800609),(57,.dc 0x8d5ee72599)])]),(3,.ds 0x1e [(10,.c 0 0x1a010010100200280009 0x280044204ab0400 0x10210140000800609),(57,.dc 0x8d5ee72599)])]
private def c15a_63 : Cert := .ds 0x14e07c0e [(63,.s 0 0x50000000088c481c 0x9000004110090026 0xc00002011884009a [(0,.ds 0x7f1ce69d67410e625c2707c06 [(60,.dc 0x7e5f7699665290739cbf2581e),(19,.ds 0x9f [(3,.c 0 0x10120008080809 0x4200004010890000 0x8004210100018804009)])]),(57,.s 0 0x1e00000000010800001e 0x101041000d0804 0x101200080c089a [(14,.dc 0x2497f14a394961d43f),(28,.ds 0xe6 [(3,.dc 0x5914f3949c25816)])]),(52,.s 0 0x1c00c000000100840018 0x80000241000900a2 0x40000200108c409e [(60,.dc 0x251929f97d5e469d062e80e)]),(44,.ds 0x162 [(14,.dc 0x24a7e5f7538bf25c750f80e)])]),(57,.ds 0x912045914a37c9f25c750540f [(10,.ds 0x41cde27857 [(52,.c 0 0x1c40000000010004040f 0x8400010024000090084 0x100000100201100c008b),(3,.c 0 0x140000001200080c000f 0x200104010090400 0x1840020000001804040f)]),(52,.ds 0x104 [(1,.s 0 0x840000000010004401a 0x400200004110010040 0x2000200100400da [(19,.dc 0x9763552906270861cc23)]),(3,.dc 0x9c)]),(3,.c 0 0x1f0000001000080c000b 0x1010000124000090840 0x41000002001804484f),(32,.c 0 0x14100001001080c0807 0x4102000041000140d0 0x2000200080d00c7)]),(0,.s 0 0x9001000000110804c41 0x8001010104008050038 0x101201188400d9 [(19,.ds 0x9c [(75,.ds 0x259 [(64,.dc 0x818ba),(62,.ds 0x1f6 [(6,.dc 0x37)])]),(74,.s 0 0x4004000120008880009 0x104110090c60 0x404000000118804c49 [(4,.dc 0x1f5418df2fc5e0d827),(60,.ds 0x1e4 [(44,.dc 0x166)])])]),(74,.ds 0x234 [(64,.dc 0x20479d0439c3e0bc1e),(62,.ds 0x1f6 [(6,.c 0 0x5000010120108000009 0x1001000004100014070 0x10100018010049)])])]),(27,.ds 0xdf2fc97 [(64,.c 0 0x1000000010884041a 0x11000004100094024 0x10000200080c409e),(32,.s 0 0x94010000000080c4c16 0x9405000004100810024 0x40000201088c0092 [(6,.c 0 0x4000000020100090046 0x20040000040088c4034 0x2004000000108850042)])]),(18,.s 0 0x1010010100100040c18 0x10100000241000100e2 0x4000101200100440de [(60,.ds 0x81de469d67535063983d07c0e [(6,.dc 0x1a6588e70780f)])]),(23,.ds 0x2442e875 [(11,.dc 0x78d4a41ce72fc8608c1e),(32,.c 0 0x1010000100100810442 0x10110101240000840b0 0x4000100201000900c6)]),(32,.ds 0x99a5c91234805f15350627c3d [(74,.dc 0x94a3178c9c2187317823)])]
private def c15a_64 : Cert := .s 0 0x1001204040080084cc5 0x11114104000090034 0xc163101400900000d1 [(41,c15a_63),(43,.ds 0x568ba [(14,.s 0 0x801000c400b 0x3000840800900c0 0x63000001900400cb [(23,.c 0 0x20000000800808800c3 0x10010084100090008 0x100100001900040cb),(42,.dc 0x94a4a7055721c73),(74,.dc 0x2527055a21c73)]),(11,.s 0 0x2000300080080080880 0x8410005000f 0x63000001900c008f [(23,.s 0 0x2000000080000880889 0x1000084180090012 0x840000000018081008f [(76,.dc 0x1ed71d5a410e52e89f2185f),(28,.ds 0xe5 [(75,.dc 0x9715a3f8ba2785e0fc1f)])]),(42,.c 0 0x120000000801100c0803 0x10000c4000090098 0x1840000004011005008f),(74,.c 0 0x40000801000c0809 0x1200084080090090 0xc0420000019005008d),(4,.c 0 0x120000000801100c0807 0x200084080090090 0x18000200000190050087)]),(1,.s 0 0xa4010000c00008c0002 0x84012000040800100f0 0x8062000800900d00c2 [(3,.ds 0x1e [(19,.ds 0x8d49c [(75,.ds 0x96957 [(23,.dc 0x25956883)])])]),(32,.ds 0x78d04 [(75,.ds 0x96957 [(23,.dc 0x25d81de956907270860f836)])])]),(3,.c 0 0x1e001200040080080045 0x10000840008d000c 0xc062000c0090840049),(18,.c 0 0x1e000000080100040001 0x12000c40800100f0 0xc002000401900500c5),(32,.c 0 0x1e0002000c00008800c1 0x15000084100090030 0xc142000401008100c5)]),(63,.s 0 0x200c000140108840018 0x100080000041800900a3 0x188040040000888c409f [(11,.ds 0x5a [(42,.s 0 0x9000000110080804 0x10000040080d000f 0x800004011804008b [(4,.c 0 0x1e0000000000180c0007 0x4100090810 0x40118050887),(56,.ds 0x99e4a [(75,.ds 0x25c [(19,.dc 0x9f)])])]),(74,.ds 0x1cf [(60,.ds 0x1e739406 [(31,.dc 0x7e5e4)]),(28,.ds 0xe5 [(50,.s 0 0x304000080080880 0x4004004000850018 0x43000000908c0098 [(0,.dc 0x6)])])]),(28,.ds 0xe6 [(3,.c 0 0x1a00100400000084000f 0x8001104004080090804 0x108041000000900c080b)])]),(74,.ds 0x1a7648e5 [(57,.dc 0x73da6),(60,.ds 0x7e5e459d0637c9c07c06 [(31,.dc 0x1f53f8ba25c3e)])]),(52,.ds 0 [(60,.dc 0x1f569d06394ba03806),(57,.c 0 0x1800800400010000408f 0x80100041000d0010 0x100000100c009f),(28,.ds 0xe6 [(3,.s 0 0x1a00000404000084000f 0x8000114004080090004 0x108041100000900c000b [(14,.dc 0x925fc7c475)])])]),(28,.ds 0xe6 [(3,.ds 0x1f [(31,.c 0 0x1a001004100080080007 0x800500400400085000c 0x108040000000908c400b),(19,.c 0 0x1a004004140000880009 0x8004104000090002 0xc00004001080400f)])])]),(23,.ds 0xbe [(1,.s 0 0x100000010000888048a 0x1011000104180094870 0x84100040001880108ca [(28,.ds 0x650e5 [(75,.ds 0x2597b5c669cfe20c3609c1f [(11,.dc 0x1c73fc8608c1e)]),(73,.dc 0x24a805ed21857)]),(73,.ds 0x24a [(10,.c 0 0x2001004000180880402 0x10041040080900a8 0x40200010018800048a)])]),(3,.ds 0x3781e [(6,.c 0 0x100101410000888000d 0x1f001004004080090044 0x1e400010100098004049),(31,.dc 0x24478da6598ff2e8871cc5f)]),(27,.s 0 0x1b400004000008800405 0x9411004004180014874 0x120100000001880108c1 [(19,.dc 0x25d8d49c)]),(32,.ds 0x106 [(7,.ds 0x8d03d [(61,.dc 0x9120678da62e8871cc5e0fc23)])]),(31,.c 0 0x1000014100000880485 0x1011004004080094874 0x4120101000900108c1)]),(27,.ds 0x37c0f [(64,.s 0 0x1601000000010804000b 0x112000441800140b0 0x880020404008805008f [(10,.ds 0x99852 [(73,.dc 0x8e5ee785c927c8315c3d),(19,.ds 0x9e [(3,.dc 0x972017b5e46509f20c14)])]),(19,.ds 0x9e [(3,.dc 0x96a017b59427014)])]),(3,.ds 0x25c1f [(56,.ds 0x71807 [(42,.c 0 0x130000000400080c000f 0x1000000004000090c44 0x18400000000008044c4b)])]),(18,.s 0 0x1b400004000008040c05 0x9401004004180014076 0x128000000401880500c3 [(74,.dc 0x909cf655041c83f)]),(32,.ds 0x4109f [(60,.dc 0x25793df17a5554189c0f40e),(50,.c 0 0x2004204000008080c01 0x4004100090072 0x20042000001080100c3)])]),(3,.ds 0x1f [(56,.ds 0x1c603807 [(42,.s 0 0x130000000400000c000f 0x1000000004010090c40 0x18400000000010044c4f [(74,.dc 0x81da614814)]),(18,.c 0 0x1f00000410000004000b 0x1000004104000010c40 0x400000000010044c4f)]),(1,.s 0 0x98020041000000c400a 0x1200144080090040 0x40620004009005004a [(11,.dc 0x25992a398c5ed7859420c5a),(10,.dc 0x9723d8d1ed791625489f20c57)]),(18,.ds 0x97 [(64,.dc 0x99a5c94a0173d573fc961d41e)])]),(18,.s 0 0x6010010100100040c01 0x102000441800100f0 0x20002141400800548c5 [(56,.s 0 0xd400104000000004c46 0x19400004004110050025 0x140001000401100400c3 [(44,.dc 0x99a51929c1588e51dc570f806)]),(1,.c 0 0x1000004100110044c02 0x12041440800100f0 0x8c002000401900500c2),(28,.ds 0xe5 [(50,.dc 0x80594)])]),(1,.s 0 0xb4002041400000108c0 0x9401004004180004432 0x8062000401900104c2 [(19,.dc 0x73d57418fe27c0e)]),(32,.ds 0x104 [(60,.dc 0x25293e067c5e9555061783d),(50,.c 0 0x6004204000000080401 0x10004004100090870 0x20142000001000108c1),(19,.ds 0x9e [(6,.c 0 0x1f000000100100080041 0x1004200144000094030 0xc04200040100010045)])])]
private def c15a_65 : Cert := .s 0 0x4014000120110c40400 0x11200144084088001 0x8c042840401908c8405 [(76,.s 0 0x10300040180888400 0x10010104108400088 0x6310100098488088 [(18,.ds 0x97 [(41,.dc 0x14d3983d),(7,.dc 0x99e01705a1588e71583d)]),(41,.ds 0x14e [(57,.dc 0x73da65994a3789f1fc570f81e)])]),(73,.s 0 0x10010140108c00488 0x13100024104008002 0xc0219412000840808e [(18,.ds 0x8d0ff2583d [(28,.ds 0x235805be68596590e50fc16 [(57,.c 0 0x40000410000004000e 0x400280004014000404 0x20002001004048a)])]),(31,.c 0 0x80000410000cc0008e 0x1084104080088400 0x40600000009808848e),(28,.c 0 0x4060000c8048e 0x2010094104004080004 0x241601012001040008a),(19,.dc 0x7b89f)]),(1,.s 0 0x8c1200400010c44000a 0x411280004180088400 0x22000600884c848a [(62,.s 0 0x4020180088402 0x109010410c400088 0x401010009848848a [(75,.dc 0x1c653852)]),(23,.s 0 0x8401104020080888402 0x8401084104008000088 0x210012009808808a [(32,.c 0 0x10000000100888402 0x12110104108000000 0x2114120008088082)]),(44,.ds 0x59106 [(70,.s 0 0x400100020180088402 0x400000104100400088 0x10012009048808a [(18,.ds 0x97 [(7,.dc 0x1c15894d41ce71583d)])]),(28,.c 0 0x8000000020080080482 0x8002080104004440008 0x20001200904c008a)]),(28,.ds 0xe6 [(3,.dc 0x9720165157528e534cb2)])]),(27,.ds 0x37c3f [(42,.ds 0x96a346ed04378570f41e05806 [(22,.dc 0x259)]),(31,.ds 0x7c4fe2fc9e1f81f [(18,.c 0 0xc00000400000804040d 0x8001084004084008004 0x800000000088048089)]),(3,.dc 0x1f7738bf278971f81f),(15,.ds 0x1042fc7e [(18,.c 0 0x410000000100008405 0xc41008000410c040000 0xc000004020008048085)])]),(7,.ds 0x3f [(15,.s 0 0x8405204040004c08404 0x8411094004184000005 0x814210060180008481 [(18,.c 0 0xc400000100100040005 0x401280004184008404 0x800204160080048481),(44,.dc 0x7dde3588fe34cbf15c06)])]),(3,.s 0 0x8400204040080888405 0x8c0308402400440000c 0x806200020090488009 [(18,.c 0 0xc40000412000004000d 0x8401284044084008404 0x800200140090048409),(44,.s 0 0x8c0000012000040000d 0x8401280004084088404 0x6200100090088409 [(23,.dc 0x9663571d6453cba14816)]),(74,.dc 0x8f6077a5a7)])]
private def c15a_66 : Cert := .ds 0x989fc771a6599043d82b [(31,.ds 0x15c490ff2989615c23 [(23,.dc 0x26181daf568ba17c52),(11,.dc 0x99ccc2ac8b)]),(57,.ds 0x8110b2989615c23 [(36,.dc 0x26749107330ab22c52),(35,.c 0 0x1001000008030a200480 0x10010100340720810 0x10000030100808500880),(11,.dc 0x2675714a41ccc2ac8b)]),(35,.s 0 0x8820080d02900c20 0x10008800000708320010 0x100000200008480008a0 [(44,.c 0 0x8800100102f20400 0x89000003001000b0 0x120000a02a20480),(22,.ds 0xb2 [(10,.c 0 0x1001000034a400480 0x10800000700220020 0x830000c484000a0),(43,.dc 0x9860769cb7),(25,.c 0 0x18010000148400880 0x18000000702000030 0x30000a4a000090)])]),(18,.s 0 0x8800081702040c00 0x1000891018104a000010 0x110160748040090 [(5,.ds 0x2626982b [(17,.dc 0x261811ae5692742d0422c2e),(10,.c 0 0x1010034a040400 0x10000020001300000020 0x301610480400a0)]),(17,.c 0 0x8820180500040c00 0x10008800001708020010 0x10000020161008040880)]),(36,.ds 0x49027 [(11,.c 0 0x2900020502d00800 0x10000800001700320010 0x10002100061040400880),(32,.s 0 0x10000000001102b20000 0x2110020100700030 0x2110061042c20080 [(10,.dc 0x49106330ae28c56)]),(10,.ds 0x57 [(33,.c 0 0x2800001002d00420 0x10001240220080 0x68300400405000a0)])]),(11,.c 0 0x10008800020508500880 0x8800080742b20010 0x100040200c020aa00080),(4,.dc 0x26756914328ba2aca422c23),(10,.ds 0x57 [(33,.c 0 0x1280010000ad00420 0x10010100240220080 0x68300400485000a0)])]
private def c15a_67 : Cert := .s 0 0x40a000100106d40000 0x4609100020380104032 0x4a02100120280440086 [(21,.s 0 0x400a900120100400002 0x9801000b00204030 0x48031000208004040b6 [(31,.s 0 0x20100080600002 0x101001000000204031 0x900021000080000087 [(10,.ds 0x94a237bde160d642dcae1480f [(0,.dc 0x25778ddf6a406)])]),(0,.c 0 0x4000000100300200481 0x803100020300604030 0x802120120800400081),(68,.ds 0x22377d4d438b22b026 [(14,.dc 0x257885d971dae53d1e43073),(2,.c 0 0x4000100020300600480 0x20100300200030 0x120120800400084),(10,.c 0 0x4000000100300200402 0x9001000203006000a0 0x4800120020800400482)]),(10,.ds 0x252785d96bd66534520500f [(5,.c 0 0x4000000100b00200402 0x2101020300600020 0x4802100020800400486)])]),(68,.s 0 0x100000100106c20004 0x4001000000904044436 0x4900000020802860492 [(56,.ds 0x88ddc71815 [(23,.c 0 0x20100800800402 0x100800100100004020 0x100820000900000086),(26,.dc 0x77c0e),(14,.c 0 0x800000102044002 0x100800100002020080 0x4020100900040082)]),(33,.ds 0x22377d0c35815 [(14,.c 0 0x4000800000202c40002 0x100800100002020080 0x4000000100a00044082),(1,.ds 0 [(59,.c 0 0x800000100804c40402 0x100800100200020000 0x100800000800040482)])]),(31,.ds 0x1643f8d22e815 [(59,.dc 0x8ea217d5ad22c770f8230580e)]),(59,.ds 0x770d3 [(2,.dc 0x22777967478ba2588b15823)])]),(59,.s 0 0xa900100000d00400 0x408801000284124004 0xc02100120084404084 [(18,.ds 0x162258560980e [(56,.ds 0x77dc16b987590d31c85205407 [(70,.dc 0x8d5dc71da960d670fc06),(63,.dc 0x771c76a58359cd205806)]),(0,.c 0 0x400000100004044401 0x600020000284020010 0xa00020120080040081)]),(35,.ds 0x23f5891e2c8560980e [(23,.ds 0x71d671482705806 [(70,.dc 0x234765ad4743e),(14,.dc 0x8bdf9765ad609644750f1cc3e)]),(56,.ds 0x705ae59cd31c85205407 [(70,.dc 0x234765c76b51d0f806),(48,.dc 0x1ff77d6434857)]),(0,.dc 0x8c5ad5991d2dc721483e08c06)]),(4,.ds 0x60823 [(0,.c 0 0x8800000084d20001 0x208820100000100010 0x20120080020081),(1,.c 0 0x800020100084d00002 0x1120000120090 0x404021020080000082)]),(1,.ds 0xd215c0f [(70,.dc 0x8d5df5914e3f8b20f80e),(14,.dc 0x7fdef77d64538fe2c8750f80e)]),(0,.ds 0x8cdef71d673f8d32dc8e1cc06 [(33,.dc 0x8d5ed598d72fc8b1c83e)])]),(35,.ds 0x1c647c57 [(33,.ds 0x42c8b [(14,.c 0 0x4000000100000500083 0x208000100202920000 0x8000000802824083),(69,.dc 0x8ea2b7fd64478cf2c88f0b806),(0,.c 0 0x4000200100002100421 0x800000100204d20080 0x800220000804c000a1),(5,.ds 0x959624790f33cbf2c88f1580e [(26,.dc 0x7e5af59d0c)])]),(17,.ds 0x71d62478b723806 [(10,.dc 0x8e5e1705ad6191d2c8a30f814),(48,.c 0 0x4608100100100500012 0x409001000900124020 0x4a011000008000040b6)]),(0,.ds 0xcf2c806 [(56,.c 0 0x400000100104104481 0x408000000106900020 0x8020100802800081),(69,.dc 0x8a5ff73d62478d4338bf)]),(69,.ds 0x229 [(57,.dc 0x1ff739865891d350cf2c83e),(48,.ds 0x182 [(26,.dc 0x7fdc16b5865891d3503e)])]),(48,.ds 0x182 [(26,.dc 0x2567f9c759d1d350560fc0e)])]),(48,.ds 0x182 [(26,.ds 0xd4 [(10,.dc 0x2568a5ed73d83588560fc0e),(63,.dc 0x95a2e7198359cfe3489709c0e)]),(17,.s 0 0x440a100100100500400 0x409001000100164030 0x8031001000004440b4 [(57,.dc 0x95a2e7bd672dc720980e),(31,.ds 0x2567f9623f8b21580e [(61,.dc 0x8b9ed78d8723c730fc2b08c14)]),(1,.c 0 0x408000100100540402 0x4090010001001240b0 0x4021000000060482)]),(10,.ds 0x57 [(56,.dc 0x22971897)])]),(0,.ds 0x6 [(61,.ds 0x949ed591072f88e1483e [(26,.dc 0x598d4)]),(22,.s 0 0x4000000100300400081 0x9000000382024430 0x40c000100082020481 [(57,.dc 0x8ac75)]),(10,.ds 0x35052 [(17,.ds 0x94a295348f [(57,.dc 0x22b)])]),(17,.ds 0x9488f [(69,.ds 0x229 [(57,.dc 0x22f5350b22c72)])])]),(17,.ds 0x8b1c852 [(60,.dc 0x95a297fde45894d41ca615c0e),(5,.s 0 0x400100100380420084 0x4408000000100100426 0x480a100020280020482 [(18,.c 0 0x4408000100100040402 0x408100020380020020 0x4800100020280060486)])]),(10,.dc 0x35052)]
private def c15a_68 : Cert := .ds 0x195410a625823 [(63,.ds 0x1fc53c15 [(26,.c 0 0x1102014c000881 0x4200002000304040012 0x4000032000848040083),(52,.s 0 0x8011020902040001 0x4208002000100404012 0x4200016000800440087 [(33,.dc 0x42ccc2ac72),(21,.dc 0x949a76298753cb22ac750fc0e)]),(69,.ds 0x8acf6 [(0,.dc 0x5351e42cf737cce2dc9723806),(35,.dc 0x18247d0b1d43e)]),(0,.ds 0x257534df338b72b89723806 [(33,.c 0 0x400800200004a440001 0x8000000a02224800 0x848044881),(35,.dc 0x9498a47cf5378b22ac8b1dc5f)]),(35,.ds 0x11e [(27,.ds 0x64d83474b21d43e09c16 [(74,.dc 0x65d8742cab22c3f08c15)]),(22,.ds 0xb2 [(14,.dc 0x18a3d473)])])]),(64,.ds 0x20453c15 [(26,.ds 0x88d8f60d4d4790c3dcd215c27 [(43,.c 0 0x100200080104000001 0x4002002000944040012 0x4102200000800040083),(0,.c 0 0x400000200014c040401 0x200000304000090 0x2200020848040081),(27,.dc 0x89def62cdf15826)]),(0,.ds 0x5351f43007 [(43,.c 0 0x4010000080902020001 0x12002000140544010 0x2002000842560081)]),(68,.s 0 0x100000a0b02044410 0x4110002000340420002 0x4000006000800444496 [(27,.ds 0xdf [(49,.dc 0x18a5351f378cf2c85709c16)])]),(35,.dc 0x9499763d5a4750c3288b1d43f)]),(68,.ds 0x223 [(52,.s 0 0x220081106200400 0x4000002000104644012 0x4000226021000440082 [(33,.c 0 0x4000002000a02640402 0x220001206204000 0x220001800040486),(2,.c 0 0x4000000081102240404 0x12021000400094 0x30020900640080),(35,.c 0 0x4000006080006400482 0x100014000104200010 0x100012000900404082)]),(49,.s 0 0x1000002000904444c04 0x110000000030e220014 0x10000002080a044c80 [(43,.dc 0x15c41cd33305f09815),(36,.dc 0x24649106)]),(36,.ds 0x49827 [(18,.dc 0x3389722c0f)]),(4,.dc 0x95e216b94a478f537cb22ac8b),(35,.ds 0x11e [(27,.dc 0x24247d0c35cac22c15),(22,.dc 0x95e425711f43106330ac22c15)])]),(69,.ds 0x22b698f6 [(35,.ds 0x11f42c07 [(43,.dc 0x474b22908e1d43e05406),(48,.dc 0x242474a40f815)]),(36,.ds 0x9092442c07 [(32,.ds 0x106 [(30,.ds 0xf5 [(41,.dc 0x14a)])])]),(0,.ds 0x42c07 [(43,.c 0 0x200080006004001 0x2010080142560810 0x2210000100540881)])]),(52,.s 0 0x2013080302740000 0x400000081a06204007 0x2014021900540087 [(4,.s 0 0x4000110a0906340001 0x4402002000104700012 0x4002016000800440087 [(36,.ds 0x62d27 [(61,.dc 0x949e9739af68586)])]),(10,.ds 0x94852 [(48,.dc 0x8d183350ca)]),(74,.ds 0x252 [(48,.dc 0x8d18335077)])]),(36,.s 0 0x1400000001106004c05 0x5402002000304760016 0x4002006021002540083 [(48,.dc 0x1833d426),(30,.ds 0xf5 [(41,.dc 0x24249cf333cac290960580e)])]),(0,.ds 0x7 [(43,.c 0 0x4400000080106320081 0x402002000144740810 0x2000000800464881),(33,.ds 0x47d0b3d4ab [(49,.c 0 0x100020000020a004c81 0x2000206760000 0x222000808540081)]),(35,.dc 0x24247cac)]),(35,.ds 0x11e28c26 [(22,.s 0 0x1400001080902004c04 0x5400002000300620016 0x4000006000840404c82 [(27,.ds 0xdf [(49,.dc 0x9091d378ce1c85a1483f)])]),(27,.s 0 0x140000400010c304080 0x4400003000300320412 0x4000002000808000496 [(25,.dc 0x64d8b43ccf168520580e),(11,.c 0 0x440000000010c100806 0x400007000304220094 0x4000007000808100082)])])]
private def c15a_69 : Cert := .s 0 0x80880400050c004087 0x8803000742a20010 0x1060a0aa20087 [(60,.s 0 0x8001020102e20801 0x4009002000100040002 0x4000003040042a60083 [(35,.s 0 0x4008012000900400800 0x9001000102a20001 0x11000842a20881 [(1,.ds 0x1e16b98337c8b1680e [(52,.dc 0x1a7328ba2dcab)]),(27,.c 0 0x8000000102e20801 0x9003000108000080 0x102000080aa20081)]),(31,.s 0 0x4208022000082400002 0xc00100000aa60001 0x2040200000c8840083 [(52,.c 0 0x400c003000002e40001 0x209020000082000002 0x204021000080a40083),(11,.ds 0x5a [(49,.c 0 0x5000000008e40801 0x9002000082020000 0xc00000008aa60081),(74,.dc 0x95dff7d9e46a4ff378be25806)])]),(52,.ds 0x1a6534ca2e8b7 [(21,.c 0 0x4008002000100400083 0x8011020100200000 0x30060000000083)]),(27,.ds 0xdf [(49,.dc 0x79d8b)])]),(56,.s 0 0x4208903000502800002 0x8800000d04264820 0x42001060408400448a2 [(2,.ds 0x229698f637815 [(42,.ds 0x187548ce [(52,.c 0 0x21000102040024 0x4208800000100200004 0x40088200400000400a0)]),(49,.ds 0x18a [(23,.dc 0x1c16bda163d1d2f85a0f82b),(25,.dc 0x7d9c16bda162c96)]),(74,.c 0 0x1000108a40804 0x1100005400200a4 0x4130000848a60080)]),(52,.ds 0x69c07 [(5,.ds 0x1833482b [(21,.c 0 0x6040100200083 0x4008001000100200020 0x4008020000800000083)]),(14,.ds 0x73 [(21,.dc 0x95dc16b5a163d83474720f806)])]),(0,.ds 0x7 [(14,.s 0 0x8800000542820081 0x8800000508244000 0x4020040848260081 [(49,.c 0 0xc802000102840001 0x890000000a220080 0x4100000908844081)]),(27,.ds 0xde [(49,.ds 0x628ce [(23,.dc 0xbf)])])]),(27,.ds 0xde [(49,.ds 0x628ce [(23,.dc 0x1c16b58f474be1c85a0f82b)])])]),(31,.s 0 0x8810000086c00081 0x4008803000002260012 0x4800016000080044097 [(30,.s 0 0x200020000086004802 0x4001000046a40011 0xa04021000080a40087 [(5,.c 0 0x800000000006e40007 0x4008001000082200020 0x40080000000c0040087),(22,.ds 0xb2 [(14,.c 0 0x4008800000082400083 0x8801000042200000 0xc0004083)])]),(5,.ds 0x2382b [(21,.dc 0x2526bda1628ff378af0f40e),(27,.ds 0xdf [(49,.dc 0x628d62fc07)])]),(11,.ds 0x1783d [(27,.ds 0xdf [(49,.dc 0x18a34cbf)])]),(27,.ds 0xdf [(49,.dc 0x18a34cbf)])]),(22,.s 0 0x4008803000702620000 0x8800000508004037 0x504024a220087 [(52,.ds 0x6991f [(21,.ds 0xab [(5,.c 0 0x6040300200087 0x11000300600020 0x30000800400087),(14,.dc 0x1ad685874750f2bc3e03806)]),(25,.ds 0xcc [(34,.c 0 0x8001000402000087 0x208000000400404010 0x204020000800400087),(32,.dc 0x69d926091d418b70fc1603806)])]),(11,.ds 0x25660d1f42cde2ac8b16826 [(49,.dc 0x7e5f5779ad63d1d0fc2305006)]),(35,.ds 0x11f [(27,.s 0 0x4008802000508400083 0x8801000702220030 0x1000a0a224087 [(50,.dc 0x195478df328b72ac8b0f42f)])])]),(5,.ds 0x2b [(49,.s 0 0x8002000306a00000 0xb00240025 0x808002020800040085 [(17,.dc 0x7f18a53d0b3789622c2e05406),(52,.ds 0x1a7 [(2,.c 0 0x8020020802040020 0xc002000300a00000 0x4020000b00a400a4)]),(27,.ds 0xdf [(35,.dc 0x2397fdad63d1d3783e05806)])]),(30,.s 0 0x808001020306a00000 0x8000000900040027 0x1020a42240087 [(74,.c 0 0x800000020904040025 0x4021000304a00004 0x4020000840a400a1)]),(18,.ds 0x23d69d9553cca2583d [(74,.c 0 0x80001400010c040005 0x21000300020024 0x300600080400a1)]),(74,.dc 0x7e5f56b5a65494a35014),(52,.s 0 0x8011020306800000 0x8000000900000027 0x800015060a00000087 [(21,.c 0 0x800004060300200087 0x8001000300200020 0x8020000800000087)])]),(18,.ds 0x1ad69d4f2583f [(25,.ds 0x1a965582528f53287317c3d [(49,.dc 0x8f54d41ccc1c85a),(71,.dc 0x8f4f3)]),(11,.s 0 0x4008803020500040812 0x880000050c020005 0x4000006040048040097 [(33,.c 0 0x4c040805 0x200022000204020006 0xa00022040048040083),(71,.dc 0x8f4f3)])]),(74,.s 0 0x4008010020d00000801 0x80800100070c224004 0x80001404084c004885 [(23,.ds 0x2fc27 [(14,.c 0 0x11000748800081 0x4008000000700004000 0x4008010020848000081),(2,.c 0 0x1020108800884 0x10000740000014 0x30000a08800090)]),(4,.c 0 0x11020548000881 0x800004000504220014 0x80403404084c000085)]),(52,.ds 0x1a6 [(2,.dc 0x15252815),(1,.c 0 0x8801020502800082 0x808804000704204010 0x804024060804004082)]),(11,.ds 0x5a [(50,.dc 0x64c27),(26,.c 0 0x102010c000883 0x200002000744000010 0x4022040c48000083),(71,.ds 0x23d [(35,.ds 0x4783d [(27,.dc 0x2398adad4743e)])])])]
private def c15a_70 : Cert := .ds 0x2526291e2c87617856 [(52,.s 0 0x4000022000f00400002 0x1000080706a04400 0x800024080802a00486 [(59,.c 0 0x902080000c00482 0x800804000204204004 0x800126000804404086),(56,.c 0 0x4000100080106000486 0x26000504a00004 0x120000800a04082)]),(59,.s 0 0x1000820080800004c02 0x10080008004ca20000 0x80002400080ca00086 [(22,.s 0 0x1000002000a00604c00 0x100800080248220000 0x1000804080808004c84 [(1,.c 0 0x1010000000008604c82 0x10004080240220000 0x24080a08400082)]),(33,.dc 0x23f886047658e4750c2b03f),(49,.ds 0x24689da9628d32ac7617856 [(56,.c 0 0x1100800080008804c00 0x902080004220080 0x100102000808800084)])]),(56,.s 0 0x4000102080106a00402 0x1100000000944224800 0x5000106000800004886 [(34,.c 0 0x500010000000e204c02 0x100000080406a20080 0x4000100080808820086),(27,.ds 0xde [(49,.c 0 0x110000000010a804c04 0x102000104220084 0x10010200080a800080)])]),(1,.ds 0x5a [(14,.c 0 0x1000008000ae00082 0x110000000740220000 0xf08404082),(27,.s 0 0x1010000000108400c82 0x1011004000706a20000 0x2000080ee20082 [(71,.c 0 0xf00000c02 0x10000000070a220000 0x90000000080a000082)]),(32,.c 0 0x20080906a00402 0x110000000144620800 0x10024000800400882)]),(27,.s 0 0x181100000030c004884 0x10006000702a20400 0x80102000080ea20484 [(22,.ds 0x89e016a507330b62b07514815 [(60,.c 0 0x401000000010a200c00 0x110002000100620080 0x400002200080a400080),(74,.dc 0x25688e0465d174108b1c83f)]),(74,.dc 0x22778d0b2b052)]),(32,.ds 0x65504 [(60,.dc 0x22778d5c41cf5330ac)])]
private def c15a_71 : Cert := .ds 0x88d26 [(31,.s 0 0x100810081086c20000 0x1001800081002044c30 0x1900014000080060c84 [(21,.s 0 0x1000020080080200c02 0x4001800081008604030 0x4800824001088400086 [(30,.ds 0x9462379dd93cc770bc27 [(22,.ds 0xb2 [(72,.dc 0x241),(10,.dc 0x57)])]),(49,.ds 0x6285e [(72,.dc 0x911d96bd263fcde2c8af)])]),(30,.ds 0x8e8f5 [(2,.dc 0x95a277795a3fcca2d89614814),(74,.ds 0x95c5e [(72,.dc 0x252885f66b8ff2f896)]),(1,.ds 0x1780f [(72,.dc 0x2233fc960980e)])]),(27,.ds 0x25737c0f [(72,.s 0 0x400480200000ac40010 0x100820000082000022 0x4020000088840092 [(17,.dc 0x912217d5d96b4b623c3f08c0e)]),(11,.ds 0x5e [(17,.dc 0x1e46288b),(49,.dc 0x79d8b)]),(10,.s 0 0x400180000000ac40402 0x101800000084020020 0x480000400008c460086 [(49,.dc 0x18a33cbe)]),(49,.dc 0x8ea277998b3fcde2588f1d82e)]),(49,.ds 0x18a [(26,.dc 0xd3178520bc27),(23,.dc 0x91a21819d96bd8f5685e14814)]),(74,.ds 0x252 [(26,.dc 0x568d4),(23,.dc 0x95e446515a49c5e14814)]),(1,.ds 0xf [(72,.dc 0x906237d5ad3fc9623c3f0980e),(11,.ds 0x5e [(17,.dc 0x1e457c8b)])])]),(5,.ds 0x6558a4102b [(30,.ds 0xf532897 [(71,.c 0 0x4010020080b02240402 0x810000001300200020 0x800020001840040082),(41,.dc 0x52857),(35,.dc 0x2478115a47d0c35cba2b017)]),(18,.ds 0x1c757896 [(52,.dc 0x252705af63d5a4910e418ca),(36,.dc 0x49d0e)]),(35,.ds 0x11e2c856 [(52,.c 0 0x4000102080302e00402 0x8000040003042000a4 0x4800126000804400086),(56,.ds 0x949c16bd5e47cce2f8ae2380f [(27,.ds 0x52 [(17,.dc 0x22c2e)])]),(27,.ds 0xdf [(17,.c 0 0x4000002000308400402 0x100020000b00020020 0x8000240008084000a6),(33,.c 0 0x80000000020ee00086 0x4100002000202200420 0x4000022000808000486)])]),(52,.ds 0x949a6 [(1,.dc 0x69d5a41cca2e8ac),(36,.ds 0x124 [(32,.c 0 0x4004000021106e00400 0x100022041006000020 0x804026040100a00484)])])]),(4,.ds 0x655042c826 [(49,.s 0 0x8000a1106e20800 0x10081208100a000010 0x90001000010ca20084 [(72,.c 0 0x1004002000108e40010 0x1100800001902020000 0x480002180aa40090),(18,.dc 0x1de57907378d42588f),(35,.dc 0x8f98a47507378b62ac8b17c3e)]),(52,.s 0 0x4820000d06840000 0x4000800081500200012 0x48040240e1800040082 [(22,.dc 0x949f76bd5a55d2647cb60540e),(2,.dc 0x2525694a47cbe2b817)]),(18,.ds 0x49c96 [(59,.dc 0x77c8b)]),(35,.ds 0x11e [(59,.ds 0x7715c37cd722c15 [(72,.dc 0x91e21765ad474de2e8ac0f823)]),(27,.ds 0xdf [(17,.dc 0x2478fd97475143788b0fc17)])]),(59,.s 0 0x1008000a1008c00800 0x1800804081004220014 0x190000404004c800084 [(1,.s 0 0x10000040a100c400802 0x1014024000044220010 0x8140200c1008200082 [(23,.dc 0x204654bf)])])]),(35,c15a_70),(49,.s 0 0x1002081206e20004 0x1101000001104044c04 0x18000000a0302a64c80 [(52,.ds 0x1a72dc52 [(14,.c 0 0x48000a1302e40000 0x902081002004080 0x4122000300a40080),(56,.c 0 0x4800081106a40400 0x100822081000000000 0x4022000100240484),(59,.c 0 0x802081004440404 0x4020001204a00004 0x8048200a0000a40480)]),(56,.s 0 0x1100800081100824c00 0x90208100a200000 0x10010000010aa20084 [(26,.dc 0x2237d5c16b58a35c961783f),(18,.c 0 0x1000022000100044c04 0x10080008110a020004 0x82208100a040080)]),(27,.ds 0x9122642cde2ac8b [(59,.ds 0x1de [(23,.c 0 0x1000000000008804c84 0x10002020200000004 0x10020020208800080)])]),(59,.ds 0x1dc [(26,.dc 0x5710f35852),(2,.c 0 0x4022081000840400 0x100000a1200620800 0x14020020000c40884)])]),(52,.s 0 0x4004820080502840400 0x801800001704204004 0x805024061004844084 [(22,.s 0 0x40040200c0202600000 0x1804080702204400 0x4820040500000484 [(1,.c 0 0x800081102404402 0x1804081602200080 0x5024040700400082),(36,.c 0 0x4000010000102600480 0x1004001700204004 0x4030041000404084)]),(56,.ds 0x1c734cae1cc0f [(2,.dc 0x88dc16bd574911741815)]),(1,.c 0 0x800804081106044402 0x5820081602a00000 0x4020060100a40482)]),(59,.ds 0x1de25c8b [(56,.ds 0x7d9df705ae6552737cbe2b896 [(1,.ds 0x2427c5c66a5263d4de2b097 [(23,.dc 0x89ddc705ad64d5c490f32fc3e)])]),(1,.ds 0xf [(23,.dc 0x24288604765af64d5e4300e),(21,.dc 0x242654ac)])]),(18,.ds 0x1c757896 [(36,.ds 0x49d0e [(32,.dc 0x2574188b)]),(32,.c 0 0x50011040a000e000006 0x1101004000144064c04 0x800100040108044c82)]),(32,.ds 0x65504 [(60,.ds 0x1e62c857 [(74,.c 0 0x4005000081008a00400 0x111000001140420800 0x14000060108e00880),(1,.dc 0x1e44910637cb622c52)])])]
private def c15a_72 : Cert := .ds 0xfe29823 [(18,.s 0 0x4200822081082000402 0x401801081006044821 0xa000250000800408a7 [(30,.s 0 0x5001001080006040c21 0x10010000000c4000092 0xc000010000800448a7 [(59,.c 0 0x1000000001084004c87 0x801081044040014 0xc00801080080040083),(36,.c 0 0x4000001001006040c05 0x200020001084004036 0x2000210000c0040883)]),(17,.s 0 0x5000802081000040c02 0x18000810800200b1 0x4c00006000080064087 [(48,.dc 0x1e460cde1c826),(27,.ds 0xde [(49,.dc 0x234791de62c720f42e05006)])]),(27,.ds 0xdf [(11,.c 0 0x40100500000e040007 0x601026000084000814 0x800020000088040883),(4,.c 0 0x140000500000e040007 0x1610026000084000014 0x810020000088040083),(48,.c 0 0x400180000000a040402 0x1401801000084004020 0x1c0000000008c044086)]),(4,.ds 0x23169c23 [(26,.c 0 0x1001084000883 0x4200802081004040010 0x4000820080080040083)])]),(22,.s 0 0x5401002000082620005 0x1401000081008004036 0x40810ca220083 [(11,.ds 0x25762c5a [(48,.ds 0x60c27 [(59,.dc 0x236770ab22c16)]),(59,.c 0 0x800081008400887 0x8020810c0220010 0x400004000088220087)]),(52,.s 0 0x4600802081082600000 0x1811081002004031 0x600015000080200085 [(1,.ds 0x1580e [(70,.dc 0x8d43f),(21,.dc 0x6b5a164982568ff2d8af15c3e)]),(10,.dc 0x2358a5e460cce2dc520fc06)]),(10,.ds 0x18315807 [(59,.c 0 0x802001080000483 0x801001048620000 0x4000040000c8400087)]),(48,.ds 0x60c27 [(14,.dc 0x959dc498ff378cc2ac8b1dc0e),(59,.c 0 0x801001008400002 0x1400800000080220014 0x14000000010c8400086)]),(59,.c 0 0x802081008400007 0x1400800081080224010 0x14000040000c8004087)]),(52,.s 0 0x400011080086b00001 0x4401002000004304432 0x4800016000080000497 [(59,.s 0 0x200823081080000002 0x404804081004a04410 0xa04020000080a00496 [(20,.c 0 0x811081000800481 0x802001080100012 0x800015000080104087),(0,.c 0 0x10081084800481 0x204022001004200010 0xc04034000080204081)]),(61,.ds 0x7bc23 [(10,.c 0 0x4000003001006a00405 0x201020001084000026 0x200025000082a00083),(36,.c 0 0x4000003001006a00005 0x201020001084004036 0x200025000082a00083)]),(36,.ds 0x127 [(49,.dc 0x628cf2fc52),(10,.ds 0x52 [(48,.ds 0x183 [(60,.dc 0x1e4)])])])]),(61,.s 0 0x1001000001086224c05 0x201022001004000036 0x2000260000c2220083 [(43,.ds 0x15a2e873 [(11,.dc 0x328ab22c5e),(64,.c 0 0x4000802080082000087 0x1800080006824030 0x20000000c4820087)]),(64,.ds 0x2066b98a61ccf2fc8f1cc07 [(1,.ds 0xdf328ba [(17,.c 0 0x2805000008000002 0x1800000080024430 0x2000000088020482),(48,.dc 0x805ef78ddf6a5821580e)]),(27,.ds 0xdf [(17,.c 0 0x10007000008000085 0x11000000080024430 0x20000088020485),(48,.c 0 0x400280100000e800004 0x1000000084004434 0x4002800000088000480)])]),(48,.ds 0x22e6b98333cbf2bc8f09c0e [(27,.ds 0xdf [(17,.dc 0x22c2f)])]),(23,.ds 0xba1cc5e [(72,.dc 0x9118a498ff378be),(27,.s 0 0x4003800000008800402 0x1800000080004831 0x4002004000088000887 [(49,.dc 0x7a5e3765af628be05006)])]),(27,.s 0 0x100380000000c004c20 0x1002000086220011 0x280400008a2200a5 [(1,.dc 0x770d70ac0e),(74,.dc 0x9582b)])]),(5,.s 0 0x1400005080086a20404 0x140000600104c100025 0x80000000108a2204a1 [(1,.s 0 0x1c0000408100c300002 0x400001000082320420 0x810ca020482 [(23,.dc 0x247654ba)]),(74,.ds 0x252 [(23,.c 0 0x4400000081008900401 0x1400001000080100024 0x10000040010c8800085),(48,.ds 0x2573d42b [(71,.dc 0x94a3e60d263fcde2b0a423c52)])])]),(59,.ds 0x909df6552737cac2908b05406 [(23,.ds 0x91a3577182568ba1d43e03c07 [(10,.c 0 0x800001008900407 0x610807000080100000 0x6100000010c8000087),(11,.dc 0x57cbf03806)]),(49,.dc 0x8e),(48,.ds 0x8fe31771ae60cf535cab1dc17 [(4,.ds 0x23d609243ccaf29c15 [(72,.dc 0x91da9498ff3d4de2aca4)])])]),(27,.ds 0x37c07 [(17,.ds 0x654ff37815 [(48,.dc 0x18222c7715c14)]),(48,.dc 0x60c27)]),(36,.ds 0x49c07 [(21,.dc 0x25790995619243fcae03c06),(48,.ds 0x182 [(14,.dc 0x3d473),(10,.dc 0x28c56)])]),(0,.ds 0x7 [(43,.ds 0x2525685e [(14,.dc 0x28c76)])])]
private def c15a_73 : Cert := .ds 0x6558a4102b [(18,.s 0 0x540000008010e040425 0x1600023000304020006 0xa000260600080400a3 [(30,.ds 0x8a58649cf3 [(33,.c 0 0x1000000001046000481 0x4000000001206040022 0x4c00000000240040087)]),(36,.ds 0x127 [(49,.c 0 0x2001106040405 0x1100212060200a0 0x130020300060085),(69,.dc 0x2296982f)])]),(30,.ds 0x538f5 [(71,.c 0 0x4000000081b02200403 0x1000340300020 0x800000001840100083),(35,.ds 0x25247806 [(22,.dc 0x1835690b328b72ac2f),(56,.dc 0x1c16bd865691f328be2b80f)]),(36,.ds 0x14f498ba [(61,.c 0 0x1000000000106800487 0x1000021001304200024 0x20200010400000a3),(0,.ds 0x25271d4a338be2c806 [(10,.dc 0x25753d0b328ba2dcac2902e)])]),(0,.ds 0x56807 [(33,.dc 0x95def42cca2e8b72aca70b806)])]),(35,.s 0 0x4400102080106f00402 0x400011000904320021 0x4800116000800420087 [(72,.c 0 0x1000002000108400083 0x1000001000302b20020 0x21000a0aa20083),(33,.s 0 0x10000a06e20001 0x4000002000202300422 0x4800012000800020487 [(70,.ds 0x2526b98a33cbf23c5203807 [(52,.dc 0x95dad63d1d328ba2dc3e03c06),(27,.dc 0x6b51d378570f806),(22,.dc 0x1ad474570f806)]),(27,.s 0 0x480000200020c400480 0x202b20021 0x80000000080ee20085 [(1,.dc 0x239811ad35c0e)])]),(27,.ds 0xde [(49,.c 0 0x400002000106a20405 0xc0010000010c5000a4 0x80010000080ae20081)])]),(52,.ds 0x949a6 [(1,.c 0 0x4000000a0106f00482 0x400025001304300020 0x8040200610004000a2),(0,.ds 0x1272b007 [(33,.ds 0x23f8c5ad430d7330b70f806 [(61,.dc 0x22f7a5a15592443cd42f8af)]),(43,.c 0 0x4400000080106300021 0xe00002000104f00080 0x804020040000c000a1)]),(36,.ds 0x124 [(70,.dc 0x2316b583539274303e),(32,.ds 0x106 [(56,.c 0 0x4022041006a00400 0x11001106100020 0x4034000100b00084)])])]),(36,.ds 0x126 [(61,.c 0 0x1000000001106800425 0x5002003000304220006 0x40020060410000000a3),(0,.ds 0x7 [(33,.c 0 0x1400000001006800421 0x5400002000204720000 0x48000020410005000a1)])]),(0,.ds 0x7 [(43,.dc 0x6395a),(33,.c 0 0x140000000000e800421 0x5402002000204720000 0x48020020400085000a1)])]
private def c15a_74 : Cert := .ds 0x778a625823 [(35,.ds 0x90995478a405406 [(52,.s 0 0x800800000804d04410 0x200823000200300002 0x200026000800004496 [(70,.c 0 0x400011080000800481 0x400102000200400012 0x133000800400083),(43,.dc 0x71da96995c474a31d43e09c06),(0,.ds 0x8c06 [(14,.dc 0x8a5ad6998a4750f2fcaf1cc3e),(10,.s 0 0x800000804b00401 0x200112000204300000 0x800914000a00000081 [(22,.dc 0xb7)])])]),(22,.ds 0x24477d0b3d4df2dcab22c14 [(43,.dc 0x231771ad63d5c474f70f816),(48,.dc 0x60c26),(49,.dc 0x242811d96b58f474de0f816)]),(1,.s 0 0x1c0010000000c304012 0x400801000a00320400 0x904000848000492 [(43,.s 0 0x800820080804004002 0x400800080000b20010 0x20000840820092 [(11,.dc 0x23934c5a)]),(23,.c 0 0x900000008104c12 0x805000240900080 0x121000a08800092),(11,.dc 0x8e5c16b982478df350ab16823)]),(56,.s 0 0x1000801080000b20401 0x400824000804104800 0x21000840a20881 [(2,.c 0 0x800080008900c80 0x903000040320000 0x102080848800084),(49,.c 0 0x140080000000c204c01 0x400002080004b20080 0x820080808820081),(27,.c 0 0x1000800000008904c81 0x400805000004320000 0x40002400080c800081)]),(27,.ds 0x18337c27 [(17,.c 0 0x400807000008100001 0x1400000000a00124c10 0x1800800000808004c85),(33,.dc 0x8d50c35cac28c3f)])]),(52,.s 0 0x2912060000500400 0x400801080204b44000 0x8021150a0200e40084 [(1,.ds 0x7dde9705ae68593535262e80e [(22,.c 0 0x8000c1000400482 0x811081200200010 0x400015000000404082),(4,.dc 0x6095a55427)]),(4,.s 0 0x4008010a1004200001 0x602012000004740010 0x802814001000540085 [(23,.dc 0x14d2e814),(42,.dc 0x1552ac14)]),(0,.s 0 0x4800081000844401 0x600822081004300000 0xa04026060000840081 [(22,.c 0 0x8120c1000000481 0x800081200600000 0x400014000000404081),(33,.s 0 0x800041200a00401 0x402010000204344000 0x802810001000140081 [(49,.ds 0x18a [(23,.dc 0x1df6998b)])])]),(36,.ds 0x124 [(20,.dc 0x71da764d8b60d4d498ba1d816)])]),(56,.s 0 0x1000800081008044c07 0x400900081004320000 0x104040048060087 [(23,.dc 0x8d58b619273ccdf2f83e0540f),(49,.ds 0x18f [(17,.dc 0x23562c3f)]),(48,.dc 0x8d1df71983498d429c9722c14)]),(1,.ds 0x22c0f [(21,.dc 0x909dc6555c4900e),(23,.s 0 0x800081008900412 0x10825000200100800 0x10020001048000892 [(72,.dc 0x7b9ad61d4f4910f3cca60fc23),(14,.dc 0x2017b5a961d5e53d0f1cc3f),(41,.dc 0x534f3)]),(48,.s 0 0x1400000001004004c12 0x140280100000c560000 0x2800041048540092 [(71,.dc 0x23d77187490f3378a625823)]),(36,.ds 0x127 [(33,.dc 0x2428fe377712442cf535c0e)])]),(36,.ds 0x24265524 [(70,.c 0 0x801021000c20881 0x802001240040410 0x23040040860481),(0,.ds 0x7 [(33,.ds 0x10b [(30,.ds 0xf5 [(71,.dc 0x23a)]),(49,.s 0 0x1000002001004820401 0x1002800000204740000 0x802800001000d60081 [(14,.dc 0x7798b43072),(11,.dc 0x7798b4305a)])])])]),(0,.ds 0x7 [(43,.ds 0x15a [(14,.c 0 0x800080000844001 0x2802080000720000 0x2002040040d40081),(11,.ds 0xba2b05f [(17,.dc 0x8ddef7718a570b229c8b17806)])]),(33,.ds 0x10b [(30,.c 0 0x1000800000200044c01 0xc00000000204f00080 0x802800000040c40081),(49,.ds 0x7bd8f2dcab29c9722c06 [(23,.dc 0x90a37811d96b58b430be28c3e)])])])]
private def c15a_75 : Cert := .ds 0x47826 [(52,.s 0 0x4200003080702800412 0x401020000f04004000 0x4a00026000800000496 [(21,.ds 0xac [(34,.ds 0x25271da969d83478b72ac76 [(0,.dc 0x8fda6474751483e08c06),(1,.dc 0x23a705ad6855c475171c83f)]),(0,.c 0 0x4000010080900200401 0x1102000300600090 0x800116000800404081),(22,.dc 0x1a969d926295c479072dc23)]),(22,.ds 0x95e2f6a5a664d8f478b703c06 [(4,.ds 0 [(0,.c 0 0x4000012080102400001 0x4080402000090 0x34000d00000081)]),(10,.c 0 0x4001000000602000487 0x1017000700400000 0x30000900400087)]),(20,.ds 0xa4 [(33,.dc 0x95e296a5a663d1e29c5203c06),(0,.c 0 0x10080502900481 0x801006000500104010 0x801034000800004081)]),(0,.c 0 0x10080702800481 0xc01006000704004010 0xc01034000804004081)]),(22,.ds 0x2c856 [(14,.dc 0x9498a475144310422c750f806),(0,.s 0 0x5000002080048400081 0x1001004080602220410 0x2000084a220491 [(11,.s 0 0x400000200070a400001 0x20000f00220810 0x2400084a000881 [(60,.c 0 0x140620881 0x420000208010a200000 0x400002008084a020081),(43,.dc 0x57116418cc)]),(32,.c 0 0x5401004080102220401 0x1401006000048400090 0x908620081)]),(27,.s 0 0x540100400000a000c14 0x1401007000600620084 0x4000002000c0a400090 [(1,.c 0 0x1000708400882 0x1004000702220410 0x2000080a620492),(32,.c 0 0x1411000000108400884 0x1410007000102220410 0x102000080a220494)]),(32,.ds 0x64d04 [(60,.c 0 0x4210002080102400402 0x10021000900220800 0x200022000840400882)])]),(56,.s 0 0x1400001080906b04c00 0x460010600054c300002 0x5200100000808004c86 [(17,.ds 0x244654a3238721685205006 [(43,.c 0 0x410000000100004887 0x410002080500120000 0x20080800020087),(48,.c 0 0x1000000000508104c86 0x4000101000500120000 0x4000120000808000086)]),(0,.c 0 0x140000000010cb04c81 0x4400006080546300000 0x400002008080a800081)]),(0,.ds 0x95d1f418be2b88e09c06 [(33,.ds 0x9090b2908b [(30,.ds 0xf5 [(71,.dc 0x8e8ab17857)]),(49,.dc 0x247628ce1dc5f)]),(43,.ds 0x25279d5a410ce29077 [(11,.ds 0x478cf2fcaf23c5e [(60,.dc 0x79107328a3)])]),(27,.ds 0 [(17,.ds 0x8f [(74,.dc 0x909e364d1e410df2908e),(32,.dc 0x24279d954790437ca423823)]),(32,.c 0 0x440000200010eb00401 0x1401000000904304810 0x180000400080a800881)])]),(27,.s 0 0x180100000050c104884 0x5000702b20410 0x80102000080ea20494 [(49,.dc 0x18b430a3),(1,.ds 0x9063378d0f34c731480e [(71,.dc 0x8f5a947d0b2ac8b0f426),(48,.dc 0x60857)]),(74,.ds 0 [(70,.dc 0x23460913),(64,.c 0 0x4000000000508900410 0x801005000704120084 0x480100400080c004094)])]),(32,.ds 0x65504 [(60,.ds 0x78cf52b0a4 [(49,.dc 0x6285e)])])]
private def c15a_76 : Cert := .s 0 0x540310400000c404c06 0x1401007080646b20004 0x48021010e020ae20082 [(76,c15a_66),(44,c15a_67),(57,c15a_68),(63,c15a_69),(68,c15a_71),(31,c15a_72),(5,c15a_73),(59,c15a_74),(35,c15a_75),(18,.ds 0x25826 [(52,.s 0 0x110a1302040004 0x4601006001004004416 0x4a00012040300040492 [(34,.ds 0x6b9a145815 [(0,.c 0 0x4000000081406040401 0x110021004004090 0xc00110020400040081)]),(56,.c 0 0x20c1102040407 0x400015081006004080 0x31000100040087),(0,.c 0 0x4000012081102040401 0x401000081206004010 0xc00014060104044081)]),(56,.ds 0x1c764d5e49d04 [(48,.ds 0x257705ae60d163d4df22c0f [(25,.c 0 0x140010100110a000006 0x1400000000540044c04 0x100041008044c82)]),(0,.ds 0x6 [(43,.dc 0x949c16b55a328972387717c3e),(74,.dc 0x25790994459063d4df34c8b)])]),(0,.ds 0x25749d16418df08c06 [(33,.ds 0x10b3d88b [(49,.dc 0x2418c5af63d24378cc)]),(17,.ds 0x8b [(49,.ds 0x6285e [(14,.dc 0x57077)])])]),(36,.ds 0x49d0e [(48,.ds 0x60856 [(14,.dc 0x451043d473),(32,.dc 0x95d0622c23)]),(32,.c 0 0x4001022001006040006 0x1001000001144024c14 0x1800026060100044c82)]),(32,.ds 0x64d04 [(60,.ds 0x1e353cf5 [(49,.dc 0x2077998a5714d41ccc22c5f)])])]),(52,.s 0 0x46000030a0106300412 0x405020040704b00000 0x4a04026040000800496 [(14,.s 0 0x204021080702a00000 0x4000002000700504002 0x4204022060000700082 [(0,.s 0 0x4000002001702c00001 0x204020000700204000 0x204020061002a00081 [(20,.c 0 0x81102804001 0x120a1602100080 0x4030060300800081),(43,.c 0 0x10080102a00081 0x2002000500604000 0x6032040400400081)]),(36,.ds 0x127 [(49,.c 0 0x2110020302e00000 0x2001300304000 0x2110021000404080),(20,.c 0 0x4000100001502900002 0x11000700104000 0x4000111061200000082)])]),(22,.s 0 0x4601006080002400406 0x401015000300200005 0x4200012040100400083 [(34,.c 0 0x4000011080402000481 0x1400600012 0x400011001000400087),(4,.ds 0x60823 [(36,.ds 0x65524 [(70,.dc 0x94a316b58a61d06330b20fc06)])]),(36,.ds 0x65524 [(70,.dc 0x2526b5a163d26410b70fc06)])]),(0,.ds 0x25263d4d499172f85208c06 [(62,.c 0 0x4001010081106000401 0x1102001604100010 0x114020300000091),(69,.ds 0x22b [(60,.dc 0x8a5ef791a969955491062e8a3)])]),(36,.ds 0x127 [(42,.c 0 0x4401100001006000416 0x403011000304300004 0x2110041100100092),(62,.s 0 0x4001010001106100404 0x1103001204000016 0x114020300100092 [(34,.dc 0x18644ca3)])])]),(36,.ds 0x126 [(61,.s 0 0x201023001006800006 0x1001000001304224c14 0x1200026040140004c82 [(34,.s 0 0x1000020001404004c04 0x200001001006a20015 0x21000402a20081 [(1,.dc 0x1ed6a52644ccc2b03f0980e)]),(0,.c 0 0x1000000001106a24c01 0x4003002001206000010 0x4002006040140a20081)]),(4,.dc 0x195410b209807),(0,.ds 0x7 [(33,.s 0 0x1400000001006904c01 0x4600002000204720000 0x4200002041042c00081 [(71,.dc 0x94a3d8a5243dcca29c5e)]),(32,.ds 0x107 [(25,.c 0 0x1000000001102104c01 0x401106000140500000 0x800102061042400081)])]),(32,.ds 0x65504 [(60,.dc 0x78d8e6094a491073d4cc29857)])]),(4,.ds 0x6550429823 [(34,.ds 0x6095a458df328ba2ac8b03c07 [(74,.ds 0x257 [(0,.ds 0x7bcb729c06 [(11,.c 0 0x40000000a0400100801 0x40cf20090 0xc0600000000cc00881)]),(11,.c 0 0xc0000002040c500804 0x1080400b20090 0xc0402108000c800084)]),(11,.ds 0x5f [(1,.c 0 0x2000e600812 0x1080406b20080 0xc06001080008820092),(27,.c 0 0x1020402f20801 0x40c100094 0xc0600100000ea20085)])]),(0,.ds 0x7 [(43,.dc 0x2525685e)])]),(0,.ds 0x7 [(33,.s 0 0x140000000000e804c01 0x1402002000244720000 0x80200204004ad00081 [(74,.c 0 0x1010000000240024c81 0xc1000000020cf00000 0x804020040048c20081)]),(43,.ds 0x252569073285e [(14,.c 0 0xc0542900081 0x4002102000500720000 0x4002102040040404081)]),(32,.ds 0x107 [(25,.c 0 0x100000000010a104c01 0x403106000140500000 0x80210206004a400081)])]),(32,.ds 0x65504 [(60,.s 0 0x10a0102a20c00 0x4003002000100500002 0x40020020c0042f20482 [(27,.ds 0xdf [(49,.c 0 0x10000000108e00c80 0x12002020102320000 0x602002000ac20080)])])])]
private def c15a_77 : Cert := .s 0 0xc01100303e20800 0xc02060dc0108000 0x1060a82a28084 [(56,.s 0 0x3140103a20004 0x110100000510108824 0x10101000052a28880 [(69,.s 0 0x2000900101503128800 0x801000d00140024 0x100041842068084 [(23,.dc 0x1c167d1e394bf0fc16),(28,.c 0 0x2000800141013140820 0x809001402020080 0x8000c101408a4)]),(18,.s 0 0x2010002100541040800 0x110101001102028020 0x102101442068084 [(42,.dc 0x1523985e),(28,.c 0 0x2000002101403040020 0x110101001013020800 0x20101000004100408a4)]),(73,.s 0 0x2010100141102228000 0x10002000d40300820 0x1000018020288a4 [(23,.dc 0x805dc7059f478e52fc5a0fc2e),(28,.dc 0x93a0771d8a478e73302b)]),(35,.ds 0x11e [(21,.c 0 0x1000901208800 0x1001021005402000a0 0x102100851008084),(23,.c 0 0x10001000901808800 0x1101021005401000a0 0x102100851008884),(48,.ds 0x95a01779c16798723c5a [(28,.c 0 0x1100003020880 0x4000808000c03100020 0x4000809000810020084)])]),(36,.ds 0x124 [(32,.ds 0x89dc661d55498ab1f82f [(23,.c 0 0x100001001001808820 0xa001141100000 0x1000090001000088a4)])])]),(57,.s 0 0x10401121203428800 0x10402101150340010 0x1020312368084 [(69,.ds 0x24a8acb7 [(30,.s 0 0x2000001000140540804 0x200000001b03008014 0x21843548080 [(58,.c 0 0x401021802008800 0x200400000040540000 0x1842548084)]),(35,.dc 0x6091e42cc4)]),(73,.s 0 0x2010000101b02228810 0x10002000350740000 0x1852468094 [(41,.dc 0x14e491073ccaf29c23)]),(68,.s 0 0x4110400021113000800 0x10402101241660010 0x100002100150440884 [(15,.c 0 0x10400101b00608804 0x401040a000340240010 0x4000008021800048084),(35,.c 0 0x110402100311600800 0x4010400000b42220010 0x4100000000812000884)]),(74,.ds 0x948c422c5e [(35,.c 0 0x10400100b01628810 0x10601000340300080 0x201000810028094)]),(35,.dc 0x60d624790c410f72b026)]),(5,.ds 0x88e046282b [(18,.s 0 0x10402101111040004 0x110401021283028020 0x603d2068084 [(73,.ds 0x24a [(49,.ds 0x2498059e53414 [(28,.dc 0xe7)])])]),(30,.c 0 0x2010401020b82a08000 0x110400001341700020 0x218834080a4),(73,.ds 0x93926430ac [(25,.ds 0xcf [(42,.dc 0x24a54927398b6),(28,.c 0 0xa101882000004 0x200000001210500024 0x80208925000a0)]),(28,.ds 0x152478e72fcb7 [(41,.dc 0x24f539273943e),(31,.dc 0x1243f8ae)])]),(36,.ds 0x124 [(32,.dc 0x61d55535262fcaf1f814),(28,.c 0 0x402061081400080 0x100401001202b20020 0x1060292a20084)]),(28,.ds 0x8be075494e4790c3f8e72dcac [(23,.dc 0x8a60461ce52fc3f),(48,.dc 0x8a60460ca7)])]),(18,.s 0 0x2000808101501040804 0x20012c2028014 0x808060782068080 [(58,.c 0 0x110401121082028800 0x10402101450040004 0x100000040092068084),(48,.s 0 0x101113040804 0x210001001003028010 0x210000040150048094 [(34,.c 0 0x10001001003028810 0x10000001411040000 0x12068094),(31,.c 0 0x10001101083028800 0x210000101051040010 0xd2068084)]),(74,.c 0 0x110000121481008800 0x10000101311060014 0x1000000405d0048084),(64,.ds 0x227811d9665134310439816 [(4,.ds 0 [(34,.dc 0x223538e7338972387e09c15)])]),(28,.dc 0x7718e55d4f42ce53308b0fc15)]),(64,.ds 0x88e047658a [(73,.s 0 0x2010000040700d00000 0x10002020ac2028010 0x20d82528084 [(28,.c 0 0x800020c82d20000 0x80a040600100090 0xa060892020084)]),(28,.ds 0x10c39826 [(25,.c 0 0x10409060682000080 0x10402000210500010 0x8040c90500084),(48,.c 0 0x10401040481800080 0x10400000011520010 0x40c90500084),(17,.dc 0x1d75390e3f8e50f827)]),(4,.ds 0x26 [(48,.c 0 0x10001040883808000 0x10000000540520010 0x40d81508084)])]),(73,.ds 0x92826 [(22,.s 0 0x2000002100980400804 0x200000001302228014 0x20000000418c2028880 [(34,.c 0 0x12608810 0x2000000001c02220000 0x2000000001810028094),(28,.c 0 0x140282600880 0x2200002001a02220010 0x2000000041890020084)]),(28,.ds 0x124398cc [(33,.c 0 0x2000802141002800080 0x800001212320800 0x2100810100884),(17,.c 0 0x160480100880 0x2200002101800120010 0x2000000041c90020084)]),(36,.ds 0x124 [(32,.c 0 0x2000000060100b08800 0x2001142320010 0x21002028884)])]),(68,.ds 0x2237658a54926430ac17c26 [(22,.ds 0 [(42,.dc 0x15549ce633c8b1f85a09c16),(28,.c 0 0x4000c08101882400800 0xc02001600220090 0x400000a000c92000084)]),(28,.ds 0x2264910b398cc310ab22c23 [(34,.dc 0x22333cc22b88f16826),(58,.ds 0 [(25,.dc 0x33c5e)])])]),(4,.ds 0x26 [(28,.ds 0x124398cc [(17,.c 0 0x800160481500880 0x803001c00120010 0x61890020094),(48,.c 0 0x1141483800080 0x200000101011700810 0x40c90500884)]),(36,.ds 0x124 [(32,.dc 0x61d55535262fcaf1f814),(48,.c 0 0x800000481508804 0x801001402b20010 0x410c2808094)]),(48,.c 0 0x800140d81508800 0x801000542b20010 0x1040882a08084)]),(36,.ds 0x124 [(32,.dc 0x61d55535262fcaf1f814),(28,.c 0 0xc00061081400880 0xc03001602b20000 0x1060292a20084)]),(28,.s 0 0x401100013d00800 0x400100a81220004 0x60890500884 [(34,.c 0 0x20411d00800 0x4000009000c03320000 0x4000008000812800084),(49,.c 0 0x20282e20080 0x402000803300800 0x400020a91020884),(69,.c 0 0x800120883520800 0x809040200900080 0x8060892820084)])]
private def c15a_78 : Cert := .ds 0x3d497 [(75,.s 0 0x800000b000100a40000 0x8100000001c00108023 0x8041940a48083 [(44,.s 0 0x8000100100000128000 0x100001100110b40021 0x100000110a68081 [(1,.ds 0xe [(17,.dc 0x965c767962479043949623c3f),(35,.dc 0x9756747504398ba2b03f)]),(35,.c 0 0x100001000110908021 0x100100100320080 0x81001001008100080a1)]),(17,.ds 0x23c0e [(11,.ds 0x5a [(49,.dc 0x71d994911d3985e0fc06),(28,.dc 0x1c766524474e60fc06)]),(28,.dc 0x67d8654924394972383e03c06)]),(28,.dc 0x67d8f4911d3985a0fc06),(11,.ds 0x5a [(49,.dc 0x67d24479072fcaf25c7e17806)])]),(73,.s 0 0x2400808100900340820 0x400006001546b20000 0x8080418068600a0 [(14,.ds 0x1dc47d143d4be2ac8b1fc77 [(49,.s 0 0x2010100001102a28000 0x10002000900344000 0x10000180206c080 [(28,.c 0 0x2000800001012940000 0x80a001002220080 0xa000810144080)]),(25,.dc 0x549244791341cf339ccc28c0e),(28,.s 0 0x210100101010004002 0x2010000101400b20000 0x2200100040010a20082 [(18,.dc 0x11725c8b),(35,.c 0 0x2000008100400900082 0x800100c00320000 0x808000810004082)]),(1,.ds 0xe [(23,.dc 0x20771d9959d26478ba1f873)])]),(15,.ds 0xd41fc0f [(23,.ds 0xba [(44,.c 0 0x2600100000100808002 0x4000001001001000a0 0x200100100800008082),(11,.dc 0x8d5dc67d95498bf28c7e0fc0e)])]),(28,.s 0 0x2010000101806840820 0x610100101010300002 0x22001040408100408a2 [(34,.s 0 0x610100000016a00002 0x2410000001c00320000 0x2200100001810020082 [(18,.c 0 0x2000008001002040802 0x1406020080 0x400008000410040082),(11,.ds 0x8a45e [(1,.dc 0x9285a)])]),(49,.ds 0x62caf [(17,.dc 0x8d58a3948f0fc2b),(70,.dc 0x92a317719e3305f)]),(17,.s 0 0x2000800141010140820 0x808001800020002 0xc0008101408a2 [(70,.dc 0x1df7195525c5a0bc0e)])]),(1,.ds 0x8cddc655143d4d32ac0e [(5,.dc 0x8d0d42b02b)])]),(20,.s 0 0x210101101012800002 0x10002101c4010c820 0x20010404081000c8a2 [(76,.s 0 0x10900100502808800 0x10000800001d00100020 0x10010100141840008880 [(17,.c 0 0x10100101000020880 0x10010000001510100020 0x10000100040910020080),(28,.dc 0x1d9590e6)]),(17,.s 0 0x400000a000500104802 0x801001d00120021 0x400080e0418000000a3 [(44,.c 0 0x800100900100003 0x9010001001200a0 0x100000810024083),(28,.s 0 0x10907000410100800 0x800001c00124021 0x10100041810020881 [(1,.ds 0x1951680e [(64,.dc 0x81c8b)])])]),(32,.s 0 0x10101100102908800 0x1900104023 0x10104141840008883 [(49,.c 0 0x180200c821 0xa001102900000 0x80009008088a1)]),(0,.ds 0x7 [(14,.c 0 0x10800041012808001 0x902101442100080 0x1010010081000c081)])]),(1,.s 0 0x400001001907a08002 0x510100100504200820 0x10104141841008882 [(17,.s 0 0x808140d01040002 0x100801000510024820 0xc0008100448a2 [(70,.ds 0x77dc667d5547ce625c5a [(36,.ds 0x126 [(28,.dc 0x23766524)])]),(36,.c 0 0x511044802 0x100101001401020020 0x104041110060082)]),(14,.s 0 0x80000180300c002 0x100809000102a40000 0x8041941a48082 [(34,.ds 0x113 [(28,.dc 0x679824911d39cc41d43e),(48,.dc 0x6091432873)]),(44,.ds 0x164 [(25,.dc 0x11f418e633c96),(28,.dc 0x885d971d9e608e7310ba25873),(59,.ds 0x885d971d9e310ab2587f [(23,.dc 0x719992e873)])]),(28,.c 0 0x10009001803840002 0x10100001011204000 0x108040810240082)]),(18,.c 0 0x100101017008802 0x100809001507040020 0x90c040550048082),(28,.ds 0xe7 [(44,.dc 0x60ce53483f)])]),(15,.ds 0x1f85e [(23,.s 0 0x10901100500808800 0x10500800001d00004020 0x1010410184000c8a0 [(49,.ds 0x2347658b [(68,.c 0 0x80200180000c820 0x100808001100800000 0x800090080c8a0),(0,.c 0 0x802001800008821 0x400808001100804000 0x80009008088a1)]),(0,.dc 0x1cc07)]),(35,.ds 0x11f [(34,.dc 0x2628d22360d1e34872)]),(36,.ds 0x12441c2e [(21,.c 0 0x1010000500010020c821 0x102001540200000 0x1001010410000088a1)])]),(11,.s 0 0x101001007220800 0x10700000001115840001 0x104040152a60081 [(49,.s 0 0x80a001003040800 0x100800001116a20001 0x10000a000110840081 [(70,.ds 0x234765c66658b498ce25c8e [(35,.dc 0x71d1d410ca2f85f0f806)]),(35,.c 0 0x100000000117800801 0x102000001220080 0x100102000910000881)]),(34,.ds 0x126450af [(26,.dc 0x2297059f4911f44ce625806),(35,.ds 0x8a5c167987478cf3088f [(28,.ds 0x182338c4 [(17,.dc 0x8b)])])]),(35,.s 0 0x400808000907200800 0x10500001000114220001 0x1010080c000852000081 [(23,.dc 0x98cbf)])]),(36,.s 0 0x10000808001407044020 0x100001001113a20001 0x10080c0405508400a1 [(49,.c 0 0x2001117a40001 0x1001000010070200a0 0x400100000110a64081),(70,.c 0 0x41503840001 0x1010010430200a0 0x400100000550060081)]),(28,.s 0 0x210102100411200000 0x10500001100406824001 0x310105040012a20081 [(5,.ds 0x8d1623502b [(76,.c 0 0x10008100803840020 0x10010000100011220000 0x100000080408100400a0),(18,.c 0 0x400006140015040021 0x450000d000006020000 0x40000080000120400a1),(35,.ds 0x22360d1f [(23,.dc 0x22981dc76511d39cbe0f806)])]),(18,.c 0 0x10000007140407000081 0x4100808000007060000 0x4400808140410044081),(35,.s 0 0x7100007820081 0x10710100000017200000 0x210101000810a24081 [(34,.dc 0x229450d2328ba)])]),(35,.ds 0x11f [(34,.c 0 0x1000407820081 0x10510100000401200000 0x10101000800224081)])]
private def c15a_79 : Cert := .s 0 0x2400000100086328800 0x401000000014f44030 0x40000d2c68080 [(71,.ds 0x8f62f8118f490ae28c7f09c0f [(30,.ds 0xf3 [(5,.dc 0x9263a8ba0167cf5330af1f80e),(18,.dc 0x8a6017719f3307e08c0e)]),(28,.c 0 0x20080a101082000002 0x800001012360830 0xa000080000901408a2),(18,.c 0 0x200080a101002040802 0x800001082028030 0x80000a000080068082)]),(64,.ds 0x810ba29c0f [(26,.ds 0x34c2f09c0e [(49,.dc 0x20662cd4)]),(49,.ds 0x18f [(28,.ds 0x926017719f628e52fcb22903e [(25,.dc 0xcc)])])]),(69,.ds 0 [(59,.ds 0x1dc [(26,.dc 0x12434c27),(36,.dc 0x1243ccba29c8b1d85e)]),(36,.dc 0x124330ba29c5f)]),(49,.ds 0x18f [(23,.c 0 0x200180000101080c820 0x401802001080100010 0x40000000009010c8a0),(28,.s 0 0xa001086400080 0x2000000001006260830 0x24000080000900448a0 [(20,.dc 0x929e37719963ca7238731682b)]),(36,.ds 0x490a7 [(21,.dc 0x24f629272c85e),(70,.dc 0x24f8d9dc628cc2c88b17c2f)])]),(1,.ds 0xf [(23,.ds 0x23779d64490ba2987f1dc0e [(11,.dc 0x233791dc2fca31f827)]),(36,.ds 0x127 [(18,.s 0 0x2000000001010040812 0x40100400108602c000 0xd2068092 [(5,.dc 0x2b)]),(28,.c 0 0x1808001086000082 0x1800001010720830 0x40000c0000905048a2)])]),(36,.ds 0x127 [(18,.dc 0x8d9e7490f33308b1d82f),(28,.c 0 0x1808001086800080 0x1800001010720830 0x40000c0000905048a0)])]
private def c15a_80 : Cert := .s 0 0x421040a101005c00002 0x10400101083224031 0x420000e0000c2220083 [(73,c15a_79),(68,.ds 0x8ea272587f [(21,.s 0 0xc00140a101081400002 0x800140000101020c830 0x400000c0000d000c8a2 [(71,.dc 0x89ddc)]),(11,.ds 0x744cc22c5f [(28,.s 0 0x8000808001083400880 0xc001806001006040012 0x480000a000090040092 [(23,.c 0 0xc001c00001081000802 0x8101c02001010800010 0x4100004000090800082),(58,.c 0 0x400000e001086000002 0x100000001016460800 0x4800008000090440882),(17,.c 0 0x8001000001011440802 0x8101002001080020010 0x900004000090060082)])]),(28,.s 0 0xc010400101087c00000 0x1140a1010010000b2 0xc80000a000092004082 [(50,.c 0 0x10400001011c40002 0x110400001083020030 0x100004000092060082),(17,.c 0 0x401000a101081400002 0x110000001010064030 0x48000080000900440b2),(18,.dc 0x25a6798e3fcca308961cc0e)])]),(20,.s 0 0x10010401101082800083 0x11402101050108030 0x1880100400009000c0b3 [(69,.ds 0x8e [(59,.ds 0x1dc [(44,.dc 0x59ce5),(11,.dc 0x3fce629c8b1f85e0f423)]),(11,.dc 0x971e43fce629c8b1f85e0f423)]),(17,.ds 0x2385a [(76,.dc 0x988a717c3d0ac23),(1,.dc 0x1e33fce62988f1cc3f0ac23)]),(11,.dc 0x25c790ff398a71f85f0f423)]),(48,.ds 0x1833f8e72ac8b1fc7717c2f [(25,.c 0 0x9001082000882 0x1000101042444030 0xc000081000d0440082),(59,.ds 0x23a [(70,.ds 0x236665823ccbf2dc971f85a [(1,.ds 0xf [(23,.dc 0xba)])]),(18,.ds 0x8a607771993fce631c961c826 [(44,.c 0 0x200000100085008002 0x1000015064010 0xa0000000009004c092)]),(4,.dc 0x23f6658235cc62fcb71f85a)]),(4,.ds 0x27 [(18,.s 0 0x8000001001015040802 0x86100000010c5028010 0xe10000000090048082 [(44,.dc 0x8d22960d623f8e7318971f827)]),(11,.ds 0x3505a [(23,.c 0 0x8000001001081008802 0x8000000001040800090 0x400000000091808082)])]),(18,.ds 0x97 [(15,.dc 0x96a518ea338a5e3665871f872)])]),(59,.s 0 0x10802101081408801 0x10400804001014a44010 0x100000000d0a48891 [(71,.ds 0x23d3cc8b [(1,.dc 0x811d93dcc62ac5a08c0e)]),(17,.c 0 0x10010000101011440803 0x210002001080020090 0x10400004000090064083),(1,.dc 0x811d91680e)]),(18,.ds 0x98a5a8ea29805e3648961fc72 [(11,.ds 0x98e5c9463366593398d316826 [(49,.ds 0x23d [(28,.c 0 0x2001007040801 0x8001087020090 0xc00008000090040881)]),(71,.dc 0x8f4f3)]),(28,.ds 0x235744e53303f [(44,.dc 0x2669463d75199328c21cc06)])]),(11,.s 0 0x1087c08801 0x420000a001007220012 0x420000e0000c0008883 [(58,.ds 0x750d2 [(25,.c 0 0x10000000001082400883 0x406001042000000 0x10c00400000090000083),(28,.c 0 0x400001080400883 0x10000406001004a20000 0xc00000000094a20083)]),(28,.c 0 0x8001000001085400883 0x18001006001006a20010 0xc00000000092a20093)]),(15,.ds 0x7f [(21,.c 0 0x10000402100080608003 0x8801400001000204030 0x188000040010c0008083)]),(28,.s 0 0x18810406101005404082 0x11400101083220031 0x400002000092620083 [(23,.c 0 0x10010402101081000083 0x11400001010804030 0x18400004000090800083)])]
private def c15a_81 : Cert := .s 0 0x8001001101c07904000 0x200000100711540810 0x8801004061914444880 [(58,.s 0 0x800400100c04d40800 0x10140212c021 0x404061802068881 [(30,.ds 0x23d7512447cf6328b62985f [(57,.ds 0x73d87 [(35,.c 0 0x201000000508801 0x8000806104000 0x209000842008081),(11,.dc 0x8adc9618f72dca725c7e17806)]),(48,.dc 0x18234c2f)]),(57,.ds 0x8add461d24398d62d8a61c85a [(18,.dc 0x3485e),(35,.c 0 0x100806528801 0x20d000004100080 0x20800081202c081)]),(48,.s 0 0x40110101280c820 0x400101404560000 0x80000004041054c8a0 [(35,.dc 0x8e9d167d8347d14348cf2c8a4)]),(28,.c 0 0x800400101806c20001 0x400101410144820 0x4060812064881)]),(5,.s 0 0x800001121207428000 0x101111940021 0x5060352868081 [(75,.ds 0x25a [(22,.c 0 0x100110408021 0x8000001001b00020000 0x80000000418500080a1),(35,.dc 0x1834790b2908b0b806)]),(73,.ds 0x24f59d4d4991e431043dcba [(28,.c 0 0x101016d40020 0x2000000101a00020000 0x28000040608105400a0)]),(35,.c 0 0x100807908021 0x800001100311520000 0x8000040009504080a1)]),(30,.s 0 0xa200001021207008800 0x8001000001107c44010 0x200000020340c48080 [(71,.dc 0x22b77d9f4991e42cce29006),(20,.ds 0xba29c5f [(0,.s 0 0x21902108801 0x8201000000300104010 0x800100000184200c081 [(23,.dc 0x96a2978ddc53d1f2f87f1c85f)]),(35,.dc 0x22b7991e42c76)]),(35,.ds 0x47d062e87f17c07 [(22,.ds 0xb6 [(33,.dc 0x96a2f4790c2dc7e17806)])]),(0,.dc 0x2c807)]),(17,.ds 0x24a23806 [(60,.c 0 0x2001000101801440801 0x1001001110120000 0x2000000060910140081),(75,.c 0 0x201161400000881 0x101310560010 0x8000200040d10540081),(14,.ds 0x77 [(22,.c 0 0x2000800101d00400001 0xa01040700020080 0x2000200041810004081)])]),(73,.ds 0x24a [(25,.ds 0x1e4588ce29c5a [(14,.c 0 0x121112540000 0x200208141600000080 0x208040d10544080)]),(15,.dc 0x24f8e967410d22c87e)]),(15,.ds 0x7e [(26,.dc 0x16752917410d416806),(75,.ds 0x9712445ca717806 [(44,.ds 0x166 [(35,.dc 0x25d61d1d410b22903f)])]),(0,.dc 0x2c807)]),(0,.ds 0x7 [(22,.c 0 0x200100710400801 0x8001800001f02004010 0x8000a04041812000081)])]
private def c15a_82 : Cert := .s 0 0xe110401000302200821 0x10411400000345704000 0x29000010200415008a1 [(23,.s 0 0x1a411401000300804000 0x110400001b40108003 0x1840100002180000c083 [(4,.ds 0x26789924418c429823 [(75,.dc 0x972238192728c5e09c06),(11,.c 0 0x12400000001901108803 0x500001000140900010 0x10100001021800808083)]),(5,.ds 0x2f [(24,.ds 0x26760cf63182b [(70,.ds 0x234 [(33,.dc 0x10f)])]),(1,.dc 0x25f8d1d75390e3d47e0ac0e)]),(24,.c 0 0x110001020300800801 0x10411000001b01004002 0x100000001841800083),(11,.c 0 0x1a401001001800008803 0x8501400000340900000 0x10000400021b00808083)]),(18,.s 0 0xe010400001201040012 0x1051100100100500c821 0x1004010002400488b3 [(71,.c 0 0x2010401000303040821 0x110400001340008012 0x28000010010000488b3),(25,.ds 0x24f528ca [(32,.ds 0x104 [(36,.c 0 0x2100201021002000801 0x8001102044032 0x2100208000140040083)])]),(41,.ds 0x14a [(75,.dc 0x14d418f308c06),(73,.dc 0x24f4990425c7e),(32,.ds 0x106 [(4,.s 0 0x14400000000105040802 0x410000001144008011 0x14010000021000048083 [(68,.dc 0x227)])])]),(32,.ds 0x106 [(4,.ds 0x9863188607678f335023 [(57,.ds 0x262 [(70,.dc 0x234)])])])]),(4,.s 0 0x4410808000107600000 0x10410000001940208013 0x14800808021802008083 [(75,.dc 0x9762366586528a31683e09c06),(20,.c 0 0x14000000001902108003 0x2010001000140100810 0x12810001021800008883),(48,.ds 0x257765996187e [(11,.dc 0x3505a)]),(11,.dc 0x3505a)]),(1,.s 0 0x10401001b03208002 0x8d11400000344304000 0x8c0100002180500c082 [(5,.s 0 0xc10000020304608002 0xa510400001901300020 0xa000400021a41008082 [(25,.c 0 0x10401020302400082 0x2110400001b40100020 0x2c000000018004000a2),(48,.dc 0x966077459e60d1e2907f)]),(22,.ds 0x2c85a [(25,.dc 0x233885e367d1f3d4cf2d873),(73,.dc 0x24f8cde33d473),(48,.dc 0x60cf5)]),(73,.ds 0x9285a [(25,.ds 0x926336794a49cf5 [(11,.dc 0x93e397851f418cc)])]),(11,.ds 0x5a [(25,.c 0 0x401021302000802 0x500008001802100000 0x408000b40000082)])]),(35,.ds 0x11e [(68,.c 0 0x110600000301608820 0x4010c08000b06204000 0x4100a080008420080a0),(48,.ds 0x6087e [(75,.dc 0x25f6191f3d4b22aca3),(74,.ds 0x251 [(57,.dc 0x94a3481dd760cf5350b229076)])]),(15,.dc 0x9287e)]),(15,.ds 0x9287e [(36,.s 0 0x1480140002130040c000 0x2500401000304300821 0x1290100100104000c8a1 [(75,.dc 0x97e23619272b05a0ac06)])]),(36,.s 0 0xc800400021302600000 0x12501401000304204821 0xe1000010010420008a1 [(24,.dc 0x251738c6),(20,.c 0 0x6000401020302000821 0x18801400001340104000 0x1a8010010010000048a1)])]
private def c15a_83 : Cert := .s 0 0x18011401001b02804000 0x10402140700108030 0x1880100616180000c090 [(74,.ds 0x5545f09807 [(57,.s 0 0x401040012180000c010 0x10401101310120800 0x400091010c890 [(0,.c 0 0x10400101b00028801 0x10600000310104010 0x204021810128081)]),(28,.ds 0xe7 [(44,.c 0 0x4000001120000920081 0x8100a00100030 0x8000090008108240a1),(17,.dc 0x1e75288e1dc5a09c06)]),(17,.c 0 0x5121c00120001 0x11400100700104830 0x810400041b00020881)]),(73,.s 0 0x2010000100302820800 0x11002001f0010c030 0x80100406180282c0b0 [(28,.ds 0x798e633cbf23c760b826 [(35,.ds 0 [(23,.ds 0x2e80f [(44,.dc 0x164),(11,.dc 0x5e)]),(1,.ds 0x1e3450a61cc2b08c0e [(64,.dc 0)])]),(1,.ds 0xac0e [(60,.dc 0x1e3490a6),(14,.dc 0x1645494e4910e394ba1d43e)])]),(1,.s 0 0x2000000101d00108802 0x1000000702924030 0x800004061a02828082 [(64,.ds 0x8111f430ba2987f [(34,.c 0 0x800000020c0010c002 0x8000402920010 0x8020802808082)])])]),(11,.s 0 0x1401000312800800 0x10001402001e00108003 0x10800004061910008883 [(75,.ds 0x25c09c06 [(33,.dc 0x1244750f2fc8f1f85a0fc0e),(17,.dc 0x5288f1680e)]),(17,.dc 0x26675d945288f1682703806),(4,.c 0 0x10000001001d02900003 0x2000510108810 0x10800004061810008883)]),(0,.ds 0x1e762d5539c8e1f8770bc06 [(75,.ds 0x25a [(44,.dc 0x5910b41cbf2908b0b823),(23,.dc 0x2fc2e)]),(44,.ds 0x588ce [(23,.dc 0x47ce62f87f)])]),(1,.ds 0x15539c0f [(44,.s 0 0x1100112900002 0x1000100a0012c030 0x80100002091000c0a2 [(58,.dc 0x1d6478e7),(75,.ds 0x25a60c27 [(23,.ds 0x975825391d438e728c3e [(32,.dc 0x107)])])]),(17,.s 0 0x8010400000310104002 0x11401001a00020030 0x8010040619101000b2 [(34,.dc 0x23a81dd64991e450e729026)])]),(17,.s 0 0x18010402100500104000 0x11401001b00020030 0x801006161c001000b0 [(28,.c 0 0x18811404101010004030 0x10403101600120080 0x1001060a100200b0)]),(28,.s 0 0x10e09101402800020 0x10402101010104010 0x800a0c0604100040b0 [(33,.c 0 0x10002140202800080 0x18010000001a00100020 0x18800002141810004080),(35,.c 0 0x1000020f100400900080 0x8001800100c02104030 0x8800a08000812800080)])]
private def c15a_84 : Cert := .s 0 0x410000001906e28010 0x12510003000500200001 0x12900005061802028091 [(75,.s 0 0x8000002141110c40000 0x8100001001000228811 0x100001020110c48881 [(34,.ds 0x6091639cba [(35,.c 0 0x10001000000e20881 0x110000000410208012 0x8000001000810828093),(64,.ds 0x207 [(68,.dc 0x88e0167d17398b225c7e0980e),(1,.dc 0x8059f60d17398b225c7e0980e)]),(1,.ds 0xf [(68,.ds 0x898b225c7e [(11,.dc 0x5a)]),(11,.ds 0x5a [(23,.dc 0x44cbf0980e)])])]),(35,.ds 0x22647cb2 [(48,.c 0 0x10000100110608802 0x10001000100a20090 0x8000001000810828082),(64,.c 0 0x10000000110c08003 0x1000a000100020090 0x800000a000810008083),(1,.dc 0x1680f)]),(64,.ds 0x25a8118b5548f [(1,.dc 0x88d83410bf2dc9722c7e0980e)]),(1,.c 0 0x8000000101010408812 0x8000009001100a60000 0x8060110848092)]),(74,.ds 0x22325c5f [(44,.s 0 0x400000100115c40000 0x500201000004228011 0x900201020110c48081 [(35,.dc 0x88dce60d1f410b22b08f09c06)]),(57,.ds 0x73d8339cc2 [(18,.ds 0x1273989622c7f [(11,.dc 0x3505a)]),(11,.dc 0x3505a)]),(24,.ds 0xc22fc5a [(28,.ds 0xe7 [(48,.c 0 0x10001001801840800 0x10000041401220090 0xc00000040c10040880)])]),(28,.ds 0xe7 [(48,.ds 0x183 [(34,.s 0 0x1000414c00800 0x4000008000c00260010 0x4800008000814c40080 [(36,.dc 0x25166527)])])])]),(44,.ds 0x263588d3308bf [(18,.c 0 0x12400000100115040003 0x500001000006028010 0x10900001020112068083),(1,.ds 0x22c0e [(25,.c 0 0x9020902000002 0x100100400090 0xc00008100810400082),(28,.dc 0x24a8fe2360d1d398d42dc3f)]),(28,.ds 0x18339cd4 [(73,.dc 0x928b7)])]),(24,.ds 0x9898a6090739cc622c5f08c0e [(23,.ds 0xbf [(34,.c 0 0x10001000411800801 0x10500000001c01000012 0x10000021810000893),(11,.c 0 0x500000000111800801 0x10400007001800000012 0x100000021910800093)]),(34,.c 0 0x10001021801040803 0x10008001401220090 0x800008000c10040083),(18,.c 0 0x10010001021111040803 0x1000a041001020090 0x10c0000e040110040083)]),(1,.ds 0x88c9717c0e [(25,.c 0 0x2410001000110440802 0x510000001c02000010 0x800004061912440092),(17,.c 0 0x2410001000110440802 0x510000001c00020010 0x800004061910460092),(28,.ds 0xe6 [(35,.dc 0x24a608e735cbf2dc5a),(36,.dc 0x24a608e7350bf2dc5a)])]),(18,.ds 0x26225c5f [(68,.c 0 0x10006041016008800 0x8001506060010 0x810008020510048880),(28,.s 0 0x12410001000010040801 0x410006001402020010 0x10800000061012060091 [(26,.dc 0x81cd4)])]),(28,.ds 0xe7 [(48,.c 0 0xa09001402000880 0x800800001016e20010 0x800208040c14c00080),(73,.dc 0x24a81cd42dc5f),(11,.ds 0x5f [(76,.dc 0x49d1f450e6328b62ac8b17823)])]),(11,.ds 0x5f [(76,.dc 0x98d4a450bf2bc5a)])]
private def c15a_85 : Cert := .s 0 0xa010400101111440002 0x411405101206a24000 0x800001060312e60082 [(34,.s 0 0xa000001021007400882 0x8100008001407a40000 0xc00008020010e44082 [(17,.c 0 0x10008021801440802 0x110001001401020080 0xc00008000c10044082),(15,.s 0 0x10401021800208802 0x110400000404e00080 0x8c00000001804c0c082 [(18,.c 0 0x840000000100400c802 0x8500009000404040000 0x800008021400048082),(73,.dc 0x2338059f450d32c8af1cc3d)]),(35,.ds 0x11f [(21,.dc 0x97e49885d767983450c22c8ab),(23,.dc 0x9259e61d1e1c83f)])]),(5,.s 0 0x8000008001807c40002 0x8100001001213228020 0x90000c0608100480a2 [(70,.s 0 0x2400000100111440002 0x400001001802028020 0x61912468082 [(23,.ds 0x8c5d46798259d1e4310431cba [(28,.dc 0x8d5995914e4911f438e53103e)]),(33,.ds 0x2355490c3943e [(18,.c 0 0x2000000141013008002 0x8001202060020 0x80000100480a2)]),(58,.ds 0x758b2 [(28,.dc 0x8c5d467d8259124328b622c2f)])]),(44,.ds 0x588d4 [(23,.c 0 0x100311008002 0x1000090003008000a0 0x8020810808082),(32,.dc 0x22147d06)]),(32,.ds 0x106 [(35,.ds 0x11f [(68,.dc 0x9762381199410ca31cb62b03e)])])]),(15,.ds 0x589264790c410b72b0971f85a [(75,.ds 0x25988dcf67d8355cb2 [(18,.dc 0x97dc966555)]),(48,.dc 0xb2),(68,.dc 0x67cb2)]),(11,.ds 0x9705a [(35,.s 0 0xa401404000805000802 0x8c01005000314e20000 0x800400000911c00082 [(25,.c 0 0x2000001000312400802 0x501400000a02000000 0x801404000910400082),(68,.dc 0x8f5d46799535cc2)]),(68,.c 0 0x8001107440802 0x100200001216a20000 0x90020c060110840082)]),(35,.ds 0x89d954790c410ac [(22,.s 0 0xc08100100400082 0x401c05000302224000 0x8000009000a02220082 [(64,.ds 0x204 [(59,.c 0 0x10004000010404002 0x10809000a00020000 0x808000810400082),(28,.c 0 0x8001004000212400002 0x10120d000200020080 0x208000810404082)]),(28,.c 0 0x8001c04100000400082 0x8001c09000a02220000 0x400008000812404082)]),(44,.ds 0x162 [(75,.dc 0x25c60d0b41ce72ac8b),(28,.c 0 0x408100007800082 0x1c01100a01220000 0xc01808000810004082)]),(28,.s 0 0x40100c000006800082 0xa401405000a05220000 0xa800408000811004082 [(64,.s 0 0x10400000a03800002 0x911001000214024000 0x801404000815004082 [(75,.dc 0x968bf),(73,.dc 0x24f8f5e364d1f398d223c73)])])]),(68,.ds 0x227 [(21,.dc 0x23a8859f6490b31072),(33,.dc 0x42cd231072)])]
private def c15a_86 : Cert := .ds 0x25c7e [(57,.ds 0x95dc963c5a [(75,.c 0 0x8010002101010008801 0x8000009001300060000 0x10008020110048881),(36,.s 0 0x12000401001303040800 0x50020000101700c001 0x100604020310048881 [(49,.ds 0x18a [(73,.ds 0x8ddc962cd41dc5a [(17,.dc 0x8f)]),(17,.c 0 0x400021111040801 0x40a001201020080 0x40000a000110044081)]),(17,.c 0 0x4000400021111040801 0x609001201020080 0x40020c000110044881)]),(28,.s 0 0x2010400100203040801 0x10510401000214024000 0x12400004120014044881 [(49,.ds 0x18a [(25,.dc 0x926338859f63d4a39873)]),(74,.ds 0x252 [(24,.dc 0x23565d6453d0f394c41d43f)])])]),(11,.ds 0x5a [(49,.ds 0x24a7658f [(28,.ds 0x1d1398cc [(17,.dc 0x97231885e4771d44910b2588b),(36,.ds 0x124 [(33,.dc 0x10b)])]),(36,.ds 0x126 [(68,.dc 0x25c791d76658b4910f41cd4)])]),(28,.s 0 0x6000808001407040000 0x100001001217020801 0x10080c060410040881 [(58,.ds 0x750ca [(26,.dc 0x944d2)])]),(36,.dc 0x25c929d96652443d07)]),(36,.ds 0x124 [(33,.s 0 0x1c00080a001007040020 0x8000000001217028001 0x8008080400100480a1 [(14,.ds 0x77 [(0,.c 0 0x2041203028001 0x210044000 0x1012068081)]),(73,.dc 0x237)]),(32,.ds 0x107 [(5,.c 0 0x8400000001107028001 0x440000b000100040020 0x480000e061000068081)]),(28,.s 0 0x16000000001017040021 0x10000b041407020080 0x8c0000e0404100440a1 [(41,.s 0 0xe000400021403040021 0x18501400001015024000 0x124010000004140440a1 [(49,.c 0 0x2000000021007040021 0x10000a001007020080 0x240000a0000100440a1)])])]),(28,.ds 0xe6 [(48,.c 0 0x8011400100407040020 0x410401100010024000 0xc010000404100440a0),(25,.c 0 0x2010400120002040021 0x1140e140600000080 0x280000a0400100440a1),(17,.s 0 0x1a011400000210044020 0x110402100601020000 0x8010061604110440a0 [(70,.dc 0x93a37629625491642ce731006),(0,.c 0 0x10406140011040001 0x114000206010200a0 0x8800000020210064081)])])]
private def c15a_87 : Cert := .ds 0x11f [(34,.s 0 0x1ac10400000805204800 0x510001000402228001 0x2100401000803028881 [(23,.c 0 0x10401000801008801 0x110408000401800080 0x40000800081080c081),(22,.c 0 0x10400000802628801 0x110409000400200080 0x400008000c1202c081),(28,.c 0 0x10400000807200801 0x110409000400220080 0xc00008000c10004881)]),(57,.s 0 0xe010402100b01600000 0x1051040500030622c001 0xe100001000802028081 [(11,.ds 0x5a [(49,.ds 0x2498859f63cce2ac8e1f806 [(75,.dc 0x97e266658a47ce622c5e),(28,.dc 0x93e2675d996291f398cc23c5e)]),(28,.s 0 0x500200000015600801 0x4400009000a06220000 0x410020c000812000081 [(76,.dc 0x1d4)])]),(28,.ds 0x9665792626745ce67d1f39806 [(48,.c 0 0x410400100015404000 0xc010401100802220000 0xc400000000812004080),(17,.ds 0x9464f75d99 [(75,.dc 0x97dc942c8b)])])]),(11,.ds 0x5a [(15,.s 0 0x402000b00608800 0x12501401000304a00001 0x2900005000800808881 [(75,.dc 0x88d9f63d832e806)]),(49,.s 0 0xa401402000805400800 0x8501000000206a20001 0x2900400000803820881 [(32,.c 0 0x2100000000105e20801 0xa000906200000 0x2100008000802820081),(28,.ds 0x39c8b [(25,.dc 0x8cde3430cc)])]),(28,.s 0 0x100400000015c00801 0x4000c09000a03220000 0x410080c000812000881 [(73,.dc 0x24a350b6)])]),(15,.ds 0x7e [(23,.c 0 0x2110401000300808021 0x10411406100300004080 0x81000021008000080a1)]),(28,.ds 0xe6 [(25,.c 0 0x10001006100200400081 0x10100d000a02000020 0x10c00008000812004081),(48,.c 0 0x410000100005e20080 0x8411401000800200020 0x8801400000814824080),(17,.ds 0x93dd975d9923c2e [(75,.dc 0x97e233948e0f82b)])])]
private def c15a_88 : Cert := .s 0 0x110403100303e20001 0x10411e0c000704204020 0x900a090604028200a1 [(2,c15a_77),(56,c15a_78),(31,c15a_80),(69,c15a_81),(30,c15a_82),(20,c15a_83),(4,c15a_84),(1,c15a_85),(18,c15a_86),(35,c15a_87),(15,.ds 0x1f85e [(23,.ds 0x182598ba [(49,.ds 0x929d963c2e [(36,.ds 0x97de76658b49c77 [(70,.dc 0x8d1d74990f41c5f)])]),(36,.dc 0x25f93dd975d99619274502e)]),(36,.ds 0x97e5293dd975dc9665274502e [(21,.ds 0 [(34,.dc 0x25c945d461d4a491162bc5a)])])]),(11,.ds 0x5a [(49,.ds 0x939d97259949cd733cbf23c5e [(75,.dc 0x971cf4910b418e62ac8b),(28,.dc 0x24f75ce634ccc)]),(28,.s 0 0x8100600001011400801 0x18401405001206a20000 0x900201060212a20081 [(73,.c 0 0x2000000001016c00800 0xa08001606220000 0xa0c060410c00080),(34,.dc 0x99a3688d1335807)]),(36,.s 0 0xa100600001401400801 0x18401401001206a20000 0x2900205060602a20081 [(32,.c 0 0xe000001021003e20001 0x18501004001107000800 0x2900001040100a20881)])]),(28,.s 0 0x8100602101011400021 0x18401405001207a24000 0x900201060212a200a1 [(34,.c 0 0x910401021003c00001 0x10408001405220080 0x500009000412804081),(73,.ds 0x92a04724b6 [(49,.s 0 0xc01002001016404000 0xa08001202220020 0xc01a080200140040a0 [(23,.dc 0x93e0678dd966527430bf1cc2b)])]),(64,.ds 0x204 [(75,.dc 0x223819c960c2b)])]),(36,.s 0 0xa100602001401400021 0x18401401001207a24000 0x2900205060602a200a1 [(32,.dc 0x18641ccc)])]
private def c15a_89 : Cert := .s 0 0x11c08800081018004c04 0x2088020a1880010002 0x10c000040608d8004086 [(44,.s 0 0x2000001100010844410 0x10200000100880010007 0x10800000020890044497 [(70,.ds 0x24f8d1875891e3f8bf25c0e [(33,.c 0 0x800000800840403 0x800100200010080 0x400000100810050083),(4,.ds 0x928e721823 [(48,.dc 0x235609643fce52e89621c3f)]),(28,.ds 0x9291f3fcbe2585703c06 [(48,.dc 0x233609642e8871580e)])]),(33,.c 0 0x8800000800840403 0x208800100200210080 0x800000100810054087),(21,.ds 0xae [(14,.c 0 0x2000000100880200003 0x1020000210080 0x1020890004083)])]),(48,.ds 0x24160857 [(21,.c 0 0x1000000001880014c06 0x1001058200014 0x8000000408d8010092),(23,.s 0 0x8801001880804c00 0x208800001058010010 0x8d8004c94 [(1,.dc 0x3d40f)]),(18,.ds 0x25c27 [(31,.c 0 0x200800001080014c02 0x801001058040010 0xa000000000d8050096)]),(4,.dc 0x8f6318b9f955cf321c230540e)]),(68,.s 0 0x1000000080258244c10 0x2081a00210006 0x800004061858040096 [(23,.ds 0xbe [(30,.c 0 0x1000000081800810406 0x1010000020280004814 0x10000021ac0010882),(31,.c 0 0x800081080014c02 0x100802081018800010 0x100004000098810086),(64,.dc 0x204568ba1dc0e)]),(31,.s 0 0x1000000081080014c02 0x6081058240010 0x800000000098250096 [(64,.dc 0x20456877)]),(64,.c 0 0x100040a0a00040412 0x810002000218014004 0x800000040858044496)]),(33,.s 0 0x8800001200a44c00 0x208802001018010007 0x40258a40087 [(64,.s 0 0x2010000040a00840402 0x10810002000218014004 0x10800000000858044486 [(0,.dc 0x14806)]),(35,.s 0 0x1000000000a00200c03 0x10e00002000218214004 0x10c00000000858004087 [(23,.ds 0xba [(72,.dc 0x24a91d1f398de),(11,.ds 0x9285e [(1,.dc 0xf)]),(73,.dc 0x92856)]),(73,.ds 0x24e [(1,.dc 0x2497f1dc42cab21872)])]),(73,.ds 0x90a3f8dc77 [(1,.ds 0x24f906398c4bf2bc971c80e [(28,.c 0 0x2000800041000810002 0x800001210244c00 0x800000000010054c82)])])]),(0,.c 0 0x1008800081018a44c01 0x88020818c0010010 0x800004060898a50081),(21,.s 0 0x1008800081880010c02 0x10808800081018204014 0x108000040408d8014086 [(41,.ds 0x6394d [(30,.dc 0x9854f3ccaf1c815)]),(49,.dc 0x8f58b47cff398de2b8871c815)]),(23,.ds 0xba [(72,.dc 0x24a90426),(11,.dc 0x9864a8c629534f321c5f08c0e),(4,.dc 0x92a318a54d3cc8708c0e)]),(4,.c 0 0x12000800081880000806 0x200802081058050010 0x108000040608d8040096),(18,.ds 0x986418e63181c961c80e [(73,.ds 0x24f [(41,.dc 0x201534f7)])])]
private def c15a_90 : Cert := .ds 0x8b995554f5398de1dc5f0f426 [(44,.ds 0x23d745645350e418fe2e827 [(60,.s 0 0x8000100982000400 0x2208001000100850001 0x2000001020882840481 [(28,.ds 0x928e7 [(48,.c 0 0x1001100012840000 0x200000100880010400 0x1000000890040480)])]),(2,.s 0 0x2000400120b82000000 0x400000310850430 0x20892840494 [(48,.ds 0x1ff7458259107328960b826 [(31,.dc 0xff398ba)]),(63,.ds 0x7f1d1 [(33,.dc 0x8adf947ce6330be2582f)])]),(0,.ds 0x96a3a8add43fccf2f8961c806 [(4,.dc 0x8f4ca21c23),(33,.c 0 0x8000000000802840421 0x8200000100200010080 0x8000001008100540a1),(5,.s 0 0x8000100982000001 0x8000000110850420 0x800000020892840481 [(75,.ds 0x97107 [(63,.dc 0x1ff)])])]),(28,.ds 0xe7 [(35,.ds 0x8adfe3982e [(33,.dc 0x25f92a295890c330be1582b)]),(63,.s 0 0xa000400100010044030 0x8200401000202810000 0x8000010202128440b0 [(31,.dc 0x259925ff74582590ff328ba)])]),(63,.ds 0x1d4 [(75,.c 0 0x8001100100840010 0x80000203800100a0 0x8000000120a80040090),(73,.c 0 0x2008000100302840000 0x8000000882014030 0x800000020b80850080)])]),(2,.s 0 0x1081382800804 0x1458050034 0x603d8040890 [(35,.ds 0x11e41056 [(33,.c 0 0x25a800400 0x2200000000a00010820 0x20000000008580008a4),(63,.c 0 0x800100055a800000 0x208000000d00010830 0x8580108a4),(73,.dc 0x93852)]),(10,.ds 0x8b852 [(48,.c 0 0x101a840404 0x1001580010024 0x405d8850080)]),(63,.ds 0x929fe410ce2f85a [(33,.dc 0x7fd57430e6378cc25815),(31,.dc 0x3d4bf)]),(73,.ds 0x22e [(11,.ds 0x5a [(43,.c 0 0x2000000080112840800 0xc04c2010010 0x40590850084),(23,.dc 0x14a3d4bf),(25,.c 0 0x2101a040804 0x200000001782010010 0x405d8050084)])])]),(31,.s 0 0x1208000081082010c00 0x900008101a844031 0x2000040000d8850081 [(71,.ds 0x8f4f7 [(48,.c 0 0x401001018040830 0x208400001082010400 0x80000000da0404b0)]),(48,.c 0 0x800100101a844030 0x1208000001080010c00 0x10000000000d8044cb0)]),(36,.ds 0x4910e41ce7 [(23,.ds 0x928ba [(41,.ds 0x14d [(30,.s 0 0x1000000020100800c20 0x1201000001100014010 0x10000210400048b0 [(0,.dc 0x7)]),(0,.c 0 0x9000400001110804c01 0x8001400001400010030 0x20510810081)]),(0,.c 0 0x9000000001110804c01 0x8001000001600010030 0x40005508100a1)]),(73,.ds 0x928cc [(41,.c 0 0x1000000020512044c00 0x201000001500010030 0x1001000001050044cb0)]),(0,.s 0 0x9001400001050044c01 0x8001400001602010030 0x800004060252040091 [(32,.c 0 0x1002044c21 0x200000001142010010 0x2000040601000500a1)])]),(23,.ds 0xba [(41,.ds 0x92a447f1d1534f739cdf15807 [(14,.dc 0x9262b53d143d4e6378be1c806),(11,.dc 0x8bd143cce6378be21c5a08c06)]),(73,.dc 0x24f8ade6450761482e),(63,.s 0 0x8001000d00804820 0x208000000518010001 0x40008580048a1 [(33,.c 0 0x208804881 0x8000000250010020 0x8008000000858800081),(4,.dc 0x47ce6378be21c5a08c06)]),(0,.ds 0x14807 [(14,.dc 0x2297451d450f639c750f806)])]),(63,.s 0 0x8001020702004800 0x209000000518050030 0x100506025a0400b0 [(71,.c 0 0x800100055a040001 0x208000000f00010830 0x8000000008580508a1),(35,.ds 0x6091e1dc06 [(33,.c 0 0x200000000024a000881 0x200000000212010020 0x8200000000858004081)]),(0,.ds 0x14a1dc06 [(33,.dc 0x43ce6378cc1c82e)])]),(73,.s 0 0x2000000080f02040c20 0x200000000718014010 0x20000040408580448b0 [(41,.dc 0x926427994f398de33c7216826)]),(0,.ds 0x7 [(14,.dc 0x2297451425806),(10,.dc 0x25f8f62979d4d3d89614806)])]
private def c15a_91 : Cert := .ds 0x23d [(60,.s 0 0x10000181182810c00 0x1002181058040000 0x11000060198050880 [(35,.s 0 0x4000000180802200c02 0x10000208001aa10000 0x4100000000858800482 [(64,.dc 0x8115a410ca),(32,.ds 0x107 [(27,.dc 0x10433c52)])]),(21,.ds 0x252628ab [(30,.dc 0x2577915f53cf51680e),(1,.dc 0x1680e)]),(74,.c 0 0x4010000181018840400 0x1100001011c0010800 0x60198850880),(1,.c 0 0x1000018101a840402 0x1100001011c0010800 0x60198050882)]),(72,.ds 0x8998f5554d398de2e83d [(31,.c 0 0x4000002001082010082 0x10040000100aa40030 0x4000000d8a50092),(35,.dc 0x95a2762d1e3d4e737c2f0980e),(36,.ds 0x127 [(49,.dc 0x90a2162ccf2fc960b826),(18,.c 0 0x4000400021202040012 0x1000000001510010020 0x1000400040350040092)])]),(75,.s 0 0x10000180348a40410 0x110002000710210820 0x1000001600580408b0 [(31,.s 0 0x110000181080800c00 0x10000101018050032 0x1000000000d8040892 [(21,.ds 0x18a570af [(1,.dc 0x22359d27394ac2185a0f80e)]),(49,.dc 0x62c2f)]),(35,.ds 0x11e3d40e [(44,.dc 0x588bf1582b),(27,.dc 0x976216391d37cbf1683e0ac27)]),(36,.ds 0x4980e [(30,.c 0 0x8000000021000000c12 0x8000000001300a50020 0x340a40492),(18,.dc 0x25c8858a549244390715c2b)]),(1,.ds 0xe [(44,.dc 0x588bf1582b),(30,.dc 0x2233cc87)])]),(31,.s 0 0x10000181082810c00 0x100000181058044030 0x8100040000980548b4 [(49,.ds 0x89a0162c83 [(21,.c 0 0x400081008204c20 0x402000080210090 0x8000000810980100a4)]),(21,.ds 0x95a273dcab1c85a08c0e [(5,.ds 0 [(30,.c 0 0x4000400080080200406 0x800400001000210020 0x8000000010c0000086)])]),(1,.ds 0x8040e [(11,.dc 0xcc2fc5a)]),(74,.dc 0x7515a)]),(11,.s 0 0x40004000a1302040804 0x2001418a10014 0x404040358a40890 [(71,.s 0 0x8025a240800 0x402081e02210012 0x800400001858040092 [(32,.ds 0x9595e4990433897 [(30,.dc 0x95d5c49d063cccc2588708c0e)]),(74,.dc 0x25788dd13ccae21c26)]),(35,.ds 0x47904 [(33,.dc 0x94627430cc2b05a0580e),(1,.dc 0xba2b00f)]),(1,.c 0 0x4000a120a200812 0x80712a50000 0x404041158840092)]),(27,.s 0 0x1040000030aa00486 0x10402000f00254030 0x8000040608080440b6 [(74,.dc 0x2575494f258760f42b09815)]),(23,.ds 0x1272e852 [(41,.ds 0x14f [(4,.c 0 0x4010000121110000006 0x10002101400810010 0x150800096),(36,.ds 0x124 [(32,.dc 0x9598f535263dc861cc3d0500e)])])]),(36,.ds 0x94a3e65555498f539c760f416 [(49,.dc 0x23d62d27398961582f09815)])]
private def c15a_92 : Cert := .s 0 0x1000900100051a844004 0x4008000000d80010032 0x14801004060898054086 [(33,.s 0 0x18808000000802014820 0x800000021aa40001 0x40858a508a1 [(2,.c 0 0x200000014021aa40000 0x2000a42210820 0x8188508a4),(49,.c 0 0x880000000021aa44001 0x2000002000a02210820 0x20000000008188408a1),(44,.c 0 0x12000000100212240003 0x800000000202a100a0 0x18800000000810844083),(1,.s 0 0x880000000021a204002 0x2000000000a02250820 0x20000000408580408a2 [(23,.ds 0x24a2e877 [(75,.dc 0x25c42c87)])])]),(49,.s 0 0x9000020118044830 0x8002000102a10001 0x80100000001aa440b5 [(31,.c 0 0x800200001aa40001 0x9000000082014830 0x800000000098a50885),(35,.ds 0x478df [(28,.dc 0x39ccc)])]),(44,.s 0 0x4008400120182000002 0x2000401100000a50021 0x2008001000180a40087 [(14,.ds 0x25153472 [(25,.ds 0x2497fdd14790739cce03c06 [(48,.c 0 0x401100112040002 0x400100880014000 0x990044082),(18,.dc 0x418ff398cf2580e)]),(35,.c 0 0x2000401000900a00003 0x400100100210080 0x100810004083),(28,.dc 0x7e5d76094a394750f806)]),(4,.ds 0x946498f58239c27 [(0,.c 0 0xc000000100112a40001 0x100880010010 0x800000020990a50081),(35,.dc 0x1ff479072e8ab21823)]),(35,.ds 0x99a5692a3d7f1d15891e410cf [(28,.ds 0x39ccc [(48,.dc 0x7fd832b086)])]),(28,.ds 0xe6 [(31,.ds 0x26696a3d7e4e50f806 [(60,.c 0 0x2008000100012a40001 0x4008001000082010002 0x4000000000090a50083)])])]),(30,.ds 0xf3 [(0,.ds 0x7845e0b806 [(14,.dc 0x106330be2b872),(21,.c 0 0x8800400020180200001 0x8001400000800010830 0x9c0210881)]),(5,.ds 0x99e5f9464e7e5d63d8ac20c17 [(1,.dc 0x9664a8e5fc53d1e3d4cf2bc0e)]),(21,.c 0 0x401020980210802 0x9400000140204010 0x8080000008c0010086),(11,.ds 0x5a [(23,.dc 0x261939e17594a2f815),(25,.dc 0x11e41ccc)])]),(0,.dc 0x252784be2b87317c06),(11,.ds 0x2ac5a [(23,.dc 0x98de3528be09815),(25,.dc 0x78d4a17c0e)]),(21,.ds 0xab [(5,.dc 0x25f93df975192528ac20c0e)])]
private def c15a_93 : Cert := .s 0 0x201000018130aa00400 0x10002000f00254030 0x20000041418480440b0 [(2,.s 0 0x21c1002a00404 0x1458050034 0xa005aa40490 [(31,.ds 0xfe3d4bf [(11,.c 0 0x8101aa40800 0x20810c2010010 0x98a50084),(43,.c 0 0x10002080042a40000 0x100000000802100b0 0x20000d0050084)]),(33,.ds 0x47d0c3d8e6378cc2b05f15c15 [(23,.ds 0 [(30,.dc 0x11e43cf52e85e15814),(36,.dc 0x498e7)]),(36,.dc 0x18b555273d496168520bc16)]),(35,.s 0 0x2010000080902a00c20 0x10002100548210010 0x20000001008480008b4 [(28,.dc 0x16439caf)]),(11,.c 0 0xa101aa40810 0x2081502010004 0x40158a40094),(32,.c 0 0x10002180142a40410 0x10000001108210024 0x2161048040094)]),(41,.ds 0x534e7 [(11,.c 0 0x2000000001102010802 0x200145aa40010 0x20118a50092),(30,.dc 0x24f3dc861cc2b08c0e),(1,.ds 0xac0f [(14,.c 0 0x10000101110044002 0x1000010140aa10000 0x2011aa40082)])]),(31,.ds 0x81964571243f8e737cae [(11,.dc 0x24a3cccc2fcaf2185a08c0e),(1,.ds 0xac0f [(14,.dc 0x249804bf2bc861cc0e)])]),(11,.ds 0x9295c54927418e6330961780f [(27,.dc 0x5551e410df33cbf2bc5a0980e)]),(28,.ds 0xe7 [(35,.s 0 0x2000006180602a00080 0x80a02210432 0x6100c10004492 [(64,.c 0 0x6080602810482 0x1004000e00004030 0x800002000810010082)]),(1,.ds 0xac0f [(14,.c 0 0x181010044002 0x181602a10000 0x40212a40082)])]),(1,.ds 0xac0f [(14,.ds 0x24f8051e450df2bc861cc0e [(44,.dc 0x59cac)])])]
private def c15a_94 : Cert := .s 0 0x104071e0342200080 0x4010400000f00250432 0x4000006140850044496 [(59,c15a_89),(69,c15a_90),(68,c15a_91),(63,c15a_92),(73,c15a_93),(11,.s 0 0x10a0f82010800 0x2000718a40011 0x40408d8a50881 [(2,.ds 0x12444d0e4188309c14 [(35,.c 0 0x40108035aa00010 0x402000f00210800 0x858000894),(74,.ds 0 [(58,.c 0 0x4010a1008a40800 0xc14c0010080 0x400040098a50084)])]),(1,.s 0 0x40108031aa40012 0x400020f80210800 0x40608d8040892 [(36,.ds 0x14a49ccf2fc5a [(31,.c 0 0x1001082010882 0x1052a40010 0xc00004000090a50082)])]),(58,.ds 0x1d449113 [(74,.ds 0x252 [(48,.dc 0x95d1f3fce6378be2b89620c5a)])]),(74,.ds 0x252 [(48,.ds 0x60c27 [(36,.c 0 0x1001001110a40800 0x10000414c0010090 0xc00000040590a50080)]),(36,.ds 0x12442d06 [(34,.dc 0x25749ce62f8ae2588716806)])]),(36,.ds 0x4911642d063305a [(49,.dc 0x6294d3fce62f8ae2588717c06)])]),(31,.s 0 0x10401181082800007 0x10400101010054430 0x40000d0044497 [(49,.dc 0x62cdf2b8520bc15),(27,.s 0 0x401040000000aa40412 0x104000000802100a1 0xcc00004000088044097 [(48,.dc 0x966478d1d16087715c3d)]),(21,.ds 0xaf [(14,.dc 0x18757ce51c83e),(74,.ds 0x252 [(48,.ds 0x25191e3f79cae15817 [(4,.dc 0xe52ac860f823)])])]),(74,.ds 0x256218731482305c07 [(48,.dc 0x95cff3d8e62588715815)])]),(36,.ds 0x127 [(23,.ds 0xba [(0,.s 0 0x4000400001300800401 0x402000710014030 0x40210108040b1 [(30,.dc 0x95d273d8ba21c730ac23)]),(10,.s 0 0x4000402001110000406 0x401001600810020 0x5020310800086 [(30,.dc 0x99a568d1d153d26410f52e814)]),(41,.s 0 0x11401400001110804004 0x1402001440010030 0x11400002020150004094 [(1,.c 0 0x400021000800082 0x400001500014030 0x20550010082)])]),(0,.c 0 0x4000400021302200021 0x402000710254410 0x40410500444b1),(10,.c 0 0x4000402001110040406 0x401021602210020 0x5060352240086),(18,.s 0 0x401020312040006 0x402001700014030 0x40410500440b6 [(74,.c 0 0x1405021200040010 0x1c00000001510014024 0x1c01400040350044094)])]),(0,.s 0 0x40104000a0b02044410 0x10400000718a10021 0x4040858a44491 [(44,.c 0 0x4000400000312a40401 0x4001003000140b0 0x120810a50081),(49,.c 0 0x1040008031aa40401 0x104020003002140b0 0x2020818050081)]),(27,.ds 0x474df [(23,.dc 0x256648bf1583f0980e),(10,.c 0 0x10407000308240006 0x4010400000f02210420 0x400000006080a040486)]),(23,.ds 0xba [(41,.ds 0x53c52 [(4,.c 0 0x1010000120000800082 0x1010002100540010010 0x400000020510010086)])])]
private def c15a_95 : Cert := .ds 0x252 [(11,.s 0 0x60886208800 0x10000000047e240002 0x8000840608b8048086 [(49,.s 0 0x2103e240800 0x100002001086008000 0x9000800000b8248084 [(35,.c 0 0x400080802208800 0x80040200001c200004 0x80008000083c008884),(43,.dc 0x8995a3f8e72b0971f85e)]),(43,.ds 0x9595e55d1f3fc961fc0e [(28,.ds 0x6fd5c554e635c17 [(74,.dc 0x2526f55a55cd417815)])]),(36,.ds 0x124 [(21,.ds 0x899d4529163d8eb2ac7f [(31,.dc 0x89cf71f80e)]),(74,.dc 0x899d46ed93529163dcd3)]),(74,.ds 0x257 [(28,.c 0 0x400000010240800 0x100480000c84000004 0x800084060894240084)])]),(35,.ds 0x19647452 [(71,.s 0 0x4000002180802200402 0x10000008047a200020 0x48000000008380004a2 [(15,.c 0 0x4010402000800208402 0x110400180408200020 0x180868008082)]),(15,.s 0 0x10406180000208402 0x110480000c04204024 0x8008086400c486 [(27,.dc 0x94a01745bd6551e37cd414815)]),(5,.c 0 0x400000008003e200402 0x1000061000442000a0 0x86100878000086)]),(31,.ds 0x1643f8520bc0e [(30,.s 0 0x4000000000086204402 0x100000081046208020 0x48000000810800080a6 [(18,.c 0 0x80000008108600c006 0x4100000081002040420 0x40000000000c0048486)]),(49,.s 0 0x100002081082008400 0x81038244020 0x9000800000ba248084 [(26,.dc 0x34c2f)]),(15,.c 0 0x81040410108400c402 0x110400181028240020 0x800800a8248486)]),(10,.ds 0x52 [(41,.s 0 0x401040210100e200400 0x110400101450008006 0x2001e208086 [(5,.ds 0x2b [(30,.c 0 0x4000000021006008006 0x100000001004240420 0x40248486),(18,.c 0 0x4010402121002008402 0x1048010101c040020 0x20000180484a6)]),(18,.c 0 0x400000200101e040406 0x100080101446008000 0x100000120418048086)]),(15,.ds 0x2518998a591523dc7e0f42e [(1,.dc 0x8e4f5)]),(5,.ds 0x2f [(1,.c 0 0x4001e240402 0x110400101006200020 0x10404101078040082)])]),(5,.ds 0x2f [(1,.c 0 0x104001a1006008002 0x110400101038240020 0x40e0078248082),(15,.s 0 0x61c1004208020 0x410000000006c240000 0x48000800810280480a4 [(41,.dc 0x25263966529243d4af0ac14)])]),(15,.s 0 0x80000614100420c004 0x410000008044c240002 0x48000000a102804c086 [(55,.dc 0x94604751bd63964529242bc0e)])]
private def c15a_96 : Cert := .s 0 0x104031e1442000080 0x1040000103c340002 0xc00086140478044086 [(72,.s 0 0x1000400001800208003 0x402000478340020 0x618380480a3 [(48,.ds 0x246609243f8f5328af29c2b [(1,.dc 0x241)]),(31,.ds 0x94a46490fe3d4ed328af0ac07 [(1,.dc 0x24188ca7),(49,.dc 0x2418998a3acce29c06)]),(74,.dc 0x223),(25,.ds 0xce [(1,.c 0 0x6001a040002 0x100400001c02100020 0x400001878040082)])]),(63,.s 0 0x403120046240800 0x800004048620c020 0x8084861404c0048084 [(29,.ds 0x3ac72 [(1,.dc 0x8e562478ed1cc0e),(0,.s 0 0x400140486008001 0x200400100820244820 0x800000040c8004c8a1 [(49,.c 0 0x800000000886208801 0x402000006244020 0x4020008a0048881)]),(35,.c 0 0x8000000c0600c820 0x8402100420200000 0x80040210080000c8a4)]),(1,.ds 0x8e4f53780e [(44,.c 0 0x400120886008002 0x401100010244020 0x80008002089004c0a2),(35,.ds 0x8f5f964d1f44cf33287717c2f [(28,.dc 0x1bf65d1e394cc1d45a0fc2b)]),(28,.dc 0x23d744e6)]),(27,.ds 0xde [(49,.ds 0x7f1d16ed8a53d1f34c5f0b806 [(21,.dc 0x1bd2b82b)]),(35,.c 0 0x10808004000c0400c821 0x400800100040a200000 0x400008000080a0088a5),(0,.s 0 0x400800000040a240001 0x808400040400c820 0x8000000600082488a1 [(31,.c 0 0x80800400008600c801 0x840000000a240020 0x480000088248881)])]),(28,.s 0 0x402140010240821 0x14000400020886204000 0x48000840208920408a5 [(34,.dc 0x7f1d16ed82529142b85a),(48,.c 0 0x401100012044820 0x200480100884200004 0x8000800408940448a4),(69,.dc 0x7f1d16fd55534d73305a0ac16)]),(0,.s 0 0x406140800240821 0x848000008620c000 0x8080000208820488a1 [(34,.dc 0x45cca),(30,.dc 0xf334872)]),(35,.c 0 0x40010080600c820 0x8403100440200000 0x808086000c4000c8a4)]),(68,c15a_95),(11,.s 0 0x401021038240800 0x402041cc0108001 0x8000840408b8248085 [(26,.ds 0x2567455e3d4ed3500e [(28,.dc 0x95d5a5545e03c06)]),(70,.ds 0x15533c0e [(43,.c 0 0x4400000080882008003 0x400002000450040800 0x40890048883),(74,.ds 0x256 [(28,.dc 0x478fe39c97)])]),(43,.ds 0x267949d1568cc2b05e03c06 [(42,.c 0 0x80012208807 0x14000080080002340000 0x4000000040010148087)]),(1,.ds 0x2396e55553cf5328ab17c0e [(34,.c 0 0x1021802208802 0x43a340000 0x800080001838048082)]),(25,.ds 0xcf [(42,.dc 0x999d13b4cc05806)])]),(10,.s 0 0x4400000020886208402 0x400003140464300020 0x800086140cc0108486 [(76,.c 0 0x10400161882008400 0x10400101418340020 0x208fa348080),(27,.ds 0x558df2909703c07 [(49,.dc 0x62c2f),(34,.ds 0x113 [(48,.dc 0x95d82)])]),(28,.s 0 0x4000002061886000402 0x1416340021 0x4800084020890240087 [(70,.c 0 0x403101010040003 0x4000400101c82000420 0x4000000060892040483),(44,.c 0 0x1120012040021 0x4000000100884300402 0x48000800008900404a7),(48,.ds 0x60ca7 [(34,.dc 0x9492747d14398d7328ab29896)])]),(36,.s 0 0x4000400001002208407 0x403000460340020 0x6061440148087 [(26,.dc 0x1d1629243f8d4),(69,.c 0 0x800005061000040005 0x1482108424 0x810000e2048481),(31,.ds 0x490fe3d4af [(49,.dc 0x18a33815)])]),(0,.ds 0x558a425c07 [(49,.dc 0x1bf6294d3bcce14806)]),(18,.ds 0x97 [(42,.dc 0x5580f)])]),(0,.ds 0xbc06 [(49,.s 0 0x80000008101c244001 0x20a1882108000 0x800208ba248081 [(70,.c 0 0x4000a1882008001 0x402001038040020 0x8ba0480a1),(5,.ds 0x2e [(21,.dc 0x8f58a3ac2b)])]),(35,.c 0 0x10404180802208001 0xc1040000041c304020 0xc0008000087e00c081),(31,.s 0 0x80000418108600c001 0x400000181018340020 0x800000fa0480a1 [(74,.dc 0x94a398c604751b96555a34c77)]),(15,.s 0 0x810404101404044021 0x410400161000308000 0x800604600480a1 [(43,.dc 0x95e01745bb571552b0a725c7e),(27,.c 0 0x4400004060404008001 0x40000400000c344020 0x800080040408348081)])]),(35,.s 0 0x4000002180446300080 0x10000001000824308022 0x10c00086100c4000c086 [(27,.c 0 0x1440000100000e300002 0x400006000c0430c020 0x1480008000080800c0a6),(28,.ds 0x658e5 [(55,.c 0 0x10401080012200002 0x104021004003000a0 0x82100810000082)])]),(31,.ds 0x590fe0bc0e [(49,.dc 0x233805d16295c3307e1d83d),(30,.s 0 0x10c0000000008430c006 0x4400001081002300020 0x40000000810c2008086 [(18,.dc 0x2568dd5c490ff330961fc17)]),(15,.s 0 0x4000001181028040002 0x1040000010108430c004 0x14c000840000a804c086 [(5,.c 0 0x10405181080008002 0x41040010102c340020 0x8000800000a80480a6)])]),(5,.ds 0x2f [(1,.c 0 0x104001a1006008002 0x10401101038340020 0x40e0058348082),(15,.c 0 0x104071e1000008020 0x41040000106c340000 0x8000810a00680480a4)]),(15,.ds 0x7f [(29,.c 0 0x810400041000208006 0x410402100404344000 0x2101420148086),(27,.c 0 0x4000005020008340002 0x1040008204040430c000 0x4800002040408048086),(18,.c 0 0x104051a1000008006 0x410482101444044000 0x800002040440048086)])]
private def c15a_97 : Cert := .s 0 0x20000011e0447100001 0x20000000023d144030 0x20000041404580440b5 [(31,.ds 0x3f85e [(44,.s 0 0x880000010008710c400 0x2200001100001140031 0x20000810000a20484a1 [(2,.dc 0x249608ef39c15),(28,.c 0 0x2000001100003140421 0x200000100085100090 0x20000010000940440a1)]),(30,.s 0 0x9000000081087008404 0xa001001001004044835 0x20000010000c30488a1 [(71,.ds 0x8f55c3cc5a [(20,.c 0 0x2000001081002100021 0xc0108c10 0x2800000001080008ca1)]),(20,.ds 0x246790f3328a31d816 [(4,.c 0 0x2000001000080108805 0x200000081002100010 0x810c2008085)])]),(10,.c 0 0x200000100101f040005 0x200000001087108420 0x2000040000b8048485),(36,.ds 0x124 [(15,.ds 0x9287e [(20,.dc 0x22f498ff3b4731682b08c16)]),(20,.ds 0x24a330a6 [(0,.dc 0x3b47208c07)])]),(15,.ds 0x7e [(73,.c 0 0x3000000000084108800 0x100008002c144030 0x18000840800a8048084)])]),(11,.s 0 0x10a0117140800 0x200000001a25108005 0x4041950048885 [(34,.ds 0x92a2e535133b4de330a316826 [(43,.c 0 0xa000000080807040801 0x80410108010 0x2800080000810048895),(18,.dc 0x490df25c7e)]),(27,.dc 0x9294d410de33cc71682305806),(73,.ds 0x24a535043d8cf2985a09c14 [(43,.dc 0x93e2e3d4d3328a325c7e17c26)]),(4,.ds 0x23 [(29,.c 0 0x8800000041807008005 0x8000000000107140810 0x1920148885)])]),(10,.ds 0x12429c52 [(41,.ds 0x22f53513378cc28c961fc2b [(2,.s 0 0x1103008424 0x2000000100548140004 0x20000001210090480a0 [(28,.dc 0x490e631c96)]),(32,.dc 0x22b49d04328c72902f)]),(48,.s 0 0x8000001041807008400 0x800100000145d140020 0x800080040858148484 [(44,.dc 0x25a7998359107348c229057),(32,.s 0 0x20000000010f100400 0x1001904108024 0x200000041849008084 [(18,.ds 0xdf25c7e [(36,.dc 0x8ad87498ce0bc14)])])]),(35,.s 0 0x2000000100907108400 0x20000000037c100001 0x80008400085a008485 [(34,.dc 0x249450d2),(5,.ds 0x2f [(30,.dc 0x9262f43d073ccca310520b806)])]),(32,.s 0 0x1107108420 0x220000010012c140001 0x20000041410490480a1 [(2,.dc 0x24929c14)]),(15,.dc 0x9263d791bd59d523dc7e0b814)]),(35,.ds 0x47c7f [(27,.s 0 0xb00000000050c104021 0x1000000f03108010 0x280008400080b0080a5 [(48,.dc 0x1e660c26)]),(28,.c 0 0x1180413100021 0x1201000100e05104010 0x18010840008140040a5),(32,.ds 0x104 [(24,.c 0 0x5180801000005 0x1801000100101004030 0x1800080000960000085)])]),(32,.ds 0x104 [(24,.c 0 0x51a1101040005 0x200000101029004030 0x200000040168040085),(36,.ds 0x49c7f [(18,.dc 0x15525814)]),(15,.s 0 0x20000011e0104108020 0x20000000010c140015 0x50a00680480a5 [(14,.dc 0x24f8a5825995a5594a1cc06)])]),(36,.ds 0x124 [(15,.ds 0x7f [(20,.c 0 0x2000001001400108005 0x200000020620104030 0x200004061260008085),(18,.dc 0x15525814)]),(20,.ds 0xa6 [(0,.dc 0x19254926450f53b4ce29023),(73,.c 0 0x800004061402100020 0x1201000001212004014 0x10010800004701040a4)])]),(15,.ds 0x7e [(30,.dc 0x3d4961fc2e08c17),(73,.c 0 0x22000041c0204008004 0x400040c144034 0x2000000a022804c090)])]
private def d15a_0_ch0 : List (Nat × Nat × Cert) := [(74,0x4000000000000000000,c15a_7)]
private def d15a_0_ch1 : List (Nat × Nat × Cert) := [(9,0x440200200,c15a_18)]
private def d15a_0_ch2 : List (Nat × Nat × Cert) := [(73,0x2000000000000000000,c15a_29)]
private def d15a_0_ch3 : List (Nat × Nat × Cert) := [(11,0x210000000800800,c15a_37),(19,0x110080080,c15a_41)]
private def d15a_0_ch4 : List (Nat × Nat × Cert) := [(15,0x8008,c15a_42),(16,0x10010,c15a_43),(10,0x108000000400400,c15a_44),(45,0x20000200000000000,c15a_45),(1,0x2,.ds 0xfe0d80e [(17,.s 0 0x800020940081000042 0x8001c00908008060000 0x8001c20000089047042 [(72,.dc 0x244875d16a57d3086f1882f),(5,.c 0 0x8080000940009041002 0x8080000808080020060 0x800000000088060042)]),(18,.s 0 0x8880c0094000a041000 0x80818a0800087004042 0x460108089043042 [(5,.c 0 0x40094000f041002 0x10020008087000060 0x90460000088041042)]),(27,.s 0 0x9880c0080000b001002 0x8081880840086004040 0x440048089003042 [(5,.dc 0x25a865bd6b53b3482b)])]),(6,0x88040040,.ds 0x3f836 [(18,.ds 0x97 [(26,.dc 0xdf34c2f),(71,.dc 0x23d871b65f13b37c6f),(27,.ds 0x1be37c07 [(72,.dc 0x24477d3b33806)])]),(27,.ds 0xdf [(55,.dc 0x6ec2f),(72,.dc 0x911df4ecce)])])]
private def d15a_0 : D1Cert := .o 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (d15a_0_ch0 ++ (d15a_0_ch1 ++ (d15a_0_ch2 ++ (d15a_0_ch3 ++ d15a_0_ch4))))
private def d15a_1_ch0 : List (Nat × Nat × Cert) := [(12,0xc60000003003000,c15a_57)]
private def d15a_1_ch1 : List (Nat × Nat × Cert) := [(33,0x660300300,c15a_62),(16,0x30030,c15a_64),(10,0x318000000c00c00,c15a_65),(42,0x1e0001e0000000000,.s 0 0x1b418000000110008047 0x141908008410c0c4000 0xc00180c80c7 [(3,.c 0 0x130000000c00080c000b 0x101108008401408c040 0x1841000000001804804f)]),(3,0x8008,.c 0 0x180000400000c0c400b 0x1080004080088040 0x40000000009804804f),(6,0x88040040,.c 0 0x1c00004000184004047 0x4010800040080c0004 0x1980c0043),(32,0x110080080,.dc 0x10703c07),(0,0x3,.dc 0x7)]
private def d15a_1 : D1Cert := .o 0 0x1dc010840a0006386004 0x40783c0030 0x19c0108400007c044384 (d15a_1_ch0 ++ d15a_1_ch1)
private def d15a_2_ch0 : List (Nat × Nat × Cert) := [(53,0x6060000000000000,c15a_76)]
private def d15a_2_ch1 : List (Nat × Nat × Cert) := [(51,0x318000000000000,c15a_88)]
private def d15a_2_ch2 : List (Nat × Nat × Cert) := [(16,0xc30000,c15a_94),(58,0x18c00000000000000,c15a_96),(69,0x6300000000000000000,c15a_97),(27,0x88000000,.s 0 0x50f140007 0x1000f8030cc00 0x406088804cc87 [(49,.ds 0x18a35023 [(25,.ds 0x10c41ccc29c731482b [(35,.dc 0x10b410ce290770bc15)]),(5,.ds 0x2e [(2,.dc 0x29814)])]),(5,.ds 0x2b02b [(33,.dc 0x430a3)]),(4,.ds 0x23 [(48,.ds 0x608c7 [(26,.dc 0x478fe37cd325c7e16827)])])]),(15,0x48000,.s 0 0x2041b00208407 0x100740344030 0x4121c60148087 [(26,.ds 0x18f60d5542ceb3505a [(43,.dc 0x62d5f450f33485e0b80f),(5,.ds 0 [(33,.dc 0x18a591524910f3d4d30b80f)]),(4,.c 0 0x3140104040801 0x1d44008012 0x1021820048893)]),(43,.c 0 0x80100244807 0x2080c40308030 0x409000480b7),(48,.dc 0x609645551441cf52bca416857),(11,.dc 0x18b5551443cf33bcaf2905a)]),(28,0x810000000,.s 0 0x2141805300003 0x50a02043000b0 0x50a1a10004087 [(34,.s 0 0x10a1403000081 0x1807300412 0xc10004497 [(11,.dc 0x49d14398ca1783d)]),(11,.s 0 0x80217300800 0x7081a00200007 0x61810100887 [(4,.ds 0x65423 [(48,.dc 0x608d4310ab)])]),(10,.ds 0xcc28c52 [(24,.dc 0x655835350c39c570f416),(44,.ds 0x60d4d47d0b398cf290570f416 [(5,.ds 0 [(33,.dc 0x166430e5348ca28c3e0540f)])])]),(25,.ds 0xcc [(20,.ds 0xa3 [(4,.c 0 0x11a1802100007 0x2100010100010 0x4041810000087)])])]),(11,0xc30,.s 0 0x1081227200800 0x2001545100007 0x50e0322200087 [(4,.ds 0x23 [(34,.ds 0x127450a4 [(26,.dc 0x18257d4a491163bc06)]),(20,.dc 0x127410a4)])]),(0,0x3,.c 0 0x4101105004001 0x2181663300000 0xe0322200081),(32,0x1100000000,.c 0 0x801002141101004004 0x10a0106300000 0x8010050a1062004084)]
private def d15a_2 : D1Cert := .o 0 0x19c01086140405104404 0x11a0603320030 0x19c010850a0266224084 (d15a_2_ch0 ++ (d15a_2_ch1 ++ d15a_2_ch2))
private def orbs_15a : List (Nat × Nat × D1Cert) := [(39,0xc0000c18000000000,d15a_0),(38,0x20000204000000000,d15a_1),(7,0x1910080080,d15a_2)]
set_option maxHeartbeats 8000000 in
private lemma modes_15a_ok : checkModesOk5 l4_15a cands_15a modes_15a badCols_15a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_15a_ok : checkVmCompatOk cands_15a 0x7 0x7ff8 0x7ff8000 0x7fffff8000000 0xf8000078038000 0x1f00000780000038 0x7fe00001f8003c03c0 0x806300060880c40000 0x1018018181008000c40 0xe0e0c60e0211308b088 0x16320003204000000003 0x1bd4b5ad4a8225515515 0x1de95ad6950446a26a26 compat_15a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_15a_ok : checkCandsComplete l4_15a cands_15a = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_15a_ok : checkAutsOk5 l4_15a cands_15a auts_15a orbs_15a = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_15a_nodup : cands_15a.Nodup := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_0_ch0_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (1 <<< 39) 0x1fab5ffab405dfeffeff d15a_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_0_ch1_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (1 <<< 39) 0x1bab5ffab405dfeffeff d15a_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_0_ch2_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (1 <<< 39) 0x1bab5ffab4019fcffcff d15a_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_0_ch3_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (1 <<< 39) 0x19ab5ffab4019fcffcff d15a_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_0_ch4_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x802148103a21009 0x118018800080060040b4 0x198800c0800104a2208d (1 <<< 39) 0x19ab5deab4008f47f47f d15a_0_ch4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb15a_0_ok : checkD1Cert chkMode_15a compat_15a 0 0x0 0x0 0x0 (1 <<< 39) 0x1fab5ffab405dfeffeff d15a_0 = true := by
  unfold d15a_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb15a_0_ch0_ok ?_
  rw [show peelOrbsC 0x1fab5ffab405dfeffeff d15a_0_ch0 = 0x1bab5ffab405dfeffeff by decide]
  refine checkD1OrbsG_append_of orb15a_0_ch1_ok ?_
  rw [show peelOrbsC 0x1bab5ffab405dfeffeff d15a_0_ch1 = 0x1bab5ffab4019fcffcff by decide]
  refine checkD1OrbsG_append_of orb15a_0_ch2_ok ?_
  rw [show peelOrbsC 0x1bab5ffab4019fcffcff d15a_0_ch2 = 0x19ab5ffab4019fcffcff by decide]
  refine checkD1OrbsG_append_of orb15a_0_ch3_ok ?_
  rw [show peelOrbsC 0x19ab5ffab4019fcffcff d15a_0_ch3 = 0x19ab5deab4008f47f47f by decide]
  exact orb15a_0_ch4_ok
set_option maxHeartbeats 12000000 in
private lemma orb15a_1_ch0_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x1dc010840a0006386004 0x40783c0030 0x19c0108400007c044384 (1 <<< 38) 0x1fc1fffc1e07ffffffff d15a_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_1_ch1_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x1dc010840a0006386004 0x40783c0030 0x19c0108400007c044384 (1 <<< 38) 0x1fc1f39c1e07fcffcfff d15a_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb15a_1_ok : checkD1Cert chkMode_15a compat_15a 0 0x0 0x0 0x0 (1 <<< 38) 0x1fc1fffc1e07ffffffff d15a_1 = true := by
  unfold d15a_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb15a_1_ch0_ok ?_
  rw [show peelOrbsC 0x1fc1fffc1e07ffffffff d15a_1_ch0 = 0x1fc1f39c1e07fcffcfff by decide]
  exact orb15a_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb15a_2_ch0_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x19c01086140405104404 0x11a0603320030 0x19c010850a0266224084 (1 <<< 7) 0x1ff1ffff1e1ffff7cc37 d15a_2_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_2_ch1_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x19c01086140405104404 0x11a0603320030 0x19c010850a0266224084 (1 <<< 7) 0x1ff19f9f1e1ffff7cc37 d15a_2_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb15a_2_ch2_ok : checkD1OrbsG chkMode_15a compat_15a 0 0x19c01086140405104404 0x11a0603320030 0x19c010850a0266224084 (1 <<< 7) 0x1ff19c871e1ffff7cc37 d15a_2_ch2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb15a_2_ok : checkD1Cert chkMode_15a compat_15a 0 0x0 0x0 0x0 (1 <<< 7) 0x1ff1ffff1e1ffff7cc37 d15a_2 = true := by
  unfold d15a_2; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb15a_2_ch0_ok ?_
  rw [show peelOrbsC 0x1ff1ffff1e1ffff7cc37 d15a_2_ch0 = 0x1ff19f9f1e1ffff7cc37 by decide]
  refine checkD1OrbsG_append_of orb15a_2_ch1_ok ?_
  rw [show peelOrbsC 0x1ff19f9f1e1ffff7cc37 d15a_2_ch1 = 0x1ff19c871e1ffff7cc37 by decide]
  exact orb15a_2_ch2_ok
private lemma orbs_15a_ok : checkOrbsG5 chkMode_15a compat_15a 0 0x0 0x0 0x0 0x1fffffffffffffffffff orbs_15a = true := by
  unfold orbs_15a
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1fffffffffffffffffff - (1 <<< 39)) &&& compat_15a 39 = 0x1fab5ffab405dfeffeff by decide]; exact orb15a_0_ok
  rw [show 0x1fffffffffffffffffff - (0x1fffffffffffffffffff &&& 0xc0000c18000000000) = 0x1ff3ffff3e7fffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff3ffff3e7fffffffff - (1 <<< 38)) &&& compat_15a 38 = 0x1fc1fffc1e07ffffffff by decide]; exact orb15a_1_ok
  rw [show 0x1ff3ffff3e7fffffffff - (0x1ff3ffff3e7fffffffff &&& 0x20000204000000000) = 0x1ff1ffff1e3fffffffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x1ff1ffff1e3fffffffff - (1 <<< 7)) &&& compat_15a 7 = 0x1ff1ffff1e1ffff7cc37 by decide]; exact orb15a_2_ok
  rw [show 0x1ff1ffff1e3fffffffff - (0x1ff1ffff1e3fffffffff &&& 0x1910080080) = 0x1ff1ffff1e26eff7ff7f by decide]
  rfl
private lemma solve_cls_15a {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_15a)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hhit : ∃ u < cands_15a.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_15a.getD u 0) ∧
      (foldOrbsD1 orbs_15a 0).testBit u = true) : False := by
  have hall_bit : ∀ i, i < cands_15a.length → (0x1fffffffffffffffffff).testBit i = true := by
    have : 0x1fffffffffffffffffff = 2 ^ cands_15a.length - 1 := by decide
    intro i hi; rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
  have hinv : checkInitInv cands_15a auts_15a 0x1fffffffffffffffffff = true := by
    unfold checkInitInv; simp only [List.all_eq_true, List.mem_range]
    intro g _ i hi
    simp only [hall_bit i hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    intro j hj; split_ifs; exact hall_bit j hj; rfl
  obtain ⟨u, hul, hu3, hbit⟩ := hhit
  rw [foldOrbsD1_testBit] at hbit
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hbit
  obtain ⟨p, hp, hpu⟩ := hbit
  exact solve_class_of_orbs5_gen modes_15a_ok vm_15a_ok comp_15a_ok auts_15a_ok cands_15a_nodup
    hinv orbs_15a_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 (fun i hi _ => hall_bit i hi)
    (Or.inr ⟨p, hp, u, hul, hu3, hpu⟩)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  obtain ⟨t, htL, ht3, h2⟩ := hpm15
  rw [hpm15_eq t] at h2
  obtain ⟨u, hul, hum⟩ := cands_mem_of_complete comp_15a_ok hL'_lin hL4_eq (mem_image.mpr ⟨t, htL, rfl⟩) (by rw [mapBlk_card]; exact ht3)
  have hhit_u : (foldOrbsD1 orbs_15a 0).testBit u = true := by
    have hall : (List.range cands_15a.length).all (fun i =>
      !(pop13 (cands_15a.getD i 0 &&& 0x248) == 2) ||
      (foldOrbsD1 orbs_15a 0).testBit i) = true := by decide
    have h := List.all_eq_true.mp hall u (List.mem_range.mpr hul)
    rw [hum, h2] at h; simp at h; exact h
  exact False.elim (solve_cls_15a hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7
    ⟨u, hul, ⟨mapBlk σ t, mem_filter.mpr ⟨mem_image.mpr ⟨t, htL, rfl⟩, by rw [mapBlk_card]; exact ht3⟩, hum.symm⟩, hhit_u⟩)

end
