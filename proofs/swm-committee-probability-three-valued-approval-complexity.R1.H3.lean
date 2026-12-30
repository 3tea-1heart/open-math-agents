import OMAReductions.R_swm_committee_probability_three_valued_approval_complexity_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1

open OMA.S_swm_committee_probability_three_valued_approval_complexity

private theorem row_entry (b j : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) [1] (fun k (prev : List ℕ) =>
      List.ofFn fun i : Fin (k + 2) =>
        if i.val = 0 then 1 else prev[i.val - 1]?.getD 0 + prev[i.val]?.getD 0) b : List ℕ)[j]?.getD 0 =
      b.choose j := by
  induction b generalizing j with
  | zero =>
    cases j <;> simp [Nat.choose]
  | succ b ih =>
    cases j with
    | zero => simp
    | succ j =>
      by_cases hj : j + 1 < b + 2
      · dsimp only
        simp only [List.getElem?_ofFn, dif_pos hj, Option.getD_some,
          Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ih, Nat.choose_succ_succ]
      · have hlt : b + 1 < j + 1 := by omega
        dsimp only
        simp only [List.getElem?_ofFn, dif_neg hj, Option.getD_none,
          Nat.choose_eq_zero_of_lt hlt]

def H1 : Prop :=
  ∀ (n m : ℕ) (S L : Fin m → ℕ → ℕ) (b : Fin m → ℕ), (∀ c, 0 < b c) →
    let s (c : Fin m) (t : ℕ) : ℚ := (S c t : ℚ) / b c
    let l (c : Fin m) (t : ℕ) : ℚ := (L c t : ℚ) / b c
    (∀ u d c,
      let z := s d u * l c u - s c u * l d u
      let z' : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
      (z = 0 ↔ z' = 0) ∧ (0 < z ↔ 0 < z')) ∧
    (∀ (r q : ℕ) (W : Finset (Fin m)),
      let den : ℕ := ∏ c, b c
      let num : ℤ := if W = ∅ then den else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
      let prob : ℚ := if W = ∅ then 1 else
        ∑ t ∈ Finset.range (n + 1),
          ((∏ c ∈ W, s c t) - ∏ c ∈ W, s c (t + 1)) * ∏ c ∈ Wᶜ, l c t
      ((r : ℚ) / q ≤ prob ↔
        if q = 0 then 0 ≤ num else (r : ℤ) * den ≤ (q : ℤ) * num))

-- A machine for this evaluator needs bounded scans, Pascal addition and
-- signed binary arithmetic. It can read the three unary fields, the next
-- 2 * n * m bits, and two equal halves of the remaining bits.
-- The score counts are at most 2 ^ n. Product widths are O(n * m), and
-- summing n + 1 such products adds at most O(log(n + 1)) bits.
def H2 : Prop :=
  PolyTime fun x : Input =>
    let row (b : ℕ) := Nat.rec (motive := fun _ => List ℕ) [1] (fun k prev =>
      List.ofFn fun j : Fin (k + 2) =>
        if j.val = 0 then 1 else prev[j.val - 1]?.getD 0 + prev[j.val]?.getD 0) b
    let wt (c : Fin x.m) (j : ℕ) :=
      let a := (Finset.univ.filter fun i => x.p i c = 2).card
      let b := (Finset.univ.filter fun i => x.p i c = 1).card
      if a ≤ j then (row b)[j - a]?.getD 0 else 0
    let S c t := ∑ j ∈ Finset.Icc t x.n, wt c j
    let L c t := ∑ j ∈ Finset.range (t + 1), wt c j
    let cmp u d c : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
    let beats (t : ℕ) (d c : Fin x.m) :=
      (∃ u : Fin (x.n + 1), t ≤ u.val ∧
        (∀ v : Fin (x.n + 1), t ≤ v.val → v.val < u.val → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
      ((∀ v : Fin (x.n + 1), t ≤ v.val → cmp v d c = 0) ∧ d < c)
    let cand t := Finset.univ.filter fun c =>
      (Finset.univ.filter fun d => beats t d c).card < x.k
    let den : ℕ := ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
    let num (W : Finset (Fin x.m)) : ℤ :=
      if W = ∅ then den else
        ∑ t ∈ Finset.range (x.n + 1),
          ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
    decide (∃ t : Fin (x.n + 1),
      if x.q = 0 then 0 ≤ num (cand t)
      else (x.r : ℤ) * den ≤ (x.q : ℤ) * num (cand t))

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H3 := by
  intro normalize machine
  unfold H2 at machine
  unfold OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H3
  convert machine using 1
  funext x
  apply decide_eq_decide.mpr
  dsimp only
  simp only [row_entry]
  let a (c : Fin x.m) := (Finset.univ.filter fun i => x.p i c = 2).card
  let b (c : Fin x.m) := (Finset.univ.filter fun i => x.p i c = 1).card
  let B (c : Fin x.m) : ℕ := 2 ^ b c
  let w (c : Fin x.m) (j : ℕ) : ℕ := if a c ≤ j then (b c).choose (j - a c) else 0
  let pmf (c : Fin x.m) (j : ℕ) : ℚ :=
    if a c ≤ j then ((b c).choose (j - a c) : ℚ) / 2 ^ b c else 0
  let S c t := ∑ j ∈ Finset.Icc t x.n, w c j
  let L c t := ∑ j ∈ Finset.range (t + 1), w c j
  have hpmf (c : Fin x.m) (j : ℕ) : pmf c j = (w c j : ℚ) / B c := by
    by_cases h : a c ≤ j <;> simp [pmf, w, B, h]
  have hS (c : Fin x.m) (t : ℕ) :
      (∑ j ∈ Finset.Icc t x.n, pmf c j) = (S c t : ℚ) / B c := by
    simp only [S, hpmf, Finset.sum_div, Nat.cast_sum]
  have hL (c : Fin x.m) (t : ℕ) :
      (∑ j ∈ Finset.range (t + 1), pmf c j) = (L c t : ℚ) / B c := by
    simp only [L, hpmf, Finset.sum_div, Nat.cast_sum]
  rcases normalize x.n x.m S L B (fun c => by dsimp [B]; positivity) with ⟨hcmp, hval⟩
  let cmp (u : ℕ) (d c : Fin x.m) : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
  let cmpQ (u : ℕ) (d c : Fin x.m) : ℚ :=
    (S d u : ℚ) / B d * ((L c u : ℚ) / B c) - (S c u : ℚ) / B c * ((L d u : ℚ) / B d)
  let beats (t : ℕ) (d c : Fin x.m) :=
    (∃ u : Fin (x.n + 1), t ≤ u.val ∧
      (∀ v : Fin (x.n + 1), t ≤ v.val → v.val < u.val → cmp v d c = 0) ∧ 0 < cmp u d c) ∨
    ((∀ v : Fin (x.n + 1), t ≤ v.val → cmp v d c = 0) ∧ d < c)
  let beatsQ (t : ℕ) (d c : Fin x.m) :=
    (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmpQ v d c = 0) ∧ 0 < cmpQ u d c) ∨
      ((∀ v, t ≤ v → v ≤ x.n → cmpQ v d c = 0) ∧ d < c)
  have hbeats (t : ℕ) (d c : Fin x.m) : beatsQ t d c ↔ beats t d c := by
    dsimp only [beats, beatsQ]
    change (∀ u d c, (cmpQ u d c = 0 ↔ cmp u d c = 0) ∧ (0 < cmpQ u d c ↔ 0 < cmp u d c)) at hcmp
    simp only [fun u => (hcmp u d c).1, fun u => (hcmp u d c).2]
    constructor
    · rintro (⟨u, htu, hun, hzero, hpos⟩ | ⟨hzero, hdc⟩)
      · exact Or.inl ⟨⟨u, by omega⟩, htu, fun v => hzero v, hpos⟩
      · exact Or.inr ⟨fun v htv => hzero v htv (by have := v.isLt; omega), hdc⟩
    · rintro (⟨u, htu, hzero, hpos⟩ | ⟨hzero, hdc⟩)
      · have hu := u.isLt
        exact Or.inl ⟨u, htu, by omega, fun v htv hvu => hzero ⟨v, by omega⟩ htv hvu, hpos⟩
      · exact Or.inr ⟨fun v htv hvn => hzero ⟨v, by omega⟩ htv, hdc⟩
  let cand t := Finset.univ.filter fun c => (Finset.univ.filter fun d => beats t d c).card < x.k
  let candQ t := Finset.univ.filter fun c => (Finset.univ.filter fun d => beatsQ t d c).card < x.k
  have hcand (t : ℕ) : candQ t = cand t := by
    have hf (c : Fin x.m) :
        (Finset.univ.filter fun d => beatsQ t d c) = (Finset.univ.filter fun d => beats t d c) := by
      ext d
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hbeats t d c
    simp only [candQ, cand, hf]
  let prob (W : Finset (Fin x.m)) : ℚ :=
    if W = ∅ then 1 else
      ∑ t ∈ Finset.range (x.n + 1),
        ((∏ c ∈ W, (∑ j ∈ Finset.Icc t x.n, pmf c j)) -
          ∏ c ∈ W, (∑ j ∈ Finset.Icc (t + 1) x.n, pmf c j)) *
          ∏ c ∈ Wᶜ, ∑ j ∈ Finset.range (t + 1), pmf c j
  let num (W : Finset (Fin x.m)) : ℤ :=
    if W = ∅ then (∏ c, B c : ℕ) else
      ∑ t ∈ Finset.range (x.n + 1),
        ((∏ c ∈ W, (S c t : ℤ)) - ∏ c ∈ W, (S c (t + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c t : ℤ)
  let meets (W : Finset (Fin x.m)) :=
    if x.q = 0 then 0 ≤ num W else (x.r : ℤ) * (∏ c, B c : ℕ) ≤ (x.q : ℤ) * num W
  have hmeets (W : Finset (Fin x.m)) : (x.r : ℚ) / x.q ≤ prob W ↔ meets W := by
    simp only [prob, hS, hL]
    exact hval x.r x.q W
  let origBeats (t : ℕ) (d c : Fin x.m) :=
    let U c t := ∑ j ∈ Finset.Icc t x.n, pmf c j
    let D c t := ∑ j ∈ Finset.range (t + 1), pmf c j
    let cmp' u d c := U d u * D c u - U c u * D d u
    (∃ u, t ≤ u ∧ u ≤ x.n ∧ (∀ v, t ≤ v → v < u → cmp' v d c = 0) ∧ 0 < cmp' u d c) ∨
      ((∀ v, t ≤ v → v ≤ x.n → cmp' v d c = 0) ∧ d < c)
  let origCand t := Finset.univ.filter fun c =>
    (Finset.univ.filter fun d => origBeats t d c).card < x.k
  change (∃ t ≤ x.n, (x.r : ℚ) / x.q ≤ prob (origCand t)) ↔
    (∃ t : Fin (x.n + 1), meets (cand t))
  have horig (t : ℕ) : origCand t = candQ t := by
    have hb (d c : Fin x.m) : origBeats t d c ↔ beatsQ t d c := by
      simp only [origBeats, beatsQ, hS, hL, cmpQ]
    have hf (c : Fin x.m) :
        (Finset.univ.filter fun d => origBeats t d c) = (Finset.univ.filter fun d => beatsQ t d c) := by
      ext d
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hb d c
    simp only [origCand, candQ, hf]
  simp only [horig, hcand, hmeets]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t, by omega⟩, h⟩
  · rintro ⟨t, h⟩
    exact ⟨t, by have := t.isLt; omega, h⟩

end OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1

section

-- Credit: @jmillertasirio
/-!
Every summand has the same denominator, because the product over the
committee and the product over its complement partition the full product.
-/
open Finset

private theorem compareRatio (r q d : ℕ) (x : ℤ) (hd : 0 < d) :
    (r:ℚ) / q ≤ (x:ℚ) / d ↔
      if q = 0 then 0 ≤ x else (r:ℤ) * d ≤ (q:ℤ) * x := by
  have pos : (0:ℚ) < d := by exact_mod_cast hd
  split
  · rename_i h
    rw [h, Nat.cast_zero, div_zero, le_div_iff₀ pos, zero_mul]
    exact_mod_cast Iff.rfl
  · rename_i h
    rw [div_le_div_iff₀ (by positivity) pos, mul_comm (x:ℚ)]
    norm_cast

theorem omaChildProof0 : OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.H1 := by
  intro n m S L b hb
  dsimp only
  constructor
  · intro u d c
    let x : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
    have hd : 0 < (b d:ℚ) * b c := by
      exact mul_pos (by exact_mod_cast hb d) (by exact_mod_cast hb c)
    have eq :
        (S d u : ℚ) / b d * (L c u / (b c:ℚ)) -
          (S c u : ℚ) / b c * (L d u / (b d:ℚ)) = x / ((b d:ℚ) * b c) := by
      unfold x
      push_cast
      rw [div_mul_div_comm, div_mul_div_comm, mul_comm (b c:ℚ), sub_div]
    rw [eq, div_eq_zero_iff, or_iff_left hd.ne', div_pos_iff_of_pos_right hd]
    change ((x:ℚ) = 0 ↔ x = 0) ∧ (0 < (x:ℚ) ↔ 0 < x)
    norm_cast
  · intro r q W
    let den := ∏ c, b c
    have pos : 0 < den := prod_pos (fun i _ => hb i)
    rw [← compareRatio r q den _ pos]
    apply iff_of_eq
    apply congrArg (fun t : ℚ => (r:ℚ) / q ≤ t)
    by_cases h : W = ∅
    · rw [if_pos h, if_pos h, Int.cast_natCast, div_self (by exact_mod_cast pos.ne')]
    · rw [if_neg h, if_neg h, Int.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      unfold den
      rw [prod_div_distrib, prod_div_distrib, prod_div_distrib, ← sub_div,
        div_mul_div_comm, prod_mul_prod_compl]
      push_cast <;> rfl

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1_H2

open OMA.S_swm_committee_probability_three_valued_approval_complexity

def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

lemma polyTime_of_polyTimeFun {f : Input → Bool} {g : List Bool → List Bool}
    (hg : PolyTimeFun g) (heq : ∀ x : Input, g (encode x) = [f x]) :
    PolyTime f := by
  rcases hg with ⟨m, hfin⟩
  refine ⟨⟨m.toTM2ComputableAux, m.time, fun x => ?_⟩, hfin⟩
  have ho := m.outputsFun (encode x)
  rwa [heq x] at ho

section TM2Prims

-- === sec1_tm2.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Part 1.1: Self-delimiting binary encodings -/

def encSelf (x : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false]

def encPair (a b : List Bool) : List Bool :=
  encSelf a ++ b

def encList (xs : List (List Bool)) : List Bool :=
  xs.flatMap encSelf

@[simp] lemma encSelf_nil : encSelf [] = [false, false] := rfl
@[simp] lemma encSelf_cons (b : Bool) (bs : List Bool) :
    encSelf (b :: bs) = true :: b :: encSelf bs := rfl
@[simp] lemma encSelf_length (x : List Bool) :
    (encSelf x).length = 2 * x.length + 2 := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [encSelf_cons, ih]; omega

@[simp] lemma encPair_length (a b : List Bool) :
    (encPair a b).length = 2 * a.length + 2 + b.length := by
  simp [encPair, encSelf_length]

@[simp] lemma encList_nil : encList [] = [] := rfl
@[simp] lemma encList_cons (x : List Bool) (xs : List (List Bool)) :
    encList (x :: xs) = encPair x (encList xs) := rfl

lemma encList_append (xs ys : List (List Bool)) :
    encList (xs ++ ys) = encList xs ++ encList ys := by
  simp [encList, List.flatMap_append]

lemma encList_length_le_mul (xs : List (List Bool)) (B : ℕ)
    (h : ∀ x ∈ xs, x.length ≤ B) :
    (encList xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [encList_cons, encPair_length, List.length_cons, Nat.succ_mul]
    linarith

/-! ### Part 1.2: General `FinTM2` bounds and helper lemmas -/

def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | push _ _ q => maxPushes q + 1
  | peek _ _ q => maxPushes q
  | pop _ _ q => maxPushes q
  | load _ q => maxPushes q
  | branch _ q₁ q₂ => max (maxPushes q₁) (maxPushes q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + maxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h
      have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, maxPushes]
    cases p v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [stepAux, maxPushes]
  | halt => simp [stepAux, maxPushes]

def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPushes (tm.m l))

lemma step_len_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  letI := tm.kDecidableEq
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l₀ =>
      simp only [FinTM2.step, TM2.step] at h
      have heq : stepAux (tm.m l₀) v S = c' := Option.some.inj h
      subst heq
      have h1 := stepAux_len_le (tm.m l₀) v S k
      have h2 : maxPushes (tm.m l₀) ≤ tmMaxPush tm := by
        unfold tmMaxPush
        letI := tm.ΛFin
        exact Finset.le_sup (f := fun l : tm.Λ => maxPushes (tm.m l)) (Finset.mem_univ l₀)
      exact le_trans h1 (Nat.add_le_add_left h2 _)

lemma iter_bind_none {α : Type} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

lemma evals_len_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * tmMaxPush tm := by
  induction s generalizing c with
  | zero => simp at h; subst h; simp
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[s] (tm.step c) = some c' at h
    cases hs : tm.step c with
    | none => rw [hs, iter_bind_none] at h; cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := step_len_le tm c c₁ hs k
      have h2 := ih c₁ h
      calc (c'.stk k).length ≤ (c₁.stk k).length + s * tmMaxPush tm := h2
        _ ≤ (c.stk k).length + tmMaxPush tm + s * tmMaxPush tm := by omega
        _ = (c.stk k).length + (s + 1) * tmMaxPush tm := by ring

def evals_trans {α : Type} {f : α → Option α} {a b c : α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b (some c) m₂) :
    EvalsToInTime f a (some c) (m₁ + m₂) := by
  refine ⟨⟨h₁.steps + h₂.steps, ?_⟩, Nat.add_le_add h₁.steps_le_m h₂.steps_le_m⟩
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.evals_in_steps]
  exact h₂.evals_in_steps

def evals_step {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩, le_rfl⟩

def evals_refl {α : Type} {f : α → Option α} (a : α) :
    EvalsToInTime f a (some a) 0 :=
  ⟨⟨0, rfl⟩, le_rfl⟩

def evals_mono {α : Type} {f : α → Option α} {a b : α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a (some b) m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a (some b) m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

/-- `Prop` wrapper around `EvalsToInTime` so we can use `have`/`induction` cleanly. -/
def ReachesT {α : Type} (f : α → Option α) (a b : α) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime f a (some b) m)

lemma reaches_trans {α : Type} {f : α → Option α} {a b c : α} {m₁ m₂ : ℕ}
    (h₁ : ReachesT f a b m₁) (h₂ : ReachesT f b c m₂) : ReachesT f a c (m₁ + m₂) :=
  ⟨evals_trans h₁.some h₂.some⟩

lemma reaches_step {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ReachesT f a b 1 := ⟨evals_step h⟩

lemma reaches_mono {α : Type} {f : α → Option α} {a b : α} {m₁ m₂ : ℕ}
    (h : ReachesT f a b m₁) (hle : m₁ ≤ m₂) : ReachesT f a b m₂ :=
  ⟨evals_mono h.some hle⟩

lemma reaches_of_evals {α : Type} {f : α → Option α} {a b : α} {m : ℕ}
    (h : EvalsToInTime f a (some b) m) : ReachesT f a b m := ⟨h⟩

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

lemma hlen_mpr {K : Type} {Γ : K → Type} {x y : K} (h : x = y) (l : List (Γ y)) :
    (Eq.mpr (by subst h; rfl : List (Γ x) = List (Γ y)) l).length = l.length := by
  subst h; rfl

lemma out_len_le {f : List Bool → List Bool}
    (h : TM2ComputableInPolyTime id id f) (a : List Bool) :
    (f a).length ≤ a.length + tmMaxPush h.tm * h.time.eval a.length := by
  letI := h.tm.kDecidableEq
  have ho := h.outputsFun a
  simp only [TM2OutputsInTime, Option.map_some] at ho
  have hrun := evals_len_le h.tm ho.steps
    (initList h.tm (List.map h.inputAlphabet.invFun a))
    (haltList h.tm (List.map h.outputAlphabet.invFun (f a))) ho.evals_in_steps h.tm.k₁
  have hinit_le :
      ((initList h.tm (List.map h.inputAlphabet.invFun a)).stk h.tm.k₁).length ≤ a.length := by
    simp only [initList]
    split_ifs with hk
    · exact le_of_eq ((hlen_mpr hk (List.map h.inputAlphabet.invFun a)).trans (List.length_map _))
    · simp
  have hhalt_len :
      ((haltList h.tm (List.map h.outputAlphabet.invFun (f a))).stk h.tm.k₁).length = (f a).length := by
    simp [haltList]
  rw [hhalt_len] at hrun
  calc (f a).length
      ≤ ((initList h.tm _).stk h.tm.k₁).length + ho.steps * tmMaxPush h.tm := hrun
    _ ≤ a.length + h.time.eval a.length * tmMaxPush h.tm :=
        Nat.add_le_add hinit_le (Nat.mul_le_mul_right _ ho.steps_le_m)
    _ = a.length + tmMaxPush h.tm * h.time.eval a.length := by ring

lemma poly_out_bound {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    ∃ p : Polynomial ℕ, ∀ a, (f a).length ≤ p.eval a.length := by
  obtain ⟨h, _⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (tmMaxPush h.tm) * h.time, fun a => ?_⟩
  simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using
    out_len_le h a

lemma upd_upd {K : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v₁ v₂ : List (Γ k)) :
    Function.update (Function.update S k v₁) k v₂ = Function.update S k v₂ := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update, h]

lemma upd_emp_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    Function.update (fun k' : K => ([] : List (Γ k'))) k [] = (fun k' : K => ([] : List (Γ k'))) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update, h]

lemma emp_upd_apply_self {K : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    Function.update S k v k = v := Function.update_self k v S

/-! ### Part 1.3: Composition (`poly_comp`), pairing (`poly_pair`), branching (`poly_ifHead`) -/

section Comb

abbrev binK (tm₁ tm₂ : FinTM2) : Type := tm₁.K ⊕ tm₂.K ⊕ Fin 2
abbrev binσ (tm₁ tm₂ : FinTM2) := (tm₁.σ × tm₂.σ) × (Option Bool × Bool)

abbrev binΓ (tm₁ tm₂ : FinTM2) : binK tm₁ tm₂ → Type
  | Sum.inl k => tm₁.Γ k
  | Sum.inr (Sum.inl k) => tm₂.Γ k
  | Sum.inr (Sum.inr _) => Bool

def binDec (tm₁ tm₂ : FinTM2) : DecidableEq (binK tm₁ tm₂) :=
  letI := tm₁.kDecidableEq; letI := tm₂.kDecidableEq
  inferInstanceAs (DecidableEq (tm₁.K ⊕ tm₂.K ⊕ Fin 2))

def binStk (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    ∀ k : binK tm₁ tm₂, List (binΓ tm₁ tm₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr (Sum.inl k) => S₂ k
  | Sum.inr (Sum.inr 0) => s0
  | Sum.inr (Sum.inr 1) => s1

lemma bin_upd_inl (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) (k : tm₁.K) (v : List (tm₁.Γ k)) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) v =
    binStk tm₁ tm₂ (@Function.update tm₁.K (fun x => List (tm₁.Γ x)) tm₁.kDecidableEq S₁ k v) S₂ s0 s1 := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, binStk]
    by_cases hk : k' = k
    · subst hk; simp only [dif_pos]
    · simp only [dif_neg hk, dif_neg (show (Sum.inl k' : binK tm₁ tm₂) ≠ Sum.inl k from fun e => hk (Sum.inl.inj e))]
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> (dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e))

lemma bin_upd_inr_inl (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) (k : tm₂.K) (v : List (tm₂.Γ k)) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) v =
    binStk tm₁ tm₂ S₁ (@Function.update tm₂.K (fun x => List (tm₂.Γ x)) tm₂.kDecidableEq S₂ k v) s0 s1 := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl k' =>
      dsimp only [Function.update, binStk]
      by_cases hk : k' = k
      · subst hk; simp only [dif_pos]
      · simp only [dif_neg hk, dif_neg (show (Sum.inr (Sum.inl k') : binK tm₁ tm₂) ≠ Sum.inr (Sum.inl k) from
          fun e => hk (Sum.inl.inj (Sum.inr.inj e)))]
    | inr i => fin_cases i <;> (dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e))

lemma bin_upd_0 (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 v : List Bool) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inr 0)) v =
    binStk tm₁ tm₂ S₁ S₂ v s1 := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> simp [Function.update, binStk]

lemma bin_upd_1 (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 v : List Bool) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inr 1)) v =
    binStk tm₁ tm₂ S₁ S₂ s0 v := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> simp [Function.update, binStk]

def liftBin₁ (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : ΛE) :
    Stmt tm₁.Γ tm₁.Λ tm₁.σ → Stmt (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
  | push k f q => push (Sum.inl k) (fun v => f v.1.1) (liftBin₁ tm₁ tm₂ onHalt q)
  | peek k f q => peek (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | pop k f q => pop (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | load f q => load (fun v => ((f v.1.1, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | branch p q₁ q₂ => branch (fun v => p v.1.1) (liftBin₁ tm₁ tm₂ onHalt q₁) (liftBin₁ tm₁ tm₂ onHalt q₂)
  | goto l => goto (fun v => Sum.inl (l v.1.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr onHalt))

def liftBin₂ (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : Option ΛE) :
    Stmt tm₂.Γ tm₂.Λ tm₂.σ → Stmt (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
  | push k f q => push (Sum.inr (Sum.inl k)) (fun v => f v.1.2) (liftBin₂ tm₁ tm₂ onHalt q)
  | peek k f q => peek (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | pop k f q => pop (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | load f q => load (fun v => ((v.1.1, f v.1.2), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | branch p q₁ q₂ => branch (fun v => p v.1.2) (liftBin₂ tm₁ tm₂ onHalt q₁) (liftBin₂ tm₁ tm₂ onHalt q₂)
  | goto l => goto (fun v => Sum.inr (Sum.inl (l v.1.2)))
  | halt => match onHalt with | some e => goto (fun _ => Sum.inr (Sum.inr e)) | none => halt

lemma liftBin₁_aux (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : ΛE)
    (q : Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ) (ex : Option Bool × Bool)
    (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    @stepAux (binK tm₁ tm₂) (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
      (binDec tm₁ tm₂) (liftBin₁ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) =
      let c := @stepAux tm₁.K tm₁.Γ tm₁.Λ tm₁.σ tm₁.kDecidableEq q v₁ S₁
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr onHalt)),
       ((c.var, v₂), ex), binStk tm₁ tm₂ c.stk S₂ s0 s1⟩ := by
  letI d1 : DecidableEq tm₁.K := tm₁.kDecidableEq
  letI dc : DecidableEq (binK tm₁ tm₂) := binDec tm₁ tm₂
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    have hupd := bin_upd_inl tm₁ tm₂ S₁ S₂ s0 s1 k (f v₁ :: S₁ k)
    change @stepAux _ _ _ _ dc (liftBin₁ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) (f v₁ :: S₁ k)) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih v₁ (@Function.update _ _ d1 S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    have hupd := bin_upd_inl tm₁ tm₂ S₁ S₂ s0 s1 k (S₁ k).tail
    change @stepAux _ _ _ _ dc (liftBin₁ tm₁ tm₂ onHalt q) ((f v₁ (S₁ k).head?, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) (S₁ k).tail) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih (f v₁ (S₁ k).head?) (@Function.update _ _ d1 S₁ k (S₁ k).tail)
  | load f q ih => exact ih (f v₁) S₁
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₁) _ _ = _
    cases hp : p v₁
    · simpa [stepAux, hp] using ih₂ v₁ S₁
    · simpa [stepAux, hp] using ih₁ v₁ S₁
  | goto _ => rfl
  | halt => rfl

lemma liftBin₂_aux (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : Option ΛE)
    (q : Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ) (ex : Option Bool × Bool)
    (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    @stepAux (binK tm₁ tm₂) (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
      (binDec tm₁ tm₂) (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) =
      let c := @stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq q v₂ S₂
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => onHalt.map (Sum.inr ∘ Sum.inr),
       ((v₁, c.var), ex), binStk tm₁ tm₂ S₁ c.stk s0 s1⟩ := by
  letI d2 : DecidableEq tm₂.K := tm₂.kDecidableEq
  letI dc : DecidableEq (binK tm₁ tm₂) := binDec tm₁ tm₂
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    have hupd := bin_upd_inr_inl tm₁ tm₂ S₁ S₂ s0 s1 k (f v₂ :: S₂ k)
    change @stepAux _ _ _ _ dc (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) (f v₂ :: S₂ k)) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih v₂ (@Function.update _ _ d2 S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    have hupd := bin_upd_inr_inl tm₁ tm₂ S₁ S₂ s0 s1 k (S₂ k).tail
    change @stepAux _ _ _ _ dc (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, f v₂ (S₂ k).head?), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) (S₂ k).tail) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih (f v₂ (S₂ k).head?) (@Function.update _ _ d2 S₂ k (S₂ k).tail)
  | load f q ih => exact ih (f v₂) S₂
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₂) _ _ = _
    cases hp : p v₂
    · simpa [stepAux, hp] using ih₂ v₂ S₂
    · simpa [stepAux, hp] using ih₁ v₂ S₂
  | goto _ => rfl
  | halt => cases onHalt <;> rfl

/-- Composition of two `PolyTimeFun`s. -/
def compTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inl h₁.tm.k₀
  k₁ := Sum.inr (Sum.inl h₂.tm.k₁)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 2
  main := Sum.inl h₁.tm.main
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := h₁.tm.Γk₀Fin
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm none (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) =>
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false)
            (goto (fun _ => Sum.inr (Sum.inr 0))))
          (goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 1))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))))

lemma poly_comp {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (f₂ ∘ f₁) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := compTM h₁ h₂
  let pMid : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  refine ⟨⟨⟨M, h₁.inputAlphabet, h₂.outputAlphabet⟩,
    h₁.time + (pMid + 1) + (pMid + 1) + h₂.time.comp pMid, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    have ho₂ := h₂.outputsFun (f₁ a)
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ho₂ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    have hmid_len : (f₁ a).length ≤ pMid.eval a.length := by
      simpa [pMid, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using out_len_le h₁ a
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
       ((c.var, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm c.stk emp₂ [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) =
          some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) =
          some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none =>
            change (flip bind h₁.tm.step)^[s] none = _ at hc
            rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁))
                ((v, h₂.tm.initialState), (none, false)) (binStk h₁.tm h₂.tm S emp₂ [] [])) = _
              rw [liftBin₁_aux h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁) v h₂.tm.initialState (none, false) S emp₂ [] []]
              dsimp only [emb₁]
              cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hinit_eq : initList M (List.map h₁.inputAlphabet.invFun a) =
        emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)) := by
      simp only [initList, emb₁]; congr 1; funext x
      cases x with
      | inl k =>
        dsimp only [binStk, M, compTM]
        by_cases hk : k = h₁.tm.k₀
        · subst hk; simp only [↓reduceDIte]
        · simp only [hk, show (Sum.inl k : binK h₁.tm h₂.tm) ≠ Sum.inl h₁.tm.k₀ from fun e => hk (Sum.inl.inj e), ↓reduceDIte]
      | inr x' => cases x' with
        | inl _ => dsimp only [binStk, M, compTM]; exact dif_neg (fun e => nomatch e)
        | inr i => fin_cases i <;> (dsimp only [binStk, M, compTM]; exact dif_neg (fun e => nomatch e))
    have hp1 : ReachesT M.step (initList M (List.map h₁.inputAlphabet.invFun a))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, by rw [hinit_eq]; exact hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    have hdrain₀ : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ tmp []⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ ((s.map h₁.outputAlphabet).reverse ++ tmp) []⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₁ o
        refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = [] := by
          simp [binStk, emp₁]
        simp only [M, compTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        have hu := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
        dsimp only [emp₁] at hu ⊢
        rw [hu]
        rfl
      | cons x xs ih =>
        intro tmp v₁ o
        have hs : M.step
            ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp []⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ (h₁.outputAlphabet x :: tmp) []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = x :: xs :=
            by simp [binStk]
          simp only [M, compTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_0, upd_upd]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    have hdrain₁ : ∀ (tmp : List Bool) (s₂ : List (h₂.tm.Γ h₂.tm.k₀)) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) tmp []⟩
          ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (tmp.reverse.map h₂.inputAlphabet.invFun ++ s₂)) [] []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s₂ v₁ o
        refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) [] [] (Sum.inr (Sum.inr 0)) = [] := rfl
        simp only [M, compTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.map_nil, List.nil_append]
        rfl
      | cons b bs ih =>
        intro s₂ v₁ o
        have hs : M.step
            ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) (b :: bs) []⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: s₂)) bs []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) (b :: bs) [] (Sum.inr (Sum.inr 0)) = b :: bs := rfl
          have hhd2 : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) bs [] (Sum.inr (Sum.inl h₂.tm.k₀)) = s₂ := by
            simp [binStk]
          simp only [M, compTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, hhd2, bin_upd_inr_inl, upd_upd]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₂.inputAlphabet.invFun b :: s₂) v₁ (some b))
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => none,
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm emp₁ c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind h₂.tm.step)^[s] (some c) =
          some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))) →
        (flip bind M.step)^[s] (some (emb₂ c)) =
          some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a))))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none =>
            change (flip bind h₂.tm.step)^[s] none = _ at hc
            rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm none (h₂.tm.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm emp₁ S [] [])) = _
              rw [liftBin₂_aux h₁.tm h₂.tm none (h₂.tm.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
              dsimp only [emb₂]
              cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hp0 := hdrain₀ (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    rw [hmap1, List.append_nil] at hp0
    have hp0' := reaches_mono hp0 (by simp only [List.length_map]; exact Nat.add_le_add_right hmid_len 1)
    have hp_d1 := hdrain₁ (f₁ a).reverse [] h₁.tm.initialState none
    have hu2 := upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₀
    change ReachesT M.step _
      ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
        binStk h₁.tm h₂.tm emp₁ (Function.update (fun k' => []) h₂.tm.k₀ _) [] []⟩ _ at hp_d1
    rw [List.reverse_reverse, List.append_nil] at hp_d1
    have hp_d1' := reaches_mono hp_d1 (by simp only [List.length_reverse]; exact Nat.add_le_add_right hmid_len 1)
    have hS2i_eq : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun (f₁ a)) =
        (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a))).stk := by
      funext k
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [Function.update, initList, emp₂]
      · simp [Function.update, initList, emp₂, hk]
    have hS1f_eq : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk =
        Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₁]
      · simp [Function.update, haltList, emp₁, hk]
    have hp2 : ReachesT M.step
        (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a))))
        (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))))
        (h₂.time.eval (pMid.eval a.length)) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩,
        le_trans ho₂.steps_le_m (poly_eval_mono h₂.time hmid_len)⟩⟩
    have hhalt_eq : emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))) =
        haltList M (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a))) := by
      simp only [emb₂, haltList]; congr 1; funext x
      cases x with
      | inl _ => simp [binStk, emp₁, M, compTM]
      | inr x' => cases x' with
        | inl k =>
          dsimp only [binStk, M, compTM]
          by_cases hk : k = h₂.tm.k₁
          · subst hk; simp only [↓reduceDIte]
          · simp only [hk, show (Sum.inr (Sum.inl k) : binK h₁.tm h₂.tm) ≠ Sum.inr (Sum.inl h₂.tm.k₁) from
              fun e => hk (Sum.inl.inj (Sum.inr.inj e)), ↓reduceDIte]
        | inr i => fin_cases i <;> simp [binStk, M, compTM]
    have hp0'' : ReachesT M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ (f₁ a).reverse []⟩ (pMid.eval a.length + 1) := by
      show ReachesT M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
        binStk h₁.tm h₂.tm (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk emp₂ [] []⟩ _ _
      rw [hS1f_eq]; exact hp0'
    have hp_d1'' : ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ (f₁ a).reverse []⟩
        (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a)))) (pMid.eval a.length + 1) := by
      dsimp only [emb₂]; rw [← hS2i_eq]; rw [hu2] at hp_d1'; exact hp_d1'
    have hchain := reaches_trans (reaches_trans (reaches_trans hp1 hp0'') hp_d1'') hp2
    rw [hhalt_eq] at hchain
    refine reaches_mono hchain ?_
    simp [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

/-- Pairing machine: outputs `encPair (f₁ x) (f₂ x)`. -/
def pairTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inr 0)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 7
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => -- reverse inp (0) -> tmp (1)
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
          (goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) => -- distribute tmp (1) -> h1.k0 and h2.k0
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl h₁.tm.k₀) (fun v => h₁.inputAlphabet.invFun (v.2.1.getD false))
            (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
              (goto (fun _ => Sum.inr (Sum.inr 1)))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inl h₁.tm.main))))
    | Sum.inr (Sum.inr 2) => -- after h1 halts, start h2
      load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
        (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))
    | Sum.inr (Sum.inr 3) => -- drain h2.k1 -> tmp (1)
      pop (Sum.inr (Sum.inl h₂.tm.k₁)) (fun v o => (v.1, (o.map h₂.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 3))))
          (goto (fun _ => Sum.inr (Sum.inr 4))))
    | Sum.inr (Sum.inr 4) => -- rev tmp (1) -> out (0); on empty push [false, false] and go to 5
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (push (Sum.inr (Sum.inr 0)) (fun _ => false)
            (push (Sum.inr (Sum.inr 0)) (fun _ => false)
              (goto (fun _ => Sum.inr (Sum.inr 5))))))
    | Sum.inr (Sum.inr 5) => -- drain h1.k1 -> tmp (1)
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 6) => -- encSelf tmp (1) -> out (0) (pushes b, then true)
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false)
            (push (Sum.inr (Sum.inr 0)) (fun _ => true)
              (goto (fun _ => Sum.inr (Sum.inr 6)))))
          halt)

lemma poly_pair {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (fun x => encPair (f₁ x) (f₂ x)) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := pairTM h₁ h₂
  let p1 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  let p2 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₂.tm) * h₂.time
  let pTot : Polynomial ℕ := (Polynomial.X + 1) + (Polynomial.X + 1) + h₁.time + 1 + h₂.time +
    (p2 + 1) + (p2 + 1) + (p1 + 1) + (p1 + 1)
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, pTot, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    have ho₂ := h₂.outputsFun a
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ho₂ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    have hl1 : (f₁ a).length ≤ p1.eval a.length := by
      simpa [p1, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₁ a
    have hl2 : (f₂ a).length ≤ p2.eval a.length := by
      simpa [p2, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₂ a
    -- Phase 0: rev 0 -> 1
    have hp0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 s1⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] (s0.reverse ++ s1)⟩
          (s0.length + 1) := by
      intro s0; induction s0 with
      | nil =>
        intro s1 o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s1 o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (b :: bs) s1⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ bs (b :: s1)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, bin_upd_1]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 1: dist 1 -> h1.k0 and h2.k0
    have hp1 : ∀ (s1 : List Bool) (t₁ : List (h₁.tm.Γ h₁.tm.k₀)) (t₂ : List (h₂.tm.Γ h₂.tm.k₀)) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] s1⟩
          ⟨some (Sum.inl h₁.tm.main), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (s1.reverse.map h₁.inputAlphabet.invFun ++ t₁))
              (Function.update emp₂ h₂.tm.k₀ (s1.reverse.map h₂.inputAlphabet.invFun ++ t₂)) [] []⟩
          (s1.length + 1) := by
      intro s1; induction s1 with
      | nil =>
        intro t₁ t₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro t₁ t₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (h₁.inputAlphabet.invFun b :: t₁))
                (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: t₂)) [] bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hk1 : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] bs (Sum.inl h₁.tm.k₀) = t₁ := by simp [binStk]
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_inl, upd_upd, bin_upd_inr_inl,
            Function.update_self]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.inputAlphabet.invFun b :: t₁) (h₂.inputAlphabet.invFun b :: t₂) (some b))
        have hstep_le : 1 + (bs.length + 1) ≤ (b :: bs).length + 1 := by simp [List.length_cons]; omega
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
          List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot hstep_le
    -- Phase run1
    let S₂i := (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)).stk
    let S₁f := (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 2)),
       ((c.var, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm c.stk S₂i [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁))
                ((v, h₂.tm.initialState), (none, false)) (binStk h₁.tm h₂.tm S S₂i [] [])) = _
              rw [liftBin₁_aux h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁) v h₂.tm.initialState (none, false) S S₂i [] []]
              dsimp only [emb₁]
              cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hrun1 : ReachesT M.step (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    -- Phase 2: transition h1 -> h2
    have hstep2 : M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) =
        some ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm S₁f S₂i [] []⟩ := rfl
    -- Phase run2
    let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => some (Sum.inr (Sum.inr 3)),
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm S₁f c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind h₂.tm.step)^[s] (some c) = some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))) →
        (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none => change (flip bind h₂.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm S₁f S [] [])) = _
              rw [liftBin₂_aux h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂) h₁.tm.initialState v (none, false) S₁f S [] []]
              dsimp only [emb₂]
              cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hrun2 : ReachesT M.step (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)))
        (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) (h₂.time.eval a.length) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
    -- Phase 3: drain h2.k1 -> tmp (1)
    have hp3 : ∀ (s : List (h₂.tm.Γ h₂.tm.k₁)) (tmp : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ s) [] tmp⟩
          ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ [] ((s.map h₂.outputAlphabet).reverse ++ tmp)⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ []) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = [] := by simp [binStk, emp₂]
        simp only [M, pairTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inr_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        dsimp only [emp₂]; rw [upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₁]; rfl
      | cons x xs ih =>
        intro tmp v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp⟩ =
            some ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (some (h₂.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ xs) [] (h₂.outputAlphabet x :: tmp)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = x :: xs := by simp [binStk]
          simp only [M, pairTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inr_inl, bin_upd_1, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₂.outputAlphabet x :: tmp) v₂ (some (h₂.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 4: rev tmp (1) -> out (0), push [false, false]
    have hp4 : ∀ (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ s0 tmp⟩
          ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ ([false, false] ++ tmp.reverse ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, bin_upd_0, List.reverse_nil, List.append_nil, List.cons_append, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm S₁f emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (some b, false)),
              binStk h₁.tm h₂.tm S₁f emp₂ (b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s0) v₂ (some b))
        rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 5: drain h1.k1 -> tmp (1)
    have hp5 : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ s0 tmp⟩
          ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 ((s.map h₁.outputAlphabet).reverse ++ tmp)⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ s0 tmp (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
        simp only [M, pairTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        dsimp only [emp₁]; rw [upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁]; rfl
      | cons x xs ih =>
        intro tmp s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ s0 tmp⟩ =
            some ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ s0 (h₁.outputAlphabet x :: tmp)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ s0 tmp (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
          simp only [M, pairTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_1, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) s0 v₂ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 6: encSelf tmp (1) -> out (0)
    have hp6 : ∀ (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 tmp⟩
          ⟨none, ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ (tmp.reverse.flatMap (fun b => [true, b]) ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.flatMap_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (true :: b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (true :: b :: s0) v₂ (some b))
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Chain phases
    have hinit_eq : initList M a =
        ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      simp only [initList, M, pairTM, binΓ]
      congr 1; funext x
      cases x with
      | inl _ => rfl
      | inr x' => cases x' with
        | inl _ => rfl
        | inr i =>
          fin_cases i
          · change (if h : (Sum.inr (Sum.inr 0) : binK h₁.tm h₂.tm) = Sum.inr (Sum.inr 0) then _ else []) = a
            simp only [↓reduceDIte]; rfl
          · simp [binStk]
    have hS₁i : Function.update emp₁ h₁.tm.k₀ (List.map h₁.inputAlphabet.invFun a) =
        (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)).stk := by
      funext k
      by_cases hk : k = h₁.tm.k₀
      · subst hk; simp [Function.update, initList, emp₁]
      · simp [Function.update, initList, emp₁, hk]
    have hS₂i : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun a) = S₂i := by
      funext k
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [Function.update, S₂i, initList, emp₂]
      · simp [Function.update, S₂i, initList, emp₂, hk]
    have hS₁f : S₁f = Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, S₁f, haltList, emp₁]
      · simp [Function.update, S₁f, haltList, emp₁, hk]
    have hS₂f : (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))).stk =
        Function.update emp₂ h₂.tm.k₁ (List.map h₂.outputAlphabet.invFun (f₂ a)) := by
      funext k
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₂]
      · simp [Function.update, haltList, emp₂, hk]
    have hc0 := hp0 a [] none
    rw [List.append_nil] at hc0
    have hc1 := hp1 a.reverse [] [] none
    rw [upd_emp_nil, upd_emp_nil, List.reverse_reverse, List.append_nil, List.append_nil, hS₁i, hS₂i] at hc1
    have hmap2 : (List.map h₂.outputAlphabet.invFun (f₂ a)).map h₂.outputAlphabet = f₂ a := by simp [List.map_map]
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    have hc3 := hp3 (List.map h₂.outputAlphabet.invFun (f₂ a)) [] h₂.tm.initialState none
    rw [hmap2, List.append_nil] at hc3
    have hc4 := hp4 (f₂ a).reverse [] h₂.tm.initialState none
    rw [List.reverse_reverse, List.append_nil] at hc4
    have hc5 := hp5 (List.map h₁.outputAlphabet.invFun (f₁ a)) [] ([false, false] ++ f₂ a) h₂.tm.initialState none
    rw [hmap1, List.append_nil] at hc5
    have hc6 := hp6 (f₁ a).reverse ([false, false] ++ f₂ a) h₂.tm.initialState none
    rw [List.reverse_reverse] at hc6
    have hc3' := reaches_mono hc3 (by simp [List.length_map]; omega : (List.map h₂.outputAlphabet.invFun (f₂ a)).length + 1 ≤ p2.eval a.length + 1)
    have hc4' := reaches_mono hc4 (by simp [List.length_reverse]; omega : (f₂ a).reverse.length + 1 ≤ p2.eval a.length + 1)
    have hc5' := reaches_mono hc5 (by simp [List.length_map]; omega : (List.map h₁.outputAlphabet.invFun (f₁ a)).length + 1 ≤ p1.eval a.length + 1)
    have hc6' := reaches_mono hc6 (by simp [List.length_reverse]; omega : (f₁ a).reverse.length + 1 ≤ p1.eval a.length + 1)
    rw [List.length_reverse] at hc1
    rw [← hS₂f] at hc3'
    rw [← hS₁f] at hc5'
    have hc_all := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans hc0 hc1) hrun1)
      (reaches_step hstep2)) hrun2) hc3') hc4') hc5') hc6'
    have hfin : (⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ ((f₁ a).flatMap (fun b => [true, b]) ++ ([false, false] ++ f₂ a)) []⟩ : M.Cfg) =
        haltList M (encPair (f₁ a) (f₂ a)) := by
      simp only [haltList, encPair, encSelf, M, pairTM, binΓ]
      congr 1; funext x
      cases x with
      | inl _ => rfl
      | inr x' => cases x' with
        | inl _ => rfl
        | inr i =>
          fin_cases i
          · change (f₁ a).flatMap (fun b => [true, b]) ++ ([false, false] ++ f₂ a) =
              (if h : (Sum.inr (Sum.inr 0) : binK h₁.tm h₂.tm) = Sum.inr (Sum.inr 0) then _ else [])
            simp only [↓reduceDIte, List.append_assoc]; rfl
          · simp [binStk]
    have hgoal : Nonempty (EvalsToInTime M.step (initList M a)
        (some (haltList M (encPair (f₁ a) (f₂ a)))) (pTot.eval a.length)) := by
      rw [hinit_eq, ← hfin]
      have htime : (a.length + 1) + (a.length + 1) + h₁.time.eval a.length + 1 + h₂.time.eval a.length +
          (p2.eval a.length + 1) + (p2.eval a.length + 1) + (p1.eval a.length + 1) + (p1.eval a.length + 1) =
          pTot.eval a.length := by
        simp [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact reaches_mono hc_all (le_of_eq htime)
    have hmap_a : List.map (Equiv.refl Bool).invFun a = a := List.map_id a
    have hmap_p : List.map (Equiv.refl Bool).invFun (encPair (f₁ a) (f₂ a)) = encPair (f₁ a) (f₂ a) :=
      List.map_id _
    simpa [TM2OutputsInTime, M, pairTM, binΓ, hmap_a, hmap_p] using hgoal
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

end Comb


-- === sec1b_iter_prims.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Part 1.4: Conditional branching (`poly_ifHead`) -/

def ifHeadTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inr 0)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 7
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) =>
      peek (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (none, o == some true))) (goto (fun _ => Sum.inr (Sum.inr 1)))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 1))))
          (branch (fun v => v.2.2) (goto (fun _ => Sum.inr (Sum.inr 2))) (goto (fun _ => Sum.inr (Sum.inr 3)))))
    | Sum.inr (Sum.inr 2) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl h₁.tm.k₀) (fun v => h₁.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 2))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, true)))
            (goto (fun _ => Sum.inl h₁.tm.main))))
    | Sum.inr (Sum.inr 3) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 3))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))))
    | Sum.inr (Sum.inr 4) =>
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 5) =>
      pop (Sum.inr (Sum.inl h₂.tm.k₁)) (fun v o => (v.1, (o.map h₂.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 6) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 6))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false))) halt))

lemma poly_ifHead {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (fun x => if x.head? == some true then f₁ x else f₂ x) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := ifHeadTM h₁ h₂
  let p1 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  let p2 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₂.tm) * h₂.time
  let pTot : Polynomial ℕ := 1 + (Polynomial.X + 1) + (Polynomial.X + 1) +
    (h₁.time + h₂.time) + (p1 + p2 + 1) + (p1 + p2 + 1)
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, pTot, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    simp only [TM2OutputsInTime, Option.map_some]
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    let fl := (a.head? == some true)
    have hinit_eq : initList M (List.map (Equiv.refl Bool).invFun a) =
        ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      simp only [initList, Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id]
      congr 1; funext x
      cases x with
      | inl _ => simp [binStk, M, ifHeadTM, emp₁]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, ifHeadTM, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M, ifHeadTM]; rfl
    have hstep0 : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
        some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, fl)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
      simp only [M, ifHeadTM, stepAux, binStk, fl]; rfl
    have hp1 : ∀ (s0 s1 : List Bool) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, fl)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 s1⟩
          ⟨some (Sum.inr (Sum.inr (if fl then (2 : Fin 7) else 3))),
            ((h₁.tm.initialState, h₂.tm.initialState), (none, fl)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] (s0.reverse ++ s1)⟩
          (s0.length + 1) := by
      intro s0; induction s0 with
      | nil =>
        intro s1 o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.nil_append]
        cases fl <;> rfl
      | cons b bs ih =>
        intro s1 o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, fl)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (b :: bs) s1⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, fl)),
              binStk h₁.tm h₂.tm emp₁ emp₂ bs (b :: s1)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, bin_upd_1]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp; omega)
    have hp6 : ∀ (tmp s0 : List Bool) (v₁ : h₁.tm.σ) (v₂ : h₂.tm.σ) (o : Option Bool) (fb : Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (o, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ s0 tmp⟩
          ⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm emp₁ emp₂ (tmp.reverse ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₁ v₂ o fb; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
        simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₁ v₂ o fb
        have hs : M.step ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (o, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (some b, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ (b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s0) v₁ v₂ (some b) fb)
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp; omega)
    have hfin : ∀ (res : List Bool),
        (⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm emp₁ emp₂ res []⟩ : M.Cfg) =
        haltList M (List.map (Equiv.refl Bool).invFun res) := by
      intro res
      simp only [haltList, Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id]
      congr 1; funext x
      cases x with
      | inl _ => simp [binStk, M, ifHeadTM, emp₁]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, ifHeadTM, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M, ifHeadTM]; rfl
    change Nonempty (EvalsToInTime M.step (initList M (List.map (Equiv.refl Bool).invFun a)) _ _)
    rw [hinit_eq]
    have hc1 := hp1 a [] none; rw [List.append_nil] at hc1
    cases hfl : fl
    · have hfl' : (a.head? == some true) = false := hfl
      simp only [hfl', Bool.false_eq_true, ↓reduceIte]
      have ho₂ := h₂.outputsFun a
      simp only [TM2OutputsInTime, Option.map_some] at ho₂
      have hl2 : (f₂ a).length ≤ p2.eval a.length := by
        simpa [p2, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₂ a
      have hp3 : ∀ (s1 : List Bool) (t₂ : List (h₂.tm.Γ h₂.tm.k₀)) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] s1⟩
            ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (s1.reverse.map h₂.inputAlphabet.invFun ++ t₂)) [] []⟩
            (s1.length + 1) := by
        intro s1; induction s1 with
        | nil =>
          intro t₂ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
            cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
        | cons b bs ih =>
          intro t₂ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] (b :: bs)⟩ =
              some ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: t₂)) [] bs⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
            have hk : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] bs (Sum.inr (Sum.inl h₂.tm.k₀)) = t₂ := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
              cond_true, Option.getD_some, bin_upd_1, hk, bin_upd_inr_inl, upd_upd, Function.update_self]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₂.inputAlphabet.invFun b :: t₂) (some b))
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
        ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => some (Sum.inr (Sum.inr 5)),
         ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm emp₁ c.stk [] []⟩
      have hsim₂ : ∀ s c,
          (flip bind h₂.tm.step)^[s] (some c) = some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))) →
          (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) := by
        intro s; induction s with
        | zero => intro c hc; simp at hc ⊢; subst hc; rfl
        | succ s ih =>
          intro c hc
          rw [Function.iterate_succ_apply] at hc ⊢
          change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
          change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
          cases c with | mk l v S => cases l with
            | none => change (flip bind h₂.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
            | some l₂ =>
              have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                  some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
                change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂))
                  ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm emp₁ S [] [])) = _
                rw [liftBin₂_aux h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
                dsimp only [emb₂]; cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
              rw [hs]; exact ih _ hc
      have hp5 : ∀ (s : List (h₂.tm.Γ h₂.tm.k₁)) (tmp : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ s) [] tmp⟩
            ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (none, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ [] ((s.map h₂.outputAlphabet).reverse ++ tmp)⟩
            (s.length + 1) := by
        intro s; induction s with
        | nil =>
          intro tmp v₂ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ []) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = [] := by simp [binStk, emp₂]
          simp only [M, ifHeadTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
            Option.isSome_none, cond_false, bin_upd_inr_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
          have hu2 : Function.update emp₂ h₂.tm.k₁ [] = emp₂ := upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₁
          rw [hu2]; rfl
        | cons x xs ih =>
          intro tmp v₂ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp⟩ =
              some ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (some (h₂.outputAlphabet x), false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ xs) [] (h₂.outputAlphabet x :: tmp)⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
            have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = x :: xs := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
              Option.isSome_some, cond_true, Option.getD_some, bin_upd_inr_inl, bin_upd_1, upd_upd]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₂.outputAlphabet x :: tmp) v₂ (some (h₂.outputAlphabet x)))
          rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      have hc3 := hp3 a.reverse [] none
      rw [upd_emp_nil, List.reverse_reverse, List.append_nil] at hc3
      have hS₂i : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun a) = (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)).stk := by
        funext k; by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [Function.update, initList, emp₂]
        · simp [Function.update, initList, emp₂, hk]
      have hS₂f : (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))).stk = Function.update emp₂ h₂.tm.k₁ (List.map h₂.outputAlphabet.invFun (f₂ a)) := by
        funext k; by_cases hk : k = h₂.tm.k₁
        · subst hk; simp [Function.update, haltList, emp₂]
        · simp [Function.update, haltList, emp₂, hk]
      rw [hS₂i] at hc3
      have hrun2 : ReachesT M.step (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)))
          (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) (h₂.time.eval a.length) :=
        ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
      have hc5 := hp5 (List.map h₂.outputAlphabet.invFun (f₂ a)) [] h₂.tm.initialState none
      have hmap2 : (List.map h₂.outputAlphabet.invFun (f₂ a)).map h₂.outputAlphabet = f₂ a := by simp [List.map_map]
      rw [hmap2, List.append_nil, ← hS₂f] at hc5
      have hc6 := hp6 (f₂ a).reverse [] h₁.tm.initialState h₂.tm.initialState none false
      rw [List.reverse_reverse, List.append_nil] at hc6
      have hstep0' : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
          some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by simpa [hfl] using hstep0
      have hc1' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩ (a.length + 1) := by simpa [hfl] using hc1
      have hc3' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩
          (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a))) (a.length + 1) := by
        rw [List.length_reverse] at hc3; exact hc3
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_step hstep0') hc1') hc3') hrun2) hc5) hc6
      rw [hfin] at htot
      refine reaches_mono htot ?_
      simp only [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_map, List.length_reverse, id_eq]
      omega
    · have hfl' : (a.head? == some true) = true := hfl
      simp only [hfl', ↓reduceIte]
      have ho₁ := h₁.outputsFun a
      simp only [TM2OutputsInTime, Option.map_some] at ho₁
      have hl1 : (f₁ a).length ≤ p1.eval a.length := by
        simpa [p1, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₁ a
      have hp2 : ∀ (s1 : List Bool) (t₁ : List (h₁.tm.Γ h₁.tm.k₀)) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (o, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] s1⟩
            ⟨some (Sum.inl h₁.tm.main), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (s1.reverse.map h₁.inputAlphabet.invFun ++ t₁)) emp₂ [] []⟩
            (s1.length + 1) := by
        intro s1; induction s1 with
        | nil =>
          intro t₁ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
            cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
        | cons b bs ih =>
          intro t₁ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (o, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] (b :: bs)⟩ =
              some ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (h₁.inputAlphabet.invFun b :: t₁)) emp₂ [] bs⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
            have hk : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] bs (Sum.inl h₁.tm.k₀) = t₁ := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
              cond_true, Option.getD_some, bin_upd_1, hk, bin_upd_inl, upd_upd, Function.update_self]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₁.inputAlphabet.invFun b :: t₁) (some b))
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
        ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 4)),
         ((c.var, h₂.tm.initialState), (none, true)), binStk h₁.tm h₂.tm c.stk emp₂ [] []⟩
      have hsim₁ : ∀ s c,
          (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
          (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
        intro s; induction s with
        | zero => intro c hc; simp at hc ⊢; subst hc; rfl
        | succ s ih =>
          intro c hc
          rw [Function.iterate_succ_apply] at hc ⊢
          change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
          change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
          cases c with | mk l v S => cases l with
            | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
            | some l₁ =>
              have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                  some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
                change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁))
                  ((v, h₂.tm.initialState), (none, true)) (binStk h₁.tm h₂.tm S emp₂ [] [])) = _
                rw [liftBin₁_aux h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁) v h₂.tm.initialState (none, true) S emp₂ [] []]
                dsimp only [emb₁]; cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
              rw [hs]; exact ih _ hc
      have hp4 : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (o, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ [] tmp⟩
            ⟨some (Sum.inr (Sum.inr 6)), ((v₁, h₂.tm.initialState), (none, true)),
              binStk h₁.tm h₂.tm emp₁ emp₂ [] ((s.map h₁.outputAlphabet).reverse ++ tmp)⟩
            (s.length + 1) := by
        intro s; induction s with
        | nil =>
          intro tmp v₁ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ [] tmp (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
          simp only [M, ifHeadTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
            Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
          have hu1 : Function.update emp₁ h₁.tm.k₁ [] = emp₁ := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
          rw [hu1]; rfl
        | cons x xs ih =>
          intro tmp v₁ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (o, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ [] tmp⟩ =
              some ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (some (h₁.outputAlphabet x), true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ [] (h₁.outputAlphabet x :: tmp)⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
            have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ [] tmp (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
              Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_1, upd_upd]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
          rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      have hc2 := hp2 a.reverse [] none
      rw [upd_emp_nil, List.reverse_reverse, List.append_nil] at hc2
      have hS₁i : Function.update emp₁ h₁.tm.k₀ (List.map h₁.inputAlphabet.invFun a) = (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)).stk := by
        funext k; by_cases hk : k = h₁.tm.k₀
        · subst hk; simp [Function.update, initList, emp₁]
        · simp [Function.update, initList, emp₁, hk]
      have hS₁f : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk = Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
        funext k; by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [Function.update, haltList, emp₁]
        · simp [Function.update, haltList, emp₁, hk]
      rw [hS₁i] at hc2
      have hrun1 : ReachesT M.step (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)))
          (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
        ⟨⟨⟨ho₁.steps, hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
      have hc4 := hp4 (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
      have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
      rw [hmap1, List.append_nil, ← hS₁f] at hc4
      have hc6 := hp6 (f₁ a).reverse [] h₁.tm.initialState h₂.tm.initialState none true
      rw [List.reverse_reverse, List.append_nil] at hc6
      have hstep0' : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
          some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by simpa [hfl] using hstep0
      have hc1' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩
          ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩ (a.length + 1) := by simpa [hfl] using hc1
      have hc2' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩
          (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a))) (a.length + 1) := by
        rw [List.length_reverse] at hc2; exact hc2
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_step hstep0') hc1') hc2') hrun1) hc4) hc6
      rw [hfin] at htot
      refine reaches_mono htot ?_
      simp only [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_map, List.length_reverse, id_eq]
      omega
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

/-! ### Part 1.5: Bounded iteration (`poly_iter`) -/

section Iter

abbrev itK (tm : FinTM2) : Type := tm.K ⊕ Fin 3
abbrev itΛ (tm : FinTM2) : Type := tm.Λ ⊕ tm.K ⊕ Fin 6
abbrev itσ (tm : FinTM2) : Type := tm.σ × (Option Bool × Option Bool)
abbrev itΓ (tm : FinTM2) : itK tm → Type
  | Sum.inl k => tm.Γ k
  | Sum.inr _ => Bool

def itDec (tm : FinTM2) : DecidableEq (itK tm) :=
  letI := tm.kDecidableEq
  inferInstanceAs (DecidableEq (tm.K ⊕ Fin 3))

def itStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool) :
    ∀ k : itK tm, List (itΓ tm k)
  | Sum.inl k => S k
  | Sum.inr 0 => s0
  | Sum.inr 1 => s1
  | Sum.inr 2 => s2

lemma it_upd_inl (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool)
    (k : tm.K) (v : List (tm.Γ k)) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inl k) v =
    itStk tm (@Function.update tm.K (fun x => List (tm.Γ x)) tm.kDecidableEq S k v) s0 s1 s2 := by
  funext x; cases x with
  | inl k' =>
    dsimp only [Function.update, itStk]
    by_cases hk : k' = k
    · subst hk; simp only [dif_pos]
    · simp only [dif_neg hk, dif_neg (show (Sum.inl k' : itK tm) ≠ Sum.inl k from fun e => hk (Sum.inl.inj e))]
  | inr i => fin_cases i <;> (dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e))

lemma it_upd_0 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 0) v = itStk tm S v s1 s2 := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

lemma it_upd_1 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 1) v = itStk tm S s0 v s2 := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

lemma it_upd_2 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 2) v = itStk tm S s0 s1 v := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

def liftIt (tm : FinTM2) :
    Stmt tm.Γ tm.Λ tm.σ → Stmt (itΓ tm) (itΛ tm) (itσ tm)
  | push k f q => push (Sum.inl k) (fun v => f v.1) (liftIt tm q)
  | peek k f q => peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftIt tm q)
  | pop k f q => pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftIt tm q)
  | load f q => load (fun v => (f v.1, v.2)) (liftIt tm q)
  | branch p q₁ q₂ => branch (fun v => p v.1) (liftIt tm q₁) (liftIt tm q₂)
  | goto l => goto (fun v => Sum.inl (l v.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr 4))

lemma liftIt_aux (tm : FinTM2)
    (q : Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (ex : Option Bool × Option Bool)
    (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool) :
    @stepAux (itK tm) (itΓ tm) (itΛ tm) (itσ tm) (itDec tm) (liftIt tm q) (v, ex)
      (itStk tm S s0 s1 s2) =
      let c := @stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq q v S
      ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 4)),
       (c.var, ex), itStk tm c.stk s0 s1 s2⟩ := by
  letI d1 : DecidableEq tm.K := tm.kDecidableEq
  letI dc : DecidableEq (itK tm) := itDec tm
  induction q generalizing v S with
  | push k f q ih =>
    have hupd := it_upd_inl tm S s0 s1 s2 k (f v :: S k)
    change @stepAux _ _ _ _ dc (liftIt tm q) (v, ex)
        (@Function.update _ _ dc (itStk tm S s0 s1 s2) (Sum.inl k) (f v :: S k)) = _
    rw [Subsingleton.elim dc (itDec tm), hupd]
    exact ih v (@Function.update _ _ d1 S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    have hupd := it_upd_inl tm S s0 s1 s2 k (S k).tail
    change @stepAux _ _ _ _ dc (liftIt tm q) (f v (S k).head?, ex)
        (@Function.update _ _ dc (itStk tm S s0 s1 s2) (Sum.inl k) (S k).tail) = _
    rw [Subsingleton.elim dc (itDec tm), hupd]
    exact ih (f v (S k).head?) (@Function.update _ _ d1 S k (S k).tail)
  | load f q ih => exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v) _ _ = _
    cases hp : p v
    · simpa [stepAux, hp] using ih₂ v S
    · simpa [stepAux, hp] using ih₁ v S
  | goto _ => rfl
  | halt => rfl

/-- Iteration machine parameterized by an explicit enumeration `e : Fin nK ≃ hs.tm.K`. -/
def iterTM {step : List Bool → List Bool} (hs : TM2ComputableInPolyTime id id step)
    {nK : ℕ} (e : Fin nK ≃ hs.tm.K) : FinTM2 where
  K := itK hs.tm
  kDecidableEq := itDec hs.tm
  kFin := by letI := hs.tm.kFin; unfold itK; infer_instance
  k₀ := Sum.inr 0
  k₁ := Sum.inr 0
  Γ := itΓ hs.tm
  Λ := itΛ hs.tm
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := hs.tm.ΛFin; letI := hs.tm.kFin; unfold itΛ; infer_instance
  σ := itσ hs.tm
  initialState := (hs.tm.initialState, (none, none))
  σFin := by letI := hs.tm.σFin; unfold itσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l => liftIt hs.tm (hs.tm.m l)
    | Sum.inr (Sum.inr 0) =>
      pop (Sum.inr 0) (fun v o => (v.1, (o, v.2.2)))
        (pop (Sum.inr 0) (fun v o => (v.1, (v.2.1, o)))
          (branch (fun v => (v.2.1 == some true) && v.2.2.isSome)
            (push (Sum.inr 1) (fun v => v.2.2.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
            (goto (fun _ => Sum.inr (Sum.inr 1)))))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr 1) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (goto (fun _ => Sum.inr (Sum.inr 2)))
          (load (fun _ => (hs.tm.initialState, (none, none))) halt))
    | Sum.inr (Sum.inr 2) =>
      pop (Sum.inr 0) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 2) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 2))))
          (goto (fun _ => Sum.inr (Sum.inr 3))))
    | Sum.inr (Sum.inr 3) =>
      pop (Sum.inr 2) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl hs.tm.k₀) (fun v => hs.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 3))))
          (load (fun _ => (hs.tm.initialState, (none, none)))
            (goto (fun _ => Sum.inl hs.tm.main))))
    | Sum.inr (Sum.inr 4) =>
      pop (Sum.inl hs.tm.k₁) (fun v o => (v.1, (o.map hs.outputAlphabet, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 2) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (goto (fun _ => Sum.inr (Sum.inr 5))))
    | Sum.inr (Sum.inr 5) =>
      pop (Sum.inr 2) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 0) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ =>
            if h : 0 < nK then Sum.inr (Sum.inl (e ⟨0, h⟩)) else Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inl k) =>
      peek (Sum.inl k) (fun v o => (v.1, (none, if o.isSome then some true else none)))
        (branch (fun v => v.2.2.isSome)
          (pop (Sum.inl k) (fun v _ => (v.1, (none, none)))
            (goto (fun _ => Sum.inr (Sum.inl k))))
          (goto (fun _ =>
            if h : (e.symm k).val + 1 < nK then
              Sum.inr (Sum.inl (e ⟨(e.symm k).val + 1, h⟩))
            else Sum.inr (Sum.inr 1))))

lemma iterTM_reaches {step : List Bool → List Bool} (hs : TM2ComputableInPolyTime id id step)
    {nK : ℕ} (e : Fin nK ≃ hs.tm.K) (c s : List Bool) (B : ℕ)
    (hb : ∀ i ≤ c.length, (step^[i] s).length ≤ B) :
    ReachesT (iterTM hs e).step
      (initList (iterTM hs e) (encPair c s))
      (haltList (iterTM hs e) (step^[c.length] s))
      ((c.length + 1) + c.length * (1 + 2 * (B + 1) + hs.time.eval B +
        2 * (B + 1) + nK * (B + tmMaxPush hs.tm * hs.time.eval B + 1)) + 1) := by
  let M := iterTM hs e
  letI := hs.tm.kDecidableEq
  letI := M.kDecidableEq
  let empS : ∀ k, List (hs.tm.Γ k) := fun _ => []
  have hclear : ∀ (m j : ℕ) (hm : m = nK - j) (hj : j ≤ nK)
      (S : ∀ k, List (hs.tm.Γ k)) (s0 s1 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool)
      (Kbd : ℕ) (hS : ∀ k, (S k).length ≤ Kbd),
      (∀ i : Fin nK, i.val < j → S (e i) = []) →
      (j = nK → ex = (none, none)) →
      ∃ v', ReachesT M.step
        ⟨some (if h : j < nK then Sum.inr (Sum.inl (e ⟨j, h⟩)) else Sum.inr (Sum.inr 1)),
          (v, ex), itStk hs.tm S s0 s1 []⟩
        ⟨some (Sum.inr (Sum.inr 1)), (v', (none, none)), itStk hs.tm empS s0 s1 []⟩
        ((nK - j) * (Kbd + 1)) := by
    intro m; induction m with
    | zero =>
      intro j hm hj S s0 s1 v ex Kbd hS hdone hex
      have hge : ¬ (j < nK) := by omega
      simp only [hge, ↓reduceDIte, Nat.sub_eq_zero_of_le hj, Nat.zero_mul]
      have hSe : S = empS := by
        funext k
        have h := hdone (e.symm k) (by have := (e.symm k).isLt; omega)
        rwa [Equiv.apply_symm_apply] at h
      subst hSe
      have hex0 : ex = (none, none) := hex (by omega)
      subst hex0
      exact ⟨v, ⟨⟨⟨0, rfl⟩, Nat.zero_le _⟩⟩⟩
    | succ m ih =>
      intro j hm hj S s0 s1 v ex Kbd hS hdone _
      have hlt : j < nK := by omega
      simp only [hlt, ↓reduceDIte]
      let k := e ⟨j, hlt⟩
      have hclrk : ∀ (l : List (hs.tm.Γ k)) (ex' : Option Bool × Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inl k)), (v, ex'), itStk hs.tm (Function.update S k l) s0 s1 []⟩
            ⟨some (if h : j + 1 < nK then Sum.inr (Sum.inl (e ⟨j + 1, h⟩)) else Sum.inr (Sum.inr 1)),
              (v, (none, none)), itStk hs.tm (Function.update S k []) s0 s1 []⟩
            (l.length + 1) := by
        intro l; induction l with
        | nil =>
          intro ex'; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inl k))) _ _) = _
          have hhd : itStk hs.tm (Function.update S k []) s0 s1 [] (Sum.inl k) = [] := by simp [itStk]
          have hsym : (e.symm k).val = j := by simp [k]
          simp only [M, iterTM, stepAux, hhd, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte, cond_false, hsym]; rfl
        | cons x xs ihx =>
          intro ex'
          have hst : M.step ⟨some (Sum.inr (Sum.inl k)), (v, ex'), itStk hs.tm (Function.update S k (x :: xs)) s0 s1 []⟩ =
              some ⟨some (Sum.inr (Sum.inl k)), (v, (none, none)), itStk hs.tm (Function.update S k xs) s0 s1 []⟩ := by
            change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inl k))) _ _) = _
            have hhd : itStk hs.tm (Function.update S k (x :: xs)) s0 s1 [] (Sum.inl k) = x :: xs := by simp [itStk]
            simp only [M, iterTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
              ↓reduceIte, cond_true, it_upd_inl, upd_upd]; rfl
          exact reaches_mono (reaches_trans (reaches_step hst) (ihx (none, none))) (by simp; omega)
      have hupdS : Function.update S k (S k) = S := by
        funext k'; by_cases hk : k' = k
        · subst hk; simp
        · simp [Function.update, hk]
      have hstep_k := hclrk (S k) ex
      rw [hupdS] at hstep_k
      have hdone' : ∀ i : Fin nK, i.val < j + 1 → (Function.update S k []) (e i) = [] := by
        intro i hi
        by_cases heq : i.val = j
        · have hik : e i = k := by simp [k]; congr 1; exact Fin.ext heq
          rw [hik]; simp
        · have hne : e i ≠ k := fun h => heq (by have := congrArg (fun x => (e.symm x).val) h; simpa [k] using this)
          simp [Function.update, hne, hdone i (by omega)]
      have hS' : ∀ k', ((Function.update S k []) k').length ≤ Kbd := by
        intro k'; by_cases hk : k' = k
        · subst hk; simp
        · simp [Function.update, hk, hS k']
      obtain ⟨v', hrest⟩ := ih (j + 1) (by omega) (by omega) (Function.update S k []) s0 s1 v (none, none) Kbd hS' hdone' (fun _ => rfl)
      refine ⟨v', reaches_mono (reaches_trans hstep_k hrest) ?_⟩
      have hlk := hS k
      have : nK - j = (nK - (j + 1)) + 1 := by omega
      rw [this, Nat.succ_mul]; omega
  -- Phase 0: parse c
  have hp0 : ∀ (cs s0 s1 : List Bool) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, ex), itStk hs.tm empS (encPair cs s0) s1 []⟩
        ⟨some (Sum.inr (Sum.inr 1)), (hs.tm.initialState, (some false, some false)), itStk hs.tm empS s0 (cs.reverse ++ s1) []⟩
        (cs.length + 1) := by
    intro cs; induction cs with
    | nil =>
      intro s0 s1 ex; refine reaches_step ?_
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
      simp only [M, iterTM, stepAux, itStk, encPair, encSelf_nil, List.head?_cons, List.tail_cons,
        List.head?_nil, List.tail_nil, Bool.false_eq_true, cond_false, it_upd_0, List.reverse_nil, List.nil_append]; rfl
    | cons b bs ih =>
      intro s0 s1 ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, ex), itStk hs.tm empS (encPair (b :: bs) s0) s1 []⟩ =
          some ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, (some true, some b)), itStk hs.tm empS (encPair bs s0) (b :: s1) []⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, encPair, encSelf_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_and, cond_true,
          beq_self_eq_true, Option.getD_some, it_upd_0, it_upd_1]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s0 (b :: s1) (some true, some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  -- Helper phases 2,3,4,5
  have hp2 : ∀ (s0 s1 s2 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 2)), (v, ex), itStk hs.tm empS s0 s1 s2⟩
        ⟨some (Sum.inr (Sum.inr 3)), (v, (none, none)), itStk hs.tm empS [] s1 (s0.reverse ++ s2)⟩
        (s0.length + 1) := by
    intro s0; induction s0 with
    | nil =>
      intro s1 s2 v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_0, List.reverse_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s1 s2 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 2)), (v, ex), itStk hs.tm empS (b :: bs) s1 s2⟩ =
          some ⟨some (Sum.inr (Sum.inr 2)), (v, (some b, none)), itStk hs.tm empS bs s1 (b :: s2)⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_0, it_upd_2]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (b :: s2) v (some b, none))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp3 : ∀ (s2 s1 : List Bool) (t : List (hs.tm.Γ hs.tm.k₀)) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 3)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 s2⟩
        ⟨some (Sum.inl hs.tm.main), (hs.tm.initialState, (none, none)),
          itStk hs.tm (Function.update empS hs.tm.k₀ (s2.reverse.map hs.inputAlphabet.invFun ++ t)) [] s1 []⟩
        (s2.length + 1) := by
    intro s2; induction s2 with
    | nil =>
      intro s1 t v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_2, List.reverse_nil, List.map_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s1 t v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 3)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 (b :: bs)⟩ =
          some ⟨some (Sum.inr (Sum.inr 3)), (v, (some b, none)),
            itStk hs.tm (Function.update empS hs.tm.k₀ (hs.inputAlphabet.invFun b :: t)) [] s1 bs⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        have hhd : itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 bs (Sum.inl hs.tm.k₀) = t := by simp [itStk]
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_2, hhd, it_upd_inl, upd_upd, Function.update_self]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (hs.inputAlphabet.invFun b :: t) v (some b, none))
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp4 : ∀ (l : List (hs.tm.Γ hs.tm.k₁)) (s1 s2 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 4)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₁ l) [] s1 s2⟩
        ⟨some (Sum.inr (Sum.inr 5)), (v, (none, none)), itStk hs.tm empS [] s1 ((l.map hs.outputAlphabet).reverse ++ s2)⟩
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
      intro s1 s2 v ex; refine reaches_step ?_
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
      have hhd : itStk hs.tm (Function.update empS hs.tm.k₁ []) [] s1 s2 (Sum.inl hs.tm.k₁) = [] := by simp [itStk, empS]
      simp only [M, iterTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
        Option.isSome_none, cond_false, it_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
      have hu1 : Function.update empS hs.tm.k₁ [] = empS := upd_emp_nil (Γ := hs.tm.Γ) hs.tm.k₁
      rw [hu1]; rfl
    | cons x xs ih =>
      intro s1 s2 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 4)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₁ (x :: xs)) [] s1 s2⟩ =
          some ⟨some (Sum.inr (Sum.inr 4)), (v, (some (hs.outputAlphabet x), none)),
            itStk hs.tm (Function.update empS hs.tm.k₁ xs) [] s1 (hs.outputAlphabet x :: s2)⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
        have hhd : itStk hs.tm (Function.update empS hs.tm.k₁ (x :: xs)) [] s1 s2 (Sum.inl hs.tm.k₁) = x :: xs := by simp [itStk]
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, cond_true, Option.getD_some, hhd, it_upd_inl, it_upd_2, upd_upd, Function.update_self]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (hs.outputAlphabet x :: s2) v (some (hs.outputAlphabet x), none))
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp5 : ∀ (s2 s0 s1 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 5)), (v, ex), itStk hs.tm empS s0 s1 s2⟩
        ⟨some (if h : 0 < nK then Sum.inr (Sum.inl (e ⟨0, h⟩)) else Sum.inr (Sum.inr 1)),
          (v, (none, none)), itStk hs.tm empS (s2.reverse ++ s0) s1 []⟩
        (s2.length + 1) := by
    intro s2; induction s2 with
    | nil =>
      intro s0 s1 v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_2, List.reverse_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s0 s1 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 5)), (v, ex), itStk hs.tm empS s0 s1 (b :: bs)⟩ =
          some ⟨some (Sum.inr (Sum.inr 5)), (v, (some b, none)), itStk hs.tm empS (b :: s0) s1 bs⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_2, it_upd_0]; rfl
      have htot := reaches_trans (reaches_step hst) (ih (b :: s0) s1 v (some b, none))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  -- Phase loop
  have hloop : ∀ (cnt : List Bool) (cur : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      (∀ i ≤ cnt.length, (step^[i] cur).length ≤ B) →
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), (v, ex), itStk hs.tm empS cur cnt []⟩
        ⟨none, (hs.tm.initialState, (none, none)), itStk hs.tm empS (step^[cnt.length] cur) [] []⟩
        (cnt.length * (1 + 2 * (B + 1) + hs.time.eval B +
          2 * (B + 1) + nK * (B + tmMaxPush hs.tm * hs.time.eval B + 1)) + 1) := by
    intro cnt; induction cnt with
    | nil =>
      intro cur v ex _
      refine reaches_mono (reaches_step ?_) (by simp)
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
      simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
        cond_false, it_upd_1]; rfl
    | cons b bs ih =>
      intro cur v ex hbd
      have hcur_le : cur.length ≤ B := hbd 0 (Nat.zero_le _)
      have hnxt_le : (step cur).length ≤ B := hbd 1 (by simp)
      have hst1 : M.step ⟨some (Sum.inr (Sum.inr 1)), (v, ex), itStk hs.tm empS cur (b :: bs) []⟩ =
          some ⟨some (Sum.inr (Sum.inr 2)), (v, (some b, none)), itStk hs.tm empS cur bs []⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, it_upd_1]; rfl
      have h2 := hp2 cur bs [] v (some b, none); rw [List.append_nil] at h2
      have h3 := hp3 cur.reverse bs [] v (none, none)
      have hu0 : Function.update empS hs.tm.k₀ [] = empS := upd_emp_nil (Γ := hs.tm.Γ) hs.tm.k₀
      rw [hu0, List.reverse_reverse, List.append_nil] at h3
      have hSi : Function.update empS hs.tm.k₀ (List.map hs.inputAlphabet.invFun cur) =
          (initList hs.tm (List.map hs.inputAlphabet.invFun cur)).stk := by
        funext k; by_cases hk : k = hs.tm.k₀
        · subst hk; simp [Function.update, initList, empS]
        · simp [Function.update, initList, empS, hk]
      rw [hSi] at h3
      -- Run hs.tm on cur
      have ho := hs.outputsFun cur
      simp only [TM2OutputsInTime, Option.map_some] at ho
      let emb : hs.tm.Cfg → M.Cfg := fun cfg =>
        ⟨match cfg.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 4)),
          (cfg.var, (none, none)), itStk hs.tm cfg.stk [] bs []⟩
      have hsim : ∀ t cfg,
          (flip bind hs.tm.step)^[t] (some cfg) =
            some (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))) →
          (flip bind M.step)^[t] (some (emb cfg)) =
            some (emb (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur)))) := by
        intro t; induction t with
        | zero => intro cfg hcfg; simp at hcfg ⊢; subst hcfg; rfl
        | succ t iht =>
          intro cfg hcfg
          rw [Function.iterate_succ_apply] at hcfg ⊢
          change (flip bind hs.tm.step)^[t] (hs.tm.step cfg) = _ at hcfg
          change (flip bind M.step)^[t] (M.step (emb cfg)) = _
          cases cfg with | mk l v' S' => cases l with
            | none => change (flip bind hs.tm.step)^[t] none = _ at hcfg; rw [iter_bind_none] at hcfg; cases hcfg
            | some l₀ =>
              have hms : M.step (emb ⟨some l₀, v', S'⟩) =
                  some (emb (@stepAux hs.tm.K hs.tm.Γ hs.tm.Λ hs.tm.σ hs.tm.kDecidableEq (hs.tm.m l₀) v' S')) := by
                change some (@stepAux _ _ _ _ (itDec hs.tm) (liftIt hs.tm (hs.tm.m l₀)) (v', (none, none))
                  (itStk hs.tm S' [] bs [])) = _
                rw [liftIt_aux hs.tm (hs.tm.m l₀) v' (none, none) S' [] bs []]
                dsimp only [emb]
                cases (stepAux (hs.tm.m l₀) v' S') with | mk l' v'' S'' => cases l' <;> rfl
              rw [hms]; exact iht _ hcfg
      have hrun : ReachesT M.step
          (emb (initList hs.tm (List.map hs.inputAlphabet.invFun cur)))
          (emb (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))))
          (hs.time.eval B) :=
        ⟨⟨⟨ho.steps, hsim ho.steps _ ho.evals_in_steps⟩,
          le_trans ho.steps_le_m (poly_eval_mono hs.time hcur_le)⟩⟩
      -- Note: all stacks after running hs.tm have length ≤ B + tmMaxPush * hs.time.eval B
      -- We only drained k1 to tmp; k1 is now empty, other stacks unchanged ≤ Kbd
      have hS_bd : ∀ k, ((haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))).stk k).length ≤
          B + tmMaxPush hs.tm * hs.time.eval B := by
        intro k
        have hlen := evals_len_le hs.tm ho.steps
          (initList hs.tm (List.map hs.inputAlphabet.invFun cur))
          (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))) ho.evals_in_steps k
        have h0_le : ((initList hs.tm (List.map hs.inputAlphabet.invFun cur)).stk k).length ≤ cur.length := by
          simp only [initList]; split_ifs with hk
          · exact le_of_eq ((hlen_mpr hk (List.map hs.inputAlphabet.invFun cur)).trans (List.length_map _))
          · simp
        calc _ ≤ cur.length + ho.steps * tmMaxPush hs.tm := le_trans hlen (Nat.add_le_add_right h0_le _)
          _ ≤ B + hs.time.eval B * tmMaxPush hs.tm := Nat.add_le_add hcur_le (Nat.mul_le_mul_right _ (le_trans ho.steps_le_m (poly_eval_mono hs.time hcur_le)))
          _ = B + tmMaxPush hs.tm * hs.time.eval B := by ring
      have hSf : (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))).stk =
          Function.update empS hs.tm.k₁ (List.map hs.outputAlphabet.invFun (step cur)) := by
        funext k; by_cases hk : k = hs.tm.k₁
        · subst hk; simp [Function.update, haltList, empS]
        · simp [Function.update, haltList, empS, hk]
      have h4 := hp4 (List.map hs.outputAlphabet.invFun (step cur)) bs [] hs.tm.initialState (none, none)
      have hmap : (List.map hs.outputAlphabet.invFun (step cur)).map hs.outputAlphabet = step cur := by simp [List.map_map]
      rw [hmap, List.append_nil, ← hSf] at h4
      have h5 := hp5 (step cur).reverse [] bs hs.tm.initialState (none, none)
      rw [List.reverse_reverse, List.append_nil] at h5
      obtain ⟨v1, hclr⟩ := hclear nK 0 (by omega) (Nat.zero_le _) empS (step cur) bs hs.tm.initialState (none, none)
        (B + tmMaxPush hs.tm * hs.time.eval B) (fun _ => by simp [empS]) (fun i hi => by omega) (fun _ => rfl)
      have hbd' : ∀ i ≤ bs.length, (step^[i] (step cur)).length ≤ B := by
        intro i hi
        have := hbd (i + 1) (by simp; omega)
        rwa [Function.iterate_succ_apply] at this
      have hrest := ih (step cur) v1 (none, none) hbd'
      have hiter_step := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_step hst1) h2) h3) hrun) h4) h5) hclr
      have htot := reaches_trans hiter_step hrest
      simp only [List.length_cons, Function.iterate_succ_apply] at *
      refine reaches_mono htot ?_
      simp only [List.length_map, List.length_reverse, Nat.sub_zero, Nat.succ_mul]
      omega
  -- Combine init, hp0, hloop
  have hinit_eq : initList M (encPair c s) =
      ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, (none, none)), itStk hs.tm empS (encPair c s) [] []⟩ := by
    simp only [initList]
    congr 1; funext x; cases x with
    | inl _ => simp [itStk, M, iterTM, empS]
    | inr i => fin_cases i <;> simp [itStk, M, iterTM]; rfl
  have hc0 := hp0 c s [] (none, none); rw [List.append_nil] at hc0
  have hbd_rev : ∀ i ≤ c.reverse.length, (step^[i] s).length ≤ B := by simpa using hb
  have hcl := hloop c.reverse s hs.tm.initialState (some false, some false) hbd_rev
  have hfin_eq : (⟨none, (hs.tm.initialState, (none, none)), itStk hs.tm empS (step^[c.length] s) [] []⟩ : M.Cfg) =
      haltList M (step^[c.length] s) := by
    simp only [haltList]
    congr 1; funext x; cases x with
    | inl _ => simp [itStk, M, iterTM, empS]
    | inr i => fin_cases i <;> simp [itStk, M, iterTM]; rfl
  rw [hinit_eq, ← hfin_eq]
  have htot := reaches_trans hc0 (by simpa [List.length_reverse] using hcl)
  exact reaches_mono htot (by omega)

lemma poly_comp_reaches {f₁ g : List Bool → List Bool} (hf₁ : PolyTimeFun f₁)
    (tm₂ : FinTM2) (fin₂ : ∀ k, Finite (tm₂.Γ k))
    (e0 : tm₂.Γ tm₂.k₀ ≃ Bool) (e1 : tm₂.Γ tm₂.k₁ ≃ Bool)
    (q₂ : Polynomial ℕ)
    (hrun : ∀ a : List Bool,
      ReachesT tm₂.step
        (initList tm₂ (List.map e0.invFun (f₁ a)))
        (haltList tm₂ (List.map e1.invFun (g a)))
        (q₂.eval a.length)) :
    PolyTimeFun g := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  let M : FinTM2 :=
    { K := binK h₁.tm tm₂
      kDecidableEq := binDec h₁.tm tm₂
      kFin := by letI := h₁.tm.kFin; letI := tm₂.kFin; unfold binK; infer_instance
      k₀ := Sum.inl h₁.tm.k₀
      k₁ := Sum.inr (Sum.inl tm₂.k₁)
      Γ := binΓ h₁.tm tm₂
      Λ := h₁.tm.Λ ⊕ tm₂.Λ ⊕ Fin 2
      main := Sum.inl h₁.tm.main
      ΛFin := by letI := h₁.tm.ΛFin; letI := tm₂.ΛFin; infer_instance
      σ := binσ h₁.tm tm₂
      initialState := ((h₁.tm.initialState, tm₂.initialState), (none, false))
      σFin := by letI := h₁.tm.σFin; letI := tm₂.σFin; unfold binσ; infer_instance
      Γk₀Fin := h₁.tm.Γk₀Fin
      m
        | Sum.inl l₁ => liftBin₁ h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁)
        | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm tm₂ none (tm₂.m l₂)
        | Sum.inr (Sum.inr 0) =>
          pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
            (branch (fun v => v.2.1.isSome)
              (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
              (goto (fun _ => Sum.inr (Sum.inr 1))))
        | Sum.inr (Sum.inr 1) =>
          pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
            (branch (fun v => v.2.1.isSome)
              (push (Sum.inr (Sum.inl tm₂.k₀)) (fun v => e0.invFun (v.2.1.getD false))
                (goto (fun _ => Sum.inr (Sum.inr 1))))
              (load (fun _ => ((h₁.tm.initialState, tm₂.initialState), (none, false)))
                (goto (fun _ => Sum.inr (Sum.inl tm₂.main))))) }
  let pMid : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  refine ⟨⟨⟨M, h₁.inputAlphabet, e1⟩, h₁.time + (pMid + 1) + (pMid + 1) + q₂, fun a => Classical.choice ?_⟩, ?_⟩
  · letI := h₁.tm.kDecidableEq
    letI := tm₂.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    obtain ⟨ho₂⟩ := hrun a
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (tm₂.Γ k) := fun _ => []
    have hmid_len : (f₁ a).length ≤ pMid.eval a.length := by
      simpa [pMid, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using out_len_le h₁ a
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
       ((c.var, tm₂.initialState), (none, false)), binStk h₁.tm tm₂ c.stk emp₂ [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc; rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S => cases l with
          | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (liftBin₁ h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁))
                ((v, tm₂.initialState), (none, false)) (binStk h₁.tm tm₂ S emp₂ [] [])) = _
              rw [liftBin₁_aux h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁) v tm₂.initialState (none, false) S emp₂ [] []]
              dsimp only [emb₁]; cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hinit_eq : initList M (List.map h₁.inputAlphabet.invFun a) =
        emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)) := by
      simp only [initList, emb₁]; congr 1; funext x
      cases x with
      | inl k =>
        dsimp only [binStk, M]; by_cases hk : k = h₁.tm.k₀
        · subst hk; simp only [↓reduceDIte]
        · simp only [hk, show (Sum.inl k : binK h₁.tm tm₂) ≠ Sum.inl h₁.tm.k₀ from fun e => hk (Sum.inl.inj e), ↓reduceDIte]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M]
    have hp1 : ReachesT M.step (initList M (List.map h₁.inputAlphabet.invFun a))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, by rw [hinit_eq]; exact hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    have hdrain₀ : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (o, false)),
            binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ s) emp₂ tmp []⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (none, false)),
            binStk h₁.tm tm₂ emp₁ emp₂ ((s.map h₁.outputAlphabet).reverse ++ tmp) []⟩ (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₁ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        have hhd : binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ []) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
        simp only [M, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        have hu1 : Function.update emp₁ h₁.tm.k₁ [] = emp₁ := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
        rw [hu1]; rfl
      | cons x xs ih =>
        intro tmp v₁ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (o, false)),
              binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp []⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ xs) emp₂ (h₁.outputAlphabet x :: tmp) []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          have hhd : binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
          simp only [M, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_0, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    have hdrain₁ : ∀ (tmp : List Bool) (s₂ : List (tm₂.Γ tm₂.k₀)) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (o, false)),
            binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) tmp []⟩
          ⟨some (Sum.inr (Sum.inl tm₂.main)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
            binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ (tmp.reverse.map e0.invFun ++ s₂)) [] []⟩ (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s₂ v₁ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have hhd : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) [] [] (Sum.inr (Sum.inr 0)) = [] := rfl
        simp only [M, stepAux, hhd, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.map_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s₂ v₁ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (o, false)),
              binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) (b :: bs) []⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (some b, false)),
              binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ (e0.invFun b :: s₂)) bs []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hhd : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) (b :: bs) [] (Sum.inr (Sum.inr 0)) = b :: bs := rfl
          have hhd2 : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) bs [] (Sum.inr (Sum.inl tm₂.k₀)) = s₂ := by simp [binStk]
          simp only [M, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, hhd2, bin_upd_inr_inl, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (e0.invFun b :: s₂) v₁ (some b))
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    let emb₂ : tm₂.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => none,
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm tm₂ emp₁ c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind tm₂.step)^[s] (some c) = some (haltList tm₂ (List.map e1.invFun (g a))) →
        (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList tm₂ (List.map e1.invFun (g a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc; rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind tm₂.step)^[s] (tm₂.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S => cases l with
          | none => change (flip bind tm₂.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq (tm₂.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (liftBin₂ h₁.tm tm₂ none (tm₂.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm tm₂ emp₁ S [] [])) = _
              rw [liftBin₂_aux h₁.tm tm₂ none (tm₂.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
              dsimp only [emb₂]; cases (stepAux (tm₂.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hS1f_eq : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk =
        Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k; by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₁]
      · simp [Function.update, haltList, emp₁, hk]
    have hS2i_eq : Function.update emp₂ tm₂.k₀ (List.map e0.invFun (f₁ a)) =
        (initList tm₂ (List.map e0.invFun (f₁ a))).stk := by
      funext k; by_cases hk : k = tm₂.k₀
      · subst hk; simp [Function.update, initList, emp₂]
      · simp [Function.update, initList, emp₂, hk]
    have hp0 := hdrain₀ (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    rw [hmap1, List.append_nil] at hp0
    have hp0' := reaches_mono hp0 (by simp only [List.length_map]; exact Nat.add_le_add_right hmid_len 1)
    have hp0'' : ReachesT M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
          binStk h₁.tm tm₂ emp₁ emp₂ (f₁ a).reverse []⟩ (pMid.eval a.length + 1) := by
      show ReachesT M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
        binStk h₁.tm tm₂ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk emp₂ [] []⟩ _ _
      rw [hS1f_eq]; exact hp0'
    have hp_d1 := hdrain₁ (f₁ a).reverse [] h₁.tm.initialState none
    have hu2 := upd_emp_nil (Γ := tm₂.Γ) tm₂.k₀
    change ReachesT M.step _ ⟨some (Sum.inr (Sum.inl tm₂.main)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
      binStk h₁.tm tm₂ emp₁ (Function.update (fun k' => []) tm₂.k₀ _) [] []⟩ _ at hp_d1
    rw [List.reverse_reverse, List.append_nil, hu2] at hp_d1
    have hp_d1' := reaches_mono hp_d1 (by simp only [List.length_reverse]; exact Nat.add_le_add_right hmid_len 1)
    have hp_d1'' : ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
          binStk h₁.tm tm₂ emp₁ emp₂ (f₁ a).reverse []⟩
        (emb₂ (initList tm₂ (List.map e0.invFun (f₁ a)))) (pMid.eval a.length + 1) := by
      dsimp only [emb₂]; rw [← hS2i_eq]; exact hp_d1'
    have hp2 : ReachesT M.step (emb₂ (initList tm₂ (List.map e0.invFun (f₁ a))))
        (emb₂ (haltList tm₂ (List.map e1.invFun (g a)))) (q₂.eval a.length) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
    have hhalt_eq : emb₂ (haltList tm₂ (List.map e1.invFun (g a))) = haltList M (List.map e1.invFun (g a)) := by
      simp only [emb₂, haltList]; congr 1; funext x
      cases x with
      | inl _ => simp [binStk, emp₁, M]
      | inr x' => cases x' with
        | inl k =>
          dsimp only [binStk, M]; by_cases hk : k = tm₂.k₁
          · subst hk; simp only [↓reduceDIte]
          · simp only [hk, show (Sum.inr (Sum.inl k) : binK h₁.tm tm₂) ≠ Sum.inr (Sum.inl tm₂.k₁) from
              fun e => hk (Sum.inl.inj (Sum.inr.inj e)), ↓reduceDIte]
        | inr i => fin_cases i <;> simp [binStk, M]
    have hchain := reaches_trans (reaches_trans (reaches_trans hp1 hp0'') hp_d1'') hp2
    rw [hhalt_eq] at hchain
    exact reaches_mono hchain (by simp [Polynomial.eval_add, Polynomial.eval_one])
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

lemma poly_iter {step cList init : List Bool → List Bool}
    (hstep : PolyTimeFun step) (hc : PolyTimeFun cList) (hi : PolyTimeFun init)
    (B : Polynomial ℕ)
    (hb : ∀ x i, i ≤ (cList x).length → (step^[i] (init x)).length ≤ B.eval x.length) :
    PolyTimeFun (fun x => step^[(cList x).length] (init x)) := by
  obtain ⟨hs, finS⟩ := hstep
  obtain ⟨pC, hpC⟩ := poly_out_bound hc
  letI := hs.tm.kFin
  let nK := Fintype.card hs.tm.K
  let e : Fin nK ≃ hs.tm.K := (Fintype.equivFin hs.tm.K).symm
  let q₂ : Polynomial ℕ :=
    (pC + 1) + pC * (1 + 2 * (B + 1) + hs.time.comp B +
      2 * (B + 1) + Polynomial.C nK * (B + Polynomial.C (tmMaxPush hs.tm) * hs.time.comp B + 1)) + 1
  refine poly_comp_reaches (poly_pair hc hi) (iterTM hs e) ?_ (Equiv.refl Bool) (Equiv.refl Bool) q₂ ?_
  · intro k; cases k with
    | inl k => exact finS k
    | inr _ => exact inferInstanceAs (Finite Bool)
  · intro a
    have hr := iterTM_reaches hs e (cList a) (init a) (B.eval a.length) (hb a)
    refine reaches_mono (by
      change ReachesT (iterTM hs e).step
        (initList (iterTM hs e) (List.map (Equiv.refl Bool).invFun (encPair (cList a) (init a))))
        (haltList (iterTM hs e) (List.map (Equiv.refl Bool).invFun (step^[(cList a).length] (init a)))) _
      have hl : List.map (Equiv.refl Bool).invFun (encPair (cList a) (init a)) = encPair (cList a) (init a) := List.map_id _
      have hr' : List.map (Equiv.refl Bool).invFun (step^[(cList a).length] (init a)) = step^[(cList a).length] (init a) := List.map_id _
      exact (hl ▸ hr' ▸ hr)) ?_
    have hcl := hpC a
    simp only [q₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hcl 1) (Nat.mul_le_mul_right _ hcl)) 1

end Iter


-- === sec1c_prims.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Helper: 3-stack `Bool` `FinTM2` builder -/

abbrev BStmt (Λ : Type) := Stmt (fun _ : Fin 3 => Bool) Λ (Option Bool × Option Bool)

def bStk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

@[simp] lemma bStk_0 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 0 = s0 := rfl
@[simp] lemma bStk_1 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 1 = s1 := rfl
@[simp] lemma bStk_2 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 2 = s2 := rfl

lemma b_upd_0 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 0 v = bStk v s1 s2 := by
  funext i; fin_cases i <;> simp [Function.update, bStk]
lemma b_upd_1 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 1 v = bStk s0 v s2 := by
  funext i; fin_cases i <;> simp [Function.update, bStk]
lemma b_upd_2 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 2 v = bStk s0 s1 v := by
  funext i; fin_cases i <;> simp [Function.update, bStk]

abbrev mkBTM (Λ : Type) [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ) : FinTM2 where
  K := Fin 3
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Λ
  main := main
  ΛFin := inferInstance
  σ := Option Bool × Option Bool
  initialState := (none, none)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := m

private lemma mkBTM_step {Λ : Type} [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ)
    (l : Λ) (v : Option Bool × Option Bool) (s : Fin 3 → List Bool) :
    (mkBTM Λ main m).step ⟨some l, v, s⟩ = some (stepAux (m l) v s) := rfl

lemma poly_of_bTM {Λ : Type} [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ)
    (g : List Bool → List Bool) (p : Polynomial ℕ)
    (h : ∀ a : List Bool,
      ReachesT (mkBTM Λ main m).step
        ⟨some main, (none, none), bStk a [] []⟩
        ⟨none, (none, none), bStk (g a) [] []⟩
        (p.eval a.length)) :
    PolyTimeFun g := by
  let M := mkBTM Λ main m
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, p, fun a => Classical.choice ?_⟩, ?_⟩
  · have hr := h a
    have h1 : initList M a = ⟨some main, (none, none), bStk a [] []⟩ := by
      simp only [initList]
      congr 1; funext (i : Fin 3); fin_cases i <;> rfl
    have h2 : (⟨none, (none, none), bStk (g a) [] []⟩ : M.Cfg) = haltList M (g a) := by
      simp only [haltList]
      congr 1; funext (i : Fin 3); fin_cases i <;> rfl
    change Nonempty (EvalsToInTime M.step (initList M (List.map id a)) (some (haltList M (List.map id (g a)))) (p.eval a.length))
    have hm1 : List.map (id : Bool → Bool) a = a := List.map_id a
    have hm2 : List.map (id : Bool → Bool) (g a) = g a := List.map_id (g a)
    rw [hm1, hm2, h1, ← h2]
    exact hr
  · intro _; exact inferInstanceAs (Finite Bool)

/-! ### Part 1.6: Pure specs of primitive operations -/

def decFstAux : List Bool → List Bool → List Bool
  | true :: b :: rest, acc => decFstAux rest (b :: acc)
  | _, acc => acc.reverse

def decFst (x : List Bool) : List Bool := decFstAux x []

def decSnd : List Bool → List Bool
  | true :: _ :: rest => decSnd rest
  | false :: _ :: rest => rest
  | _ => []

def decAppendAux : List Bool → List Bool → List Bool
  | true :: b :: rest, acc => decAppendAux rest (b :: acc)
  | false :: _ :: rest, acc => acc.reverse ++ rest
  | _, acc => acc.reverse

def decAppend (x : List Bool) : List Bool := decAppendAux x []

def decLenLeAux : List Bool → List Bool → Bool
  | true :: b :: rest, acc => decLenLeAux rest (b :: acc)
  | false :: _ :: rest, acc => decide (rest.length ≤ acc.length)
  | _, acc => decide (0 ≤ acc.length)

def decLenLe (x : List Bool) : List Bool := [decLenLeAux x []]

lemma decFstAux_encPair (a b acc : List Bool) :
    decFstAux (encPair a b) acc = acc.reverse ++ a := by
  induction a generalizing acc with
  | nil => simp [encPair, encSelf_nil, decFstAux]
  | cons x xs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decFstAux]
    have := ih (x :: acc)
    simp only [encPair, List.reverse_cons, List.append_assoc, List.singleton_append] at this
    exact this

@[simp] lemma decFst_encPair (a b : List Bool) : decFst (encPair a b) = a := by
  simpa [decFst] using decFstAux_encPair a b []

@[simp] lemma decSnd_encPair (a b : List Bool) : decSnd (encPair a b) = b := by
  induction a with
  | nil => simp [encPair, encSelf_nil, decSnd]
  | cons x xs ih => simpa [encPair, encSelf_cons, List.cons_append, decSnd] using ih

lemma decAppendAux_encPair (a b acc : List Bool) :
    decAppendAux (encPair a b) acc = acc.reverse ++ a ++ b := by
  induction a generalizing acc with
  | nil => simp [encPair, encSelf_nil, decAppendAux]
  | cons x xs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decAppendAux]
    have := ih (x :: acc)
    simp only [encPair, List.reverse_cons, List.append_assoc, List.singleton_append] at this
    simpa [List.append_assoc] using this

@[simp] lemma decAppend_encPair (a b : List Bool) : decAppend (encPair a b) = a ++ b := by
  simpa [decAppend] using decAppendAux_encPair a b []

lemma decLenLeAux_encPair (c y acc : List Bool) :
    decLenLeAux (encPair c y) acc = decide (y.length ≤ c.length + acc.length) := by
  induction c generalizing acc with
  | nil => simp [encPair, encSelf_nil, decLenLeAux]
  | cons b bs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decLenLeAux]
    have := ih (b :: acc)
    simp only [encPair, List.length_cons] at this
    rw [this]; congr 1; apply propext; simp only [List.length_cons]; omega

@[simp] lemma decLenLe_encPair (c y : List Bool) :
    decLenLe (encPair c y) = [decide (y.length ≤ c.length)] := by
  simp [decLenLe, decLenLeAux_encPair]

/-! ### Part 1.7: `PolyTimeFun` proofs for the 12 primitives -/

lemma poly_id : PolyTimeFun id :=
  poly_of_bTM () (fun _ => halt) id 1 fun a =>
    reaches_mono (reaches_step (show (mkBTM Unit () (fun _ => halt)).step ⟨some (), (none, none), bStk a [] []⟩ =
      some ⟨none, (none, none), bStk a [] []⟩ from rfl)) (by simp)

lemma poly_cons (b : Bool) : PolyTimeFun (fun x => b :: x) :=
  poly_of_bTM () (fun _ => push 0 (fun _ => b) halt) (fun x => b :: x) 1 fun a =>
    reaches_mono (reaches_step (by
      rw [mkBTM_step]; simp [stepAux, b_upd_0]; rfl)) (by simp)

lemma poly_tail : PolyTimeFun List.tail :=
  poly_of_bTM () (fun _ => pop 0 (fun _ _ => (none, none)) halt) List.tail 1 fun a =>
    reaches_mono (reaches_step (by
      rw [mkBTM_step]; simp [stepAux, b_upd_0]; rfl)) (by simp)

lemma poly_isEmpty : PolyTimeFun (fun x => [x.isEmpty]) := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => peek 0 (fun _ o => (o, none)) (goto (fun _ => 1))
    | 1 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 1))
          (push 0 (fun v => v.1.isNone) (load (fun _ => (none, none)) halt)))
  refine poly_of_bTM (0 : Fin 2) m (fun x => [x.isEmpty]) (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hs0 : M.step ⟨some 0, (none, none), bStk a [] []⟩ = some ⟨some 1, (a.head?, none), bStk a [] []⟩ := by
    rw [mkBTM_step]; simp [m, stepAux]; rfl
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (a.head?, o), bStk s [] []⟩ ⟨none, (none, none), bStk [a.isEmpty] [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      have hi : a.head?.isNone = a.isEmpty := by cases a <;> rfl
      simp [m, stepAux, b_upd_0, hi]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 1, (a.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 1, (a.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (reaches_trans (reaches_step hs0) (hclr a none)) (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)

lemma poly_headTrue : PolyTimeFun (fun x => [x.head? == some true]) := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => peek 0 (fun _ o => (o, none)) (goto (fun _ => 1))
    | 1 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 1))
          (push 0 (fun v => v.1 == some true) (load (fun _ => (none, none)) halt)))
  refine poly_of_bTM (0 : Fin 2) m (fun x => [x.head? == some true]) (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hs0 : M.step ⟨some 0, (none, none), bStk a [] []⟩ = some ⟨some 1, (a.head?, none), bStk a [] []⟩ := by
    rw [mkBTM_step]; simp [m, stepAux]; rfl
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (a.head?, o), bStk s [] []⟩ ⟨none, (none, none), bStk [a.head? == some true] [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 1, (a.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 1, (a.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (reaches_trans (reaches_step hs0) (hclr a none)) (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)

private def pushListStmt (c : List Bool) : BStmt Unit :=
  c.foldr (fun b q => push 0 (fun _ => b) q) halt

private lemma pushListStmt_aux (c s0 s1 s2 : List Bool) (v : Option Bool × Option Bool) :
    stepAux (pushListStmt c) v (bStk s0 s1 s2) = ⟨none, v, bStk (c.reverse ++ s0) s1 s2⟩ := by
  induction c generalizing s0 with
  | nil => simp [pushListStmt, stepAux]
  | cons b bs ih =>
    simp only [pushListStmt, List.foldr_cons, stepAux, bStk_0, b_upd_0]
    change stepAux (pushListStmt bs) v (bStk (b :: s0) s1 s2) = _
    rw [ih (b :: s0)]
    simp [List.reverse_cons, List.append_assoc]

lemma poly_const (c : List Bool) : PolyTimeFun (fun _ => c) := by
  let m : Unit → BStmt Unit := fun _ =>
    pop 0 (fun _ o => (o, none))
      (branch (fun v => v.1.isSome) (goto (fun _ => ())) (pushListStmt c.reverse))
  refine poly_of_bTM () m (fun _ => c) (Polynomial.X + 1) fun a => ?_
  let M := mkBTM Unit () m
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some (), (o, none), bStk s [] []⟩ ⟨none, (none, none), bStk c [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      simp only [m, stepAux, bStk_0, List.head?_nil, List.tail_nil, b_upd_0, Option.isSome_none, cond_false]
      rw [pushListStmt_aux]; simp; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some (), (o, none), bStk (b :: bs) [] []⟩ = some ⟨some (), (some b, none), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (hclr a none) (by simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one])

lemma poly_rev : PolyTimeFun List.reverse := by
  let m : Fin 3 → BStmt (Fin 3)
    | 0 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 1 (fun v => v.1.getD false) (goto (fun _ => 0))) (goto (fun _ => 1)))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 2 (fun v => v.1.getD false) (goto (fun _ => 1))) (goto (fun _ => 2)))
    | 2 => pop 2 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 2))) halt)
  refine poly_of_bTM (0 : Fin 3) m List.reverse (3 * Polynomial.X + 3) fun a => ?_
  let M := mkBTM (Fin 3) 0 m
  have h0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 0, (o, none), bStk s0 s1 []⟩ ⟨some 1, (none, none), bStk [] (s0.reverse ++ s1) []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 o
      have hs : M.step ⟨some 0, (o, none), bStk (b :: bs) s1 []⟩ = some ⟨some 0, (some b, none), bStk bs (b :: s1) []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h1 : ∀ (s1 s2 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (o, none), bStk [] s1 s2⟩ ⟨some 2, (none, none), bStk [] [] (s1.reverse ++ s2)⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s2 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s2 o
      have hs : M.step ⟨some 1, (o, none), bStk [] (b :: bs) s2⟩ = some ⟨some 1, (some b, none), bStk [] bs (b :: s2)⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_2]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s2) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h2 : ∀ (s2 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (o, none), bStk s0 [] s2⟩ ⟨none, (none, none), bStk (s2.reverse ++ s0) [] []⟩ (s2.length + 1) := by
    intro s2; induction s2 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_2]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 2, (o, none), bStk s0 [] (b :: bs)⟩ = some ⟨some 2, (some b, none), bStk (b :: s0) [] bs⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_2, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have c0 := h0 a [] none; rw [List.append_nil] at c0
  have c1 := h1 a.reverse [] none; rw [List.reverse_reverse, List.append_nil] at c1
  have c2 := h2 a [] none; rw [List.append_nil] at c2
  exact reaches_mono (reaches_trans (reaches_trans c0 c1) c2) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, List.length_reverse]; omega)

lemma poly_encSelf : PolyTimeFun encSelf := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 1 (fun v => v.1.getD false) (goto (fun _ => 0)))
          (push 0 (fun _ => false) (push 0 (fun _ => false) (goto (fun _ => 1)))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (push 0 (fun v => v.1.getD false) (push 0 (fun _ => true) (goto (fun _ => 1))))
          halt)
  refine poly_of_bTM (0 : Fin 2) m encSelf (2 * Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have h0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 0, (o, none), bStk s0 s1 []⟩ ⟨some 1, (none, none), bStk [false, false] (s0.reverse ++ s1) []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 o
      have hs : M.step ⟨some 0, (o, none), bStk (b :: bs) s1 []⟩ = some ⟨some 0, (some b, none), bStk bs (b :: s1) []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h1 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (o, none), bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse.flatMap (fun b => [true, b]) ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 1, (o, none), bStk s0 (b :: bs) []⟩ = some ⟨some 1, (some b, none), bStk (true :: b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (true :: b :: s0) (some b))
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.cons_append, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have c0 := h0 a [] none; rw [List.append_nil] at c0
  have c1 := h1 a.reverse [false, false] none; rw [List.reverse_reverse] at c1
  exact reaches_mono (reaches_trans c0 c1) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, List.length_reverse]; omega)

lemma poly_fst : PolyTimeFun decFst := by
  let m : Fin 3 → BStmt (Fin 3)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 1)) (goto (fun _ => 2)))
    | 2 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 2))) halt)
  refine poly_of_bTM (0 : Fin 3) m decFst (2 * Polynomial.X + 3) fun a => ?_
  let M := mkBTM (Fin 3) 0 m
  have h1 : ∀ (s0 s1 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 s1 []⟩ ⟨some 2, (none, none), bStk [] s1 []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 v
      have hs : M.step ⟨some 1, v, bStk (b :: bs) s1 []⟩ = some ⟨some 1, (some b, none), bStk bs s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih s1 (some b, none))) (by simp; omega)
  have h2 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (o, none), bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 2, (o, none), bStk s0 (b :: bs) []⟩ = some ⟨some 2, (some b, none), bStk (b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (decFstAux s0 s1) [] []⟩ (2 * s0.length + s1.length + 3) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      have c2 := h2 s1 [] none; rw [List.append_nil] at c2
      exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (none, none))) c2) (by simp [decFstAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (none, none))) c2) (by simp [decFstAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        rw [show decFstAux [b₁] s1 = s1.reverse by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (some b₁, none))) c2) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ = some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decFstAux]; omega)
      | false :: b₂ :: r₂ =>
        have hs : M.step ⟨some 0, v, bStk (false :: b₂ :: r₂) s1 []⟩ = some ⟨some 1, (some false, some b₂), bStk r₂ s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 r₂ s1 (some false, some b₂))) c2) (by simp [decFstAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [decFst, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X])

lemma poly_snd : PolyTimeFun decSnd := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (goto (fun _ => 0))
            (branch (fun v => (v.1 == some false) && v.2.isSome) (load (fun _ => (none, none)) halt) (goto (fun _ => 1)))))
    | 1 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 1)) halt)
  refine poly_of_bTM (0 : Fin 2) m decSnd (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hclr1 : ∀ (s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 [] []⟩ ⟨none, (none, none), bStk [] [] []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro v
      have hs : M.step ⟨some 1, v, bStk (b :: bs) [] []⟩ = some ⟨some 1, (some b, none), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b, none))) (by simp; omega)
  have h0 : ∀ (s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 0, v, bStk s0 [] []⟩ ⟨none, (none, none), bStk (decSnd s0) [] []⟩ (s0.length + 2) := by
    intro s0
    induction s0 using decSnd.induct with
    | case1 b rest ih =>
      intro v
      have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) [] []⟩ =
          some ⟨some 0, (some true, some b), bStk rest [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some true, some b))) (by simp; omega)
    | case2 b rest =>
      intro v
      have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) [] []⟩ =
          some ⟨none, (none, none), bStk rest [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_step hs) (by simp [decSnd])
    | case3 s0 h1 h2 =>
      intro v
      cases s0 with
      | nil =>
        have hs : M.step ⟨some 0, v, bStk [] [] []⟩ = some ⟨some 1, (none, none), bStk [] [] []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (hclr1 [] (none, none))) (by simp [decSnd])
      | cons b₁ r₁ =>
        cases r₁ with
        | nil =>
          have hs : M.step ⟨some 0, v, bStk [b₁] [] []⟩ = some ⟨some 1, (some b₁, none), bStk [] [] []⟩ := by
            rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
          rw [show decSnd [b₁] = [] by cases b₁ <;> rfl]
          exact reaches_mono (reaches_trans (reaches_step hs) (hclr1 [] (some b₁, none))) (by simp)
        | cons b₂ r₂ =>
          cases b₁
          · exact absurd rfl (h2 b₂ r₂)
          · exact absurd rfl (h1 b₂ r₂)
  exact reaches_mono (h0 a (none, none)) (by simp [Polynomial.eval_add, Polynomial.eval_X])

lemma poly_append : PolyTimeFun decAppend := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 1))) halt)
  refine poly_of_bTM (0 : Fin 2) m decAppend (2 * Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have h1 : ∀ (s1 s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 v
      have hs : M.step ⟨some 1, v, bStk s0 (b :: bs) []⟩ = some ⟨some 1, (some b, none), bStk (b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b, none))
      rw [List.reverse_cons, List.append_assoc]
      exact reaches_mono htot (by simp; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (decAppendAux s0 s1) [] []⟩ (s0.length + s1.length + 2) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      have c1 := h1 s1 [] (none, none); rw [List.append_nil] at c1
      exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp [decAppendAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c1 := h1 s1 [] (none, none); rw [List.append_nil] at c1
        exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp [decAppendAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c1 := h1 s1 [] (some b₁, none); rw [List.append_nil] at c1
        rw [show decAppendAux [b₁] s1 = s1.reverse by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ = some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decAppendAux]; omega)
      | false :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) s1 []⟩ = some ⟨some 1, (some false, some b), bStk rest s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 rest (some false, some b))) (by simp [decAppendAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [decAppend, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; omega)

lemma poly_lenLe : PolyTimeFun decLenLe := by
  -- 0: parse c into stack 1; 1: pop 1 and 0 in lockstep; 2: clear 0 and push result; 3: clear 1 and push true
  let m : Fin 4 → BStmt (Fin 4)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (pop 0 (fun v o => (v.1, o))
            (branch (fun v => v.2.isSome) (goto (fun _ => 1)) (goto (fun _ => 3))))
          (peek 0 (fun _ o => (o, none)) (goto (fun _ => 2))))
    | 2 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 2))
          (push 0 (fun v => v.1.isNone) (load (fun _ => (none, none)) halt)))
    | 3 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 3))
          (push 0 (fun _ => true) halt))
  refine poly_of_bTM (0 : Fin 4) m decLenLe (2 * Polynomial.X + 4) fun a => ?_
  let M := mkBTM (Fin 4) 0 m
  have h2 : ∀ (y s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (y.head?, o), bStk s0 [] []⟩
        ⟨none, (none, none), bStk [y.isEmpty] [] []⟩ (s0.length + 1) := by
    intro y s0; induction s0 with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      have hi : y.head?.isNone = y.isEmpty := by cases y <;> rfl
      simp [m, stepAux, b_upd_0, hi]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 2, (y.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 2, (y.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  have h3 : ∀ (s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 3, (o, none), bStk [] s1 []⟩
        ⟨none, (none, none), bStk [true] [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl)
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 3, (o, none), bStk [] (b :: bs) []⟩ = some ⟨some 3, (some b, none), bStk [] bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  have h1 : ∀ (c y : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk y c []⟩
        ⟨none, (none, none), bStk [decide (y.length ≤ c.length)] [] []⟩ (y.length + c.length + 2) := by
    intro c; induction c with
    | nil =>
      intro y v
      have hs : M.step ⟨some 1, v, bStk y [] []⟩ = some ⟨some 2, (y.head?, none), bStk y [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl
      have hd : decide (y.length ≤ 0) = y.isEmpty := by cases y <;> simp
      simp only [List.length_nil]
      rw [hd]; exact reaches_mono (reaches_trans (reaches_step hs) (h2 y y none)) (by simp; omega)
    | cons x xs ih =>
      intro y v
      cases y with
      | nil =>
        have hs : M.step ⟨some 1, v, bStk [] (x :: xs) []⟩ = some ⟨some 3, (some x, none), bStk [] xs []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h3 xs (some x))) (by simp; omega)
      | cons b bs =>
        have hs : M.step ⟨some 1, v, bStk (b :: bs) (x :: xs) []⟩ = some ⟨some 1, (some x, some b), bStk bs xs []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih bs (some x, some b))
        have hd : decide ((b :: bs).length ≤ (x :: xs).length) = decide (bs.length ≤ xs.length) := by
          simp only [List.length_cons, Nat.add_le_add_iff_right]
        rw [hd]
        exact reaches_mono htot (by simp only [List.length_cons]; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩
        ⟨none, (none, none), bStk [decLenLeAux s0 s1] [] []⟩ (2 * s0.length + s1.length + 3) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (none, none))) (by simp [decLenLeAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (none, none))) (by simp [decLenLeAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        rw [show decLenLeAux [b₁] s1 = decide (0 ≤ s1.length) by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (some b₁, none))) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ =
            some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decLenLeAux]; omega)
      | false :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) s1 []⟩ =
            some ⟨some 1, (some false, some b), bStk rest s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 rest (some false, some b))) (by simp [decLenLeAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X])


end TM2Prims

-- === sec2_arith.lean ===

private lemma bits_zero_eq : Nat.bits 0 = [] := by decide
private lemma bits_one_eq : Nat.bits 1 = [true] := by decide

/-! ### Part 2.1: Conditional, Boolean, and tuple combinators -/

lemma poly_cond {p t e : List Bool → List Bool}
    (hp : PolyTimeFun p) (ht : PolyTimeFun t) (he : PolyTimeFun e) :
    PolyTimeFun (fun x => if (p x).head? == some true then t x else e x) := by
  let flag : List Bool → List Bool := fun x =>
    if (p x).head? == some true then [true] else []
  have hflag : PolyTimeFun flag :=
    poly_comp hp (poly_ifHead (poly_const [true]) (poly_const []))
  have h := poly_comp (poly_pair hflag poly_id)
    (poly_ifHead (poly_comp poly_snd ht) (poly_comp poly_snd he))
  convert h using 1
  funext x
  simp only [Function.comp_apply, decSnd_encPair, flag]
  by_cases hc : (p x).head? == some true
  · simp [hc, encPair, encSelf_cons]
  · simp [hc, encPair, encSelf_nil]

lemma poly_not {p : List Bool → List Bool} (hp : PolyTimeFun p) :
    PolyTimeFun (fun x => [!((p x).head? == some true)]) := by
  have := poly_cond hp (poly_const [false]) (poly_const [true])
  convert this using 1
  funext x; cases (p x).head? with | none => simp | some b => cases b <;> simp

lemma poly_and {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [(p x).head? == some true && (q x).head? == some true]) := by
  have := poly_cond hp (poly_cond hq (poly_const [true]) (poly_const [false])) (poly_const [false])
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_or {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [(p x).head? == some true || (q x).head? == some true]) := by
  have := poly_cond hp (poly_const [true]) (poly_cond hq (poly_const [true]) (poly_const [false]))
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_boolXor {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [((p x).head? == some true) != ((q x).head? == some true)]) := by
  have := poly_cond hp (poly_cond hq (poly_const [false]) (poly_const [true]))
    (poly_cond hq (poly_const [true]) (poly_const [false]))
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_append2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => f x ++ g x) := by
  have := poly_comp (poly_pair hf hg) poly_append
  convert this using 1; funext x; simp [Function.comp_apply]

lemma poly_lenLe2 {c y : List Bool → List Bool} (hc : PolyTimeFun c) (hy : PolyTimeFun y) :
    PolyTimeFun (fun x => [decide ((y x).length ≤ (c x).length)]) := by
  have := poly_comp (poly_pair hc hy) poly_lenLe
  convert this using 1; funext x; simp [Function.comp_apply]

lemma poly_isEmpty1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => [(f x).isEmpty]) := poly_comp hf poly_isEmpty

lemma poly_headTrue1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => [(f x).head? == some true]) := poly_comp hf poly_headTrue

lemma poly_cons1 (b : Bool) {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => b :: f x) := poly_comp hf (poly_cons b)

lemma poly_tail1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => (f x).tail) := poly_comp hf poly_tail

lemma poly_rev1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => (f x).reverse) := poly_comp hf poly_rev

lemma poly_encSelf1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => encSelf (f x)) := poly_comp hf poly_encSelf

lemma poly_fst1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => decFst (f x)) := poly_comp hf poly_fst

lemma poly_snd1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => decSnd (f x)) := poly_comp hf poly_snd

/-! ### Part 2.2: `Nat` LSB-first arithmetic -/

def natVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * natVal bs

@[simp] lemma natVal_nil : natVal [] = 0 := rfl
@[simp] lemma natVal_cons (b : Bool) (bs : List Bool) :
    natVal (b :: bs) = b.toNat + 2 * natVal bs := rfl

lemma natVal_append (l₁ l₂ : List Bool) :
    natVal (l₁ ++ l₂) = natVal l₁ + 2 ^ l₁.length * natVal l₂ := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih, pow_succ]; ring

lemma natVal_lt_pow (l : List Bool) : natVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih => simp only [natVal_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

lemma natVal_bits (n : ℕ) : natVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bits_zero_eq]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [Nat.bit, bits_zero_eq]
    · have hne : Nat.bit b n ≠ 0 := by
        cases b <;> simp [Nat.bit] at h ⊢ <;> omega
      have hb : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        rw [Nat.bits_append_bit n b (fun hn => by
          cases b
          · exact absurd ⟨rfl, hn⟩ h
          · rfl)]
      rw [hb, natVal_cons, ih]
      cases b <;> simp [Nat.bit] <;> ring

def dropLeadFalse : List Bool → List Bool
  | false :: bs => dropLeadFalse bs
  | l => l

def dropLeadFalseStep (x : List Bool) : List Bool :=
  if x.head? == some false then x.tail else x

lemma dropLeadFalseStep_iter (n : ℕ) (x : List Bool) :
    x.length ≤ n → dropLeadFalseStep^[n] x = dropLeadFalse x := by
  induction n generalizing x with
  | zero =>
    intro h; cases x with
    | nil => rfl
    | cons _ _ => simp at h
  | succ n ih =>
    intro h; cases x with
    | nil =>
      rw [Function.iterate_succ_apply]
      simpa [dropLeadFalseStep, dropLeadFalse] using ih [] (by simp)
    | cons b bs =>
      cases b with
      | false =>
        rw [Function.iterate_succ_apply]
        simpa [dropLeadFalseStep, dropLeadFalse] using ih bs (by simp at h; omega)
      | true =>
        rw [Function.iterate_succ_apply]
        have : dropLeadFalseStep (true :: bs) = true :: bs := by simp [dropLeadFalseStep]
        rw [this]
        have hfix : ∀ k, dropLeadFalseStep^[k] (true :: bs) = true :: bs := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply, this, ihk]
        rw [hfix n]; rfl

lemma dropLeadFalseStep_len_le (i : ℕ) (x : List Bool) :
    (dropLeadFalseStep^[i] x).length ≤ x.length := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (dropLeadFalseStep x).length ≤ x.length := by
      unfold dropLeadFalseStep; split_ifs; cases x <;> simp; exact le_rfl
    exact le_trans (ih _) h1

def natNorm (x : List Bool) : List Bool :=
  (dropLeadFalse x.reverse).reverse

lemma natNorm_length_le (x : List Bool) : (natNorm x).length ≤ x.length := by
  have : ∀ l, (dropLeadFalse l).length ≤ l.length := by
    intro l; induction l with
    | nil => simp [dropLeadFalse]
    | cons b bs ih => cases b <;> simp [dropLeadFalse]; omega
  simpa [natNorm] using this x.reverse

lemma natVal_dropLeadFalse_rev (l : List Bool) :
    natVal (dropLeadFalse l).reverse = natVal l.reverse := by
  induction l with
  | nil => simp [dropLeadFalse]
  | cons b bs ih => cases b <;> simp [dropLeadFalse, natVal_append, ih]

lemma natVal_natNorm (x : List Bool) : natVal (natNorm x) = natVal x := by
  simpa [natNorm] using natVal_dropLeadFalse_rev x.reverse

lemma head_true_dropLeadFalse (l : List Bool) :
    ∀ b bs, dropLeadFalse l = b :: bs → b = true := by
  induction l with
  | nil => intro b bs h; simp [dropLeadFalse] at h
  | cons x xs ih =>
    cases x with
    | false => simpa [dropLeadFalse] using ih
    | true => intro b bs h; simp [dropLeadFalse] at h; exact h.1

lemma head_true_reverse_bits (n : ℕ) :
    ∀ b bs, (Nat.bits n).reverse = b :: bs → b = true := by
  induction n using Nat.binaryRec with
  | zero => intro b bs h; simp [bits_zero_eq] at h
  | bit x n ih =>
    intro b bs h
    by_cases hn : n = 0
    · subst hn; cases x <;> simp [Nat.bit, bits_zero_eq, bits_one_eq] at h; exact h.1
    · have hb : Nat.bits (Nat.bit x n) = x :: Nat.bits n := by
        rw [Nat.bits_append_bit n x (fun h0 => absurd h0 hn)]
      rw [hb, List.reverse_cons] at h
      cases hr : (Nat.bits n).reverse with
      | nil =>
        have hnil : Nat.bits n = [] := List.reverse_eq_nil_iff.mp hr
        have := natVal_bits n; rw [hnil, natVal_nil] at this; exact absurd this.symm hn
      | cons h0 t0 =>
        rw [hr, List.cons_append] at h
        injection h with h1 _
        rw [← h1]; exact ih h0 t0 hr

lemma natVal_inj_ntf : ∀ (m₁ m₂ : List Bool),
    (∀ b bs, m₁ = b :: bs → b = true) →
    (∀ b bs, m₂ = b :: bs → b = true) →
    natVal m₁.reverse = natVal m₂.reverse → m₁ = m₂ := by
  intro m₁
  induction m₁ using List.reverseRecOn with
  | nil =>
    intro m₂ _ hm₂ hv
    cases m₂ with
    | nil => rfl
    | cons b bs =>
      have hb := hm₂ b bs rfl; subst hb
      simp only [List.reverse_nil, natVal_nil, List.reverse_cons, natVal_append, natVal_cons,
        Bool.toNat_true, List.length_reverse] at hv
      have := Nat.two_pow_pos bs.length; omega
  | append_singleton xs x ih =>
    intro m₂ hm₁ hm₂ hv
    cases m₂ using List.reverseRecOn with
    | nil =>
      cases xs with
      | nil =>
        have := hm₁ x [] rfl; subst this; simp at hv
      | cons b bs =>
        have hb := hm₁ b (bs ++ [x]) rfl; subst hb
        simp only [List.cons_append, List.reverse_nil, natVal_nil, List.reverse_cons, natVal_append, natVal_cons,
          Bool.toNat_true, List.length_reverse, mul_zero, add_zero, mul_one] at hv
        have hpos : 0 < 2 ^ (bs ++ [x]).length := Nat.two_pow_pos _
        linarith
    | append_singleton ys y _ =>
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, natVal_cons] at hv
      have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
      subst hxy
      exact congrArg (· ++ [x]) (ih ys (fun b bs h => hm₁ b (bs ++ [x]) (by simp [h]))
        (fun b bs h => hm₂ b (bs ++ [x]) (by simp [h])) (by omega))

lemma natNorm_eq_bits (x : List Bool) : natNorm x = Nat.bits (natVal x) := by
  have hrev := natVal_inj_ntf (dropLeadFalse x.reverse) (Nat.bits (natVal x)).reverse
    (head_true_dropLeadFalse x.reverse) (head_true_reverse_bits (natVal x))
    (by rw [List.reverse_reverse, natVal_bits, natVal_dropLeadFalse_rev, List.reverse_reverse])
  have := congrArg List.reverse hrev; simpa [natNorm, List.reverse_reverse] using this

lemma natNorm_bits (n : ℕ) : natNorm (Nat.bits n) = Nat.bits n := by
  rw [natNorm_eq_bits, natVal_bits]

lemma bits_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (Nat.bits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have : n = 0 := by omega
    subst this; simp [bits_zero_eq]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [bits_zero_eq]
    · have hb : Nat.bits n = n.testBit 0 :: Nat.bits (n / 2) := by
        have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0 => by simp; omega)
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          cases hd : decide (n % 2 = 1)
          · simp only [decide_eq_false_iff_not] at hd; simp [Nat.bit]; omega
          · simp only [decide_eq_true_eq] at hd; simp [Nat.bit]; omega
        rw [hbit] at this
        simpa [Nat.testBit_zero] using this
      rw [hb, List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have := ih hdiv; omega

lemma poly_natNorm : PolyTimeFun natNorm := by
  have hstep : PolyTimeFun dropLeadFalseStep := by
    have hfalse : PolyTimeFun (fun x => [!((x.isEmpty) || (x.head? == some true))]) := by
      have := poly_not (poly_or poly_isEmpty poly_headTrue)
      convert this using 1; funext x; cases x <;> simp
    have := poly_cond hfalse poly_tail poly_id
    convert this using 1
    funext x; cases x with
    | nil => simp [dropLeadFalseStep]
    | cons b bs => cases b <;> simp [dropLeadFalseStep]
  have hit := poly_iter hstep poly_id poly_id Polynomial.X
    (fun x i _ => by simpa using dropLeadFalseStep_len_le i x)
  have h := poly_comp (poly_comp poly_rev hit) poly_rev
  convert h using 1
  funext x
  simp only [Function.comp_apply, natNorm]
  simp only [id_eq]; rw [dropLeadFalseStep_iter x.reverse.length x.reverse le_rfl]

/-! ### Part 2.3: `natAdd`, `natSubBorrow`, `natLt`, `natSub`, `natEq`, `natMul`, `natDivMod`, `natGcd` -/

-- Tuple accessors (up to 4-tuples)
abbrev t1 := decFst
abbrev t2 := decSnd
abbrev t21 (x : List Bool) := decFst (decSnd x)
abbrev t22 (x : List Bool) := decSnd (decSnd x)
abbrev t221 (x : List Bool) := decFst (decSnd (decSnd x))
abbrev t222 (x : List Bool) := decSnd (decSnd (decSnd x))

lemma poly_t1 : PolyTimeFun t1 := poly_fst
lemma poly_t2 : PolyTimeFun t2 := poly_snd
lemma poly_t21 : PolyTimeFun t21 := poly_fst1 poly_snd
lemma poly_t22 : PolyTimeFun t22 := poly_snd1 poly_snd
lemma poly_t221 : PolyTimeFun t221 := poly_fst1 poly_t22
lemma poly_t222 : PolyTimeFun t222 := poly_snd1 poly_t22

def natAddStep (st : List Bool) : List Bool :=
  let a := t1 st
  let b := t21 st
  let c := t221 st
  let acc := t222 st
  let ba := a.head? == some true
  let bb := b.head? == some true
  let bc := c.head? == some true
  let s := ba.toNat + bb.toNat + bc.toNat
  encPair a.tail (encPair b.tail (encPair [decide (2 ≤ s)] (decide (s % 2 = 1) :: acc)))

lemma poly_natAddStep : PolyTimeFun natAddStep := by
  have hba := poly_headTrue1 poly_t1
  have hbb := poly_headTrue1 poly_t21
  have hbc := poly_headTrue1 poly_t221
  have hbit : PolyTimeFun (fun st =>
      [decide ((((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat) % 2 = 1)]) := by
    have := poly_boolXor (poly_boolXor hba hbb) hbc
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hcnew : PolyTimeFun (fun st =>
      [decide (2 ≤ ((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat)]) := by
    have := poly_or (poly_and hba hbb) (poly_and (poly_or hba hbb) hbc)
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hacc : PolyTimeFun (fun st =>
      decide ((((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat) % 2 = 1) :: t222 st) := by
    have := poly_append2 hbit poly_t222
    convert this using 1; funext st; simp
  exact poly_pair (poly_tail1 poly_t1) (poly_pair (poly_tail1 poly_t21) (poly_pair hcnew hacc))

lemma natAddStep_inv (k : ℕ) (a b acc : List Bool) (c : Bool) :
    ∃ a' b' acc' c',
      natAddStep^[k] (encPair a (encPair b (encPair [c] acc))) =
        encPair a' (encPair b' (encPair [c'] acc')) ∧
      a'.length = a.length - k ∧ b'.length = b.length - k ∧ acc'.length = acc.length + k ∧
      natVal acc'.reverse + 2 ^ (acc.length + k) * (natVal a' + natVal b' + c'.toNat) =
        natVal acc.reverse + 2 ^ acc.length * (natVal a + natVal b + c.toNat) := by
  induction k generalizing a b acc c with
  | zero => exact ⟨a, b, acc, c, rfl, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set bit := decide (((a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat) % 2 = 1)
    set c' := decide (2 ≤ (a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat)
    have hst : natAddStep (encPair a (encPair b (encPair [c] acc))) =
        encPair a.tail (encPair b.tail (encPair [c'] (bit :: acc))) := by
      simp [natAddStep, t1, t21, t221, t222, bit, c']
    rw [hst]
    obtain ⟨a', b', acc', c'', heq, hla, hlb, hlacc, hv⟩ := ih a.tail b.tail (bit :: acc) c'
    refine ⟨a', b', acc', c'', heq, by simp [hla]; omega, by simp [hlb]; omega, by simp [hlacc]; omega, ?_⟩
    have ha_eq : natVal a = (a.head? == some true).toNat + 2 * natVal a.tail := by
      cases a with | nil => simp | cons x xs => cases x <;> simp
    have hb_eq : natVal b = (b.head? == some true).toNat + 2 * natVal b.tail := by
      cases b with | nil => simp | cons x xs => cases x <;> simp
    have hs_eq : bit.toNat + 2 * c'.toNat = (a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat := by
      dsimp only [bit, c']
      cases (a.head? == some true) <;> cases (b.head? == some true) <;> cases c <;> decide
    have hacc_rev : natVal (bit :: acc).reverse = natVal acc.reverse + 2 ^ acc.length * bit.toNat := by
      simp [List.reverse_cons, natVal_append]
    have hpow1 : acc.length + (k + 1) = (bit :: acc).length + k := by simp; omega
    rw [hpow1, hv, hacc_rev, ha_eq, hb_eq, List.length_cons, pow_succ]
    linear_combination 2 ^ acc.length * hs_eq

def natAdd (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  let cnt := a ++ b ++ [false]
  let st := natAddStep^[cnt.length] (encPair a (encPair b (encPair [false] [])))
  natNorm (t222 st).reverse

lemma natAdd_eq (a b : List Bool) :
    natAdd (encPair a b) = Nat.bits (natVal a + natVal b) := by
  simp only [natAdd, t1, t2, decFst_encPair, decSnd_encPair]
  set k := (a ++ b ++ [false]).length
  have hk : k = a.length + b.length + 1 := by simp [k]
  obtain ⟨a', b', acc', c', heq, hla, hlb, _, hv⟩ := natAddStep_inv k a b [] false
  rw [heq]; simp only [t222, decSnd_encPair, List.length_nil, List.reverse_nil, Nat.zero_add, pow_zero, one_mul, natVal_nil, zero_add] at hv ⊢
  have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb0 : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ha0; subst hb0
  simp only [natVal_nil, zero_add] at hv
  have hlt : natVal a + natVal b < 2 ^ k := by
    have h1 := natVal_lt_pow a; have h2 := natVal_lt_pow b
    have hp1 : 2 ^ a.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ b.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hk, pow_succ]; omega
  have hc0 : c' = false := by
    cases c' with
    | false => rfl
    | true => simp at hv; omega
  subst hc0
  simp only [Bool.toNat_false, mul_zero, add_zero] at hv
  rw [natNorm_eq_bits, hv]

lemma poly_natAdd : PolyTimeFun natAdd := by
  let cList : List Bool → List Bool := fun x => t1 x ++ t2 x ++ [false]
  let init : List Bool → List Bool := fun x => encPair (t1 x) (encPair (t2 x) (encPair [false] []))
  have hc : PolyTimeFun cList := poly_append2 (poly_append2 poly_t1 poly_t2) (poly_const [false])
  have hi : PolyTimeFun init := poly_pair poly_t1 (poly_pair poly_t2 (poly_pair (poly_const [false]) (poly_const [])))
  have hbd : ∀ x i, i ≤ (cList x).length → (natAddStep^[i] (init x)).length ≤ (12 * Polynomial.X + 16 : Polynomial ℕ).eval x.length := by
    intro x i hi_le
    obtain ⟨a', b', acc', c', heq, hla, hlb, hlacc, _⟩ := natAddStep_inv i (t1 x) (t2 x) [] false
    change (natAddStep^[i] (encPair (t1 x) (encPair (t2 x) (encPair [false] [])))).length ≤ _
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := by
      have : ∀ (n : ℕ) (s acc : List Bool), s.length ≤ n → (decFstAux s acc).length ≤ s.length + acc.length := by
        intro n; induction n with
        | zero => intro s acc hn; have : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [decFstAux]
        | succ n ih =>
          intro s acc hn; match s with
          | [] => simp [decFstAux]
          | [b] => cases b <;> simp [decFstAux]
          | true :: b :: r => have := ih r (b :: acc) (by simp at hn; omega); simp [decFstAux] at this ⊢; omega
          | false :: b :: r => simp [decFstAux]
      simpa [t1, decFst] using this x.length x [] le_rfl
    have h2 : (t2 x).length ≤ x.length := by
      have : ∀ s, (decSnd s).length ≤ s.length := by
        intro s; induction s using decSnd.induct with
        | case1 b r ih => simp [decSnd] at ih ⊢; omega
        | case2 b r => simp [decSnd]; omega
        | case3 _ _ _ => simp [decSnd]
      exact this x
    have hcl : (cList x).length ≤ 2 * x.length + 1 := by simp [cList]; omega
    simp only [encPair_length, List.length_singleton, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at *
    omega
  exact poly_comp (poly_comp (poly_iter poly_natAddStep hc hi (12 * Polynomial.X + 16) hbd) (poly_comp poly_t222 poly_rev)) poly_natNorm

def natSubStep (st : List Bool) : List Bool :=
  let a := t1 st; let b := t21 st; let br := t221 st; let acc := t222 st
  let ba := a.head? == some true; let bb := b.head? == some true; let bbr := br.head? == some true
  let out := (ba.xor bb).xor bbr
  let nbr := decide (ba.toNat < bb.toNat + bbr.toNat)
  encPair a.tail (encPair b.tail (encPair [nbr] (out :: acc)))

lemma poly_natSubStep : PolyTimeFun natSubStep := by
  have hba := poly_headTrue1 poly_t1
  have hbb := poly_headTrue1 poly_t21
  have hbr := poly_headTrue1 poly_t221
  have hout := poly_boolXor (poly_boolXor hba hbb) hbr
  have hnbr : PolyTimeFun (fun st =>
      [decide (((t1 st).head? == some true).toNat <
        ((t21 st).head? == some true).toNat + ((t221 st).head? == some true).toNat)]) := by
    have := poly_or (poly_and (poly_not hba) (poly_or hbb hbr)) (poly_and hba (poly_and hbb hbr))
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hacc : PolyTimeFun (fun st =>
      ((((t1 st).head? == some true).xor ((t21 st).head? == some true)).xor ((t221 st).head? == some true)) :: t222 st) := by
    have := poly_append2 hout poly_t222
    convert this using 1; funext st; simp
  exact poly_pair (poly_tail1 poly_t1) (poly_pair (poly_tail1 poly_t21) (poly_pair hnbr hacc))

lemma natSubStep_inv (k : ℕ) (a b acc : List Bool) (br : Bool) :
    ∃ a' b' acc' br',
      natSubStep^[k] (encPair a (encPair b (encPair [br] acc))) =
        encPair a' (encPair b' (encPair [br'] acc')) ∧
      a'.length = a.length - k ∧ b'.length = b.length - k ∧ acc'.length = acc.length + k ∧
      (natVal acc'.reverse : ℤ) + 2 ^ (acc.length + k) * ((natVal a' : ℤ) - natVal b' - br'.toNat) =
        (natVal acc.reverse : ℤ) + 2 ^ acc.length * ((natVal a : ℤ) - natVal b - br.toNat) := by
  induction k generalizing a b acc br with
  | zero => exact ⟨a, b, acc, br, rfl, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set ba := a.head? == some true; set bb := b.head? == some true
    set out := (ba != bb) != br
    set nbr := decide (ba.toNat < bb.toNat + br.toNat)
    have hst : natSubStep (encPair a (encPair b (encPair [br] acc))) =
        encPair a.tail (encPair b.tail (encPair [nbr] (out :: acc))) := by
      simp [natSubStep, t1, t21, t221, t222, ba, bb, out, nbr]
    rw [hst]
    obtain ⟨a', b', acc', br', heq, hla, hlb, hlacc, hv⟩ := ih a.tail b.tail (out :: acc) nbr
    refine ⟨a', b', acc', br', heq, by simp [hla]; omega, by simp [hlb]; omega, by simp [hlacc]; omega, ?_⟩
    have ha_eq : (natVal a : ℤ) = ba.toNat + 2 * natVal a.tail := by
      cases a with | nil => simp [ba] | cons x xs => cases x <;> simp [ba]
    have hb_eq : (natVal b : ℤ) = bb.toNat + 2 * natVal b.tail := by
      cases b with | nil => simp [bb] | cons x xs => cases x <;> simp [bb]
    have hs_eq : (out.toNat : ℤ) - 2 * nbr.toNat = (ba.toNat : ℤ) - bb.toNat - br.toNat := by
      dsimp only [out, nbr]; cases ba <;> cases bb <;> cases br <;> decide
    have hacc_rev : (natVal (out :: acc).reverse : ℤ) = natVal acc.reverse + 2 ^ acc.length * out.toNat := by
      simp [List.reverse_cons, natVal_append]
    have hpow1 : acc.length + (k + 1) = (out :: acc).length + k := by simp; omega
    rw [hpow1, hv, hacc_rev, ha_eq, hb_eq, List.length_cons, pow_succ]
    linear_combination (2 : ℤ) ^ acc.length * hs_eq

def natSubBorrow (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  let cnt := a ++ b
  let st := natSubStep^[cnt.length] (encPair a (encPair b (encPair [false] [])))
  encPair (t221 st) (natNorm (t222 st).reverse)

lemma natSubBorrow_eq (a b : List Bool) :
    natSubBorrow (encPair a b) =
      encPair [decide (natVal a < natVal b)]
        (if natVal a < natVal b then natNorm ((decSnd (decSnd (decSnd (natSubStep^[(a ++ b).length] (encPair a (encPair b (encPair [false] []))))))).reverse)
         else Nat.bits (natVal a - natVal b)) := by
  simp only [natSubBorrow, t1, t2, decFst_encPair, decSnd_encPair]
  set k := (a ++ b).length
  have hk : k = a.length + b.length := by simp [k]
  obtain ⟨a', b', acc', br', heq, hla, hlb, hlacc, hv⟩ := natSubStep_inv k a b [] false
  rw [heq]; simp only [t221, t222, decFst_encPair, decSnd_encPair, List.length_nil, Nat.zero_add,
    pow_zero, one_mul, natVal_nil, zero_add, Bool.toNat_false, Nat.cast_zero, sub_zero] at hv ⊢
  have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb0 : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ha0; subst hb0
  simp only [natVal_nil, Nat.cast_zero, sub_self, zero_sub, mul_neg] at hv
  have hacc_lt : (natVal acc'.reverse : ℤ) < (2 : ℤ) ^ k := by
    have := natVal_lt_pow acc'.reverse
    rw [List.length_reverse, hlacc, List.length_nil, Nat.zero_add] at this
    exact_mod_cast this
  have hbr : br' = decide (natVal a < natVal b) := by
    cases br' with
    | false =>
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, neg_zero, add_zero, List.reverse_nil, natVal_nil, zero_add] at hv
      have hge : natVal b ≤ natVal a := by omega
      simp [show ¬ natVal a < natVal b by omega]
    | true =>
      simp only [Bool.toNat_true, Nat.cast_one, mul_one, List.reverse_nil, natVal_nil, zero_add] at hv
      have hlt : natVal a < natVal b := by omega
      simp [hlt]
  rw [hbr]
  congr 1
  split_ifs with hlt
  · rfl
  · simp [hlt] at hbr; subst hbr
    simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, neg_zero, add_zero, List.reverse_nil, natVal_nil, zero_add] at hv
    rw [natNorm_eq_bits]
    congr 1; omega

lemma natSubBorrow_fst (a b : List Bool) :
    t1 (natSubBorrow (encPair a b)) = [decide (natVal a < natVal b)] := by
  simp [natSubBorrow_eq, t1]

lemma natSubBorrow_snd_of_ge {a b : List Bool} (h : natVal b ≤ natVal a) :
    t2 (natSubBorrow (encPair a b)) = Nat.bits (natVal a - natVal b) := by
  rw [natSubBorrow_eq]; simp [t2, show ¬ natVal a < natVal b by omega]

lemma decFstAux_len_le (s acc : List Bool) : (decFstAux s acc).length ≤ s.length + acc.length := by
  have : ∀ (n : ℕ) (s acc : List Bool), s.length ≤ n → (decFstAux s acc).length ≤ s.length + acc.length := by
    intro n; induction n with
    | zero => intro s acc hn; have : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [decFstAux]
    | succ n ih =>
      intro s acc hn; match s with
      | [] => simp [decFstAux]
      | [b] => cases b <;> simp [decFstAux]
      | true :: b :: r => have := ih r (b :: acc) (by simp at hn; omega); simp [decFstAux] at this ⊢; omega
      | false :: b :: r => simp [decFstAux]
  exact this s.length s acc le_rfl

lemma decFst_len_le (x : List Bool) : (decFst x).length ≤ x.length := by
  simpa [decFst] using decFstAux_len_le x []

lemma decSnd_len_le (x : List Bool) : (decSnd x).length ≤ x.length := by
  induction x using decSnd.induct with
  | case1 b r ih => simp [decSnd] at ih ⊢; omega
  | case2 b r => simp [decSnd]; omega
  | case3 _ _ _ => simp [decSnd]

lemma poly_natSubBorrow : PolyTimeFun natSubBorrow := by
  let cList : List Bool → List Bool := fun x => t1 x ++ t2 x
  let init : List Bool → List Bool := fun x => encPair (t1 x) (encPair (t2 x) (encPair [false] []))
  have hbd : ∀ x i, i ≤ (cList x).length → (natSubStep^[i] (init x)).length ≤ (12 * Polynomial.X + 12 : Polynomial ℕ).eval x.length := by
    intro x i hi_le
    obtain ⟨a', b', acc', c', heq, hla, hlb, hlacc, _⟩ := natSubStep_inv i (t1 x) (t2 x) [] false
    change (natSubStep^[i] (encPair (t1 x) (encPair (t2 x) (encPair [false] [])))).length ≤ _
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (t2 x).length ≤ x.length := decSnd_len_le x
    have hcl : (cList x).length ≤ 2 * x.length := by dsimp only [cList]; rw [List.length_append]; omega
    simp only [encPair_length, List.length_singleton, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hla hlb hlacc ⊢
    omega
  have hit := poly_iter poly_natSubStep (poly_append2 poly_t1 poly_t2)
    (poly_pair poly_t1 (poly_pair poly_t2 (poly_pair (poly_const [false]) (poly_const []))))
    (12 * Polynomial.X + 12) hbd
  exact poly_comp hit (poly_pair poly_t221 (poly_comp (poly_comp poly_t222 poly_rev) poly_natNorm))

def natLt (x : List Bool) : List Bool := t1 (natSubBorrow x)
def natSub (x : List Bool) : List Bool :=
  if (natLt x).head? == some true then [] else t2 (natSubBorrow x)
def natEq (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  [!((natLt (encPair a b)).head? == some true) && !((natLt (encPair b a)).head? == some true)]
def natLe (x : List Bool) : List Bool :=
  [!((natLt (encPair (t2 x) (t1 x))).head? == some true)]

lemma poly_natLt : PolyTimeFun natLt := poly_comp poly_natSubBorrow poly_t1
lemma poly_natSub : PolyTimeFun natSub := by
  convert poly_cond poly_natLt (poly_const []) (poly_comp poly_natSubBorrow poly_t2) using 1
  funext x; simp [natSub, Function.comp_apply]
lemma poly_natEq : PolyTimeFun natEq := by
  have h1 := poly_not (poly_comp (poly_pair poly_t1 poly_t2) poly_natLt)
  have h2 := poly_not (poly_comp (poly_pair poly_t2 poly_t1) poly_natLt)
  convert poly_and h1 h2 using 1
  funext x; simp [natEq, Function.comp_apply]
lemma poly_natLe : PolyTimeFun natLe := by
  convert poly_not (poly_comp (poly_pair poly_t2 poly_t1) poly_natLt) using 1
  funext x; simp [natLe, Function.comp_apply]

@[simp] lemma natLt_eq (a b : List Bool) : natLt (encPair a b) = [decide (natVal a < natVal b)] :=
  natSubBorrow_fst a b
@[simp] lemma natSub_eq (a b : List Bool) : natSub (encPair a b) = Nat.bits (natVal a - natVal b) := by
  simp only [natSub, natLt_eq]
  by_cases h : natVal a < natVal b
  · simp [h, Nat.sub_eq_zero_of_le (le_of_lt h), bits_zero_eq]
  · have hge : natVal b ≤ natVal a := by omega
    simp only [decide_eq_false h, List.head?_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    exact natSubBorrow_snd_of_ge hge
@[simp] lemma natEq_eq (a b : List Bool) : natEq (encPair a b) = [decide (natVal a = natVal b)] := by
  simp only [natEq, t1, t2, decFst_encPair, decSnd_encPair, natLt_eq]
  by_cases h1 : natVal a < natVal b <;> by_cases h2 : natVal b < natVal a <;>
    simp [h1, h2, show natVal a = natVal b ↔ ¬ natVal a < natVal b ∧ ¬ natVal b < natVal a by omega]
@[simp] lemma natLe_eq (a b : List Bool) : natLe (encPair a b) = [decide (natVal a ≤ natVal b)] := by
  simp only [natLe, t1, t2, decFst_encPair, decSnd_encPair, natLt_eq]
  by_cases h : natVal b < natVal a <;> simp [h, show natVal a ≤ natVal b ↔ ¬ natVal b < natVal a by omega]

/-! ### Part 2.4: `natMul`, `natDivMod`, `natGcd` -/

def natMulStep (st : List Bool) : List Bool :=
  let bre := t1 st; let a := t21 st; let acc := t22 st
  let addTerm := if bre.head? == some true then a else []
  encPair bre.tail (encPair a (natAdd (encPair (natNorm (false :: acc)) addTerm)))

private lemma poly_comp_eq {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

lemma poly_natMulStep : PolyTimeFun natMulStep := by
  have hterm : PolyTimeFun (fun st => if (t1 st).head? == some true then t21 st else []) := by
    convert poly_cond (poly_headTrue1 poly_t1) poly_t21 (poly_const []) using 1
    funext st; simp
  have hnorm : PolyTimeFun (fun st => natNorm (false :: t22 st)) :=
    poly_comp_eq (poly_cons1 false poly_t22) poly_natNorm (fun _ => rfl)
  have hacc : PolyTimeFun (fun st => natAdd (encPair (natNorm (false :: t22 st)) (if (t1 st).head? == some true then t21 st else []))) :=
    poly_comp_eq (poly_pair hnorm hterm) poly_natAdd (fun _ => rfl)
  exact poly_pair (poly_tail1 poly_t1) (poly_pair poly_t21 hacc)

lemma natMulStep_inv_clean (k : ℕ) (bre a acc : List Bool) :
    ∃ bre' acc',
      natMulStep^[k] (encPair bre (encPair a acc)) = encPair bre' (encPair a acc') ∧
      bre'.length = bre.length - k ∧
      (k ≤ bre.length →
        natVal acc' = natVal acc * 2 ^ k + natVal a * natVal (bre.take k).reverse) ∧
      (acc'.length ≤ max acc.length (a.length) + 2 * k) := by
  induction k generalizing bre acc with
  | zero => exact ⟨bre, acc, rfl, by simp, fun _ => by simp, by omega⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set bit := bre.head? == some true
    set acc1 := natAdd (encPair (natNorm (false :: acc)) (if bit then a else []))
    have hst : natMulStep (encPair bre (encPair a acc)) = encPair bre.tail (encPair a acc1) := by
      simp [natMulStep, t1, t21, t22, bit, acc1]
    rw [hst]
    have hacc1_val : natVal acc1 = 2 * natVal acc + if bit then natVal a else 0 := by
      dsimp only [acc1]
      rw [natAdd_eq, natVal_bits, natVal_natNorm, natVal_cons, Bool.toNat_false, zero_add]
      cases bit <;> simp
    have hacc1_len : acc1.length ≤ max acc.length a.length + 2 := by
      dsimp only [acc1]
      rw [natAdd_eq]
      apply bits_length_le_of_lt_pow
      rw [natVal_natNorm, natVal_cons, Bool.toNat_false, zero_add]
      have h1 := natVal_lt_pow acc; have h2 := natVal_lt_pow a
      have hp1 : 2 ^ acc.length ≤ 2 ^ max acc.length a.length := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hp2 : 2 ^ a.length ≤ 2 ^ max acc.length a.length := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hacc_lt : natVal acc < 2 ^ max acc.length a.length := lt_of_lt_of_le h1 hp1
      have ha_lt : natVal a < 2 ^ max acc.length a.length := lt_of_lt_of_le h2 hp2
      rw [pow_succ, pow_succ]
      cases bit with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, natVal_nil, add_zero]; linarith
      | true => simp only [↓reduceIte]; linarith
    obtain ⟨bre', acc', heq, hlen, hval, hlacc⟩ := ih bre.tail acc1
    refine ⟨bre', acc', heq, by simp [hlen]; omega, fun hle => ?_, by
      have : max acc1.length a.length ≤ max acc.length a.length + 2 := by omega
      omega⟩
    cases bre with
    | nil => simp at hle
    | cons x xs =>
      simp only [List.tail_cons, List.length_cons] at hle hval ⊢
      have hv := hval (by omega)
      rw [hv, hacc1_val]
      simp only [List.take_succ_cons, List.reverse_cons, natVal_append, List.length_reverse,
        List.length_take, natVal_cons, natVal_nil, mul_zero, add_zero, pow_succ]
      have hx : bit = x := by cases x <;> simp [bit]
      rw [hx, min_eq_left (by omega : k ≤ xs.length)]
      cases x <;> simp <;> ring

def natMul (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  t22 (natMulStep^[b.length] (encPair b.reverse (encPair a [])))

lemma natMul_eq (a b : List Bool) :
    natMul (encPair a b) = Nat.bits (natVal a * natVal b) := by
  simp only [natMul, t1, t2, decFst_encPair, decSnd_encPair]
  obtain ⟨bre', acc', heq, _, hval, _⟩ := natMulStep_inv_clean b.length b.reverse a []
  rw [heq]; simp only [t22, decSnd_encPair]
  have hv := hval (by simp)
  simp only [natVal_nil, zero_mul, zero_add, show b.reverse.take b.length = b.reverse by simp,
    List.reverse_reverse] at hv
  cases b with
  | nil =>
    have h_eq : encPair [] (encPair a []) = encPair bre' (encPair a acc') := heq
    have hacc0 : acc' = [] := by
      have := congrArg (fun z => decSnd (decSnd z)) h_eq
      simpa using this.symm
    subst hacc0; simp [bits_zero_eq]
  | cons x xs =>
    -- acc' is output of natAdd, hence canonical Nat.bits!
    have hacc_bits : ∀ k (bre : List Bool) (acc : List Bool), 1 ≤ k →
        ∃ b' r, natMulStep^[k] (encPair bre (encPair a acc)) = encPair b' (encPair a r) ∧
          r = Nat.bits (natVal r) := by
      intro k; induction k with
      | zero => intro _ _ hk; omega
      | succ k ihk =>
        intro bre acc _
        cases k with
        | zero =>
          rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one]
          simp only [natMulStep, t1, t21, t22, decFst_encPair, decSnd_encPair]
          exact ⟨_, _, rfl, by rw [natAdd_eq, natVal_bits]⟩
        | succ k' =>
          rw [Function.iterate_succ_apply]
          simp only [natMulStep, t1, t21, t22, decFst_encPair, decSnd_encPair]
          exact ihk _ _ (by omega)
    obtain ⟨b', r, heq2, hrb⟩ := hacc_bits (x :: xs).length (x :: xs).reverse [] (by simp)
    rw [heq] at heq2
    have hacc_eq : acc' = r := by
      have := congrArg t22 heq2
      simpa only [t22, decSnd_encPair] using this
    rw [hacc_eq, hrb, ← hacc_eq, hv]

lemma poly_natMul : PolyTimeFun natMul := by
  have hbd : ∀ x i, i ≤ (t2 x).length →
      (natMulStep^[i] (encPair (t2 x).reverse (encPair (t1 x) []))).length ≤
        (10 * Polynomial.X + 8 : Polynomial ℕ).eval x.length := by
    intro x i hi
    obtain ⟨bre', acc', heq, hlen, _, hlacc⟩ := natMulStep_inv_clean i (t2 x).reverse (t1 x) []
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (t2 x).length ≤ x.length := decSnd_len_le x
    simp only [encPair_length, List.length_reverse, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hlen hlacc ⊢
    omega
  convert poly_comp (poly_iter poly_natMulStep poly_t2
    (poly_pair (poly_rev1 poly_t2) (poly_pair poly_t1 (poly_const [])))
    (10 * Polynomial.X + 8) hbd) poly_t22 using 1
  funext x; rfl


private lemma bits_zero_eq' : Nat.bits 0 = [] := bits_zero_eq
private lemma bits_one_eq' : Nat.bits 1 = [true] := bits_one_eq
private lemma poly_comp_eq' {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := poly_comp_eq hf₁ hf₂ heq

def guardLen (nxt : List Bool → List Bool) (st : List Bool) : List Bool :=
  if (decLenLe (encPair st (nxt st))).head? == some true then nxt st else st

lemma poly_guardLen {nxt : List Bool → List Bool} (hn : PolyTimeFun nxt) :
    PolyTimeFun (guardLen nxt) := by
  convert poly_cond (poly_lenLe2 poly_id hn) hn poly_id using 1
  funext st; simp [guardLen, decLenLe_encPair]

lemma guardLen_len_le (nxt : List Bool → List Bool) (st : List Bool) :
    (guardLen nxt st).length ≤ st.length := by
  unfold guardLen
  rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
  split_ifs with h
  · exact of_decide_eq_true h
  · exact le_rfl

lemma guardLen_iter_len_le (nxt : List Bool → List Bool) (k : ℕ) (st : List Bool) :
    ((guardLen nxt)^[k] st).length ≤ st.length := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih _) (guardLen_len_le nxt st)

lemma guardLen_eq_of_le (nxt : List Bool → List Bool) (st : List Bool)
    (h : (nxt st).length ≤ st.length) : guardLen nxt st = nxt st := by
  unfold guardLen; rw [decLenLe_encPair]; simp [h]

def listRevStepRaw (st : List Bool) : List Bool :=
  let rem := t1 st; let acc := t2 st
  if rem.isEmpty then st
  else encPair (decSnd rem) (encPair (decFst rem) acc)

def listRevStep := guardLen listRevStepRaw

lemma poly_listRevStep : PolyTimeFun listRevStep := by
  refine poly_guardLen ?_
  convert poly_cond (poly_isEmpty1 poly_t1) poly_id
    (poly_pair (poly_snd1 poly_t1) (poly_pair (poly_fst1 poly_t1) poly_t2)) using 1
  funext st; simp [listRevStepRaw]

lemma listRevStep_inv (k : ℕ) (rem acc : List (List Bool)) :
    ∃ rem' acc',
      listRevStep^[k] (encPair (encList rem) (encList acc)) =
        encPair (encList rem') (encList acc') ∧
      rem'.reverse ++ acc' = rem.reverse ++ acc ∧
      (rem.length ≤ k → rem' = [] ∧ acc' = rem.reverse ++ acc) := by
  induction k generalizing rem acc with
  | zero => exact ⟨rem, acc, rfl, rfl, fun h => by
      cases rem with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      have hg : listRevStep (encPair (encList []) (encList acc)) = encPair (encList []) (encList acc) := by
        apply guardLen_eq_of_le
        simp [listRevStepRaw, t1, t2]
      rw [hg]
      obtain ⟨rem', acc', heq, hr, hd⟩ := ih [] acc
      exact ⟨rem', acc', heq, hr, fun _ => hd (by simp)⟩
    | cons x xs =>
      have hne : (encPair x (encList xs)).isEmpty = false := by
        cases x <;> simp [encPair, encSelf_nil, encSelf_cons]
      have hraw : listRevStepRaw (encPair (encList (x :: xs)) (encList acc)) =
          encPair (encList xs) (encList (x :: acc)) := by
        simp [listRevStepRaw, t1, t2, encList_cons, hne]
      have hg : listRevStep (encPair (encList (x :: xs)) (encList acc)) =
          encPair (encList xs) (encList (x :: acc)) := by
        dsimp only [listRevStep]
        rw [guardLen_eq_of_le _ _ (by rw [hraw]; simp [encList_cons, encPair_length]; omega)]
        exact hraw
      rw [hg]
      obtain ⟨rem', acc', heq, hr, hd⟩ := ih xs (x :: acc)
      exact ⟨rem', acc', heq, by simpa [List.reverse_cons, List.append_assoc] using hr,
        fun hle => by simpa [List.reverse_cons, List.append_assoc] using hd (by simp at hle; omega)⟩

def listRev (x : List Bool) : List Bool :=
  t2 (listRevStep^[x.length] (encPair x []))

lemma encList_len_ge (xs : List (List Bool)) : xs.length ≤ (encList xs).length := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [encList_cons, encPair_length]; omega

lemma listRev_eq (xs : List (List Bool)) : listRev (encList xs) = encList xs.reverse := by
  simp only [listRev]
  obtain ⟨rem', acc', heq, _, hd⟩ := listRevStep_inv (encList xs).length xs []
  obtain ⟨_, hacc⟩ := hd (encList_len_ge xs)
  rw [show ([] : List Bool) = encList [] from rfl, heq, t2, decSnd_encPair, hacc, List.append_nil]

lemma poly_listRev : PolyTimeFun listRev := by
  have hbd : ∀ x i, i ≤ x.length →
      (listRevStep^[i] (encPair x [])).length ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval x.length := by
    intro x i _
    have hle : (listRevStep^[i] (encPair x [])).length ≤ (encPair x []).length :=
      guardLen_iter_len_le listRevStepRaw i (encPair x [])
    simp only [encPair_length, List.length_nil, add_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hle ⊢
    omega
  exact poly_comp_eq' (poly_iter poly_listRevStep poly_id (poly_pair poly_id (poly_const [])) (2 * Polynomial.X + 2) hbd) poly_t2 (fun _ => rfl)

-- listGet (encPair (encList xs) (Nat.bits k)) = xs.getD k []
def listGetStep (st : List Bool) : List Bool :=
  let rem := t1 st; let i := t21 st; let done := t221 st; let res := t222 st
  if (done.head? == some true) || rem.isEmpty then st
  else if i.isEmpty then
    let v := decFst rem
    let vs := if (decLenLe (encPair rem v)).head? == some true then v else []
    encPair rem (encPair i (encPair [true] vs))
  else encPair (decSnd rem) (encPair (natSub (encPair i [true])) (encPair [false] res))

lemma poly_listGetStep : PolyTimeFun listGetStep := by
  have hdone := poly_or (poly_headTrue1 poly_t221) (poly_isEmpty1 poly_t1)
  have hv := poly_fst1 poly_t1
  have hvs := poly_cond (poly_lenLe2 poly_t1 hv) hv (poly_const [])
  have hb1 := poly_pair poly_t1 (poly_pair poly_t21 (poly_pair (poly_const [true]) hvs))
  have hdec := poly_comp_eq' (poly_pair poly_t21 (poly_const [true])) poly_natSub (fun _ => rfl)
  have hb2 := poly_pair (poly_snd1 poly_t1) (poly_pair hdec (poly_pair (poly_const [false]) poly_t222))
  convert poly_cond hdone poly_id (poly_cond (poly_isEmpty1 poly_t21) hb1 hb2) using 1
  funext st; simp [listGetStep, decLenLe_encPair]

lemma listGetStep_len_le (k : ℕ) (rem i done res : List Bool) (hd : done.length ≤ 1) :
    ∃ rem' i' done' res',
      listGetStep^[k] (encPair rem (encPair i (encPair done res))) =
        encPair rem' (encPair i' (encPair done' res')) ∧
      rem'.length ≤ rem.length ∧ i'.length ≤ i.length ∧ done'.length ≤ 1 ∧
      res'.length ≤ max rem.length res.length := by
  induction k generalizing rem i done res with
  | zero => exact ⟨rem, i, done, res, rfl, le_rfl, le_rfl, hd, le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [listGetStep, t1, t21, t221, t222, decFst_encPair, decSnd_encPair]
    by_cases h1 : ((done.head? == some true) || rem.isEmpty) = true
    · rw [if_pos h1]
      exact ih rem i done res hd
    · rw [if_neg h1]
      by_cases h2 : i.isEmpty = true
      · rw [if_pos h2]
        set vs := if (decLenLe (encPair rem (decFst rem))).head? == some true then decFst rem else []
        have hvs : vs.length ≤ rem.length := by
          dsimp only [vs]; rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
          split_ifs with hle
          · exact of_decide_eq_true hle
          · simp
        obtain ⟨rem', i', done', res', heq, hr, hi, hdn, hrs⟩ :=
          ih rem i [true] vs (by simp)
        exact ⟨rem', i', done', res', heq, hr, hi, hdn, by omega⟩
      · rw [if_neg h2]
        have hsub : (natSub (encPair i [true])).length ≤ i.length := by
          rw [natSub_eq]; apply bits_length_le_of_lt_pow
          have := natVal_lt_pow i; omega
        have hds := decSnd_len_le rem
        obtain ⟨rem', i', done', res', heq, hr, hi, hdn, hrs⟩ :=
          ih (decSnd rem) (natSub (encPair i [true])) [false] res (by simp)
        exact ⟨rem', i', done', res', heq, le_trans hr hds, le_trans hi hsub, hdn, by omega⟩

lemma listGetStep_inv (k : ℕ) (xs : List (List Bool)) (idx : ℕ) :
    xs.length ≤ k → idx < xs.length →
    listGetStep^[k] (encPair (encList xs) (encPair (Nat.bits idx) (encPair [false] []))) =
      encPair (encList (xs.drop idx)) (encPair [] (encPair [true] (xs.getD idx []))) := by
  induction k generalizing xs idx with
  | zero => intro h _; cases xs <;> simp at h ‹idx < _›
  | succ k ih =>
    intro hlen hidx
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simp at hidx
    | cons x xs' =>
      have hne : (encPair x (encList xs')).isEmpty = false := by
        cases x <;> simp [encPair, encSelf_nil, encSelf_cons]
      cases idx with
      | zero =>
        have hxle : x.length ≤ (encList (x :: xs')).length := by
          simp [encList_cons, encPair_length]; omega
        have hstep : listGetStep (encPair (encList (x :: xs')) (encPair (Nat.bits 0) (encPair [false] []))) =
            encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
          unfold listGetStep
          rw [bits_zero_eq']
          simp [t1, t21, t221, encList_cons, hne, decLenLe_encPair,
            show x.length ≤ 2 * x.length + 2 + (encList xs').length by omega]
        rw [hstep]
        have hfix : ∀ t, listGetStep^[t] (encPair (encList (x :: xs')) (encPair [] (encPair [true] x))) =
            encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply]
            have : listGetStep (encPair (encList (x :: xs')) (encPair [] (encPair [true] x))) =
                encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
              simp [listGetStep, t221]
            rw [this, iht]
        simpa using hfix k
      | succ idx' =>
        have hiz : (Nat.bits (idx' + 1)).isEmpty = false := by
          cases h : Nat.bits (idx' + 1) with
          | nil => have := natVal_bits (idx' + 1); rw [h, natVal_nil] at this; omega
          | cons _ _ => rfl
        have hstep : listGetStep (encPair (encList (x :: xs')) (encPair (Nat.bits (idx' + 1)) (encPair [false] []))) =
            encPair (encList xs') (encPair (Nat.bits idx') (encPair [false] [])) := by
          simp [listGetStep, t1, t21, t221, t222, encList_cons, hne, hiz, natSub_eq, natVal_bits, bits_one_eq']
        rw [hstep]
        have := ih xs' idx' (by simp at hlen; omega) (by simp at hidx; omega)
        simpa using this

def listGet (x : List Bool) : List Bool :=
  let xs := t1 x; let i := natNorm (t2 x)
  t222 (listGetStep^[xs.length] (encPair xs (encPair i (encPair [false] []))))

lemma listGet_eq (xs : List (List Bool)) (idx : ℕ) (hidx : idx < xs.length) :
    listGet (encPair (encList xs) (Nat.bits idx)) = xs.getD idx [] := by
  simp only [listGet, t1, t2, decFst_encPair, decSnd_encPair, natNorm_bits]
  rw [listGetStep_inv (encList xs).length xs idx (encList_len_ge xs) hidx]
  simp [t222]

lemma poly_listGet : PolyTimeFun listGet := by
  let hi := poly_pair poly_t1 (poly_pair (poly_comp poly_t2 poly_natNorm) (poly_pair (poly_const [false]) (poly_const [])))
  have hbd : ∀ x i, i ≤ (t1 x).length →
      (listGetStep^[i] (encPair (t1 x) (encPair (natNorm (t2 x)) (encPair [false] [])))).length ≤
        (5 * Polynomial.X + 8 : Polynomial ℕ).eval x.length := by
    intro x i _
    obtain ⟨rem', i', done', res', heq, hr, hi', hdn, hrs⟩ :=
      listGetStep_len_le i (t1 x) (natNorm (t2 x)) [false] [] (by simp)
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (natNorm (t2 x)).length ≤ x.length := le_trans (natNorm_length_le (t2 x)) (decSnd_len_le x)
    simp only [encPair_length, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hrs hr hi' hdn ⊢
    omega
  exact poly_comp_eq' (poly_iter poly_listGetStep poly_t1 hi (5 * Polynomial.X + 8) hbd) poly_t222 (fun _ => rfl)


def clampTo (cap val fb : List Bool) : List Bool :=
  if (decLenLe (encPair cap val)).head? == some true then val else fb

lemma poly_clampTo {cap val fb : List Bool → List Bool}
    (hc : PolyTimeFun cap) (hv : PolyTimeFun val) (hf : PolyTimeFun fb) :
    PolyTimeFun (fun x => clampTo (cap x) (val x) (fb x)) := by
  convert poly_cond (poly_lenLe2 hc hv) hv hf using 1
  funext x; simp [clampTo, decLenLe_encPair]

lemma clampTo_len_le (cap val fb : List Bool) :
    (clampTo cap val fb).length ≤ max cap.length fb.length := by
  unfold clampTo; rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
  split_ifs with h
  · exact le_trans (of_decide_eq_true h) (le_max_left _ _)
  · exact le_max_right _ _

lemma clampTo_nil_len_le (cap val : List Bool) :
    (clampTo cap val []).length ≤ cap.length := by
  simpa using clampTo_len_le cap val []

lemma clampTo_eq (cap val fb : List Bool) (h : val.length ≤ cap.length) :
    clampTo cap val fb = val := by
  unfold clampTo; rw [decLenLe_encPair]; simp [h]

def repStep (st : List Bool) : List Bool :=
  encPair (t1 st) (t1 st ++ t2 st)

lemma poly_repStep : PolyTimeFun repStep :=
  poly_pair poly_t1 (poly_append2 poly_t1 poly_t2)

lemma repStep_iter (k : ℕ) (ch acc : List Bool) :
    ∃ acc', repStep^[k] (encPair ch acc) = encPair ch acc' ∧
      acc'.length = acc.length + k * ch.length := by
  induction k generalizing acc with
  | zero => exact ⟨acc, rfl, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [repStep, t1, t2, decFst_encPair, decSnd_encPair]
    obtain ⟨acc', heq, hl⟩ := ih (ch ++ acc)
    refine ⟨acc', heq, ?_⟩
    simp [hl, Nat.succ_mul]; omega

def mkRepeat (len ch : List Bool) : List Bool :=
  t2 (repStep^[len.length] (encPair ch []))

lemma mkRepeat_length (len ch : List Bool) :
    (mkRepeat len ch).length = len.length * ch.length := by
  simp only [mkRepeat]
  obtain ⟨acc', heq, hl⟩ := repStep_iter len.length ch []
  rw [heq]; simp [t2, hl]

lemma poly_mkRepeat {flen fch : List Bool → List Bool}
    (hlen : PolyTimeFun flen) (hch : PolyTimeFun fch) :
    PolyTimeFun (fun x => mkRepeat (flen x) (fch x)) := by
  obtain ⟨pL, hpL⟩ := poly_out_bound hlen
  obtain ⟨pC, hpC⟩ := poly_out_bound hch
  let B : Polynomial ℕ := 2 * pC + 2 + pL * pC
  have hbd : ∀ x i, i ≤ (flen x).length →
      (repStep^[i] (encPair (fch x) [])).length ≤ B.eval x.length := by
    intro x i hi
    obtain ⟨acc', heq, hl⟩ := repStep_iter i (fch x) []
    rw [heq]
    have h1 := hpL x; have h2 := hpC x
    have hm : i * (fch x).length ≤ pL.eval x.length * pC.eval x.length :=
      Nat.mul_le_mul (le_trans hi h1) h2
    simp only [encPair_length, hl, List.length_nil, zero_add, B,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
    omega
  exact poly_comp (poly_iter poly_repStep hlen (poly_pair hch (poly_const [])) B hbd) poly_t2




-- === Part A: Capped iteration, input parsing, denominator, Pascal & S/L tables ===

/-! ### Part A.1: Generic capped iteration and polynomial caps -/

lemma poly_comp' {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => g (f x)) := poly_comp hf hg

lemma poly_eq {f g : List Bool → List Bool} (hf : PolyTimeFun f) (h : ∀ x, f x = g x) :
    PolyTimeFun g := (funext h) ▸ hf

lemma poly_t1_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t1 (f x)) := poly_comp' hf poly_t1

lemma poly_t2_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t2 (f x)) := poly_comp' hf poly_t2

lemma poly_t21_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t21 (f x)) := poly_comp' hf poly_t21

lemma poly_t22_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t22 (f x)) := poly_comp' hf poly_t22

lemma poly_t221_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t221 (f x)) := poly_comp' hf poly_t221

lemma poly_t222_1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => t222 (f x)) := poly_comp' hf poly_t222

@[simp] lemma t1_encPair (a b : List Bool) : t1 (encPair a b) = a := decFst_encPair a b
@[simp] lemma t2_encPair (a b : List Bool) : t2 (encPair a b) = b := decSnd_encPair a b
@[simp] lemma t21_encPair (a b c : List Bool) : t21 (encPair a (encPair b c)) = b := by simp [t21]
@[simp] lemma t22_encPair (a b c : List Bool) : t22 (encPair a (encPair b c)) = c := by simp [t22]
@[simp] lemma t221_encPair (a b c d : List Bool) :
    t221 (encPair a (encPair b (encPair c d))) = c := by simp [t221]
@[simp] lemma t222_encPair (a b c d : List Bool) :
    t222 (encPair a (encPair b (encPair c d))) = d := by simp [t222]

lemma poly_id' : PolyTimeFun (fun x : List Bool => x) := poly_id

def capStep (step : List Bool → List Bool) (st : List Bool) : List Bool :=
  encPair (t1 st) (clampTo (t1 st) (step (t2 st)) (t2 st))

lemma poly_capStep {step : List Bool → List Bool} (hs : PolyTimeFun step) :
    PolyTimeFun (capStep step) :=
  poly_pair poly_t1 (poly_clampTo poly_t1 (poly_comp' poly_t2 hs) poly_t2)

lemma capStep_iter_len (step : List Bool → List Bool) (k : ℕ) (cap cur : List Bool) :
    ∃ cur', (capStep step)^[k] (encPair cap cur) = encPair cap cur' ∧
      cur'.length ≤ max cap.length cur.length := by
  induction k generalizing cur with
  | zero => exact ⟨cur, rfl, le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [capStep, t1, t2, decFst_encPair, decSnd_encPair]
    obtain ⟨cur', heq, hle⟩ := ih (clampTo cap (step cur) cur)
    have hc := clampTo_len_le cap (step cur) cur
    exact ⟨cur', heq, le_trans hle (max_le (le_max_left _ _) hc)⟩

def capIter (step cList capFn init : List Bool → List Bool) (x : List Bool) : List Bool :=
  t2 ((capStep step)^[(cList x).length] (encPair (capFn x) (init x)))

lemma poly_capIter {step cList capFn init : List Bool → List Bool}
    (hstep : PolyTimeFun step) (hc : PolyTimeFun cList)
    (hcap : PolyTimeFun capFn) (hinit : PolyTimeFun init) :
    PolyTimeFun (capIter step cList capFn init) := by
  obtain ⟨pCap, hpCap⟩ := poly_out_bound hcap
  obtain ⟨pInit, hpInit⟩ := poly_out_bound hinit
  let B : Polynomial ℕ := 3 * pCap + pInit + 2
  have hbd : ∀ x i, i ≤ (cList x).length →
      ((capStep step)^[i] (encPair (capFn x) (init x))).length ≤ B.eval x.length := by
    intro x i _
    obtain ⟨cur', heq, hle⟩ := capStep_iter_len step i (capFn x) (init x)
    rw [heq]
    have h1 := hpCap x; have h2 := hpInit x
    simp only [encPair_length, B, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    omega
  exact poly_t2_1 (poly_iter (poly_capStep hstep) hc (poly_pair hcap hinit) B hbd)

lemma capStep_iter_eq (step : List Bool → List Bool) (k : ℕ) (cap cur : List Bool)
    (h : ∀ i, i ≤ k → (step^[i] cur).length ≤ cap.length) :
    (capStep step)^[k] (encPair cap cur) = encPair cap (step^[k] cur) := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [capStep, t1, t2, decFst_encPair, decSnd_encPair]
    have h1 : (step cur).length ≤ cap.length := by simpa using h 1 (by omega)
    rw [clampTo_eq cap (step cur) cur h1]
    exact ih (step cur) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)

lemma capIter_eq (step cList capFn init : List Bool → List Bool) (x : List Bool)
    (h : ∀ i, i ≤ (cList x).length → (step^[i] (init x)).length ≤ (capFn x).length) :
    capIter step cList capFn init x = step^[(cList x).length] (init x) := by
  unfold capIter
  rw [capStep_iter_eq step (cList x).length (capFn x) (init x) h]
  simp [t2]

def capLin (c : ℕ) (x : List Bool) : List Bool :=
  mkRepeat (List.replicate c true) (x ++ [true, true])

def capQuad (c : ℕ) (x : List Bool) : List Bool :=
  mkRepeat (List.replicate c true) (mkRepeat (x ++ [true, true]) (x ++ [true, true]))

def capCube (c : ℕ) (x : List Bool) : List Bool :=
  mkRepeat (List.replicate c true)
    (mkRepeat (x ++ [true, true]) (mkRepeat (x ++ [true, true]) (x ++ [true, true])))

lemma poly_capLin (c : ℕ) : PolyTimeFun (capLin c) :=
  poly_mkRepeat (poly_const (List.replicate c true))
    (poly_append2 poly_id' (poly_const [true, true]))

lemma poly_capQuad (c : ℕ) : PolyTimeFun (capQuad c) :=
  poly_mkRepeat (poly_const (List.replicate c true))
    (poly_mkRepeat (poly_append2 poly_id' (poly_const [true, true]))
      (poly_append2 poly_id' (poly_const [true, true])))

lemma poly_capCube (c : ℕ) : PolyTimeFun (capCube c) :=
  poly_mkRepeat (poly_const (List.replicate c true))
    (poly_mkRepeat (poly_append2 poly_id' (poly_const [true, true]))
      (poly_mkRepeat (poly_append2 poly_id' (poly_const [true, true]))
        (poly_append2 poly_id' (poly_const [true, true]))))

lemma capLin_length (c : ℕ) (x : List Bool) :
    (capLin c x).length = c * (x.length + 2) := by
  simp [capLin, mkRepeat_length]

lemma capQuad_length (c : ℕ) (x : List Bool) :
    (capQuad c x).length = c * ((x.length + 2) * (x.length + 2)) := by
  simp [capQuad, mkRepeat_length]

lemma capCube_length (c : ℕ) (x : List Bool) :
    (capCube c x).length = c * ((x.length + 2) * ((x.length + 2) * (x.length + 2))) := by
  simp [capCube, mkRepeat_length]

lemma poly_natAdd2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => natAdd (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_natAdd

lemma poly_natSub2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => natSub (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_natSub

lemma poly_natMul2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => natMul (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_natMul

lemma poly_natLt2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => natLt (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_natLt

lemma poly_natLe2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => natLe (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_natLe

lemma poly_listGet2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => listGet (encPair (f x) (g x))) :=
  poly_comp' (poly_pair hf hg) poly_listGet

lemma poly_listRev1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => listRev (f x)) :=
  poly_comp' hf poly_listRev

lemma poly_natNorm1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => natNorm (f x)) :=
  poly_comp' hf poly_natNorm

lemma replicate_append_cons {α : Type} (k : ℕ) (a : α) (acc : List α) :
    List.replicate k a ++ a :: acc = a :: (List.replicate k a ++ acc) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

lemma list_map_finRange_sum {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).map f).sum = ∑ c : Fin m, f c := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-! ### Part A.2: Parsing `encode x` -/

def splitUnaryStep (st : List Bool) : List Bool :=
  let rem := t1 st; let done := t21 st; let acc := t22 st
  if (done.head? == some true) || rem.isEmpty then st
  else if rem.head? == some true then
    encPair rem.tail (encPair [false] (true :: acc))
  else
    encPair rem.tail (encPair [true] acc)

lemma poly_splitUnaryStep : PolyTimeFun splitUnaryStep := by
  have hstop := poly_or (poly_headTrue1 poly_t21) (poly_isEmpty1 poly_t1)
  have hb1 := poly_pair (poly_tail1 poly_t1) (poly_pair (poly_const [false]) (poly_cons1 true poly_t22))
  have hb2 := poly_pair (poly_tail1 poly_t1) (poly_pair (poly_const [true]) poly_t22)
  exact poly_eq (poly_cond hstop poly_id' (poly_cond (poly_headTrue1 poly_t1) hb1 hb2))
    (fun st => by simp [splitUnaryStep])

def splitUnary (s : List Bool) : List Bool :=
  let st := capIter splitUnaryStep (fun x => x) (capLin 8) (fun s => encPair s (encPair [false] [])) s
  encPair (t22 st) (t1 st)

lemma poly_splitUnary : PolyTimeFun splitUnary := by
  have hst := poly_capIter poly_splitUnaryStep poly_id' (poly_capLin 8)
    (poly_pair poly_id' (poly_pair (poly_const [false]) (poly_const [])))
  exact poly_pair (poly_t22_1 hst) (poly_t1_1 hst)

lemma splitUnaryStep_fix (k : ℕ) (rem acc : List Bool) :
    splitUnaryStep^[k] (encPair rem (encPair [true] acc)) =
      encPair rem (encPair [true] acc) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : splitUnaryStep (encPair rem (encPair [true] acc)) =
        encPair rem (encPair [true] acc) := by simp [splitUnaryStep, t21]
    rw [h1, ih]

lemma splitUnaryStep_iter (k : ℕ) (u : ℕ) (rest acc : List Bool) :
    splitUnaryStep^[k] (encPair (List.replicate u true ++ false :: rest) (encPair [false] acc)) =
      if k ≤ u then
        encPair (List.replicate (u - k) true ++ false :: rest)
          (encPair [false] (List.replicate k true ++ acc))
      else
        encPair rest (encPair [true] (List.replicate u true ++ acc)) := by
  induction k generalizing u acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases u with
    | zero =>
      have h1 : splitUnaryStep (encPair (false :: rest) (encPair [false] acc)) =
          encPair rest (encPair [true] acc) := by
        simp [splitUnaryStep, t1, t21, t22]
      simp only [List.replicate_zero, List.nil_append, h1, splitUnaryStep_fix]
      simp
    | succ u =>
      have h1 : splitUnaryStep
          (encPair (true :: (List.replicate u true ++ false :: rest)) (encPair [false] acc)) =
          encPair (List.replicate u true ++ false :: rest) (encPair [false] (true :: acc)) := by
        simp [splitUnaryStep, t1, t21, t22]
      simp only [List.replicate_succ, List.cons_append, h1, ih]
      split_ifs with hku1 hku2
      · congr 1
        · congr 1; congr 1; omega
        · congr 1; exact replicate_append_cons k true acc
      · omega
      · omega
      · congr 2; exact replicate_append_cons u true acc

lemma splitUnary_eq (u : ℕ) (rest : List Bool) :
    splitUnary (List.replicate u true ++ [false] ++ rest) =
      encPair (List.replicate u true) rest := by
  set s := List.replicate u true ++ false :: rest
  have hs_eq : List.replicate u true ++ [false] ++ rest = s := by simp [s]
  rw [hs_eq]
  have hbd : ∀ i, i ≤ s.length →
      (splitUnaryStep^[i] (encPair s (encPair [false] []))).length ≤ (capLin 8 s).length := by
    intro i _
    rw [splitUnaryStep_iter, capLin_length]
    have hsl : s.length = u + 1 + rest.length := by
      simp only [s, List.length_append, List.length_replicate, List.length_cons]; omega
    split_ifs <;> simp only [encPair_length, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] <;> omega
  unfold splitUnary
  rw [capIter_eq splitUnaryStep (fun x => x) (capLin 8) (fun s => encPair s (encPair [false] [])) s hbd]
  have hlt : ¬ (s.length ≤ u) := by simp [s]
  rw [splitUnaryStep_iter, if_neg hlt]
  simp [t1, t22]

def takeDropStep (st : List Bool) : List Bool :=
  let rem := t1 st; let acc := t2 st
  if rem.isEmpty then st
  else encPair rem.tail ((rem.head? == some true) :: acc)

lemma poly_takeDropStep : PolyTimeFun takeDropStep := by
  have hb := poly_pair (poly_tail1 poly_t1) (poly_append2 (poly_headTrue1 poly_t1) poly_t2)
  exact poly_eq (poly_cond (poly_isEmpty1 poly_t1) poly_id' hb) (fun st => by simp [takeDropStep])

def takeDrop (x : List Bool) : List Bool :=
  let st := capIter takeDropStep t1 (capLin 8) (fun x => encPair (t2 x) []) x
  encPair (t2 st).reverse (t1 st)

lemma poly_takeDrop : PolyTimeFun takeDrop := by
  have hst := poly_capIter poly_takeDropStep poly_t1 (poly_capLin 8)
    (poly_pair poly_t2 (poly_const []))
  exact poly_pair (poly_rev1 (poly_t2_1 hst)) (poly_t1_1 hst)

lemma takeDropStep_iter (k : ℕ) (s acc : List Bool) :
    takeDropStep^[k] (encPair s acc) =
      encPair (s.drop k) ((s.take k).reverse ++ acc) := by
  induction k generalizing s acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases s with
    | nil =>
      have h1 : takeDropStep (encPair [] acc) = encPair [] acc := by simp [takeDropStep, t1]
      rw [h1, ih]; simp
    | cons b bs =>
      have h1 : takeDropStep (encPair (b :: bs) acc) = encPair bs (b :: acc) := by
        cases b <;> simp [takeDropStep, t1, t2]
      rw [h1, ih]; simp

lemma takeDrop_eq (len s : List Bool) :
    takeDrop (encPair len s) = encPair (s.take len.length) (s.drop len.length) := by
  set x := encPair len s
  have hbd : ∀ i, i ≤ (t1 x).length →
      (takeDropStep^[i] (encPair (t2 x) [])).length ≤ (capLin 8 x).length := by
    intro i _
    simp only [x, t2, decSnd_encPair, takeDropStep_iter, List.append_nil, encPair_length,
      List.length_drop, List.length_reverse, List.length_take, capLin_length]
    omega
  unfold takeDrop
  rw [capIter_eq takeDropStep t1 (capLin 8) (fun x => encPair (t2 x) []) x hbd]
  simp [x, t1, t2, takeDropStep_iter]

def splitHalfStep (st : List Bool) : List Bool :=
  let fast := t1 st; let slow := t21 st; let acc := t22 st
  if fast.isEmpty || fast.tail.isEmpty then st
  else encPair fast.tail.tail (encPair slow.tail ((slow.head? == some true) :: acc))

lemma poly_splitHalfStep : PolyTimeFun splitHalfStep := by
  have hstop := poly_or (poly_isEmpty1 poly_t1) (poly_isEmpty1 (poly_tail1 poly_t1))
  have hb := poly_pair (poly_tail1 (poly_tail1 poly_t1))
    (poly_pair (poly_tail1 poly_t21) (poly_append2 (poly_headTrue1 poly_t21) poly_t22))
  exact poly_eq (poly_cond hstop poly_id' hb) (fun st => by simp [splitHalfStep])

def splitHalf (s : List Bool) : List Bool :=
  let st := capIter splitHalfStep (fun x => x) (capLin 12) (fun s => encPair s (encPair s [])) s
  encPair (t22 st).reverse (t21 st)

lemma poly_splitHalf : PolyTimeFun splitHalf := by
  have hst := poly_capIter poly_splitHalfStep poly_id' (poly_capLin 12)
    (poly_pair poly_id' (poly_pair poly_id' (poly_const [])))
  exact poly_pair (poly_rev1 (poly_t22_1 hst)) (poly_t21_1 hst)

lemma splitHalfStep_fix (k : ℕ) (slow acc : List Bool) :
    splitHalfStep^[k] (encPair [] (encPair slow acc)) = encPair [] (encPair slow acc) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : splitHalfStep (encPair [] (encPair slow acc)) = encPair [] (encPair slow acc) := by
      simp [splitHalfStep, t1]
    rw [h1, ih]

lemma splitHalfStep_iter (k : ℕ) (fast slow acc : List Bool)
    (h2k : 2 * k ≤ fast.length) (hk : k ≤ slow.length) :
    splitHalfStep^[k] (encPair fast (encPair slow acc)) =
      encPair (fast.drop (2 * k)) (encPair (slow.drop k) ((slow.take k).reverse ++ acc)) := by
  induction k generalizing fast slow acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    rcases fast with _ | ⟨a, _ | ⟨b, fs⟩⟩
    · simp at h2k
    · simp at h2k; omega
    · cases slow with
      | nil => simp at hk
      | cons c cs =>
        have h1 : splitHalfStep (encPair (a :: b :: fs) (encPair (c :: cs) acc)) =
            encPair fs (encPair cs (c :: acc)) := by
          cases c <;> simp [splitHalfStep, t1, t21, t22]
        rw [h1, ih fs cs (c :: acc) (by simp at h2k; omega) (by simp at hk; omega)]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        simp [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc]

lemma splitHalf_eq (l₁ l₂ : List Bool) (hlen : l₁.length = l₂.length) :
    splitHalf (l₁ ++ l₂) = encPair l₁ l₂ := by
  set s := l₁ ++ l₂
  have hsl : s.length = 2 * l₁.length := by simp [s, hlen]; omega
  have hstep_all : ∀ i, splitHalfStep^[i] (encPair s (encPair s [])) =
      if i ≤ l₁.length then
        encPair (s.drop (2 * i)) (encPair (s.drop i) (s.take i).reverse)
      else
        encPair [] (encPair l₂ l₁.reverse) := by
    intro i
    by_cases hi : i ≤ l₁.length
    · rw [if_pos hi]
      simpa using splitHalfStep_iter i s s [] (by omega) (by omega)
    · rw [if_neg hi]
      have hdecomp : i = (i - l₁.length) + l₁.length := by omega
      rw [hdecomp, Function.iterate_add_apply]
      have hmid := splitHalfStep_iter l₁.length s s [] (by omega) (by omega)
      simp only [List.append_nil] at hmid
      have hd2 : s.drop (2 * l₁.length) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      have hd1 : s.drop l₁.length = l₂ := by simp [s]
      have ht1 : s.take l₁.length = l₁ := by simp [s]
      rw [hmid, hd2, hd1, ht1, splitHalfStep_fix]
  have hbd : ∀ i, i ≤ s.length →
      (splitHalfStep^[i] (encPair s (encPair s []))).length ≤ (capLin 12 s).length := by
    intro i _
    rw [hstep_all i, capLin_length]
    split_ifs <;> simp only [encPair_length, List.length_drop, List.length_reverse,
      List.length_take, List.length_nil] <;> omega
  unfold splitHalf
  rw [capIter_eq splitHalfStep (fun x => x) (capLin 12) (fun s => encPair s (encPair s [])) s hbd]
  rw [hstep_all s.length]
  by_cases hl0 : l₁.length = 0
  · have h1 : l₁ = [] := List.eq_nil_of_length_eq_zero hl0
    have h2 : l₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; simp [s, t21, t22]
  · have hgt : ¬ (s.length ≤ l₁.length) := by omega
    rw [if_neg hgt]; simp [t21, t22]

def unaryToBits (u : List Bool) : List Bool :=
  capIter (fun acc => natAdd (encPair acc [true])) (fun x => x) (capLin 4) (fun _ => []) u

lemma poly_unaryToBits : PolyTimeFun unaryToBits :=
  poly_capIter (poly_natAdd2 poly_id' (poly_const [true])) poly_id' (poly_capLin 4) (poly_const [])

lemma unaryToBits_iter (k : ℕ) :
    (fun acc => natAdd (encPair acc [true]))^[k] [] = Nat.bits k := by
  induction k with
  | zero => simp [bits_zero_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, natAdd_eq, natVal_bits]
    simp [natVal]

lemma unaryToBits_eq (u : List Bool) : unaryToBits u = Nat.bits u.length := by
  have hbd : ∀ i, i ≤ u.length →
      ((fun acc => natAdd (encPair acc [true]))^[i] []).length ≤ (capLin 4 u).length := by
    intro i hi
    rw [unaryToBits_iter, capLin_length]
    have hpow : i < 2 ^ i := Nat.lt_two_pow_self
    have hlen := bits_length_le_of_lt_pow hpow
    omega
  unfold unaryToBits
  rw [capIter_eq _ (fun x => x) (capLin 4) (fun _ => []) u hbd, unaryToBits_iter]

lemma bitsOfNat_natVal (w z : ℕ) (h : Nat.size z ≤ w) :
    natVal (bitsOfNat w z) = z := by
  induction w generalizing z with
  | zero =>
    have hz : z = 0 := Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst hz; simp [bitsOfNat]
  | succ w ih =>
    have hstep : bitsOfNat (w + 1) z = z.testBit 0 :: bitsOfNat w (z / 2) := by
      simp only [bitsOfNat, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      rw [Nat.testBit_succ]
    rw [hstep, natVal_cons]
    have hdiv : Nat.size (z / 2) ≤ w := by
      by_cases hz : z = 0
      · subst hz; simp
      · have hlt : z < 2 ^ (w + 1) := Nat.size_le.mp h
        have hlt2 : z / 2 < 2 ^ w := by rw [pow_succ'] at hlt; omega
        exact Nat.size_le.mpr hlt2
    rw [ih (z / 2) hdiv, Nat.testBit_zero]
    by_cases hm : z % 2 = 1
    · simp [hm]; omega
    · have hm0 : z % 2 = 0 := by omega
      simp [hm0]; omega

def matBitsOf (x : Input) : List Bool :=
  (List.ofFn fun i : Fin x.n => (List.ofFn fun c : Fin x.m =>
    [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten).flatten

lemma matBitsOf_length (x : Input) : (matBitsOf x).length = 2 * x.n * x.m := by
  unfold matBitsOf
  rw [List.length_flatten, List.map_ofFn]
  have hrow : ∀ i : Fin x.n,
      ((List.ofFn fun c : Fin x.m => [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten).length = 2 * x.m := by
    intro i
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_cons, List.length_nil, List.sum_ofFn,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  simp only [Function.comp_def, hrow, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

-- Staged parseInput so each stage composes cleanly without duplicating calls
def parseS2 (p1 : List Bool) : List Bool :=
  encPair (t1 p1) (splitUnary (t2 p1))

def parseS3 (p2 : List Bool) : List Bool :=
  encPair (t1 p2) (encPair (t21 p2) (splitUnary (t22 p2)))

def parseS4 (p3 : List Bool) : List Bool :=
  let nU := t1 p3; let mU := t21 p3; let kU := t221 p3; let r3 := t222 p3
  let matLen := mkRepeat nU (mU ++ mU)
  encPair nU (encPair mU (encPair (unaryToBits kU) (takeDrop (encPair matLen r3))))

def parseS5 (p4 : List Bool) : List Bool :=
  let nU := t1 p4; let mU := t21 p4; let kB := t221 p4
  let matBits := t1 (t222 p4); let rqBits := t2 (t222 p4)
  encPair nU (encPair mU (encPair kB (encPair matBits (splitHalf rqBits))))

def parseS6 (p5 : List Bool) : List Bool :=
  let nU := t1 p5; let mU := t21 p5; let kB := t221 p5
  let matBits := t1 (t222 p5); let rRaw := t21 (t222 p5); let qRaw := t22 (t222 p5)
  encPair nU (encPair mU (encPair kB (encPair matBits (encPair (natNorm rRaw) (natNorm qRaw)))))

def parseInput (raw : List Bool) : List Bool :=
  parseS6 (parseS5 (parseS4 (parseS3 (parseS2 (splitUnary raw)))))

lemma poly_parseS2 : PolyTimeFun parseS2 :=
  poly_pair poly_t1 (poly_comp' poly_t2 poly_splitUnary)

lemma poly_parseS3 : PolyTimeFun parseS3 :=
  poly_pair poly_t1 (poly_pair poly_t21 (poly_comp' poly_t22 poly_splitUnary))

lemma poly_parseS4 : PolyTimeFun parseS4 :=
  poly_pair poly_t1 (poly_pair poly_t21 (poly_pair (poly_comp' poly_t221 poly_unaryToBits)
    (poly_comp' (poly_pair (poly_mkRepeat poly_t1 (poly_append2 poly_t21 poly_t21)) poly_t222) poly_takeDrop)))

lemma poly_parseS5 : PolyTimeFun parseS5 :=
  poly_pair poly_t1 (poly_pair poly_t21 (poly_pair poly_t221
    (poly_pair (poly_t1_1 poly_t222) (poly_comp' (poly_t2_1 poly_t222) poly_splitHalf))))

lemma poly_parseS6 : PolyTimeFun parseS6 :=
  poly_pair poly_t1 (poly_pair poly_t21 (poly_pair poly_t221
    (poly_pair (poly_t1_1 poly_t222)
      (poly_pair (poly_natNorm1 (poly_t21_1 poly_t222)) (poly_natNorm1 (poly_t22_1 poly_t222))))))

lemma poly_parseInput : PolyTimeFun parseInput :=
  poly_comp_eq
    (poly_comp (poly_comp (poly_comp (poly_comp poly_splitUnary poly_parseS2) poly_parseS3)
      poly_parseS4) poly_parseS5)
    poly_parseS6 (fun _ => rfl)

lemma parseInput_eq (x : Input) :
    parseInput (encode x) =
      encPair (List.replicate x.n true)
        (encPair (List.replicate x.m true)
          (encPair (Nat.bits x.k)
            (encPair (matBitsOf x)
              (encPair (Nat.bits x.r) (Nat.bits x.q))))) := by
  set w := Nat.size x.q + Nat.size x.r + 1
  have henc : encode x = List.replicate x.n true ++ [false] ++
      (List.replicate x.m true ++ [false] ++
        (List.replicate x.k true ++ [false] ++
          (matBitsOf x ++ (bitsOfNat w x.r ++ bitsOfNat w x.q)))) := by
    simp [encode, matBitsOf, w, List.append_assoc]
  unfold parseInput parseS2 parseS3 parseS4 parseS5 parseS6
  rw [henc, splitUnary_eq]
  simp only [t1, t2, t21, t22, t221, t222, decFst_encPair, decSnd_encPair]
  rw [splitUnary_eq]
  simp only [t1, t2, t21, t22, t221, t222, decFst_encPair, decSnd_encPair]
  rw [splitUnary_eq]
  simp only [t1, t2, t21, t22, t221, t222, decFst_encPair, decSnd_encPair]
  rw [takeDrop_eq]
  have hml : (mkRepeat (List.replicate x.n true) (List.replicate x.m true ++ List.replicate x.m true)).length =
      (matBitsOf x).length := by
    rw [mkRepeat_length, matBitsOf_length]; simp; ring
  rw [hml, List.take_left, List.drop_left]
  simp only [t1, t2, t21, t22, t221, t222, decFst_encPair, decSnd_encPair]
  have hblen : (bitsOfNat w x.r).length = (bitsOfNat w x.q).length := by
    simp [bitsOfNat]
  rw [splitHalf_eq _ _ hblen]
  simp only [t1, t2, t21, t22, t221, t222, decFst_encPair, decSnd_encPair,
    unaryToBits_eq, List.length_replicate]
  rw [natNorm_eq_bits, natNorm_eq_bits,
    bitsOfNat_natVal w x.r (by omega), bitsOfNat_natVal w x.q (by omega)]

/-! ### Part A.3: Computing denominator `den = 2 ^ (∑ c, b c)` -/

def calcDenStep (st : List Bool) : List Bool :=
  let rem := t1 st; let acc := t2 st
  if rem.isEmpty || rem.tail.isEmpty then st
  else encPair rem.tail.tail (if rem.head? == some true then false :: acc else acc)

lemma poly_calcDenStep : PolyTimeFun calcDenStep := by
  have hstop := poly_or (poly_isEmpty1 poly_t1) (poly_isEmpty1 (poly_tail1 poly_t1))
  have hacc := poly_cond (poly_headTrue1 poly_t1) (poly_cons1 false poly_t2) poly_t2
  have hb := poly_pair (poly_tail1 (poly_tail1 poly_t1)) hacc
  exact poly_eq (poly_cond hstop poly_id' hb) (fun st => by simp [calcDenStep])

def calcDen (mat : List Bool) : List Bool :=
  let st := capIter calcDenStep (fun x => x) (capLin 8) (fun m => encPair m []) mat
  natNorm (t2 st ++ [true])

lemma poly_calcDen : PolyTimeFun calcDen := by
  have hst := poly_capIter poly_calcDenStep poly_id' (poly_capLin 8)
    (poly_pair poly_id' (poly_const []))
  exact poly_natNorm1 (poly_append2 (poly_t2_1 hst) (poly_const [true]))

def countOddTrue : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b₁ :: _ :: rest => b₁.toNat + countOddTrue rest

lemma countOddTrue_append (l₁ l₂ : List Bool) (heven : Even l₁.length) :
    countOddTrue (l₁ ++ l₂) = countOddTrue l₁ + countOddTrue l₂ := by
  match l₁ with
  | [] => simp [countOddTrue]
  | [a] => simp at heven
  | a :: b :: rest =>
    have hev' : Even rest.length := by
      rcases heven with ⟨k, hk⟩
      simp at hk
      exact ⟨k - 1, by omega⟩
    simp only [List.cons_append, countOddTrue, countOddTrue_append rest l₂ hev']
    omega

lemma calcDenStep_fix (k : ℕ) (acc : List Bool) :
    calcDenStep^[k] (encPair [] acc) = encPair [] acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : calcDenStep (encPair [] acc) = encPair [] acc := by simp [calcDenStep, t1]
    rw [h1, ih]

lemma calcDenStep_iter (k : ℕ) (s acc : List Bool) (heven : Even s.length) :
    ∃ rem acc', calcDenStep^[k] (encPair s acc) = encPair rem acc' ∧
      rem.length ≤ s.length ∧ acc'.length ≤ s.length + acc.length ∧
      (s.length ≤ 2 * k → rem = [] ∧ acc' = List.replicate (countOddTrue s) false ++ acc) := by
  induction k generalizing s acc with
  | zero =>
    refine ⟨s, acc, rfl, le_rfl, by omega, ?_⟩
    intro h0
    have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs; simp [countOddTrue]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    match s with
    | [] =>
      have h1 : calcDenStep (encPair [] acc) = encPair [] acc := by simp [calcDenStep, t1]
      rw [h1, calcDenStep_fix]
      exact ⟨[], acc, rfl, le_rfl, by omega, fun _ => ⟨rfl, by simp [countOddTrue]⟩⟩
    | [_] => simp at heven
    | a :: b :: rest =>
      have hev' : Even rest.length := by
        rcases heven with ⟨t, ht⟩; simp at ht; exact ⟨t - 1, by omega⟩
      have h1 : calcDenStep (encPair (a :: b :: rest) acc) =
          encPair rest (if a then false :: acc else acc) := by
        cases a <;> simp [calcDenStep, t1, t2]
      rw [h1]
      obtain ⟨rem, acc', heq, hr, ha, hfin⟩ := ih rest (if a then false :: acc else acc) hev'
      refine ⟨rem, acc', heq, by simp; omega, by cases a <;> simp at ha ⊢ <;> omega, ?_⟩
      intro hlen
      obtain ⟨rfl, rfl⟩ := hfin (by simp at hlen; omega)
      refine ⟨rfl, ?_⟩
      cases a with
      | false => simp [countOddTrue]
      | true =>
        simp only [Bool.toNat_true, countOddTrue, ↓reduceIte,
          show 1 + countOddTrue rest = countOddTrue rest + 1 by omega, List.replicate_succ, List.cons_append]
        exact replicate_append_cons (countOddTrue rest) false acc

lemma countOddTrue_matBitsOf (x : Input) :
    countOddTrue (matBitsOf x) =
      ∑ c : Fin x.m, (Finset.univ.filter fun i : Fin x.n => x.p i c = 1).card := by
  have hrow : ∀ i : Fin x.n,
      countOddTrue ((List.ofFn fun c : Fin x.m =>
        [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten) =
      (Finset.univ.filter fun c : Fin x.m => x.p i c = 1).card := by
    intro i
    have hgen : ∀ l : List (Fin x.m),
        countOddTrue ((l.map fun c => [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten) =
        (l.map fun c => (decide (x.p i c = 1)).toNat).sum := by
      intro l
      induction l with
      | nil => simp [countOddTrue]
      | cons c cs ih =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
          countOddTrue, ih, List.sum_cons]
    rw [List.ofFn_eq_map, hgen, list_map_finRange_sum, Finset.card_filter]
    congr 1; ext c; by_cases h : x.p i c = 1 <;> simp [h]
  have houter : ∀ l : List (Fin x.n),
      countOddTrue ((l.map fun i => (List.ofFn fun c : Fin x.m =>
        [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten).flatten) =
      (l.map fun i => (Finset.univ.filter fun c : Fin x.m => x.p i c = 1).card).sum := by
    intro l
    induction l with
    | nil => simp [countOddTrue]
    | cons i is ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons]
      have hev : Even ((List.ofFn fun c : Fin x.m =>
          [decide (x.p i c = 1), decide (x.p i c = 2)]).flatten).length := by
        rw [List.length_flatten, List.map_ofFn]
        simp only [Function.comp_def, List.length_cons, List.length_nil, List.sum_ofFn,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact ⟨x.m, by ring⟩
      rw [countOddTrue_append _ _ hev, hrow i, ih]
  unfold matBitsOf
  rw [List.ofFn_eq_map, houter, list_map_finRange_sum]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

lemma calcDen_eq (x : Input) :
    calcDen (matBitsOf x) =
      Nat.bits (∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i : Fin x.n => x.p i c = 1).card) := by
  set mat := matBitsOf x
  have hev : Even mat.length := by
    rw [matBitsOf_length]; exact ⟨x.n * x.m, by ring⟩
  have hbd : ∀ i, i ≤ mat.length →
      (calcDenStep^[i] (encPair mat [])).length ≤ (capLin 8 mat).length := by
    intro i _
    obtain ⟨rem, acc', heq, hr, ha, _⟩ := calcDenStep_iter i mat [] hev
    rw [heq, capLin_length]
    simp only [encPair_length, List.length_nil, add_zero] at ha ⊢
    omega
  unfold calcDen
  rw [capIter_eq calcDenStep (fun x => x) (capLin 8) (fun m => encPair m []) mat hbd]
  obtain ⟨rem, acc', heq, _, _, hfin⟩ := calcDenStep_iter mat.length mat [] hev
  obtain ⟨rfl, rfl⟩ := hfin (by omega)
  rw [heq]
  simp only [t2_encPair, List.append_nil]
  rw [natNorm_eq_bits, natVal_append]
  have hrep : ∀ s, natVal (List.replicate s false) = 0 := by
    intro s; induction s with
    | zero => rfl
    | succ s ih => simp [List.replicate_succ, natVal, ih]
  rw [hrep, List.length_replicate, zero_add]
  have h1 : natVal [true] = 1 := rfl
  rw [h1, mul_one, countOddTrue_matBitsOf, Finset.prod_pow_eq_pow_sum]

/-! ### Part A.4: Extracting `(a c, b c)` and computing Pascal rows & `S`, `L` tables -/

-- Stage extractColStep into two tiny steps so PolyTimeFun is instantaneous
def extractColS1 (st : List Bool) : List Bool :=
  let lv := t1 st; let ctx := t2 st
  let remMat := t1 lv; let ab := t2 lv
  let mU := t1 ctx
  encPair (takeDrop (encPair (mU ++ mU) remMat)) (encPair ab ctx)

def extractColS2a (mid : List Bool) : List Bool :=
  let sp := t1 mid; let rest := t2 mid
  let rowBits := t1 sp; let remMat' := t2 sp
  let ab := t1 rest; let ctx := t2 rest
  let cU := t2 ctx
  let atC := t2 (takeDrop (encPair (cU ++ cU) rowBits))
  encPair atC (encPair remMat' (encPair ab ctx))

def extractColS2b (mid : List Bool) : List Bool :=
  let atC := t1 mid; let rest := t2 mid
  let remMat' := t1 rest; let ab := t21 rest; let ctx := t22 rest
  let aU := t1 ab; let bU := t2 ab
  let bU' := if atC.head? == some true then true :: bU else bU
  let aU' := if atC.tail.head? == some true then true :: aU else aU
  encPair (encPair remMat' (encPair aU' bU')) ctx

def extractColStep (st : List Bool) : List Bool :=
  extractColS2b (extractColS2a (extractColS1 st))

lemma poly_extractColS1 : PolyTimeFun extractColS1 := by
  have hmU := poly_t1_1 poly_t2
  have hrem := poly_t1_1 poly_t1
  have hsp := poly_comp' (poly_pair (poly_append2 hmU hmU) hrem) poly_takeDrop
  exact poly_pair hsp (poly_pair (poly_t2_1 poly_t1) poly_t2)

lemma poly_extractColS2a : PolyTimeFun extractColS2a := by
  have hrow := poly_t1_1 poly_t1
  have hrem' := poly_t2_1 poly_t1
  have hab := poly_t1_1 poly_t2
  have hctx := poly_t2_1 poly_t2
  have hcU := poly_t2_1 hctx
  have hatC := poly_t2_1 (poly_comp' (poly_pair (poly_append2 hcU hcU) hrow) poly_takeDrop)
  exact poly_pair hatC (poly_pair hrem' (poly_pair hab hctx))

lemma poly_extractColS2b : PolyTimeFun extractColS2b := by
  have hatC := poly_t1
  have hrem' := poly_t1_1 poly_t2
  have hab := poly_t21_1 poly_t2
  have hctx := poly_t22_1 poly_t2
  have haU := poly_t1_1 hab
  have hbU := poly_t2_1 hab
  have hbU' := poly_cond (poly_headTrue1 hatC) (poly_cons1 true hbU) hbU
  have haU' := poly_cond (poly_headTrue1 (poly_tail1 hatC)) (poly_cons1 true haU) haU
  exact poly_eq (poly_pair (poly_pair hrem' (poly_pair haU' hbU')) hctx) (fun _ => by simp [extractColS2b])

lemma poly_extractColStep : PolyTimeFun extractColStep :=
  poly_comp_eq (poly_comp poly_extractColS1 poly_extractColS2a) poly_extractColS2b (fun _ => rfl)

-- Input: encPair nU (encPair mU (encPair cU matBits))
def extractCol (z : List Bool) : List Bool :=
  let st := capIter extractColStep t1 (capLin 12)
    (fun z => encPair (encPair (t222 z) (encPair [] [])) (encPair (t21 z) (t221 z))) z
  t2 (t1 st)

lemma poly_extractCol : PolyTimeFun extractCol := by
  have hinit := poly_pair (poly_pair poly_t222 (poly_pair (poly_const []) (poly_const [])))
    (poly_pair poly_t21 poly_t221)
  have hst := poly_capIter poly_extractColStep poly_t1 (poly_capLin 12) hinit
  exact poly_t2_1 (poly_t1_1 hst)

lemma rowBits_drop (x : Input) (i : Fin x.n) (c : Fin x.m) :
    ∃ rest,
      ((List.ofFn fun d : Fin x.m =>
        [decide (x.p i d = 1), decide (x.p i d = 2)]).flatten).drop (2 * c.val) =
      decide (x.p i c = 1) :: decide (x.p i c = 2) :: rest := by
  have hgen : ∀ (l : List (Fin x.m)) (k : ℕ) (hk : k < l.length),
      ∃ rest,
        ((l.map fun d => [decide (x.p i d = 1), decide (x.p i d = 2)]).flatten).drop (2 * k) =
        decide (x.p i l[k] = 1) :: decide (x.p i l[k] = 2) :: rest := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons d ds ih =>
      intro k hk
      cases k with
      | zero => exact ⟨(ds.map fun d => [decide (x.p i d = 1), decide (x.p i d = 2)]).flatten, by simp⟩
      | succ k =>
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
          List.getElem_cons_succ]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.drop_succ_cons, List.drop_succ_cons]
        exact ih k (by simp at hk; omega)
  rw [List.ofFn_eq_map]
  obtain ⟨rest, hrest⟩ := hgen (List.finRange x.m) c.val (by simp)
  refine ⟨rest, ?_⟩
  simpa using hrest

private def rowOf (x : Input) (i : Fin x.n) : List Bool :=
  (List.ofFn fun d : Fin x.m => [decide (x.p i d = 1), decide (x.p i d = 2)]).flatten

private lemma rowOf_length (x : Input) (i : Fin x.n) : (rowOf x i).length = 2 * x.m := by
  simp only [rowOf, List.length_flatten, List.map_ofFn, Function.comp_def,
    List.length_cons, List.length_nil, List.sum_ofFn, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

private lemma extractColStep_one (x : Input) (c : Fin x.m) (i : Fin x.n) (tail : List Bool) (a b : ℕ) :
    extractColStep
      (encPair (encPair (rowOf x i ++ tail)
        (encPair (List.replicate a true) (List.replicate b true)))
        (encPair (List.replicate x.m true) (List.replicate c.val true))) =
    encPair (encPair tail
      (encPair (List.replicate (a + (decide (x.p i c = 2)).toNat) true)
        (List.replicate (b + (decide (x.p i c = 1)).toNat) true)))
      (encPair (List.replicate x.m true) (List.replicate c.val true)) := by
  set mU := List.replicate x.m true
  set cU := List.replicate c.val true
  have htake : takeDrop (encPair (mU ++ mU) (rowOf x i ++ tail)) = encPair (rowOf x i) tail := by
    rw [takeDrop_eq]
    have hlen : (mU ++ mU).length = (rowOf x i).length := by simp [mU, rowOf_length]; omega
    rw [hlen, List.take_left, List.drop_left]
  obtain ⟨rest, hrest⟩ := rowBits_drop x i c
  have hdrop : takeDrop (encPair (cU ++ cU) (rowOf x i)) =
      encPair ((rowOf x i).take (2 * c.val)) (decide (x.p i c = 1) :: decide (x.p i c = 2) :: rest) := by
    rw [takeDrop_eq]
    have hlen : (cU ++ cU).length = 2 * c.val := by simp [cU]; omega
    rw [hlen]; exact congrArg (encPair _) hrest
  unfold extractColStep extractColS1 extractColS2a extractColS2b
  simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair]
  rw [htake]
  simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair]
  rw [hdrop]
  simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair, List.head?_cons, List.tail_cons]
  by_cases h1 : x.p i c = 1 <;> by_cases h2 : x.p i c = 2
  · exfalso; omega
  · simp [h1, h2, List.replicate_succ]
  · simp [h1, h2, List.replicate_succ]
  · simp [h1, h2]

private lemma extractColStep_list (x : Input) (c : Fin x.m) (l : List (Fin x.n))
    (tail : List Bool) (a b : ℕ) :
    extractColStep^[l.length]
      (encPair (encPair ((l.map (rowOf x)).flatten ++ tail)
        (encPair (List.replicate a true) (List.replicate b true)))
        (encPair (List.replicate x.m true) (List.replicate c.val true))) =
    encPair (encPair tail
      (encPair (List.replicate (a + (l.countP fun i => decide (x.p i c = 2))) true)
        (List.replicate (b + (l.countP fun i => decide (x.p i c = 1))) true)))
      (encPair (List.replicate x.m true) (List.replicate c.val true)) := by
  induction l generalizing tail a b with
  | nil => simp
  | cons i is ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [extractColStep_one x c i _ a b, ih]
    refine congrArg (fun p => encPair (encPair tail p)
      (encPair (List.replicate x.m true) (List.replicate c.val true))) ?_
    congr 1
    · congr 1; simp only [List.countP_cons]; by_cases h : x.p i c = 2 <;> simp [h] <;> omega
    · congr 1; simp only [List.countP_cons]; by_cases h : x.p i c = 1 <;> simp [h] <;> omega

lemma extractCol_eq (x : Input) (c : Fin x.m) :
    extractCol (encPair (List.replicate x.n true)
      (encPair (List.replicate x.m true)
        (encPair (List.replicate c.val true) (matBitsOf x)))) =
      encPair (List.replicate (Finset.univ.filter fun i : Fin x.n => x.p i c = 2).card true)
        (List.replicate (Finset.univ.filter fun i : Fin x.n => x.p i c = 1).card true) := by
  set nU := List.replicate x.n true
  set mU := List.replicate x.m true
  set cU := List.replicate c.val true
  set ctx := encPair mU cU
  have hprefix : ∀ (k : ℕ) (hk : k ≤ x.n),
      ∃ rem a b,
        extractColStep^[k] (encPair (encPair (matBitsOf x) (encPair [] [])) ctx) =
          encPair (encPair rem (encPair (List.replicate a true) (List.replicate b true))) ctx ∧
        rem.length ≤ (matBitsOf x).length ∧ a ≤ k ∧ b ≤ k := by
    intro k hk
    have hsplit : matBitsOf x = (((List.finRange x.n).take k).map (rowOf x)).flatten ++
        (((List.finRange x.n).drop k).map (rowOf x)).flatten := by
      unfold matBitsOf
      rw [List.ofFn_eq_map, ← List.flatten_append, ← List.map_append, List.take_append_drop]
      rfl
    have hltake : ((List.finRange x.n).take k).length = k := by simp; omega
    have hres := extractColStep_list x c ((List.finRange x.n).take k)
      (((List.finRange x.n).drop k).map (rowOf x)).flatten 0 0
    rw [hltake, ← hsplit] at hres
    refine ⟨_, _, _, hres, ?_, ?_, ?_⟩
    · rw [hsplit, List.length_append]; omega
    · have := List.countP_le_length (p := fun i => decide (x.p i c = 2)) (l := (List.finRange x.n).take k)
      omega
    · have := List.countP_le_length (p := fun i => decide (x.p i c = 1)) (l := (List.finRange x.n).take k)
      omega
  set z := encPair nU (encPair mU (encPair cU (matBitsOf x)))
  have hz_init : encPair (encPair (t222 z) (encPair [] [])) (encPair (t21 z) (t221 z)) =
      encPair (encPair (matBitsOf x) (encPair [] [])) ctx := by
    simp only [z, ctx, t21_encPair, t221_encPair, t222_encPair]
  have hz_t1 : t1 z = nU := by simp only [z, t1_encPair]
  have hbd : ∀ i, i ≤ (t1 z).length →
      (extractColStep^[i] (encPair (encPair (t222 z) (encPair [] [])) (encPair (t21 z) (t221 z)))).length ≤
        (capLin 12 z).length := by
    intro i hi
    rw [hz_t1, List.length_replicate] at hi
    rw [hz_init]
    obtain ⟨rem, a, b, heq, hrem, ha, hb⟩ := hprefix i hi
    rw [heq, capLin_length]
    simp only [encPair_length, List.length_replicate, z, nU, mU, cU, ctx]
    omega
  unfold extractCol
  rw [capIter_eq extractColStep t1 (capLin 12)
    (fun z => encPair (encPair (t222 z) (encPair [] [])) (encPair (t21 z) (t221 z))) z hbd]
  have hcnt : (t1 z).length = (List.finRange x.n).length := by
    rw [hz_t1, List.length_replicate, List.length_finRange]
  have hmat : matBitsOf x = ((List.finRange x.n).map (rowOf x)).flatten ++ [] := by
    rw [List.append_nil]; unfold matBitsOf; rw [List.ofFn_eq_map]; rfl
  rw [hcnt, hz_init, hmat]
  have hdone := extractColStep_list x c (List.finRange x.n) [] 0 0
  simp only [List.replicate_zero, zero_add] at hdone
  change t2 (t1 (extractColStep^[(List.finRange x.n).length]
    (encPair (encPair ((List.map (rowOf x) (List.finRange x.n)).flatten ++ [])
      (encPair [] []))
      (encPair (List.replicate x.m true) (List.replicate c.val true))))) = _
  rw [hdone]
  simp only [t1_encPair, t2_encPair]
  have hc : ∀ (v : Fin 3), ((List.finRange x.n).countP fun i => decide (x.p i c = v)) =
      (Finset.univ.filter fun i : Fin x.n => x.p i c = v).card := by
    intro v
    rw [Finset.card_filter]
    have : ∀ l : List (Fin x.n), (l.countP fun i => decide (x.p i c = v)) =
        (l.map fun i => if x.p i c = v then 1 else 0).sum := by
      intro l; induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
        by_cases h : x.p i c = v <;> simp [h] <;> omega
    rw [this, list_map_finRange_sum]
  rw [hc 2, hc 1]

-- zipAdd: adds two equal-length encList of Nat.bits
def zipAddStep (st : List Bool) : List Bool :=
  let r1 := t1 st; let r2 := t21 st; let acc := t22 st
  if r1.isEmpty then st
  else encPair (decSnd r1) (encPair (decSnd r2) (encPair (natAdd (encPair (decFst r1) (decFst r2))) acc))

lemma poly_zipAddStep : PolyTimeFun zipAddStep := by
  have hsum := poly_natAdd2 (poly_fst1 poly_t1) (poly_fst1 poly_t21)
  have hb := poly_pair (poly_snd1 poly_t1) (poly_pair (poly_snd1 poly_t21) (poly_pair hsum poly_t22))
  exact poly_eq (poly_cond (poly_isEmpty1 poly_t1) poly_id' hb) (fun st => by simp [zipAddStep])

def zipAdd (z : List Bool) : List Bool :=
  let st := capIter zipAddStep t1 (capLin 16) (fun z => encPair (t1 z) (encPair (t2 z) [])) z
  listRev (t22 st)

lemma poly_zipAdd : PolyTimeFun zipAdd := by
  have hst := poly_capIter poly_zipAddStep poly_t1 (poly_capLin 16)
    (poly_pair poly_t1 (poly_pair poly_t2 (poly_const [])))
  exact poly_listRev1 (poly_t22_1 hst)

lemma zipAddStep_fix (k : ℕ) (r2 acc : List Bool) :
    zipAddStep^[k] (encPair [] (encPair r2 acc)) = encPair [] (encPair r2 acc) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : zipAddStep (encPair [] (encPair r2 acc)) = encPair [] (encPair r2 acc) := by
      simp [zipAddStep, t1]
    rw [h1, ih]

lemma natAdd_len_le (a b : List Bool) :
    (natAdd (encPair a b)).length ≤ max a.length b.length + 1 := by
  rw [natAdd_eq]
  apply bits_length_le_of_lt_pow
  have h1 := natVal_lt_pow a; have h2 := natVal_lt_pow b
  have hp1 : 2 ^ a.length ≤ 2 ^ max a.length b.length := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hp2 : 2 ^ b.length ≤ 2 ^ max a.length b.length := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]; omega

lemma zipAddStep_iter (k : ℕ) (xs ys acc : List (List Bool)) (hlen : xs.length = ys.length) :
    ∃ xs' ys' acc',
      zipAddStep^[k] (encPair (encList xs) (encPair (encList ys) (encList acc))) =
        encPair (encList xs') (encPair (encList ys') (encList acc')) ∧
      (encList xs').length ≤ (encList xs).length ∧
      (encList ys').length ≤ (encList ys).length ∧
      (encList acc').length ≤ (encList acc).length + 2 * (encList xs).length + 2 * (encList ys).length ∧
      (xs.length ≤ k → xs' = [] ∧ ys' = [] ∧
        acc' = (List.zipWith (fun a b => Nat.bits (natVal a + natVal b)) xs ys).reverse ++ acc) := by
  induction k generalizing xs ys acc with
  | zero =>
    refine ⟨xs, ys, acc, rfl, le_rfl, le_rfl, by omega, ?_⟩
    intro h0
    cases xs with
    | nil =>
      cases ys with
      | nil => exact ⟨rfl, rfl, by simp⟩
      | cons _ _ => simp at hlen
    | cons _ _ => simp at h0
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        have h1 : zipAddStep (encPair [] (encPair [] (encList acc))) =
            encPair [] (encPair [] (encList acc)) := by simp [zipAddStep, t1]
        rw [encList_nil, h1, zipAddStep_fix]
        exact ⟨[], [], acc, rfl, le_rfl, le_rfl, by omega, fun _ => ⟨rfl, rfl, by simp⟩⟩
      | cons _ _ => simp at hlen
    | cons a xs' =>
      cases ys with
      | nil => simp at hlen
      | cons b ys' =>
        have hne : (encPair a (encList xs')).isEmpty = false := by
          cases a <;> simp [encPair, encSelf_nil, encSelf_cons]
        have h1 : zipAddStep (encPair (encList (a :: xs')) (encPair (encList (b :: ys')) (encList acc))) =
            encPair (encList xs') (encPair (encList ys')
              (encList (Nat.bits (natVal a + natVal b) :: acc))) := by
          simp only [zipAddStep, t1, t21, t22, decFst_encPair, decSnd_encPair, encList_cons,
            hne, Bool.false_eq_true, ↓reduceIte, natAdd_eq]
        rw [h1]
        obtain ⟨rx, ry, ra, heq, hx, hy, ha, hfin⟩ :=
          ih xs' ys' (Nat.bits (natVal a + natVal b) :: acc) (by simp at hlen; omega)
        have haddlen : (Nat.bits (natVal a + natVal b)).length ≤ a.length + b.length + 1 := by
          have := natAdd_len_le a b; rw [natAdd_eq] at this; omega
        refine ⟨rx, ry, ra, heq, ?_, ?_, ?_, ?_⟩
        · simp only [encList_cons, encPair_length] at hx ⊢; omega
        · simp only [encList_cons, encPair_length] at hy ⊢; omega
        · simp only [encList_cons, encPair_length] at ha ⊢; omega
        · intro hk
          obtain ⟨rfl, rfl, rfl⟩ := hfin (by simp at hk; omega)
          exact ⟨rfl, rfl, by simp⟩

lemma zipAdd_eq (xs ys : List ℕ) (hlen : xs.length = ys.length) :
    zipAdd (encPair (encList (xs.map Nat.bits)) (encList (ys.map Nat.bits))) =
      encList ((List.zipWith (· + ·) xs ys).map Nat.bits) := by
  set z := encPair (encList (xs.map Nat.bits)) (encList (ys.map Nat.bits))
  have hbd : ∀ i, i ≤ (t1 z).length →
      (zipAddStep^[i] (encPair (t1 z) (encPair (t2 z) []))).length ≤ (capLin 16 z).length := by
    intro i _
    simp only [z, t1, t2, decFst_encPair, decSnd_encPair]
    obtain ⟨rx, ry, ra, heq, hx, hy, ha, _⟩ :=
      zipAddStep_iter i (xs.map Nat.bits) (ys.map Nat.bits) [] (by simp [hlen])
    rw [show ([] : List Bool) = encList [] from rfl, heq, capLin_length]
    simp only [encPair_length, encList_nil, List.length_nil, zero_add] at ha ⊢
    omega
  unfold zipAdd
  rw [capIter_eq zipAddStep t1 (capLin 16) _ z hbd]
  simp only [z, t1, t2, decFst_encPair, decSnd_encPair]
  have hge : (xs.map Nat.bits).length ≤ (encList (xs.map Nat.bits)).length := encList_len_ge _
  obtain ⟨rx, ry, ra, heq, _, _, _, hfin⟩ :=
    zipAddStep_iter (encList (xs.map Nat.bits)).length (xs.map Nat.bits) (ys.map Nat.bits) [] (by simp [hlen])
  obtain ⟨rfl, rfl, rfl⟩ := hfin hge
  rw [show ([] : List Bool) = encList [] from rfl, heq]
  simp only [t22, decSnd_encPair, List.append_nil, listRev_eq, List.reverse_reverse]
  congr 1
  have hzw : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length →
      List.zipWith (fun a b => Nat.bits (natVal a + natVal b)) (l₁.map Nat.bits) (l₂.map Nat.bits) =
        (List.zipWith (· + ·) l₁ l₂).map Nat.bits := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ h; cases l₂ <;> simp
    | cons a l₁ ih =>
      intro l₂ h
      cases l₂ with
      | nil => simp at h
      | cons b l₂ =>
        simp only [List.map_cons, List.zipWith_cons_cons, natVal_bits]
        rw [ih l₂ (by simp at h; omega)]
  exact hzw xs ys hlen

-- Pascal row
def pascalRowNat (b : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [1] (fun k prev =>
    List.ofFn fun j : Fin (k + 2) =>
      if j.val = 0 then 1 else prev[j.val - 1]?.getD 0 + prev[j.val]?.getD 0) b

lemma pascalRowNat_length (b : ℕ) : (pascalRowNat b).length = b + 1 := by
  cases b <;> simp [pascalRowNat]

lemma pascalRowNat_entry (b j : ℕ) : (pascalRowNat b)[j]?.getD 0 = b.choose j := by
  induction b generalizing j with
  | zero => cases j <;> simp [pascalRowNat, Nat.choose]
  | succ b ih =>
    cases j with
    | zero => simp [pascalRowNat]
    | succ j =>
      by_cases hj : j + 1 < b + 2
      · change (List.ofFn fun i : Fin (b + 2) =>
            if i.val = 0 then 1
            else (pascalRowNat b)[i.val - 1]?.getD 0 + (pascalRowNat b)[i.val]?.getD 0)[j + 1]?.getD 0 =
          (b + 1).choose (j + 1)
        simp only [List.getElem?_ofFn, dif_pos hj, Option.getD_some,
          Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ih, Nat.choose_succ_succ]
      · have hlt : b + 1 < j + 1 := by omega
        change (List.ofFn fun i : Fin (b + 2) =>
            if i.val = 0 then 1
            else (pascalRowNat b)[i.val - 1]?.getD 0 + (pascalRowNat b)[i.val]?.getD 0)[j + 1]?.getD 0 =
          (b + 1).choose (j + 1)
        simp only [List.getElem?_ofFn, dif_neg hj, Option.getD_none,
          Nat.choose_eq_zero_of_lt hlt]

lemma list_getElem_eq_getElem?_getD {l : List ℕ} {j : ℕ} (h : j < l.length) :
    l[j] = l[j]?.getD 0 := by
  simp [List.getElem?_eq_getElem h]

lemma pascalRowNat_succ_zipWith (b : ℕ) :
    pascalRowNat (b + 1) = List.zipWith (· + ·) (0 :: pascalRowNat b) (pascalRowNat b ++ [0]) := by
  apply List.ext_getElem
  · simp [pascalRowNat_length]
  · intro j h1 h2
    have hj : j < b + 2 := by rw [pascalRowNat_length] at h1; exact h1
    rw [list_getElem_eq_getElem?_getD h1, pascalRowNat_entry, List.getElem_zipWith]
    cases j with
    | zero =>
      have h0 : 0 < (pascalRowNat b).length := by rw [pascalRowNat_length]; omega
      rw [List.getElem_cons_zero, List.getElem_append_left h0,
        list_getElem_eq_getElem?_getD h0, pascalRowNat_entry]
      simp
    | succ j =>
      have hj1 : j < (pascalRowNat b).length := by rw [pascalRowNat_length]; omega
      rw [List.getElem_cons_succ, list_getElem_eq_getElem?_getD hj1, pascalRowNat_entry]
      by_cases hj2 : j + 1 < (pascalRowNat b).length
      · rw [List.getElem_append_left hj2, list_getElem_eq_getElem?_getD hj2,
          pascalRowNat_entry, Nat.choose_succ_succ]
      · have hjeq : j = b := by rw [pascalRowNat_length] at hj2; omega
        subst hjeq
        rw [List.getElem_append_right (by rw [pascalRowNat_length])]
        simp [pascalRowNat_length, Nat.choose_succ_succ, Nat.choose_eq_zero_of_lt]

def pascalStep (prev : List Bool) : List Bool :=
  zipAdd (encPair (encPair [] prev) (prev ++ encSelf []))

lemma poly_pascalStep : PolyTimeFun pascalStep :=
  poly_comp_eq (poly_pair (poly_pair (poly_const []) poly_id')
    (poly_append2 poly_id' (poly_const (encSelf [])))) poly_zipAdd (fun _ => rfl)

lemma pascalStep_eq (b : ℕ) :
    pascalStep (encList ((pascalRowNat b).map Nat.bits)) =
      encList ((pascalRowNat (b + 1)).map Nat.bits) := by
  unfold pascalStep
  have h1 : encPair [] (encList ((pascalRowNat b).map Nat.bits)) =
      encList ((0 :: pascalRowNat b).map Nat.bits) := by
    simp [encList_cons, bits_zero_eq]
  have h2 : encList ((pascalRowNat b).map Nat.bits) ++ encSelf [] =
      encList ((pascalRowNat b ++ [0]).map Nat.bits) := by
    simp [encList_append, encList_cons, encList_nil, encPair, bits_zero_eq]
  rw [h1, h2, zipAdd_eq _ _ (by simp), ← pascalRowNat_succ_zipWith]

lemma pascalStep_iter (b : ℕ) :
    pascalStep^[b] (encList [[true]]) = encList ((pascalRowNat b).map Nat.bits) := by
  induction b with
  | zero => simp [pascalRowNat, bits_one_eq]
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, pascalStep_eq]

def pascalRow (bU : List Bool) : List Bool :=
  capIter pascalStep (fun x => x) (capQuad 8) (fun _ => encList [[true]]) bU

lemma poly_pascalRow : PolyTimeFun pascalRow :=
  poly_capIter poly_pascalStep poly_id' (poly_capQuad 8) (poly_const (encList [[true]]))

lemma pascalRowNat_encList_len_le (b : ℕ) :
    (encList ((pascalRowNat b).map Nat.bits)).length ≤ (b + 1) * (2 * (b + 1) + 2) := by
  have hlen : ((pascalRowNat b).map Nat.bits).length = b + 1 := by
    simp [pascalRowNat_length]
  calc (encList ((pascalRowNat b).map Nat.bits)).length
      ≤ ((pascalRowNat b).map Nat.bits).length * (2 * (b + 1) + 2) := by
        apply encList_length_le_mul
        intro l hl
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        have heq : (pascalRowNat b)[j] = b.choose j := by
          rw [list_getElem_eq_getElem?_getD hj, pascalRowNat_entry]
        rw [heq]
        apply bits_length_le_of_lt_pow
        have hle : b.choose j ≤ 2 ^ b := by
          calc b.choose j ≤ ∑ k ∈ Finset.range (b + 1), b.choose k := by
                apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                rw [Finset.mem_range]; rw [pascalRowNat_length] at hj; omega
            _ = 2 ^ b := Nat.sum_range_choose b
        have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
        rw [pow_succ]; omega
    _ = (b + 1) * (2 * (b + 1) + 2) := by rw [hlen]

lemma pascalRow_eq (bU : List Bool) :
    pascalRow bU = encList ((pascalRowNat bU.length).map Nat.bits) := by
  have hbd : ∀ i, i ≤ bU.length →
      (pascalStep^[i] (encList [[true]])).length ≤ (capQuad 8 bU).length := by
    intro i hi
    rw [pascalStep_iter, capQuad_length]
    have hle := pascalRowNat_encList_len_le i
    nlinarith
  unfold pascalRow
  rw [capIter_eq pascalStep (fun x => x) (capQuad 8) (fun _ => encList [[true]]) bU hbd,
    pascalStep_iter]

-- zerosList u = encList (List.replicate u.length [])
def zerosList (u : List Bool) : List Bool :=
  mkRepeat u [false, false]

lemma poly_zerosList : PolyTimeFun zerosList :=
  poly_mkRepeat poly_id' (poly_const [false, false])

lemma zerosList_eq (u : List Bool) :
    zerosList u = encList (List.replicate u.length []) := by
  have hrep : ∀ k (acc : List Bool),
      repStep^[k] (encPair [false, false] acc) =
        encPair [false, false] (encList (List.replicate k []) ++ acc) := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [Function.iterate_succ_apply]
      simp only [repStep, t1, t2, decFst_encPair, decSnd_encPair]
      rw [ih ([false, false] ++ acc)]
      congr 1
      rw [List.replicate_succ', encList_append, encList_cons, encList_nil]
      simp [encPair, List.append_assoc]
  unfold zerosList mkRepeat
  rw [hrep u.length []]
  simp [t2]

-- mkWtList (encPair nU (encPair aU bU)) = encList (List.ofFn fun j : Fin (n + 1) => Nat.bits (wt j))
def mkWtList (z : List Bool) : List Bool :=
  let nU := t1 z; let aU := t21 z; let bU := t22 z
  let padAfter := t2 (takeDrop (encPair (aU ++ bU) nU))
  zerosList aU ++ pascalRow bU ++ zerosList padAfter

lemma poly_mkWtList : PolyTimeFun mkWtList := by
  have hpad := poly_t2_1 (poly_comp' (poly_pair (poly_append2 poly_t21 poly_t22) poly_t1) poly_takeDrop)
  exact poly_append2 (poly_append2 (poly_comp' poly_t21 poly_zerosList) (poly_comp' poly_t22 poly_pascalRow))
    (poly_comp' hpad poly_zerosList)

lemma mkWtList_eq (n a b : ℕ) (hab : a + b ≤ n) :
    mkWtList (encPair (List.replicate n true)
      (encPair (List.replicate a true) (List.replicate b true))) =
      encList (List.ofFn fun j : Fin (n + 1) =>
        Nat.bits (if a ≤ j.val then (pascalRowNat b)[j.val - a]?.getD 0 else 0)) := by
  unfold mkWtList
  simp only [t1, t21, t22, decFst_encPair, decSnd_encPair, takeDrop_eq, t2,
    zerosList_eq, pascalRow_eq, List.length_append, List.length_replicate, List.length_drop]
  rw [← encList_append, ← encList_append]
  congr 1
  apply List.ext_getElem
  · simp [pascalRowNat_length]; omega
  · intro j h1 h2
    simp only [List.getElem_ofFn]
    have hj : j < n + 1 := by simpa using h2
    by_cases hja : j < a
    · have hnot : ¬ (a ≤ j) := by omega
      rw [if_neg hnot, bits_zero_eq]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    · have hge : a ≤ j := by omega
      rw [if_pos hge]
      by_cases hjb : j < a + b + 1
      · rw [List.getElem_append_left (by simp [pascalRowNat_length]; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, List.getElem_map]
        have hlt : j - a < (pascalRowNat b).length := by rw [pascalRowNat_length]; omega
        simp [hlt]
      · rw [List.getElem_append_right (by simp [pascalRowNat_length]; omega)]
        simp only [List.getElem_replicate]
        have hgt : (pascalRowNat b).length ≤ j - a := by rw [pascalRowNat_length]; omega
        simp [List.getElem?_eq_none hgt, bits_zero_eq]

-- Prefix sum step for LList and SList
def prefixSumStep (st : List Bool) : List Bool :=
  let rem := t1 st; let runSum := t21 st; let acc := t22 st
  if rem.isEmpty then st
  else
    let runSum' := natAdd (encPair runSum (decFst rem))
    encPair (decSnd rem) (encPair runSum' (encPair runSum' acc))

lemma poly_prefixSumStep : PolyTimeFun prefixSumStep := by
  have hsum := poly_natAdd2 poly_t21 (poly_fst1 poly_t1)
  have hb := poly_pair (poly_snd1 poly_t1) (poly_pair hsum (poly_pair hsum poly_t22))
  exact poly_eq (poly_cond (poly_isEmpty1 poly_t1) poly_id' hb) (fun st => by simp [prefixSumStep])

def mkLList (z : List Bool) : List Bool :=
  let st := capIter prefixSumStep (fun z => true :: t1 z) (capQuad 16)
    (fun z => encPair (t2 z) (encPair [] [])) z
  listRev (t22 st)

lemma poly_mkLList : PolyTimeFun mkLList := by
  have hst := poly_capIter poly_prefixSumStep (poly_cons1 true poly_t1) (poly_capQuad 16)
    (poly_pair poly_t2 (poly_pair (poly_const []) (poly_const [])))
  exact poly_listRev1 (poly_t22_1 hst)

def mkSList (z : List Bool) : List Bool :=
  let st := capIter prefixSumStep (fun z => true :: t1 z) (capQuad 16)
    (fun z => encPair (listRev (t2 z)) (encPair [] (encList [[]]))) z
  t22 st

lemma poly_mkSList : PolyTimeFun mkSList := by
  have hst := poly_capIter poly_prefixSumStep (poly_cons1 true poly_t1) (poly_capQuad 16)
    (poly_pair (poly_listRev1 poly_t2) (poly_pair (poly_const []) (poly_const (encList [[]]))))
  exact poly_t22_1 hst

lemma prefixSumStep_iter (k : ℕ) (xs : List ℕ) (runSum : ℕ) (acc : List (List Bool))
    (hk : k ≤ xs.length) :
    prefixSumStep^[k] (encPair (encList (xs.map Nat.bits)) (encPair (Nat.bits runSum) (encList acc))) =
      encPair (encList ((xs.drop k).map Nat.bits))
        (encPair (Nat.bits (runSum + (xs.take k).sum))
          (encList ((List.ofFn fun i : Fin k =>
            Nat.bits (runSum + (xs.take (i.val + 1)).sum)).reverse ++ acc))) := by
  induction k generalizing xs runSum acc with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simp at hk
    | cons a xs' =>
      have hne : (encPair (Nat.bits a) (encList (xs'.map Nat.bits))).isEmpty = false := by
        cases Nat.bits a <;> simp [encPair, encSelf_nil, encSelf_cons]
      have h1 : prefixSumStep
          (encPair (encList ((a :: xs').map Nat.bits)) (encPair (Nat.bits runSum) (encList acc))) =
          encPair (encList (xs'.map Nat.bits))
            (encPair (Nat.bits (runSum + a)) (encList (Nat.bits (runSum + a) :: acc))) := by
        simp only [prefixSumStep, List.map_cons, encList_cons, t1, t21, t22,
          decFst_encPair, decSnd_encPair, hne, Bool.false_eq_true, ↓reduceIte, natAdd_eq, natVal_bits]
      rw [h1, ih xs' (runSum + a) (Nat.bits (runSum + a) :: acc) (by simp at hk; omega)]
      simp only [List.drop_succ_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      congr 2; congr 1
      rw [List.ofFn_succ, List.reverse_cons, List.append_assoc]
      simp [Nat.add_assoc]

lemma mkLList_eq (n : ℕ) (ws : List ℕ) (hlen : ws.length = n + 1) (hsum : ws.sum ≤ 2 ^ n) :
    mkLList (encPair (List.replicate n true) (encList (ws.map Nat.bits))) =
      encList (List.ofFn fun t : Fin (n + 1) => Nat.bits ((ws.take (t.val + 1)).sum)) := by
  set z := encPair (List.replicate n true) (encList (ws.map Nat.bits))
  have hinit0 : encPair (t2 z) (encPair [] []) =
      encPair (encList (ws.map Nat.bits)) (encPair (Nat.bits 0) (encList [])) := by
    simp [z, t2, bits_zero_eq]
  have hbd : ∀ i, i ≤ (true :: t1 z).length →
      (prefixSumStep^[i] (encPair (t2 z) (encPair [] []))).length ≤ (capQuad 16 z).length := by
    intro i hi
    have hile : i ≤ n + 1 := by
      simp only [z, t1_encPair, List.length_cons, List.length_replicate] at hi; exact hi
    rw [hinit0, prefixSumStep_iter i ws 0 [] (by omega), capQuad_length]
    have hdrop_len : (encList ((ws.drop i).map Nat.bits)).length ≤ (encList (ws.map Nat.bits)).length := by
      have hsp : ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
      conv_rhs => rw [hsp, List.map_append, encList_append, List.length_append]
      omega
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hrun_len : (Nat.bits (0 + (ws.take i).sum)).length ≤ n + 1 := by
      apply bits_length_le_of_lt_pow
      have ht : (ws.take i).sum ≤ ws.sum := by
        have hsp : ws = ws.take i ++ ws.drop i := (List.take_append_drop i ws).symm
        conv_rhs => rw [hsp, List.sum_append]
        omega
      rw [pow_succ]; omega
    have hacc_len : (encList ((List.ofFn fun j : Fin i =>
        Nat.bits (0 + (ws.take (j.val + 1)).sum)).reverse ++ [])).length ≤
        i * (2 * (n + 1) + 2) := by
      rw [List.append_nil]
      calc _ ≤ ((List.ofFn fun j : Fin i =>
            Nat.bits (0 + (ws.take (j.val + 1)).sum)).reverse).length * (2 * (n + 1) + 2) := by
            apply encList_length_le_mul
            intro l hl
            rw [List.mem_reverse, List.mem_ofFn] at hl
            obtain ⟨j, rfl⟩ := hl
            apply bits_length_le_of_lt_pow
            have ht : (ws.take (j.val + 1)).sum ≤ ws.sum := by
              have hsp := (List.take_append_drop (j.val + 1) ws).symm
              conv_rhs => rw [hsp, List.sum_append]
              omega
            rw [pow_succ]; omega
        _ = i * (2 * (n + 1) + 2) := by simp
    have hzn : n ≤ z.length := by simp [z, encPair_length]; omega
    have hzw : (encList (ws.map Nat.bits)).length ≤ z.length := by simp [z, encPair_length]
    simp only [encPair_length]
    nlinarith
  unfold mkLList
  rw [capIter_eq prefixSumStep (fun z => true :: t1 z) (capQuad 16) _ z hbd]
  have hcnt : (true :: t1 z).length = n + 1 := by simp [z, t1]
  rw [hcnt, hinit0, prefixSumStep_iter (n + 1) ws 0 [] (by omega)]
  simp [t22, listRev_eq]

lemma mkSList_eq (n : ℕ) (ws : List ℕ) (hlen : ws.length = n + 1) (hsum : ws.sum ≤ 2 ^ n) :
    mkSList (encPair (List.replicate n true) (encList (ws.map Nat.bits))) =
      encList (List.ofFn fun t : Fin (n + 2) => Nat.bits ((ws.drop t.val).sum)) := by
  set z := encPair (List.replicate n true) (encList (ws.map Nat.bits))
  have hrev_sum : ws.reverse.sum ≤ 2 ^ n := by simpa using hsum
  have hrev_len : ws.reverse.length = n + 1 := by simp [hlen]
  have hinit0 : encPair (listRev (t2 z)) (encPair [] (encList [[]])) =
      encPair (encList (ws.reverse.map Nat.bits)) (encPair (Nat.bits 0) (encList [[]])) := by
    simp [z, t2, listRev_eq, List.map_reverse, bits_zero_eq]
  have hbd : ∀ i, i ≤ (true :: t1 z).length →
      (prefixSumStep^[i] (encPair (listRev (t2 z)) (encPair [] (encList [[]])))).length ≤
        (capQuad 16 z).length := by
    intro i hi
    have hile : i ≤ n + 1 := by
      simp only [z, t1_encPair, List.length_cons, List.length_replicate] at hi; exact hi
    rw [hinit0, prefixSumStep_iter i ws.reverse 0 [[]] (by omega), capQuad_length]
    have hdrop_len : (encList ((ws.reverse.drop i).map Nat.bits)).length ≤
        (encList (ws.reverse.map Nat.bits)).length := by
      have hsp := (List.take_append_drop i ws.reverse).symm
      conv_rhs => rw [hsp, List.map_append, encList_append, List.length_append]
      omega
    have hrev_enc_len : (encList (ws.reverse.map Nat.bits)).length =
        (encList (ws.map Nat.bits)).length := by
      have hgen : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
        intro l; induction l with
        | nil => rfl
        | cons a ls ih =>
          simp only [List.reverse_cons, encList_append, encList_cons, encList_nil,
            List.length_append, encPair_length, List.length_nil, ih]
          omega
      rw [List.map_reverse, hgen]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hrun_len : (Nat.bits (0 + (ws.reverse.take i).sum)).length ≤ n + 1 := by
      apply bits_length_le_of_lt_pow
      have ht : (ws.reverse.take i).sum ≤ ws.reverse.sum := by
        have hsp := (List.take_append_drop i ws.reverse).symm
        conv_rhs => rw [hsp, List.sum_append]
        omega
      rw [pow_succ]; omega
    have hacc_len : (encList ((List.ofFn fun j : Fin i =>
        Nat.bits (0 + (ws.reverse.take (j.val + 1)).sum)).reverse ++ [[]])).length ≤
        (i + 1) * (2 * (n + 1) + 2) := by
      calc _ ≤ ((List.ofFn fun j : Fin i =>
            Nat.bits (0 + (ws.reverse.take (j.val + 1)).sum)).reverse ++ [[]]).length *
              (2 * (n + 1) + 2) := by
            apply encList_length_le_mul
            intro l hl
            rcases List.mem_append.mp hl with hl | hl
            · rw [List.mem_reverse, List.mem_ofFn] at hl
              obtain ⟨j, rfl⟩ := hl
              apply bits_length_le_of_lt_pow
              have ht : (ws.reverse.take (j.val + 1)).sum ≤ ws.reverse.sum := by
                have hsp := (List.take_append_drop (j.val + 1) ws.reverse).symm
                conv_rhs => rw [hsp, List.sum_append]
                omega
              rw [pow_succ]; omega
            · simp at hl; subst hl; simp
        _ = (i + 1) * (2 * (n + 1) + 2) := by simp
    have hzn : n ≤ z.length := by simp [z, encPair_length]; omega
    have hzw : (encList (ws.map Nat.bits)).length ≤ z.length := by simp [z, encPair_length]
    simp only [encPair_length]
    nlinarith
  unfold mkSList
  rw [capIter_eq prefixSumStep (fun z => true :: t1 z) (capQuad 16) _ z hbd]
  have hcnt : (true :: t1 z).length = n + 1 := by simp [z, t1]
  rw [hcnt, hinit0, prefixSumStep_iter (n + 1) ws.reverse 0 [[]] (by omega)]
  simp only [t22, decSnd_encPair, zero_add]
  congr 1
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    simp only [List.getElem_ofFn]
    have ht : t < n + 2 := by rw [List.length_ofFn] at h2; exact h2
    by_cases htn : t < n + 1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      have htake_rev : ws.reverse.take (n + 1 - 1 - t + 1) = (ws.drop t).reverse := by
        have hlen' : ws.length - (n + 1 - 1 - t + 1) = t := by omega
        rw [List.take_reverse, hlen']
      rw [htake_rev, List.sum_reverse]
    · have hteq : t = n + 1 := by omega
      subst hteq
      rw [List.getElem_append_right (by simp)]
      simp [List.drop_eq_nil_of_le (by omega : ws.length ≤ n + 1), bits_zero_eq]

-- Build allS and allL tables
-- Input: z = encPair nU (encPair mU matBits)
def buildTablesS1 (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let cU := t1 lv
  let nU := t1 z; let mU := t21 z; let matBits := t22 z
  let ab := extractCol (encPair nU (encPair mU (encPair cU matBits)))
  let wtL := mkWtList (encPair nU ab)
  encPair wtL st

def buildTablesS2 (mid : List Bool) : List Bool :=
  let wtL := t1 mid; let st := t2 mid
  let lv := t1 st; let z := t2 st
  let cU := t1 lv; let allSRev := t21 lv; let allLRev := t22 lv
  let nU := t1 z
  let sL := mkSList (encPair nU wtL)
  let lL := mkLList (encPair nU wtL)
  encPair (encPair (true :: cU) (encPair (encPair sL allSRev) (encPair lL allLRev))) z

def buildTablesStep (st : List Bool) : List Bool :=
  buildTablesS2 (buildTablesS1 st)

lemma poly_buildTablesS1 : PolyTimeFun buildTablesS1 := by
  have hcU := poly_t1_1 poly_t1
  have hnU := poly_t1_1 poly_t2
  have hmU := poly_t21_1 poly_t2
  have hmat := poly_t22_1 poly_t2
  have hab := poly_comp' (poly_pair hnU (poly_pair hmU (poly_pair hcU hmat))) poly_extractCol
  have hwt := poly_comp' (poly_pair hnU hab) poly_mkWtList
  exact poly_pair hwt poly_id'

lemma poly_buildTablesS2 : PolyTimeFun buildTablesS2 := by
  have hwt := poly_t1
  have hst := poly_t2
  have hcU := poly_t1_1 (poly_t1_1 hst)
  have hallS := poly_t21_1 (poly_t1_1 hst)
  have hallL := poly_t22_1 (poly_t1_1 hst)
  have hz := poly_t2_1 hst
  have hnU := poly_t1_1 hz
  have hsL := poly_comp' (poly_pair hnU hwt) poly_mkSList
  have hlL := poly_comp' (poly_pair hnU hwt) poly_mkLList
  exact poly_pair (poly_pair (poly_cons1 true hcU)
    (poly_pair (poly_pair hsL hallS) (poly_pair hlL hallL))) hz

lemma poly_buildTablesStep : PolyTimeFun buildTablesStep :=
  poly_comp_eq poly_buildTablesS1 poly_buildTablesS2 (fun _ => rfl)

def buildTables (z : List Bool) : List Bool :=
  let st := capIter buildTablesStep t21 (capCube 64)
    (fun z => encPair (encPair [] (encPair [] [])) z) z
  encPair (listRev (t21 (t1 st))) (listRev (t22 (t1 st)))

lemma poly_buildTables : PolyTimeFun buildTables := by
  have hinit := poly_pair (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const []))) poly_id'
  have hst := poly_capIter poly_buildTablesStep poly_t21 (poly_capCube 64) hinit
  exact poly_pair (poly_listRev1 (poly_t21_1 (poly_t1_1 hst)))
    (poly_listRev1 (poly_t22_1 (poly_t1_1 hst)))

def wtNat (x : Input) (c : Fin x.m) (j : ℕ) : ℕ :=
  let a := (Finset.univ.filter fun i => x.p i c = 2).card
  let b := (Finset.univ.filter fun i => x.p i c = 1).card
  if a ≤ j then (pascalRowNat b)[j - a]?.getD 0 else 0

def sNat (x : Input) (c : Fin x.m) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc t x.n, wtNat x c j

def lNat (x : Input) (c : Fin x.m) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), wtNat x c j

lemma ab_add_le (x : Input) (c : Fin x.m) :
    (Finset.univ.filter fun i => x.p i c = 2).card +
      (Finset.univ.filter fun i => x.p i c = 1).card ≤ x.n := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin x.n => x.p i c = 2)
      (Finset.univ.filter fun i : Fin x.n => x.p i c = 1) := by
    rw [Finset.disjoint_filter]
    intro i _ h2 h1; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  calc ((Finset.univ.filter fun i : Fin x.n => x.p i c = 2) ∪
          (Finset.univ.filter fun i : Fin x.n => x.p i c = 1)).card
      ≤ (Finset.univ : Finset (Fin x.n)).card := Finset.card_le_univ _
    _ = x.n := by simp

lemma wtNat_list_sum_le (x : Input) (c : Fin x.m) :
    (List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).sum ≤ 2 ^ x.n := by
  set a := (Finset.univ.filter fun i => x.p i c = 2).card
  set b := (Finset.univ.filter fun i => x.p i c = 1).card
  have hab : a + b ≤ x.n := ab_add_le x c
  rw [List.sum_ofFn]
  have hle : (∑ j : Fin (x.n + 1), wtNat x c j.val) ≤
      ∑ k ∈ Finset.range (b + 1), b.choose k := by
    have hrew : (∑ j : Fin (x.n + 1), wtNat x c j.val) =
        ∑ j ∈ Finset.range (x.n + 1), if a ≤ j then b.choose (j - a) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      congr 1; ext j; simp [wtNat, a, b, pascalRowNat_entry]
    rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hsub : (Finset.range (x.n + 1)).filter (fun j => a ≤ j) = Finset.Ico a (x.n + 1) := by
      ext j; simp; omega
    rw [hsub]
    have hbij : ∑ j ∈ Finset.Ico a (x.n + 1), b.choose (j - a) =
        ∑ k ∈ Finset.range (x.n + 1 - a), b.choose k := by
      apply Finset.sum_nbij (fun j => j - a)
      · intro j hj; simp only [Finset.mem_coe, Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj₁ hj₂
        dsimp only at heq; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + a, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Ico]; omega
      · intro j _; rfl
    rw [hbij]
    have hzero : ∀ k ∈ Finset.range (x.n + 1 - a), k ∉ Finset.range (b + 1) → b.choose k = 0 := by
      intro k _ hnot; simp at hnot; exact Nat.choose_eq_zero_of_lt hnot
    exact le_of_eq (Finset.sum_subset (by intro k hk; simp at hk ⊢; omega) hzero).symm
  rw [Nat.sum_range_choose] at hle
  exact le_trans hle (Nat.pow_le_pow_right (by omega) (by omega))

lemma wtNat_take_sum (x : Input) (c : Fin x.m) (t : Fin (x.n + 1)) :
    ((List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).take (t.val + 1)).sum = lNat x c t.val := by
  have htake : (List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).take (t.val + 1) =
      List.ofFn (fun i : Fin (t.val + 1) => wtNat x c i.val) := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_ofFn]
  rw [htake, List.sum_ofFn, lNat, Fin.sum_univ_eq_sum_range]

lemma wtNat_drop_sum (x : Input) (c : Fin x.m) (t : Fin (x.n + 2)) :
    ((List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).drop t.val).sum = sNat x c t.val := by
  by_cases htn : t.val ≤ x.n
  · have hdrop : (List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).drop t.val =
        List.ofFn (fun d : Fin (x.n + 1 - t.val) => wtNat x c (t.val + d.val)) := by
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_ofFn]
      · intro i h1 h2
        simp only [List.getElem_drop, List.getElem_ofFn]
    rw [hdrop, List.sum_ofFn,
      Fin.sum_univ_eq_sum_range (fun d => wtNat x c (t.val + d)) (x.n + 1 - t.val), sNat]
    symm
    apply Finset.sum_nbij (fun j => j - t.val)
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at heq; omega
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_range] at hd
      refine ⟨t.val + d, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj; congr 1; omega
  · have hteq : t.val = x.n + 1 := by have := t.isLt; omega
    rw [hteq, List.drop_eq_nil_of_le (by simp only [List.length_ofFn]; omega), List.sum_nil, sNat]
    have hemp : Finset.Icc (x.n + 1) x.n = ∅ := by ext j; simp
    rw [hemp, Finset.sum_empty]

def sListOf (x : Input) (c : Fin x.m) : List Bool :=
  encList (List.ofFn fun t : Fin (x.n + 2) => Nat.bits (sNat x c t.val))

def lListOf (x : Input) (c : Fin x.m) : List Bool :=
  encList (List.ofFn fun t : Fin (x.n + 1) => Nat.bits (lNat x c t.val))

def allSOf (x : Input) : List Bool :=
  encList (List.ofFn fun c : Fin x.m => sListOf x c)

def allLOf (x : Input) : List Bool :=
  encList (List.ofFn fun c : Fin x.m => lListOf x c)

lemma sNat_le_pow (x : Input) (c : Fin x.m) (t : ℕ) : sNat x c t ≤ 2 ^ x.n := by
  have hle : sNat x c t ≤ (List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).sum := by
    rw [sNat, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum_of_subset
    intro j hj; simp at hj ⊢; omega
  exact le_trans hle (wtNat_list_sum_le x c)

lemma lNat_le_pow (x : Input) (c : Fin x.m) (t : ℕ) : lNat x c t ≤ 2 ^ x.n := by
  have hle : lNat x c t ≤ (List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val).sum := by
    rw [lNat, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
    by_cases ht : t ≤ x.n
    · apply Finset.sum_le_sum_of_subset
      intro j hj; simp at hj ⊢; omega
    · have hzero : ∀ j ∈ Finset.range (t + 1), j ∉ Finset.range (x.n + 1) → wtNat x c j = 0 := by
        intro j _ hnot; simp at hnot
        simp only [wtNat]
        split_ifs with hge
        · rw [pascalRowNat_entry]
          have hab := ab_add_le x c
          exact Nat.choose_eq_zero_of_lt (by omega)
        · rfl
      exact le_of_eq (Finset.sum_subset (by intro j hj; simp at hj ⊢; omega) hzero).symm
  exact le_trans hle (wtNat_list_sum_le x c)

lemma sListOf_len_le (x : Input) (c : Fin x.m) :
    (sListOf x c).length ≤ (x.n + 2) * (2 * (x.n + 1) + 2) := by
  unfold sListOf
  calc _ ≤ (List.ofFn fun t : Fin (x.n + 2) => Nat.bits (sNat x c t.val)).length *
        (2 * (x.n + 1) + 2) := by
        apply encList_length_le_mul
        intro l hl
        rw [List.mem_ofFn] at hl
        obtain ⟨t, rfl⟩ := hl
        apply bits_length_le_of_lt_pow
        have := sNat_le_pow x c t.val
        have hpos : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
        rw [pow_succ]; omega
    _ = (x.n + 2) * (2 * (x.n + 1) + 2) := by simp

lemma lListOf_len_le (x : Input) (c : Fin x.m) :
    (lListOf x c).length ≤ (x.n + 1) * (2 * (x.n + 1) + 2) := by
  unfold lListOf
  calc _ ≤ (List.ofFn fun t : Fin (x.n + 1) => Nat.bits (lNat x c t.val)).length *
        (2 * (x.n + 1) + 2) := by
        apply encList_length_le_mul
        intro l hl
        rw [List.mem_ofFn] at hl
        obtain ⟨t, rfl⟩ := hl
        apply bits_length_le_of_lt_pow
        have := lNat_le_pow x c t.val
        have hpos : 1 ≤ 2 ^ x.n := Nat.one_le_two_pow
        rw [pow_succ]; omega
    _ = (x.n + 1) * (2 * (x.n + 1) + 2) := by simp

lemma buildTables_eq (x : Input) :
    buildTables (encPair (List.replicate x.n true)
      (encPair (List.replicate x.m true) (matBitsOf x))) =
      encPair (allSOf x) (allLOf x) := by
  set nU := List.replicate x.n true
  set mU := List.replicate x.m true
  set z := encPair nU (encPair mU (matBitsOf x))
  have hiter : ∀ k (hk : k ≤ x.m),
      buildTablesStep^[k] (encPair (encPair [] (encPair [] [])) z) =
        encPair
          (encPair (List.replicate k true)
            (encPair
              (encList ((List.ofFn fun i : Fin k => sListOf x ⟨i.val, by omega⟩).reverse))
              (encList ((List.ofFn fun i : Fin k => lListOf x ⟨i.val, by omega⟩).reverse))))
          z := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      set c : Fin x.m := ⟨k, by omega⟩
      have hex := extractCol_eq x c
      have hwt := mkWtList_eq x.n
        (Finset.univ.filter fun i => x.p i c = 2).card
        (Finset.univ.filter fun i => x.p i c = 1).card
        (ab_add_le x c)
      let ws : List ℕ := List.ofFn fun j : Fin (x.n + 1) => wtNat x c j.val
      have hwt_map : (List.ofFn fun j : Fin (x.n + 1) =>
          Nat.bits (if (Finset.univ.filter fun i => x.p i c = 2).card ≤ j.val then
            (pascalRowNat (Finset.univ.filter fun i => x.p i c = 1).card)[j.val -
              (Finset.univ.filter fun i => x.p i c = 2).card]?.getD 0 else 0)) =
          ws.map Nat.bits := by
        simp [ws, wtNat, List.map_ofFn, Function.comp_def]
      have hsL : mkSList (encPair nU (encList (ws.map Nat.bits))) = sListOf x c := by
        rw [mkSList_eq x.n ws (by simp [ws]) (wtNat_list_sum_le x c)]
        unfold sListOf; congr 1; apply congrArg List.ofFn; funext t
        exact congrArg Nat.bits (wtNat_drop_sum x c t)
      have hlL : mkLList (encPair nU (encList (ws.map Nat.bits))) = lListOf x c := by
        rw [mkLList_eq x.n ws (by simp [ws]) (wtNat_list_sum_le x c)]
        unfold lListOf; congr 1; apply congrArg List.ofFn; funext t
        exact congrArg Nat.bits (wtNat_take_sum x c t)
      unfold buildTablesStep buildTablesS1 buildTablesS2
      simp only [t1, t2, t21, t22, decFst_encPair, decSnd_encPair, z, nU, mU]
      rw [hex, hwt, hwt_map, hsL, hlL]
      have hSrev : sListOf x c :: (List.ofFn fun i : Fin k => sListOf x ⟨i.val, by omega⟩).reverse =
          (List.ofFn fun i : Fin (k + 1) => sListOf x ⟨i.val, by omega⟩).reverse := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl
      have hLrev : lListOf x c :: (List.ofFn fun i : Fin k => lListOf x ⟨i.val, by omega⟩).reverse =
          (List.ofFn fun i : Fin (k + 1) => lListOf x ⟨i.val, by omega⟩).reverse := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]; rfl
      rw [← encList_cons, ← encList_cons, hSrev, hLrev]; rfl
  have hbd : ∀ i, i ≤ (t21 z).length →
      (buildTablesStep^[i] (encPair (encPair [] (encPair [] [])) z)).length ≤ (capCube 64 z).length := by
    intro i hi
    have him : i ≤ x.m := by simpa [z, t21, mU] using hi
    rw [hiter i him, capCube_length]
    have hSlen : (encList ((List.ofFn fun j : Fin i => sListOf x ⟨j.val, by omega⟩).reverse)).length ≤
        i * (2 * ((x.n + 2) * (2 * (x.n + 1) + 2)) + 2) := by
      calc _ ≤ ((List.ofFn fun j : Fin i => sListOf x ⟨j.val, by omega⟩).reverse).length *
            (2 * ((x.n + 2) * (2 * (x.n + 1) + 2)) + 2) := by
            apply encList_length_le_mul
            intro l hl
            rw [List.mem_reverse, List.mem_ofFn] at hl
            obtain ⟨j, rfl⟩ := hl
            exact sListOf_len_le x _
        _ = i * (2 * ((x.n + 2) * (2 * (x.n + 1) + 2)) + 2) := by simp
    have hLlen : (encList ((List.ofFn fun j : Fin i => lListOf x ⟨j.val, by omega⟩).reverse)).length ≤
        i * (2 * ((x.n + 1) * (2 * (x.n + 1) + 2)) + 2) := by
      calc _ ≤ ((List.ofFn fun j : Fin i => lListOf x ⟨j.val, by omega⟩).reverse).length *
            (2 * ((x.n + 1) * (2 * (x.n + 1) + 2)) + 2) := by
            apply encList_length_le_mul
            intro l hl
            rw [List.mem_reverse, List.mem_ofFn] at hl
            obtain ⟨j, rfl⟩ := hl
            exact lListOf_len_le x _
        _ = i * (2 * ((x.n + 1) * (2 * (x.n + 1) + 2)) + 2) := by simp
    have hzn : x.n ≤ z.length := by simp [z, nU, encPair_length]; omega
    have hzm : x.m ≤ z.length := by simp [z, mU, encPair_length]; omega
    set Z := z.length + 2
    have hS2 : (encList ((List.ofFn fun j : Fin i => sListOf x ⟨j.val, by omega⟩).reverse)).length ≤
        5 * (Z * (Z * Z)) := by
      have h1 : (x.n + 2) * (2 * (x.n + 1) + 2) ≤ Z * (2 * Z) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * ((x.n + 2) * (2 * (x.n + 1) + 2)) + 2 ≤ 5 * (Z * Z) := by
        have hZ1 : 1 ≤ Z * Z := by nlinarith
        nlinarith
      have h3 : i * (2 * ((x.n + 2) * (2 * (x.n + 1) + 2)) + 2) ≤ Z * (5 * (Z * Z)) :=
        Nat.mul_le_mul (by omega) h2
      linarith
    have hL2 : (encList ((List.ofFn fun j : Fin i => lListOf x ⟨j.val, by omega⟩).reverse)).length ≤
        5 * (Z * (Z * Z)) := by
      have h1 : (x.n + 1) * (2 * (x.n + 1) + 2) ≤ Z * (2 * Z) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : 2 * ((x.n + 1) * (2 * (x.n + 1) + 2)) + 2 ≤ 5 * (Z * Z) := by
        have hZ1 : 1 ≤ Z * Z := by nlinarith
        nlinarith
      have h3 : i * (2 * ((x.n + 1) * (2 * (x.n + 1) + 2)) + 2) ≤ Z * (5 * (Z * Z)) :=
        Nat.mul_le_mul (by omega) h2
      linarith
    have hZge1 : 1 ≤ Z := by omega
    have hZ3 : Z ≤ Z * (Z * Z) := by nlinarith
    have h1Z3 : 1 ≤ Z * (Z * Z) := by nlinarith
    have hzZ : z.length ≤ Z := by omega
    have hiZ : i ≤ Z := by omega
    simp only [encPair_length, List.length_replicate]
    change _ ≤ 64 * (Z * (Z * Z))
    linarith
  unfold buildTables
  rw [capIter_eq buildTablesStep t21 (capCube 64) _ z hbd]
  have hm_len : (t21 z).length = x.m := by simp [z, t21, mU]
  rw [hm_len, hiter x.m le_rfl]
  simp only [t1, t21, t22, decFst_encPair, decSnd_encPair, listRev_eq, List.reverse_reverse]
  rfl

-- === Part B: Candidate ranking, numNat, outer loop, and main equivalence ===

/-! ### Part B.1: `beats` predicate and `beatsFn` -/

def beatsProp (x : Input) (t : ℕ) (d c : Fin x.m) : Prop :=
  let cmp (u : ℕ) : ℤ := (sNat x d u : ℤ) * lNat x c u - (sNat x c u : ℤ) * lNat x d u
  (∃ u : Fin (x.n + 1), t ≤ u.val ∧
    (∀ v : Fin (x.n + 1), t ≤ v.val → v.val < u.val → cmp v = 0) ∧ 0 < cmp u) ∨
  ((∀ v : Fin (x.n + 1), t ≤ v.val → cmp v = 0) ∧ d < c)

instance instDecidableBeatsProp (x : Input) (t : ℕ) (d c : Fin x.m) :
    Decidable (beatsProp x t d c) := by
  unfold beatsProp
  infer_instance

def beatsAux (x : Input) (d c : Fin x.m) : ℕ → Bool
  | 0 => decide (d < c)
  | k + 1 =>
    let u := x.n - k
    let lhs := sNat x d u * lNat x c u
    let rhs := sNat x c u * lNat x d u
    if rhs < lhs then true
    else if lhs < rhs then false
    else beatsAux x d c k

lemma beatsAux_iff (x : Input) (d c : Fin x.m) (k : ℕ) (hk : k ≤ x.n + 1) :
    beatsAux x d c k = true ↔ beatsProp x (x.n + 1 - k) d c := by
  induction k with
  | zero =>
    simp only [beatsAux, Nat.sub_zero, beatsProp, decide_eq_true_eq]
    constructor
    · intro hdc
      exact Or.inr ⟨fun v hv => by have := v.isLt; omega, hdc⟩
    · rintro (⟨u, hu, _, _⟩ | ⟨_, hdc⟩)
      · have := u.isLt; omega
      · exact hdc
  | succ k ih =>
    have ht_eq : x.n + 1 - (k + 1) = x.n - k := by omega
    have hsucc : x.n + 1 - k = (x.n - k) + 1 := by omega
    rw [ht_eq]
    set t := x.n - k
    have htn : t ≤ x.n := Nat.sub_le _ _
    set lhs := sNat x d t * lNat x c t
    set rhs := sNat x c t * lNat x d t
    have hcmp_pos : 0 < (sNat x d t : ℤ) * lNat x c t - (sNat x c t : ℤ) * lNat x d t ↔ rhs < lhs := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      change 0 < (lhs : ℤ) - (rhs : ℤ) ↔ rhs < lhs
      omega
    have hcmp_zero : (sNat x d t : ℤ) * lNat x c t - (sNat x c t : ℤ) * lNat x d t = 0 ↔ lhs = rhs := by
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      change (lhs : ℤ) - (rhs : ℤ) = 0 ↔ lhs = rhs
      omega
    simp only [beatsAux]
    change (if rhs < lhs then true else if lhs < rhs then false else beatsAux x d c k) = true ↔ _
    by_cases h1 : rhs < lhs
    · rw [if_pos h1]
      simp only [true_iff]
      left
      refine ⟨⟨t, by omega⟩, le_rfl, fun v hv1 hv2 => by dsimp only at hv2; omega, hcmp_pos.mpr h1⟩
    · rw [if_neg h1]
      by_cases h2 : lhs < rhs
      · rw [if_pos h2]
        simp only [Bool.false_eq_true, false_iff]
        rintro (⟨u, htu, hzero, hpos⟩ | ⟨hzero, _⟩)
        · by_cases heq : u.val = t
          · rw [heq] at hpos
            have := hcmp_pos.mp hpos; omega
          · have hlt : t < u.val := by omega
            have hz := hzero ⟨t, by omega⟩ le_rfl hlt
            dsimp only at hz
            have := hcmp_zero.mp hz; omega
        · have hz := hzero ⟨t, by omega⟩ le_rfl
          dsimp only at hz
          have := hcmp_zero.mp hz; omega
      · rw [if_neg h2]
        have heq_lr : lhs = rhs := by omega
        have hcz : (sNat x d t : ℤ) * lNat x c t - (sNat x c t : ℤ) * lNat x d t = 0 :=
          hcmp_zero.mpr heq_lr
        rw [ih (by omega), hsucc]
        constructor
        · rintro (⟨u, htu, hzero, hpos⟩ | ⟨hzero, hdc⟩)
          · left
            refine ⟨u, by omega, ?_, hpos⟩
            intro v hv1 hv2
            by_cases hvt : v.val = t
            · simpa [hvt] using hcz
            · exact hzero v (by omega) hv2
          · right
            refine ⟨?_, hdc⟩
            intro v hv
            by_cases hvt : v.val = t
            · simpa [hvt] using hcz
            · exact hzero v (by omega)
        · rintro (⟨u, htu, hzero, hpos⟩ | ⟨hzero, hdc⟩)
          · left
            have hne : u.val ≠ t := by
              intro h; rw [h] at hpos; have := hcmp_pos.mp hpos; omega
            exact ⟨u, by omega, fun v hv1 hv2 => hzero v (by omega) hv2, hpos⟩
          · right
            exact ⟨fun v hv => hzero v (by omega), hdc⟩

-- Stage beatsStep into S1 (compute lhs, rhs) and S2 (compare & update)
def beatsS1 (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let uB := t1 lv
  let lists := t2 (t2 z)
  let sdList := t1 lists; let ldList := t21 lists
  let scList := t221 lists; let lcList := t222 lists
  let lhs := natMul (encPair (listGet (encPair sdList uB)) (listGet (encPair lcList uB)))
  let rhs := natMul (encPair (listGet (encPair scList uB)) (listGet (encPair ldList uB)))
  encPair (encPair lhs rhs) st

def beatsS2 (mid : List Bool) : List Bool :=
  let lr := t1 mid; let st := t2 mid
  let lhs := t1 lr; let rhs := t2 lr
  let lv := t1 st; let z := t2 st
  let uB := t1 lv; let res := t2 lv
  let tB := t2 (t1 z)
  let res' :=
    if (natLe (encPair tB uB)).head? == some true then
      if (natLt (encPair rhs lhs)).head? == some true then [true]
      else if (natLt (encPair lhs rhs)).head? == some true then [false]
      else res
    else res
  let uB' := natSub (encPair uB [true])
  encPair (encPair uB' res') z

def beatsStep (st : List Bool) : List Bool :=
  beatsS2 (beatsS1 st)

lemma poly_beatsS1 : PolyTimeFun beatsS1 := by
  have huB := poly_t1_1 poly_t1
  have hlists := poly_t2_1 (poly_t2_1 poly_t2)
  have hsd := poly_listGet2 (poly_t1_1 hlists) huB
  have hld := poly_listGet2 (poly_t21_1 hlists) huB
  have hsc := poly_listGet2 (poly_t221_1 hlists) huB
  have hlc := poly_listGet2 (poly_t222_1 hlists) huB
  exact poly_pair (poly_pair (poly_natMul2 hsd hlc) (poly_natMul2 hsc hld)) poly_id'

lemma poly_beatsS2 : PolyTimeFun beatsS2 := by
  have hlhs := poly_t1_1 poly_t1
  have hrhs := poly_t2_1 poly_t1
  have hst := poly_t2
  have huB := poly_t1_1 (poly_t1_1 hst)
  have hres := poly_t2_1 (poly_t1_1 hst)
  have hz := poly_t2_1 hst
  have htB := poly_t2_1 (poly_t1_1 hz)
  have hinner := poly_cond (poly_natLt2 hrhs hlhs) (poly_const [true])
    (poly_cond (poly_natLt2 hlhs hrhs) (poly_const [false]) hres)
  have hres' := poly_cond (poly_natLe2 htB huB) hinner hres
  have huB' := poly_natSub2 huB (poly_const [true])
  exact poly_pair (poly_pair huB' hres') hz

lemma poly_beatsStep : PolyTimeFun beatsStep :=
  poly_comp_eq poly_beatsS1 poly_beatsS2 (fun _ => rfl)

def beatsFn (z : List Bool) : List Bool :=
  let st := capIter beatsStep (fun z => true :: t1 (t1 z)) (capLin 16)
    (fun z => encPair (encPair (unaryToBits (t1 (t1 z))) (natLt (t1 (t2 z)))) z) z
  t2 (t1 st)

lemma poly_beatsFn : PolyTimeFun beatsFn := by
  have hnU := poly_t1_1 poly_t1
  have hdc := poly_t1_1 poly_t2
  have hinit := poly_pair (poly_pair (poly_comp' hnU poly_unaryToBits) (poly_comp' hdc poly_natLt)) poly_id'
  have hst := poly_capIter poly_beatsStep (poly_cons1 true hnU) (poly_capLin 16) hinit
  exact poly_t2_1 (poly_t1_1 hst)

lemma listGet_sListOf (x : Input) (c : Fin x.m) (u : ℕ) (hu : u < x.n + 2) :
    listGet (encPair (sListOf x c) (Nat.bits u)) = Nat.bits (sNat x c u) := by
  unfold sListOf
  rw [listGet_eq _ u (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hu]
  rfl

lemma listGet_lListOf (x : Input) (c : Fin x.m) (u : ℕ) (hu : u < x.n + 1) :
    listGet (encPair (lListOf x c) (Nat.bits u)) = Nat.bits (lNat x c u) := by
  unfold lListOf
  rw [listGet_eq _ u (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hu]
  rfl

private lemma beatsStep_iter (x : Input) (t : ℕ) (ht : t ≤ x.n) (d c : Fin x.m)
    (z : List Bool) (hz_tB : t2 (t1 z) = Nat.bits t)
    (hz_lists : t2 (t2 z) =
      encPair (sListOf x d) (encPair (lListOf x d) (encPair (sListOf x c) (lListOf x c))))
    (j : ℕ) (hj : j ≤ x.n + 1) :
    beatsStep^[j] (encPair (encPair (Nat.bits x.n) [decide (d < c)]) z) =
      encPair (encPair (Nat.bits (x.n - j)) [beatsAux x d c (min j (x.n + 1 - t))]) z := by
  induction j with
  | zero => simp [beatsAux]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hjle : j ≤ x.n := by omega
    have hu : x.n - j < x.n + 1 := by omega
    unfold beatsStep beatsS1 beatsS2
    simp only [t1_encPair, t2_encPair, t21_encPair, t221_encPair, t222_encPair]
    rw [hz_lists, hz_tB]
    simp only [t1_encPair, t2_encPair, t21_encPair, t221_encPair, t222_encPair]
    rw [listGet_sListOf x d (x.n - j) (by omega),
        listGet_lListOf x c (x.n - j) hu,
        listGet_sListOf x c (x.n - j) (by omega),
        listGet_lListOf x d (x.n - j) hu,
        natMul_eq, natMul_eq, natLe_eq, natLt_eq, natLt_eq, natSub_eq]
    simp only [natVal_bits]
    have h1val : natVal [true] = 1 := rfl
    rw [h1val, show x.n - j - 1 = x.n - (j + 1) by omega]
    refine congrArg (fun r => encPair (encPair (Nat.bits (x.n - (j + 1))) r) z) ?_
    simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
    by_cases htu : t ≤ x.n - j
    · have hmin1 : min j (x.n + 1 - t) = j := by omega
      have hmin2 : min (j + 1) (x.n + 1 - t) = j + 1 := by omega
      rw [hmin1, hmin2, if_pos htu]
      simp only [beatsAux]
      by_cases hlt1 : sNat x c (x.n - j) * lNat x d (x.n - j) < sNat x d (x.n - j) * lNat x c (x.n - j)
      · rw [if_pos hlt1, if_pos hlt1]
      · rw [if_neg hlt1, if_neg hlt1]
        by_cases hlt2 : sNat x d (x.n - j) * lNat x c (x.n - j) < sNat x c (x.n - j) * lNat x d (x.n - j)
        · rw [if_pos hlt2, if_pos hlt2]
        · rw [if_neg hlt2, if_neg hlt2]
    · have hmin1 : min j (x.n + 1 - t) = x.n + 1 - t := by omega
      have hmin2 : min (j + 1) (x.n + 1 - t) = x.n + 1 - t := by omega
      rw [hmin1, hmin2, if_neg htu]

private lemma beatsFn_eq_aux (x : Input) (t : ℕ) (ht : t ≤ x.n) (d c : Fin x.m)
    (z : List Bool)
    (hz_nU : t1 (t1 z) = List.replicate x.n true)
    (hz_tB : t2 (t1 z) = Nat.bits t)
    (hz_dc : t1 (t2 z) = encPair (Nat.bits d.val) (Nat.bits c.val))
    (hz_lists : t2 (t2 z) =
      encPair (sListOf x d) (encPair (lListOf x d) (encPair (sListOf x c) (lListOf x c))))
    (hzn : x.n ≤ z.length) :
    beatsFn z = [decide (beatsProp x t d c)] := by
  have hiter := beatsStep_iter x t ht d c z hz_tB hz_lists
  have hinit_eq : encPair (encPair (unaryToBits (t1 (t1 z))) (natLt (t1 (t2 z)))) z =
      encPair (encPair (Nat.bits x.n) [decide (d < c)]) z := by
    rw [hz_nU, hz_dc, unaryToBits_eq, List.length_replicate, natLt_eq, natVal_bits, natVal_bits]
    refine congrArg (fun b => encPair (encPair (Nat.bits x.n) [b]) z) ?_
    exact decide_eq_decide.mpr Fin.lt_def.symm
  have hbd : ∀ i, i ≤ (true :: t1 (t1 z)).length →
      (beatsStep^[i] (encPair (encPair (unaryToBits (t1 (t1 z))) (natLt (t1 (t2 z)))) z)).length ≤
        (capLin 16 z).length := by
    intro i hi
    rw [hz_nU, List.length_cons, List.length_replicate] at hi
    rw [hinit_eq, hiter i hi, capLin_length]
    have hbl : (Nat.bits (x.n - i)).length ≤ x.n := by
      apply bits_length_le_of_lt_pow
      have := @Nat.lt_two_pow_self x.n; omega
    simp only [encPair_length, List.length_singleton]
    omega
  unfold beatsFn
  rw [capIter_eq beatsStep (fun z => true :: t1 (t1 z)) (capLin 16)
    (fun z => encPair (encPair (unaryToBits (t1 (t1 z))) (natLt (t1 (t2 z)))) z) z hbd, hinit_eq]
  have hcnt : (true :: t1 (t1 z)).length = x.n + 1 := by
    rw [hz_nU, List.length_cons, List.length_replicate]
  rw [hcnt, hiter (x.n + 1) le_rfl]
  simp only [t1_encPair, t2_encPair]
  have hmin : min (x.n + 1) (x.n + 1 - t) = x.n + 1 - t := by omega
  rw [hmin]
  congr 1
  have hiff := beatsAux_iff x d c (x.n + 1 - t) (by omega)
  rw [show x.n + 1 - (x.n + 1 - t) = t by omega] at hiff
  by_cases h : beatsProp x t d c
  · rw [decide_eq_true h, hiff.mpr h]
  · rw [decide_eq_false h]
    cases hb : beatsAux x d c (x.n + 1 - t)
    · rfl
    · exfalso; exact h (hiff.mp hb)

lemma beatsFn_eq (x : Input) (t : ℕ) (ht : t ≤ x.n) (d c : Fin x.m) :
    beatsFn (encPair (encPair (List.replicate x.n true) (Nat.bits t))
      (encPair (encPair (Nat.bits d.val) (Nat.bits c.val))
        (encPair (sListOf x d) (encPair (lListOf x d) (encPair (sListOf x c) (lListOf x c)))))) =
      [decide (beatsProp x t d c)] := by
  apply beatsFn_eq_aux x t ht d c _
  · simp only [t1_encPair]
  · simp only [t1_encPair, t2_encPair]
  · simp only [t1_encPair, t2_encPair]
  · simp only [t2_encPair]
  · simp only [encPair_length, List.length_replicate]; omega

/-! ### Part B.2: `candCount` and `candMask` -/

-- candCountStep: state = encPair (encPair dB (encPair cnt (encPair remS remL))) z
-- z = encPair (encPair nU mU) (encPair (encPair tB cB) (encPair (encPair scList lcList) (encPair allS allL)))
def candCountStep (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let dB := t1 lv; let cnt := t21 lv; let remS := t221 lv; let remL := t222 lv
  let nU := t1 (t1 z)
  let tB := t1 (t21 z); let cB := t2 (t21 z)
  let scList := t1 (t221 z); let lcList := t2 (t221 z)
  let sdList := decFst remS; let ldList := decFst remL
  let b := beatsFn (encPair (encPair nU tB)
    (encPair (encPair dB cB) (encPair sdList (encPair ldList (encPair scList lcList)))))
  let cnt' := if b.head? == some true then natAdd (encPair cnt [true]) else cnt
  let dB' := natAdd (encPair dB [true])
  encPair (encPair dB' (encPair cnt' (encPair (decSnd remS) (decSnd remL)))) z

lemma poly_candCountStep : PolyTimeFun candCountStep := by
  have hdB := poly_t1_1 poly_t1
  have hcnt := poly_t21_1 poly_t1
  have hremS := poly_t221_1 poly_t1
  have hremL := poly_t222_1 poly_t1
  have hnU := poly_t1_1 (poly_t1_1 poly_t2)
  have htB := poly_t1_1 (poly_t21_1 poly_t2)
  have hcB := poly_t2_1 (poly_t21_1 poly_t2)
  have hscL := poly_t1_1 (poly_t221_1 poly_t2)
  have hlcL := poly_t2_1 (poly_t221_1 poly_t2)
  have hsdL := poly_fst1 hremS
  have hldL := poly_fst1 hremL
  have hb := poly_comp'
    (poly_pair (poly_pair hnU htB)
      (poly_pair (poly_pair hdB hcB) (poly_pair hsdL (poly_pair hldL (poly_pair hscL hlcL)))))
    poly_beatsFn
  have hcnt' := poly_cond hb (poly_natAdd2 hcnt (poly_const [true])) hcnt
  have hdB' := poly_natAdd2 hdB (poly_const [true])
  exact poly_pair (poly_pair hdB' (poly_pair hcnt' (poly_pair (poly_snd1 hremS) (poly_snd1 hremL)))) poly_t2

def candCount (z : List Bool) : List Bool :=
  let st := capIter candCountStep (fun z => t2 (t1 z)) (capLin 32)
    (fun z => encPair (encPair [] (encPair [] (encPair (t1 (t222 z)) (t2 (t222 z))))) z) z
  t21 (t1 st)

lemma poly_candCount : PolyTimeFun candCount := by
  have hallS := poly_t1_1 poly_t222
  have hallL := poly_t2_1 poly_t222
  have hinit := poly_pair (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_pair hallS hallL))) poly_id'
  have hst := poly_capIter poly_candCountStep (poly_t2_1 poly_t1) (poly_capLin 32) hinit
  exact poly_t21_1 (poly_t1_1 hst)

lemma encList_drop_len_le (xs : List (List Bool)) (k : ℕ) :
    (encList (xs.drop k)).length ≤ (encList xs).length := by
  have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  conv_rhs => rw [hsp, encList_append, List.length_append]
  omega

lemma candCount_eq (x : Input) (t : ℕ) (ht : t ≤ x.n) (c : Fin x.m) :
    candCount (encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
      (encPair (encPair (Nat.bits t) (Nat.bits c.val))
        (encPair (encPair (sListOf x c) (lListOf x c)) (encPair (allSOf x) (allLOf x))))) =
      Nat.bits (Finset.univ.filter fun d : Fin x.m => beatsProp x t d c).card := by
  set z := encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
    (encPair (encPair (Nat.bits t) (Nat.bits c.val))
      (encPair (encPair (sListOf x c) (lListOf x c)) (encPair (allSOf x) (allLOf x))))
  have hz_nU : t1 (t1 z) = List.replicate x.n true := by simp [z, t1]
  have hz_tB : t1 (t21 z) = Nat.bits t := by simp [z, t1, t21]
  have hz_cB : t2 (t21 z) = Nat.bits c.val := by simp [z, t2, t21]
  have hz_sc : t1 (t221 z) = sListOf x c := by simp [z, t1, t221]
  have hz_lc : t2 (t221 z) = lListOf x c := by simp [z, t2, t221]
  let sLs : List (List Bool) := List.ofFn fun d : Fin x.m => sListOf x d
  let lLs : List (List Bool) := List.ofFn fun d : Fin x.m => lListOf x d
  have hiter : ∀ j (hj : j ≤ x.m),
      candCountStep^[j] (encPair (encPair [] (encPair [] (encPair (allSOf x) (allLOf x)))) z) =
        encPair
          (encPair (Nat.bits j)
            (encPair (Nat.bits (((List.finRange x.m).take j).countP fun d => decide (beatsProp x t d c)))
              (encPair (encList (sLs.drop j)) (encList (lLs.drop j)))))
          z := by
    intro j
    induction j with
    | zero => intro _; simp [bits_zero_eq, allSOf, allLOf, sLs, lLs]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      set d : Fin x.m := ⟨j, by omega⟩
      have hsDrop : sLs.drop j = sListOf x d :: sLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [sLs]; omega)]
        simp [sLs, d]
      have hlDrop : lLs.drop j = lListOf x d :: lLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [lLs]; omega)]
        simp [lLs, d]
      unfold candCountStep
      simp only [t1_encPair, t2_encPair, t21_encPair, t221_encPair, t222_encPair]
      rw [hz_nU, hz_tB, hz_cB, hz_sc, hz_lc, hsDrop, hlDrop, encList_cons, encList_cons]
      simp only [decFst_encPair, decSnd_encPair]
      rw [beatsFn_eq x t ht d c]
      have htake_succ : (List.finRange x.m).take (j + 1) = (List.finRange x.m).take j ++ [d] := by
        rw [List.take_succ, List.getElem?_eq_getElem (by simp; omega)]
        simp [d]
      rw [htake_succ, List.countP_append, List.countP_cons, List.countP_nil]
      have h1val : natVal [true] = 1 := rfl
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, decide_eq_true_eq, zero_add]
      by_cases hb : beatsProp x t d c
      · simp only [if_pos hb, natAdd_eq, natVal_bits, h1val]
      · simp only [if_neg hb, add_zero, natAdd_eq, natVal_bits, h1val]
  have hinit_eq : encPair (encPair [] (encPair [] (encPair (t1 (t222 z)) (t2 (t222 z))))) z =
      encPair (encPair [] (encPair [] (encPair (allSOf x) (allLOf x)))) z := by
    simp [z, t1, t2, t222]
  have hbd : ∀ i, i ≤ (t2 (t1 z)).length →
      (candCountStep^[i] (encPair (encPair [] (encPair [] (encPair (t1 (t222 z)) (t2 (t222 z))))) z)).length ≤
        (capLin 32 z).length := by
    intro i hi
    have him : i ≤ x.m := by simpa [z, t1, t2] using hi
    rw [hinit_eq, hiter i him, capLin_length]
    have hzm : x.m ≤ z.length := by simp [z, encPair_length]; omega
    have hzS : (allSOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hzL : (allLOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hi_len : (Nat.bits i).length ≤ x.m :=
      bits_length_le_of_lt_pow (lt_of_le_of_lt him Nat.lt_two_pow_self)
    have hc_le : ((List.finRange x.m).take i).countP (fun d => decide (beatsProp x t d c)) ≤ i := by
      have := List.countP_le_length (p := fun d => decide (beatsProp x t d c)) (l := (List.finRange x.m).take i)
      simp at this; omega
    have hc_len : (Nat.bits (((List.finRange x.m).take i).countP fun d => decide (beatsProp x t d c))).length ≤ x.m :=
      bits_length_le_of_lt_pow (lt_of_le_of_lt (le_trans hc_le him) Nat.lt_two_pow_self)
    have hSdrop : (encList (sLs.drop i)).length ≤ (allSOf x).length := encList_drop_len_le sLs i
    have hLdrop : (encList (lLs.drop i)).length ≤ (allLOf x).length := encList_drop_len_le lLs i
    simp only [encPair_length]
    omega
  unfold candCount
  rw [capIter_eq candCountStep (fun z => t2 (t1 z)) (capLin 32)
    (fun z => encPair (encPair [] (encPair [] (encPair (t1 (t222 z)) (t2 (t222 z))))) z) z hbd]
  have hcnt : (t2 (t1 z)).length = x.m := by simp [z, t1, t2]
  rw [hcnt, hinit_eq, hiter x.m le_rfl]
  simp only [t1, t21, decFst_encPair, decSnd_encPair, show (List.finRange x.m).take x.m = List.finRange x.m by simp]
  congr 1
  rw [Finset.card_filter]
  have hcp : ∀ l : List (Fin x.m), (l.countP fun d => decide (beatsProp x t d c)) =
      (l.map fun d => if beatsProp x t d c then 1 else 0).sum := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      by_cases h : beatsProp x t d c <;> simp [h] <;> omega
  rw [hcp, list_map_finRange_sum]

-- candMaskStep: state = encPair (encPair cB (encPair maskRev (encPair remS remL))) z
-- z = encPair (encPair nU mU) (encPair (encPair kB tB) (encPair allS allL))
def candMaskStep (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let cB := t1 lv; let maskRev := t21 lv; let remS := t221 lv; let remL := t222 lv
  let nm := t1 z
  let kB := t1 (t21 z); let tB := t2 (t21 z)
  let allSL := t22 z
  let scList := decFst remS; let lcList := decFst remL
  let cnt := candCount (encPair nm (encPair (encPair tB cB) (encPair (encPair scList lcList) allSL)))
  let inW := natLt (encPair cnt kB)
  let maskRev' := (inW.head? == some true) :: maskRev
  let cB' := natAdd (encPair cB [true])
  encPair (encPair cB' (encPair maskRev' (encPair (decSnd remS) (decSnd remL)))) z

lemma poly_candMaskStep : PolyTimeFun candMaskStep := by
  have hcB := poly_t1_1 poly_t1
  have hmask := poly_t21_1 poly_t1
  have hremS := poly_t221_1 poly_t1
  have hremL := poly_t222_1 poly_t1
  have hnm := poly_t1_1 poly_t2
  have hkB := poly_t1_1 (poly_t21_1 poly_t2)
  have htB := poly_t2_1 (poly_t21_1 poly_t2)
  have hallSL := poly_t22_1 poly_t2
  have hscL := poly_fst1 hremS
  have hlcL := poly_fst1 hremL
  have hcnt := poly_comp'
    (poly_pair hnm (poly_pair (poly_pair htB hcB) (poly_pair (poly_pair hscL hlcL) hallSL)))
    poly_candCount
  have hinW := poly_natLt2 hcnt hkB
  have hmask' := poly_append2 (poly_headTrue1 hinW) hmask
  have hcB' := poly_natAdd2 hcB (poly_const [true])
  exact poly_eq (poly_pair (poly_pair hcB' (poly_pair hmask' (poly_pair (poly_snd1 hremS) (poly_snd1 hremL)))) poly_t2)
    (fun _ => by simp [candMaskStep])

def candMask (z : List Bool) : List Bool :=
  let st := capIter candMaskStep (fun z => t2 (t1 z)) (capLin 32)
    (fun z => encPair (encPair [] (encPair [] (encPair (t1 (t22 z)) (t2 (t22 z))))) z) z
  (t21 (t1 st)).reverse

lemma poly_candMask : PolyTimeFun candMask := by
  have hallS := poly_t1_1 poly_t22
  have hallL := poly_t2_1 poly_t22
  have hinit := poly_pair (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_pair hallS hallL))) poly_id'
  have hst := poly_capIter poly_candMaskStep (poly_t2_1 poly_t1) (poly_capLin 32) hinit
  exact poly_rev1 (poly_t21_1 (poly_t1_1 hst))

def candFinset (x : Input) (t : ℕ) : Finset (Fin x.m) :=
  Finset.univ.filter fun c => (Finset.univ.filter fun d => beatsProp x t d c).card < x.k

def maskOf (x : Input) (W : Finset (Fin x.m)) : List Bool :=
  List.ofFn fun c : Fin x.m => decide (c ∈ W)

lemma candMask_eq (x : Input) (t : ℕ) (ht : t ≤ x.n) :
    candMask (encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
      (encPair (encPair (Nat.bits x.k) (Nat.bits t)) (encPair (allSOf x) (allLOf x)))) =
      maskOf x (candFinset x t) := by
  set z := encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
    (encPair (encPair (Nat.bits x.k) (Nat.bits t)) (encPair (allSOf x) (allLOf x)))
  have hz_nm : t1 z = encPair (List.replicate x.n true) (List.replicate x.m true) := by simp [z, t1]
  have hz_kB : t1 (t21 z) = Nat.bits x.k := by simp [z, t1, t21]
  have hz_tB : t2 (t21 z) = Nat.bits t := by simp [z, t2, t21]
  have hz_all : t22 z = encPair (allSOf x) (allLOf x) := by simp [z, t22]
  let sLs : List (List Bool) := List.ofFn fun c : Fin x.m => sListOf x c
  let lLs : List (List Bool) := List.ofFn fun c : Fin x.m => lListOf x c
  have hiter : ∀ j (hj : j ≤ x.m),
      candMaskStep^[j] (encPair (encPair [] (encPair [] (encPair (allSOf x) (allLOf x)))) z) =
        encPair
          (encPair (Nat.bits j)
            (encPair ((List.ofFn fun i : Fin j => decide (⟨i.val, by omega⟩ ∈ candFinset x t)).reverse)
              (encPair (encList (sLs.drop j)) (encList (lLs.drop j)))))
          z := by
    intro j
    induction j with
    | zero => intro _; simp [bits_zero_eq, allSOf, allLOf, sLs, lLs]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      set c : Fin x.m := ⟨j, by omega⟩
      have hsDrop : sLs.drop j = sListOf x c :: sLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [sLs]; omega)]
        simp [sLs, c]
      have hlDrop : lLs.drop j = lListOf x c :: lLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [lLs]; omega)]
        simp [lLs, c]
      unfold candMaskStep
      simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair, t221_encPair, t222_encPair]
      rw [hz_nm, hz_kB, hz_tB, hz_all, hsDrop, hlDrop, encList_cons, encList_cons]
      simp only [decFst_encPair, decSnd_encPair]
      rw [candCount_eq x t ht c, natLt_eq, natVal_bits, natVal_bits, natAdd_eq, natVal_bits]
      have h1val : natVal [true] = 1 := rfl
      rw [h1val]
      have hrev : (([decide ((Finset.univ.filter fun d => beatsProp x t d c).card < x.k)].head? == some true) ::
          (List.ofFn fun i : Fin j => decide (⟨i.val, by omega⟩ ∈ candFinset x t)).reverse) =
          (List.ofFn fun i : Fin (j + 1) => decide (⟨i.val, by omega⟩ ∈ candFinset x t)).reverse := by
        rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
        have hbeq : ∀ b : Bool, (some b == some true) = b := fun b => by cases b <;> rfl
        simp [candFinset, c, hbeq]
      rw [hrev]
  have hinit_eq : encPair (encPair [] (encPair [] (encPair (t1 (t22 z)) (t2 (t22 z))))) z =
      encPair (encPair [] (encPair [] (encPair (allSOf x) (allLOf x)))) z := by
    simp [z, t1, t2, t22]
  have hbd : ∀ i, i ≤ (t2 (t1 z)).length →
      (candMaskStep^[i] (encPair (encPair [] (encPair [] (encPair (t1 (t22 z)) (t2 (t22 z))))) z)).length ≤
        (capLin 32 z).length := by
    intro i hi
    have him : i ≤ x.m := by simpa [z, t1, t2] using hi
    rw [hinit_eq, hiter i him, capLin_length]
    have hzm : x.m ≤ z.length := by simp [z, encPair_length]; omega
    have hzS : (allSOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hzL : (allLOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hi_len : (Nat.bits i).length ≤ x.m :=
      bits_length_le_of_lt_pow (lt_of_le_of_lt him Nat.lt_two_pow_self)
    have hSdrop : (encList (sLs.drop i)).length ≤ (allSOf x).length := encList_drop_len_le sLs i
    have hLdrop : (encList (lLs.drop i)).length ≤ (allLOf x).length := encList_drop_len_le lLs i
    simp only [encPair_length, List.length_reverse, List.length_ofFn]
    omega
  unfold candMask
  rw [capIter_eq candMaskStep (fun z => t2 (t1 z)) (capLin 32)
    (fun z => encPair (encPair [] (encPair [] (encPair (t1 (t22 z)) (t2 (t22 z))))) z) z hbd]
  have hcnt : (t2 (t1 z)).length = x.m := by simp [z, t1, t2]
  rw [hcnt, hinit_eq, hiter x.m le_rfl]
  simp only [t1, t21, decFst_encPair, decSnd_encPair, List.reverse_reverse, maskOf]

/-! ### Part B.3: `termAtS` and `numNatFn` -/

lemma encList_length_ge_mul (xs : List (List Bool)) (B : ℕ)
    (h : ∀ x ∈ xs, B ≤ x.length) :
    xs.length * (2 * B + 2) ≤ (encList xs).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [encList_cons, encPair_length, List.length_cons, Nat.succ_mul]
    linarith

lemma allSOf_length_ge (x : Input) : x.n * x.m ≤ (allSOf x).length := by
  have hs_ge : ∀ c : Fin x.m, 2 * x.n ≤ (sListOf x c).length := by
    intro c
    have h1 := encList_length_ge_mul
      (List.ofFn fun t : Fin (x.n + 2) => Nat.bits (sNat x c t.val)) 0 (fun _ _ => Nat.zero_le _)
    simp only [List.length_ofFn, mul_zero, zero_add] at h1
    unfold sListOf; omega
  have h2 := encList_length_ge_mul
    (List.ofFn fun c : Fin x.m => sListOf x c) (2 * x.n) (fun l hl => by
      rw [List.mem_ofFn] at hl; obtain ⟨c, rfl⟩ := hl; exact hs_ge c)
  simp only [List.length_ofFn] at h2
  unfold allSOf
  nlinarith

-- Stage termAtSStep into S1 (fetch entries) and S2 (multiply & advance)
-- state = encPair (encPair remMask (encPair remS (encPair remL (encPair prodS0 (encPair prodS1 prodL))))) z
-- z = encPair (encPair mU sB) (encPair mask (encPair allS allL))
def termAtSS1 (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let remS := t21 lv; let remL := t221 lv
  let sB := t2 (t1 z)
  let s1B := natAdd (encPair sB [true])
  let scList := decFst remS; let lcList := decFst remL
  let vS0 := listGet (encPair scList sB)
  let vS1 := listGet (encPair scList s1B)
  let vL := listGet (encPair lcList sB)
  encPair (encPair vS0 (encPair vS1 vL)) st

def termAtSS2 (mid : List Bool) : List Bool :=
  let vs := t1 mid; let st := t2 mid
  let vS0 := t1 vs; let vS1 := t21 vs; let vL := t22 vs
  let lv := t1 st; let z := t2 st
  let remMask := t1 lv; let remS := t21 lv; let remL := t221 lv
  let prods := t222 lv
  let prodS0 := t1 prods; let prodS1 := t21 prods; let prodL := t22 prods
  let prodS0' := if remMask.head? == some true then natMul (encPair prodS0 vS0) else prodS0
  let prodS1' := if remMask.head? == some true then natMul (encPair prodS1 vS1) else prodS1
  let prodL' := if remMask.head? == some true then prodL else natMul (encPair prodL vL)
  encPair
    (encPair remMask.tail
      (encPair (decSnd remS)
        (encPair (decSnd remL) (encPair prodS0' (encPair prodS1' prodL')))))
    z

def termAtSStep (st : List Bool) : List Bool :=
  termAtSS2 (termAtSS1 st)

lemma poly_termAtSS1 : PolyTimeFun termAtSS1 := by
  have hremS := poly_t21_1 poly_t1
  have hremL := poly_t221_1 poly_t1
  have hsB := poly_t2_1 (poly_t1_1 poly_t2)
  have hs1B := poly_natAdd2 hsB (poly_const [true])
  have hscL := poly_fst1 hremS
  have hlcL := poly_fst1 hremL
  have hvS0 := poly_listGet2 hscL hsB
  have hvS1 := poly_listGet2 hscL hs1B
  have hvL := poly_listGet2 hlcL hsB
  exact poly_pair (poly_pair hvS0 (poly_pair hvS1 hvL)) poly_id'

lemma poly_termAtSS2 : PolyTimeFun termAtSS2 := by
  have hvS0 := poly_t1_1 poly_t1
  have hvS1 := poly_t21_1 poly_t1
  have hvL := poly_t22_1 poly_t1
  have hst := poly_t2
  have hlv := poly_t1_1 hst
  have hz := poly_t2_1 hst
  have hremM := poly_t1_1 hlv
  have hremS := poly_t21_1 hlv
  have hremL := poly_t221_1 hlv
  have hprods := poly_t222_1 hlv
  have hpS0 := poly_t1_1 hprods
  have hpS1 := poly_t21_1 hprods
  have hpL := poly_t22_1 hprods
  have hpS0' := poly_cond hremM (poly_natMul2 hpS0 hvS0) hpS0
  have hpS1' := poly_cond hremM (poly_natMul2 hpS1 hvS1) hpS1
  have hpL' := poly_cond hremM hpL (poly_natMul2 hpL hvL)
  exact poly_pair
    (poly_pair (poly_tail1 hremM)
      (poly_pair (poly_snd1 hremS)
        (poly_pair (poly_snd1 hremL) (poly_pair hpS0' (poly_pair hpS1' hpL')))))
    hz

lemma poly_termAtSStep : PolyTimeFun termAtSStep :=
  poly_comp_eq poly_termAtSS1 poly_termAtSS2 (fun _ => rfl)

def termAtS (z : List Bool) : List Bool :=
  let st := capIter termAtSStep (fun z => t1 (t1 z)) (capLin 64)
    (fun z => encPair
      (encPair (t21 z)
        (encPair (t1 (t22 z))
          (encPair (t2 (t22 z)) (encPair [true] (encPair [true] [true])))))
      z) z
  let prods := t222 (t1 st)
  natMul (encPair (natSub (encPair (t1 prods) (t21 prods))) (t22 prods))

lemma poly_termAtS : PolyTimeFun termAtS := by
  have hinit := poly_pair
    (poly_pair poly_t21 (poly_pair (poly_t1_1 poly_t22) (poly_pair (poly_t2_1 poly_t22)
      (poly_pair (poly_const [true]) (poly_pair (poly_const [true]) (poly_const [true]))))))
    poly_id'
  have hst := poly_capIter poly_termAtSStep (poly_t1_1 poly_t1) (poly_capLin 64) hinit
  have hprods := poly_t222_1 (poly_t1_1 hst)
  exact poly_natMul2 (poly_natSub2 (poly_t1_1 hprods) (poly_t21_1 hprods)) (poly_t22_1 hprods)

lemma termAtS_eq (x : Input) (W : Finset (Fin x.m)) (s : ℕ) (hs : s ≤ x.n) :
    termAtS (encPair (encPair (List.replicate x.m true) (Nat.bits s))
      (encPair (maskOf x W) (encPair (allSOf x) (allLOf x)))) =
      Nat.bits (((∏ c ∈ W, sNat x c s) - ∏ c ∈ W, sNat x c (s + 1)) * ∏ c ∈ Wᶜ, lNat x c s) := by
  set z := encPair (encPair (List.replicate x.m true) (Nat.bits s))
    (encPair (maskOf x W) (encPair (allSOf x) (allLOf x)))
  have hz_sB : t2 (t1 z) = Nat.bits s := by simp [z, t1, t2]
  let sLs : List (List Bool) := List.ofFn fun c : Fin x.m => sListOf x c
  let lLs : List (List Bool) := List.ofFn fun c : Fin x.m => lListOf x c
  let pS0 (j : ℕ) : ℕ :=
    ∏ c ∈ Finset.univ.filter (fun c : Fin x.m => c.val < j ∧ c ∈ W), sNat x c s
  let pS1 (j : ℕ) : ℕ :=
    ∏ c ∈ Finset.univ.filter (fun c : Fin x.m => c.val < j ∧ c ∈ W), sNat x c (s + 1)
  let pL (j : ℕ) : ℕ :=
    ∏ c ∈ Finset.univ.filter (fun c : Fin x.m => c.val < j ∧ c ∉ W), lNat x c s
  have hiter : ∀ j (hj : j ≤ x.m),
      termAtSStep^[j]
        (encPair (encPair (maskOf x W) (encPair (allSOf x) (encPair (allLOf x)
          (encPair [true] (encPair [true] [true]))))) z) =
        encPair
          (encPair ((maskOf x W).drop j)
            (encPair (encList (sLs.drop j))
              (encPair (encList (lLs.drop j))
                (encPair (Nat.bits (pS0 j)) (encPair (Nat.bits (pS1 j)) (Nat.bits (pL j)))))))
          z := by
    intro j
    induction j with
    | zero => intro _; simp [pS0, pS1, pL, bits_one_eq, allSOf, allLOf, sLs, lLs]
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      set c : Fin x.m := ⟨j, by omega⟩
      have hmDrop : (maskOf x W).drop j = decide (c ∈ W) :: (maskOf x W).drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [maskOf]; omega)]
        simp [maskOf, c]
      have hsDrop : sLs.drop j = sListOf x c :: sLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [sLs]; omega)]
        simp [sLs, c]
      have hlDrop : lLs.drop j = lListOf x c :: lLs.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [lLs]; omega)]
        simp [lLs, c]
      have h1val : natVal [true] = 1 := rfl
      have hadd1 : natAdd (encPair (Nat.bits s) [true]) = Nat.bits (s + 1) := by
        rw [natAdd_eq, natVal_bits, h1val]
      unfold termAtSStep termAtSS1 termAtSS2
      simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair, t221_encPair, t222_encPair]
      rw [hz_sB, hmDrop, hsDrop, hlDrop, encList_cons, encList_cons, hadd1]
      simp only [decFst_encPair, decSnd_encPair, List.tail_cons, List.head?_cons]
      rw [listGet_sListOf x c s (by omega),
          listGet_sListOf x c (s + 1) (by omega),
          listGet_lListOf x c s (by omega)]
      have hfilt_in : Finset.univ.filter (fun d : Fin x.m => d.val < j + 1 ∧ d ∈ W) =
          if c ∈ W then insert c (Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∈ W))
          else Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∈ W) := by
        split_ifs with hcW
        · ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hd1, hd2⟩
            by_cases hdj : d.val = j
            · left; exact Fin.ext hdj
            · right; exact ⟨by omega, hd2⟩
          · rintro (rfl | ⟨hd1, hd2⟩)
            · exact ⟨by simp [c], hcW⟩
            · exact ⟨by omega, hd2⟩
        · ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hd1, hd2⟩
            have hne : d.val ≠ j := by intro h; exact hcW (by rwa [show c = d from Fin.ext h.symm])
            exact ⟨by omega, hd2⟩
          · intro ⟨hd1, hd2⟩; exact ⟨by omega, hd2⟩
      have hfilt_out : Finset.univ.filter (fun d : Fin x.m => d.val < j + 1 ∧ d ∉ W) =
          if c ∈ W then Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∉ W)
          else insert c (Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∉ W)) := by
        split_ifs with hcW
        · ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hd1, hd2⟩
            have hne : d.val ≠ j := by intro h; exact hd2 (by rwa [show d = c from Fin.ext h])
            exact ⟨by omega, hd2⟩
          · intro ⟨hd1, hd2⟩; exact ⟨by omega, hd2⟩
        · ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ⟨hd1, hd2⟩
            by_cases hdj : d.val = j
            · left; exact Fin.ext hdj
            · right; exact ⟨by omega, hd2⟩
          · rintro (rfl | ⟨hd1, hd2⟩)
            · exact ⟨by simp [c], hcW⟩
            · exact ⟨by omega, hd2⟩
      have hnotmem1 : c ∉ Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∈ W) := by simp [c]
      have hnotmem2 : c ∉ Finset.univ.filter (fun d : Fin x.m => d.val < j ∧ d ∉ W) := by simp [c]
      refine congrArg (fun p => encPair (encPair ((maskOf x W).drop (j + 1))
        (encPair (encList (sLs.drop (j + 1))) (encPair (encList (lLs.drop (j + 1))) p))) z) ?_
      by_cases hcW : c ∈ W
      · simp only [decide_eq_true hcW, beq_self_eq_true, ↓reduceIte, natMul_eq, natVal_bits]
        have hp0 : pS0 (j + 1) = pS0 j * sNat x c s := by
          simp only [pS0, hfilt_in, if_pos hcW, Finset.prod_insert hnotmem1, mul_comm]
        have hp1 : pS1 (j + 1) = pS1 j * sNat x c (s + 1) := by
          simp only [pS1, hfilt_in, if_pos hcW, Finset.prod_insert hnotmem1, mul_comm]
        have hpL' : pL (j + 1) = pL j := by
          simp only [pL, hfilt_out, if_pos hcW]
        rw [hp0, hp1, hpL']
      · simp only [decide_eq_false hcW, beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte, natMul_eq, natVal_bits]
        have hp0 : pS0 (j + 1) = pS0 j := by
          simp only [pS0, hfilt_in, if_neg hcW]
        have hp1 : pS1 (j + 1) = pS1 j := by
          simp only [pS1, hfilt_in, if_neg hcW]
        have hpL' : pL (j + 1) = pL j * lNat x c s := by
          simp only [pL, hfilt_out, if_neg hcW, Finset.prod_insert hnotmem2, mul_comm]
        rw [hp0, hp1, hpL']
  have hprod_le : ∀ (A : Finset (Fin x.m)) (f : Fin x.m → ℕ),
      (∀ c, f c ≤ 2 ^ x.n) → ∏ c ∈ A, f c ≤ 2 ^ (x.n * x.m) := by
    intro A f hf
    calc ∏ c ∈ A, f c ≤ ∏ _c ∈ A, 2 ^ x.n := Finset.prod_le_prod' (fun c _ => hf c)
      _ = (2 ^ x.n) ^ A.card := by simp
      _ = 2 ^ (x.n * A.card) := by rw [← pow_mul]
      _ ≤ 2 ^ (x.n * x.m) := Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul_left x.n (le_trans (Finset.card_le_univ A) (by simp)))
  have hinit_eq : encPair (encPair (t21 z) (encPair (t1 (t22 z)) (encPair (t2 (t22 z))
        (encPair [true] (encPair [true] [true]))))) z =
      encPair (encPair (maskOf x W) (encPair (allSOf x) (encPair (allLOf x)
        (encPair [true] (encPair [true] [true]))))) z := by
    simp [z, t1, t2, t21, t22]
  have hbd : ∀ i, i ≤ (t1 (t1 z)).length →
      (termAtSStep^[i]
        (encPair (encPair (t21 z) (encPair (t1 (t22 z)) (encPair (t2 (t22 z))
          (encPair [true] (encPair [true] [true]))))) z)).length ≤ (capLin 64 z).length := by
    intro i hi
    have him : i ≤ x.m := by simpa [z, t1] using hi
    rw [hinit_eq, hiter i him, capLin_length]
    have hnm_le : x.n * x.m ≤ z.length := by
      have h1 := allSOf_length_ge x
      have h2 : (allSOf x).length ≤ z.length := by simp [z, encPair_length]; omega
      omega
    have hpos : 1 ≤ 2 ^ (x.n * x.m) := Nat.one_le_two_pow
    have hp0 : (Nat.bits (pS0 i)).length ≤ x.n * x.m + 1 := by
      apply bits_length_le_of_lt_pow
      have := hprod_le (Finset.univ.filter (fun c : Fin x.m => c.val < i ∧ c ∈ W))
        (fun c => sNat x c s) (fun c => sNat_le_pow x c s)
      change pS0 i ≤ 2 ^ (x.n * x.m) at this
      rw [pow_succ]; omega
    have hp1 : (Nat.bits (pS1 i)).length ≤ x.n * x.m + 1 := by
      apply bits_length_le_of_lt_pow
      have := hprod_le (Finset.univ.filter (fun c : Fin x.m => c.val < i ∧ c ∈ W))
        (fun c => sNat x c (s + 1)) (fun c => sNat_le_pow x c (s + 1))
      change pS1 i ≤ 2 ^ (x.n * x.m) at this
      rw [pow_succ]; omega
    have hpL' : (Nat.bits (pL i)).length ≤ x.n * x.m + 1 := by
      apply bits_length_le_of_lt_pow
      have := hprod_le (Finset.univ.filter (fun c : Fin x.m => c.val < i ∧ c ∉ W))
        (fun c => lNat x c s) (fun c => lNat_le_pow x c s)
      change pL i ≤ 2 ^ (x.n * x.m) at this
      rw [pow_succ]; omega
    have hzM : (maskOf x W).length ≤ z.length := by simp [z, encPair_length]; omega
    have hzS : (allSOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hzL : (allLOf x).length ≤ z.length := by simp [z, encPair_length]; omega
    have hSdrop : (encList (sLs.drop i)).length ≤ (allSOf x).length := encList_drop_len_le sLs i
    have hLdrop : (encList (lLs.drop i)).length ≤ (allLOf x).length := encList_drop_len_le lLs i
    simp only [encPair_length, List.length_drop]
    omega
  unfold termAtS
  rw [capIter_eq termAtSStep (fun z => t1 (t1 z)) (capLin 64)
    (fun z => encPair (encPair (t21 z) (encPair (t1 (t22 z)) (encPair (t2 (t22 z))
      (encPair [true] (encPair [true] [true]))))) z) z hbd]
  have hcnt : (t1 (t1 z)).length = x.m := by simp [z, t1]
  rw [hcnt, hinit_eq, hiter x.m le_rfl]
  simp only [t1, t21, t22, t222, decFst_encPair, decSnd_encPair, natSub_eq, natMul_eq, natVal_bits]
  have hW : Finset.univ.filter (fun c : Fin x.m => c.val < x.m ∧ c ∈ W) = W := by
    ext c; simp [c.isLt]
  have hWc : Finset.univ.filter (fun c : Fin x.m => c.val < x.m ∧ c ∉ W) = Wᶜ := by
    ext c; simp [c.isLt]
  simp only [pS0, pS1, pL, hW, hWc]

def numNat (x : Input) (W : Finset (Fin x.m)) : ℕ :=
  if W = ∅ then ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
  else ∑ t ∈ Finset.range (x.n + 1),
    ((∏ c ∈ W, sNat x c t) - ∏ c ∈ W, sNat x c (t + 1)) * ∏ c ∈ Wᶜ, lNat x c t

-- numNatStep: state = encPair (encPair sB acc) z
-- z = encPair (encPair nU mU) (encPair (encPair denB mask) (encPair allS allL))
def numNatStep (st : List Bool) : List Bool :=
  let lv := t1 st; let z := t2 st
  let sB := t1 lv; let acc := t2 lv
  let mU := t2 (t1 z)
  let mask := t2 (t21 z)
  let allSL := t22 z
  let term := termAtS (encPair (encPair mU sB) (encPair mask allSL))
  let acc' := natAdd (encPair acc term)
  let sB' := natAdd (encPair sB [true])
  encPair (encPair sB' acc') z

lemma poly_numNatStep : PolyTimeFun numNatStep := by
  have hsB := poly_t1_1 poly_t1
  have hacc := poly_t2_1 poly_t1
  have hmU := poly_t2_1 (poly_t1_1 poly_t2)
  have hmask := poly_t2_1 (poly_t21_1 poly_t2)
  have hallSL := poly_t22_1 poly_t2
  have hterm := poly_comp' (poly_pair (poly_pair hmU hsB) (poly_pair hmask hallSL)) poly_termAtS
  have hacc' := poly_natAdd2 hacc hterm
  have hsB' := poly_natAdd2 hsB (poly_const [true])
  exact poly_pair (poly_pair hsB' hacc') poly_t2

def numNatFn (z : List Bool) : List Bool :=
  let denB := t1 (t21 z); let mask := t2 (t21 z)
  if (natNorm mask).isEmpty then denB
  else
    let st := capIter numNatStep (fun z => true :: t1 (t1 z)) (capLin 32)
      (fun z => encPair (encPair [] []) z) z
    t2 (t1 st)

lemma poly_numNatFn : PolyTimeFun numNatFn := by
  have hden := poly_t1_1 poly_t21
  have hmask := poly_t2_1 poly_t21
  have hnU := poly_t1_1 poly_t1
  have hst := poly_capIter poly_numNatStep (poly_cons1 true hnU) (poly_capLin 32)
    (poly_pair (poly_pair (poly_const []) (poly_const [])) poly_id')
  exact poly_eq (poly_cond (poly_isEmpty1 (poly_natNorm1 hmask)) hden (poly_t2_1 (poly_t1_1 hst)))
    (fun z => by simp [numNatFn])

lemma natVal_eq_zero_iff (l : List Bool) : natVal l = 0 ↔ ∀ b ∈ l, b = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [natVal, ih]

lemma maskOf_norm_isEmpty (x : Input) (W : Finset (Fin x.m)) :
    (natNorm (maskOf x W)).isEmpty = true ↔ W = ∅ := by
  rw [natNorm_eq_bits]
  have hnil : (Nat.bits (natVal (maskOf x W))).isEmpty = true ↔ natVal (maskOf x W) = 0 := by
    cases h : Nat.bits (natVal (maskOf x W)) with
    | nil =>
      have := natVal_bits (natVal (maskOf x W))
      rw [h, natVal_nil] at this
      simp [this]
    | cons b bs =>
      have hne : natVal (maskOf x W) ≠ 0 := by
        intro hz; rw [hz, bits_zero_eq] at h; cases h
      simp [hne]
  rw [hnil, natVal_eq_zero_iff]
  constructor
  · intro h
    ext c
    simp only [Finset.notMem_empty, iff_false]
    intro hcW
    have hmem : decide (c ∈ W) ∈ maskOf x W := by
      unfold maskOf; rw [List.mem_ofFn]; exact ⟨c, rfl⟩
    have := h _ hmem
    simp [hcW] at this
  · intro hW b hb
    subst hW
    unfold maskOf at hb; rw [List.mem_ofFn] at hb
    obtain ⟨c, rfl⟩ := hb; simp

lemma numNatFn_eq (x : Input) (W : Finset (Fin x.m)) :
    numNatFn (encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
      (encPair
        (encPair (Nat.bits (∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card))
          (maskOf x W))
        (encPair (allSOf x) (allLOf x)))) =
      Nat.bits (numNat x W) := by
  set den := ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
  set z := encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
    (encPair (encPair (Nat.bits den) (maskOf x W)) (encPair (allSOf x) (allLOf x)))
  have hz_mU : t2 (t1 z) = List.replicate x.m true := by simp [z, t1, t2]
  have hz_mask : t2 (t21 z) = maskOf x W := by simp [z, t2, t21]
  have hz_den : t1 (t21 z) = Nat.bits den := by simp [z, t1, t21]
  have hz_all : t22 z = encPair (allSOf x) (allLOf x) := by simp [z, t22]
  by_cases hW : W = ∅
  · unfold numNatFn numNat
    dsimp only
    rw [hz_den, hz_mask, (maskOf_norm_isEmpty x W).mpr hW, if_pos rfl, if_pos hW]
  · have hne : (natNorm (maskOf x W)).isEmpty = false := by
      cases h : (natNorm (maskOf x W)).isEmpty
      · rfl
      · exfalso; exact hW ((maskOf_norm_isEmpty x W).mp h)
    let termVal (s : ℕ) : ℕ :=
      ((∏ c ∈ W, sNat x c s) - ∏ c ∈ W, sNat x c (s + 1)) * ∏ c ∈ Wᶜ, lNat x c s
    have hiter : ∀ k (hk : k ≤ x.n + 1),
        numNatStep^[k] (encPair (encPair [] []) z) =
          encPair (encPair (Nat.bits k) (Nat.bits (∑ s ∈ Finset.range k, termVal s))) z := by
      intro k
      induction k with
      | zero => intro _; simp [bits_zero_eq]
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega)]
        unfold numNatStep
        simp only [t1_encPair, t2_encPair, t21_encPair, t22_encPair]
        rw [hz_mU, hz_mask, hz_all, termAtS_eq x W k (by omega),
          natAdd_eq, natAdd_eq, natVal_bits, natVal_bits, natVal_bits]
        have h1val : natVal [true] = 1 := rfl
        rw [h1val, Finset.sum_range_succ]
    have hterm_le : ∀ s, termVal s ≤ 2 ^ (2 * (x.n * x.m)) := by
      intro s
      have h1 : (∏ c ∈ W, sNat x c s) - ∏ c ∈ W, sNat x c (s + 1) ≤ 2 ^ (x.n * x.m) := by
        have hp : ∏ c ∈ W, sNat x c s ≤ 2 ^ (x.n * x.m) := by
          calc ∏ c ∈ W, sNat x c s ≤ ∏ _c ∈ W, 2 ^ x.n := Finset.prod_le_prod' (fun c _ => sNat_le_pow x c s)
            _ = 2 ^ (x.n * W.card) := by simp [pow_mul]
            _ ≤ 2 ^ (x.n * x.m) := Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left x.n (le_trans (Finset.card_le_univ W) (by simp)))
        omega
      have h2 : ∏ c ∈ Wᶜ, lNat x c s ≤ 2 ^ (x.n * x.m) := by
        calc ∏ c ∈ Wᶜ, lNat x c s ≤ ∏ _c ∈ Wᶜ, 2 ^ x.n := Finset.prod_le_prod' (fun c _ => lNat_le_pow x c s)
          _ = 2 ^ (x.n * Wᶜ.card) := by simp [pow_mul]
          _ ≤ 2 ^ (x.n * x.m) := Nat.pow_le_pow_right (by omega)
              (Nat.mul_le_mul_left x.n (le_trans (Finset.card_le_univ Wᶜ) (by simp)))
      calc termVal s ≤ 2 ^ (x.n * x.m) * 2 ^ (x.n * x.m) := Nat.mul_le_mul h1 h2
        _ = 2 ^ (2 * (x.n * x.m)) := by rw [← pow_add, two_mul]
    have hbd : ∀ i, i ≤ (true :: t1 (t1 z)).length →
        (numNatStep^[i] (encPair (encPair [] []) z)).length ≤ (capLin 32 z).length := by
      intro i hi
      have hile : i ≤ x.n + 1 := by simpa [z, t1] using hi
      rw [hiter i hile, capLin_length]
      have hzn : x.n ≤ z.length := by simp [z, encPair_length]; omega
      have hnm : x.n * x.m ≤ z.length := by
        have h1 := allSOf_length_ge x
        have h2 : (allSOf x).length ≤ z.length := by simp [z, encPair_length]; omega
        omega
      have hi_len : (Nat.bits i).length ≤ x.n + 1 :=
        bits_length_le_of_lt_pow (lt_of_le_of_lt hile Nat.lt_two_pow_self)
      have hsum_len : (Nat.bits (∑ s ∈ Finset.range i, termVal s)).length ≤ 2 * (x.n * x.m) + x.n + 2 := by
        apply bits_length_le_of_lt_pow
        have hsum_le : ∑ s ∈ Finset.range i, termVal s ≤ i * 2 ^ (2 * (x.n * x.m)) := by
          calc ∑ s ∈ Finset.range i, termVal s
              ≤ ∑ _s ∈ Finset.range i, 2 ^ (2 * (x.n * x.m)) := Finset.sum_le_sum (fun s _ => hterm_le s)
            _ = i * 2 ^ (2 * (x.n * x.m)) := by simp
        have hi_lt : i < 2 ^ (x.n + 2) := lt_of_le_of_lt hile (lt_trans Nat.lt_two_pow_self
          (Nat.pow_lt_pow_right (by omega) (by omega)))
        calc ∑ s ∈ Finset.range i, termVal s
            ≤ i * 2 ^ (2 * (x.n * x.m)) := hsum_le
          _ < 2 ^ (x.n + 2) * 2 ^ (2 * (x.n * x.m)) := Nat.mul_lt_mul_of_pos_right hi_lt (by positivity)
          _ = 2 ^ (2 * (x.n * x.m) + x.n + 2) := by rw [← pow_add]; congr 1; omega
      simp only [encPair_length]
      omega
    unfold numNatFn numNat
    dsimp only
    rw [hz_mask, hne, if_neg Bool.false_ne_true, if_neg hW]
    rw [capIter_eq numNatStep (fun z => true :: t1 (t1 z)) (capLin 32)
      (fun z => encPair (encPair [] []) z) z hbd]
    have hcnt : (true :: t1 (t1 z)).length = x.n + 1 := by simp [z, t1]
    rw [hcnt, hiter (x.n + 1) le_rfl]
    simp [t1, t2, termVal]

/-! ### Part B.4: Outer loop `solve` and equivalence with `H2` -/

-- ctx = encPair (encPair nU mU) (encPair (encPair kB denB) (encPair (encPair rB qB) (encPair allS allL)))
def solveStepS1 (st : List Bool) : List Bool :=
  let lv := t1 st; let ctx := t2 st
  let tB := t1 lv
  let nm := t1 ctx
  let kB := t1 (t21 ctx); let denB := t2 (t21 ctx)
  let allSL := t222 ctx
  let mask := candMask (encPair nm (encPair (encPair kB tB) allSL))
  let numB := numNatFn (encPair nm (encPair (encPair denB mask) allSL))
  encPair numB st

def solveStepS2 (mid : List Bool) : List Bool :=
  let numB := t1 mid; let st := t2 mid
  let lv := t1 st; let ctx := t2 st
  let tB := t1 lv; let found := t2 lv
  let denB := t2 (t21 ctx)
  let rB := t1 (t221 ctx); let qB := t2 (t221 ctx)
  let ok := if qB.isEmpty then [true] else natLe (encPair (natMul (encPair rB denB)) (natMul (encPair qB numB)))
  let found' := [found.head? == some true || ok.head? == some true]
  let tB' := natAdd (encPair tB [true])
  encPair (encPair tB' found') ctx

def solveStep (st : List Bool) : List Bool :=
  solveStepS2 (solveStepS1 st)

lemma poly_solveStepS1 : PolyTimeFun solveStepS1 := by
  have htB := poly_t1_1 poly_t1
  have hnm := poly_t1_1 poly_t2
  have hkB := poly_t1_1 (poly_t21_1 poly_t2)
  have hdenB := poly_t2_1 (poly_t21_1 poly_t2)
  have hallSL := poly_t222_1 poly_t2
  have hmask := poly_comp' (poly_pair hnm (poly_pair (poly_pair hkB htB) hallSL)) poly_candMask
  have hnumB := poly_comp' (poly_pair hnm (poly_pair (poly_pair hdenB hmask) hallSL)) poly_numNatFn
  exact poly_pair hnumB poly_id'

lemma poly_solveStepS2 : PolyTimeFun solveStepS2 := by
  have hnumB := poly_t1
  have hst := poly_t2
  have htB := poly_t1_1 (poly_t1_1 hst)
  have hfound := poly_t2_1 (poly_t1_1 hst)
  have hctx := poly_t2_1 hst
  have hdenB := poly_t2_1 (poly_t21_1 hctx)
  have hrB := poly_t1_1 (poly_t221_1 hctx)
  have hqB := poly_t2_1 (poly_t221_1 hctx)
  have hok := poly_cond (poly_isEmpty1 hqB) (poly_const [true])
    (poly_natLe2 (poly_natMul2 hrB hdenB) (poly_natMul2 hqB hnumB))
  have hfound' := poly_or hfound hok
  have htB' := poly_natAdd2 htB (poly_const [true])
  exact poly_eq (poly_pair (poly_pair htB' hfound') hctx) (fun mid => by simp [solveStepS2])

lemma poly_solveStep : PolyTimeFun solveStep :=
  poly_comp_eq poly_solveStepS1 poly_solveStepS2 (fun _ => rfl)

def solveLoop (ctx : List Bool) : List Bool :=
  let st := capIter solveStep (fun c => true :: t1 (t1 c)) (capLin 16)
    (fun c => encPair (encPair [] [false]) c) ctx
  t2 (t1 st)

lemma poly_solveLoop : PolyTimeFun solveLoop := by
  have hnU := poly_t1_1 poly_t1
  have hst := poly_capIter poly_solveStep (poly_cons1 true hnU) (poly_capLin 16)
    (poly_pair (poly_pair (poly_const []) (poly_const [false])) poly_id')
  exact poly_t2_1 (poly_t1_1 hst)

def buildCtx (p : List Bool) : List Bool :=
  let nU := t1 p
  let mU := t21 p
  let kB := t221 p
  let rest := t222 p
  let mat := t1 rest
  let rB := t21 rest
  let qB := t22 rest
  let denB := calcDen mat
  let allSL := buildTables (encPair nU (encPair mU mat))
  encPair (encPair nU mU) (encPair (encPair kB denB) (encPair (encPair rB qB) allSL))

lemma poly_buildCtx : PolyTimeFun buildCtx := by
  have hmat := poly_t1_1 poly_t222
  have hrB := poly_t21_1 poly_t222
  have hqB := poly_t22_1 poly_t222
  have hden := poly_comp' hmat poly_calcDen
  have hallSL := poly_comp' (poly_pair poly_t1 (poly_pair poly_t21 hmat)) poly_buildTables
  exact poly_pair (poly_pair poly_t1 poly_t21)
    (poly_pair (poly_pair poly_t221 hden) (poly_pair (poly_pair hrB hqB) hallSL))

def solve (raw : List Bool) : List Bool :=
  solveLoop (buildCtx (parseInput raw))

lemma poly_solve : PolyTimeFun solve :=
  poly_comp_eq (poly_comp poly_parseInput poly_buildCtx) poly_solveLoop (fun _ => rfl)

lemma sNat_antitone (x : Input) (c : Fin x.m) (t : ℕ) : sNat x c (t + 1) ≤ sNat x c t := by
  unfold sNat
  apply Finset.sum_le_sum_of_subset
  intro j hj; simp at hj ⊢; omega

lemma prod_sNat_antitone (x : Input) (W : Finset (Fin x.m)) (t : ℕ) :
    ∏ c ∈ W, sNat x c (t + 1) ≤ ∏ c ∈ W, sNat x c t :=
  Finset.prod_le_prod' fun c _ => sNat_antitone x c t

lemma num_cast_eq_numNat (x : Input) (W : Finset (Fin x.m)) :
    (if W = ∅ then
        ((∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card : ℕ) : ℤ)
      else
        ∑ t ∈ Finset.range (x.n + 1),
          ((∏ c ∈ W, (sNat x c t : ℤ)) - ∏ c ∈ W, (sNat x c (t + 1) : ℤ)) *
            ∏ c ∈ Wᶜ, (lNat x c t : ℤ)) =
      (numNat x W : ℤ) := by
  unfold numNat
  split_ifs with hW
  · rfl
  · push_cast
    apply Finset.sum_congr rfl
    intro t _
    rw [Nat.cast_sub (prod_sNat_antitone x W t)]
    push_cast; rfl

lemma solve_eq_clean (x : Input) :
    solve (encode x) =
      [decide (∃ t : Fin (x.n + 1),
        if x.q = 0 then True
        else x.r * (∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card) ≤
          x.q * numNat x (candFinset x t.val))] := by
  set den := ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
  set ctx := encPair (encPair (List.replicate x.n true) (List.replicate x.m true))
    (encPair (encPair (Nat.bits x.k) (Nat.bits den))
      (encPair (encPair (Nat.bits x.r) (Nat.bits x.q)) (encPair (allSOf x) (allLOf x))))
  have hc_nm : t1 ctx = encPair (List.replicate x.n true) (List.replicate x.m true) := by simp [ctx, t1]
  have hc_kB : t1 (t21 ctx) = Nat.bits x.k := by simp [ctx, t1, t21]
  have hc_den : t2 (t21 ctx) = Nat.bits den := by simp [ctx, t2, t21]
  have hc_rB : t1 (t221 ctx) = Nat.bits x.r := by simp [ctx, t1, t221]
  have hc_qB : t2 (t221 ctx) = Nat.bits x.q := by simp [ctx, t2, t221]
  have hc_all : t222 ctx = encPair (allSOf x) (allLOf x) := by simp [ctx, t222]
  have hsolve_ctx : solve (encode x) = solveLoop ctx := by
    unfold solve buildCtx
    rw [parseInput_eq x]
    simp only [t1, t21, t221, t222, t22, decFst_encPair, decSnd_encPair]
    rw [calcDen_eq x, buildTables_eq x]
  rw [hsolve_ctx]
  let checkProp (t : ℕ) : Prop :=
    if x.q = 0 then True else x.r * den ≤ x.q * numNat x (candFinset x t)
  have hiter : ∀ k (hk : k ≤ x.n + 1),
      solveStep^[k] (encPair (encPair [] [false]) ctx) =
        encPair (encPair (Nat.bits k) [decide (∃ t < k, checkProp t)]) ctx := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (by omega)]
      unfold solveStep solveStepS1 solveStepS2
      simp only [t1_encPair, t2_encPair, t21_encPair, t221_encPair, t222_encPair]
      rw [hc_nm, hc_kB, hc_den, hc_rB, hc_qB, hc_all,
        candMask_eq x k (by omega), numNatFn_eq x (candFinset x k),
        natMul_eq, natMul_eq, natLe_eq, natAdd_eq]
      simp only [natVal_bits]
      have h1val : natVal [true] = 1 := rfl
      rw [h1val]
      have hq_emp : (Nat.bits x.q).isEmpty = decide (x.q = 0) := by
        cases hq : Nat.bits x.q with
        | nil =>
          have := natVal_bits x.q; rw [hq, natVal_nil] at this; simp [this.symm]
        | cons b bs =>
          have hne : x.q ≠ 0 := by intro hz; rw [hz, bits_zero_eq] at hq; cases hq
          simp [hne]
      have hok_eq :
          ((if (Nat.bits x.q).isEmpty = true then [true]
            else [decide (x.r * den ≤ x.q * numNat x (candFinset x k))]).head? == some true) =
          decide (checkProp k) := by
        rw [hq_emp]
        by_cases hq0 : x.q = 0 <;> simp [checkProp, hq0]
      have hbeq : ∀ b : Bool, (some b == some true) = b := fun b => by cases b <;> rfl
      simp only [List.head?_cons, hbeq, hok_eq]
      refine congrArg (fun b => encPair (encPair (Nat.bits (k + 1)) [b]) ctx) ?_
      by_cases h1 : ∃ t < k, checkProp t <;> by_cases h2 : checkProp k
      · rw [decide_eq_true h1, decide_eq_true h2]
        simp only [Bool.or_self]
        rcases h1 with ⟨t, ht, hpt⟩
        exact (decide_eq_true ⟨t, by omega, hpt⟩).symm
      · rw [decide_eq_true h1, decide_eq_false h2]
        simp only [Bool.or_false]
        rcases h1 with ⟨t, ht, hpt⟩
        exact (decide_eq_true ⟨t, by omega, hpt⟩).symm
      · rw [decide_eq_false h1, decide_eq_true h2]
        simp only [Bool.false_or]
        exact (decide_eq_true ⟨k, by omega, h2⟩).symm
      · rw [decide_eq_false h1, decide_eq_false h2]
        simp only [Bool.or_false]
        refine (decide_eq_false ?_).symm
        rintro ⟨t, ht, hpt⟩
        by_cases htk : t < k
        · exact h1 ⟨t, htk, hpt⟩
        · have heq : t = k := by omega
          subst heq; exact h2 hpt
  have hbd : ∀ i, i ≤ (true :: t1 (t1 ctx)).length →
      (solveStep^[i] (encPair (encPair [] [false]) ctx)).length ≤ (capLin 16 ctx).length := by
    intro i hi
    have hile : i ≤ x.n + 1 := by simpa [ctx, t1] using hi
    rw [hiter i hile, capLin_length]
    have hzn : x.n ≤ ctx.length := by simp [ctx, encPair_length]; omega
    have hi_len : (Nat.bits i).length ≤ x.n + 1 :=
      bits_length_le_of_lt_pow (lt_of_le_of_lt hile Nat.lt_two_pow_self)
    simp only [encPair_length, List.length_singleton]
    omega
  unfold solveLoop
  rw [capIter_eq solveStep (fun c => true :: t1 (t1 c)) (capLin 16)
    (fun c => encPair (encPair [] [false]) c) ctx hbd]
  have hcnt : (true :: t1 (t1 ctx)).length = x.n + 1 := by simp [ctx, t1]
  rw [hcnt, hiter (x.n + 1) le_rfl]
  simp only [t1, t2, decFst_encPair, decSnd_encPair]
  refine congrArg (fun b => [b]) (decide_eq_decide.mpr ?_)
  constructor
  · rintro ⟨t, ht, hp⟩; exact ⟨⟨t, ht⟩, hp⟩
  · rintro ⟨t, hp⟩; exact ⟨t.val, t.isLt, hp⟩

end OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1_H2

open OMA.S_swm_committee_probability_three_valued_approval_complexity
  OMA.P_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1_H2 in
theorem omaChildProof1 :
    OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.H2 := by
  unfold OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.H2
  refine polyTime_of_polyTimeFun poly_solve fun x => ?_
  rw [solve_eq_clean x]
  refine congrArg (fun b => [b]) (decide_eq_decide.mpr ?_)
  dsimp only
  refine exists_congr fun t => ?_
  let row (b : ℕ) := Nat.rec (motive := fun _ => List ℕ) [1] (fun k prev =>
    List.ofFn fun j : Fin (k + 2) =>
      if j.val = 0 then 1 else prev[j.val - 1]?.getD 0 + prev[j.val]?.getD 0) b
  let wt (c : Fin x.m) (j : ℕ) :=
    let a := (Finset.univ.filter fun i => x.p i c = 2).card
    let b := (Finset.univ.filter fun i => x.p i c = 1).card
    if a ≤ j then (row b)[j - a]?.getD 0 else 0
  let S c u := ∑ j ∈ Finset.Icc u x.n, wt c j
  let L c u := ∑ j ∈ Finset.range (u + 1), wt c j
  let cmp u d c : ℤ := (S d u : ℤ) * L c u - (S c u : ℤ) * L d u
  let beats (u : ℕ) (d c : Fin x.m) :=
    (∃ w : Fin (x.n + 1), u ≤ w.val ∧
      (∀ v : Fin (x.n + 1), u ≤ v.val → v.val < w.val → cmp v d c = 0) ∧ 0 < cmp w d c) ∨
    ((∀ v : Fin (x.n + 1), u ≤ v.val → cmp v d c = 0) ∧ d < c)
  let cand u := Finset.univ.filter fun c =>
    (Finset.univ.filter fun d => beats u d c).card < x.k
  let den : ℕ := ∏ c : Fin x.m, 2 ^ (Finset.univ.filter fun i => x.p i c = 1).card
  let num (W : Finset (Fin x.m)) : ℤ :=
    if W = ∅ then den else
      ∑ s ∈ Finset.range (x.n + 1),
        ((∏ c ∈ W, (S c s : ℤ)) - ∏ c ∈ W, (S c (s + 1) : ℤ)) * ∏ c ∈ Wᶜ, (L c s : ℤ)
  change (if x.q = 0 then True else x.r * den ≤ x.q * numNat x (candFinset x t.val)) ↔
    (if x.q = 0 then 0 ≤ num (cand t.val) else (x.r : ℤ) * den ≤ (x.q : ℤ) * num (cand t.val))
  have hS : ∀ c u, S c u = sNat x c u := fun _ _ => rfl
  have hL : ∀ c u, L c u = lNat x c u := fun _ _ => rfl
  have hcand : cand t.val = candFinset x t.val := by
    ext c
    simp only [cand, candFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine iff_of_eq (congrArg (· < x.k) (congrArg Finset.card ?_))
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [beats, beatsProp, cmp, hS, hL]
  have hnum : num (cand t.val) = (numNat x (candFinset x t.val) : ℤ) := by
    rw [hcand]
    exact num_cast_eq_numNat x (candFinset x t.val)
  rw [hnum]
  by_cases hq0 : x.q = 0
  · simp [hq0]
  · simp only [if_neg hq0]
    exact_mod_cast Iff.rfl

end

theorem OMA.solution : OMA.R_swm_committee_probability_three_valued_approval_complexity_R1.H3 :=
  OMA.R_swm_committee_probability_three_valued_approval_complexity_R1_H3_R1.main _root_.omaChildProof0 _root_.omaChildProof1
