-- Copyright 2026 ordinarybob.
-- Licensed under the Apache License, Version 2.0 (the 'License');
-- you may not use this file except in compliance with the License.
-- You may obtain a copy of the License at
--     http://www.apache.org/licenses/LICENSE-2.0
-- Credit: @ordinarybob

import OMAReductions.R_oeis_a084617_R2_H1_R1_H1_R1

/-!
# Proof of oeis-a084617.R2.H1.R1.H1.R1.H1

We refute the existence of 26 separated grid points in `Fin 161 x Fin 160` hitting all
25 boxes `[33a, min 160 (33a+32)] x [32b, 32b+31]` by reducing via vertical reflection
`y |-> 159 - y` to the 25 bottom-left / top-right double-box configurations and certifying
each configuration by sequential `PLift`-wrapped explicit interval-pruning and
midpoint-branching leaves verified in the Lean kernel (`decide +kernel`).
-/

namespace OMA.P_oeis_a084617_R2_H1_R1_H1_R1_H1

private def width (a b : Nat) : Nat := a - b + (b - a) + 1

private def natMax (a b : Nat) : Nat := if Nat.ble a b then b else a
private def natMin (a b : Nat) : Nat := if Nat.ble a b then a else b

private theorem ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by simp
private theorem blt_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by simp
private theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by simp

private theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  unfold natMax; cases h : Nat.ble a b
  · exact Nat.le_refl a
  · exact (ble_iff a b).mp h

private theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  unfold natMax; cases h : Nat.ble a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : ¬(a ≤ b) := by intro hle; rw [(ble_iff a b).mpr hle] at h; cases h
    omega
  · simp only [↓reduceIte]; exact Nat.le_refl b

private theorem natMax_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : natMax a b ≤ c := by
  unfold natMax; cases Nat.ble a b <;> assumption

private theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  unfold natMin; cases h : Nat.ble a b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : ¬(a ≤ b) := by intro hle; rw [(ble_iff a b).mpr hle] at h; cases h
    omega
  · simp only [↓reduceIte]; exact Nat.le_refl a

private theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  unfold natMin; cases h : Nat.ble a b
  · exact Nat.le_refl b
  · exact (ble_iff a b).mp h

private theorem le_natMin {a b c : Nat} (ha : c ≤ a) (hb : c ≤ b) : c ≤ natMin a b := by
  unfold natMin; cases Nat.ble a b <;> assumption

private structure Box where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat

private structure Vec4 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α

private structure Vec32 (α : Type) where
  lo : Vec4 (Vec4 α)
  hi : Vec4 (Vec4 α)

private def get4 {α : Type} (v : Vec4 α) (i : Nat) : α :=
  match i with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | _ => v.v3

private def set4 {α : Type} (v : Vec4 α) (i : Nat) (x : α) : Vec4 α :=
  match i with
  | 0 => ⟨x, v.v1, v.v2, v.v3⟩
  | 1 => ⟨v.v0, x, v.v2, v.v3⟩
  | 2 => ⟨v.v0, v.v1, x, v.v3⟩
  | _ => ⟨v.v0, v.v1, v.v2, x⟩

private theorem get4_set4 {α : Type} (v : Vec4 α) (i j : Nat) (hi : i < 4) (hj : j < 4) (x : α) :
    get4 (set4 v i x) j = if i = j then x else get4 v j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> rfl

private def get16 {α : Type} (v : Vec4 (Vec4 α)) (i : Nat) : α :=
  get4 (get4 v (i / 4)) (i % 4)

private def set16 {α : Type} (v : Vec4 (Vec4 α)) (i : Nat) (x : α) : Vec4 (Vec4 α) :=
  set4 v (i / 4) (set4 (get4 v (i / 4)) (i % 4) x)

private theorem get16_set16 {α : Type} (v : Vec4 (Vec4 α)) (i j : Nat) (hi : i < 16) (hj : j < 16) (x : α) :
    get16 (set16 v i x) j = if i = j then x else get16 v j := by
  unfold get16 set16
  rw [get4_set4 v (i / 4) (j / 4) (by omega) (by omega)]
  by_cases h1 : i / 4 = j / 4
  · rw [if_pos h1, get4_set4 _ (i % 4) (j % 4) (by omega) (by omega)]
    by_cases h2 : i % 4 = j % 4
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega), h1]
  · rw [if_neg h1, if_neg (by omega)]

private def get32 {α : Type} (v : Vec32 α) (i : Nat) : α :=
  if Nat.blt i 16 then get16 v.lo i else get16 v.hi (i - 16)

private def set32 {α : Type} (v : Vec32 α) (i : Nat) (x : α) : Vec32 α :=
  if Nat.blt i 16 then ⟨set16 v.lo i x, v.hi⟩ else ⟨v.lo, set16 v.hi (i - 16) x⟩

private theorem get32_set32 {α : Type} (v : Vec32 α) (i j : Nat) (hi : i < 32) (hj : j < 32) (x : α) :
    get32 (set32 v i x) j = if i = j then x else get32 v j := by
  unfold get32 set32
  cases hi16 : Nat.blt i 16 <;> cases hj16 : Nat.blt j 16
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi' : ¬(i < 16) := by intro h; rw [(blt_iff i 16).mpr h] at hi16; cases hi16
    have hj' : ¬(j < 16) := by intro h; rw [(blt_iff j 16).mpr h] at hj16; cases hj16
    rw [get16_set16 v.hi (i - 16) (j - 16) (by omega) (by omega) x]
    by_cases hij : i = j
    · rw [if_pos (by omega), if_pos hij]
    · rw [if_neg (by omega), if_neg hij]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi' : ¬(i < 16) := by intro h; rw [(blt_iff i 16).mpr h] at hi16; cases hi16
    have hj' : j < 16 := (blt_iff j 16).mp hj16
    rw [if_neg (by omega)]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi' : i < 16 := (blt_iff i 16).mp hi16
    have hj' : ¬(j < 16) := by intro h; rw [(blt_iff j 16).mpr h] at hj16; cases hj16
    rw [if_neg (by omega)]
  · simp only [↓reduceIte]
    have hi' : i < 16 := (blt_iff i 16).mp hi16
    have hj' : j < 16 := (blt_iff j 16).mp hj16
    exact get16_set16 v.lo i j hi' hj' x

private def initVec32 (f : Nat → Box) : Vec32 Box :=
  let mk4 (base : Nat) : Vec4 Box := ⟨f base, f (base + 1), f (base + 2), f (base + 3)⟩
  let mk16 (base : Nat) : Vec4 (Vec4 Box) := ⟨mk4 base, mk4 (base + 4), mk4 (base + 8), mk4 (base + 12)⟩
  ⟨mk16 0, mk16 16⟩

private theorem get32_initVec32 (f : Nat → Box) (i : Nat) (hi : i < 32) :
    get32 (initVec32 f) i = f i := by
  interval_cases i <;> rfl

private def rad : Nat → Nat
  | 0 => 40 | 1 => 39 | 2 => 39 | 3 => 39 | 4 => 39 | 5 => 39 | 6 => 39 | 7 => 39 | 8 => 39 | 9 => 38
  | 10 => 38 | 11 => 38 | 12 => 38 | 13 => 37 | 14 => 37 | 15 => 37 | 16 => 36 | 17 => 36 | 18 => 35 | 19 => 35
  | 20 => 34 | 21 => 34 | 22 => 33 | 23 => 32 | 24 => 32 | 25 => 31 | 26 => 30 | 27 => 29 | 28 => 28 | 29 => 27
  | 30 => 26 | 31 => 25 | 32 => 24 | 33 => 22 | 34 => 21 | 35 => 19 | 36 => 17 | 37 => 15 | 38 => 12 | 39 => 8
  | _ => 0

private theorem rad_sq_le (d : Nat) (hd : d ≤ 40) : rad d * rad d + d * d ≤ 1600 := by
  interval_cases d <;> decide

private def prune1D (a0 a1 b0 b1 maxOther : Nat) : Option (Nat × Nat) :=
  if Nat.ble maxOther 40 then
    let s := rad maxOther
    if Nat.blt 0 s then
      let sm1 := s - 1
      let a0' := if Nat.ble b1 (a0 + sm1) then natMax a0 (b0 + s) else a0
      if Nat.blt a1 a0' then none
      else if Nat.ble a1 (b0 + sm1) then
        if Nat.blt b1 s then none
        else
          let a1' := natMin a1 (b1 - s)
          if Nat.blt a1' a0' then none else some (a0', a1')
      else some (a0', a1)
    else some (a0, a1)
  else some (a0, a1)

private theorem prune1D_sound {p q a0 a1 b0 b1 maxOther otherW : Nat}
    (hp : a0 ≤ p ∧ p ≤ a1) (hq : b0 ≤ q ∧ q ≤ b1)
    (ho : otherW ≤ maxOther)
    (hsep : 1600 < width p q * width p q + otherW * otherW) :
    match prune1D a0 a1 b0 b1 maxOther with
    | none => False
    | some (na0, na1) => na0 ≤ p ∧ p ≤ na1 := by
  have hkill : ∀ s, maxOther ≤ 40 → s = rad maxOther → width p q ≤ s → False := by
    intro s hm hs hw
    have h1 : width p q * width p q ≤ s * s := Nat.mul_le_mul hw hw
    have h2 : otherW * otherW ≤ maxOther * maxOther := Nat.mul_le_mul ho ho
    have h3 : s * s + maxOther * maxOther ≤ 1600 := hs ▸ rad_sq_le maxOther hm
    omega
  unfold prune1D
  cases hm_b : Nat.ble maxOther 40
  · exact hp
  · have hm : maxOther ≤ 40 := (ble_iff maxOther 40).mp hm_b
    dsimp only
    set s := rad maxOther with hs_eq
    cases hs_b : Nat.blt 0 s
    · exact hp
    · have hs : 0 < s := (blt_iff 0 s).mp hs_b
      set sm1 := s - 1
      set a0' := if Nat.ble b1 (a0 + sm1) then natMax a0 (b0 + s) else a0
      have ha0' : a0' ≤ p := by
        dsimp only [a0']
        cases hleft : Nat.ble b1 (a0 + sm1)
        · exact hp.1
        · have hl : b1 ≤ a0 + sm1 := (ble_iff b1 (a0 + sm1)).mp hleft
          have hbp : b0 + s ≤ p := by
            by_contra hlt
            apply hkill s hm hs_eq
            unfold width; omega
          exact natMax_le hp.1 hbp
      cases hlt1 : Nat.blt a1 a0'
      · cases hright : Nat.ble a1 (b0 + sm1)
        · exact ⟨ha0', hp.2⟩
        · have hr : a1 ≤ b0 + sm1 := (ble_iff a1 (b0 + sm1)).mp hright
          have hpb : p + s ≤ b1 := by
            by_contra hlt
            apply hkill s hm hs_eq
            unfold width; omega
          cases hlt2 : Nat.blt b1 s
          · set a1' := natMin a1 (b1 - s)
            have ha1' : p ≤ a1' := le_natMin hp.2 (by omega)
            cases hlt3 : Nat.blt a1' a0'
            · exact ⟨ha0', ha1'⟩
            · have : a1' < a0' := (blt_iff a1' a0').mp hlt3
              omega
          · have : b1 < s := (blt_iff b1 s).mp hlt2
            omega
      · have : a1 < a0' := (blt_iff a1 a0').mp hlt1
        omega

private def prunePair (r f : Box) : Option Box :=
  let maxDy := natMax (r.y1 - f.y0) (f.y1 - r.y0) + 1
  match prune1D r.x0 r.x1 f.x0 f.x1 maxDy with
  | none => none
  | some (nx0, nx1) =>
    let maxDx := natMax (nx1 - f.x0) (f.x1 - nx0) + 1
    match prune1D r.y0 r.y1 f.y0 f.y1 maxDx with
    | none => none
    | some (ny0, ny1) => some ⟨nx0, nx1, ny0, ny1⟩

private def InBox (p : Nat × Nat) (b : Box) : Prop :=
  b.x0 ≤ p.1 ∧ p.1 ≤ b.x1 ∧ b.y0 ≤ p.2 ∧ p.2 ≤ b.y1

private theorem prunePair_sound {p q : Nat × Nat} {r f : Box}
    (hp : InBox p r) (hq : InBox q f)
    (hsep : 1600 < width p.1 q.1 * width p.1 q.1 + width p.2 q.2 * width p.2 q.2) :
    match prunePair r f with
    | none => False
    | some nr => InBox p nr := by
  unfold prunePair
  dsimp only
  have hdy : width p.2 q.2 ≤ natMax (r.y1 - f.y0) (f.y1 - r.y0) + 1 := by
    have h1 := le_natMax_left (r.y1 - f.y0) (f.y1 - r.y0)
    have h2 := le_natMax_right (r.y1 - f.y0) (f.y1 - r.y0)
    rcases hp with ⟨_, _, hy0, hy1⟩
    rcases hq with ⟨_, _, fy0, fy1⟩
    unfold width; omega
  have hx := prune1D_sound (p := p.1) (q := q.1) ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ hdy hsep
  cases hrx : prune1D r.x0 r.x1 f.x0 f.x1 (natMax (r.y1 - f.y0) (f.y1 - r.y0) + 1) with
  | none => rw [hrx] at hx; exact hx
  | some nx =>
    rw [hrx] at hx
    rcases nx with ⟨nx0, nx1⟩
    dsimp only at hx ⊢
    have hdx : width p.1 q.1 ≤ natMax (nx1 - f.x0) (f.x1 - nx0) + 1 := by
      have h1 := le_natMax_left (nx1 - f.x0) (f.x1 - nx0)
      have h2 := le_natMax_right (nx1 - f.x0) (f.x1 - nx0)
      rcases hx with ⟨hx0, hx1⟩
      rcases hq with ⟨fx0, fx1, _, _⟩
      unfold width; omega
    have hsep' : 1600 < width p.2 q.2 * width p.2 q.2 + width p.1 q.1 * width p.1 q.1 := by omega
    have hy := prune1D_sound (p := p.2) (q := q.2) ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩ hdx hsep'
    cases hry : prune1D r.y0 r.y1 f.y0 f.y1 (natMax (nx1 - f.x0) (f.x1 - nx0) + 1) with
    | none => rw [hry] at hy; exact hy
    | some ny =>
      rw [hry] at hy
      rcases ny with ⟨ny0, ny1⟩
      dsimp only at hy ⊢
      exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private def InAll (P : Fin 26 → Nat × Nat) (v : Vec32 Box) : Prop :=
  ∀ i : Fin 26, InBox (P i) (get32 v i.val)

private def Sep (P : Fin 26 → Nat × Nat) : Prop :=
  ∀ i j : Fin 26, i ≠ j →
    1600 < width (P i).1 (P j).1 * width (P i).1 (P j).1 +
           width (P i).2 (P j).2 * width (P i).2 (P j).2

private def ValidRefute (v : Vec32 Box) : Prop :=
  ∀ P : Fin 26 → Nat × Nat, Sep P → InAll P v → False

private def splitXL (v : Vec32 Box) (i : Nat) : Vec32 Box :=
  let b := get32 v i
  let mid := (b.x0 + b.x1) / 2
  set32 v i ⟨b.x0, natMin b.x1 mid, b.y0, b.y1⟩

private def splitXR (v : Vec32 Box) (i : Nat) : Vec32 Box :=
  let b := get32 v i
  let mid := (b.x0 + b.x1) / 2
  set32 v i ⟨natMax b.x0 (mid + 1), b.x1, b.y0, b.y1⟩

private def splitYL (v : Vec32 Box) (i : Nat) : Vec32 Box :=
  let b := get32 v i
  let mid := (b.y0 + b.y1) / 2
  set32 v i ⟨b.x0, b.x1, b.y0, natMin b.y1 mid⟩

private def splitYR (v : Vec32 Box) (i : Nat) : Vec32 Box :=
  let b := get32 v i
  let mid := (b.y0 + b.y1) / 2
  set32 v i ⟨b.x0, b.x1, natMax b.y0 (mid + 1), b.y1⟩

private theorem refute_splitX (v : Vec32 Box) (i : Nat) (hi : i < 26)
    (hL : ValidRefute (splitXL v i)) (hR : ValidRefute (splitXR v i)) : ValidRefute v := by
  intro P hsep hv
  by_cases hle : (P ⟨i, hi⟩).1 ≤ ((get32 v i).x0 + (get32 v i).x1) / 2
  · apply hL P hsep
    intro k
    unfold splitXL; dsimp only
    rw [get32_set32 v i k.val (by omega) (by omega)]
    by_cases hik : i = k.val
    · rw [if_pos hik]
      have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
      subst hk; have hbi := hv ⟨i, hi⟩
      exact ⟨hbi.1, le_natMin hbi.2.1 hle, hbi.2.2.1, hbi.2.2.2⟩
    · rw [if_neg hik]; exact hv k
  · apply hR P hsep
    intro k
    unfold splitXR; dsimp only
    rw [get32_set32 v i k.val (by omega) (by omega)]
    by_cases hik : i = k.val
    · rw [if_pos hik]
      have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
      subst hk; have hbi := hv ⟨i, hi⟩
      exact ⟨natMax_le hbi.1 (by omega), hbi.2.1, hbi.2.2.1, hbi.2.2.2⟩
    · rw [if_neg hik]; exact hv k

private theorem refute_splitY (v : Vec32 Box) (i : Nat) (hi : i < 26)
    (hL : ValidRefute (splitYL v i)) (hR : ValidRefute (splitYR v i)) : ValidRefute v := by
  intro P hsep hv
  by_cases hle : (P ⟨i, hi⟩).2 ≤ ((get32 v i).y0 + (get32 v i).y1) / 2
  · apply hL P hsep
    intro k
    unfold splitYL; dsimp only
    rw [get32_set32 v i k.val (by omega) (by omega)]
    by_cases hik : i = k.val
    · rw [if_pos hik]
      have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
      subst hk; have hbi := hv ⟨i, hi⟩
      exact ⟨hbi.1, hbi.2.1, hbi.2.2.1, le_natMin hbi.2.2.2 hle⟩
    · rw [if_neg hik]; exact hv k
  · apply hR P hsep
    intro k
    unfold splitYR; dsimp only
    rw [get32_set32 v i k.val (by omega) (by omega)]
    by_cases hik : i = k.val
    · rw [if_pos hik]
      have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
      subst hk; have hbi := hv ⟨i, hi⟩
      exact ⟨hbi.1, hbi.2.1, natMax_le hbi.2.2.1 (by omega), hbi.2.2.2⟩
    · rw [if_neg hik]; exact hv k

private def pruneCode (v : Vec32 Box) (code : Nat) : Vec32 Box :=
  if Nat.ble 1 code then
    let u := code - 1
    let i := u / 32
    let j := u % 32
    if Nat.blt i 26 && Nat.blt j 26 && !Nat.beq i j then
      match prunePair (get32 v i) (get32 v j) with
      | none => v
      | some nr => set32 v i nr
    else v
  else v

private theorem refute_pruneCode (v : Vec32 Box) (code : Nat)
    (h : ValidRefute (pruneCode v code)) : ValidRefute v := by
  intro P hsep hv
  unfold pruneCode at h
  cases h1 : Nat.ble 1 code
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    exact h P hsep hv
  · simp only [h1, ↓reduceIte] at h
    set i := (code - 1) / 32
    set j := (code - 1) % 32
    cases hok : (Nat.blt i 26 && Nat.blt j 26 && !Nat.beq i j)
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h
      exact h P hsep hv
    · simp only [hok, ↓reduceIte] at h
      have hi : i < 26 := by
        cases hbi : Nat.blt i 26
        · rw [hbi] at hok; cases hok
        · exact (blt_iff i 26).mp hbi
      have hj : j < 26 := by
        cases hbj : Nat.blt j 26
        · rw [hbj] at hok; simp at hok
        · exact (blt_iff j 26).mp hbj
      have hne : i ≠ j := by
        intro he
        have hbeq : Nat.beq i j = true := (beq_iff i j).mpr he
        rw [hbeq] at hok; simp at hok
      have hp := prunePair_sound (hv ⟨i, hi⟩) (hv ⟨j, hj⟩)
        (hsep ⟨i, hi⟩ ⟨j, hj⟩ (by intro he; exact hne (congrArg Fin.val he)))
      cases hpr : prunePair (get32 v i) (get32 v j) with
      | none => rw [hpr] at hp; exact hp
      | some nr =>
        rw [hpr] at hp h
        apply h P hsep
        intro k
        rw [get32_set32 v i k.val (by omega) (by omega)]
        by_cases hik : i = k.val
        · rw [if_pos hik]
          have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
          rw [hk]; exact hp
        · rw [if_neg hik]; exact hv k

private def applyWord : Nat → Vec32 Box → Nat → Vec32 Box
  | 0, v, _ => v
  | n + 1, v, w =>
    if Nat.beq w 0 then v
    else applyWord n (pruneCode v (w % 1024)) (w / 1024)

private theorem refute_applyWord (n : Nat) (v : Vec32 Box) (w : Nat)
    (h : ValidRefute (applyWord n v w)) : ValidRefute v := by
  induction n generalizing v w with
  | zero => exact h
  | succ k ih =>
    unfold applyWord at h
    cases hz : Nat.beq w 0
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      exact refute_pruneCode v (w % 1024) (ih _ _ h)
    · simp only [hz, ↓reduceIte] at h; exact h

private def applyPre (v : Vec32 Box) : List Nat → Vec32 Box
  | [] => v
  | w :: ws => applyPre (applyWord 6 v w) ws

private theorem refute_applyPre (v : Vec32 Box) (ws : List Nat)
    (h : ValidRefute (applyPre v ws)) : ValidRefute v := by
  induction ws generalizing v with
  | nil => exact h
  | cons w ws ih =>
    unfold applyPre at h
    exact refute_applyWord 6 v w (ih _ h)

private def stepOp (v : Vec32 Box) (op ncur : Nat) (ws : List Nat)
    (rec : Vec32 Box → Nat → List Nat → Option (Nat × List Nat)) : Option (Nat × List Nat) :=
  if Nat.beq op 0 then none
  else if Nat.ble op 26 then
    let i := op - 1
    match rec (splitXL v i) ncur ws with
    | none => none
    | some (c2, ws2) => rec (splitXR v i) c2 ws2
  else if Nat.ble op 52 then
    let i := op - 27
    match rec (splitYL v i) ncur ws with
    | none => none
    | some (c2, ws2) => rec (splitYR v i) c2 ws2
  else
    let u := op - 53
    let i := u / 32
    let j := u % 32
    if Nat.blt i 26 && Nat.blt j 26 && !Nat.beq i j then
      match prunePair (get32 v i) (get32 v j) with
      | none => some (ncur, ws)
      | some nr => rec (set32 v i nr) ncur ws
    else none

private def checkOps : Nat → Vec32 Box → Nat → List Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | fuel + 1, v, cur, ws =>
    if Nat.beq cur 0 then
      match ws with
      | [] => none
      | w :: ws' => stepOp v (w % 1024) (w / 1024) ws' (checkOps fuel)
    else
      stepOp v (cur % 1024) (cur / 1024) ws (checkOps fuel)

private def checkOpsOk (fuel : Nat) (v : Vec32 Box) (ws : List Nat) : Bool :=
  match checkOps fuel v 0 ws with
  | none => false
  | some _ => true

private theorem stepOp_sound (v : Vec32 Box) (op ncur : Nat) (ws : List Nat) (res : Nat × List Nat)
    (rec : Vec32 Box → Nat → List Nat → Option (Nat × List Nat))
    (ih : ∀ v' c' ws' r', rec v' c' ws' = some r' → ValidRefute v')
    (h : stepOp v op ncur ws rec = some res) : ValidRefute v := by
  unfold stepOp at h
  cases h0 : Nat.beq op 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    have hne0 : op ≠ 0 := by intro he; rw [(beq_iff op 0).mpr he] at h0; cases h0
    cases h26 : Nat.ble op 26
    · simp only [h26, Bool.false_eq_true, ↓reduceIte] at h
      have hgt26 : ¬(op ≤ 26) := by intro hle; rw [(ble_iff op 26).mpr hle] at h26; cases h26
      cases h52 : Nat.ble op 52
      · simp only [h52, Bool.false_eq_true, ↓reduceIte] at h
        set i := (op - 53) / 32
        set j := (op - 53) % 32
        cases hok : (Nat.blt i 26 && Nat.blt j 26 && !Nat.beq i j)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hok, ↓reduceIte] at h
          have hi : i < 26 := by
            cases hbi : Nat.blt i 26
            · rw [hbi] at hok; cases hok
            · exact (blt_iff i 26).mp hbi
          have hj : j < 26 := by
            cases hbj : Nat.blt j 26
            · rw [hbj] at hok; simp at hok
            · exact (blt_iff j 26).mp hbj
          have hne : i ≠ j := by
            intro he; rw [(beq_iff i j).mpr he] at hok; simp at hok
          intro P hsep hv
          have hp := prunePair_sound (hv ⟨i, hi⟩) (hv ⟨j, hj⟩)
            (hsep ⟨i, hi⟩ ⟨j, hj⟩ (by intro he; exact hne (congrArg Fin.val he)))
          cases hpr : prunePair (get32 v i) (get32 v j) with
          | none => rw [hpr] at hp; exact hp
          | some nr =>
            rw [hpr] at hp h
            apply ih _ _ _ _ h P hsep
            intro k
            rw [get32_set32 v i k.val (by omega) (by omega)]
            by_cases hik : i = k.val
            · rw [if_pos hik]
              have hk : k = ⟨i, hi⟩ := Fin.ext hik.symm
              rw [hk]; exact hp
            · rw [if_neg hik]; exact hv k
      · simp only [h52, ↓reduceIte] at h
        have hle52 : op ≤ 52 := (ble_iff op 52).mp h52
        set i := op - 27
        have hi : i < 26 := by omega
        cases hL : rec (splitYL v i) ncur ws with
        | none => rw [hL] at h; cases h
        | some r2 =>
          rw [hL] at h
          exact refute_splitY v i hi (ih _ _ _ _ hL) (ih _ _ _ _ h)
    · simp only [h26, ↓reduceIte] at h
      have hle26 : op ≤ 26 := (ble_iff op 26).mp h26
      set i := op - 1
      have hi : i < 26 := by omega
      cases hL : rec (splitXL v i) ncur ws with
      | none => rw [hL] at h; cases h
      | some r2 =>
        rw [hL] at h
        exact refute_splitX v i hi (ih _ _ _ _ hL) (ih _ _ _ _ h)
  · simp only [h0, ↓reduceIte] at h; cases h

private theorem checkOps_sound (fuel : Nat) (v : Vec32 Box) (cur : Nat) (ws : List Nat) (res : Nat × List Nat)
    (h : checkOps fuel v cur ws = some res) : ValidRefute v := by
  induction fuel generalizing v cur ws res with
  | zero => simp [checkOps] at h
  | succ f ih =>
    unfold checkOps at h
    cases hc : Nat.beq cur 0
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      exact stepOp_sound v (cur % 1024) (cur / 1024) ws res (checkOps f) ih h
    · simp only [hc, ↓reduceIte] at h
      cases ws with
      | nil => cases h
      | cons w ws' =>
        exact stepOp_sound v (w % 1024) (w / 1024) ws' res (checkOps f) ih h

private theorem refute_of_checkOps (v : Vec32 Box) (ws : List Nat)
    (h : checkOpsOk 3000 v ws = true) : ValidRefute v := by
  unfold checkOpsOk at h
  cases hc : checkOps 3000 v 0 ws with
  | none => rw [hc] at h; cases h
  | some res => exact checkOps_sound 3000 v 0 ws res hc

private def cellBox (a b : Nat) : Box :=
  ⟨33 * a, min 160 (33 * a + 32), 32 * b, 32 * b + 31⟩

private def initBoxes (a0 b0 : Nat) : Vec32 Box :=
  initVec32 fun i =>
    if i == a0 * 5 + b0 then
      let b := cellBox a0 b0
      ⟨b.x0, b.x1 - 24, b.y0, b.y1 - 22⟩
    else if i == 25 then
      let b := cellBox a0 b0
      ⟨b.x0 + 24, b.x1, b.y0 + 22, b.y1⟩
    else if i < 25 then
      cellBox (i / 5) (i % 5)
    else ⟨0, 0, 0, 0⟩

private def init_0_0 : Vec32 Box := initBoxes 0 0

private def pre_0 : List Nat := [0x109462e83a]
private def st_0 : Vec32 Box := applyPre init_0_0 pre_0

private def st_1L : Vec32 Box := splitXL st_0 1
private def st_1R : Vec32 Box := splitXR st_0 1

private def st_2L : Vec32 Box := splitYL st_1L 6
private def st_2R : Vec32 Box := splitYR st_1L 6

private def leaf_3 : PLift (ValidRefute st_2L) :=
  ⟨refute_of_checkOps st_2L [
  0x66e403e99b36d0e, 0x36d9f6010003240, 0x4384ed54fad6d9b, 0x1ee59004ed6d00, 0xd6d0e13b55d6d0e, 0x36cdf601000984e, 0x902206017a3e99b, 0x6957a66e1f67cdf,
  0x67e4088180402e5, 0x66e40402c4b961f, 0xb96e98a6ca13b5b, 0x37d848a6ca88180, 0x2c0106dc03bb55, 0xd6a1f37d7a5ecdf, 0x1da1f3fd7a3b86e, 0x7022545d9bb1244,
  0xb12ca912e589640, 0x902c4b9421b2ae9, 0x45d7a5ed1b87cff, 0x87cdfb12e5ba6ca, 0xb1244ba6ca46dbc, 0xb290e1bb5a6f07c, 0x46dbc92917b96e9, 0x901c06847666d7b,
  0x486e545dbc1f0ff, 0x9299b6f240701a1, 0x90100b12e5685a5, 0xba6ca45d9b46e1f, 0x6f260901c0b12e5, 0x98521b96e9b291b, 0x45e616870a6f07c, 0xb95bc901c040306,
  0xc1b0a9299b985a1, 0x9121f602e5bae40, 0x895a592816896c4, 0xb96256961f90244, 0xbaee5c2a4a90244, 0x4ac49122587e40, 0xa19c687e60901c6, 0x25c761f008486c4,
  0x90286719a699c2d, 0xa19c669b2799e60, 0x719a6c9e6798240, 0xc9e67a326090286, 0x9826169686719a6, 0x6ec0da9da699e8c, 0x37e40602616982c, 0x40225696466999b,
  0x87cdf9824070180, 0x36d0098644894fa, 0x69646698fad6d9b, 0x79828d6b5b36d00, 0x785a14850170942, 0x66cdb901c060100, 0x48501509a5d6dbb, 0x37e4070180401a1,
  0x3eb5b66cdb6f11d, 0x79d00685a543b5a, 0x9121f0a820a0a02, 0xb1229056caba6c4, 0x92ae5696e992640, 0xb2ae592640696ca, 0x8942bc2a40ba629, 0x895a58a6ca92830,
  0x60100b1244612e5, 0x612e5895a587e40, 0x87e4060100b1244, 0x611a58a6ca9297b, 0xa332bc1b0a3fd00, 0xcac0cc9ea779f4c, 0x7018040306c9f0a, 0x9872bd328c66e1f,
  0xa9de7d328cab5c0, 0xab66178706a1b27, 0xc1a86c9ea779f2b, 0xcaeebd328ca0a02, 0x70b27a9e6779e08, 0xc2acad330cab602, 0x78602c1a86d2208, 0xa9e088a72bbaead,
  0xd330ca3202a8f27, 0x913488230ab2a4a, 0x82229caeebab6a3, 0xc9ea799de7d2288, 0xd330ca332d78e25, 0x69a6779f48b2a4a, 0xab682809c2c1a86, 0xb96a78a6ebc332d,
  0x92a6090100986a3, 0x895a5c1a86a230a, 0x99e4abad9b912e5, 0x69b27c2b2b981a5, 0x87e407018069706, 0x912e58972bd328c, 0xc2a4ad328cab640, 0xab6e569727a9de7,
  0xa31c0c9ea7c2b2b, 0x79f4cab748caf4c, 0x809c2d2208ab6a7, 0xc1a8601f48a8e08, 0xa32a3c9ea7cae02, 0x79f2dab7488234c, 0xd22888234cc32a7, 0x79eebab682809c2,
  0xa3261a8de3c9e67, 0xc1a8669a88c2a4a, 0x98261696679adc2, 0xc9ea7cae02c1a86, 0xab7488234ca32a3, 0x8234cc32a779f2d, 0xab682809c2d2288, 0xa8de3c9e6779eeb,
  0x69a88c2a4aa3261, 0x696679adc2c1a86, 0x701006964a98261, 0x98705b95a566e40, 0x6964a66e4070100, 0x901c040261c16e5, 0x987059964acad9b, 0x9128ca1b2ba3260,
  0x4024ac16e569640, 0x901c0cad9bc15c0, 0x92b2b98705b95a5, 0xb95a5901c040306, 0xc1a4acad9b98705, 0xd6e61c168c70100, 0xc1a86c9de7cac6e, 0xa3076c9de7cae8c,
  0x3eb5b36c0725de7, 0x1b84ed6d9b1bb55, 0x66d0e1bb5525c76, 0x25d001b84e1db5b, 0x1f10ed547646d17, 0x45c7846cfc45c97, 0xa09e766d0078686, 0xc1a86c9e67981c0,
  0xa3282c9de7cade1, 0xcaf0cc9e86c9e67, 0x37cee401a699e8c, 0x6ed9b87d7a3e8db, 0x9018040261b1244, 0x87cdfb962569ae9, 0x90180b1244b299b, 0xb96c5895a5ba57a,
  0x902448a70a92a1f, 0xc32e5c1b2b9ae60, 0x785c670261786eb, 0x99de7a0b0691a61, 0x6862570b0691a25, 0x60282c19c6985e1, 0xb124487de179e40, 0xb2a6168625ba5c2,
  0x602c4c1a4671b0a, 0x87ee5896e9bae40, 0xba6c49130ab2a4a, 0x9130ab2a4ab9625, 0xc2a4ab95a5ba6c4, 0x401a1b95a5901c0, 0x66da1b95a5901c0, 0xc1a8671a60901c0,
  0xc1a67c2aeb986e5, 0x6f2617852146dbc, 0x9852170261685c2, 0x99625c1a466f1c6, 0xb1244896eb87e40, 0xb2ac4996e9c2aca, 0xb2a4abaf06ba70a, 0x99625cae6b8a70a,
  0xc1a8691ae9b1244, 0xc2aca92aeb99625, 0xb2b2b9aec4c1a86, 0xc1a86c2a4aba629, 0x995a5caeeb9aec4, 0xc1a86919c6c2aca, 0xb9625cae6b901c0, 0x9128671a4ad328c,
  0x99625696e98a6c4, 0x7018061286c2aca, 0x87de1b9625cae40, 0x61010b1184d328c, 0x6119b5ee1f67cff, 0x66d7b87cff90100, 0x9824040184b95a5, 0x89706c297b87cff,
  0x66cff90244612e5, 0x91225719a592aeb, 0xb9665696e9902c4, 0xc1a8671b0ab2a4a, 0x8a72b9ae4070100, 0xd328c36de1895a5, 0x70100b1184a19c6, 0xa332bc28db786e9,
  0x92aeb9ac3179f4c, 0x69706a19c68a6ca, 0x401e1b1184b9665, 0xbae6b9824070180, 0xc9ea779e29c2aca, 0xa0a0261225c1a86, 0x79f2ba317b981e1, 0x70984a1b27a9e67,
  0x79f4ca30ffa0a02, 0x70aa3a1b27a9e67, 0x79f48822ad78682, 0xd3202a1b27a9e67, 0x70aa378ea7d2208, 0x685c278e08ab602, 0x66da16964070100, 0x6942679e8c7872b,
  0x701e136cdf60100, 0x98240701e1685c2, 0xc9de79aee5c1a86, 0xa332779e82a1a8c, 0x901c0785a179dc2, 0x686e569706a1a60, 0xc9de7c2b2bbae6b, 0xa1b2b9af0ca3260,
  0x66d0ed544ea3282, 0x13b55d6d0013b5b, 0x4004ed6d9b43b55, 0xd6d00d6d9b43b55
] (by decide +kernel)⟩

private def pre_4 : List Nat := [0x308e7]
private def st_4 : Vec32 Box := applyPre st_2R pre_4

private def st_5L : Vec32 Box := splitYL st_4 5
private def st_5R : Vec32 Box := splitYR st_4 5

private def st_6L : Vec32 Box := splitYL st_5L 22
private def st_6R : Vec32 Box := splitYR st_5L 22

private def pre_7 : List Nat := [0xa5ab7]
private def st_7 : Vec32 Box := applyPre st_6L pre_7

private def st_8L : Vec32 Box := splitYL st_7 11
private def st_8R : Vec32 Box := splitYR st_7 11

private def pre_9 : List Nat := [0x1eb5194c]
private def st_9 : Vec32 Box := applyPre st_8L pre_9

private def st_10L : Vec32 Box := splitXL st_9 15
private def st_10R : Vec32 Box := splitXR st_9 15

private def leaf_11 : PLift (ValidRefute st_10L) :=
  ⟨refute_of_checkOps st_10L [
  0x6121f5e8df60184, 0x5e91b37d00911a4, 0x500911a46121f, 0x3b86ed697a37cee, 0x1d97a911a46121f, 0x46e1f37d00894f6, 0x3b86ed6a4469184, 0x92e1f37d00c1625,
  0x3b86e1db5a91184, 0x92e1f37f058950e, 0x1b876d691b91184, 0x1f0df715a5438ee, 0x1f1004851725d3c, 0x4386e1db5a46d3c, 0x45c9715d1b4f07c, 0x45d3846d3c3f07c,
  0x25c574f07c27476, 0x37cee138571e09d, 0x5ea1f3bb55d697a, 0x8961f91184
] (by decide +kernel)⟩

private def pre_12 : List Nat := [0x290]
private def st_12 : Vec32 Box := applyPre st_10R pre_12

private def st_13L : Vec32 Box := splitYL st_12 16
private def st_13R : Vec32 Box := splitYR st_12 16

private def leaf_14 : PLift (ValidRefute st_13L) :=
  ⟨refute_of_checkOps st_13L [
  0x902c4b96256964a, 0xb2ac4b96258a6ca, 0x895a5046c461229, 0x601845e91b60100, 0x60184438075e8df, 0x3b84ed557ad6cdf, 0x87cee1397ad6d0e, 0x37ec4610eed557a,
  0x1ac487ec45ea1f, 0xd697a87d84614ee, 0x6163f87d9fb110e, 0xb299b902c4b95a5, 0x87d9f602e589629, 0x614ee601848a6ca, 0x401848fd7a37d84, 0x5e99b46cfc37d80,
  0x66cfc37e4060100, 0x90180402e58957a, 0xb124461225b2a1f, 0x895a58a59b67cdf, 0x90180400e091184, 0x438eed697a67cdf, 0x37d8040184895a5, 0x60244b9625d6b5b,
  0x612e5696ca9297a, 0x40225ba62937ec4, 0x37e446117a37d80, 0x601006964ab951b, 0x87cee1bb5a5e8df, 0x4011b67cdf3d984, 0x37d0e3bb5a5e980, 0x3bb5a5e98446e1f,
  0x6010087d9f37d0e, 0x6010e3bb5a66d1b, 0x6119b3f21f67cdf, 0x37d80
] (by decide +kernel)⟩

private def pre_15 : List Nat := [0x231]
private def st_15 : Vec32 Box := applyPre st_13R pre_15

private def st_16L : Vec32 Box := splitXL st_15 1
private def st_16R : Vec32 Box := splitXR st_15 1

private def st_17L : Vec32 Box := splitYL st_16L 2
private def st_17R : Vec32 Box := splitYR st_16L 2

private def leaf_18 : PLift (ValidRefute st_17L) :=
  ⟨refute_of_checkOps st_17L [
  0x4f11b45cf71d857, 0x1d85746d3c1f008, 0x15d3c1f0ee1bb56, 0x474ee1bb561d917, 0xd591715d7a3f07c, 0x6017a66cfc438ee, 0x919c69ac2c985bc, 0x98665919c698665,
  0x48665715a5919c6, 0x7191b985bc3f100, 0x5e8df6000ba19bc, 0x1d91b438ee1bb5a, 0x6f0fc45cf715c7c, 0x37d80684eed599b, 0x66d1b1d8f715c1d, 0x6019b46cfc600f7,
  0x8959b6f19f901c0, 0x7018040261c16e5, 0xb9625b2aeb67e40, 0x87e4070261b1305, 0x89646ba70ab2aeb, 0xc2acabaec4c16e5, 0xc2a4a9aee5ba629, 0x895a5c1a4671a6b,
  0x485846964ab9665, 0xb9665901c060100, 0x6f0fc67e6148705, 0x919c6c2aeb66c7b, 0x9acf71ee4040261, 0x1f02266da591a4a, 0x46d0e13b5615cfc, 0x1b84e06b55d6cfc,
  0x3dc574386ed5476, 0x66dbc3f07c1d917, 0x3bb561d9173dc57, 0x771bc3f07c60261, 0x3bb561d91715d9b, 0x701809864168682, 0x66ddc6f07c67cdf, 0x99ceed591715d7a,
  0x905a1a0a25a1a46, 0x87d9f37dc060261, 0x6964671a675e9bc, 0x2cee601a161225, 0x1d8ee1bb5a37d80, 0x1bb5a37d8066cf7, 0x6f0fc45cf71d8ee, 0x1bb5a37d809859b,
  0x45d801d99b438ee, 0x37d8066e616f0fc, 0x438ee1bb5a5e99f, 0x98517701801d99b, 0x702616f0fc67cdf, 0x9850e1bb5a5e99b, 0x66dc09859f70180, 0x7191715dc098476,
  0x82c487c761f121, 0x901c06019b43821, 0x7010087d9f37e61, 0xc16e58950ed6a40, 0x602c4b2aeb66e61, 0x87d9fc16e589640, 0x402e4b130ab2aeb, 0xb9625ba6ca901c0,
  0xc2acabad9b98705, 0xc2a40b124491ae9, 0xc2acabaf05b9625, 0xc2a4aba6299aec4, 0x996259ae44919c6, 0x611c6b2a4ac16e5, 0x486e5696e98a6c4, 0xb92c49130a92a1f,
  0xc1665ba66b6f240, 0xbaf0691b0abae61, 0x3f18066d1b3de4a, 0x37c2537d8066cdf, 0x46cf71d86ed6a1f, 0x901c066cfc9019b, 0x6f19f37d8009a61, 0x701809846ed699b,
  0x1da407026167e40, 0x66d1bc18f798706, 0xb96256f0fc90180, 0x91aca66e1f67e61, 0xbae4070180b1306, 0xb2a1f67e61b9625, 0xbae40702c4c1a46, 0xc2aca986e599625,
  0xba629baec4c1a46, 0x6130ab2a4ab9625, 0x696e98a66bb1244, 0x91b0a92a1fb9665, 0xb92c4911a461306, 0x896e9b2a4abae40, 0x901c0402298aa1f, 0x98705b962566dbc,
  0x919c6b2aeb901c0, 0xb12e59962569706, 0xba629c2acabae61, 0x90244612e589706, 0x896e9c2aca92aeb, 0x8aaeb87ec4612e5, 0xb119b87d9f8a6ca, 0xc16e5901c060100,
  0xb2a2abad9b67e61, 0xc16e58964060306, 0xb2a2abae1fb1184, 0x1bb5a5e8df3ba29, 0x3dd801d99b438ee, 0x5e98066cfc37d17, 0xdf3bb5a
] (by decide +kernel)⟩

private def pre_19 : List Nat := [0x63]
private def st_19 : Vec32 Box := applyPre st_17R pre_19

private def st_20L : Vec32 Box := splitXL st_19 11
private def st_20R : Vec32 Box := splitXR st_19 11

private def leaf_21 : PLift (ValidRefute st_20L) :=
  ⟨refute_of_checkOps st_20L [
  0xd6d004382146d00, 0x4f07c45d1b43b55, 0xd575b46dbc3f022, 0xd6d1b6f0fc4384e, 0x46dbc3f2614384e, 0x46dbc3f26143b55, 0x906e5919bc98641, 0x575174f07c7164a,
  0x15d3c1f1c04840d, 0x3d8573f07c57521, 0x709420395d4f11b, 0x4f0fc4749d401e1, 0x4749d4854225d1b, 0x1e1bc4f0fc1f15d, 0x3f07c5751d48538, 0x4753e485176f13c,
  0x4f11b3f100a08fc, 0x1d89715c782701e, 0x15d38460781bb56, 0x2711d1bb561d897, 0x4e09d3d8571e0fc, 0x6019b46d0043821, 0x847615c7c4753c, 0xd557ad6d9b4010e,
  0x66cdf6010e3b84e, 0x5e8df600ee13b5b, 0xd6d9b5e90e3bb55, 0x3bb555e9803b84e, 0x3b84e5eb5b66d0e, 0x438eed557a37d80, 0x600ee1397ad6d9b, 0x66d0e3bb555e8df,
  0x600ee13b5a5eb5b, 0x438eed575a5e8df, 0x66d1b3f1805e99b, 0x2707c67cdf6017a, 0x15c7867d804019b, 0x3b84ed6d9b46d00, 0x3b86ed54571f180, 0xd58575e8eed5876,
  0x40356d68df3b86e, 0x66d1b3f11d4f11b, 0x509bc90180785bb, 0xa0942a199f985e1, 0xa0a65c9ddd90100, 0xa313ca1b2799d1b, 0x71a6b0b261775e7, 0x6964671a6199646,
  0x1f100509e1485c5, 0x5085746ddd4f0fc, 0x709dd784f64f1c2, 0xd6cfc1f12171a61, 0x3bb553d8ee13857, 0x3b84ed575b40001, 0xd559a3b84ed6d0e, 0x6959a90100438ee,
  0xd6d001384ed6d00, 0x79e8c0b68643b55, 0x79f06a1a6798667, 0x3f07c4740827542, 0x3d91725c5746d3c, 0x4e07846d3c3f09d, 0x7719b3f11d3d857, 0x99e827753850897,
  0xa1a67a09e7c1a86, 0xc1a8699de79af06, 0xc1a8699de79ae82, 0xa2a7c1a679ae82, 0x50922039c2771c2, 0x15d1b4f0fc1f09d, 0x3d8974e13c27497, 0x3f07c400224e09d,
  0x6019b3f0f645d1b, 0x775c27713c47522, 0x78682989c2905c2, 0xa0ae58970691a41, 0x91ac4c9e67b2aeb, 0xb12cab9625baf06, 0xb970609f0aba629, 0xbaf05b9625b2a41,
  0xcaec4ba629c2aca, 0xb95c5cae6bc2a4a, 0xba6eb6870691aca, 0xc2aca92980b9625, 0x8a72b9acdfb1184, 0x5eae599625716e9, 0xc1a8691b0a92a8c, 0xbae6b37da1b1184,
  0x895c5c9e678a72b, 0xc2acaa317a37d80, 0x87cdf68584c1a46, 0xb9625c9f2bbae6b, 0xd6a1f37d80b1184, 0x8a70ab2a4aa30ee, 0x37ec461286919e6, 0xc9e67caceed697a,
  0xa321f98a65895c5, 0x686c4c1a86919e6, 0xb962579eeb9ade1, 0x91a67b2a4a60282, 0x8962987cdfb1184, 0x5ea1f37ec4612e5, 0x786e5c19848a6ca, 0xba6eba0b06b2a61,
  0x91b0ab2a4ac9e67, 0x89727cae6bc1a86, 0x71b0ab2a4aa32e5, 0xba629caeebb1246, 0x985e1b9625c9de7, 0xc1a86c2aca92a8c, 0x8a6eb9ae8270ac4, 0xb96658966779ee9,
  0xc2aca92a61905e1, 0xb966589706919c6, 0x92aeb9adc2b1184, 0xc19c6ba629c2aca, 0x9acdf905a161225, 0xb12e58964671b0a, 0xb2aeb5e8df601a1, 0x87d9f37d8061229,
  0x5e8df601843bb5a, 0x276828094279e1f, 0x2e09da0a0225ddd, 0x8e82809dd57538, 0x25d386f13c4749d, 0x6f13c7751d27661, 0x7751d98641a0938, 0xa0ae589706919bc,
  0xc9e67b2aeb98641, 0xb1305b9625c1a46, 0x92ae5ba70ab2aeb, 0x92b2b9aee9c2aca, 0x91b2b9aee59970a, 0xc2a4abaee5c1a86, 0x9aee5c1a46c9e67, 0x919c6c2a4acaeeb,
  0x9ae8cb966571706, 0x485c5a19c692b2b, 0x5092171a67a3261, 0x2e28225ddd5749d, 0xa2208ab42ec9832, 0x8215da8d63c9ea7, 0x58f27a9e6779e88, 0xa9e67a22082faa3,
  0x2fa0250963c1b27, 0x5749d2faa358dfe, 0xc9ea799de72e288, 0x7fa02c1a089b159, 0x71b0cc9e67a22a3, 0x58c247164bc1a46, 0x7755d275fe4f8be, 0x80942a8d634e0b8,
  0x7755d275fe4f8be, 0xa8d63821382e159, 0x275fe4f8be80942, 0x4f963821385655d, 0x71a6779e8c9b018, 0x9860250b06a1a46, 0xc9b06a1a4671a67, 0xa309d985c2a8d63,
  0xc9b06719e78234c, 0xbaf4cc328c7fa41, 0x50aa358ee5895e7, 0x276c4b2a4abae02, 0xb12e58964601e29, 0x896e98a70ab2a4a, 0xb2a4abaec4b9665, 0xc9b06a1a468a70a,
  0xa326cb1184b9625, 0xb2a4acaeebd330c, 0x896a779ee98a70a, 0xd328c9b2ad61265, 0xa9de7d2208c2b2b, 0x89726c1a86919c6, 0xa32ad80942b12e5, 0x79e088a64acaf4c,
  0x80942a8d63612a7, 0x8234ca309d905a1, 0x58ec4b962579f48, 0x7f8be37d8050aa3, 0x8a70ab2aad2e09d, 0x612a799de7a2208, 0xa0a0250aa378d63, 0x4749d7f93e2f8df,
  0xcad0e4e0b8d69dd, 0x58e86a9e67a2208, 0x4f8bea0a02509e3, 0x4e099771dd4749d, 0x5092278de7a228c, 0xb12e5896463f11d, 0xc2aca9299b46cfc, 0xb12e599625ba629,
  0x66d1b3f1c060100, 0x71a29c2aca92aeb, 0x612e589726c1a46, 0x60100985a1486c4, 0xbaf0c9b19b67dc0, 0x919c68a6ca92b2b, 0x485016126589726, 0x3f19f70180985a1,
  0x71411685c69b19b, 0x1f1217080dc1a61, 0xa09c27749d4e097, 0x612290aacabac31, 0x94df6117a37d80, 0x1bb5a5e8df610ee, 0x4386ed68df438ee, 0x15d3c3f07c1d91b,
  0x46cfc2747645c97, 0x4009715d381e19b, 0x7099b4f0fc7751d, 0x4f0fc1f11b48500, 0x3f10025c5766d1d, 0x3f10045d9b1d878, 0x5e99f37d803bb5b, 0xd6d216121f70100,
  0x4f07c67cdf3b84e, 0x25f5a5e9c060100, 0x37d21438ee13b55, 0x474ee13938d6d1b, 0xb2ae4d575ad6cfc, 0xb92ca8aaebc2ae9, 0x99eebc1a869af0a, 0xbae6bc1a46c2aca,
  0x8962991aca8aae9, 0xa3261c1a67cae6b, 0xa3306cae6bd330c, 0x8220250aad79f4c, 0xa8de37f89da8d63, 0xa2208a8d63809c2, 0x58ea799de77f93e, 0x7755d4749da8de3,
  0x4fa82809c250b06, 0x78ea799e6b4e13c, 0xa21dd4749d98521, 0x1f28270b06a1a46, 0x99e6b1e1bc4f0fc, 0x15d1b47661485c5, 0x985c53d8fc485c6, 0x9af0c9b326c19c6,
  0xc16e5897269ae61, 0xba70ab2b2bbaec4, 0xcaf0ab2b2bbaf0c, 0xbaf05b95c604a8c, 0xbaf0ca330ab2b2b, 0x99f0aa32e9b2b2b, 0xb962591a6171b2b, 0xcaf0aba6c4b2b05,
  0xb9625919c699e8c, 0xb128691aca92a61, 0x92ae589667ba629, 0x8a72bb124671b0a, 0xb2a4aa3261b9625, 0xcaeebb1306a1a46, 0xc32e589667ba629, 0xc1a4671b0ab2a4a,
  0x89629bae6b92ec4, 0xbaec4c1aca98665, 0xb96658970691ae9, 0xc2aca92b2bbaec4, 0xbae6bc32e5c1ae9, 0x79f48d328c9964a, 0xd32ad80942c9ea7, 0x5749d80aa358e08,
  0x4f8bea8d63d2208, 0xa8de3d21382e1fe, 0xd22887755d274be, 0xcb4b87fa8280942, 0x78d63c9ea799de7, 0xd328c5655d276a3, 0x80942c1b48a2208, 0xab5382e1fe4f8be,
  0xa8d63a9e6779f2d, 0x564997755d4749d, 0x50b06d22888234c, 0x7f93e2fa82809c2, 0x99de7cb6ad2e13c, 0x27661a8de358f27, 0xa3159265dd5751d, 0x809c250b06a2208,
  0x2e13c7f93e2fa82, 0x58ea799de79ad38, 0x7755d47661a8de3, 0xa0a0248b06a1959, 0x79e6b7713c7f93e, 0xa0a0248aa3a9e67, 0xc1a8699e087711d, 0x267a226ba0aa3
] (by decide +kernel)⟩

private def leaf_22 : PLift (ValidRefute st_20R) :=
  ⟨refute_of_checkOps st_20R [
  0x6017a67cdf90180, 0xbae40c16e567e40, 0xb2aebc16e5896ca, 0x8964671a6b0b2c4, 0xb2aebb1305b9665, 0x612e571ae98a70a, 0x67cdfba70ab2a4a, 0xb9665895a5c2a4a,
  0xb96256964671980, 0x87d9f37d80b1184, 0x61265895a58a64a, 0xd68df70180986c4, 0x99625919c6ba4ee, 0x37e61b1184c16e5, 0x8a6ca92aeb5ea1f, 0xa82fa198489646,
  0xd6a1f37d8061229, 0xb924487d7a37cee, 0x8aaeb92c31baf05, 0xc2aca8aaebb9305, 0x8962992ec491225, 0x8aaeb05ae4cae6b, 0x602e4911846964a, 0xb96656964a67cdf,
  0x696468aaeb90305, 0x92a2abae40c16e5, 0x91184c16e5995a5, 0x60305b95a591980, 0x92a2abad9f37e40, 0x3bb5a90180b95a5, 0x8a8df60184b964a, 0x8aa1fb91845ea1f,
  0xac7c4840d0bee9, 0x8a640b12256964a, 0x91184c16e5896e9, 0x6962992aeb602c4, 0x601006959f37d84, 0x37d213b86ed69c0, 0x3d876d693c1f11b, 0x45c9715d0e3b86e,
  0x15d3c1f07646d3c, 0x70971d93c45c97, 0x1b86ed68eed586e, 0x4751725d3c1d91b, 0x92ddd785386f13c, 0x99de7a302dbaf05, 0xbae82c1665a1a46, 0x99f0aa328671b27,
  0xa3286919c6caf27, 0xa9f5b405c699667, 0x405c2509e60a012, 0x4f07c5091746de1, 0x438072753825c9d, 0x3b84ed5517d6d1b, 0x13b5b46ddc1f10e, 0x46ddc3f07c488ee,
  0x3b84ed54575eb5b, 0x46ddc3f0df4890e, 0x4890ed54f6d6b5b, 0x6ed1b4f0fc404fc, 0x4f07c275e145c97, 0x40497275c250938, 0x475c04e078275a1, 0x785a1484976ed1b,
  0x275c05093c3f07c, 0x7852125d3c3f11d, 0x4f1c2508781f1dd, 0x7751d275e168501, 0xd6dbb46cfc1f142, 0x4f07c6852113878, 0x43b553f11d70117, 0x13b5b6ecfc48501,
  0x809e713b5b4050e, 0x80aa3822ad0ba82, 0x80a08a9de7d2288, 0xc9ea7d2288a8e82, 0xa3327a9de7a228c, 0xa9de7a0a02a2208, 0x80b48a228ca8f27, 0xa32a3c9ea799de7,
  0x80a86d22888234c, 0xd328ca8f27a9ead, 0x3412c9f2dd2288, 0x3f10e01c571f121, 0x13b553d917d6d1b, 0xd6dbb46dbc3f10e, 0xd6cfc485014384e, 0x71a61485bb43b55,
  0x6ec7c15d214047c, 0x505217189798476, 0x6019b505bc3f07c, 0x486407199f99640, 0x505bc3f07c98541, 0x90100a094266de1, 0x1f14246e6579c9d, 0x27661505216f0fc,
  0x27640401c625d9b, 0x50521695bc3f07c, 0x9010025d3866d1b, 0x46da51e0fc1f09d, 0x405c63f10045d9b, 0x46d9f70180985a1, 0x985a14850171917, 0x4384ed6d1b3f1c0,
  0x13b5b3f121405c6, 0xbaec4c166589646, 0xa332bc9f0aa1ae9, 0xc9ea799de7ab74c, 0x896a780a8691a08, 0x8ab2bbaf05b9665, 0xcae8cb1208c2aca, 0xa9e6779f0aba6ca,
  0xa3202a1a08caf27, 0x895a5c1a46a8ea7, 0x91ae9bae40b1265, 0x902c49962569686, 0x91a67ba629c2a4a, 0x61265895a5c1a86, 0xbae6b70180402c4, 0xa1a4679e29c2aca,
  0x401e14858469706, 0x79e6b46d9f70180, 0x70942995a5a1a46, 0x3f07c7010078521, 0x48542a19e746d3c, 0x4f07c7751d275e1, 0x702612754279c97, 0xbae6178706a19c6,
  0x9962592aebc1a46, 0x9af0a92ae9b1286, 0xa1a4671a656972b, 0x996256964070306, 0x8a6c491286919e1, 0xa1b0a92a65896e9, 0xbae6bb124461306, 0x67cdf995a58a72b,
  0xa1a4671b0ab2a8c, 0x6972b901c060184, 0x37e6178521b9625, 0x6130671a8c87d9f, 0x9962970100b1244, 0x6128646cdf78521, 0xac9d508df79c7c, 0xb1184b96256964a,
  0x1f21f37e4040121, 0x8a4ee1bb5a46d3c, 0x602c491184b9625, 0x4f07c2761f67cdf, 0x3b86e45c97d697a, 0x995a5ba629b290e, 0x37e4070100612e5, 0x9290e1b876d689d,
  0x995a5c1a8671b0a, 0x25d1b4026178521, 0xa19c679e6b1d917, 0x3f07c78521a0942, 0x25c574e07846d3c, 0x509e71bb561d917, 0x994571e07c4749d, 0x25c9da193c1f121,
  0x5e8ee00c9d509e7, 0x1bb56d68df15c78, 0x45d7a3b86ed68ee, 0x4e06ed689d37d37, 0x509dc4f07c46cf6, 0x8a52279d1777682, 0x8a64ab1244896e9, 0x92f0a92aebc16e9,
  0x8a640602c4895a5, 0x91184bae4bc1625, 0x67e2569629b2ac4, 0xba629601848a61f, 0xc2aca92ac4b9625, 0xc2a4abad84ba629, 0x6964b67d84895a5
] (by decide +kernel)⟩

private def leaf_23 : PLift (ValidRefute st_16R) :=
  ⟨refute_of_checkOps st_16R [
  0x6009766cf61d86e, 0x1381a5e8df094b8, 0x1d86ed57561d86e, 0x5e8df3bb5b3f117, 0x2e0971d8ee1bb5a, 0x6f0fc4599b3f022, 0x15c7c9012166d1b, 0x46d0e3bb563d876,
  0x5e99b3f07c9019b, 0x67e4060305b9625, 0xb9625b2aeb15d9b, 0x67e4060100b1305, 0xbacee1bb561da1f, 0x902c4c16e5896ca, 0xba70ab2aeb46e1f, 0x1f05cb1305b9625,
  0x8a70ab2a4a1d97a, 0x928eed585787ee9, 0xb9184c16e58970a, 0x4f07c37d848aaeb, 0x13b563d87645c57, 0x78b85e89766cee, 0x45c9715d381e09d, 0x4f07c274ee1bb56,
  0xd587625c574e078, 0x15c78d689d3b86e, 0x612290a82f2e356, 0x8aa1fb92c48a816, 0xba62abaee48a70a, 0x3b86ed58571f01d, 0x242f08002d5b5a, 0x5753745c971e09d,
  0x5659b2fa616f0fc, 0x7011766d1b43821, 0xc1665895bc1f240, 0x9130691aeb15e61, 0x896e9baceed5ac4, 0xbad7ab1306c2a65, 0x70100b130a87d9f, 0x9870599625ba640,
  0xc1a46c2a4abad9b, 0x92aeb90180b1244, 0x87f05b9625c2aca, 0x2e11b8a6ca8aaeb, 0x46dbc3f07c3d917, 0x15ddc2fa615659b, 0x7f9593bb562e097, 0x70828ba6c487d7a,
  0xc9e4178682709dc, 0xbae8298b0599625, 0x91306a1a46c9e67, 0x89706c2a4abaec4, 0xc1a86c2b2bbae65, 0xba70acaeeb9aec4, 0xc2a4acae6ba3327, 0xcaeeb9af06a1a46,
  0xa3265c1a46c9e67, 0x79b0a92b2bbae6b, 0x9ae8c99706a1a46, 0xa19e6c9e6779f2b, 0x79e6ba328298b06, 0x58ddd7fa0279a67, 0xa8dfe2f96380aa3, 0xbae6b9870699c2d,
  0xbae6bc1b0abaf06, 0xc1a86919c69af0a, 0x9ae619970691a67, 0xa0aa3a9de769646, 0x566082faa7a215d, 0x7f93e2faa378d63, 0x82099575fe80aa3, 0x574b81e13e2f963,
  0x4f93745c9756499, 0x7747d1e13c4747d, 0x5753e0915d2753c, 0x45cb81e0992f89e, 0x4f13e2f95d4753c, 0xb11848a42a5655d, 0x1b84ed697a87cdf, 0x92876b921f612e9,
  0x985bc4f0fc45f0a, 0xbadbc3f30666d1d, 0xbae40c1b0a66e61, 0xc2aeb9af06c2a65, 0x9af06c2aeb9af06, 0x66d1b3f19f43801, 0x986656f24070117, 0x45d9b46cfc67d0e,
  0xb261995bc901c0, 0x91aeb9130691a6b, 0xa1aebb930699625, 0xa9e8cc9e82a202e, 0xa9e6779e8cc9e88, 0xa9e6779e82a1a88, 0x79e82a1a88a3327, 0xa1a88a3327a9e67,
  0xab748822a799de7, 0xa9e6779e88822a3, 0x50e02509e6821e8, 0x3d8571f12103411, 0x1f35a485bb3bb56, 0x1bb5a3bb5615c02, 0x785c53bb5615c6e, 0x7868270b0677661,
  0xc9e67c2a2aa0aeb, 0x8aaebb9244c1a86, 0xb9244cae6b7170a, 0x709c5c19c6985e1, 0x985e1c9e67bae82, 0x50b06a19c6c2a2a, 0x99de7caeeb9ae82, 0x77661486e491327,
  0x71706a19c6c2a8c, 0xcae6b4f28270942, 0x985e14872799de7, 0xc1a86919c6a31dd, 0xc9de7cad3ca0942, 0x89682a31dd785c5, 0xbae4b87ec491305, 0x8aaebb9305996e9,
  0x1f0df48584895c6, 0xb12e98a46e15f5a, 0xc2a4abaee9c2a4a, 0x919c6995a59ae4b, 0x15c9d4f07c485a5, 0xb121f5e8eed5938, 0x919c69ae4bc2ae9, 0x15c9d4f07c485a5,
  0x5e99b3bb563d938, 0x46cfc701000321f, 0x1f100484f645d9b, 0x6010066d1b4f0fc, 0x66d1b4f0fc1f09d, 0x4010e3b91725f5b, 0x46d3c2759f37d80, 0xd6cfc475004e19b,
  0x895a567e406975a, 0x6964b9130589640, 0x1b8eed5b5a37cee, 0xd5b5a3b86ed5857, 0xc2a4a87ec4ba629, 0x911a487ec461229, 0xc2a4aba665b2ae4, 0xb2a65696eb9ae4b,
  0xbae40895a5c1a46, 0x67ecab1225ba629, 0x5e99f37d805e99b, 0x67d804018487d9f, 0x3f1804019b46c5b, 0x19b67cf6
] (by decide +kernel)⟩

private def pre_24 : List Nat := [0x59ce7630cc]
private def st_24 : Vec32 Box := applyPre st_8R pre_24

private def st_25L : Vec32 Box := splitXL st_24 12
private def st_25R : Vec32 Box := splitXR st_24 12

private def leaf_26 : PLift (ValidRefute st_25L) :=
  ⟨refute_of_checkOps st_25L [
  0x15c7c1d91b1f121, 0x3f07c4380725c76, 0xd54f645f5b46c5b, 0xd6d1b3f07c4384e, 0x3f07c4384e1d857, 0x1d91715f5b46c5b, 0xd575b46d0e13b55, 0x43b55d6d1b4384e,
  0x1f0571f11b3f07c, 0x1d85700ee59019b, 0x4f1e17094203897, 0x15c784f11d27542, 0x7751d2753845c97, 0x7749d4e0784f142, 0x484786f11725c57, 0x475e16f13c45c57,
  0x485bc3f1c2509dd, 0x6f13c3f11b4749d, 0x15c787749d48538, 0x685bc4f0fc45c97, 0x7099b46d1d985e1, 0x6f13c3f24070100, 0x27661785a1486e5, 0x601005099b46ddd,
  0x6f13c3f07c901c0, 0x985e168521b9538, 0x5091725d1b7749d, 0x4f07c901c0601c2, 0x47661686e51e1bc, 0x13b563f24060057, 0x87c765eae53b86e, 0x87d7a3b84ed5857,
  0x60355d6cfc43807, 0x37e406017a66cdf, 0xb1244b96255ea1f, 0xb9665896e9b2a1f, 0x995a5ba6cab1244, 0x985a1b9640702e5, 0xa0a4b9030691a4a, 0x982e5c1a469ac2c,
  0x8970691aca92aeb, 0xc2aca92aebb9665, 0x99625c1a8691a29, 0xb2a4abae6bb12e5, 0x89706a1a468a70a, 0xb12868a6cab1265, 0x46dc060100b280c, 0x3f21f7852145d7a,
  0x68682b118446dbc, 0x60100a0b2766de1, 0xa1b2787e60901c0, 0xb1244612e589706, 0xb2b2b46cdf78521, 0x6f282995a5c9ee9, 0x785a1a1b27c297a, 0x87cdf9824070180,
  0x89706a1a46c9f2b, 0xa0ac491184b9665, 0xbae8c5e8df901e1, 0x79e29c2aca92b2b, 0x6126569706a1b27, 0x79f2b9ae8c87e82, 0xa09c291225a1b27, 0x6964679e8c981c0,
  0xa19a5699a5685c2, 0xa0a86c9e67a302d, 0x719a6c9e67a3261, 0x719a6c9e67a3286, 0xa31c04026148686, 0x48501a19c669a67, 0x69a6766cfc98100, 0x46dc060100032a7,
  0x3f2617852145d7a, 0x785a1a091b6f13c, 0x60100a099b4f261, 0x78521b955d901c0, 0x3f2828094246e61, 0x985e1685e76f13c, 0x6028280942c195d, 0x786e579eeb901c0,
  0x6860270942b289d, 0x90180c1a4627661, 0x5e93c00acab96eb, 0x5749d87c7625c57, 0x4e0b86f07c45c97, 0x918975749d985e1, 0x2e1fe809c250b06, 0x686a358ee5bad38,
  0x90180b295d4749d, 0x1e1bc4f0fc7f8be, 0x68521a8d63b94b8, 0xc191725d9b57661, 0x1f0be901c060100, 0xb96eb4e0b86f0fc, 0x46d5d274df985e1, 0x70942c1a46b2959,
  0x2e17a4f1fe2fa02, 0x686a378d63b96eb, 0xb29595751d2761f, 0x2fa4060282809c2, 0x99de72e0783f1fe, 0x686a378ee5896a7, 0x25d59d6e1f37e61, 0xc1a46a22083b84e,
  0x2fa406020270942, 0xa9e67bacb85e9fe, 0x686a378d63b9625, 0x438eed55595761f, 0xc1a46a230ab2a4a, 0x4fa40601c2b1244, 0xb962599ee9bae6b, 0xd6d1b4761f37da1,
  0x91aca928ee1397a, 0x37e40602c491184, 0x612258a57a3f21f, 0x4f06ed575ad6cdf, 0x2750ed57561d897, 0x46dbc1f11725d5d, 0x7755d275e14e0b8, 0x5091725d594f07c,
  0x4749d7f93e2fa02, 0x25d382e0784f15d, 0xb96402649d2f963, 0x901c0b95a59282b, 0x901c0401a109d21, 0x48501b95176ed1b, 0x402616851b6f261, 0x45c7c46ee5901c0,
  0x6964070261685bc, 0x70100985a1486e5, 0x406e5695bc1f240, 0xc291746e6168521, 0xc2a61b95bc901c0, 0xa0a02985e148706, 0x7854108e02c9de7, 0x66d1b4f0fc4749d,
  0x1f09d9028225d38, 0x45dbd695e71e13c, 0xa093c3f07c701e1, 0x66d1b6f51d78541, 0x47500685c279d17, 0x80942575e1508fc, 0x2760250b2779e82, 0x6f07c7852170828,
  0x1f1e14868270897, 0xa09c250b2779dbc, 0x79dbc1f1e148501, 0x48501a09c250b27, 0x25dbc1f09d785a1, 0x785a14068270b27, 0x45c974e11b27500, 0x275217094279e8c,
  0x8094279c781f11d, 0x2e09dc9c9727682, 0x2e15d2f80a57538, 0xa8d382e1fe2f897, 0xa8cb87f8be5649d, 0x80aa3c1aa79ac2c, 0x2fb06822eb57660, 0xa8f0a92b2bbadfe,
  0xa8dfeb95a5cad59, 0xcaeebc1a8698240, 0x8230a92b27a9de7, 0xc9f2b9ae8280942, 0x5749da8de3b95a5, 0x98142c1a86a228c, 0xcaeeb2e0787f93e, 0x78f06c9ea799de7,
  0x25c995751d276a3, 0xc1a888230aa3117, 0x6f13ea0a0270942, 0x78e6779e6b4e078, 0x709a645d1d78521, 0x98602a8ea7685bc, 0x79dfe2fa868215d, 0x8094282159a8ea7,
  0x78f27a9dfe4fa82, 0x50a888215d276a3, 0xa9cb81e1fe4fa02, 0x5751d276a378f27, 0x6f202a211725c99, 0xc9ea799d382e078, 0xa19c645d5927661, 0x486a3a9dbc7f8be,
  0x50a08a9de7a1a61, 0xa8de3c9e82809c2, 0x70a885751d27521, 0xc9e672e0786f13e, 0x7191725c9947661, 0x486671e1bc3f286, 0xc1a866991746e61, 0xc9e67badbc3f07c,
  0x45d1b9010098521, 0x69706a19c669a4a, 0xc2a4acaeeb6f2e5, 0x985e1b95a5c9e67, 0x69a4abaf0c901c0, 0x78c977f9a1709a5, 0x80942d22884e2a3, 0xc9ea779d5d27682,
  0xd2288820787faa3, 0x809c250aa378d63, 0xa9de7cb51725e82, 0x2752170942a8f27, 0xa30786f07c5751d, 0x7f9e14850170a08, 0x5096379d176f07c, 0x1f1e168521405c2,
  0x406027091746dbc, 0x4753e401e168521, 0x709e345d1b6f07c, 0xbae4b9030569521, 0x903056964ac16e5, 0x45c9792a4bc16e5, 0x4f07c46dbc4f0fc, 0x4f0fc45c9715c9d,
  0x46d1d1d9381e1bc, 0x1a16f117
] (by decide +kernel)⟩

private def leaf_27 : PLift (ValidRefute st_25R) :=
  ⟨refute_of_checkOps st_25R [
  0x9ac2c009e170261, 0x92aebb9625c1a46, 0xc19c6985c20a2ca, 0x70261685c2785a1, 0xb95a5c1a4671a40, 0x92aeb901c0785a1, 0x71a61785a1709a5, 0x7019b43821685c2,
  0x985a1b966589640, 0x9ae404030691b0a, 0x9299bb9665896eb, 0x702c4919c6c2aca, 0x9962569629bae40, 0xc2aca92a61686e5, 0x60100b1306919c6, 0x69629bae6b901c0,
  0x66e1f986e599625, 0x61306919c6c2aca, 0xbae4070180402c4, 0xb2a1f686e589629, 0x8a640602c491184, 0x37ee599625696e9, 0x9118471aca92a1f, 0x8a57a70180402c4,
  0xd6e1f37da1895a5, 0x601006110e3b84e, 0x46f55d6b5b37d7a, 0x15d1b1ed210753c, 0x4f0fc45cf74f076, 0x3f2407010066d1b, 0xb96658951b1ed3c, 0x15d3c7766168521,
  0x9018050b0691b0a, 0xb9665896eb9ac76, 0x919c6c2aca92917, 0x9962569629baec4, 0xb2a4a985a1486e5, 0x70180402c4c19c6, 0x696299ad3c3f240, 0x985e16852199625,
  0x919c666d1b7761f, 0x901c0401c250a44, 0x985e1486654f0fc, 0x485bc709c646d1d, 0x4f07c45c9746c7c, 0x702616852171827, 0x9185746d3c1f240, 0x4026168521995a5,
  0x3d8574f0fc1f1dd, 0x4f1dd70100509c6, 0x4850ed6d9b46c5b, 0x4f0fc77500785a1, 0x475423db5b46c5b, 0x46d3c1f121d6cfc, 0x8ddd275424f1dd, 0x4f0fc1f11d27521,
  0x3d91725d3866d1b, 0x46d3c3f1dd47500, 0x3f11d401424e19b, 0x1f1dd275215085b, 0x2753825c9d25d1b, 0x25e61785c20a1dd, 0x485c250a46719a6, 0x919c669938985e1,
  0x985e16852170942, 0x719a61f1dd27500, 0x785a1485c250a46, 0x1e11b1f09d40261, 0x69646719a625c57, 0x27500685c250922, 0x1e35b16cfc1f11d, 0x25ddd27542d5857,
  0x25d00031dd4e09d, 0x4010e085dd27538, 0x3b84ed575b66d1b, 0x3b84ed6d9b46d0e, 0x438eed557a90180, 0x67ec45ea1fb9625, 0x8962966d1b8fe1f, 0xb29bc602c4b9665,
  0xc1a4671ae98a70a, 0x92aeb9ae3f98644, 0x13b55d6d1b3f246, 0x3b84ed6dbc4f0ee, 0xc1a463bb555ea61, 0xd6c2187e255ea1f, 0xd6d1b3b84ed54f6, 0x3bb555e9bc3b84e,
  0xc1a465ea3f87e61, 0xbae3f87ec4b9625, 0xb966589629b2a4a, 0xc1a4671b0a92a44, 0x46c7b3f1c69ae65, 0x6f13c3b84ed575b, 0x5e89d984ee13b5b, 0x1e17a919c63bb55,
  0x4e1bc4f0fc25d21, 0x919c646ddd47661, 0x3bb5b985bc3f1c2, 0x901806857a61646, 0x89706918975ea60, 0x92aeb4e180b9665, 0x69706919c6c2aca, 0x9adddb12e599625,
  0x695c68a6ca92aeb, 0x6852170ac461225, 0x8a6ca9018040261, 0x61265895a5919c6, 0x60100985e168521, 0x46cfc87cdf901c0, 0x70a4461225695c6, 0x901804026168521,
  0x695c643b5a4f0df, 0x71b5b3f11d40121, 0x787067026178686, 0xc1a8671a67a302d, 0x68706719c770261, 0xa064070306a0661, 0xc1a616870671a67, 0x9af0699e81901c0,
  0x6866771e86919c6, 0x701a1c1a4671a61, 0x99dc7a05a59ae40, 0x99dc79adc0c1a86, 0xbae6b05ea7a0686, 0x9adc07870671b0a, 0x68706a19c6c2aeb, 0xa19c679e6b985e1,
  0x701e16868270b06, 0x70b06a19c699de7, 0x3b0699e6b98682, 0x1f11d0209d02542, 0x1d89715c7846d3c, 0x15c784f07c5749d, 0x1f15d2747645c97, 0x45c9715d382e078,
  0x4f0fc1f15d47476, 0x5749d3d8974e0b8, 0x1f1c045cb866d1b, 0x27661785384f0fc, 0x2e13c2f9c646d5d, 0xcbe565dd575e1, 0x15cb81e1dd701e1, 0x1bb563d87645c97,
  0x2e19b46cfc784ee, 0x3b86ed587625c57, 0x66d3c702828090e, 0x785a125d382e17a, 0x87e407018040261, 0x66d1b7755d4749d, 0x809c62e0785657a, 0x901c0601e168682,
  0x2e1594f0fc2fa1f, 0x7f9e1a0a0225c57, 0x3bb562e1597755d, 0xa0a0270aa358d0e, 0x99f48a21597f8be, 0x785a1a8d63c9ea7, 0x8217a66dfe2fa61, 0x71b27a9e67d2288,
  0x809c250aa378d63, 0x2fa1f901c060282, 0x99f48a22082653e, 0xb9625919c6c9ea7, 0x809c2a8de358ec4, 0x4f8be87e61785a1, 0xcb538565dd5749d, 0xd2229c2aca92b4c,
  0x58e44895a5c9b06, 0x785a1a09c2509e3, 0xcb5dd4fa4070261, 0x6964671a679af0c, 0x2e1dd701e1685c2, 0x66d1b3f1e13d917, 0x7853c1f1c0a0a02, 0x25c577755d27661,
  0x1e0bea0a0271917, 0x13b563d8764e0b8, 0x7755d475e14386e, 0x8091725c575659b, 0x4f0fc7fa4070282, 0x58d0e13b564e11b, 0x4f1dd575e1686a3, 0xa0a027094266dbc,
  0x901c040261785a1, 0xa9e6766d1b575fe, 0xa8de358ee5919c6, 0x985e168682809c2, 0x7755d475fe4fa40, 0xa2208929bc4f0fc, 0x78d636964671a67, 0x4753e401a170942,
  0x46cfc0884ed6cfc, 0x484fc43b553db5b, 0x355d985dc6f13c, 0x1f1dd701e168521, 0x48682808766f13c, 0x1f1dd5751d985e1, 0x809c225dbc4f0fc, 0x27661785a148682,
  0x1e19b3f07c7755d, 0x50963c9b0625c57, 0x7f9c0401a1a0a02, 0x275e1c9e6b3d876, 0x70202c989766d5d, 0x686a358d382e1fe, 0x709dd5751d275e1, 0x4f0fc1f1fea0a02,
  0xa8d63c9ea799c78, 0x25c5757661785a1, 0x2e1fe80b26c1a08, 0x276a358e6b1d938, 0xc9a8625ddd5751d, 0x4f0fc2fa82809c2, 0x99f4ca31382e1bc, 0x985e1686a3c9ea7,
  0xd22085659b7755d, 0x809c2c9b06a1aa7, 0x9af4ca31fe70282, 0xc9ea799f48a2208, 0xd328c985e1a8de3, 0xa1aa799f48a2208, 0xa226bab68278f06, 0xbae6bc9b0698667,
  0x7012171812c9aca, 0xc19c64f2614853c, 0x785219af4ca3326, 0xa0a02c9a8671a61, 0x775a1a9de7d313c, 0x70100a0a02d22ad, 0x4384ed6e61786a7, 0xd328280942c9a86,
  0x43b5546ddda9de7, 0x4f28280942822ad, 0x80942a9de7821dc, 0x79e888211b77682, 0xa3326c1a6b489e3, 0xc9ea7b2aadbaf4c, 0x696a7d3011ab748, 0x13b55d6d0003100,
  0x43807d544ed6d0e, 0x1d897d6d1b1ec5b, 0x46c7b7713c43b55, 0x5749da0a021d897, 0x25d382e1dc4f1dd, 0x7755da0a02c9ea7, 0xa0a02c9ea7820b8, 0x5760200d63c9e08,
  0x58c7625c571e13c, 0x25d382e15d276a3, 0x7755d7f8bed2208, 0xa0a02a8de358cb8, 0x82159265fe4f8be, 0xa8d63c9ea7d2288, 0x5749d7f93e2fa82, 0xd328c4e159265dd,
  0x78f27a9e67d2288, 0xab5dd7fa8280aa3, 0x99f48a2208d332d, 0xa0aa378f06a1aa7, 0x57602c1a67a22ad, 0x276a358c971ed3c, 0x7f8be821382e15d, 0x78d632e1597755d,
  0x265fe4f8be80aa3, 0x2753e2f96382159, 0x1e07b3dc971e099, 0x809dc4f1c066d1b, 0xa9ddd575a148682, 0x8213c3f28280b27, 0xd6d9b46d5d58f27, 0xa0a027713c4004e,
  0xc9d0ed575b7755d, 0x821fea0a02a8d63, 0xa8de358f27a9f48, 0x7fa02d2288d311b, 0xc9ea799f2dab5dc, 0x99e88a3282a8de3, 0x6957a90180685a5, 0xb130a87d80b9625,
  0xb9646a9f4cba6eb, 0xc1a86b2aeb9af0a, 0xc2aad79ee9d3326, 0xa19c6b2b48bae6b, 0x79dc7ba74cc9b06, 0x4f142c2aad486a7, 0x79ddda09429addc, 0x775e7a2282a1aa7,
  0x809dd5751d5093c, 0x5093c7751d4fa82, 0x4f93c5751da0a02, 0xa09c2509dd5751d, 0xa0a0270942775e1, 0x985e1485e358e67, 0x70942719dd5751d, 0x78e674f1fea0a02,
  0x719dd4766168521, 0x4853c3f1c070942, 0x78521a09c246d1d, 0x809c2c9e6779d1b, 0x99de7985e168682, 0xa0a0270a8671b27, 0x99dc0985e168521, 0x80aa3a19c6c9ea7,
  0x70180985e168521, 0x80aa3a9de782240, 0xa8f27a9e0878682, 0xa9f2b9ac1182202, 0x46d00485a571b27, 0x4f142438074f17a, 0x46d3c43b55d6d1b, 0xc195d985bc4f15d,
  0xd328ca8de3cadfe, 0xcb682809c2d2288, 0x686a3c9ea799de7, 0xc19c68230ca3261, 0x78e6779e6b70202, 0x439c0709c6785a1, 0x13b55d6d9b46cfc, 0x901c060100438ee,
  0x6950e3b84ed6cfc, 0x6010e3bb555e9a1, 0xcae6bd575ad6cdf, 0x486e5919c6c9ea7, 0xbae6b69706c2a4a, 0x919c6d328c4032b, 0xa9e6779ead46e86, 0x8213c785a148727,
  0x809c250b0691b48, 0xb95a5cae6b4f1c0, 0xd328c785a1486a3, 0x509c6d22888224a, 0x99de7ab53c40202, 0xa8de358da5c9ea7, 0xd2288d311b57521, 0x40282809c250a46,
  0xc9e6779f2d4f13e, 0x5751d985a178d63, 0xc1a4671b0ca311b, 0x9acfc7f9c0809c2, 0x66de1685e3695e7, 0x3d8761b9c0709c6, 0x901a1901c066d1b, 0xb9625c1a469ac2c,
  0x69646c2aca92aeb, 0x92a6bb12e599625, 0x69706919c68a6ca, 0x70180402c499625, 0x985a1486e571aeb, 0x9291b87e4070180, 0x895a5c1a46c2aca, 0x98521b1184b9665,
  0xbae6b1f21f60100, 0x91184895c68a6ca, 0x9191715d1b37e40, 0x1f26148665895a5, 0x13b563d8765e8fc, 0x37dc060100718ee, 0x6858415d9b3f21f, 0x71b55d5b5a37d80,
  0x901c06026168521, 0xb2aeb15ee5c187c, 0x66cee13b563d876, 0x5eae53bb555ea40, 0x696ca92aeb0ae1f, 0x60100686c4b9625, 0xb297a46e1f901c0, 0x612e5895a58a70a,
  0x87e4060121b1244, 0xba629b2a4abac7c, 0xb1244612e5895a5, 0x9285787cdf90180, 0x60184895a58a6ca, 0x91acabaf56d68df, 0x40261686e5995a5, 0x7197a46e4070180,
  0x486e5995a5c1a46, 0x1f21f9018040261, 0x919c6c2acabad1b, 0x486c4b966589706, 0x15c7c87dc0601a1, 0x8a70ab2a4abad17, 0x402c46122569706, 0xd58f61d8fc87cdf,
  0xba629b2a6b3b84e, 0x60100b1184b9625, 0x45d7a66d1b87cdf, 0x37d80611c68a6ca, 0x1bb55d691b3f07c, 0x571f121
] (by decide +kernel)⟩

private def pre_28 : List Nat := [0xc62f7]
private def st_28 : Vec32 Box := applyPre st_6R pre_28

private def st_29L : Vec32 Box := splitYL st_28 11
private def st_29R : Vec32 Box := splitYR st_28 11

private def pre_30 : List Nat := [0x1eb5194c]
private def st_30 : Vec32 Box := applyPre st_29L pre_30

private def st_31L : Vec32 Box := splitXL st_30 15
private def st_31R : Vec32 Box := splitXR st_30 15

private def leaf_32 : PLift (ValidRefute st_31L) :=
  ⟨refute_of_checkOps st_31L [
  0x6121f5e8df60184, 0x46cdf40265911a4, 0x996446918487d7a, 0x3b8079af06a1900, 0xd697a46c5b37d0e, 0x46c5b87d0e3b86e, 0x5e91b911843d876, 0xc1a8687cdf99625,
  0x438ee1bb5a91184, 0xa1a1f37e658966b, 0x1db5a46c5b91184, 0x99625438ee1b8f6, 0x612861d91b87cdf, 0x438ee1d917d687c, 0x43b5a46d171f0df, 0x6f28646e61771bc,
  0xa326190682c9ddc, 0x3ba679968691a67, 0x3bb5a5e99b46cdf, 0x402446918487d9f, 0x6119b46e1f8957a, 0x67e2590100911a4, 0x3f1006919b46e1f, 0x46d00
] (by decide +kernel)⟩

private def pre_33 : List Nat := [0x290]
private def st_33 : Vec32 Box := applyPre st_31R pre_33

private def st_34L : Vec32 Box := splitXL st_33 1
private def st_34R : Vec32 Box := splitXR st_33 1

private def st_35L : Vec32 Box := splitYL st_34L 2
private def st_35R : Vec32 Box := splitYR st_34L 2

private def leaf_36 : PLift (ValidRefute st_35L) :=
  ⟨refute_of_checkOps st_35L [
  0x4f11b45cf71d857, 0x1d85746d3c1f008, 0x15d3c1f0ee1bb56, 0x474ee1bb561d917, 0xd591715d7a3f07c, 0x6017a66cfc438ee, 0x5e8df6000b985bc, 0x1d91b438ee1bb5a,
  0x6f0fc45cf715c7c, 0x37d80684eed599b, 0x1bb551d86e1381a, 0x1f07645cf715d0e, 0x3dc5766d1b6f0fc, 0x3f07c602611d917, 0x6847645c5766dbc, 0x1f19f901c060261,
  0x985a1c191766dbc, 0x99706919bc901c0, 0xd6cfc088ee9ae61, 0x438210082046d0e, 0x67cdf901c06019b, 0x1bb5a5ea4070100, 0x6024466ee58950e, 0x87d9fb96251da40,
  0x901c0402c4912ca, 0x912ca66ee5896e9, 0xba6cab96e9902c4, 0x91a61b11bc87c01, 0xc1acab966589706, 0xb2a4aba6eb9aec4, 0x92ae5996258a646, 0xba6299aec4c1aca,
  0x402c491184895a5, 0x986e599629901c0, 0x6130691a4a87cdf, 0xbad0e3bb5ab1244, 0x92a1f37ee5895a5, 0x5e99b90100b1184, 0x13a1f6022569629, 0xb110e1bb556f21f,
  0x8947666f0691a61, 0x45e4070180b9665, 0xb1244b9625c1aca, 0xbae6b6f19f98521, 0x995a5c1a46ba6ca, 0xbae6b90100986e5, 0x46cf7401a591a4a, 0x6019b37cfc6019b,
  0x1bb5a5e8df094df, 0x3f24066d1b3dc76, 0x13834901c066ddc, 0x9857a66dbc67cee, 0xb124487d9f901c0, 0x985e199640701e1, 0xa1a65a1a469af06, 0x78727a19c69af06,
  0x90001c9de7a0a8c, 0x70261b962566dbc, 0x89706a1a4671a40, 0x78521b1244b9665, 0x919c679f2b9ae61, 0xb12e599625c1a86, 0xa31bc3f121a09c2, 0xc1a86919c6c9e67,
  0x9ad9b986c4b9625, 0xc1a4671b2799f2b, 0x985a1b12e599625, 0xb2a4abaf0c90180, 0x9004e6122591a29, 0x8950e3bb5566dbc, 0xa1a4671a4070261, 0x786c49126589706,
  0x79f2b9ad7a66e61, 0xb118499625a1a46, 0x91a67a321f90282, 0x1ba2987ec461225, 0x66d1b6f0fc67d0e, 0x771bc901c098476, 0x985e1b962545cf7, 0x9119b46ddc6f0fc,
  0x6f2407026178682, 0xb966589706919dc, 0x91aca985e1a09c2, 0x986c49126589706, 0x9aee599706ba6eb, 0x8a706a1a46b2aeb, 0xa1a4ab9665896e9, 0xba6eb9aec491306,
  0xc1a86b2a4ab9665, 0x99625ba629bae6b, 0x91184a1a4671aca, 0x986e599625696c4, 0x61306a1a4a87d9f, 0x901c060100b1244, 0x99625697278a66b, 0xa319b87d9f985e1,
  0x9028291306a1a46, 0x66e1f67e6599e6b, 0x87d9f37e4060100, 0x15e406010066c7b, 0xd6d9b1ee1f67e25, 0x601843b86ed5876, 0x15c6ed5b5a37c57, 0x3dceed57563d876,
  0x6857a66dbc3f117, 0x1bb5a5e8df3b980, 0x3dd801d99b438ee, 0x5e98066cfc37d17, 0xdf3bb5a
] (by decide +kernel)⟩

private def pre_37 : List Nat := [0x63]
private def st_37 : Vec32 Box := applyPre st_35R pre_37

private def st_38L : Vec32 Box := splitXL st_37 11
private def st_38R : Vec32 Box := splitXR st_37 11

private def pre_39 : List Nat := [0x39ccc]
private def st_39 : Vec32 Box := applyPre st_38L pre_39

private def st_40L : Vec32 Box := splitYL st_39 6
private def st_40R : Vec32 Box := splitYR st_39 6

private def leaf_41 : PLift (ValidRefute st_40L) :=
  ⟨refute_of_checkOps st_40L [0x10ed575b4010e] (by decide +kernel)⟩

private def pre_42 : List Nat := [0x4204838ce7]
private def st_42 : Vec32 Box := applyPre st_40R pre_42

private def st_43L : Vec32 Box := splitYL st_42 7
private def st_43R : Vec32 Box := splitYR st_42 7

private def leaf_44 : PLift (ValidRefute st_43L) :=
  ⟨refute_of_checkOps st_43L [
  0xd575b46c5b6f0fc, 0x1ec5b6f0fc4384e, 0x3f2614384ed6d1b, 0xd551b1ec5b6f13c, 0x6f13c3f261c190e, 0xd575b46c7b16ddc, 0x771bc4f261c184e, 0x71a6b98706a1a6b,
  0xa1a8c98727c1a86, 0x4e0971e09d509e7, 0x77682509dc4f001, 0xc9e67a0b2799de7, 0xcae6bc3306a19c6, 0xc3261c19c6c9e67, 0x46d0e1bb5513a6b, 0x3f0f6
] (by decide +kernel)⟩

private def pre_45 : List Nat := [0x4a4e342048]
private def st_45 : Vec32 Box := applyPre st_43R pre_45

private def st_46L : Vec32 Box := splitXL st_45 12
private def st_46R : Vec32 Box := splitXR st_45 12

private def leaf_47 : PLift (ValidRefute st_46L) :=
  ⟨refute_of_checkOps st_46L [
  0x484574f07c70121, 0x46cf615cfc1f15d, 0x785c25080e5753c, 0x46d3c3f11d27500, 0x5751d2752150897, 0x4e0786f13c3f07c, 0x4f0fc1f15d47521, 0x3f11d4f92145dbc,
  0x2701e4f11b3f100, 0x1bb561d89715c78, 0x1d89715d3846078, 0x1e0fc2711d1bb56, 0x438214e09d3d857, 0x4753c6019b46d00, 0x4010e0847615c7c, 0x3b84ed557ad6d9b,
  0x13b5b66cdf6010e, 0x3bb555e8df600ee, 0x3b84ed6d9b5e90e, 0x66d0e3bb555e980, 0x37d803b84e5eb5b, 0xd6d9b438eed557a, 0x5e8df600ee1397a, 0x5eb5b66d0e3bb55,
  0x5e8df600ee13b5a, 0x5e99b438eed575a, 0x6017a66d1b3f180, 0x4019b2707c67cdf, 0x46d0015c7867d80, 0x1f1803b84ed6d9b, 0xd58763b86ed5457, 0x3b86ed58575e8ee,
  0x4f11b40356d68df, 0x67d8066d1b3f11d, 0x67cfc6019b46d00, 0x6019b
] (by decide +kernel)⟩

private def pre_48 : List Nat := [0x22d]
private def st_48 : Vec32 Box := applyPre st_46R pre_48

private def st_49L : Vec32 Box := splitXL st_48 13
private def st_49R : Vec32 Box := splitXR st_48 13

private def leaf_50 : PLift (ValidRefute st_49L) :=
  ⟨refute_of_checkOps st_49L [
  0x4e0b82749727542, 0x4e13c2753e0915d, 0x4f1427751d4f95d, 0x8c044f15d589dc, 0x809387713c47542, 0x6f13c3f1dd4749d, 0x7749d9860258ddc, 0x475fe80963c1938,
  0x6f13c3f07c809dd, 0xb30625e61809dc, 0x23066f261919c6, 0x4e35b6f13c3f11d, 0x985a1438ee13b55, 0x3b84ed6dbc3f11d, 0x9864168706b990e, 0xd557ad6cfc600e0,
  0xb9625b9a469acee, 0x612ca5ea1f37ce0, 0x905a16f22987ec4, 0xb9625c1ae691a61, 0x37ec4612ca9ad80, 0xb2a4a5eae6919c6, 0xb2a6168521b9625, 0xb9625c1ae6ba629,
  0x9adbc602c491184, 0x9118489629b2a4a, 0x9ae2591a1f98641, 0xc9ea799e82c1a86, 0xa9e67c328ca19c6, 0xcae6b98706a19c6, 0xa19c6c9ea799e08, 0x9af4cc328c98706,
  0x71b27a9f488232b, 0xa32ad986a378e86, 0x489e371a67a2208, 0x2e078264bd07d21, 0x564be5093977117, 0x3f07c4740802404, 0x45c9715c7846d3c, 0x3d93846d3c3f0f6,
  0x77602509dc3f11d, 0x58c0f7f8be58e02, 0x7f93e2fa02489e3, 0x4e0782647c7755d, 0x475fe4f8be50963, 0x265dc4f0fc7755d, 0x8092278c974e078, 0x4f0fc1f11d275fe,
  0x15d381e35b16ddc, 0x2752278d0e13897, 0xd6c7b16cfc1f11d, 0xd22a313b5615c78, 0x718129182c99c2d, 0x6f07c9012189646, 0x4e2467189798625, 0x476617852199625,
  0x6f1c291246719dd, 0x489e30a70698665, 0x78e027753825c7c, 0x78c97809dc1f122, 0x78c97809dc1f122, 0x15e02770fc1f122, 0x1f0574887878c97, 0x15f5b808f6770fc,
  0x15d221e1e313897, 0x13b5b3d8fc43b55, 0x2753e58c2457563, 0x7f9de4f9387755d, 0x4f9387755d4749d, 0x3f1dd5751d7f9de, 0x275de4f92258ddc, 0x1e0fc1f1223f07c,
  0xb981671c13044f7, 0xb11848a6ca92a2a, 0xb12e5895a591812, 0x8a6ca92a4060100, 0x402c4612e5895a5, 0x612258a6ca37d80, 0x3bb5a5e8df602c4, 0x438eed6a1f37d84,
  0xd697a37d8066ec4, 0x6019bb121f438ee, 0x87d0e3bb5a5e8df, 0xb96259018066ec4, 0x91184b2a1f67cdf, 0x9297a90180b92c4, 0x602e69aa1f89629, 0x37ec461229b2a2a,
  0x87d7a37d800997a, 0x438eed68dfb1184, 0x3bb5ab121f37d7a, 0xb121f37d8066d0e, 0x6961f8a62a5eae4, 0xb957a37e4060100, 0x37ec4612ca8aa1f, 0x3d90e3b86e13b5a,
  0x87cdfb96406019b, 0x5eac491184b2a2a, 0x69629438ee13b5a, 0xd575ad6d0037d84, 0x2d00032e9b2aeb, 0x3b86ed697a37d80, 0xd697a37d8066d0e, 0x6007666d0e3b86e,
  0xd697a7753837c97, 0x1d99b46d0e3b86e, 0x37d4225ddc1f180, 0x43b5a775004e19f, 0xb12256142b7711b, 0x61225ba62987e40, 0xb11848a6ca87ec4, 0xc2a6ab12e98a61f,
  0xc32e6c2a6acaee9, 0x6f26571646b2aeb, 0x4840d71e8171706, 0xa049715c786f07c, 0x486827751d71d38, 0x905c76f13c3f07c, 0x7144e15f5b3f11d, 0x3f04e3db5b3f121,
  0xd6cfc43b55d6d1b, 0xc9e81985c5719c7, 0x5e8df90180c3306, 0xb12caba629b1225, 0x67cdf8964461229, 0x896407018040184, 0xc1a4687d9f37e65, 0x901c0402c491184,
  0x91a1f37e65895a5, 0x60100b124461306, 0x37e65895a5bae40, 0xc1a4671aca87d9f, 0x13b5a70100b1184, 0x896e98a66b3b86e, 0xc1a4671b0a37e65, 0x138f6d697a91184,
  0x67cdf9966b438ee, 0x4384ed69c0401c6, 0x99f55d6cfc46d21, 0xc32a3a1a46c9ea7, 0xab706c9ea7d234c, 0xa332dd232bd330c, 0xc9e67bae6bd330c, 0x9af0ca3306a1a46,
  0xc1a46c9ea7caeeb, 0x90100d234c895a5, 0xd330ca3225cb6ad, 0xd22a3c9eeb9ae08, 0xa32256972dc1a46, 0xbae6b90100d330c, 0xd330c89727a9e67, 0x9af2dc1a8691b48,
  0xb2b0c89727caeeb, 0xb2ae5896ebb1246, 0xb1184896290bec4, 0x37e446122937d80, 0x694ee1b84ed697a, 0x3d97a9018040225, 0x6124687cdf99625, 0x894ee1b84ed6a44,
  0xd697a6010067cdf, 0x87cdf438ee138f6, 0x37d0e3b84ed6984, 0xbaf55d6b5b4019f, 0xba6cab12e6ba6ca, 0x912e59962591b0a, 0x9aec4b9665c1aca, 0x91ae98a6ca92aeb,
  0x912e599625c1a86, 0x99686ba629b2ac4, 0x92aeb9af06a1ac4, 0x996258a68691aca, 0xb1244c1a86b2ae5, 0x92ae5996e9bae6b, 0x695e7caf06a1a46, 0xab500a0942d32ac,
  0x772a30134cc9f48, 0xab327a09dd50b48, 0x27728a8e08ab74c, 0xa19c699e6b3dc78, 0x79e8699e61a09c2, 0xa0aa3c9ea7a3142, 0xcb6adc9ea7d234c, 0xa2208ab7488234c,
  0xa9e67d22a378d63, 0xcb53e2fa8280b27, 0x58f2799e08d328c, 0x80b482655da8de3, 0xa0a02709dd4e13e, 0xd3261a8f27a9e67, 0x4753ecaf2dc1b48, 0x4f9424893c7755d,
  0x4e0782659b3f11d, 0x4753e4e0b857497, 0x1f11d509227755d, 0x45c9715d5d4f0fc, 0x7755d3d9382e078, 0x3f13e488575651b, 0x2e19b3f11d3d93c, 0x565dd4749d25d38,
  0x2f9c2509224e0b8, 0x5653c3f07c7755d, 0x15d1b1f15d70922, 0x3d8764e0b84f097, 0x25d59265dd5749d, 0x2e0784f8be70922, 0x3f07c7755d47538, 0x4f9c25092245d59,
  0x685bb66d1b4f0fc, 0xfc47500
] (by decide +kernel)⟩

private def leaf_51 : PLift (ValidRefute st_49R) :=
  ⟨refute_of_checkOps st_49R [
  0x986460b1e1a09c2, 0xc328ccb6ad0cf06, 0xd332b9af0cc1b27, 0xd330ccaeadc1a86, 0xab74cc328ccb748, 0xc1b48d330cc9e6b, 0xab5e8d332bcb6ad, 0x919c6cae6b05ea2,
  0x91b279028289686, 0xc1a8671a6199625, 0x8964671b27cae6b, 0x9af06a19c698665, 0x919c6c3327caeeb, 0x99625caeeb9af06, 0xc1a86919c6c3261, 0x48625c9f2bbae6b,
  0x919c6d330ca31e1, 0x4f28280942c1a86, 0xa9de7caeeba2e6b, 0xa315d786e589727, 0x71aa779e4ad330c, 0xa0a0270a44c1a46, 0x79e08a2e6bab5fe, 0xb011985c278e65,
  0x896404022569646, 0x90100895a591825, 0x87cdf612255e8df, 0x896468a6ca0c2c4, 0xb2a1f37ec4612e5, 0x67cdfb118489629, 0x5e8df4010e3bb5a, 0xb119b87d0e3bb5a,
  0xb1244b2ae589640, 0x4018491a6569629, 0x66d9f37e6589640, 0x8957a9018091246, 0x61225b9a469aa1f, 0xbaec4c2aca87cdf, 0x1cdfb11848a6ca, 0xd697ad6cdf894ee,
  0x5ea1f438ee13b55, 0x3bb55d6b5b87ec4, 0x87cdfba6c461229, 0xba62987ec49a97a, 0x61629b2ac4b9a46, 0x66cfc37e253b984, 0x6961f901804017a, 0x37ec49118499625,
  0x895a59199b87d9f, 0x67e4060100b1265, 0xb9a463b84ed6a1f, 0x37d00b124461225, 0x8a6ca3b84ed6d9b, 0xd575a37d8061225, 0x90180695859190e, 0x71a6b616469963f,
  0xa1b2798682a1a46, 0xa9f2b9af0ca3306, 0xa1a4671b2bc3327, 0x3a40401a5a9f06, 0x809c2509a591aad, 0x25c9d90100985e1, 0xa0a0250b06919c6, 0x71b2b9af0cc9c9d,
  0x69727a9f06a1a46, 0xa0a0270942a31e1, 0xc309d98727a9d00, 0xd22a7caf06a19c6, 0x2e15d2f80a822ad, 0x2e09d4e0b82f897, 0x4f07c2f9c04840d, 0x1f15d275e148497,
  0x8094225d382e13c, 0x564994f15d274be, 0x7f8be15d382e078, 0x821fe4faa35655d, 0x809c25095d475e3, 0x2752178d3c7f93e, 0x2e07c709425751d, 0x1f1172651d27521,
  0x25c57574784f0fc, 0x4f959474f64e0b8, 0x4f91b5751d4f0fc, 0x577064f0be9853c, 0x2208ab74ccae6b, 0x2749746d3c3f07c, 0x2f8974e0b84f15d, 0x565fd5751d2753e,
  0x7f55d7f93e2f8b8, 0x775fea8de35653c, 0xd21c2a8f48821fd, 0x985bcc3306cb661, 0xd3261cae6bc19c6, 0x25dfed332bcb706, 0xd22884e0b8a8de3, 0xcb55d27682809c2,
  0xc328c7faa3c9ea7, 0x78d63d22888234c, 0x8232b9af2dab6a3, 0x50963c9ea779f48, 0x8228cab682809c2, 0xa8de358e86719e7, 0x274be4860270942, 0x4f8be58ea7a215d,
  0x2e13c1f15d275fe, 0x4f8be78d6382138, 0x5092225cb82649d, 0x475382651d274be, 0xc9e40a09a591aad, 0xa1a4671b2b9af0c, 0x79e8c69727a9f06, 0xa9eada09c2d22a7,
  0xd228c985e168727, 0xc9de7cae82c19c6, 0xd330ccb5e168747, 0xd1f279adc0a09c2, 0x89646c1b0ccb661, 0x91aca98644b9665, 0xb2ac4b966589686, 0xba6cab128671ae9,
  0x9962591a8c98727, 0xcaeeb9aec4c1a86, 0x919c6b2a4aa3327, 0xb9665897278a686, 0xc1a8671b0ca3261, 0xba72bbae6bb1244, 0xc328c986e599727, 0xc1a86919c6b2a4a,
  0xc9ee98a72bbae6b, 0xb2a4ac328cb9625, 0xbaec491184a19c6, 0x786e5995e78a72b, 0xb1184c1a86b2a4a, 0xc9de78a66ba09c2, 0x61306a19c6c328c, 0x4872779f2bbae6b,
  0x71aca92b0ca30df, 0x79e29caeeba1a46, 0xb29e1486e599625, 0xa09c2b124461286, 0xa18df9972779ee9, 0xb2a8cc9eeb9af06, 0x37d84485e78a5c6, 0x4857a37dc060001,
  0xa098471a1f985e1, 0x7099f37de1485e7, 0x3bb5a5e9c060100, 0x6111b87cdf4850e, 0x66d9f43b5a5e8fc, 0x3bb555e8df6004e, 0xc1a869ad845ea1f, 0xcaf0ca3327a9e82,
  0xd234ca3327a9e67, 0x79f2b9aeadc1a86, 0xd330ca3327a9e67, 0x79ead70a8671b48, 0xa326178727a9e67, 0xa0b06a19c6d234c, 0xa9e6779f2b9aead, 0x71b48d330c98727,
  0xab60270942c1a86, 0xa0a0250a08786a7, 0x2760250b4cc9de7, 0x48828574be58c0f, 0x5749d25d3c1f1c2, 0x488282e0be25cb8, 0x1f09d2f9a1405c2, 0x5749d25c572e13c,
  0x24b82f8974e0b8, 0x4f15d4749d4f8be, 0x2f89715d382e078, 0x2653c3f15d4749d, 0x4f8f615d381e159, 0xa8d637f75b3f11d, 0xcb748a22a37fb48, 0x71b4cc32a799de7,
  0x68501c9e8250922, 0x7f55dc193c57661, 0xa8f48a21fea8d63, 0xa3327a9e6779f2d, 0x50922c19c6a230c, 0x4066779e6ba09c2, 0xa19c64f261785a1, 0x79d1b4768250922,
  0x5093c3f11d68501, 0x489e7d6cfc47500, 0x275fe4f8be80942, 0x4e0b81e13c1f15d, 0x7f93e2fa0258c97, 0x1e0994f15d4749d, 0x5751d2f9634e0b8, 0x45c78564994f07c,
  0x8094278de74753e, 0xc9c975749d4fa82, 0x275fe4f8bea8d63, 0xd22884e0b85751d, 0x475fe2faa378d63, 0xa232d4e1592653c, 0xa8de3c9ea779f48, 0xcb5dc4753ea0942,
  0xa8de3821e7a228c, 0x58f48a2208809c2, 0xcb682809c2a8de3, 0xc9ea799de7d2288, 0x98682809c2509e3, 0xd2208d330ca332d, 0x58f0671b2799de7, 0x685017094248aa3,
  0x9af0cab55d275e1, 0x406025096371a08, 0x3f07c5749d701a1, 0x7850158dc646d3c, 0x5092225c574f15d, 0x3d93846d1d2753e, 0x35b3f11d
] (by decide +kernel)⟩

private def leaf_52 : PLift (ValidRefute st_38R) :=
  ⟨refute_of_checkOps st_38R [
  0x6017a67cdf90180, 0xb9625902e567e40, 0x612e5895a50ae44, 0x8961f67cdf90180, 0x70100b1244612e5, 0xba6ca92a1f37e40, 0x8a6ca46ec4b95a5, 0x37ec4611c0402e9,
  0x5e8df3b86e1381a, 0x438ee1bb553db5a, 0x71812ba6c446e1f, 0x8a6ca928301f121, 0x6010091184995a5, 0x486657199f37dc0, 0x4386ed691b70100, 0x1f11b4f07c485c6,
  0x4f0fc1d91715d3c, 0x46d3c3f09d45c97, 0x1e07c4749d4e078, 0xa8200ab2bc2857, 0x7187c9812171812, 0x438211d8571f121, 0x485176ed9b46d00, 0x7191b6f07c98180,
  0x45c571f19f98521, 0x43b561d9bc98100, 0x485176ed1b485c6, 0x1d8571f11746c7c, 0x1b90ed575b3f007, 0x6f07c485176ed1b, 0x1bb566985798476, 0x3bb56d68df600ee,
  0xb2b2bbaf069966b, 0xc1a6504629caf0a, 0xc1b0ac332bbae6b, 0xb966592a44b964a, 0x92b0ccaeeb9af06, 0x612299966bc1b0a, 0x87d9f37d80b1244, 0xb12e59950e1bb5a,
  0x71a29b2a4a70100, 0x1f184995a546d21, 0x45cdf701007193c, 0x1bb5a46d3c1f121, 0x4f11715d3c1f10e, 0x3f11725d3c1d91b, 0x46d1d275381e13c, 0x3b8761e07c45c57,
  0x87d0e1bb5a5e8df, 0x45ee9926291dac4, 0x986eb6f0fc6970a, 0x6f121b291b70100, 0x896299124698629, 0x67cdf602c491184, 0x402e59950e1bb5a, 0x46d2171aca929c0,
  0x45c7c995a5ba476, 0xc1a619adbc7030a, 0xc1a86bae6b99706, 0x8a72bc2aca92aeb, 0xb2b4ca32e5995a5, 0x60100b124461286, 0xb966579ee98a5c0, 0x71b0a9291b67cdf,
  0x1f1c040184c1a86, 0x9ad0e3b86ed693c, 0xa311746cdf6972b, 0x1f1c04028671b4c, 0x1b876d691b6f13c, 0x3f07c7852179d0e, 0x2754245c9746d3c, 0x46dbc4f0fc1f15d,
  0x5749d1d8974e0b8, 0x5751725d382e13c, 0x809422e1dc6f13c, 0x719597755d2fa61, 0xbadfea0a0270b06, 0x986a3c9ea799de7, 0xd230ad330cab28c, 0x3bb27caf2da0a86,
  0x438ee1bb5a5e8df, 0xba6498a51bb121f, 0xbae6b45da5c287c, 0x46d2171aca70100, 0x45d84c287cba629, 0x701007199f37e6b, 0x485c64386ed6a60, 0x71812994761f11b,
  0xb2a2ab95a592816, 0x6019f37ec461229, 0x8a6ca8aae569640, 0x9018067cdfb1184, 0x8a6ca92a2ab95a5, 0x2ec487cdfb1184, 0x87cdfb12298a8ee, 0x87d9fb10eed697a,
  0xb2a2ab9640602c4, 0x612298a8df61229, 0xb2ac4ba6cab921f, 0x99625919c60b2e9, 0x485c6ba47c486c4, 0x919c6996ca9287c, 0x1f2c492921b9625, 0x895a5919c6995a5,
  0x6124692a61486e5, 0xb9665895a51f180, 0x919c69285787d9f, 0x696e970100b1184, 0x46e61486e599625, 0x1f1c04024671a4a, 0x98521b9665895a5, 0x6124671a4a15d1b,
  0x995a51f1c060100, 0x15d1b67e61486e5, 0x70100919c692917, 0x46d21995a51d87c, 0xc1a866f1c071917, 0xa9c7c48686a300d, 0xc9e88cac2ea3327, 0xab6a799f4ca3286,
  0xcaf06a1aa799e88, 0xab608d328cc9ea7, 0xa1b48a22a3a9e67, 0xd3286caeada9ead, 0x4380715c7c022ad, 0xd54f645f5b46cfc, 0x13b5b3f10e3b84e, 0x438eed557a438ee,
  0x785bbd575ad6cdf, 0x509e60a306a1a61, 0x6edbc775e1405c2, 0xc9e82809e7405c2, 0x4f0fc1f11746c07, 0xa191715d1b985bc, 0x1d9bc4f0fc1f306, 0x7755d98727caeeb,
  0xb2b4cc328c25d1b, 0xa0a0270942c1a86, 0x99de7caeebab53c, 0x5751d27661c9ea7, 0x822cad330ca31dd, 0x809c250b06a1b48, 0xbadbc4f0fc7fa82, 0x58f27a9e6779f2b,
  0xc315d4749d986a3, 0x91b48a2208b2b4c, 0x7fa0270942c1a86, 0xcaeebab4786f0fc, 0x78d6389727a9e67, 0x45d9b57661486a3, 0xa2208b2b4cc328c, 0x70ac4c1a8691b48,
  0x6f1fe90180a0a02, 0x696a799ee9baead, 0xa224a67e61a8ee5, 0x4066599e40a1a46, 0x90180985e16ed9b, 0xbad9f80a25c1a86, 0xc328c902c4c9f2b, 0xbaead896e9b2b4c,
  0xb132799de7b2b2b, 0xd2208ba6cad328c, 0xcaeeb809c2c1a86, 0x406a3a9e6779eca, 0xd2208d330c985e1, 0x66e82809c2c19c6, 0xa8f27a9de7baead, 0xa2208b2b4c90101,
  0xa9e67cb6ad80b48, 0xd22888234cc32a3, 0xa31e3c9e67baead, 0xc1a86a2208b2b4c, 0x79f2bbaf2d809c2, 0xc32617850178e67, 0xa09c2c1a4671aca, 0xb962579eeb6ed9b,
  0x92a40401e148501, 0x6f2c4b9625696ca, 0x696e98a6ca66d1b, 0x60100985e148584, 0x895a591a4a6f240, 0x67d804010170984, 0x3d91b6f0fc4759b, 0x15cfc405bc1f121,
  0x46d0e3b84e3db5b, 0xd6d1b438eed557a, 0x5eb5b3f0ee1397a, 0x6ecdf438ee13b55, 0xa310143b55d6b5b, 0x70180985a1a19c6, 0xa3261c1a8671b27, 0xc1a86919c699eeb,
  0x99eca92aeb985a1, 0x6862569706919c6, 0x8a64a901c060261, 0xb962569706919c6, 0x70180985a1b1184, 0xb2a4abae1f67e40, 0x68584895a591a29, 0x99625c1a469ad80,
  0xc1a8691a6b902e5, 0xa9ecabaee599625, 0x8a6caa32c4a1b27, 0x895a5b124aa9ee9, 0xb128691acab9665, 0xb9625a9ee98a640, 0xba629b1184b2a4a, 0x6124a67cdfb95a5,
  0x37ee5995a590180, 0xa9ee99028691aca, 0x4018492ae5895a5, 0x87d9f37da570180, 0x9ac2c70100b111b, 0xc1a4671a29b2aeb, 0x486c4612e5895a5, 0x67cdf901c060100,
  0x8a6ca92aeb46e1f, 0xb1184b9625695c6, 0x1f0df901c040121, 0xb290e3b86ed691b, 0x4f07c37d21b96e9, 0x9290e1b917d691b, 0x15d1b6f13c3f07c, 0x15d3c1f26569476,
  0x701007187645c97, 0x4e0786f13c3f09d, 0x46d1d4850ed5857, 0xa9e29b2b2bbaead, 0x79f4c37d84a19c6, 0x79c1350b48ab6a7, 0x484ee0889d70942, 0xd691b6f0fc1f0df,
  0x3f07c4850e138f6, 0x46cfc1f10066d1b, 0x13b5b3f10045d9b, 0xd693c1f0df488ee, 0x274ee1b91725c57, 0x2751725d381d897, 0x15c0315c781f11d, 0x3bb56d68ee1bb56,
  0x99f48d328277117, 0xd32adc1a86c9ea7, 0xcb6adc9ea7d232b, 0xd234c
] (by decide +kernel)⟩

private def leaf_53 : PLift (ValidRefute st_34R) :=
  ⟨refute_of_checkOps st_34R [
  0x6009766cf61d86e, 0x1381a5e8df094b8, 0x1d86ed57561d86e, 0x5e8df3bb5b3f117, 0x2e0971d8ee1bb5a, 0x6f0fc4599b3f022, 0x15c7c9012166d1b, 0x46d0e3bb563d876,
  0x5e99b3f07c9019b, 0x66d9f90180b9625, 0x60100912e589457, 0x1bb561da1f67e40, 0x902c4912e5894ee, 0xb9625ba6ca46e1f, 0x5e8fc1f05cb1244, 0x87ec4b96e9b2876,
  0xb28ee1bb5615d9b, 0x92a40b1244ba629, 0x1bb5a5eac461225, 0x3bb56d68df61229, 0x3d87645c574f07c, 0x2e17a25d9b3bb56, 0x8961f902256942b, 0xd6ac487cdfb1184,
  0x37d7a612293b86e, 0x1e09d07a651bb5a, 0x1bb5645c9715d38, 0x4e0784f07c274ee, 0x3b86ed587625c57, 0x2e35615c78d689d, 0x1bb5a87cdf6102a, 0xd68df61229b10ee,
  0xd58571f01d9ac6e, 0x8002d5b5a3b86e, 0x1bb5a37d848a42a, 0xd586e071bc45c76, 0x45c7615c6ed68ee, 0x995a5912460b1bc, 0x996256966bc1a46, 0x6966b90100c1a46,
  0x913069199b99625, 0xa1a6bc1a659ae40, 0xa9dbba1a8c09f06, 0x905a1a1827a3327, 0x69225a1a61905bb, 0x896416850171644, 0x919c6995c5911a4, 0x691c0895a140686,
  0xa1a4671a6148644, 0xa19c63f07c70265, 0x66d1b985a148501, 0x48501a19c699d17, 0x99d0ed6cfc70261, 0x4868671b2b405c6, 0x15d384f07c985e1, 0xa1aa7d30eed58f6,
  0x786a76ed5d27706, 0xec487f065ea61, 0xa9e82775382e097, 0xab74ca332bc3327, 0x71b48c9ea799de7, 0x486a7cae6bc1a86, 0x509c6d234c985e1, 0xc9de7ab53ca0a02,
  0xd31dd5749d78521, 0x1e13ca0a0250b48, 0x5749d79ead4e0b8, 0x7094282097565dd, 0x78563561387fa02, 0x905bc45c787753e, 0xbaee58970691a61, 0x4868671a8cb12ca,
  0x1e1bc4f07c985e1, 0xc9ceed589715d38, 0x2e0787749d78686, 0xd689d509e7a3138, 0x37cee1b8571e099, 0xd58571b8eed5b5a, 0x66d9fd5b5a3b86e, 0x67d7a67cdf6017a,
  0x16d9f601006121f, 0x3d8fc6010066d1b, 0x66d9f
] (by decide +kernel)⟩

private def pre_54 : List Nat := [0x59ce7630cc]
private def st_54 : Vec32 Box := applyPre st_29R pre_54

private def st_55L : Vec32 Box := splitXL st_54 12
private def st_55R : Vec32 Box := splitXR st_54 12

private def leaf_56 : PLift (ValidRefute st_55L) :=
  ⟨refute_of_checkOps st_55L [
  0x15c7c1d91b1f121, 0x3f07c4380725c76, 0xd54f645f5b46c5b, 0xd6d1b3f07c4384e, 0x3f07c4384e1d857, 0x1d91715f5b46c5b, 0xd575b46d0e13b55, 0x43b55d6d1b4384e,
  0x1f0571f11b3f07c, 0x1d85700ee59019b, 0x4f1e17094203897, 0x15c784f11d27542, 0x7751d2753845c97, 0x7749d4e0784f142, 0x484786f11725c57, 0x475e16f13c45c57,
  0x485bc3f1c2509dd, 0x6f13c3f11b4749d, 0x15c787749d48538, 0x685bc4f0fc45c97, 0x7099b46d1d985e1, 0x6f13c3f24070100, 0x27661785a1486e5, 0x601005099b46ddd,
  0x6f13c3f07c901c0, 0x985e168521b9538, 0x5091725d1b7749d, 0x4f07c901c0601c2, 0x47661686e51e1bc, 0x13b563f24060057, 0x87c765eae53b86e, 0x87d7a3b84ed5857,
  0x60355d6cfc43807, 0x37e406017a66cdf, 0xb1244b96255ea1f, 0xba6c4912658961f, 0xc1acab966569706, 0x686e5901c060100, 0x913069191b87e61, 0xba5bc3f240602c4,
  0x985a1b9665895a5, 0xc1a46b2a4a66e1f, 0xa0ae5ba6eb902c4, 0x274974f11d27409, 0x5751d4e0b81e15d, 0x2e1bc4f11725c57, 0x4f15d4749d48538, 0x15d5d475211e1bc,
  0x2e1bc4f0fc45c97, 0x6f13c46d5d27538, 0x2f95d275e148538, 0x702460b0be564b8, 0x48625c1a466f260, 0x15d381e09d079e1, 0x3f11d3b86ed5917, 0x3b86ed587615dbc,
  0x87d9f45d7a46c7c, 0x98180486c46f0fc, 0x15ec41f21fc191b, 0x8fe1f67d7a3bb56, 0x982c4912e599625, 0x8970691ae9b2a4a, 0x92aeb9aec4b9665, 0x6170691ae98a6ca,
  0x92aebb1244b9625, 0x45cb8611858a6ca, 0x46dfe785596f0fc, 0xa8de37f95d4f202, 0x7f8be58f27a0a02, 0xc9e82809c2a8de3, 0x58e02709e16f121, 0x70002d22a37f8be,
  0x1bb561d8572e15d, 0x7fa02564be784ee, 0x2fb48a22a358d7a, 0x15cb81e348266a7, 0xd59bc4f0fc1f117, 0x5751d785a13b86e, 0x70100809c266d1b, 0x4f0fc7f8be98240,
  0x89706a1a465e9bc, 0x785a1486a358e65, 0xcad592651b5761f, 0x89706a1b27a9f48, 0x901c060282809c2, 0xd31386f13c1f1fe, 0xa8f27a9f48a232b, 0xcb4575761f785a1,
  0x6010080b27d234c, 0xd332d3bb567fa40, 0x9034866e1fa8e25, 0x89706a1a465ea60, 0xa1b27a9f2b87e65, 0xd330ca324489706, 0xab665c9ea7d232b, 0xa226bd330ca332d,
  0xc1a86c9ea779f48, 0x9af4cc328ccb6ad, 0xc9ea779f488232b, 0xa332dab68280a86, 0xa8ea7d22888234c, 0xc1a869ac571baad, 0xa1b276f1c098682, 0xcae8c985e148706,
  0xa0b06a1b27a9de7, 0x99de7caf4cc328c, 0x9af4cab602c9ea7, 0xa9f2bab706a1b48, 0xab748d330ca3327, 0x70a86822a799de7, 0xc1a08985e1a9e02, 0xd3163c9de7a0a02,
  0x78d63ab5fe809c2, 0xd2288821e1486a3, 0xcb5bc7fa82809c2, 0x78d63c9ea799de7, 0xc328c985e1686a3, 0xc1a86d22888234c, 0xab53e70282809c2, 0xa9e6779f2b9af2d,
  0x985e1a8de358f27, 0xd22888234ca315d, 0xa9ead7fa8280a86, 0x46dc060100032a3, 0x3f1e15052145d7a, 0x4f1e16851b6f13c, 0x57640701804019b, 0x8094246de1486e5,
  0x575e1685bc4f0fc, 0x70180a0a02509dd, 0x8095d786e5c9e40, 0xd557a4f0ee13834, 0x5e9dd5761f438ee, 0x9132746e1fa0942, 0x7755d8953c576c4, 0x9182c57727a0942,
  0x87e6090180b9625, 0x99625c1a869193c, 0xb2b2b576c4912e5, 0xb9665c1a86c9ee9, 0xa1b27ba6cacaec4, 0xcaeeb9af0ca3306, 0xc1a8691b27b2a4a, 0xcaeeb9aee599625,
  0xb9706a1b27b2a4a, 0x92aeb9af0ca32c4, 0x91b2779ee98a6ca, 0xc32e599625c1a86, 0x8a6ca92b2bbae6b, 0x91184b9625c1a86, 0x79e4aa328280942, 0xa195d37e6591b27,
  0x7fa82809c250b06, 0x58f2779f2b9ad7a, 0x7755d4759f785a1, 0xa0a0270942a1a8c, 0x6f13c7f93e981c0, 0x785e3a1b2799de7, 0xc1a869ade7a31dd, 0xc1a86c9f2b98682,
  0xc9e6779f2bc328c, 0xa0b06a19e79ae8c, 0x46d3c4386ec9f2b, 0x5750e1bb561d857, 0x25c5746d3c1f1dd, 0x5090e1bb561d917, 0x4f0fc1f1dd5749d, 0x45c972e19b46dbc,
  0x5749d70100785a1, 0x2e35b46dbc4f0fc, 0x785217090e1b897, 0x4f07c7755d274be, 0x274be508b85651b, 0xd6d3c3f07c5751d, 0x1d89715cb81e159, 0x56499574be1bb56,
  0x2f87625c572e078, 0x9009e25d581e159, 0xba6ca92aeb05ae5, 0xb2a4a901c0b95a5, 0x901c0b9625696e9, 0xcaeeb785418970a, 0x895a58a6ca92b4c, 0x7854189640702e5,
  0xc1a86799c698012, 0x5068280b27a9de7, 0xa1b27a9de7a3261, 0xc328c5760250b06, 0xc9ea779f488232b, 0xa32ad5760250aa3, 0x99de7d22888234c, 0x809c2509e358ea7,
  0x71b27822ad4fa82, 0x5068250aa3a19e6, 0xa1a6a79e88a31dd, 0xa1b2799e6ba0b06, 0x9af0cc1b27c328c, 0x69629b2a4a99eeb, 0x982409130ab9625, 0xbaee589706bae6b,
  0x91a609182c9124a, 0xbaf06a1aeb99706, 0x46dc04032b03327, 0x46dbc4f121d3117, 0xa1807c9e824f1e1, 0xc9d1746dbc3f1c0, 0x46dbc4f0fc78521, 0xbad3c575e1a0b0c,
  0xbae6bc315dc9f2b, 0xbaf06a1a4692b2b, 0xa1a4ac328c99727, 0xa3327caeeb9af06, 0x79f2bbae8692b0c, 0xcaeeb9af0cc9e82, 0xbaf06a1a4669a4a, 0x982407026569727,
  0x485a5c1a8692a8c, 0xc9de79ae60701e1, 0x4868280942c19a6, 0x79e8c6f13c901e1, 0x709429968691b27, 0x7755d475c078602, 0x58f06a1b0c6f13c, 0x7f9e168682809c2,
  0xc9de7cae6b7755d, 0xa31fe9828280963, 0xa09e3a1b2799de7, 0xc9d176f1c0a1a8c, 0xa0b0c6f13c78521, 0xd330cc9f2bbade1, 0x91a4ad332bbae6b, 0xa3265c9eebc1a86,
  0xbae6bc1a8692b0c, 0xd330ca3327a9f2b, 0xa9de7caeeba1a4a, 0xbae6bc3327a0b4c, 0xa1a4669a4ad332b, 0x995a5c9ea7baf06, 0x92a8c9824070100, 0x701e1485a5c1a86,
  0xc9ea779e6b46e60, 0x7868280942c19a6, 0xa9de7a31bc4f240, 0x50ae59968691b27, 0x475c078521809c2, 0xc1a86a9f0c7755d, 0x3f1fe7868280963, 0x79f2bbae6b6f13c,
  0x809c250aa3c9ea7, 0xa31dd5751d4f9e1, 0x58e8669a4ad330c, 0xab53c3f1fea0a02, 0x402a378da5a9de7, 0x69a8866ddd98240, 0x9ae60a09a5c1a86, 0x901c0695a6cae67,
  0xbae6b9970691a60, 0x9032792b06a19a6, 0x981c0c2ae56968c, 0xb9665baf0691b2b, 0xcae6bc1a86c2a4a, 0x981c069a8c69727, 0xa0b27cade1c1a86, 0xc9f06a1a6b79e8c,
  0x50521a1b2b0368c, 0x48727a9f4ca31bb, 0xa187c5766178541, 0xa3327a9f2ba0b06, 0x4068609ea7ab74c, 0x68727a9dbc1f121, 0xa0b06a1a8c985e1, 0x46f27a9de7cad00,
  0x80942d234cc328c, 0x576a799de7ab47c, 0x6f20250b06a1917, 0x985e1c9ea7cae6b, 0xd234cc328c7755d, 0xab68280942c1a86, 0x27727a9e6779f2b, 0x80942d2208d315d,
  0xa8de358ead7f93e, 0x80a888215d4749d, 0x58ea799c786f1fe, 0x45e6178521a8de3, 0x7fa8280942a1a88, 0x775e178de76f13c, 0x7755d985e150686, 0x80942a1b27a9de7,
  0x79e08a315d7fa82, 0x4fa0250aa358ea7, 0x78ea7d2208475fe, 0x822ad6f20270aa3, 0xcad4278de778688, 0xd328c7026178686, 0x48682c1a86c9ea7, 0xcaf0ca326178541,
  0xc1a86c9ea799de7, 0xa313ca0a0270942, 0x79f488232bd330c, 0x70942a8de3c9ea7, 0x8228cab5e148602, 0x25d1d509e379e88, 0x1f11b6f13c3f117, 0x3f11725c572753c,
  0x474764e0786f13c, 0x685bc45d1b
] (by decide +kernel)⟩

private def pre_57 : List Nat := [0x1ad6322d]
private def st_57 : Vec32 Box := applyPre st_55R pre_57

private def st_58L : Vec32 Box := splitYL st_57 16
private def st_58R : Vec32 Box := splitYR st_57 16

private def pre_59 : List Nat := [0x1f1]
private def st_59 : Vec32 Box := applyPre st_58L pre_59

private def st_60L : Vec32 Box := splitYL st_59 17
private def st_60R : Vec32 Box := splitYR st_59 17

private def leaf_61 : PLift (ValidRefute st_60L) :=
  ⟨refute_of_checkOps st_60L [
  0x66d1b4382100402, 0x90100785a1901c0, 0xb953c901c066d1b, 0x90180401e168521, 0xb953c9019b46ee5, 0x4384ed575b43807, 0x901805e99b13b5b, 0xb96658970691a60,
  0x91811baee5c1aeb, 0x401a1b9665895a5, 0x5ea1f9824070180, 0x402e59962569706, 0x91306bae6b87d80, 0xb96c59962569640, 0x60100b130671b0a, 0xc19c6bae6b981c0,
  0x602c4b2aeb87da1, 0x37d8489629b2a40, 0x66e4487d0ed697a, 0x5eae5b1625929a5, 0x89426cae1f8a70a, 0x6117a66e1f60100, 0x6130687cdf98180, 0x895a5bad7a37e44,
  0xc2a6a92a1fb9665, 0x896e5bae4091306, 0xc197a87e6070180, 0xc2a4a80aeb87de1, 0x61306b96658972b, 0x5ea1f37d8009a6b, 0x996259121f37d84, 0xbae44c1b0a92ae5,
  0x6018492ae5895a5, 0x7017a6121f37e25, 0xbae8178521c1a60, 0xa313c809c250b2b, 0x77681686a3c2a4a, 0x981c0809c29972b, 0x785a1a8f06a1a8c, 0x98202c9ea79ae81,
  0x4f11bca32ba8f06, 0x1d85746c7b4841d, 0x46d3c3f1173dd3c, 0x4f0fc901c04019b, 0x575e16852146c7b, 0x1d95d9018015d3c, 0x25c575e80345ee5, 0x3f11725ceed5876,
  0x7761f985385e9bc, 0x60100c1a4666d1b, 0x996257713c901c0, 0x4761f985e1686e5, 0x90180b1244c19dd, 0x786e599625771bc, 0xb1244c1a46b2a61, 0x92ae599625ba6eb,
  0xba6eb9aec4c1aca, 0x919c6b2a4ab9665, 0x985e14862569629, 0x60100b124461306, 0xb9665696e9bae40, 0x919c6b2a4a87cdf, 0x9ad7a402c461306, 0xb9625696e98a6eb,
  0x46e1f985e168521, 0x901c29124671a4a, 0x5ea6170a65771bc, 0x771bc4f0fc45cf7, 0x40261785a166d1b, 0x3f11d9824070180, 0x9191b1eddc6f13c, 0x68602b966589706,
  0x87e4070180985e1, 0x15ddc6f13c5751d, 0xb16658970691aeb, 0x985e16860270ae5, 0x1d95d7fa1f90180, 0x8970691b0abae6b, 0x78d63b12e5b1665, 0x87d80985a1809c2,
  0x8a70a92aeb9adfe, 0xb162569706919c6, 0x985e16852170ac4, 0x8a66b87e4060100, 0x80984895a5919c6, 0x1f21f37d8040121, 0x709e3612251eddc, 0x1b857d68df601a1,
  0x1f11725d1b1f121, 0x701e1685210353c, 0x7852115d1b4f07c, 0x508574f07c7755d, 0x25d3c7755d27602, 0x985e16855d275c2, 0x79dd2760250b06, 0xd587625c571e13c,
  0x15d38460782746e, 0x4749d1bb561d897, 0x15d38460784f0fc, 0x66cfc4750ed58f6, 0x7755d4e0b84f09d, 0x685fe2fa8270959, 0x9018080b06985e1, 0x7fa02025fe2f963,
  0x4f0fc1f15d4749d, 0x3d91715cb81e19b, 0x46cfc574be40163, 0x701003d8b85659b, 0x2753e485594f0be, 0x1e0fc1f11d46d1d, 0x7755d7fa0245d1b, 0x7f8bea0a0258cb8,
  0x4000c7f963c9d59, 0xd54f6d6d9b46cfc, 0xd6d1b4f0fc4004e, 0x43b55d6cfc4744e, 0x601a1a0a02a1b2b, 0xc9d7a5761f901c0, 0x985e158ee599625, 0xc1a86919fe87d80,
  0xc9f2bbae8280ac4, 0xc1a86c32e599625, 0xbaf0ca3327caeeb, 0x896c49121f5e801, 0xc1a86b2a4ab9665, 0xba72bbae6bb1244, 0xa32e59962569727, 0xc1a8691aca92b0c,
  0x9ae4070180b1244, 0xc9de7ba629caeeb, 0x785a1b9665895a5, 0x91a4ac328c87e61, 0xa0a0270a44c1a86, 0xc9de7cae6b901c0, 0xa1a8c985e178e65, 0x87ceed557a13a82,
  0xb96658957ab1244, 0x91306a1aca92a1f, 0xc9ee9caeeb9aec4, 0xc328cb9665895a5, 0x70244c1a8691a4a, 0x6972779f2b9ae40, 0xa1a8c985e168665, 0x78de770282809c2,
  0x9af0c05f06985e1, 0x48706919c669b2b, 0x69b2b9af0c40261, 0x46d0098706919c6, 0x491b40121919a6, 0x9852199646719a6, 0x61646719a646d00, 0x3bb5b3f100485a5,
  0x37d85c1a469acdf, 0x616469af0c5eb2b, 0x3f121088079963f, 0x4f10ed54f6d6c5b, 0x489dc785c20a15d, 0x27542785a170942, 0x66d1b4f0fc1f11d, 0x3d9384f1c025c57,
  0x4899b46d1d785a1, 0x27602509c2771c0, 0x4e09d08c9d25ddd, 0x2753c1f1dd47497, 0x4e13c5091725ddd, 0x2e097576616f11d, 0xa042d7755d27538, 0xa0661685c7a3018,
  0x985a171f4ca3327, 0xa31c0c19c6c9e81, 0xa32816872b9af4c, 0xcb5c071b2771f4c, 0x69411caf0c71e8c, 0x7f93e2f9630902a, 0x2f8974e0b85749d, 0x2e1597755d2753e,
  0x575fe4f8be80938, 0x8094258cb8565dd, 0x5655d275fe4f8be, 0x4f9385751d4f963, 0x7749d4e0973f11d, 0x13b55d6d9b43821, 0x13b5b66dc0438ee, 0x5ea4070180684ee,
  0x87da56150e3bb55, 0x3b84ed6d9b87d7a, 0xd557a68585901c0, 0x6118587cdf900ee, 0xd6c5b01d1b3f17a, 0x1a1f5e8ee13b55, 0xd697ad6e1f614ee, 0x87d0e3b86e13b55,
  0xd6b5b46c5b87d7a, 0x66d1b438eed54f6, 0x985a14857a6f1c0, 0x61706b99c68fe1f, 0xb2a6b6f240b11a5, 0x9118491a1f98629, 0x5eb5b87d8537d85, 0x8fd7ab121f3bb55,
  0xb121f37ee599585, 0xb12e59963f87d7a, 0x6019b46ee6ba6ca, 0x485dc6f13c901c0, 0xa1a6727681985a1, 0xc9d3c3f07c90180, 0x25f5b66d1b275a5, 0x901c06030c3b84e,
  0x685c29ad387713c, 0xd557a57681985e1, 0x9018080a4699cee, 0x5e9e3696467fa1f, 0x6858487cdf70985, 0x87e403bb5a5e8df, 0x896295e98489585, 0x9122569629b1244,
  0xb1244895a58a6c4, 0x912256962990100, 0x8a50ed6e40402c4, 0x66e4040244895a5, 0x986e599625919a5, 0x71a4abae6bc1a86, 0x486e599625a1a46, 0xa1a4671a67a0661,
  0x71b27bae6b1f306, 0x98521b966589646, 0x99de792a8c25e81, 0xc1a86919c669b27, 0x1f2817852161225, 0xcaeeb9af0ca3138, 0x719a6c9e6779dc7, 0x91184b9625a1a46,
  0x37e81985e148542, 0xa309715c7c7749d, 0x79dc792aeb9af0c, 0x5098489646719a6, 0x4749d37d8068521, 0x3d8571e35a3f07c, 0x50b27a9de7a310e, 0xc9ea7275fea0a02,
  0xcae08c315da8d63, 0xa9de7ab74ca3163, 0x80942d2208c3327, 0x276a378d63caead, 0xa0b48a2208d315d, 0xab5382e1fe4f8be, 0x78d63c9ea779f2d, 0xa31dd5751d276a3,
  0x50b48a2208d330c, 0x4f1fe4f8bea0a02, 0xcae6bcb6ad4e0b8, 0xa8de358f27a9de7, 0x564997755d4749d, 0xd22888234cc328c, 0x7f93e2fa82809c2, 0xcae6bcb5382e13c,
  0x4766178d63c9de7, 0xc19c6c31597755d, 0x9addc6f13e70922, 0x46dc66f11d985c2, 0x486e54f2407019b, 0x809427755d785a1, 0xb96654f07c90180, 0x6026109a259195d,
  0x996259197a87e40, 0x696c49122587ee5, 0x37ee590180b9665, 0x6957ab12446121f, 0x9121f37ee599625, 0x896e95ea40602c4, 0x91306b2a1fb9665, 0xb9665ba6eb9aec4,
  0x9af06a1a4671a4a, 0xa19c6c9e8198665, 0xa3281c9f2ba3306, 0x46ddd70100985e1, 0x785a1486025099b, 0x9953c1f24070281, 0x27681985e180942, 0x50963a18977755d,
  0xc9d385749d7fa02, 0x709637755d7f963, 0xc9e81985e17fa02, 0x7753c00748a8e02, 0xa2281986a3809c2, 0xab706a1b27a9f48, 0xcae6bd330ca332d, 0xcb6adc9ea7d2288,
  0x8232b9af4cc328c, 0xcb686c9dc7d2288, 0x7753c785e371e8c, 0xa2281986a3809c2, 0xab706a1b27a9f48, 0xcae6bd330ca332d, 0xcb6adc9ea7d2288, 0x8232b9af4cc328c,
  0xcb686c9dc7d2288, 0xd544e785e371e8c, 0x5e99b46d0e3b86e, 0x4f21f901c060076, 0x90180785a148625, 0x3f2254380787ee5, 0x87e406017a66d1b, 0x996c4912e58953c,
  0x985214386e072e5, 0xc18765e99b1f240, 0x98240602e599625, 0x897061d9171f21f, 0x4f0fc1f2c4912e5, 0xb12e5996e9b2917, 0x3b84ed6d1b4f0fc, 0x46d3cc1ae9b290e,
  0xd557a4f2609019b, 0x99625c1a46438ee, 0x92aeb9addd87ee5, 0xb96658970691aca, 0xd6d9ba09c2b1244, 0xb2a4abae6b3b97a, 0xc1a86919c6c9e29, 0x6864461265895a5,
  0x37e4070180985e1, 0x919c679e6ba321f, 0x601a170984895a5, 0x1f0761f121438df, 0x66e2513b5b3f117, 0x91a1f982406017a, 0xb1244b966589706, 0xb12e599706b2aeb,
  0xc1ae9b2a4abae6b, 0x696468a6ca92aeb, 0x9130671ae599625, 0xba66b901c0402c4, 0x66e61686e5995a5, 0xc1a4671b0ab2a4a, 0x9ae60901c060100, 0xb9625695c68a6eb,
  0x902449299b87da1, 0x25d9b46cf61d86e, 0xe40785a1901c0, 0x3b84ed57563d857, 0x686e55ea407019b, 0x87ee5896406021f, 0x96e599625b1244, 0xd5756d697a37d84,
  0xc197a9026137cee, 0x9130687d9fb9665, 0xba64070180402c4, 0x66e1f986e599625, 0x90180b130691aca, 0xb299fb9665896e9, 0xba640702c491306, 0xc1a46b2a61b9665,
  0x92ae599625ba6eb, 0xbae6bb130691aca, 0x92ae599625ba629, 0x9aec491184c1aca, 0x71a4ab966569629, 0x9adc040184c1a46, 0x985a199625696eb, 0x40306919c6b28df,
  0x895a5bad7a90180, 0x92a1f37e61b9665, 0x91184c1a4671aca, 0xbad7a90180402c4, 0x686e5895a5ba629, 0x612ca92a1f67cdf, 0x37da5ba580402c4, 0x602e58959b8fd9f,
  0x8a61fb1184b297a, 0x7010066d1b3f117, 0x486e56f13c1f240, 0x25c5746e61785a1, 0x3f07c90180c1917, 0xd58f61d9386f13c, 0x98521b96653b84e, 0x25c5766d1b7749d,
  0x3f24070100c1a46, 0xd57563d9385e93c, 0x785a1b9665894ee, 0xc1a4666ddd87e61, 0x996255ea4060142, 0xb1244c1a4687ee5, 0xb1306b2ae599625, 0x89646b2ae9bae6b,
  0x9aec4c1acab9665, 0x8a5c6b2a4aba6eb, 0xc1aca985e1b9625, 0xba629bad42b1244, 0x71aca929ddb9665, 0x696299adc2b1306, 0x71a61785a199625, 0x9ae4070a44c1a46,
  0x30698665
] (by decide +kernel)⟩

private def leaf_62 : PLift (ValidRefute st_60R) :=
  ⟨refute_of_checkOps st_60R [
  0x68521c1a8671a6b, 0xc9ea746dc0985e1, 0x985e168521c19c6, 0x80b06cae8c1f1c0, 0xc9ea779f4c78682, 0x50682a1823ab602, 0x1d99b4f0fc1f11d, 0x66d1b3f10079cf6,
  0x46d3c3f07c70117, 0x1f11d785a150521, 0x4014266d1b4f0fc, 0x45d1b4f0fc1f11d, 0x5091b4f0fc7751d, 0x2768250a86a9d1d, 0xa9de7820767755d, 0x27682809c250b27,
  0x48602a8f2799e08, 0x71b0c47661785a1, 0x1f282809c2c1a86, 0xc9ea799de7cae6b, 0xc328c785a1486a3, 0x50a8671b488234c, 0x79f2bab47c70202, 0x275e1486a358ea7,
  0xa2208d30575751d, 0xab4761f20250b48, 0x78d63c9ea799f2d, 0xc328c25ddd5749d, 0x50b06d22888234c, 0xcb6ad4e1fea09c2, 0xc9ea799de7cae6b, 0xc31dd985e1a8de3,
  0xa09c2c1a8671a88, 0x26199e6b
] (by decide +kernel)⟩

private def leaf_63 : PLift (ValidRefute st_58R) :=
  ⟨refute_of_checkOps st_58R [
  0xc1a4040261995a5, 0xc1a86919c69ae65, 0x785a148665c9ea7, 0x901c0c1a86a3261, 0x995a5a9de7cae6b, 0xa1a4671b4c985e1, 0x70100a0a0270b06, 0x785a148727a9de7,
  0x99de74f2828091b, 0xc1a86919c6c9ea7, 0x79f2b9ae8270942, 0x4866569727a9e67, 0xd330ca3261785a1, 0x80942c1a8671b48, 0x79f2bab53c70100, 0x46de1486a3c9ea7,
  0x80942d2208d328c, 0x476a3a9de7ab53c, 0x809c250a88821dd, 0x78f27a9e674f282, 0xa230c77661786a3, 0x2679ae82c1a86
] (by decide +kernel)⟩

private def leaf_64 : PLift (ValidRefute st_5R) :=
  ⟨refute_of_checkOps st_5R [
  0x1b84ed575a5e8ee, 0x3b84e0d07687d0e, 0xd68df3bb55d697a, 0x30971d99b4386e, 0x7010045d9a46d00, 0x6850ed6d9b46dbc, 0x901804851b6f1c0, 0x4010e084020959f,
  0x9017a3e99b46cdb, 0x66d1b36e1f67cdf, 0xb96251bb5a5e8fa, 0x1f21f90100b1244, 0x912e59962546d3c, 0xba6ca1d9174f2c4, 0xb291725c7cb9665, 0x25c5746c036f2e9,
  0x45c974e13c1d917, 0x15c78275384f09d, 0x25cee1bb561d897, 0x46c571bb561e35a, 0x985c0985a16f117, 0x92ae599625c1a46, 0xbaec4c1a46c2aca, 0x92ae599625ba629,
  0x91184c1a46c2aca, 0xb9625ba629baec4, 0x1f11746ec4b2a1f, 0x1f0761e11b0793c, 0x3dc571e1bc45c97, 0x1d91b36dbc3f117, 0x25c575e87c985a1, 0x6f21f901c045cf7,
  0x3bb561d8f715c78, 0x985a1b1244b9625, 0xc1a4645cf746cdb, 0x3f240702e599625, 0x996259197a36dbc, 0x66a1f985a1912e5, 0x70180b12e599706, 0x686e59962591a40,
  0x91306c2aca87d9f, 0x896e9bae40702c4, 0xc2aca92a61b9665, 0xbae6bb1244c1a46, 0xb9665895a5ba629, 0xb130671b0ab2a4a, 0x996e9bae6b901c0, 0x1d91bc1b0a986e5,
  0x67cdf02d174f07c, 0x3b84e1db5a5e91b, 0x70117668fa1f0df, 0x3f121701a16f11b, 0xb107646e1f13b5b, 0x37d840a9174f07c, 0x3b86ed691b87d9f, 0x87ee98a57a37ec4,
  0x37ee98a6c461076, 0x37cee1bb5a5e99f, 0x8a4765eac46121f, 0x6124a45e1f37ee9, 0x3bb5a6697a6f2c4, 0x668fa928df702e9, 0x901c0685bc46dc0, 0x46cdb6f0fc485a5,
  0x4850ed6dc0668fa, 0x9962546e40910fc, 0xb265b12444f2e5, 0xb96658964671a6b, 0xba629b2a1fb1244, 0x912e599625919c6, 0x71ae98a6ca92ac4, 0x98644b966589646,
  0x92816b121f91a4a, 0x381a592ae4b95a5, 0x4f07c4840dba6ca, 0x15c032747615d38, 0x25d0e3b86ed5876, 0xd68df485385e9bb, 0x3bb561d97a3b86e, 0x1b9381e35a25cdf,
  0x1e1384f11725c76, 0x6f0fc1f11725c57, 0x6850143b5615c78, 0xbaf0691a6170261, 0xba6c4c2aca92a25, 0xbaf069af0ab2a4a, 0xc1a4671a6bc2aca, 0xc2aca92a65896eb,
  0x71a656966bb1306, 0x996256964070246, 0x89629b1244919a1, 0x99629b124461265, 0xb12446121f67cdf, 0x895a53bb5a901c0, 0x87d9f37e61b9665, 0x91184c1a4671a4a,
  0x3bb5a66a40702c4, 0xb9625696e98a6eb, 0x911a5928df901a1, 0x3bb561d86e6959a, 0x4f0fc4dd1725d0e, 0x684b83e91b36dbc, 0x4f15d7011b4f07c, 0x6852145c9715dbc,
  0x1d8b86f13c1f15d, 0x25c576f15d701a1, 0x4f07c475214dd17, 0x4f9375655d1d8b8, 0x3e8db87d9f37c7d, 0x37dc04006ed697a, 0x1f0ee1bb5a46e1f, 0xd68fa87cdf1d97a,
  0x6f0fc6110e3b917, 0x7019b67da15e8fa
] (by decide +kernel)⟩

private def leaf_65 : PLift (ValidRefute st_1R) :=
  ⟨refute_of_checkOps st_1R [
  0x13b55d58f61d86e, 0x5e99b3d897438ee, 0x66c5716d0e01e1f, 0x66c1d67e40600fa, 0xd59163d87615d7a, 0x90180438ee1bb55, 0x3d85766d1b87d9f, 0x66dbc67e4060116,
  0x87d9f901c06017a, 0x901c0b1244b9625, 0xb1244b9625ba6ca, 0x6f2c4b96e9b2921, 0x92a61686e98a6ca, 0x69640701804030a, 0x87d9f986e599625, 0x90244c1b0a9299b,
  0x600975e99bb96eb, 0x5e99b00e1f67e40, 0x66c2087d9f90180, 0x3b84e0d21f9017a, 0x5ea1f438eed557a, 0x602c466e1f67ec4, 0x87d9fb9625901c0, 0xb9625901c0b1244,
  0x4597a90008911e1, 0xb11bc4f07c87ee5, 0x70100031bc4f117, 0x6035b4019b685bc, 0x5e9bc87d9f901c0, 0x701e1b1244b9625, 0xb12e5ba6ca87e40, 0xc2a4aba629b29e1,
  0xb12cab9625b1244, 0x9ae5c2a4aba629, 0x6117a87cdf601a5, 0xb9665c1a60901c0, 0xbae6bc1b0a78521, 0x6972ba1b0a92b2b, 0xa1a6070286b9665, 0x92aeb9ade148706,
  0xa32e56972ba1b0a, 0xc1a8679e60901c0, 0xc9de7bae6b78521, 0x79e4aa313ca0942, 0x7768270942a1b27, 0x901a1709a579e8c, 0x486e55e91b6f0fc, 0x40261686c46f21f,
  0xb96658964070180, 0x66d1b87cdf98521, 0xb12446130691aca, 0x896e95e9bc90180, 0xc2aca87e61b9665, 0x15c6eba6ebb1306, 0x3b86ed575645876, 0xd59161d89715d0e,
  0x15d385e91b3b86e, 0x438eed59161d897, 0x4e17a6f13c3f21f, 0x7751d87d9fb1097, 0x70180b113866d1b, 0x895bc4f0fc77640, 0x7749d87d9f786e5, 0x89538901c0b1244,
  0x50a44775e1486e5, 0x47661785a16f13c, 0x901c060100709dd, 0x68521b96256f0fc, 0x912ca66d1b87e61, 0x896e990180402c4, 0xb1244b2a1fb9665, 0xba629b2ae5996e9,
  0xb9665696c46124a, 0xb957a901c0400df, 0x66d1b87d9f985a1, 0x901c0602c491246, 0x686e5895a5ba5bc, 0x602c4612ca87cdf, 0x66cdf3ba1f8a57a, 0x3bb55d5b5a5e8fa,
  0x45c574019f5e8df, 0x1d90e1bb55d5876, 0xfc45d1b
] (by decide +kernel)⟩

private theorem cert_0_0 : ValidRefute (initBoxes 0 0) :=
  (refute_applyPre init_0_0 pre_0 (refute_splitX st_0 1 (by omega) (refute_splitY st_1L 6 (by omega) leaf_3.down (refute_applyPre st_2R pre_4 (refute_splitY st_4 5 (by omega) (refute_splitY st_5L 22 (by omega) (refute_applyPre st_6L pre_7 (refute_splitY st_7 11 (by omega) (refute_applyPre st_8L pre_9 (refute_splitX st_9 15 (by omega) leaf_11.down (refute_applyPre st_10R pre_12 (refute_splitY st_12 16 (by omega) leaf_14.down (refute_applyPre st_13R pre_15 (refute_splitX st_15 1 (by omega) (refute_splitY st_16L 2 (by omega) leaf_18.down (refute_applyPre st_17R pre_19 (refute_splitX st_19 11 (by omega) leaf_21.down leaf_22.down))) leaf_23.down)))))) (refute_applyPre st_8R pre_24 (refute_splitX st_24 12 (by omega) leaf_26.down leaf_27.down)))) (refute_applyPre st_6R pre_28 (refute_splitY st_28 11 (by omega) (refute_applyPre st_29L pre_30 (refute_splitX st_30 15 (by omega) leaf_32.down (refute_applyPre st_31R pre_33 (refute_splitX st_33 1 (by omega) (refute_splitY st_34L 2 (by omega) leaf_36.down (refute_applyPre st_35R pre_37 (refute_splitX st_37 11 (by omega) (refute_applyPre st_38L pre_39 (refute_splitY st_39 6 (by omega) leaf_41.down (refute_applyPre st_40R pre_42 (refute_splitY st_42 7 (by omega) leaf_44.down (refute_applyPre st_43R pre_45 (refute_splitX st_45 12 (by omega) leaf_47.down (refute_applyPre st_46R pre_48 (refute_splitX st_48 13 (by omega) leaf_50.down leaf_51.down)))))))) leaf_52.down))) leaf_53.down)))) (refute_applyPre st_29R pre_54 (refute_splitX st_54 12 (by omega) leaf_56.down (refute_applyPre st_55R pre_57 (refute_splitY st_57 16 (by omega) (refute_applyPre st_58L pre_59 (refute_splitY st_59 17 (by omega) leaf_61.down leaf_62.down)) leaf_63.down))))))) leaf_64.down))) leaf_65.down))

private def init_0_1 : Vec32 Box := initBoxes 0 1

private def pre_66 : List Nat := [0x218d673685a]
private def st_66 : Vec32 Box := applyPre init_0_1 pre_66

private def st_67L : Vec32 Box := splitYL st_66 0
private def st_67R : Vec32 Box := splitYR st_66 0

private def st_68L : Vec32 Box := splitXL st_67L 6
private def st_68R : Vec32 Box := splitXR st_67L 6

private def leaf_69 : PLift (ValidRefute st_68L) :=
  ⟨refute_of_checkOps st_68L [
  0x3e8db3543a36d0e, 0x4388e1bb5b66d1b, 0x4b88ed583625d9b, 0x36c975e8fa35640, 0x4388e1bb5b66d1b, 0xd89766d1b9012e, 0xe8d59012e23b56, 0x698087d9f25d7a,
  0xd8975e91b2386e, 0x87d9f4b88e35756, 0x67d8025d385e9bc, 0x475c0b11384f21f, 0x43807985bc4f1dd, 0x5e91b36dbc7012e, 0x87d9f985e168538, 0xb119b6f13c7751d,
  0x985e168521a09c2, 0x6f1dd2764070180, 0x4868270942b9625, 0x901c060261785a1, 0x4e1bc4f21f67cdf, 0x50ac491184b9625, 0x474df901c0985e1, 0xb96658957a3e9dd,
  0x87d9f985e1a0a44, 0x99eca4bb5b66d1b, 0xb12e599706a1a46, 0xba6ca6f24070282, 0xc1a67c2a61b9686, 0x66d1b36dbc7012e, 0x785a1485385e8fa, 0x87d9f901c060261,
  0x66d1b6f13c7751d, 0x70ac4912e58957a, 0x70180985e168521, 0x4f1dd87d9f37e40, 0xb1244612e5895bc, 0x985e16852170942, 0x4761f37e4070180, 0x895a5ba6ca5e9bc,
  0x685c2b1244b9665, 0x67cdf901c060261, 0x69646ba6ca5ea1f, 0x601a1b1184b9625, 0x6f12e43a29b2a1f, 0x5e8fad6d9b46cdb, 0x6f19f6012e4388e, 0x2397ad6d9b46cdb,
  0x25dbc4f19f7012e, 0x4e13c701e168521, 0x5093c7751d785c2, 0x9d
] (by decide +kernel)⟩

private def pre_70 : List Nat := [0x83167]
private def st_70 : Vec32 Box := applyPre st_68R pre_70

private def st_71L : Vec32 Box := splitXL st_70 1
private def st_71R : Vec32 Box := splitXR st_70 1

private def st_72L : Vec32 Box := splitYL st_71L 7
private def st_72R : Vec32 Box := splitYR st_71L 7

private def leaf_73 : PLift (ValidRefute st_72L) :=
  ⟨refute_of_checkOps st_72L [
  0xe91b36dbc3f12e, 0x66cdb6f261684d5, 0x901c0985a13543a, 0x354360e99b36c1c, 0x686e55e8fa901c0, 0x6f2406019b46cdb, 0x67e61686e55e83a, 0x60100c1a463561f,
  0xb96655e8fa901c0, 0x9199b36e1f67e61, 0x5ea4070180b1306, 0x87d9f986e599625, 0x70180b1244c1a46, 0x986e599625bae40, 0x9130691b0ab2a1f, 0x99625696e9baec4,
  0xc1a46c2aca92ae5, 0xbae6b90100b1244, 0xb9665895a5ba629, 0x919c6c2aca9299b, 0x70180402c461306, 0xb962569629bae40, 0x902449299b87da1, 0x485c04bb5666c6e,
  0x6f12ed586ed71bc, 0x35c4875c
] (by decide +kernel)⟩

private def pre_74 : List Nat := [0xe342048]
private def st_74 : Vec32 Box := applyPre st_72R pre_74

private def st_75L : Vec32 Box := splitXL st_74 2
private def st_75R : Vec32 Box := splitXR st_74 2

private def st_76L : Vec32 Box := splitYL st_75L 25
private def st_76R : Vec32 Box := splitYR st_75L 25

private def leaf_77 : PLift (ValidRefute st_76L) :=
  ⟨refute_of_checkOps st_76L [
  0x36d0e357560d86e, 0x5e8fa3543a9019b, 0xb943a9019b36e1f, 0x198087d9f5e8d5, 0xd97a0e99b5ed0e, 0x36e1f901c035455, 0x157560d97a3e83a, 0x5ecdb87ee54386e,
  0x4b90ed597ad6d9b, 0x66d7b36e1f901c0, 0x48644612e58957a, 0x895bc87e40701e1, 0x6964a685c2912e5, 0x5e8fa66d7b36d0e, 0xd6d9b87e4070180, 0xb96254388e1b97a,
  0xb2a1f901c0b1244, 0x486c4912e5896e9, 0xb288ed591766de1, 0x98240702c4b96e9, 0xb9625ba6ca929bc, 0x8970a9291778521, 0x5e97b37c0b6f2c4, 0xb11848a6cad6cff,
  0x912296f21f70180, 0xb2ae5ba661786c4, 0x7858471a299af0a, 0xc1a8671a607019f, 0x71a6779e6b985e1, 0x1c2
] (by decide +kernel)⟩

private def pre_78 : List Nat := [0x633e85a]
private def st_78 : Vec32 Box := applyPre st_76R pre_78

private def st_79L : Vec32 Box := splitYL st_78 7
private def st_79R : Vec32 Box := splitYR st_78 7

private def leaf_80 : PLift (ValidRefute st_79L) :=
  ⟨refute_of_checkOps st_79L [
  0x985a136dbc3f12e, 0x4f1a1486407019b, 0x485c0c1a61685bc, 0x66c01c1a616f13c, 0x9952ed5a4015436, 0xc1a616f0fc91ae5, 0x90100985a170828, 0xb9665c1a4666ddc,
  0x70100785a1a09c2, 0xa0ae59964666e40, 0xc9e67c2a40985e1, 0xa0ae599706a1a46, 0xa1a46c9e67c2aeb, 0x92b2bbae6bb9706, 0xc9e8ccaee5c9f0a, 0x92a8ccaeeb9af0c,
  0x485a599de7a19c6, 0x401c291a61785a1, 0x685a56f0fc901c0, 0x9964080b5b4019b, 0xbae6bc301791ae5, 0xb9665c1a46c2b2b, 0xcaeeb9af0c90261, 0xb9665c1a4671b0a,
  0x71b0ab2aeb9af0c, 0xbae6b985a1b9706, 0xc19c6ba629c2aca, 0x98629b2aeb881a1, 0x79c1300802b9640, 0x2754279c9da0542, 0x985a191a6771c2d, 0x902e59964690100,
  0x702e599646c299b, 0x9970691b0abae40, 0xbae6ba0661686e5, 0xc1a4671a67c2a4a, 0x901c0402e5995a5, 0x685a571a4abae6b, 0x2768250aa779d00, 0x4b8222e0971e2a7,
  0x1bb56d71dc6f121, 0x71c6ed71bca092e, 0x2748e4bb56d7121, 0xa0a02509387713c, 0x79c971e1dd5749d, 0x2e09da0a0250aa7, 0xa8e0880aa3a9e08, 0x7713c276022381e,
  0xa8d2ed5c974e078, 0x2e1dd5749d80942, 0x2fa82809e358e08, 0x2e159771bc4f15d, 0x50963c9ea799d38, 0x575fe4f8be98602, 0x78d6391a88565dd, 0x7f93ea0a0270aa3,
  0xa9e6779dc7a215d, 0xc326168542a8f27, 0xcaeeb9020291a08, 0x91b0a78d63b9665, 0xcaeeb9ad3e50b06, 0x919c6c29ddb9665, 0xcaeeb9ae8270b06, 0x985a1486e5c9e67,
  0xc1a4671b0a92b0c, 0x986659adbc901c0, 0x4e0b87713c8088e, 0x7755d2760250aa3, 0xa0a025896382159, 0x58ea72e0787f8be, 0xa8dfed21592faa3, 0x4f1fe2f96200f48,
  0x2faa358cb856499, 0xd21382e0997f93e, 0x822ad7755d4faa3, 0x58e88a0a0258b48, 0x589e7d20bea8de3, 0xa8d63ab5597f8be, 0x23963821597f8be, 0x564994f1fe2f962,
  0xa8d634bb5725cb8, 0x2e078265fe4f8be, 0x4faa3d212ed5d38, 0x822ad565dc7755d, 0x91b2799dfe80962, 0xb966591b0c90286, 0xbaee5a1b0acaeeb, 0xbae6bc3327c2b2b,
  0x9968691a8c92b2b, 0xa1a46c9e67c2ae5, 0xb9727caeeb9af0c, 0xcae6bc2a4abae8c, 0xbae86c328cb9727, 0x9af0a92ae591a67, 0x98521701c6995a5, 0x4b86ed5b5c4b808,
  0x985bc4bb561bb5c, 0xd86e1bb5c485c6, 0x43b564b90e15756, 0x66e61905a16f12e, 0xb96eb9022070306, 0x91b0ab2a6168521, 0x8a6eb6f24088306, 0x8a6ca92a41b12e5,
  0x157560d86e69225, 0x4b90ed592e4386e, 0x900d566d9b685bc, 0x66cdbb96655e8fa, 0x3e8d5b943a90246, 0x9018066cdb87d7a, 0x3561f67ee55e83a, 0xb957a3ea4070180,
  0x66cdb87d9f98521, 0x60100b1244c1a46, 0x996255e9bc901c0, 0x91a1f67e61686e5, 0x901c0602c491306, 0x87cdf986e599625, 0xbad7ab1244c1a46, 0x87ee599625696e9,
  0xb1244c1b0ab2a4a, 0x895a5ba6eb90100, 0x71b0ab2a4ab9665, 0x402c491184c1a46, 0x995a5ba6eb9ad80, 0x9299b67e61686e5, 0x90246
] (by decide +kernel)⟩

private def pre_81 : List Nat := [0x4a508]
private def st_81 : Vec32 Box := applyPre st_79R pre_81

private def st_82L : Vec32 Box := splitYL st_81 3
private def st_82R : Vec32 Box := splitYR st_81 3

private def leaf_83 : PLift (ValidRefute st_82L) :=
  ⟨refute_of_checkOps st_82L [
  0x7751d4e11825c78, 0x1e004575bc4f0fc, 0x4b90e23b5725cb8, 0x7f5dd5751d4e0b8, 0x68682709596f13c, 0xa09fd7755d985e1, 0x2381d80a61785c0, 0x66dbc4f1dd4752e,
  0x686827092e43b57, 0x5751d901c0985e1, 0x70ae56f13c7f5dd, 0x70261785a1a0a02, 0xc9d9b6f1fd7753e, 0x785a1a09c278f06, 0x99ddd901c040261, 0xb9665c1a8691b27,
  0x99d9b9026178682, 0x995a5c1a8691b27, 0xcaeebc3240a0ae5, 0xc1a46c9e67c2a4a, 0x91a4abae6bc32e5, 0x66dbc4f1dd4752e, 0x785a1a09c225c78, 0x461bc7764070261,
  0x7766178682b9538, 0x6868270b06c9dbc, 0xa1a46c9e67985e1, 0x99e407010098706, 0x786e599706a1a46, 0xc1a8691a6766e61, 0x99646c9f2b90282, 0x9af06a1b0ac32e5,
  0x92b0ca3327caeeb, 0x9af06a1a4671b0a, 0x985e19966779f2b, 0x46327cae82c1a86, 0x4f0fc7f5dd47538, 0x985e168682709bc, 0xa09c278d9b7f5dd, 0xc9e4070100785a1,
  0x9199b985e1486e5, 0x99dbc90282c1a86, 0x91a61686e599727, 0x996eb901c0c1a86, 0xa1a46c2a61786e5, 0x99f2bbae8250b06, 0xc2b0c776e599727, 0x9ae8270b06a1a46,
  0x686e5c9e67caeeb, 0x9030691a4ac3261, 0xb96eb
] (by decide +kernel)⟩

private def pre_84 : List Nat := [0x10421069]
private def st_84 : Vec32 Box := applyPre st_82R pre_84

private def st_85L : Vec32 Box := splitYL st_84 13
private def st_85R : Vec32 Box := splitYR st_84 13

private def leaf_86 : PLift (ValidRefute st_85L) :=
  ⟨refute_of_checkOps st_85L [
  0x5749d4e1dc4f1c2, 0x6840c5753c68427, 0x43b56d6dbb66d00, 0x719bb7010098501, 0x802536c21b9640, 0x417a3557a0e8df, 0x6103a87cdf88184, 0x1bb560d8550e8df,
  0x88100685bc4b90e, 0x87cdf8819b5ed84, 0x1561f37d7a0e984, 0x6f12e43b560d83a, 0x5e83a37da15ecdb, 0x36d843561f88100, 0x87d9f8817a66d7b, 0xb124489521701a4,
  0xe99b37d8040026, 0xb2ae5896406017a, 0xba6cab96e9b1244, 0x986e5896467182c, 0x612256964692a40, 0x4a40b12e5a1980, 0x4e09d4f122799c6, 0x4f11d785424880e,
  0xd711d5092e1bb5c, 0xc1a4671a627986e, 0x1e25c2a4ab9625, 0x902e5897069190e, 0x602e56970a9299b, 0xc1a4679ae599640, 0xc2a4a98ae5895a5, 0x696eb90180c1a46,
  0x611e6b2ae599625, 0x91a4a98ae9602c4, 0x66e40b9646601a5, 0x6ee65901006964a, 0x985e140646799c6, 0x6ed01989c299646, 0x902e589706919c6, 0xb9625c2aca92aeb,
  0xb12e5ba629b2ac4, 0x612e98a70ab2a4a, 0x37da5c2b2b9aec4, 0x60306a1a46cae6b, 0x99625696eb0ea40, 0xa1a46c2aca92ae5, 0x9ae40602c461306, 0x895a5ba629caeeb,
  0x79b0a928dfb9665, 0xea4060184c1a86, 0x37d22995a5cae6b, 0xe93c6028679a8c, 0x1549d37d42489e7, 0x4bb560d9380e93c, 0x4bb567713c1551d, 0x70100685a547522,
  0x701a14850166dbc, 0x6852e1bb5c6f121, 0x36da1485bc70100, 0x1b83ad71bc7019b, 0x70100355a14852e, 0x4b86ed5836d71bc, 0x6f1c0354db68521, 0x6850143b563eb5c,
  0x154363e83a36d9b, 0x36dbc4012ed599b, 0x66cdb400fa0e9a1, 0x43b560d8fa0e855, 0x401a1355bb66cdb, 0x7019f6017b67cdb, 0x2386ed6dbb43921, 0x70180c1a46985a1,
  0x985e1b96650da40, 0xb9665baf06918d5, 0x43807c2aebc1b0a, 0x1b8d5d5b5b66cdb, 0x37d7a36d804b88e, 0x355380d8970e9dc, 0x50922785c067d7a, 0xb97064f93c5751d,
  0x995bb66e4040101, 0x9022070261686e5, 0x90261b970691b0a, 0x99625c1a46c2aeb, 0xc1b0ab2a4abaee5, 0x901000326bb9625, 0x88261906e56ed9b, 0xbaec4b9625c1a40,
  0xb9665902208a6ca, 0xb2a4aba6c48a6ca, 0xb9646b96659af0a, 0xb9640881a5b2a4a, 0x6f13c78521b2ac4, 0x709c6985e170938, 0x709c6985e148682, 0xa094279de148682,
  0x35e1a09c27753c, 0x4bb56d71e1485c2, 0x785e76f13ca0942, 0x47542489e1709dd, 0x35c
] (by decide +kernel)⟩

private def leaf_87 : PLift (ValidRefute st_85R) :=
  ⟨refute_of_checkOps st_85R [
  0x4f1dd5749d80942, 0x91dd5749d50938, 0x4f1dd7f93e2f963, 0x7f93e809422e159, 0x7f93e58d595751d, 0x58dbc4f0fc5751d, 0x5751d7f93e985a1, 0x985a1c199b6f0fc,
  0xc1a466f1fe901c0, 0xd2240986a3b9665, 0xa32e5c9b06a1a46, 0xb96a779f0abaf4c, 0x9ae8280b48c2aeb, 0xc9b48d32a3c9ea7, 0x58c0f00d3c9b32d, 0x25fe564be2e0be,
  0x5751d275fe4fa02, 0x1e0996f13c3f1dd, 0x4388ed5c974e0b8, 0x4f8be985a180963, 0x6f13c5751d275fe, 0x2e0785649966cdb, 0x4388e1bb5725d38, 0x2fa407026168563,
  0x66cdb6f11d2753e, 0x6850e1bb571e099, 0x6f2407018040261, 0x985a10d83a66cdb, 0x66cdb901c060100, 0x40261995a5918d5, 0x3e99b36cdf90180, 0x7fa02d6d0069646,
  0xa0a0258d3c7f5dd, 0x7f8be58f277f49d, 0x6f13c3f12e088b8, 0x775fe4f8be7f55d, 0x7f8bec9e8258dfd, 0x8ae59019b68427, 0x6859b6f13c3f12e, 0xb95bc5764070261,
  0x9853e2f9c0985a1, 0x4f15d27409a09dd, 0x5655d4f8be2e099, 0xa09dd1bb5c4753e, 0xbaf0691aebc1e67, 0xd5b5c4f11d6964a, 0x1bb5c4f1fd4b86e, 0x6f121d5b5c47543,
  0x685c250a61785a1, 0xa19dd5751d27661, 0x2e13c3f0bea0b06, 0x5659b7f55dc9e67, 0x78ee5995fe4fa40, 0xa09c2c1a86919dd, 0x985a1c9f0799f2b, 0x99e40c1a8691a8c,
  0xc328cb9665c9f07, 0x919c6c2a4abae6b, 0x79f0a92aebc1a86, 0xa326199646c9e67, 0x4f11da0a869af0c, 0x4f11d4b86ed5b5c, 0xd5b5c4752e1bb5c, 0x2641f2f96380aa3,
  0x565dd275382e078, 0x265632e0be80878, 0x564992e0782f959, 0x775382e0782f897, 0xa0a024b88ed5c99, 0x7751d78d3846078, 0x4b90ed5dbc4f0fc, 0x7751d985a1a09c2,
  0x70a4699de766dbc, 0x91a679026168682, 0xa303299c2d564be, 0xc9e67b2aeb9af0c, 0x99e4a9ac1699e6b, 0xbae6bb9625c1a46, 0x9962569646b2a4a, 0x901c089629b2ae5,
  0x6f2eb48625c1a60, 0x71e29a05a1b2a4a, 0x91225901c0895a5, 0xc1a4699e6b901a1, 0x99eebc300dbae6b, 0x809dd4e13c48646, 0x5753c5752e02163, 0x79e8278e82809dd,
  0xa095d475e380942, 0x475e74b86ed713c, 0xd5b5c4f13e5095d, 0x6f13c3f11d4752e, 0x6f11d985a148501, 0x90261687069199b, 0x99eebc32e591aeb, 0x91a407026168646,
  0x9970a92aeb90306, 0xc2a4abae6bc1a46, 0x9af06c3265cae46, 0xc9e67a19c692aeb, 0x91b0ca3261685a5, 0xcaeeb9ae4070306, 0xc2a4a9866569667, 0x9adc0c1a86919c6,
  0x685a5c9e6779f2b, 0x50a86919c6c328c, 0x79f2bbae40a09c2, 0x68521b95a5c9e67, 0x919c692b0c27661, 0x7028270942c1a86, 0x79f2bbad384f240, 0x486e5995a5c9e67,
  0x71b0ac31dd985a1, 0xa09c250b06a1a46, 0x79f2bbae6b4f240, 0x68521b95a5c9e67, 0xa1a4671a4aa3261, 0x99de79028270942, 0x985e168521995a5, 0x3f100509c67751d,
  0x485014b90ed713c, 0x4840d0bb4c46d1d, 0x213c4b8084e13c, 0x4752ed5b5c4f12e, 0x4bb56d713c4775c, 0x405bc4f0fc4751d, 0x66dbc4766168521, 0x996469026168646,
  0x9aee5c1a86902e5, 0x99e6bc1a8691a67, 0x99e8691a4ab9665, 0x985a1a1a8c99727, 0x896460b240919c0, 0x902816852171812, 0x709dd4e09db953c, 0x9024671a6168602,
  0x809c2509e1486e5, 0x70b06719dd985a1, 0x785a1486e590202, 0x80b06a1a4671a61, 0x71a61486e599640, 0x7852199706a1a46, 0xa19c6c9ea7a0661, 0xd213c809c250b06,
  0x985e1686a3c9ea7, 0xc9ea7d234c77681, 0x90202c1a86919c6, 0xb9665c9ea7d234c, 0xa19c6d234c986a3, 0xa328178727a9f06, 0xcb6ad80b2799f48, 0x91b27a9f4cc328c,
  0xa332dab6a3c1a86, 0x79f48a22ebd330c, 0xbaeadb9727a9e67, 0xa1a46d2208c2a4a, 0x99727a9e0270b06, 0xc328ca0661a8ee5, 0xa9e67d2288c2b4c, 0xcb6adc1a8691b27,
  0x91a67a22ebc328c, 0x37c0b8970691ae5, 0xe99b5ecdb43807, 0x994550e8df901c0, 0x9190ed5836686e5, 0x5ecdbb962590306, 0x5e83a87cdf9019b, 0x3545587ee599625,
  0x1bb560d97ac1a46, 0x37d7b36e1f8950e, 0x5e8d51561f5e83a, 0x9121f4386ed5836, 0xb96658957b36ec4, 0x913065e83a87cdf, 0x996253545587ec4, 0xd58365eac4912e5,
  0x87ee599706c290e, 0xb1306c2acabae6b, 0xc283aba6ca5ecdb, 0x702c487d9f5e8d5, 0xc2acab966589640, 0xbae6bb1244c1a46, 0xb2a4ab9665896e9, 0x8a6ebb128671b0a,
  0xc2aca68625696e9, 0x69629901c0b1244, 0x919c6c2a4ab9665, 0x695c7bae6bc1a86, 0x9124a985a1b9625, 0x901c066cff99640, 0x90306919a1b9665, 0x66e40401a509ae5,
  0x6952e2386ed5b5b, 0xd6d9b90100b9665, 0xc1a46c290e2386e, 0x66d1b90100b95a5, 0xb970abad2ed5897, 0x92aeb4e11b4f240, 0xd711b400fc475a5, 0x902814859b7006e,
  0x91b0a4f2e599727, 0xa9eeb9ac9dc1a86, 0xc2b0ca3138b9727, 0xbae6b77706a1b48, 0xd330ca3202c9ea7, 0xab6a3c1a86d224a, 0x99de7d2288bae6b, 0xa332dab6e5c9ea7,
  0xa2208c2a4ad330c, 0x91b27a9e6779f48, 0xc332dab602c1a86, 0x99de771e08bae6b, 0xb95a5c1a86919a6, 0x79dc792aeb709e3, 0x67d80685c269646, 0x901c0602c466e1f,
  0x912e59962587d9f, 0x87e4070180686c4, 0x912e599625c1a46, 0xba70ab2aeb902c4, 0x912e599625c1a46, 0xc2aca92aeb9aec4, 0x895a5c1a46ba629, 0x9aec491184b9665,
  0xba629c2aca92aeb, 0xb966569706a19c6, 0x9ad9f901c060184, 0x89706a1a4671b0a, 0x901c0601a1b9665, 0x719c792aeb9ae1f, 0x91a4068644895a5, 0xa0b06a19c699e6b,
  0x9af06a1a679ae61, 0x822ad79e8699de7, 0xa0a02a8de358f48, 0x2faa358f48820be, 0x5751d2753e02748, 0x1e0996f13c3f1dd, 0x4388ed5c974e0b8, 0x2766168682809c2,
  0x1e19b6f13c7751d, 0x4388ed5c974e0b8, 0xa09c278d6391a67, 0x4749d901c0985a1, 0x5659b6f13c7755d, 0xa09c2b964699cb8, 0x4f8be901c0985a1, 0x1e09966dbc4f11d,
  0xc1a4699d0e23b57, 0x70100985a1b9665, 0x43b571e1bc27640, 0x986e5995a5c1a46, 0xa1a46c2aeb66d00, 0x9ae40702e599706, 0xc19c699f0a92aeb, 0x985a1486e5995a5,
  0x485a571a4abae6b, 0x8093c775c66f1c0, 0xd31e358f2757682, 0x58f4882327ab682, 0x575bc4f0fc4b822, 0x68727a09c27753e, 0x99d2e08b2dd3261, 0x6f13c3f24091b27,
  0x901c0985a1d319b, 0x68646cb59b6f15d, 0x776464fa4070261, 0x985a1c9e67a09c2, 0xcb640c1a8691b4c, 0xd330ca3265c9e67, 0x99de79af2dc1a86, 0x4f11da0a86a3327,
  0xd713c4b86ed5b5c, 0x1bb5c4f12ed586e, 0xd713c47756d711d, 0xd713c4752e1bb56, 0x79f56d711d4b86e, 0xd209da0942a8ea7, 0xd22a358e08c9ea7, 0x25c7827602024be,
  0x820b8a8d634bb57, 0x1e0992f9632fb48, 0x23b577749d4e0b8, 0x58f27a9e828092e, 0xd22888213ca8de3, 0x7751d4f8bea0a02, 0xa09e358f27a9de7, 0x70b27a20996f0fc,
  0x43b579007866da1, 0x4f11d685217080d, 0x685214053866dbc, 0x485016f13c5751d, 0x4f11d4f9c0401a1, 0x475c06852166dbc, 0xc199b70261685bc, 0xc1a46901c0985a1,
  0xc1a4690261b9665, 0xc1a4699c08b9665, 0x4e19b4f11d90261, 0x47640b9665c1a46, 0xc1b0abad3c7755d, 0x575fe4fa8280ae5, 0xa8f27a9f0acaeeb, 0xa8f48caf4cc31fe,
  0x91a67d234ccb6ad, 0x9199b6f24098706, 0xbae40986e599706, 0xbaee59970691b0a, 0xcaf4cb9706c2b2b, 0xd330cc9de7d328c, 0xa332bbae6bcb6ad, 0xd22888224ad330c,
  0x79eebab706919c6, 0xb966569727a9e67, 0x92b0ca326178d63, 0xc1a4671a888230a, 0xbae6b4fa82809c2, 0x78ee5995a599de7, 0x919c6929dd985a1, 0x809a169640701c2,
  0x78d634f1dd4753e, 0x5749da0a0250aa3, 0xc9ea779f48a2208, 0x4f8bea0942a8de3, 0x2e0787755d4749d, 0x4f0bea0b27a232d, 0x79e8c4bb571e099, 0x2393c4f9425751d,
  0x2e08ed5d1725c78, 0x475584e0b856497, 0x4e0b81e15d2753c, 0x4f9582e12ed5c97, 0x5615d2653c
] (by decide +kernel)⟩

private def leaf_88 : PLift (ValidRefute st_75R) :=
  ⟨refute_of_checkOps st_75R [
  0xd5b5745c971f08e, 0xd8db2e1bc4386e, 0xe8db4386e0d0d5, 0x238db438d5d5836, 0x4dd1725c780e8db, 0x4388e1b8d5d5b57, 0x25cb81e0fa6f13c, 0x4388e1bb574dd17,
  0x66cdb6f13c575a1, 0xd5d3745cb81e159, 0x475fe701a143836, 0x66cdb6f13c7755d, 0x785a1354365643a, 0x66cdb775fe4f9c0, 0x100685c278cfa
] (by decide +kernel)⟩

private def leaf_89 : PLift (ValidRefute st_71R) :=
  ⟨refute_of_checkOps st_71R [
  0x4b90e357560d86e, 0x9019b36dbc5e8fa, 0x87d9f5e8fa3543a, 0x5e83a9018066cdb, 0xb12443561f67ee5, 0xb96255ea4070180, 0x43801896c49121f, 0x3e99b36dbc87e40,
  0x901c0b12e515436, 0xb96254b90ed599b, 0xb1244b9625b2a40, 0x686e5ba59b36dbc, 0xb297a901c060261, 0x912e987d80486e5, 0xb9665ba6ca6f2c4, 0x7010091a4a985a1,
  0x9010e66da169640, 0xd8fa66cdb6f21f, 0x66e40702c4b94d5, 0x67cdf902e58957a, 0xb1244b9625b2a1f, 0xb2921b96e9901c0, 0x70180985a1ba5bc, 0x37e61b966589640,
  0x5e83ab1244b2a1f, 0x1561fb9665ba629, 0xd597ab130a928d5, 0xc299f996e94b90e, 0x6866b66dbc70306, 0x98261
] (by decide +kernel)⟩

private def leaf_90 : PLift (ValidRefute st_67R) :=
  ⟨refute_of_checkOps st_67R [
  0x36e1f5e8fa35436, 0xd58365e8d51543a, 0x66cdb3561f4386e, 0x901800d97a3e83a, 0x1557a0e99b87d9f, 0x5ea1f67e40600d5, 0x87d2e4386ed5836, 0x5e8fa9018066cdb,
  0x6024466e1f67e25, 0x9024487d9f89640, 0x66cdb4381c91225, 0x66cd5154365e8fa, 0x67cd5154365e83a, 0x43855d58365e83a, 0x4b90ed599f7012e, 0x7099b6f1c078521,
  0x36e1f9010e1b9a1, 0x4b90ed597a3e99b, 0x8957a66cdb87e40, 0x895bc87e4070244, 0x995a5985a148644, 0x685bc901c060100, 0x9199b87d8040261, 0x90244
] (by decide +kernel)⟩

private theorem cert_0_1 : ValidRefute (initBoxes 0 1) :=
  (refute_applyPre init_0_1 pre_66 (refute_splitY st_66 0 (by omega) (refute_splitX st_67L 6 (by omega) leaf_69.down (refute_applyPre st_68R pre_70 (refute_splitX st_70 1 (by omega) (refute_splitY st_71L 7 (by omega) leaf_73.down (refute_applyPre st_72R pre_74 (refute_splitX st_74 2 (by omega) (refute_splitY st_75L 25 (by omega) leaf_77.down (refute_applyPre st_76R pre_78 (refute_splitY st_78 7 (by omega) leaf_80.down (refute_applyPre st_79R pre_81 (refute_splitY st_81 3 (by omega) leaf_83.down (refute_applyPre st_82R pre_84 (refute_splitY st_84 13 (by omega) leaf_86.down leaf_87.down))))))) leaf_88.down))) leaf_89.down))) leaf_90.down))

private def init_0_2 : Vec32 Box := initBoxes 0 2

private def pre_91 : List Nat := [0x823211883e87a]
private def st_91 : Vec32 Box := applyPre init_0_2 pre_91

private def st_92L : Vec32 Box := splitXL st_91 7
private def st_92R : Vec32 Box := splitXR st_91 7

private def leaf_93 : PLift (ValidRefute st_92L) :=
  ⟨refute_of_checkOps st_92L [
  0xd85736c5b3f12e, 0x4f11b36c5b3f0f6, 0x6f12e2b88ed71bc, 0x3d8362bb5715cb8, 0x6f13c3f0b846c5b, 0x6f0db4b8ae23b5c, 0xda612bb5715cb8, 0x354b866d1b16cf6,
  0xd83ad71bc4f0fc, 0x36e615392e2b88e, 0xd71bc4f0fc3551b, 0x2b88ed5c572e03a, 0x3d83636e615392e, 0xe99b36dbc4f0d5, 0x901c0985a115cb8, 0x66cdb16cd53d836,
  0x69a10da407003a, 0xd5c572e19b2b88e, 0x901c0538ae3d836, 0x901c0684b85659b, 0x7f93e785597755d, 0x5392e022827755d, 0x66cdb4f0fc775e1, 0x809c2354d65643a,
  0x7755d7f93e901c0, 0x686027094278dbc, 0x78e46775fe985e1, 0x91a4040261685c2, 0x3f11b36c5b401a5, 0x5388e1d85a36f5c, 0x36dbc4f0fc775e1, 0x508d55643a66d1b,
  0x985e168682809c2, 0x7755d7f93e901c0, 0x9964666cdb6f13c, 0x68682809c2509e3, 0x7fa4070100985e1, 0x58e65696467755d, 0x68682809c2509e3, 0x7753e90100985e1,
  0xa1a467199b36c5b, 0x785a1a09c278e65, 0x36c5b901c040261, 0x709a5919c699d9b, 0x1d85a36c5b401a1, 0x6f13c3f1dd5392e, 0x5392e2b99b46f5c, 0x6f13c3f1dd701a1,
  0x701e1538ae66f5c, 0x809c2508b87755d, 0x4fa0278d59575e1, 0x2f963575fe
] (by decide +kernel)⟩

private def pre_94 : List Nat := [0x8b588]
private def st_94 : Vec32 Box := applyPre st_92R pre_94

private def st_95L : Vec32 Box := splitXL st_94 2
private def st_95R : Vec32 Box := splitXR st_94 2

private def st_96L : Vec32 Box := splitYL st_95L 1
private def st_96R : Vec32 Box := splitYR st_95L 1

private def pre_97 : List Nat := [0x2]
private def st_97 : Vec32 Box := applyPre st_96L pre_97

private def st_98L : Vec32 Box := splitYL st_97 25
private def st_98R : Vec32 Box := splitYR st_97 25

private def leaf_99 : PLift (ValidRefute st_98L) :=
  ⟨refute_of_checkOps st_98L [
  0x3f12e3db5715c8e, 0x3d83636c5b985bc, 0x985bc3f24066d1b, 0x3d8360eb0636c5b, 0x89a1901c03559b, 0x5ecdb6f19c3f12e, 0x984d50d8570e99b, 0x46f063e8db90180,
  0x6f0fc9018066d7b, 0x5ecdb9852e23b5c, 0x15cfa0e9bc67306, 0xd99b5ec5b60261, 0x36e4060306354f6, 0x602e59959b5ed1b, 0x3e9bc3f21f67e40, 0x5ee40986e599646,
  0xb9665897069199b, 0xc2aeb87d9f90180, 0x91184b9625c1a46, 0xb2a4abae1f902c4, 0x92a44b962569629, 0xd71bc6712e481a5, 0xa066123b5715d9b, 0x3d857c1a46c9e40,
  0x91b0ab96659019b, 0xc2ae5caeeb9af06, 0xb972792a8ccaeeb, 0x92a8ccaeeb9af0c, 0xbae6bc32e5c9f06, 0xc1a4671a4aa332b, 0xc3261b9665c9eeb, 0xc1b0a
] (by decide +kernel)⟩

private def pre_100 : List Nat := [0x844687a]
private def st_100 : Vec32 Box := applyPre st_98R pre_100

private def st_101L : Vec32 Box := splitYL st_100 8
private def st_101R : Vec32 Box := splitYR st_100 8

private def leaf_102 : PLift (ValidRefute st_101L) :=
  ⟨refute_of_checkOps st_101L [
  0x4f0fcd75dd4754e, 0xa09c2238f636c5b, 0x3d8db16dbc3f1dd, 0x1f27985e1a09c2, 0x23b571d85716cfc, 0x5094ed5f5d7754e, 0x66d1b36c5b6f0fc, 0x4f261684d50d83a,
  0xc1a863e99b36dbc, 0x7764070261785a1, 0x70942c1a8699d9b, 0x40261785a148682, 0xa1a46c9e67901c0, 0x47640985e1a0b06, 0xcaf0c66cdb6f0fc, 0x99706a1a46c9e67,
  0x985e16868270ae5, 0xcaeeb9af0c3ea40, 0x69706a1a4671b27, 0x985a148682b9665, 0x66d1b36e4070100, 0x919c699e4abaf0c, 0x36cfc401a1485a5
] (by decide +kernel)⟩

private def pre_103 : List Nat := [0x129]
private def st_103 : Vec32 Box := applyPre st_101R pre_103

private def st_104L : Vec32 Box := splitYL st_103 8
private def st_104R : Vec32 Box := splitYR st_103 8

private def leaf_105 : PLift (ValidRefute st_104L) :=
  ⟨refute_of_checkOps st_104L [
  0xa09c23f1dd4754e, 0x775c250a61785bc, 0x7754278727a09c2, 0xd8576f002c9e82, 0xc1a8653b5798476, 0xc9cfca09dd47667, 0x354553d83615c1d, 0x4b88ed5c571d8fa,
  0x3e8db354553f036, 0x15cfa46cdb3d876, 0x46c5b6f0fc4bb57, 0xd5e61238fc484f6, 0x77667c1a865392e, 0xd766153809c9e82, 0xd75ddc194e4bb57, 0xc9dbca0a627092e,
  0xc1a86c3261905e1, 0xcaeebc328270b26, 0x50a4abaf0c90727, 0xa0a6270b0677661, 0x6f306c326148727, 0x3d9bc79a617866b, 0x3f306a199b46e61, 0x3db0616e6199dbc,
  0x685bc3f24066d1b, 0x901c0c199b16e61, 0x66d1b985e1684f6, 0x3f2407028250b06, 0x486e59972799dbc, 0x9199b77661785a1, 0x901c0a09c2c1a86, 0x785a1b9665c9e67,
  0x40282c1a8691a61, 0x66ee59972799e40, 0xc1a86919c6c2b0c, 0x99727caeeb9ae40, 0x71b0ac3261486e5, 0xcaeeb9af06a1a46, 0xb96656972799de7, 0x71b0ac328c68521,
  0x6f1c0a09c2c1a86, 0x26199e6b
] (by decide +kernel)⟩

private def pre_106 : List Nat := [0x129]
private def st_106 : Vec32 Box := applyPre st_104R pre_106

private def st_107L : Vec32 Box := splitYL st_106 4
private def st_107R : Vec32 Box := splitYR st_106 4

private def leaf_108 : PLift (ValidRefute st_107L) :=
  ⟨refute_of_checkOps st_107L [
  0x7f93e565392e099, 0x2e099015dd5751d, 0x4f9595392e2bb58, 0x70aa378ddd575fe, 0x809e1a8dfea0a02, 0x7f93e538ae07a82, 0x5392ed61bc7755d, 0x78682809c2a8de3,
  0xc19dd575fe4fa61, 0x78682809c2a8de3, 0x78f27d21bc775fe, 0x78521a0a0270aa3, 0xc9ea799f48a2261, 0xa0a02a8d63c1a86, 0xa9e67d22886f261, 0x7fa61a8f06a1b27,
  0x99de7d2288caf0c, 0xa8f06a19c6c9ea7, 0xcae6bd330ca332d, 0x71b2799de7d2288, 0x9af0ccb66170b06, 0x6f1dd575fe4f94e, 0x809c2a8de32e099, 0x4e5dd7fa6178682,
  0x7fa8280aa3c1959, 0x70aa378f27d21dd, 0xa9e67d2288a0a02, 0xa226178521a0b27, 0x80b06a1b27a9e67, 0xc9ea799e886f282, 0xa1a67d234c986a3, 0xa3327a9f2bcb706,
  0x9af2dab748d330c, 0xa3327a9e6779f2b, 0xa0a02a1a888234c, 0x4e748d32a3c9ea7, 0x7755d475fe4f959, 0x7fa82809c2a8de3, 0x7860270aa378dbc, 0x99e8280942c1a61,
  0xa9e8270a8677727, 0xc1a86985e148727, 0xc9ea799dbca0a02, 0xa1b48a2261a8d63, 0xc9ea799f2b7fb06, 0xd2288d330ca8de3, 0xcaf2da0a0270b06, 0x986a3c9ea799de7,
  0xd22888234cc328c, 0xcae6bcb6adc1a86, 0xa3163c9ea799de7, 0x80a86d22888234c, 0x2a3a9ead7fa82
] (by decide +kernel)⟩

private def pre_109 : List Nat := [0x4948a]
private def st_109 : Vec32 Box := applyPre st_107R pre_109

private def st_110L : Vec32 Box := splitXL st_109 3
private def st_110R : Vec32 Box := splitXR st_109 3

private def pre_111 : List Nat := [0x8a49529]
private def st_111 : Vec32 Box := applyPre st_110L pre_111

private def st_112L : Vec32 Box := splitYL st_111 22
private def st_112R : Vec32 Box := splitYR st_111 22

private def leaf_113 : PLift (ValidRefute st_112L) :=
  ⟨refute_of_checkOps st_112L [
  0xc1a469ac2cb2aeb, 0xb2a4abad5db9625, 0x6f1217182789646, 0x4f1215392ed5f5c, 0x685217080d775e1, 0x16dbc3f1dd985e1, 0x809c250b063d8db, 0x670fc985e168521,
  0x1d8360e8db16dbc, 0x4860270942c18f6, 0x7755d90261785a1, 0x36c5b0edbc670fc, 0x354f60db5715d7a, 0xb9625697069194e, 0x90180985a180963, 0xecfc7755d7fa1f,
  0xd97a0e91b36c5b, 0xc1a46b2a4abacd5, 0x58ec4b9665895a5, 0x6f19c7fa1f809e3, 0x8a70ab2a4abad7a, 0x91184b962569706, 0x90180985c278ec4, 0x8a6cabae6b87cdf,
  0x37d806122569646, 0xc1a4677661785c6, 0x57602509e180942, 0x9dfe565fe2f9dd, 0xc1a46985a1485c6, 0x670fc68521035a5, 0x66c5b3f1003d85b, 0x902656959b900f6,
  0x71a6b99706919c6, 0x696469852169646, 0x9199c9852171920, 0x775fe78602481a5, 0x58e027094278d63, 0x53b5d575fe4f9e1, 0x57686d753e50963, 0x4840d6002668427,
  0x5392e23b57d71bc, 0x23b5c771bc4f121, 0x57661486828092e, 0xa194ed5ddc6f13c, 0x79d5d7fa61a0a02, 0x7faa378e86a9e67, 0x4706985e379e88, 0xb962569640905a5,
  0xb9629b2aeb0a900, 0xbac116121f60184, 0xb1184715a58a6ca, 0x901804810098641, 0x697068a6ca16e1f, 0x60120402c4612e5, 0x8a70ab2aeb16e1f, 0xb299f602c491184,
  0xb9625715a5ba629, 0x60120402c491184, 0xba70ab2a1f67e40, 0x16d20402c4b95c5, 0x911841da29b2aeb, 0x4019f7150ed5c57, 0x6f12ed5c7616d20, 0x91184b9629b2aeb,
  0x71629b2a1f602c4, 0xb2aebc1a61b1184, 0x716c4911848a70a, 0xc2acabaf06984df, 0x716e9b124461229, 0x9870ab299f37ee5, 0x16e1fc198048100, 0xba70ab2ac4612eb,
  0x601204030a67cdf, 0x43807c1a8616e6b, 0x43b571d85716da5, 0x986414845b6f12e, 0xb9625715a5c1876, 0xc2acabad2ed5c57, 0x9ad2098521b1184, 0x719bc3f21fc1a29,
  0x66c5b98641b1184, 0x486e5715a5c1ae9, 0xc287667d8048261, 0x4bb57d71bc48306, 0x715c66f2619066b, 0x46cdb16cfc401a5, 0x2385bd71804019b, 0x6010066d9f37d2e,
  0x6954ed5c5777240, 0x66d1b36c5b67ee5, 0x77640701804030a, 0x37e61b96eb9addc, 0x4f306a191b36c5b, 0x776824b88ed71dc, 0x53b5715ddc6f282, 0xc1a863d8d698641,
  0x46cdb776e5895a5, 0x60100a09845e99b, 0xb966779ddc67e40, 0xc299b46dc040282, 0x70261c1a8671a67, 0xb2aeb71a679adbc, 0x60244612e589629, 0x716446122571629,
  0x61229b2aebc1a61, 0xb118487e2571644, 0xb9625c1a2998641, 0xb2ac4912cabae1f, 0x896419122571629, 0x99eeba302db9646, 0x92aebb9706a1a46, 0xc2aeb9af0679f0a,
  0x79f06a1a469ad42, 0x9aee5c1a4671a67, 0x48b06a19c6c2aeb, 0x99de79ae61a0942, 0xb2aeb771dd485c6, 0xba64abac160bea7, 0x485c592ae571646, 0x4e41929bcb9641,
  0x3f121089220a1e7, 0x984f666cdb16dbc, 0x9199b36c5b3f100, 0x403060870abaf06, 0x3d8360e99b36c5b, 0x5e83a66cdbbacd5, 0xe8df6030a35436, 0xe8db37d800097a,
  0x87d7a3543615d7a, 0xba629b1225b1244, 0x8966b9130ab2a4a, 0x8a6ebb1184c1a46, 0xb2a4a87cdf896e9, 0xba6299aec46130a, 0x91aca92a1f37e25, 0x896295eac491184,
  0x5e83a36cdf6021f, 0x66d1b36cd53d836, 0x6f0df701805e83a, 0xc1a61685215e83a, 0xbac8ed70fc60100, 0xc299b46cdb16cdf, 0x2383615d7a0eb5c, 0x68457c1a4671a6b,
  0xd85700a4060036, 0x4b8f61db5715476, 0x66d1b3d92ed5d1b, 0x23b5c6f0fc901c0, 0x7199b36c5b985a1, 0x3ea4060100c1a46, 0xb96eb92cf615d7a, 0x601a59299b67da1,
  0x6f07615d1b16cfc, 0x6f0fc985214bb57, 0x6f1c646e614bb5c, 0x489e7a09dc4892e, 0x575fea0a02509e7, 0xa9d4ed5d59d75dd, 0x99d638215d7fa02, 0xcaeeb9870691b27,
  0xc2a4abaf06a1a46, 0x91b2b9af27a9e67, 0xd328c895a5c1a86, 0x69646c9ea799eeb, 0x895a5c1b0a92a25, 0x919c6d328ccae6b, 0x69727a9e67ab686, 0xcaf06919c698625,
  0x71a6704aadd3225, 0x2b88ed726148686, 0xd71dc48686a9d2e, 0xd5ddca9d2e2b88e, 0x775632e208538ae, 0x78d437f93e2f959, 0x809e3565fd7755d, 0xa1a2992a6ba8dfe,
  0xbad806122569706, 0x611638a608b2aa7, 0x895a5919c69ac2c, 0x67d80401a148584, 0x401a14852e23b5c, 0x4b88e16f5c67d80, 0x3db5715c5b70100, 0x4bb5766f5c68521,
  0xd1ea7a1a616f1c0, 0x58f47c9e67a2208, 0x9af06a19c6d332d, 0xa332dd1f27a9f2b, 0x58d43a9dc6a2208, 0xd71fd5753e82121, 0xd75fd4f96350d4e, 0xba629821fda8d4e,
  0x8a70ab2a4ab12e5, 0xb970a92a6bba649, 0x92aebb970691a6b, 0x9ae2569706c2aca, 0xba6498a70ab2aeb, 0x92ae9b122988265, 0x91a656966bc2aca, 0xb2ac4696eb88306,
  0x70120401a188229, 0x6f1204b88e16f5c, 0xd8576f12e23b5c, 0x16d217010066cf6, 0x4388e3d8760db5c, 0x985e17185515c5b, 0x8094278682c19dd, 0x7f8bea09c27755d,
  0x775fe80942565e1, 0x6f0017f963a0a02, 0x50aa779f06a1a61, 0xa8d63c9e67a0a02, 0x79dfec1a867195d, 0xd2208985e1a8ea7, 0x99e82809c250b06, 0x576a378d63c9ea7,
  0x70b06a1b48a2208, 0x99de77f93ea0a02, 0x986a378d63c9ea7, 0xc19c6d2288821dd, 0xcad3ea0a0270942, 0x475e148727a9e67, 0x6f202c1a86d234c, 0xc9ea799f2b9af2d,
  0xd2288d328c98521, 0xcb6ad6f306a19c6, 0xc9ea799de7cae6b, 0x8234ca326178521, 0x70942c9a8671b48, 0x79e8ccb5bca0a02, 0xa1a616f1dd785e3, 0xa0a0250aa779f06,
  0x7195da8d63c9e67, 0xa8ea779dfec1a86, 0x50b06d2208985e1, 0xc9ea799e82809c2, 0xa2208576a378d63, 0xa0a0270b06a1b48, 0xc9ea799de77f93e, 0x821dd986a378d63,
  0x70942c19c6d2288, 0xa9e67cad3ea0a02, 0xd234c475e148727, 0x9af2d6f202c1a86, 0x98521c9ea799f2b, 0xa19c6d2288d328c, 0xcae6bcb6ad6f306, 0x78521c9ea799de7,
  0x71b488234ca3261, 0xa0a0270942c9a86, 0x785e379e8ccb5bc, 0x1dd
] (by decide +kernel)⟩

private def leaf_114 : PLift (ValidRefute st_112R) :=
  ⟨refute_of_checkOps st_112R [
  0xa15d9182cd332b, 0x485c203706985c2, 0xa092ed5f5c771bc, 0x79d2ed71dc78521, 0x709c604b0698522, 0xc1ae691a6b775e1, 0xb9a460b2ca92b2b, 0x3f0224000cb2a25,
  0x16e406010016d9c, 0x4022591821b9625, 0x1d83615d9b36c5b, 0x66cdb90180354f6, 0x4b8d50db575e83a, 0x87cdf90180b9625, 0x37ec4612e58957a, 0x911848a6ca6721f,
  0x87d9f37e4060100, 0x60100612255e8fa, 0x15d1b16cfc36cdf, 0x485c27754ed5c76, 0x1d9bc46c5b6f0fc, 0x5392e23b5715d21, 0x16cfc774f66f0fc, 0x3d8766f1c215d1b,
  0x7712e4bb5746d21, 0x71a617868270b5c, 0x48727cae8270b06, 0xc9d2ed71dca09e1, 0xa0b0c771bcc9e82, 0xa1b27cae6b98521, 0xc9f2bc328c77306, 0x69640701a1a3282,
  0x913069198099625, 0x61306919c699625, 0x601a199625911a4, 0x613069199f37dc0, 0x6966b67cdf70244, 0x37dc0601e199625, 0x709847197a87d9f, 0x70b0671a6b601a1,
  0xa330671b2b9ae61, 0x71a61709e7a332b, 0x771bca3121caf06, 0x485c2489e74bb5c, 0x565dd575fe80942, 0x58dfe8082d7fa02, 0x7f963575008080c, 0x4005b670fc4b808,
  0x4b836d5c571d85b, 0x401c2670fc7754e, 0x6026166cdb16d80, 0xd5c5766cdb3d876, 0x774366014e4b88e, 0x985c2355bc670fc, 0x5e99b36c5b60100, 0x36cf61da1f90180,
  0x5392e23b5715d9b, 0x37c365e83a90180, 0x355bc670fc7761f, 0x16d80400e0985c2, 0x602465e83a66cdb, 0xd83a36e1f37e40, 0x61225354553d876, 0xe99b36e1f37ec4,
  0x602c43543615d7a, 0x48202612295ea1f, 0x9b06985bc6715d, 0x66cdb16d0008580, 0x600d53d8760d857, 0x4b8d5d5d7a66cdb, 0x87d7a87e406014e, 0x48682709bc671dd,
  0xc1e6760281985e1, 0x67142c1a8691b27, 0xa066189727cadbc, 0x99f0c77640600e0, 0x89706a1a46c9f07, 0x5e83a87cdf70984, 0x486c4c1b27caf0c, 0xc1b0c3545587e61,
  0x984365e9bc672c4, 0x87cdf9018038281, 0xb966589706918d5, 0x87d9f37ec491184, 0xc1a8691aeb9ad7a, 0x87d80b12e599625, 0x99ee9b2a4abae6b, 0xbaec489706b9a46,
  0x4f1217080d46eca, 0x4854e4bb57d71bc, 0x4f15d4753e4f15d, 0x9875d4f94ed755d, 0x6f261485c609f06, 0x99e81485c69af06, 0xc9f2bc1a86c3327, 0xd5c7615c02caf0c,
  0x709bc3f1dd5392e, 0xc9f07a066178521, 0xcaf0c6f0fc80942, 0x16ddd5768198563, 0x70b06a1b27c1e67, 0xcae6bc328c1d9fe, 0x15e6178521c1b27, 0x80942c194e23b57,
  0x15c5b7755d58cfc, 0x485e31d9fe4f9c2, 0xa194e4bb57985e1, 0xc9f2b6f0fc70b06, 0x79dc7a311b77681, 0x6f11b3d9c76f1c2, 0x71a6771e8198521, 0x685216f1c0481bc,
  0x9adbc7030671a61, 0x57640701a180a61, 0x919c6049fe58ee5, 0x719bc90261685c2, 0x90261785a148646, 0x985a1485c250a46, 0x99646719bc3f240, 0x77640985e168521,
  0x70a65919c616cfc, 0x3d85b6f0fc98521, 0x89706918fc485c6, 0x92816c195d80a65, 0x901a1b9625696e6, 0x90244b96256964a, 0x9af0c05c2abae4a, 0xc1a4692b2bbae8b,
  0x92b2bbae8b9ae65, 0x9ae65c1a86919c6, 0x719e792b2bbae8b, 0xa2e6b99706a1a46, 0xa09c2a19c679f2b, 0x71a6779dc7a3121, 0x718270aeeb48522, 0x995a56f240601a1,
  0x87dc060261686e5, 0x901c0601a1611c6, 0x48584b96656961f, 0x985216f1c660261, 0x695c692aeb9af06, 0x4b80187d80486e5, 0x92a6bc1ae6985bc, 0xb9a616f12e89646,
  0x7862591a4a9af06, 0x575638094277681, 0x995bc901a109dfe, 0x99e4060281985a1, 0x602656968671b27, 0xa318068686c9e8c, 0x99eeb9af0cc9f0c, 0x895a5c1a4671a4a,
  0x71a6168521b9665, 0x9acfc9018061306, 0x16cdf486e5696eb, 0x3f180401c6928db, 0x895a53d8360e9bc, 0x610d536c5b37d21, 0x5e8fa0e8fc60100, 0x808d536cdf3d836,
  0xc9e67775fea05e1, 0x58e86809c250963, 0x78f277f93e785a1, 0x68665c3240809c2, 0xc9e4a90286caeeb, 0xcaeeb9ae86c3265, 0x6f14e0064aa3327, 0x70b2799ddda05a1,
  0x78665a1a46c3240, 0xa1a4671b27cae6b, 0x719e7a320270a65, 0xa05a16f14e785e3, 0xc324070b2799ddd, 0xcae6b78665a1a46, 0x70a65a1a4671b27, 0x785e3719e7a3202,
  0x91a40686656964a, 0xa19e79af06a1a65, 0xb9665912258a682, 0xb9625baf0691a4a, 0xa9de7a32e59124a, 0x7fa8280942a8f27, 0x8215da8d63c9ea7, 0xc9ea7cb6add2288,
  0x8234ca32a378d63, 0xab5fe4fa8280b48, 0x78d63c9ea779f2d, 0xa2208d31dd576a3, 0x7f93ea0a0250b48, 0x78d63c9ea7cb6ad, 0xa314e23b5d576a3, 0x78de74fa82a2208,
  0x9ad4253b57d75dd, 0xa3327a9d5dc1a86, 0x3f02270a86cac28, 0x3f1a1485c6985bc, 0x601a1485c6985bc, 0x601a171a616f0fc, 0xd5c760d85716c07, 0x98641485bc3f12e,
  0x1d8fc7199b36c5b, 0x15d9b36e41684f6, 0x3f0366012e23b57, 0x9864168521355bc, 0x7197a0e99b36c5b, 0xe8fc87cdf90180, 0x905a1894d53d836, 0x5e83a66cdb16e1f,
  0x37e4060100894d5, 0x154760d97a0ea1f, 0x15d7a0e8db87e25, 0x4b88e354550db57, 0x154765e83a87cdf, 0xdb5715dbc3f21f, 0x685214b8d5154f6, 0x3e83a66d1b36e41,
  0x60100894d50d97a, 0x5e8db3f21f37e40, 0x4019b46cfc61225, 0x7199b985a16f1c0, 0x70b5c771bc4b9c0, 0xc9e6779de1a0a62, 0xc3261a0b06a19c6, 0xa19c6c9e67cae6b,
  0x9af0ca326148706, 0xa19c6c9e6779f2b, 0xa312ed71dc78521, 0x50a8679f2b489e7, 0x565dd575fea0a02, 0x7fa8280b27a9f4c, 0xa8d63c9ea799ead, 0xc1a86d22888230c,
  0xc9ea799de7cae6b, 0xd330ca32a378d63, 0x70942a19c6d2208, 0xcb6ad7f93ea0a02, 0x78d63c9ea799de7, 0xc328c7755d986a3, 0x50b06a19c6a2208, 0x9adfe4fa82809c2,
  0x5766178d6399de7, 0x70942489c653b5d, 0x11d4853e
] (by decide +kernel)⟩

private def leaf_115 : PLift (ValidRefute st_110R) :=
  ⟨refute_of_checkOps st_110R [
  0x4e0b856499574ae, 0x5751d2f8ae23b58, 0x2b88ed60b8265dd, 0x7f93e564b83f12e, 0x265e37f8be7755d, 0x4b88ed61fe70959, 0x575c26852178d4e, 0x809c215dbc3f1dd,
  0x16dfe4f9e168521, 0x68521809c278cf6, 0x46c5b6f0fc77500, 0x401a1709e33d99b, 0x8e1d85bd70fc
] (by decide +kernel)⟩

private def leaf_116 : PLift (ValidRefute st_96R) :=
  ⟨refute_of_checkOps st_96R [
  0x901c066d1b3d857, 0x66c5b985a16f0fc, 0x66da13d876901c0, 0x16ee53da40d5c57, 0xd5c57b94769019b, 0x16dbc3f0f65392e, 0x66e40702616859b, 0x986e59970691876,
  0x9194e4bb5715e40, 0x985bc3f2e599706, 0x996eb6f3069191b, 0xc2aebc1b0a986e5, 0x1d8576f2404b81d, 0x5ec5b986e5994f6, 0xc1a46c28f615d9b, 0x896eb66d7b87e40,
  0x8970a87e40612e5, 0x239a592aeb912e5, 0x5392ed5dbc9012e, 0xc29bc3f261b9665, 0x66ddd985e1c1a46, 0xa09c250ae5c1aeb, 0x486e59970abae40, 0xc2aeb77661785a1,
  0xa09c2c1a86919c6, 0x9966792a6b6f240, 0x261
] (by decide +kernel)⟩

private def leaf_117 : PLift (ValidRefute st_95R) :=
  ⟨refute_of_checkOps st_95R [
  0x4b8f60db5715c8e, 0x6f0fc7759b46d4e, 0x46cf60d8db16e61, 0x685bc3f2407019b, 0x7030666cdb16e61, 0xb96653d8360ea40, 0x918d566e61785a1, 0xa46b966590306,
  0x6f0fc776409852e, 0x786e5c187615d1b, 0x9194e4bb576f261, 0x9970691aeb98706, 0xc1b0a6f0fc776e5, 0x66e61785a1a09c2, 0xc2a4068542c1aeb, 0xa1b0abadddb9665,
  0x486679ae8270b06, 0x4b9bc709c6985e1, 0x36dbc3f1dd90261, 0xb97063d8d615d1b, 0x66d7b36dbc985e1, 0x70100987069197a, 0xb9665c1a46bae40, 0xc1b0a5ecdb985e1,
  0x70b0a776eb5e942, 0x90100c1a46985a1, 0x66d7b36c5bb96eb, 0xb96253d97a9024a, 0xb96409124a66e1f
] (by decide +kernel)⟩

private theorem cert_0_2 : ValidRefute (initBoxes 0 2) :=
  (refute_applyPre init_0_2 pre_91 (refute_splitX st_91 7 (by omega) leaf_93.down (refute_applyPre st_92R pre_94 (refute_splitX st_94 2 (by omega) (refute_splitY st_95L 1 (by omega) (refute_applyPre st_96L pre_97 (refute_splitY st_97 25 (by omega) leaf_99.down (refute_applyPre st_98R pre_100 (refute_splitY st_100 8 (by omega) leaf_102.down (refute_applyPre st_101R pre_103 (refute_splitY st_103 8 (by omega) leaf_105.down (refute_applyPre st_104R pre_106 (refute_splitY st_106 4 (by omega) leaf_108.down (refute_applyPre st_107R pre_109 (refute_splitX st_109 3 (by omega) (refute_applyPre st_110L pre_111 (refute_splitY st_111 22 (by omega) leaf_113.down leaf_114.down)) leaf_115.down)))))))))) leaf_116.down) leaf_117.down))))

private def init_0_3 : Vec32 Box := initBoxes 0 3

private def pre_118 : List Nat := [0x8c446a51a]
private def st_118 : Vec32 Box := applyPre init_0_3 pre_118

private def st_119L : Vec32 Box := splitXL st_118 8
private def st_119R : Vec32 Box := splitXR st_118 8

private def leaf_120 : PLift (ValidRefute st_119L) :=
  ⟨refute_of_checkOps st_119L [
  0x1e0db3f07c4754e, 0x4f0fc1f11d45c57, 0x538aed75dd574db, 0x1f11715f581e1dd, 0x2bb5d7755d4753c, 0xd607836ddd3f14e, 0x6f13c1f11715e82, 0xd75dd5751d3d836,
  0xa096e538ae15c5b, 0x5751d3d8364f0fc, 0xd607836c5bd75dd, 0x15cfca096e538ae, 0x3f1dd574f60d917, 0x7087836c5b6f19c, 0xd91715e6178682, 0x16dbc670fc1f0f6,
  0x7083615e61784db, 0x1e1bc2b81a0e8d5, 0x7856e0d91715f58, 0x685c2355bc67261, 0x80b060e9fe985e1, 0x6f19c3f07c47408, 0x3dc571e17a36c5b, 0x3f19f601a135436,
  0x67d805e91b36d9c, 0x7f9806857a6f19c, 0x784d50d9bc6715d, 0x2602c1a4060261, 0x16d9c3f11d7f94e, 0x9018078cf63dcdb, 0x67e827097a36ddd, 0x602617872799e1f,
  0x99625c1a8691a40, 0xc9e6787cdfa0ae5, 0x5eac489706a1a46, 0x90180b124487d9f, 0xb2a1f37ee599625, 0x91306a1a4671b0a, 0xc9ee9caeeb5eac4, 0x87e61b9665895a5,
  0xc1a8671b0ab2a4a, 0xba72bbae6b902c4, 0xc3261b9665c9e67, 0x4f1dd475fec1b0a, 0x77640a09c278d9c, 0x7868270b2799dbc, 0xa0b06a1b2799e61, 0xc1ae6a1a46c9e61,
  0x6972792b2b9af0c, 0xc1ae691a6bc32e5, 0x71a6591a4a902e5, 0x5b94e91a619af06, 0x3f35d7755d475fe, 0x5b94e36dbc6713c, 0x90180985e1a09c2, 0x6735d7755d475fe,
  0x80ae5c196e5e9bc, 0x67e406026178682, 0xa1a46c9e67671fe, 0xa09c278ee599706, 0xc1a8691b2799e40, 0xbaf0c98682b9665, 0xc3306c9e67c2b2b
] (by decide +kernel)⟩

private def pre_121 : List Nat := [0x939a9]
private def st_121 : Vec32 Box := applyPre st_119R pre_121

private def st_122L : Vec32 Box := splitXL st_121 3
private def st_122R : Vec32 Box := splitXR st_121 3

private def st_123L : Vec32 Box := splitYL st_122L 2
private def st_123R : Vec32 Box := splitYR st_122L 2

private def pre_124 : List Nat := [0x823]
private def st_124 : Vec32 Box := applyPre st_123L pre_124

private def st_125L : Vec32 Box := splitYL st_124 25
private def st_125R : Vec32 Box := splitYR st_124 25

private def leaf_126 : PLift (ValidRefute st_125L) :=
  ⟨refute_of_checkOps st_125L [
  0x4754e45f581e0ae, 0x45c573f07ca09dd, 0x7751d984366f13c, 0x36c5bc9cfc1f282, 0x784f60d9bc45c57, 0x6f51d5382370a61, 0x36c5b6f19c3f1dd, 0x686823d83615c78,
  0x4f32746cdb3f261, 0x7751d985a16f19c, 0x670fca094e2bb5d, 0x46cdb16ddd6f727, 0x6f19c1f1a1a0878, 0x687273d83645c57, 0x16dbc6713c3f261, 0x985a1c1a86354db,
  0xe91b7751d901c0, 0x98682c1a8699c36, 0xc9e67355bc670fc, 0x6026168706a1a46, 0xcaf0c5e8db901c0, 0x895a5c1a46c9e67, 0x37e4060261b9665, 0x92aeb9af0c5ea1f,
  0x895a5c1ae691aca, 0x87d80b1244612e5, 0x53a258a6ca92aeb, 0xd60786f35d775bd, 0x99f48986a2a08ae, 0xa1a616f1171e327, 0xc328cc9e67caf06, 0xab74cc332bc1b4c,
  0xc328ccb706d226b, 0xc1b48c9e6bab74c, 0x9aeadd330ca332d, 0xa1b48c332799de7, 0x327caf2da0b06
] (by decide +kernel)⟩

private def pre_127 : List Nat := [0x13a]
private def st_127 : Vec32 Box := applyPre st_125R pre_127

private def st_128L : Vec32 Box := splitYL st_127 9
private def st_128R : Vec32 Box := splitYR st_127 9

private def leaf_129 : PLift (ValidRefute st_128L) :=
  ⟨refute_of_checkOps st_128L [
  0x5751dd79fe4f96e, 0xa8de32b9173f07c, 0x45cfc1f1dd475fe, 0x2348a0a02a8de3, 0x2bb5825c781f11d, 0x58d6ed635e7f96e, 0x6f13c3f07c7751d, 0x57682708f615c5b,
  0xc9ea746dbc3f1dd, 0x7fa6178682809c2, 0x78d63c9ea7a21bc, 0x48682809c250aa3, 0xa9e67d2288985e1, 0x4fa61a0a02a8f27, 0xd332d6f0fc7751d, 0xa1b27a9e67d2288,
  0xa0a0270aa378f06, 0xd330ca332d46e61, 0x71b27a9e6779f48, 0xa09c250aa3c1a86, 0x6f13c3f26178521, 0x99de7a226bc332d, 0x3f11d485c2509c6
] (by decide +kernel)⟩

private def st_130L : Vec32 Box := splitYL st_128R 9
private def st_130R : Vec32 Box := splitYR st_128R 9

private def leaf_131 : PLift (ValidRefute st_130L) :=
  ⟨refute_of_checkOps st_130L [
  0xa8de3475fe4f96e, 0x7f9e358e82809dd, 0x7f96380b48a8de3, 0x15c7877403d22a3, 0xc9ea75bb58a0897, 0xd211da8dfe4fa88, 0x3d87645c571e01e, 0x538aed607825d1b,
  0x46cfc3d87647457, 0x1e11b4f0fc45c97, 0x4f07c7751d53b58, 0xd62822b91d50917, 0x7fa88c9ea75b94e, 0xd7a825b80ad22a3, 0xd79fec9d6e53b58, 0xd21dda8e8378d4e,
  0xc9ea7cb68298a02, 0xd330ccb6a378f47, 0x58e6bc332d98b48, 0xa8e8378f277fa82, 0x77727cb68250b48, 0x45ddd81e8280a8c, 0x47727a9dbc4f282, 0x45f271f282a21dd,
  0x709dd476616f13c, 0x985e1c9dbc1f282, 0x6f13ca0a0270917, 0x47661786a358f27, 0x50b06a1b48a21dd, 0x99dbc7fa82809c2, 0x985e1a8de3c9ea7, 0x809c2c1a86d2288,
  0x486a3c9ea799e82, 0x6f306a1b48a2261, 0xc9ea799de7caf2d, 0xa1b48d330ca3261, 0x79f2bcb68250b06, 0xd330ca3327a9e67, 0xc1a8671b48a2208, 0x79f2bcb6ad70942,
  0x775e1a8de3c9ea7, 0x282a228c
] (by decide +kernel)⟩

private def st_132L : Vec32 Box := splitYL st_130R 22
private def st_132R : Vec32 Box := splitYR st_130R 22

private def leaf_133 : PLift (ValidRefute st_132L) :=
  ⟨refute_of_checkOps st_132L [
  0x538094840db2aeb, 0x25c7c4847c6f51d, 0x4743653857d6078, 0x6f0fc1f1a1485bd, 0x1e1bc3f11725da1, 0x474576854e2bb58, 0x1f1a1484f60d9bd, 0x901806859b6f0fc,
  0xd60786f0fc45c97, 0x66cdb16da1538ae, 0x6f51d9018040057, 0x1f1a1485013d836, 0x3559b36c5b6f0fc, 0x16cfc90180401a1, 0x45c9715d7a0e8db, 0x37d80b94f61d836,
  0x15f581e17a66dbc, 0x6014e3d8d61d836, 0xb957a66cdb37e40, 0x4761f37e4088180, 0x686c4c16e55e9bd, 0x602c4b2aeb3f21f, 0x87e29b28db16e20, 0x45c5766cf61d836,
  0x3e9bc3f22035455, 0x66d9f685843d97a, 0x9f27a09dd6f541, 0x3f07c48422011a1, 0xd91725c571e1bc, 0xd619b6f0fc684f6, 0x901806856e538f6, 0x809dd6f5fe9019b,
  0x7f98058f2768682, 0xc9e8280942a8de3, 0x68501a09dd6f563, 0x60100a8de3c9dfe, 0x80942d219b36c5b, 0x6f7273d83690282, 0x401a14068266ddd, 0x36c5bb972790180,
  0x66ee53d8369019b, 0x16d004041db9640, 0x358760d85766cdb, 0x25d7a66cdb900f6, 0xd617a37e40602e5, 0xa22a378dfeb956e, 0x6f6a3a9e8280942, 0x99da140682a21dd,
  0x9019b36c5b60100, 0x994f61d8365e8df, 0x9acd515d9bc16e5, 0x3597a90180c2aeb, 0x67d7a3e8df9966b, 0x6f240985216ed1b, 0x4066798665a1a46, 0x25c5766c5b1f100,
  0xd619b6f2403d917, 0x68501b956e538ae, 0xa8de36f5feb9640, 0x80942d228868501, 0xa9f2d66c5b40282, 0x775bd47640a8f27, 0xb9748a234c3d876, 0x66dbc6852140682,
  0x6872799f2d25c57, 0x91a8c1d87890261, 0xbae6b15e40b9706, 0x66da5918f699e4a, 0x600260d8570753c, 0x53b5825c7c48422, 0xd60971e0037756e, 0x809dd475fe5b94e,
  0x4754278dfe58c7c, 0x45c977753c1f1dd, 0x45c5753b584f142, 0x5094e2bb5d7753c, 0x1e0572bb581e35d, 0x2b93cd75184f076, 0x45d3c460782bb5d, 0x1e0aed75fd4f1fd,
  0x7f53c7f9175bb58, 0xd75fd7f94e2b834, 0x538ae45cf7d6078, 0x4f0fc7f55d4756e, 0x4856345cf71e1bc, 0x6f13c3f07c4753e, 0x475c0685171e19b, 0x15c7c4753e5b9bc,
  0x4f0fc1f11d0d917, 0x6f35d0d91715dbc, 0x45cf715c78538ae, 0x3f07c475bc4f0fc, 0xd9bc4f11715dbc, 0x6f0fc1f180475a1, 0xd9bc6011715da1, 0x1f12170180355a1,
  0x7018015da16f0fc, 0x15dbc1f0d548436, 0x3dc571f0571e003, 0x36dbc3f0d50d917, 0x37d80684d55e99b, 0x1f14148640701a1, 0x4bb5825c7c4b808, 0x701a11f1dd6f54e,
  0x701a1775bd50640, 0x901c0685bd50640, 0x1f240701a1485a5, 0x7009768541485a5, 0x5094ed61bcd75dd, 0x901c0685bc48541, 0x685bc701a1485a5, 0x475bc4f1171e07c,
  0x1e1216f07c2bb5d, 0x45f581e0ae4f117, 0x485bc3f07c4754e, 0x46dbc3f07c45c57, 0x15d4ed607825c57, 0x484766f07c47517, 0xd75dd785414847c, 0x2bb5da09c2508ae,
  0x6f1171e07c1e121, 0x785c2a0a86985e1, 0x9870691a670b661, 0x91a67c1a8691a6b, 0x92aeb9aee589706, 0x709e18964671aca, 0x99f06a19c698682, 0xa0a258a40c89646,
  0xa09c279c28c9d00, 0x99ddd90180985a1, 0x89706a1a4671b27, 0x601e16868270ae5, 0x92b2bbae8c901c0, 0x9962591b2779eca, 0x785a170942612e5, 0x71a29c2a1f60261,
  0x50ac461225c1a86, 0x9addd87dc0601a1, 0xa0ac461327caeeb, 0x92a8c7761f601e1, 0x91b2799de78a6ca, 0x91a67a328291286, 0xc9e67a30327fa02, 0x99de7c328280a86,
  0x9af0c58f06a1b27, 0xa19c6c9e6779f2b, 0x79e8c7fa82809c2, 0x809c2509e358dc6, 0x71a6779e6168682, 0x7f9a17094258e86, 0x509e3719dd6f51d, 0x475c0985a148682,
  0x71a6779cfc775bd, 0x3f11d401a148542, 0xb5fe58e02d30db, 0x58dfe80a2591a67, 0x99625616468a42c, 0x4727c1a8680ac4, 0x70100a09c569585, 0x16e82a1821c9c5b,
  0x6142b36f273d8db, 0x16d000303a36cdf, 0x36c5b3d8363e8db, 0x354550d8fa0e99b, 0xd83a66c5b70100, 0x154360e9c035455, 0xd85b4801c45c76, 0x3e83a66cdb354f6,
  0x16dc04810015436, 0x785213d87666c7b, 0x45d9b4f1c048100, 0x775c0481e148602, 0x486027094258d3c, 0x5393cd75dd985e1, 0x785a1809c2509c6, 0x709e3719dd7fa61,
  0x3dc7615d20401a1, 0x4819b1ed9c4f117, 0x685a548517475c0, 0x995a591a02785c0, 0x9adc0c1a86719c0, 0xa1a4671b27a0727, 0xa19c6995a5c9e8c, 0x99e8ca05e1c9dc0,
  0x79d63a1a4680b27, 0xa1a8c7fa6569727, 0x16d0071dc0709e3, 0x1d83625c571e07b, 0x3dc9715f581e07b, 0x16cae154f61d836, 0x896468a6ca15c78, 0xb9ae9b2ac4b9665,
  0x99e61a0a8671a6b, 0x99de7a328ca1b27, 0x7fa8280aa3c9ea7, 0x70aa378d63c9ea7, 0xc9ea779f48a0a02, 0x9860270aa378d63, 0x71b488234cab5fe, 0xd232d985a170aa3,
  0x99de7d328c685c6, 0x70942d2208c9ea7, 0x686a378f2dab602, 0x50b488234c7751d, 0x78f2779f2da09c2, 0xa31dd4766168521, 0x3f07ca09c2509c6, 0x7751d985a1485e7,
  0x709427191715c5b, 0x475213d8fc1f100, 0x1f11725c5746c5b, 0x68682896291d878, 0x9962569727901c0, 0x70180985e1686e5, 0xa0b06a1a4671b0a, 0x9ae4070180785a1,
  0x895a5c9e67caeeb, 0xa3180985e1b9665, 0xa1a4671b0ab2a4a, 0x79e29cae82b1306, 0x68665895a5c9e67, 0xa1a4671a8c985e1, 0x70180a09c261306, 0x6972799de7cae40,
  0xa321f37de168625, 0x601c250a4461246, 0x719bd37e6168625, 0x60261685a461286, 0x601a591a675ea40, 0x775a170828a0aa7, 0xa0b27785a1a09c2, 0x775e17094203b27,
  0x575425b94ed635d, 0x986629ac17c9e82, 0xcac14c9f2bbaf06, 0xa302db2830c9e08, 0x7181250c29a9de7, 0xc19e671a6168662, 0x80942cadc068521, 0x719e7a326148682,
  0x79c7c4756350de6, 0x1f11d7f92180942, 0x58d6ed620258c97, 0xa9e8ccae6bc1a67, 0x401a5905a504727, 0x1f1210891d50823, 0xd91715cdb16cfc, 0x15d9b36c5b3f0f6,
  0x90180400d53d836, 0x354360e99b36c5b, 0xb96250d83a90180, 0x1e05b3f10068403, 0x16cfc6010068457, 0x3d83645c3a66cdb, 0x6f13c3f240600d5, 0x686e58957a66cdb,
  0x37e4060100905e1, 0xe99b36c5b7751d, 0xb1184b96256957a, 0x37e406010070942, 0x36c5b6f13c3f21f, 0x8a6ca354365e83a, 0x905a14864461225, 0x4759f37e4060100,
  0xd8fa0e99b36c5b, 0x4745b3f10069455, 0x15c7816d3c3f07c, 0xd619b36ddd3d897, 0x3e9c0601005094e, 0x4019b16d1d67da1, 0x7754250d4e3d8fc, 0x50e0880aa378dfd,
  0xc2a4ab966589646, 0xcaeeb9ae2569706, 0x8a64671acaa3265, 0x719a18972799de7, 0xcae6b601c2c1a46, 0x92a8c686e5895a5, 0x68625695e7601c6, 0x79d80a0a62709e1,
  0x8966b68706919c6, 0x919c69298098ae5, 0x8a66b87ec461306, 0x686c4612e599625, 0x919c68a70ab2a4a, 0x61225bae1f60184, 0xb2a1f67da1b1244, 0xb1184b9665ba629,
  0xb2a4a87d9f70180, 0x68644c19c6ba70a, 0x70a65c2a6b701e1, 0xa8d638226b98662, 0xa8d6e2bb58d79fe, 0xa8f48a20aed79fe, 0xd22885b94ed6078, 0x8234ca3117c9ea7,
  0x7fb27a9de7d2288, 0xa228ccb47c7751d, 0x50aa358d43a9de7, 0x79e8845d3ca09c2, 0x5393c4775e485c2, 0x906e56970a92aeb, 0x6970ab2b2bbae6b, 0x99de7cae6ba3225,
  0x986416868270b27, 0xb962590180895a5, 0x8a72bbae6bc2aca, 0x79e29b12ca92a8c, 0xc2acab962569667, 0xbae6ba0a6270ac4, 0x98641785a171a29, 0x895a5c1aca9aa4a,
  0x602619068298ae5, 0xc2aca9aaeb9ae40, 0x895a5c19c679e29, 0x87d80b1244612e5, 0x69629c2aca92aeb, 0x98a44612e5895c5, 0xbad9f60261905a1, 0xa232b685c571a6a,
  0x98682c9ea799f48, 0x79f48a234ca332d, 0xc328cab727a9e67, 0xa09c2c9e6779e88, 0x71a6779e6bc328c, 0x7fa82809e7685c2, 0x7f96380aa358f27, 0x79e82809c2a8de3,
  0x822a378d63c9ea7, 0x99dfe809c2d2288, 0xa2208986a3c9ea7, 0xc1b27a9e67c1b48, 0x7087c4754278c0e, 0xc1b47c9e6798682, 0xcaf06baf0ca3261, 0xa3347c9ea799de7,
  0x80942c1b488230c, 0xd1f27a9f2bbae82, 0xd2288c328ca8de3, 0xc9ea799eeb70942, 0xc1b0ca32ad98747, 0xc9e6779f2bbae6b, 0xbae6b50b06c328c, 0x77727a9e6779f2b,
  0xbae82c1a88c328c, 0x30ac3327
] (by decide +kernel)⟩

private def leaf_134 : PLift (ValidRefute st_132R) :=
  ⟨refute_of_checkOps st_132R [
  0x9182c99c2dd332b, 0xc9f07a09c279c28, 0x79e8b0b74ccaf0c, 0x77661685c250b07, 0x71a6779d4e2bb5d, 0x985a1a09c250a46, 0x99de7538aed75dd, 0x70942919c6c9f07,
  0x1e1dd9026168682, 0x6964671b0799f0c, 0x901a148682989c2, 0xc1e67bae8b9ad17, 0x6f240686e569646, 0x79e8c685a592aeb, 0x985a170942c9ea7, 0x509c6538aed75dd,
  0x2bb5d7f5dd685c2, 0x985a1a09c25094e, 0x5bb581e1fd7755d, 0xa09c2a8dc6c9f07, 0xc3117575fe68521, 0x6f2a3c9f07a9f2b, 0xd31a1d232bd330c, 0xab74870aa3a9c08,
  0xa9de78234ca332d, 0x70942d2208a8f27, 0xa31fd7755dcb6ad, 0xd21fe70aa38234c, 0xcb6ada8f27a9de7, 0xa09c250b48d328c, 0x709dd785e7a332d, 0x685216f11d68521,
  0x79c137fa026f1c0, 0xa0a0278d637fa02, 0xa0a02509e358de7, 0x809dd7094279dfe, 0x50a8678d6399e82, 0x78e6779dfea09c2, 0x6f667a09c2509dd, 0xc31fe80b27c1dc6,
  0x475fe80823d332b, 0x7fa02509e303963, 0x78d6345c7c7751d, 0x25c7c7751d80942, 0x45f581e1fe58d17, 0x509dd4753c7f96e, 0x509dd475e34f202, 0x51637fa02d753c,
  0x58e08a8a0258e08, 0x5bb585b8aed7aa3, 0x80aa378caed79fe, 0xd22a37f9635bb58, 0xc332dd232d80aa7, 0xa9e8b0b6eb9af4c, 0xbae6bd330cc9f07, 0xbaf4cc332dd232b,
  0x99e8b0b625c9c2b, 0x7187c6f52171b07, 0x25c7c985a150521, 0x71a61684571e1bd, 0x48727c1ea799e86, 0x1f1bd919a6d2141, 0x60261686e58972d, 0x1e286919c6c3097,
  0x506e589727c1eeb, 0xb12ca92aebc3057, 0x895a58a6ca3d9bd, 0x91a2966da140665, 0xc9ea76122560184, 0xbae6bcb6add230c, 0xbae6b8234cc332b, 0xa0a0278c0e92963,
  0x809e358f27c1dfe, 0xcaeebc3327c1e82, 0x1f1bd4840d92b4c, 0x99c221f26168521, 0x15c786f0fc1f121, 0x985a13d83645c97, 0xd619b36c5b6f0fc, 0x985a1538f60d857,
  0xd99b36c5b90100, 0x36c5b6f640401a5, 0x40261685211d836, 0xd85766cdb16e40, 0x16cfc401a591876, 0x1f11d0d8570e8db, 0x7f96ed60971e13c, 0x7753c1f11d509e3,
  0x7093c5094e45f5d, 0x99da14868671a61, 0x91b488228cc9ea7, 0x69727a9de7cb6ad, 0x8234cc328c58e65, 0x7f900a0a02a1b48, 0xc9ea799de79aead, 0x80a4671a0816d63,
  0x485e3995c5695fe, 0x68682809c2a19a1, 0x78f2799de770100, 0x50a4671a8c16d21, 0x995a579cfc1f1c2, 0x45c5716d1d68521, 0x1f1c048100509c6, 0x1f11d685213d8fc,
  0x45c9715d9b16cfc, 0x15c7816cfc1f120, 0xd21fea8a82809e7, 0xa0a0278d63c9f07, 0xcaf4cc328ccb6ad, 0xd32ada8a02c9de7, 0x8232dab6a258f48, 0x79d63a316e2bb5e,
  0x58e025b8aed635e, 0x995a591a4ad635e, 0x9968691a4a902e5, 0x9964671b0799ee5, 0x9964671a4abaee5, 0xa9de7a314171941, 0xd31fea0a0278f27, 0xc9f07a9de7d2208,
  0xab6828094278d63, 0x79e08caf0ca332d, 0xa0a02509e358f27, 0xd794258de7a311d, 0x5094e25cae1f11d, 0x53b58d75dd7fa02, 0x776a2a0a0258d6e, 0x7faa280963c9f07,
  0xd32a378d63caf0c, 0xab5fea0a0250b48, 0x776a378f27c1f2d, 0xcb682d232bd330c, 0xa19c69ade7a2f0c, 0x799c6c9e67a0b06, 0xcaf0cc9f0748686, 0x71b0799e8b0b74c,
  0x99f2b6f66150686, 0x99e8c9868671b27, 0xc9ea799de7a31c6, 0x9854148602799c6, 0xa19e699c7c775fe, 0x1e1fe00f27c1e02, 0x7f96e53b58a8c97, 0xd220250aa378ddd,
  0xa9de77fa8277563, 0xd330ca8de3c9f07, 0xa332da0942d232b, 0x7753c45dfe775e7, 0xa0a025094e2bb5d, 0x5bb58d75dd58de7, 0xa31e379dfea0a02, 0x9dc2ab428c9ea7,
  0xd635d77542039a1, 0x7f5dd70942538ae, 0x70942a8d4e2bb5d, 0x775a148501a0a62, 0x99f48a22081e1fd, 0xa0a6270aa3c9ea7, 0x7f640601a148501, 0x45cf715c7816c7c,
  0xd22888234ca332d, 0xa8ee591b27a9e67, 0xcb6ad0d8db6f240, 0xc9ea799f48a234c, 0xab4d50e9a1b9646, 0xc9e67a230ca332d, 0xb968c5ea4060246, 0x602c49121f67cdf,
  0xb9665895a55ea40, 0x99625ba6c49121f, 0x6130691aca92ae5, 0x99625696e9caec4, 0xc1acac328c87d9f, 0xba72bbae6b902c4, 0xc1b0ac32e5c9e67, 0x986467182cc9e82,
  0xa302d15c1d4840d, 0xa0a6250b27a9de7, 0xc9ea779e8c53b5d, 0x53b5d7f68298942, 0x8232b7f542c1aa7, 0x79f2dd234ca32a3, 0xcea79ae62c3327, 0x9af0ccb747c332d,
  0x822ad0bb48ab5c6, 0x8228cc9ea779e88, 0x8216350ea779e88, 0x4756350dfd7f963, 0x1f121a0942775bd, 0xd620825c7c476a7, 0xc328ccb41858d6e, 0xa3282c9de7a232b,
  0xa228298b27a9de7, 0x9af0c98b06c9de7, 0x6f0fc1f12108804, 0x404f645c9715c78, 0xd619b6f0fc985a1, 0x4026168501538f6, 0x401a59199b16e40, 0x66e82508f616ddd,
  0x4054e00942775e7, 0x3f07c6f51d401a1, 0x404f615c7866dbc, 0x401a14054e401a1, 0x8d3c16cfc1711d, 0x25d3c1f1dd47542, 0x509e753b58d7682, 0x460782bb5d53b5d,
  0x7f5dd50e070a517, 0xd2288822a3a0de3, 0x79e8ccb682c9de7, 0xa8d638214250e07, 0xd2288cb6a3d21fe, 0x79e88a9de7a332d, 0x15c781f12108a82, 0x58d4e2bb5d7f53c,
  0x1e1fd7fb48822a3, 0x45ea358f2d5bb58, 0xa9de74f1fea2208, 0xa228c7f6a358f27, 0x50922a9de7a09c2, 0x2b87cd75fd485c2, 0x7fa08a8d635b94e, 0x58d435bb581e1fd,
  0x6f07c4775e7f917, 0x6f1171f1215b8ae, 0x4f16e53917d6078, 0x50dfd475fe785bc, 0x775e179dbca09c2, 0x4754e45f581e0ae, 0x4f07c45d216f07c, 0x1f0ae45c97d751d,
  0x4f11725c781f078, 0x1f11d4856ed61bc, 0x45c97d75216f13c, 0x1e1bc4f07c538ae, 0xd751d4856e53b58, 0x7851d4f96e45f58, 0xc9ea7cae82c1a61, 0xa9de7ab748d328c,
  0x79e82786a7a09c2, 0x79e82785c2822a7, 0xd75fd58d42822a7, 0x821fda8dfe58d4e, 0x775e7a22a350e88, 0xcae8298b0679a6b, 0xc328cc1a86c9e67, 0x79b2799de7cae6b,
  0x53b5d509e7a3286, 0xd75e150521709dd, 0x77541a094e2b87c, 0x1e1dda094e2bb5d, 0x70942785bc45e82, 0x79ead775e179e82, 0x7751d7fa8280942, 0x78d63c9e0845c7c,
  0x7751da0a0250aa3, 0xa9de7d228845c7c, 0x80942a8de358f27, 0xcb53c7751d7fa82, 0x509e379e888228c
] (by decide +kernel)⟩

private def leaf_135 : PLift (ValidRefute st_123R) :=
  ⟨refute_of_checkOps st_123R [
  0x985e16f13c45c78, 0x6f07ca09c27751d, 0x6f1c245c97985e1, 0x1f30645e61d6078, 0xd6078c1897985bc, 0x1f1dd475175b94e, 0x6f26178682709bc, 0xa0b06a1b2799c97,
  0x99d6e53b581e261, 0xa09dd47706a1b27, 0xa1b0c7772799d3c, 0xcaf0cc9f2ba0b06, 0x25c78776615381e, 0x6707ca0b06a1917, 0xc9e67cad171e1bc, 0x91b0c6f19c90261,
  0x91b2b9026169706, 0x2b9c69af0c99706, 0x5b94ed61dd9854e, 0xcaddd47682c1a86, 0x6f1fea0a02c9e67, 0xa8de358f06c9f0c, 0x50b06a1b2bc3261, 0xcaf0c7fa82809c2,
  0xa8de3c9ea799de7, 0xa1a889ae8c77661, 0x282
] (by decide +kernel)⟩

private def leaf_136 : PLift (ValidRefute st_122R) :=
  ⟨refute_of_checkOps st_122R [
  0x5391715f581e0ae, 0x7751d7f9bc4f16e, 0x4f11715cfc1f282, 0x709dd47661785bc, 0x787276f0fc1f282, 0xc1a8645c5716e61, 0x99cf66f282809c2, 0xe67c1a8698727,
  0x7751d7fa61a094e, 0x80b06c9c971e13c, 0x99d6e53b5877682, 0xa1b2799f0ca0b27, 0xc9f2b7751d7fb06, 0x6f282809c2a8de3, 0xcae6170963c9f0c, 0xa9f2bc31fec1a86,
  0x50a88a32a378f27, 0x539dd78de7a0a02, 0x3f1dd475fe98682, 0xc1b2745cf71e13c, 0x6f19c3f1dda0a02, 0x78521a0b2799d9b, 0xc1a86c9e67c3261, 0xc9f2b670fca0a02,
  0x78f2b7fb0c66d63, 0x98521c9e67a09c2, 0x6f19c3f07cc1b0c, 0xc1a4645d9b9866b, 0xc1a619966b6f240
] (by decide +kernel)⟩

private theorem cert_0_3 : ValidRefute (initBoxes 0 3) :=
  (refute_applyPre init_0_3 pre_118 (refute_splitX st_118 8 (by omega) leaf_120.down (refute_applyPre st_119R pre_121 (refute_splitX st_121 3 (by omega) (refute_splitY st_122L 2 (by omega) (refute_applyPre st_123L pre_124 (refute_splitY st_124 25 (by omega) leaf_126.down (refute_applyPre st_125R pre_127 (refute_splitY st_127 9 (by omega) leaf_129.down (refute_splitY st_128R 9 (by omega) leaf_131.down (refute_splitY st_130R 22 (by omega) leaf_133.down leaf_134.down)))))) leaf_135.down) leaf_136.down))))

private def init_0_4 : Vec32 Box := initBoxes 0 4

private def pre_137 : List Nat := [0x110657293a]
private def st_137 : Vec32 Box := applyPre init_0_4 pre_137

private def st_138L : Vec32 Box := splitXL st_137 9
private def st_138R : Vec32 Box := splitXR st_137 9

private def leaf_139 : PLift (ValidRefute st_138L) :=
  ⟨refute_of_checkOps st_138L [
  0x264fc4749d4f96e, 0x5751d2753e4e078, 0x7f96e33b5e7f8fc, 0x5749d4e078d6499, 0x4756e33b5e7f93e, 0x1e2a3d64993f1fe, 0x45c577755d27538, 0x338781f35e7f93e,
  0x45c575751da8d6e, 0x264fc1f35e7f93e, 0x1e11da8d6e33b59, 0x6f51d7f91715d38, 0xa8de3264fc1f1dd, 0x15d381e0dba0a02, 0x1f1dd6f51d27517, 0x15c7836e82808fc,
  0x7740416cf60d9e3, 0x3d89715cb81e099, 0x4e0b8d659b16e02, 0x6f55d78d6e33857, 0xd793e7096ed65dd, 0x3f05c685bd474ce, 0x3f0f64605b40099, 0xd8574e078265dd,
  0x16ddd6f682808f6, 0xa0a0278cf60d857, 0x986670b72716e61, 0x9e46c9e67a09dd, 0x3f18040261685c6, 0x3d83615d9b36c5b, 0x16e406010068686, 0x919c69026766cdb,
  0x60100985a1895a5, 0x895a5a1a46901c0, 0x36c5b37e4060100, 0x3f2409966766d1b, 0x718760d97a0e8db, 0x15c3a87e2569646, 0x985a16122535517, 0xd97a3f24060100,
  0x6018489646354f6, 0x3e99b46cdb67cdf, 0x2711d46d3c3f100, 0x985e1809c26f5e1, 0xcae6ba0a02c1a86, 0xd330ca8f27a9e67, 0xa9f2b9af06a1b48, 0xab5c6d234ca3327,
  0xc328cc9ea779f2d, 0x9af2dab682d234c, 0x8230ca3327a9de7, 0xa0a0270b06a19c6, 0x985e1505e379e6b, 0xa8ea779dbd709c6, 0x79f48a220877682, 0xa332da0a02c9ea7,
  0xd1f27a9f488234c, 0xa2208ab542a8de3, 0xa31dd57727a9f48, 0xd79fea0a02509e7, 0xab5dd576a3d1d6e, 0x7fa0258a08
] (by decide +kernel)⟩

private def pre_140 : List Nat := [0x9bdca]
private def st_140 : Vec32 Box := applyPre st_138R pre_140

private def st_141L : Vec32 Box := splitYL st_140 3
private def st_141R : Vec32 Box := splitYR st_140 3

private def pre_142 : List Nat := [0x8c44]
private def st_142 : Vec32 Box := applyPre st_141L pre_142

private def st_143L : Vec32 Box := splitXL st_142 4
private def st_143R : Vec32 Box := splitXR st_142 4

private def st_144L : Vec32 Box := splitYL st_143L 25
private def st_144R : Vec32 Box := splitYR st_143L 25

private def leaf_145 : PLift (ValidRefute st_144L) :=
  ⟨refute_of_checkOps st_144L [
  0x4f96e4e359264ce, 0x4e0784749da8dfe, 0x7f93ea08577755d, 0x3f07cd211d276a3, 0x8091715ddd4e078, 0x7f9de5b80478e82, 0x1e0993f07c7751d, 0x3d91725c574e0b8,
  0x7755d4753ea0aa3, 0x15d382e35916cfc, 0x4fa825b8ce3d917, 0x3f1dd4775e7f9de, 0x4fa82a8d6ed645b, 0xa213c171dd475de, 0x5b85c4753e509e7, 0xa8d38265dd7f9de,
  0xd21dd6f55d4fa82, 0xa9d6e33b5e7fa82, 0x70b48a22a378f27, 0xc9ea7d64997fa82, 0x6f748a234c4e2a3, 0x98682c9e67cb5dd, 0xcb6adc9ea799f4c, 0xd332799f48a234c,
  0x8f2799f0ca332d, 0xa21dd6f682a8de3, 0x9868270b2799f48, 0xa3306a1b27a9e67, 0x99de7d22889af0c, 0x589e7a332da1b27, 0xa21dd57682a8de3, 0xa316ed79fea0b27,
  0xca288a8d63c9ea7, 0x509e7a31de4fb27
] (by decide +kernel)⟩

private def st_146L : Vec32 Box := splitYL st_144R 22
private def st_146R : Vec32 Box := splitYR st_144R 22

private def pre_147 : List Nat := [0xa5ab7]
private def st_147 : Vec32 Box := applyPre st_146L pre_147

private def st_148L : Vec32 Box := splitXL st_147 13
private def st_148R : Vec32 Box := splitXR st_147 13

private def leaf_149 : PLift (ValidRefute st_148L) :=
  ⟨refute_of_checkOps st_148L [
  0x275de4f96e02942, 0x1e359264b827542, 0x709427793e15d6e, 0x4e0b8709dd4749d, 0x5b8ced64997751d, 0x45c577793e1e1c2, 0x6f1dd4749d70942, 0x7751d4e0b8685c2,
  0x1f1c25b8ced6499, 0x4f9a1484786f0fc, 0x709424891715dde, 0x6f0fc1f1dd4749d, 0x475a1485c23d836, 0x1e19b36c5b3f07c, 0x6851725c574e0b8, 0x2659b36dbc60100,
  0x45cf725c571e359, 0x3f180401a15b836, 0x354360e99b36dbc, 0x36d3e37d80401a1, 0x37d803557a0e99b, 0x36cfc1f03a36d1d, 0x1d8361e03a25c57, 0xa8dfe7796215457,
  0x50823015c20a348, 0x2e078265dd4749d, 0x7751d7091715d38, 0x685c25b917d65bc, 0xa8dfe77a616f261, 0x1f11d021a1d21c2, 0x3f07c4852215c78, 0xd89715c7836dbc,
  0x3d8db16cfc984f6, 0x986416852109f06, 0x16dbc3f07c60100, 0xd89715c7866cdb, 0x6010098641684f6, 0x354b866cdb3f240, 0x5bb592657a90306, 0x15dde9287887ee5,
  0x6f0fc1f03648a25, 0x36e61905a1484d5, 0x6970615d7a0e99b, 0x37e4060100b9625, 0x3d8365e83a3f21f, 0x895a5b2a4abacd5, 0x37d80402c4612e5, 0xb28d55e83a36e1f,
  0x985e137d8489629, 0x9ae8270962c19dd, 0xc9a867fa6178521, 0xd328c6f28258aa3, 0xd31fe98727a9f48, 0xa32ada8f26a1b48, 0x9c571e01e57688, 0xc1a4671a6b0b1a1,
  0x92825c1a4698521, 0x901a1b962569646, 0xbac26b96256964a, 0x895a591a29b2a4a, 0x8962987e40612e5, 0x9ac487d80612e5, 0x895a58a6ca92aeb, 0x87d80402c4612e5,
  0x602c4612258a6ca, 0x66cdb400210e806, 0x87d9f901805e8fa, 0x91184b96256959b, 0x87d9f901c0602c4, 0xb9665896e98a6ca, 0x929c0986c491184, 0xc1a4671ae9c2aca,
  0xb124461265895a5, 0x92aeb9ae1f67e61, 0x61225696468a6ca, 0x1f1210891b40580, 0x46cdb16dbc3f09c, 0x3f09c0d91715c78, 0x1e03a46cdb16dbc, 0x3dc571e09c0d857,
  0x36c5b3f10000436, 0x1543615d7a66d1b, 0x3f19f901c060100, 0x3d83666d1b16dbc, 0x16cfc4012169455, 0x66d1b36c5b3f100, 0x3f1003543615c3a, 0x1e13c2707c488db,
  0x5bb594f15d460b8, 0x5753c1f15d4753e, 0x1f11d538ced793e, 0x4f07cd795d47539, 0x4e4994f95d5b8ce, 0x37ce01e09d53b59, 0x600e0b121f67d7a, 0x87ec46117a87cdf,
  0x69629b2a4abae29, 0x60100b1184b9625, 0x89629b2a1f901c0, 0x985e1486c4612e5, 0xc1a4671a29b2980, 0x896eb58942b1184, 0x985e148584b9665, 0x71b0ab2a4a2761f,
  0x58942b1244c1a46, 0x895a5ba629bae6b, 0x9289d78521b9665, 0xb1184c19c6c2aca, 0x9adc06010058942, 0x87de14866569629, 0x50a44919c64749d, 0x1f2407010070962,
  0x68521995a51e0fc, 0x7751d2775e985e1, 0x58942718ce15c5b, 0xd8783f07c401c2, 0x16d1d2775e68521, 0x3f07c400ce15d1b, 0x46c5b484361e1bc, 0x3f07c400572659b,
  0x25c5716c760d878, 0x91a4abac761e055, 0x901c0401a1b95a5, 0x985e168521b95a5, 0x48542c19c670100, 0x6f0fc47542bade1, 0x3f11d985a14864a, 0xb9665697069199b,
  0x66dbc3f24070100, 0x685a5919c692aeb, 0x686e5895a591a4a, 0x895a59299f90180, 0x90180985a1702e5, 0xb962569706919c6, 0xbae3f87d9f70180, 0x686c4b9625b2a4a,
  0x8a868a6ca87d80, 0x3f1176f0fc1f121, 0xd81c0d857075bc, 0x4e0784e4993381a, 0x45c971d8570095d, 0x15ddd575381e1bc, 0x5091725ddd1d93e, 0x7755d275381e1bc,
  0x5749d4e0784f9c2, 0x4e0784f9c2509dd, 0x78478709427749d, 0x4e078508977749d, 0x864066cf625c9d, 0x66cdb16d80401a1, 0x36e40354f60d83a, 0x5ea40b94d50e99b,
  0x16cdf6010009ae5, 0xd8575e83a66cdb, 0x5e83a37e40600d5, 0x1d83615c0287ee5, 0x4e1bc1d91725c55, 0x4e1bc7755d45c97, 0x4e09d509dd5753e, 0x7749d4f9c27755d,
  0x7755d2753870942, 0x685c2775384f9c2, 0xb96408819b3d980, 0x61229c2acabaf05, 0xb2ae90eac487cdf, 0x882e50832b9af0a, 0x610d55e83a87cdf, 0x3e83a87d9f37ec4,
  0x602c4612e98a57a, 0xea1f67cdf90220, 0x61305b9629c2aca, 0xea1f37e40882c4, 0x8a70ab2b2bbae6b, 0xe8df61305b96e9, 0x9af0a92b2bbae6b, 0xa3011a1b4ca332b,
  0x90180485c569686, 0x799c648705995c5, 0x50aa71f1e148686, 0x1d83615c0227748, 0x1e1bc1d91725c55, 0x575384615d25d38, 0x7f9e1486626f1dd, 0x27727a9d42a0e86,
  0x989c2d2288d31dd, 0xa9f2dab53846078, 0xa3117775e1a1b27, 0x98942a9f48a234c, 0xa1b27a232dab5bc, 0x71938c9e67a309d, 0x91a627754278686, 0xc2ae59972799e86,
  0x3d8d616f27cae86, 0x36e4a92d805e99b, 0x16cf6358763e85a, 0x45c9715cfa46cdb, 0x460fa46cdb35876, 0x6f1c04611b3f097, 0x401c2509e168521, 0x685216f09c1f1c0,
  0x45d1866ddd275e1, 0x3f1a1785bc701c2, 0x6f0fc2711866d1b, 0x3f09c401a166d1b, 0x3f09c4011866d1b, 0x401a14619b46dbc, 0x2e0782753e5b8fc, 0x2e078265bc45c97,
  0x5bb596f26145c97, 0x264ce069de4fa61, 0x45cf725c571e359, 0x1e09966cdb6f0fc, 0xd9173dc9715cb8, 0x36dbc3f180401a1, 0x601006856ed659b, 0x3f07c489de66cdb,
  0x15d9b36da1485bc, 0xe87c6010045c97, 0x354f715cdb0d878, 0x5e8fa0e99b46cdb, 0x36cfc37d8040036, 0x7749d7793e5b83a, 0x489174e0b81e099, 0x3f07c7755d2753e,
  0x3dc574e078d65bc, 0x4fa61485225b917, 0x36dbc3f07c775de, 0x4883645cf715c78, 0xe99b36dbc3f261, 0x60100985a135436, 0x600d55e83a66cdb, 0x87d7a0e8db87cdf,
  0x5e99b6010068403, 0x1d8363dc9715c78, 0x46cdb87cdf600d5, 0x3dd385e8fa0e99b, 0x67dc0600d50d917, 0x36ddc6f0fc7761f, 0x601a1709845e99b, 0x3f1173dd9b401a1,
  0x985a14859b46dbc, 0x489c6771bc1f1c0, 0x3d87615c5b1f121, 0x1f07645c5766c5b, 0x3d87645c576f0fc, 0x6849766dbc3f1a1, 0x25c781f11846d00, 0x7755d4e1186f117,
  0x489c27753e709bc, 0x4749d508234609c, 0xd6ed64b81e07c, 0x25c785753825c78, 0x5bb59264b877117, 0x4891725dde4f878, 0x25c787707c4749d, 0xd6499588b877117,
  0x475221e1de4f96e, 0x5775e4e55d77117, 0x4e49933b5e7f8ce, 0x5751d4e1181e15d, 0x48857771bc3f07c, 0xd79fe9868280942, 0xa1aa7339bc3f07c, 0x26686a9f48986a3,
  0x6f15d4e1181e2a7, 0x986828092215ddc, 0xa8e83a1aa73d9fe, 0xd228866c5b6f0fc, 0x901c04026168727, 0xa1a67cb4f666c5b, 0x99d9b901c0985a1, 0x901c0985a1c1a86,
  0x986e5c9b0691a67, 0x92b2bbaf4cc3240, 0xb9726c1a46c2aca, 0xbaf4cc326ccb6ad, 0xd32adba70ab2b2b, 0xcb726c1b48cae6b, 0xc1a61785c2baf0c, 0x2754e0249d58942,
  0x7f9de5b94ed64b8, 0x58b06985e17089d, 0xc1a61785c27f9de, 0x71a61785c277962, 0x985e19adc250b06, 0x2e1c2589427189d, 0x5bb597775e7f9e1, 0x785c27754258963,
  0x775e17094271a61, 0x7755d4e099275c2, 0x509dd274ced793e, 0xd64993395d4e099, 0x7751d2753e5b938, 0x7751d275381e142, 0x5bb59264b81e13c, 0x25ddd2753e4e078,
  0x7fa025894227542, 0xd7aa378d6333b5e, 0x4e09927499508ce, 0x2a3a9e82809dd
] (by decide +kernel)⟩

private def pre_150 : List Nat := [0x24e739af]
private def st_150 : Vec32 Box := applyPre st_148R pre_150

private def st_151L : Vec32 Box := splitXL st_150 12
private def st_151R : Vec32 Box := splitXR st_150 12

private def leaf_152 : PLift (ValidRefute st_151L) :=
  ⟨refute_of_checkOps st_151L [
  0x1e07c4749d08d21, 0x45cfc1f02215d38, 0x2e0782640436cfc, 0x3f07c3d91725c57, 0x45c571e09916dbc, 0x6f55d4e07c48476, 0x6f07ca8de37f921, 0x3d83616c1c68602,
  0x7f8033d8db16c21, 0x601006840cd22a3, 0x66d1b36c5b3f1c0, 0x354f61d83645c57, 0x3f1c06010068521, 0xe99b46cdb16dbc, 0x785a13543645c97, 0x36dbc4f0df70180,
  0x808d50d9385e83a, 0x8097a0e9bd575e1, 0x6f180401fe68521, 0x8099b36c5b37de1, 0x354df0d97a0e980, 0xd85736c025e83a, 0x2753825d7a35476, 0x50521809dd6f55d,
  0x6010078c787f9a1, 0x15dbc3f09c7755d, 0x66d1b36cdf78602, 0x1f1c06020278cf6, 0x4857a66cdb6f09c, 0x37d80401e168541, 0x45d38460b81e0fa, 0x3f09c775bd57602,
  0x785415bb5946dbc, 0x80942460b8271fe, 0x58d6ed653c7755d, 0x3d83636d3e509e3, 0x5e8fa66cdb35455, 0x67cdf601003d876, 0x45c973e99b46cdb, 0x4611b6f0fc271c0,
  0x50aa378c2990121, 0x6f1dd275a1485c2, 0x48682809c2d2078, 0x78f27a9d176f1a1, 0x70b48a21bc686a3, 0xa9d80401a148682, 0x6868836c5b6f327, 0x68521989c204980,
  0x36c5b6f18040261, 0x985a148706919c6, 0x895a5c187c90180, 0x92aeb60100686e5, 0x895a536c5bc2aca, 0x402c4c1a46b9665, 0x69629bae4070180, 0x37e61785a1b9625,
  0x71a4a46cdb16e1f, 0x401c250a4461246, 0x5e9bc4f0fc70180, 0x785a14866569476, 0x7091746ddd67e61, 0x91a67719bc70262, 0x4868270ae5c1a86, 0x16dbc90180401a1,
  0xa9e67b2aeb9acdb, 0xb9665c1a8691b27, 0xcaeeb9ae40601a1, 0x91b27a9f0ab2a4a, 0xb9665895a5c1a86, 0xd30df901c060100, 0xc2aca92b2bbae6b, 0xa1a46c9ea7d2229,
  0x612e59962569706, 0x901c060100785a1, 0x5e83a46cdb16cdf, 0x92b2b9af4ca332d, 0x91b27a9e67d2229, 0x612e5895a5c1a86, 0x68521a0a0270ac4, 0x37e4070180401e1,
  0x36c5b6f0fc87d9f, 0xcb6ad354365e83a, 0xa2229b2a4a9ae8c, 0x612256964699de7, 0x7f8df601a1709e3, 0x6f49d4f824d22a3, 0x6852145d381e1bc, 0x9ac2c685216f1bd,
  0xbae40986e5c1a46, 0xb9625c1a46b2a4a, 0x69629c2aca92aeb, 0x8a6ca9aec499625, 0x402c4b9625c1a46, 0xc2aca92aeb90180, 0xb9665895a591a29, 0x61229b28db16ec4,
  0x6858470180402c4, 0x60100c18db16e61, 0xb95a50d83a37e40, 0xb28d50e91b36c5b, 0x1d8365e9c060100, 0x16e1f67cdf684d5, 0x45c575e83a46cdb, 0x70180402c491184,
  0x6f0fc87d9f37e40, 0x3d8760d97a3e83a, 0x99625696e935455, 0x68521b1244612e5, 0x37e407018040261, 0xe91b36c5b87d9f, 0x354f60d8575e8fa, 0x91ae98a70ab2a4a,
  0x612e59962569706, 0x701804026148644, 0x36dbc3f19f37e40, 0x6964692aeb9acfa, 0x79c13a9e86401a1, 0x70942a9de7a8e86, 0x6f282a8ddd48608, 0x509e7786a779e88,
  0xa21dd786a7a09c2, 0xa22a3c9ea7a2282, 0x8234ccb727a9f48, 0xa22a378f4ccb748, 0xd328cc9ea7cb748, 0xd2208ab74ccb748, 0x91aa7986869ac2c, 0x822e5a9e08c1a86,
  0x275fe4fb48a8d63, 0x576404e1a1485bd, 0x4fa61686e56f1bd, 0x78d63c1a86919fe, 0xbadbd90180402a3, 0x16da1486e5a9f48, 0x60208b2b2dab4db, 0x985a1a8d63c31bc,
  0x40306a1a46d22eb, 0xcb6ad7f93e90180, 0x36c5b6f6e5b2aeb, 0x60100bada14870c, 0x36c5b985a1b29bc, 0xb964060306a1a46, 0x6f51d9024608e4a, 0x92a6168521b95bc,
  0x9018040306a1a46, 0xb962569727caeeb, 0xd330ca30db16cdf, 0x5e9804030ab2a4a, 0x895a5c9f2bbaead, 0x822cad30db16cdf, 0x5e83a7018040348, 0x16cdf68563ab436,
  0x7f980820d546cdb, 0x58c365e83a4f0fc, 0x820d536dbd37ea3, 0x58f2d5e9fe68748, 0x92d7a4fb0c37d80, 0x895a5b2a4a6f6eb, 0x57542601848a5a1, 0xd22a358d6ed79fe,
  0xa19e699ea3ab5fe, 0xc9ea7a0a6280962, 0xa22087faa358e86, 0x779e358f2799f48, 0x58d6e79a67a332d, 0x4faa35b8ced79fe, 0x48667265bd27688, 0x9193846078985a1,
  0x45dbc775bd90306, 0x985a148682b966b, 0x6870691aa799dbc, 0x91a88bae6b90261, 0x902e5995a5c1a86, 0x1e24699e4abae6b, 0x3d8760d91725c57, 0x36c5b6f13c1f0d5,
  0xd91725d380e91b, 0x1f1bd275a1484d5, 0x25c571e1bc4f0fc, 0x401a1505213d917, 0x1e0db16cfc1f09d, 0x66d1b3f10035857, 0x66d1b6f0fc45dbb, 0x4f0fc27100685bb,
  0x6f13c2715d66d1b, 0xd65bd575a14e0b8, 0x4f09c46d006856e, 0x265bd4e0b8575bc, 0x6f13c4f9185bb59, 0x4f1161d85717141, 0x460782752125dbc, 0x2707c4752115c5c,
  0x574972e0782653c, 0x25cb81e3592649c, 0x2e359265fe5b8ce, 0x4f13e78d6e33918, 0x7f95d4f9425bb59, 0x78d6303e02a8de3, 0x5bb5e58d5d7fa02, 0xd22a34f9637f93e,
  0xa9e88d332dab419, 0xd2288ab682a8f27, 0xd2208d332dc9ea7, 0xa8de3d332dab727, 0xa9e8280b48a2208, 0xd793e5b80ad22a3, 0x5b8ce2e0995749d, 0x15c7807805d675e,
  0xb9c20a03615c1d, 0x6868270a6779e88, 0x79f2da234cc9ea7, 0xcb68270b4cc9e67, 0x79e8ccb74c68727, 0x70b0691a88a9e67, 0xc1a46985a199e6b, 0x4faa358e670926b,
  0x15cb81e07c4749d, 0x6f0fcc1a46a2117, 0x985a1486679af59, 0x25c57b94fc1f246, 0x47640684026964a, 0x45c9715dbc3f07c, 0x1f1c0401a1485a5, 0x15cb81e11b6f0fc,
  0x701e16852145c97, 0x15c78d64996f07c, 0x1f1217096e45c97, 0x4f87645c571e13c, 0x15dbc1f11d1f11d, 0x1e07c4847645c97, 0x58e88821fea8c57, 0x80aa779f48a8de3,
  0x58c24a8e08ab5fe, 0xab748822a37f93e, 0x58dfe4fa08a8d63, 0x709e333b5e7f95d, 0x1f121089384e499, 0xa5a16f0fc45cfc, 0x2707c68521709e3, 0x601a1485c2461bc,
  0x45d186f0fc2707c, 0x2707c6010068521, 0x4619b36c5b6f0fc, 0x60100985e168457, 0x15d7a66cdb16cfc, 0x40282809c23d836, 0xe99b36c5b37d80, 0xa8de358cd50d97a,
  0x36cdf90180785a1, 0x809c2354365e83a, 0x3397ad78df60282, 0xa21e1686a378d63, 0x90180a0a62809c2, 0x686a378ee5265fe, 0xa0a6270a88461e1, 0x9970691a6790180,
  0x92aeb9ada1486e5, 0xb96656970691b0a, 0xbae6b6f24070180, 0x82180685a591a4a, 0xd675e7faa378d63, 0xa8e8378d63d216e, 0x78f27d232d7fa82, 0xc328ccb682a8e83,
  0x1e09cc332dc9f48, 0x2711d485bc4f118, 0x1e15d475216f13c, 0x338972707cd7918, 0x4f9637fa02508b8, 0x15cb81e07c4749d, 0x16cfc1f0223f117, 0x6f07645c9715c78,
  0x2647c4851725cb8, 0x15dbc1f11d48478, 0x6f13c1f12145c97, 0x1f11d25c572e078, 0x45c9715c78265bc, 0x1e07c15c781f121, 0x4f8fc5753846097, 0x6f0fc485c278dfe,
  0x3d8574e118009a1, 0x685217099b3f1dd, 0x1711846cfc27100, 0x66cfc774f64e118, 0x3f09c401a1485c2, 0x4f95d4e0994611b, 0xa8de358cced79fe, 0x1f15d4e118265c2,
  0x809dd274ced793e, 0x4e1181e35926682, 0x3f07c7755da8de3, 0x3f13ea0a0270917, 0x486a378f27a9dbc, 0x1f28270a88775a1, 0xd31a148727a9dbc, 0xcb74cc9f2d1f288,
  0x6868270942c9c0e, 0x45d181e1dd5749d, 0xd79a1485c2c9f4c, 0x5b8ce461bc3f07c, 0x3f100785a1d332d, 0x7fa82809c25099b, 0x68521a8f27a9c99, 0xd3138460787749d,
  0x77640a0942d2288, 0xc9f2dab5176f07c, 0xc328c6f1a1a09c2, 0x901a1c9f48a234c, 0x78f276964bc332d, 0x7f9a1a0a62809c2, 0xa8f27a9f4c45d18, 0xd2288d31bc3f121,
  0x40327cb59b985a1, 0x989c279eebc328c, 0xc31a148706c9e82, 0x6f0fc4032bbae6b, 0x68706919e6c2a8c, 0x9026279eeb9ad9b, 0xd6539264ce91a4a, 0xd79fe4f95d5b938,
  0x2675e4f95d58cce, 0x4f9385bb59
] (by decide +kernel)⟩

private def leaf_153 : PLift (ValidRefute st_151R) :=
  ⟨refute_of_checkOps st_151R [
  0xc9e8280a61785c2, 0x9ae61c1a4699c2d, 0xb9625c1a86919c6, 0x91b2799eca92aeb, 0x694268962968625, 0x99625c9e4060282, 0x9af06a1a4671ae5, 0x99625c9ea7caeeb,
  0x71b0ab2a4a986e5, 0xcaeebb1306a1a46, 0x895a5c9ea799e29, 0x91b0ab2a4aa32e5, 0xcaeeb60100b1184, 0xb2a1f895a5a9e29, 0x87e2960100b1184, 0xa9de7a19c699644,
  0xc1a86a326178727, 0x99de7cae82809c2, 0xa3261a8de3c9ea7, 0xc1a86919c6d234c, 0xa9e6779f2ba09c2, 0x70a46d234c78727, 0xa3261a8f2dab602, 0xc1a8671b488234c,
  0xc9ea799de7cb6ad, 0x8234ca31e1485e3, 0xa0a027094291b48, 0xa8de3c9de7cb6ad, 0xc19c6d2208d3261, 0x78d63cae0270942, 0x4fa8270942d3121, 0xa8f2779ead7f9de,
  0x985a1a09c258942, 0xc9ea7d22084749d, 0x77a40701a1485c6, 0x4e0783f07c475fe, 0x5096369608a332d, 0x40261785a1485c2, 0x66d3c3f07c47640, 0x509a5919c679d17,
  0x4753e401a148562, 0x78521c9dc0a08fc, 0x7f9de4f96303e02, 0x2753ea09384749d, 0x4749d4f8094e11d, 0x4e0b81e0993f07c, 0xd64fc4751725c57, 0x1e0fc4753e00cce,
  0x1e19c1d91725c57, 0x701173dc974e0b8, 0x3dc782659c3f11d, 0x3f1c0785a148517, 0x1f1217091746dbc, 0x671171e07c4753e, 0x70261785a1485bc, 0x995a5c1a4669a40,
  0x902616852170ae5, 0x69a4abae6b6f19c, 0x2753e685a5919c6, 0x7f9171e07c5751d, 0x7095d78d634f11d, 0x505e358dfe4fa82, 0xa19c65751d985a1, 0x6f51d4f9c0a09c2,
  0x985a1506676713c, 0xa8de3505c66f5c0, 0x985a148682809c2, 0x719a6c9ea799f48, 0x48682a8f06a1a46, 0xc9ea7d232b701a1, 0x80b48d328ccb5e1, 0xd234ca8f2799de7,
  0xcb6ad70a86919a6, 0x8228c785a1c9ea7, 0x70b48a8de379e02, 0x785a14872779e82, 0x70b06a19c6d3261, 0xcaf2dab5c0a0a02, 0x486a3c9ea799de7, 0x8234ca3261785a1,
  0x58942919c669b48, 0x695e7ab5c040202, 0x785a1486a378d63, 0x50b48a22084f900, 0x4f9a158e6770962, 0x90100a0a46475de, 0xa220866f27a9cfc, 0x99f2dab64070348,
  0x786a378d6399727, 0xa0962a1a888228c, 0xa8ea75896379dde, 0xc9ea799f48a2282, 0xc9e6740261a080c, 0x70828c1a610c706, 0xd2208ab419099a1, 0xd2288822ada3747,
  0xa0a02c1aa799de7, 0xd2208ab6a3d1e6b, 0x809e778563a35c6, 0xcb6ada8f477fa82, 0x79e88cae8c0634c, 0xa0a02c1b27a9e67, 0x79f2b9af4ca3261, 0xa32a3c1b27a9e67,
  0xc9ea779f2b9af4c, 0xab5c2a9de7d328c, 0x70b27a9e6779e88, 0x79e88c328c98682, 0x785c2c19c6c9e67, 0xcae6bc328c9b261, 0x78682709c6c9de7, 0xa6add332d79e8c,
  0x809c2a22a378dfe, 0xa2261a8ea799e82, 0xd332bc1a67c1b48, 0x809c278f48822ad, 0xcaf06a2261a9e82, 0x9aeadc1b4ca3267, 0x8234ca326779f2b, 0xcae6b70b0671b48,
  0xd32617856399de7, 0xcaead7fa8280b06, 0x8234ca8d63a9de7, 0xa8d63ab5fe80b48, 0xa8d638235e58e08, 0x4b06a9e67a213e, 0xa9e6798682919c6, 0x8226199706919c6,
  0xa8d6399f2bc1a88, 0xab53ec19c6d234c, 0xd2208d328c9872b, 0x58ea799f2bab706, 0xc19c6a2208d328c, 0x58e6779f2b7f93e, 0xa19c6d328c985e1, 0xcaead4fa8250b06,
  0x985a1486a799de7, 0xa2208d328c4749d, 0xa0942c1a8671b48, 0x99de7caead4e1c0, 0x785a148563c9ea7, 0x71a08a311d27661, 0x7f93e7028250a86, 0xa9de74e0783f07c,
  0x275e168521a8d63, 0x401428211715d1d, 0x1e13c3f07c7f93e, 0x46c5b4749d58d38, 0x7010045c9715d9b, 0x484f64e13c3f13e, 0x9ae82c1a6746d1d, 0xd328cc1aa799f2b,
  0x79eadd22888226b, 0xa8d63c19c6a9e67, 0x7094271a888226b, 0x99de77f93e78682, 0xa094258f0671aa7, 0x71a6779e889ac9d, 0x4f9e1a09c250b06, 0x71b279ad384749d,
  0x3f07c4749d48542, 0x3f07c47521a3078, 0x401e745c571e19b, 0x508f615d9b16cfc, 0x3f07c4749d16d00, 0x15c9916cb81e13c, 0x274764e0b81e097, 0x785c0401a12e097,
  0x99f2ba0a02c1a61, 0x9af06d2288a8f27, 0xd328cc9ea799f2b, 0x99f2b9af2dc1b48, 0xab70671b4ca3327, 0x68727a9de7cae6b, 0xd2288d328c985e1, 0x40282809c2c19c6,
  0x686a399de7ab5c0, 0xc19c6a219b985e1, 0x986679adc0a09c2, 0xc9e82809c278de7, 0x79f2dd2288822a3, 0xa8de358f27a9e67, 0x70942c1b488234c, 0x58f27cb53ea0a02,
  0xa332b4fb06d3261, 0xc9ea799de7ab74c, 0x58942c1b48a2208, 0x78d63c9f2bcb602, 0xd328c275fe7793e, 0x2768280942a8de3, 0xc9de7a2208ab538, 0x79e8c2756250963,
  0x2e09dd793e58942, 0x98706c9f2b9acce, 0xd328cc1b2bd328c, 0xab727a9e6779f2b, 0x79f48a2208d328c, 0x70b0671b27a9e67, 0xd328ccb6ada0a02, 0x79f48a2208cae6b,
  0xa8de371b27a9e67, 0xcb6ad985e170942, 0x79f48a2208d328c, 0x509e3c19c6a9e67, 0xab66178682809c2, 0x99de78232bd332d, 0x50aa378d6371b27, 0x8234ca3282809c2,
  0xa8d63a9de7d2288, 0x4749d7f9de4f942, 0x4f9c250963822ad, 0x485c24e11d275de, 0x70261686824753e, 0x7870691b2799e40, 0x80ae5c1a4690261, 0xa8f2799f2bbae82,
  0xcb70691b48a2208, 0xb9727a9e6779f2b, 0xc1a46d234ca31e3, 0xbae6bcb682809c2, 0x99727a9e6779f2b, 0xd328c985a178ee5, 0x919c6d2288c2a4a, 0xab640a0a0270b06,
  0x99de7caeeb9af2d, 0x686a3b966569727, 0xc2a4ad328c985e1, 0xc1a4671b48a2208, 0xab64070282809c2, 0xa9e6779f2b9af2d, 0x785a178e6569727, 0xd22888234ca3261,
  0xab5c0a0a02709c6, 0x821e1a8d63a9de7, 0x1fe80962
] (by decide +kernel)⟩

private def leaf_154 : PLift (ValidRefute st_146R) :=
  ⟨refute_of_checkOps st_146R [
  0x5b80a5080ed332b, 0x2e09d5089d7793e, 0x4f8575b878d6499, 0x7751d275c2509de, 0x265dd475382e1c2, 0x4f8787096e33b59, 0x275c25091715dde, 0x985a1709bc7751d,
  0xd64997751d4e0b8, 0x6f0fc1f1c25b8ce, 0x7793e985a148478, 0x275c25092245c57, 0xd9bc3f07c7751d, 0x4766168521708f6, 0x1e19b36c5b3f07c, 0xc191725c574e0b8,
  0x66cdb6f180401a1, 0x45cf715c78d6499, 0x60100985a15b836, 0xd83a66cdb6f0fc, 0x40261905a1c18d5, 0x66cdb4f8df90180, 0x601c69acd55e83a, 0x5e8db4761f37e40,
  0x87e6190521b1225, 0x906c491225719bc, 0xa8dfe7796289629, 0x50823015c20a348, 0x2e078265dd4749d, 0x7751d7091715d38, 0x685c25b917d65bc, 0xa8dfe77a616f261,
  0x1f11d021a1d21c2, 0x3f07c4852215c78, 0x984f625c571e1bc, 0x26404c18f616cfc, 0x709227796ed64b8, 0x9af06a1a616f121, 0x98521c9ea7a19c6, 0x81dbca1b48d328c,
  0xc1a86d2208986a7, 0xcaf4cab6a3a0f26, 0xab6a3a9e07d2208, 0x3f2ada8f488234c, 0x775173dc974e078, 0x4e19b46dbc4f0fc, 0x785a14868270922, 0x771bc3f1dd40261,
  0xa09c2c1a8666d1b, 0x99e6b6f1c0985a1, 0x9c571e01e575c6, 0x6f0fc1f121089a1, 0xd857075bc3f117, 0x4e4993381a0d81c, 0x1d8570095d4e078, 0x575381e1bc45c97,
  0x25ddd1d93e15ddd, 0x275381e1bc50917, 0x4e0784f9c27755d, 0x4f9c2509dd5749d, 0x709427749d4e078, 0x508977749d78478, 0x66cf625c9d4e078, 0x16d80401a108640,
  0x354f60d83a66cdb, 0x900d50e99b36e40, 0x16cdf601000997a, 0xd8575e83a66cdb, 0x1c3a37e40600d5, 0xd8573e91b36c5b, 0x1d91725d1b15476, 0x7755d25d38461bc,
  0x7755d4f938461bc, 0x7755d4e09d509bc, 0x709427749d4f9c2, 0x4f9c27755d27538, 0x66dc0709dd68538, 0xa0a679ac2d99640, 0xc1a86919c699e61, 0xc1a86919c698665,
  0x98665c9f07a9e67, 0xa1b48caf4cc328c, 0xc9ea79ae8ca332d, 0x276a7026add234c, 0x577480d8574e078, 0xd3327a9e837faad, 0xd32a7cb6add2288, 0x15c5b01e8cc9e88,
  0x1e07625c551d836, 0x2e0785749d25d38, 0x5749dd793e25d38, 0x5b8974e078d6499, 0x6ed9b46d002753e, 0xc1a61995bc90118, 0xab74cc328ccae6b, 0xd2288d3327a9e67,
  0xcae6bc1b0c99f2d, 0xc1a46985c6d330c, 0x71b4cc328c9972b, 0x81f2b9aeadc1a86, 0xa234c98727a9e67, 0xab6a3a0e8691b48, 0x4f942a9e6599e88, 0x809c250b487755d,
  0xab56ed79fea0a62, 0x775e1a8e83c9ea7, 0x50b27a9f48a234c, 0xcb6ad7fa62809c2, 0xa0f0699f48d328c, 0xcaead7755d786a3, 0x80b27a9f48a2208, 0x58e078228ccb5fe,
  0x509e1685216f1c0, 0x6f09c1f1c0401c2, 0x66ddd275e168521, 0x785bc701c245d18, 0x2711866d1b3f1a1, 0x401a166d1b6f0fc, 0x4011866d1b3f09c, 0x4619b46dbc3f09c,
  0x7f93e5b8fc401a1, 0xa8d1725cb81e09d, 0x45c972e078265bc, 0xc196ed65bc98748, 0x79fe7793ec1a61, 0x984b86f11725c78, 0x1f12277b065bb59, 0x6f30645e61485bc,
  0xa19c69af06a1a61, 0xd234ca3261c9ea7, 0xa8f48822a781e86, 0x33b592e09d822ad, 0x575382e09d4f96e, 0x1d85716d384f899, 0x1d91715d9b16cf6, 0x1d91715dbc3f07c,
  0x25d9b6f0fc684f6, 0x1e07c4611b401a1, 0x57538461bc45c97, 0x709dd4f9c26f1dd, 0x1e0990111827122, 0x4f96ed651715cb8, 0x7707c4749d489de, 0x2e1dc45c9715c78,
  0x15dde1e16ed6499, 0x1d8781f12245c97, 0x4f15d4753846078, 0x10ced795d771bc, 0x4e0b8d64972e078, 0x461fe5bb595756e, 0x771bc4f15d47538, 0x7fa61a0a0250922,
  0xa8d63c9dbc5775e, 0xd234cab16ed7a61, 0xd234ca8f2b7fb06, 0x58942c1a61785c2, 0xd64b82754e0249d, 0x7089d7f9de5b94e, 0x7f9de58b06985e1, 0x77962c1a61785c2,
  0x50b0671a61785c2, 0x7189d985e19adc2, 0x7f9e12e1c258942, 0x589635bb597775e, 0x71a61785c277542, 0x275c2775e170942, 0xd793e7755d4e099, 0x4e099509dd274ce,
  0x5b938d64993395d, 0x1e1427751d2753e, 0x1e13c7751d27538, 0x4e0785bb59264b8, 0x2754225ddd2753e, 0x33b5e7fa0258942, 0x508ced7aa378d63, 0x809dd4e09927499,
  0xa0a0278ea3a9e82, 0xd230ca332dab433, 0x9af4cc328ccb727, 0xd330ccb6adc9f48, 0xcb748a22ada9e6b, 0xa9f2ba2e6bd330c, 0x2e099a0a62a8c04, 0xcb56ed66a7d2288,
  0xa2e6bab74cc328c, 0xcaf0679b48a9f2b, 0x79f4cc328ca0a02, 0x8228bab6a378ea7, 0x58e0880aa779e88, 0xa9f48a228298aa3, 0x9aeadd330ca332d, 0xc19e6d22a7cae8b,
  0xd330ca328280b2b, 0xa2eada8de3a9de7, 0x82202a9de7a2208, 0xc9f07a0a670b563, 0xa8de30a6460b32b, 0x78f27c1de77fa82, 0xa8f48caf0c80aa3, 0xa9de7a22080bb48,
  0x7fa8280aa378f07, 0xc1ea7d2328a2208, 0xa2f4cc332dab6a3, 0x58de7d23288232b, 0xcaf4cc328ccb5e3, 0x58f4c7fa0279f28, 0x58e08ab328ab6a3, 0x809e3d2208ab75e,
  0xd234ca8e08cb5fe, 0xd31fe58f275b80a, 0x58f2758e08ab6a3, 0x58f4c5bb59d79fe, 0x78e08ab5fea8de3, 0x9af0c05f07a2c2d, 0xa1aa799de7cae8b, 0xc9f07a9de7a0a02,
  0xc328280962a8de3, 0xc1ea779f48cae6b, 0xd234c7f962a8f27, 0x9af4cc3348cb6a3, 0x58a8699de7a2c2d, 0x58de75bb5e7fa02, 0x58d6ed79fe80962, 0x58aa3c9ea779d62,
  0xd316ed79fea0a02, 0xa8d63c9f07a9f48, 0xcb6ad5bb5e7f962, 0xd23288232bd330c, 0x822accb5fea8d63, 0xa1a6779c134f824, 0xa1a6779e82509e3, 0x5894279e8258942,
  0x276825089d7793e, 0xd79de4f962509e7, 0x79c9da09423389d, 0x27562509381e099, 0x2649d4f8972e078, 0x11210372bc3327, 0x275915cb81e099, 0x1f02215c781f11d,
  0x3f11725c571e0fc, 0xcced64572e05b, 0x15c785753825c78, 0x2e0786f07645c97, 0x1e0991f12145c97, 0x15c784f07c47521, 0xd64992e09d4f95d, 0x6f11725c571e0ce,
  0x15c781f099484b8, 0x1e07c6f55d4753e, 0x2e07825c7c48457, 0x5b8f61db5926457, 0x6f51d4f9381e19b, 0x3f11d985a148517, 0x90100985a1485bc, 0x696869199b16cfc,
  0x3d87616cfc90100, 0x9024645d9b99667, 0x4f95d4e1a1695bc, 0x485bd4749da8dfe, 0x15dbd575381e07c, 0xa8dfe4fa6168521, 0x6f0fc1f1bd4749d, 0x1e07c985a148748,
  0x6f51d45c574e118, 0x6852145dbc3f07c, 0x686866f0fc1f261, 0x91b27a9e6760261, 0x895a591b48c3240, 0x9ac5bc3100caf2d, 0x601006842189646, 0x15d9b36c5b47640,
  0x90180401a53d836, 0x5e99b46cdb16e1f, 0x37e406018489476, 0x45c575e8db1f21f, 0x87cdf612253d836, 0xe99b46cdb16dbc, 0x985a1354f60d857, 0x6f21f37e4070180,
  0x5e8fa0e99b36c5b, 0x99625a1a4635436, 0x901804026168584, 0x91a675e8db87cdf, 0x476406850161225, 0x695186ed9b46cfc, 0x785c23f10068521, 0xc9ea799de7a1a61,
  0x6972b9ae46d230c, 0xa9e674028691a65, 0x40246d226569727, 0x99f4c0b500696ad, 0xcb686d22a399646, 0xd234cc3327a9e67, 0xa9de7d332bcb706, 0xd22ad70aa378f27,
  0x79e6bd330ca332d, 0x919c6d2208c9ea7, 0xa8de36972dab5c2, 0x8234cc328c785a1, 0x9af2d401c250b48, 0x78d63c9ea799de7, 0x8234cc328c686a3, 0x70942c1a4671b48,
  0x695e7caead7f93e, 0xc31e168563995c5, 0x401a150b0671a08, 0x58e6b7f9de4f9c0, 0x901e16852170942, 0x70a65696467191d, 0x901c0401e168521, 0x919c63f11d7793e,
  0x58d6e401a1709a5, 0x78d6e33b59d79fe, 0xd23287f93ed0ea3, 0x4e2a7c332d26682, 0xd330ccb748ca32b, 0xcaf0cca34cab32b, 0xca2a301328d32ac, 0x822a3a9e88822ac,
  0x2753ea8ea3ab328, 0xa0aac77748ca138, 0xa8f48822a7a2208, 0xc9ea779e8cca32d, 0xc1ea7d2282a8de3, 0x9af0ca332dab727, 0xa332dd2208caeeb, 0xa9de7bae6bd330c,
  0x822ada8de358f27, 0x7f93ea09c279f48, 0x2754258f27c1f2d, 0x7793ecaeeb9af0c, 0xa09c2509384749d, 0x50b27c1de74749d, 0x475de4f804275c2, 0x5091715d381e099,
  0x785a145dbc475c2, 0xa09c2919c66f261, 0x79e40985e168521, 0xc1a4671b27c1e67, 0x785a1485c2509a5, 0xcaeeb9af0c90261, 0x6852169706919c6, 0xc31bc3f07c47640,
  0x6964671a4abae6b, 0x90100985e168521, 0x15d9b16d3c3f07c, 0x709426964645c97, 0x16cfc1f11d401a1, 0x4749d7793e15c78, 0x508974e0b81e099, 0x6f07c5751d275c2,
  0x45c972e078d6499, 0x4f11d275fe4f921, 0x58cce4e0b8d6499, 0x99e6b7f96ed655d, 0xc9f0780a86799c6, 0xa9e67a2c2dcaf0c, 0x80aa3a19e671b07, 0xa1b27a9e67cae61,
  0xc9ea799f48a32a3, 0xa9f48d328cab686, 0xc9ea799de7a32ad, 0x809c2a8de3799c6, 0xa8e86a9e67d2261, 0xcb727d2208cb6ad, 0x58a6779de358e8c, 0xa8f27a9e8c799de,
  0xa9e888232dab748, 0x8232dab748a3327, 0x78f277fa8278c29, 0xa8f48a220880aa3, 0xc9ea779f48cb682, 0x79e8ca0a88a332d, 0x7fa08a8d6380aa7, 0x58d6e02a08a8d63,
  0xd675e7f9632753e, 0x822077fa8358d6e, 0x275fe4fa82a8d63, 0xa21382e0782651d, 0x78f27a9e6779f48, 0x3f07c4749d4faa3, 0x15d382e078d6499, 0xd2208a332d33917,
  0x3f07c4768299de7, 0x3d89715c7816dbc, 0x785c278d63c9ea7, 0xa20f616dbc3f261, 0x99de77f93e98682, 0x4749d78f06c9ea7, 0x70b06a232bc328c, 0x2e0786f0fc1f282,
  0x79f2b9af4cc328c, 0x15c9916e61c9e67, 0xc19c69af0ccb517, 0x9af0c3d8786f1c2, 0x45d1b485c6
] (by decide +kernel)⟩

private def leaf_155 : PLift (ValidRefute st_143R) :=
  ⟨refute_of_checkOps st_143R [
  0x15d381e359264ce, 0xa8dfe4f9dd5756e, 0x7755d4e0784749d, 0x78dfe4fa8280857, 0x80b487751d276a3, 0xa9d381e0fc1f282, 0x45c57776a378f27, 0xa2327a9e82d2288,
  0x7f93ea0aa35b824, 0x1f1dd6f55d4749d, 0x4e1182e078264fc, 0x809c2a8f27d2057, 0x3f1dd6f51d7fa82, 0x5b8ce3d857d645b, 0x80aa3c9ea7d2288, 0xd332d66cfc98682,
  0x902a3c9ea7d2288, 0x78f27d234ccb5fe, 0xa0b48a234ccb6a3, 0xab727a9f4ca332d, 0x475384609907f48, 0x3399b685bc3f1bd, 0xa0b485bb59776a3, 0x6f51da8dfe4fb27,
  0xcb4fc985a1d2288, 0x66e4070246c9e67, 0x99e40985a191a8c, 0xa1b2779e65a1a46, 0x4f9635b96279e8c, 0x3f07c7751d2775e, 0x4e1182e078d6499, 0x16cfc7751d33857,
  0x3d8574e1181e099, 0xfc47542
] (by decide +kernel)⟩

private def leaf_156 : PLift (ValidRefute st_141R) :=
  ⟨refute_of_checkOps st_141R [
  0xa0a027755d4e099, 0x7749da8de37f93e, 0x775e34e0b8a0a02, 0xc9d38a08ced6499, 0x4e0b8a08997749d, 0x33b59265dd27727, 0x7f93ec9cb8a096e, 0x576a378d6e33b59,
  0x4fa8280b48a21dd, 0xd2288a8f27a9dfe, 0xcb748d3327a9f2d, 0x7fa82a8d6e07f4c, 0xa9f48a21382e099, 0x265dd6f49da8f27, 0xa0b27d234ccb538, 0xd328ccb5dd6f661,
  0xcb661a09c6c9e67, 0x79e8ca1b2799e8c, 0xd65fea0aa35b8ce, 0xa8f27a9f48a216e, 0xc9f48d332d7f93e, 0xd234ccb5dd6f6a3, 0xa234cc9ea7a09c2, 0xcb6add3327cb748,
  0xa8c09c9f48c328c, 0x27748a21382649d, 0x9868299cb8775bd, 0x99d6e33938d6499, 0x718b8775bd27727, 0x99d38265fe98682, 0x776a378f06a1b27, 0x79f48a226bc328c,
  0xa332da0a86c9e67, 0x80b48a21dd6f6a3, 0xa8de3c9ea799e82, 0x99f2da0b48a234c, 0xc1e6771a8cc9f07, 0xc9e6779f06a1a61, 0x79e6ba0b06c328c, 0x6f54271a6bc1e67,
  0x99e61a09dd
] (by decide +kernel)⟩

private theorem cert_0_4 : ValidRefute (initBoxes 0 4) :=
  (refute_applyPre init_0_4 pre_137 (refute_splitX st_137 9 (by omega) leaf_139.down (refute_applyPre st_138R pre_140 (refute_splitY st_140 3 (by omega) (refute_applyPre st_141L pre_142 (refute_splitX st_142 4 (by omega) (refute_splitY st_143L 25 (by omega) leaf_145.down (refute_splitY st_144R 22 (by omega) (refute_applyPre st_146L pre_147 (refute_splitX st_147 13 (by omega) leaf_149.down (refute_applyPre st_148R pre_150 (refute_splitX st_150 12 (by omega) leaf_152.down leaf_153.down)))) leaf_154.down)) leaf_155.down)) leaf_156.down))))

private def init_1_0 : Vec32 Box := initBoxes 1 0

private def pre_157 : List Nat := [0x639deb568da]
private def st_157 : Vec32 Box := applyPre init_1_0 pre_157

private def st_158L : Vec32 Box := splitYL st_157 5
private def st_158R : Vec32 Box := splitYR st_157 5

private def st_159L : Vec32 Box := splitYL st_158L 6
private def st_159R : Vec32 Box := splitYR st_158L 6

private def leaf_160 : PLift (ValidRefute st_159L) :=
  ⟨refute_of_checkOps st_159L [
  0x3d85b1543616d0e, 0x6390e3bb5b66d1b, 0x63b5a0e91b16e1f, 0x66d1b87c553d836, 0x87ec46390e3bb5b, 0xb118ed683a46c5b, 0x66d1b87c553d836, 0xb118e438ee1db5b,
  0x6b98ed683a46e1f, 0xb10760da1f156c4, 0x3d8760d8570e803, 0x25f5a0eb5b16cd5, 0xeb5b16cf6438ee, 0x154971d83a154ee, 0xe99b1ec971d878, 0x438ee069bc45c97,
  0x6390e3db5ad6c5b, 0xb119b6f21f701ae, 0x46d3c1f00870261, 0x1e13c1f07645c97, 0x4f09d45c9715d38, 0x4749d3d8760d938, 0x3551725f5b46c5b, 0xd683a4f07c438ee,
  0x1551b16c9d43938, 0x45c97d6d1b3d876, 0xd8570e8781f0ee, 0x481ae03306985bc, 0x484976f13c1f1c0, 0x25d3c1f281985e1, 0x31dd4e15d27646, 0x4f1dd70120785ae,
  0x809c21d9dc6f19c, 0x275c0a05e148682, 0xa9de725d3c1f15d, 0x275fea05e1a0a02, 0xa8de358ea74e15d, 0xd2288575fea0a02, 0xa22087faa358ea7, 0x68608ab6a3a9f48,
  0x896464382189640, 0x9121fb118ed6e1f, 0x87e2591a258a6c4, 0x87d8ed6ec43d85b, 0x87d8489629b1244, 0x895bc901c0686c4, 0xc1a46b2a61b9665, 0x99625ba6ebb1244,
  0xbaec4c1b0ab2ae5, 0x8a66bc2aca92ae9, 0x919c6b9665895a5, 0x901c0b124461306, 0xb9665895a5ba6eb, 0xc2aca92a1f985a1, 0x902c491306919c6, 0x986e5996e9bae6b,
  0xc1b0a
] (by decide +kernel)⟩

private def pre_161 : List Nat := [0x420e7]
private def st_161 : Vec32 Box := applyPre st_159R pre_161

private def st_162L : Vec32 Box := splitXL st_161 0
private def st_162R : Vec32 Box := splitXR st_161 0

private def st_163L : Vec32 Box := splitXL st_162L 11
private def st_163R : Vec32 Box := splitXR st_162L 11

private def leaf_164 : PLift (ValidRefute st_163L) :=
  ⟨refute_of_checkOps st_163L [
  0xd99b16dc0401ae, 0x484550d85b70055, 0x3543a46c1b6f1e1, 0xd81c0685aed69bc, 0x6bb5ad81a16b8ee, 0x1d9bc4f05546c5b, 0x7019b46c5b484f6, 0x484760d9bc4f07c,
  0x16cf61d87c155e1, 0x1f24045c9766d1b, 0x25d5d484766f13c, 0x995d6f13c1f117, 0x3b876d6b6090180, 0x702c445e1f6b98e, 0x638eed69bcd8240, 0x87f60901c0985ae,
  0x912e5895ae63b5a, 0xb966589646986c4, 0x919c687e40702c4, 0xb92c4912e599625, 0x6122591a2992a61, 0x45c97a05e11d9c0, 0x4e0b84f07c80942, 0x2e20225ddd5749d,
  0x809597755d27538, 0x2f95958cb87f8be, 0x3f11d2754208dfe, 0x475204e11b6713c, 0x4e0b87755d275e1, 0x5749d7f8be80942, 0x709e358cb8565dd, 0x5655d7f8bea0a02,
  0xa05e16852158cb8, 0x50aa3265fe4f8be, 0x1f11d275c040202, 0x66c5ba06a31e0fc, 0x3d8767034825c57, 0xa9c9766e81785a1, 0x786a34e1c080942, 0x80aa7d228877681,
  0x822ad
] (by decide +kernel)⟩

private def pre_165 : List Nat := [0x16b8314c]
private def st_165 : Vec32 Box := applyPre st_163R pre_165

private def st_166L : Vec32 Box := splitYL st_165 10
private def st_166R : Vec32 Box := splitYR st_165 10

private def st_167L : Vec32 Box := splitXL st_166L 25
private def st_167R : Vec32 Box := splitXR st_166L 25

private def leaf_168 : PLift (ValidRefute st_167L) :=
  ⟨refute_of_checkOps st_167L [
  0x16d0e1575a0e8ee, 0x46c5b3d87615436, 0x16cf61d8550d93c, 0x15c7b4381d4f11b, 0x45c970e91b1f10e, 0x700096f11b4f07c, 0x349d4e0976f09d, 0x46dbc4f07c70121,
  0x4f09d6852125d38, 0x475216f13c70138, 0x475a1485bc4f0fc, 0x985a1685bc7011b, 0xc1a464e13c901c0, 0x9189d90261b9665, 0x3f12108ae599706, 0x16dbc1543646c5b,
  0x6390e3bb5b46cf6, 0xd6d1b16d9f6f0fc, 0x484556f1c0d683a, 0x3f360694f6905a1, 0xc19384f11d9875b, 0x15c7b0753c4749d, 0x4e35a0e8d50d897, 0x87d9f4758e438ee,
  0x1543615dc01ec5b, 0x438ee1db5a0e8d5, 0x16e1f901c06b98e, 0x486e59962546c7b, 0x9183615dbc985a1, 0xc1a463564098706, 0x6390ed6ae599625, 0xbaee5c1b0abadae,
  0x8951b87e407030a, 0x68521b1244b9665, 0x919c6c2aca6f261, 0x986c4b966589706, 0x91a29b2aeb9ae40, 0x2753825c7c61225, 0x1f11d020784f11d, 0x25c571e05b4f0fc,
  0xe85b274d515436, 0x4750e3b8f64e35a, 0x16cfc3bb5b46c5b, 0xc1a61685bc0d83a, 0x16d0e3b81ab9640, 0x16d0e15436d683a, 0x4389715f5b3d87b, 0x15c7825c571ec78,
  0x901c0601a16b98e, 0xb9665895bc87d9f, 0x71b0a87e4070261, 0x912e5895a5c1a46, 0xc1b0a92aeb98521, 0x90244b9665895a5, 0xb970691b0abadbc, 0x6964abadaed81a1,
  0x6f13c3f1dd475c0, 0x6f2616843646c5b, 0x91a407026168455, 0x91a40985e148665, 0x476616f13c3f265, 0x4f0fc7091b16ddd, 0x77661785a13d9bc, 0x7098e438eed6d1b,
  0x67e61685bc3f240, 0x901c06bb5ad6d1b, 0x261995bc
] (by decide +kernel)⟩

private def leaf_169 : PLift (ValidRefute st_167R) :=
  ⟨refute_of_checkOps st_167R [
  0x89410b121f6b98e, 0x6122587e4091184, 0xa1ac49961fb1244, 0x90220691ae63826, 0xd7ec491184b961f, 0x882e5ba6ca6b98e, 0x911a4612e587e40, 0xb95a5ba6ca92ac4,
  0x6964a6bb5fd8240, 0x6f240701006958e, 0x46dc0985e1486e5, 0x985bc4f1e1485c6, 0x612e5996256942b, 0x87e4070100986c4, 0xb29ae6390e46f5f, 0x612e59962571ae9,
  0x901c098521b1244, 0x6b98e46dbcd7e1f, 0x895a571ae9b2a4a, 0x6852191184b9665, 0x929ae6f35f70261, 0xc1665d81a1695c6, 0x486867191b70261, 0xa1a61785bc4f1e1,
  0xd6d1b3f11d70009, 0x66d1b3f1216390e, 0x3f35f4018e43b5b, 0xa091b775c05075b, 0x4f1dd985e150521, 0xa1a4671b2779dbc, 0x7766178521a0942, 0x9968691b2779d3c,
  0x775e1a0942c16e5, 0x50a8679b27cad3c, 0xc3282c9de777682, 0x995a5bae4bc3327, 0xa19e671b2bbaf05, 0x99de7c2b0ca31c0, 0x92f0c9868270b27, 0x401ae032c491a67,
  0x701e14845b6f1c0, 0x5bc4f1e14851b, 0x701a1485bc4f11b, 0x46c5b3f02278640, 0x1543616dbc15436, 0x8964070306985a1, 0x9130691a61b9665, 0x3564006ee599625,
  0xb29aed6ae599625, 0xbaec49130691b0a, 0x901c0b9665896e9, 0x99625c1a46c2aca, 0xbae61686c4912e5, 0x99706ba629c2aca, 0xb2a4abae40b12e5, 0xb9625c1ae98a70a,
  0xc2a4a9aec491184, 0x89706919c69ae65, 0xc2aca92aebb9665, 0x985a1b1184c19c6, 0x70225919c68a66b, 0x611ae638ee87f60, 0x16e40d6b5fd81a1, 0xb28f6b966589455,
  0x46ec49130691b0a, 0xc29bcb9665ba6eb, 0x71a6ba0661c19c6, 0x4f121c9f2ba0706, 0xb96407015d685bc, 0x9ac487d840a9e1, 0x87ee563b609018e, 0xb96e98a6c4912ca,
  0xba629b1184c2aca, 0xba629b1184c2a1f, 0x6130a6b98ed7e1f, 0xd7e40702e98a6c4, 0x48644b970a6b98e, 0x6f240702e5b2a4a, 0xc2ae5ba629b2a4a, 0x701c66bb5f9ad84,
  0x69a6b9870671a60, 0x4845b6f1c04018e, 0x901c080942785a1, 0x509dd575e1b953c, 0x5093c785e30a602, 0x7faa358ddd57602, 0x7fa0278d638215d, 0x58dfe809c278d63,
  0x50dfe809c2785e3, 0x4753e709e178d63, 0xb28155753c78521, 0x902c491184ba629, 0xb96e98a58ed7e1f, 0x91229b2a1fb1184, 0x87d8e3b834b9640, 0x8a4f61dac41543a,
  0x1575f87c366105b, 0x8a4f61dac4638ee, 0x154366103a16e1f, 0x16d0e3b8f61db5f, 0x6f13c3f07c45c97, 0x45c977755d1d83a, 0x1d9bc4f07c50855, 0x25c575749d785a1,
  0x2e1bc1f1fe70117, 0x275e158cf61d938, 0x25d5946ddd5751d, 0x58d382e13c7f8be, 0x70942565dd5749d, 0x575e158cb87f8be, 0x90244439fe80959, 0x1543616c07b945b,
  0x1f2607852171812, 0x78521a19c616cfc, 0x15d1b16cfc1f261, 0x4f07ca0a861d836, 0xc9de7154760d857, 0x16e82508f61d9dd, 0x6f13c3f07cc9d17, 0x46ddd985e13d876,
  0x6f13ca0942a1917, 0x99e82c19dd98727, 0x9970691b06c3327, 0x6b80c1543616ee5, 0x6b98ed8240701a1, 0x63b60901a1b9665, 0x9970691b0ab29ae, 0xc2acabae1f902e5,
  0x91184b9706ba629, 0xb2a4abae1f902c4, 0x87ec4612e5ba629, 0xb966516e408a6ca, 0xba6ebc1a46c2aca, 0x8a72b9af0ab2ae5, 0xcaeeb91306c2ae9, 0x91b0ab2a4ab9665,
  0x8a72bbae6bc1a86, 0xc2aca92ae5996e9, 0xbae6bb1306a19c6, 0x486e5996e98a72b, 0x919c6c2aca929e1, 0xcae6ba0a44c1a86, 0x1f28671a8c48665, 0xd8fc1f05b484fc,
  0xb2ae5900011545b, 0x9972b9130aba629, 0x79e6bc1a8671a8c, 0xa0942a19c678521, 0x77521c9e6779d3c, 0x99de74f28250a86, 0x79e8270a8677727, 0xa1b0c785a1c9e67,
  0x99f2b9adc070b06, 0xc1a86c328c78727, 0xe85b90327cae82, 0xb28f61dae515436, 0x4f07cba62946c5b, 0x45c5777644c2876, 0x4f07ca09429972b, 0x71b2779e8c1d9bc,
  0x775e168521c1a86, 0xa09c2c9de7cad17, 0x79e8c6f1c0785a1, 0x43b5b46cfc439c2, 0x771bc7755d46d3c, 0x9112278dfe785c2, 0x912cab966589640, 0xb2ae5996e98a6c4,
  0x985e1486e9a19c6, 0x69646045dd4f142, 0x785a1b12e599625, 0xba629b29bc70261, 0x9962569686919c6, 0x68521a0ac4612e5, 0x63b60901c0985e1, 0xa1a4679e29c29ae,
  0x612e59962569706, 0x701e1a0942b1244, 0x639bc4f21fd8240, 0x79ee98a70ab29ae, 0x612e599706a19c6, 0x985e16868250ac4, 0x639ddd7e1fd81c0, 0xc1a86919e7c29ae,
  0x87f606868270ac4, 0x896679adae63b5f, 0x8964687e40b1265, 0x9964a8a61fb1184, 0xcae6b985e1c16e5, 0xa0a65c1a8671aca, 0x78521a19e7ba68c, 0xc9d3ca094279e4a,
  0x71b2b77705b9665, 0xc9e6779e8ca0a86, 0x71a6779e6178521, 0xa09c250b06a1a46, 0xb966589727cad3c, 0x92a8c7751d78521, 0xa0ac4a1a4671aca, 0x986e599667ba5bc,
  0x4f0550e91b91a4a, 0x16da1484f61d9bc, 0xd9bc4f2407011b, 0x700d5155e168521, 0xb95ae3d876d6a40, 0x4f07c7011b16de1, 0x575e1484760d9bc, 0x508d51551725ddd,
  0x1db5a6f13c1f202, 0x25ddd575e1685ae, 0x901c04020250917, 0x786e5895bc4f07c, 0x25c5b7755d27661, 0x1d9382e20250a44, 0x4e0b825ddd5749d, 0xe93c06ddd5749d,
  0x43938d689d35497, 0x6852146dc0775ae, 0xd81426f13c3f1e1, 0x709ae46cfc7751d, 0x154974f240685bc, 0x4e0b85749db9625, 0x45c9715ddd91076, 0x91959985e12e1bc,
  0x895fe2fa0250b06, 0x7755da8d63b9665, 0xa0a02b1306c2aca, 0xa8d63ba6eb7f8be, 0xda40004bec2aca, 0x6b876d6ae535455, 0x6f1c0ba51725eca, 0x56681985e1c28b8,
  0xbadfe80b0691a6b, 0xb2a4aa8ee599625, 0x9aec461306a230a, 0xb9625ba629caeeb, 0x61286c2aca92a1f, 0x996258a72bb1244, 0x71b0ab2a4a87ee5, 0xbae6bb1244c1a86,
  0x985e1b9665ba72b, 0xcae82c1a86c2a81, 0x6bb5ab94d590327, 0x8970a901c0ba6ca, 0xa0661785a1b9665, 0xb1244c1a8691aca, 0x99625ba629bae40, 0xc1a86c2aca92ae5,
  0xba72bbae6bb1244, 0xa1a4671b0a99727, 0x9972799f2b9af06, 0xa1b0aa3261786e5, 0x89640c9f2ba0b06, 0xb96e9b1244b2ae5, 0xb12e571812ba6ca, 0x912cab962598240,
  0x96e9b2ae5ba6c4, 0xb2ae589640b12e5, 0x92ae5ba629b1244, 0x484221f1210370a, 0x43b5ad6dbb46cfc, 0x474235753c3f101, 0x68501775bd4f07c, 0x6f51d4f0fc46c5b,
  0x16c7c6850116ddd, 0x6b90ed68d50e81b, 0x475424f1e646e60, 0x155dd7993c989dd, 0x1d83615c5b3d876, 0x1d93c3f07c15517, 0x1d5d45d1b474f6, 0x154360091b16cfc,
  0x16c071d83615c03, 0x16c9c0787615436, 0xd68d50d89715c78, 0x2712170121739ae, 0x2707846c7b16cfc, 0x4e1181e07625c57, 0x16c9d3f11d3d857, 0x3f11d274094e0b8,
  0xd91715c7816d3c, 0x485aed69bc3551b, 0x485bc4f0fc701a1, 0x775bc7011b475a1, 0x16cfc7751d27423, 0x3f07c7751d4f11b, 0xd93c2705746c5b, 0x355177751d3d876,
  0xd683a4f0fc2707c, 0x1545746c5b775ae, 0x1d8364f09c98240, 0x45c571e1dd475e6, 0x6b836d683a4f0d5, 0x6bb5a98262355dd, 0x2f95dd81a5919a6, 0x16cfc484222e005,
  0x6f0fc354f60d91b, 0x3f11d685aed6b5b, 0x1f15d4749d0245b, 0x1d83615cb816cfc, 0x45c575647c2f8f6, 0xe8fc1f0d51d836, 0x4f0553d83645f5a, 0x1f15d4747646c5b,
  0x1e15d4f8be4f09c, 0xd959264be15cb8, 0xe95d474d51e13e, 0x2707c4391715f5a, 0x16cd53d8364f0fc, 0x3b8572e35a0eb5b, 0xd693e354365650e, 0x7f5dd6f4fc4750e,
  0x709dd709e303a82, 0x6964091a6168662, 0xd82406124ab9625, 0x87ec5895a56b98e, 0xa09e6d7f6061229, 0x895a5919a60b327, 0x660b959f90184, 0xd82e569660901ae,
  0x98240c2a4a6b8ee, 0x6bb5ad81a569a6b, 0xd6b60694d50ea40, 0x7768250a86799ae, 0xa31dda0942c9de7, 0x4f8be2e159265e7, 0x989c2775bd4f959, 0x3bb606964669a61,
  0x484eed6dbb46cfc, 0x1f11725c761543a, 0x16c9d4e0b86f0fc, 0x438ee25c57d6d1b, 0x4749d1d8362e13c, 0x3545525f5a0e85b, 0x438762e35a1f0ee, 0x46dbc4f0fc45c97,
  0x275214e1182e1bb, 0x25c7b270992711d, 0x25c786f13c1f117, 0x701384749d68521, 0x354f60d85b6f11d, 0xd85b3f35a0e91b, 0x438ee35455d6cf6, 0x6ed1b4390e3db5a,
  0x6f1e14858e3bb5b, 0x982405099f78542, 0x9858e3b834b95dd, 0x911ae63b5a87d9f, 0x9962587e60902c4, 0xba62987ec4912e5, 0x92a44c16e599686, 0x71b2bc166569686,
  0xa1a46985e179e86, 0x92ae5995a5a0b06, 0xc9f2b90306a1b0a, 0x6ed1b3f10ec3305, 0x46dbc3f1e143b5b, 0x3f1e14050ed6dbb, 0x719c0985a1709bb, 0x985a170a86985e1,
  0x685c278706a19c6, 0x89640c1a4671a61, 0x919c6c2a61b9665, 0x9866589667c1a86, 0x99eebc1a86919c6, 0x91b0ab2a4ab9625, 0x895a58a6ebb1306, 0xa1b0ab2a4ab9665,
  0xba629901c0b1184, 0x985e1686e5895a5, 0xc1a4671b0ab299f, 0xbae40702c491184, 0x786e59962569629, 0xa1a4671b0a92a61, 0x99eeb9028261306, 0x67e61686e5995a5,
  0x9ae60c1b0a6bb5f, 0x67e40b1184b958e, 0x912e58958ed7e1f, 0xb96e98a6ca902c4, 0x9122992a1fb1184, 0x89706919a592ae4, 0x92aeb902c4b9665, 0x8970691ae9c2aca,
  0x92aebb1244b9665, 0x89706ba629c2aca, 0x9aec491184b9665, 0x8a70ab2a4acaeeb, 0x9962569706a1a46, 0xd7d9fb1244612e5, 0xcaeeb9adae6390e, 0xc1a86ba629c2aca,
  0x901c0612e5995a5, 0x92b2ba318e43b5f, 0x895a5c1a8671b0a, 0x46f5f701e148584, 0x7852179f2ba310e, 0x509e7a311b4f0fc, 0x11d
] (by decide +kernel)⟩

private def leaf_170 : PLift (ValidRefute st_166R) :=
  ⟨refute_of_checkOps st_166R [
  0xd6b5f87d9f6018e, 0xe85b702c4438ee, 0x46c5b438ee06855, 0x16d0e15436d683a, 0x154f61d83646c7b, 0x438ee1db5b46dbc, 0x46c7b701a16f1a1, 0x154573f121d683a,
  0x63b5b3f0f646c5b, 0x16f5f8fe1f67d84, 0x6390e3b8550db5a, 0x87d9f901c0b1184, 0x70121b12e5ba63f, 0xb2a4a0e91b16e40, 0xd9bc486e5ba70a, 0x3d876ba70ab2855,
  0x1d8550d91b16f0a, 0x46dbc8fdc043801, 0x8a6ca9291b486e5, 0x702c4c2a65696e9, 0x71aca486e9bae6b, 0xd7cfc611218a5bc, 0x46dbc1f1c043b5b, 0x484d5154760d83a,
  0x3d876d691b16c7c, 0x25c7b1f10e
] (by decide +kernel)⟩

private def leaf_171 : PLift (ValidRefute st_162R) :=
  ⟨refute_of_checkOps st_162R [
  0x25c5b3d8761543a, 0x154971d8361f117, 0x6390e1db5a0e8d5, 0x1f11b16e1f25dae, 0x1551725c760d93c, 0x438ee1db5a0e8d5, 0x87e40700976b98e, 0x3d8764f07c46c5b,
  0x4e1bc4f11725d1b, 0x486407009d985a1, 0x25c9d985bc4f07c, 0x701ae438014e306, 0x1d83646dbc4f240, 0x985a1486e535455, 0xd691b4f07c27640, 0x6390e1d91725c57,
  0xb966589706919ae, 0x4e1bc4f09d901c0, 0xb96658964645c97, 0x87e40985a148644, 0x9193846dbc4f0fc, 0x98644b966589706, 0x71b0abae6b47640, 0x485c69ae65c1a46,
  0x46dbc4f1c06b90e, 0x68521354551d83a, 0x15f5a46d3c1f09d, 0x275c06b87645c97, 0x4853745d386f13c, 0x11d
] (by decide +kernel)⟩

private def leaf_172 : PLift (ValidRefute st_158R) :=
  ⟨refute_of_checkOps st_158R [
  0x6390e1575a0e8ee, 0xb111b16e1f901ae, 0x46c5b3d87615436, 0x1d8364f07c45c97, 0x4381c25c7615497, 0x3d83645c3a46c5b, 0xe91b4f07c35455, 0x4f1ae438ee1db5a,
  0x46c5b6f1c045c97, 0xd9bc4f07c684b8, 0x25d5d275c068476, 0x2e35a7852135455, 0x275426b90e1d938, 0x6f13c3f07c7755d, 0x5749d701e168497, 0x509382e11b16ddd,
  0x1f15d4749d2f921, 0x1d8b81e1594f0fc, 0x1e0991ecbd274be, 0x1d9170e91b16d0e, 0x25c5746d3c1f0f6, 0x6f13c354760d917, 0x6390e3b897d683a, 0x87e4070261685ae,
  0x1f121b12e546c5b, 0x684f61d8366f13c, 0x45c9715d1b27661, 0x4f07c901c0c1937, 0x986e5996254e1bc, 0x996259130691857, 0xba6c487d84c1ae5, 0x701ae6390e0070a,
  0xb96658951b6f240, 0x3f21f9026168521, 0xb9a4671b0a46d3c, 0x47640912e589706, 0x9866592aeb9adbc, 0xe91b6f1c06b90e, 0x1d87c48455
] (by decide +kernel)⟩

private theorem cert_1_0 : ValidRefute (initBoxes 1 0) :=
  (refute_applyPre init_1_0 pre_157 (refute_splitY st_157 5 (by omega) (refute_splitY st_158L 6 (by omega) leaf_160.down (refute_applyPre st_159R pre_161 (refute_splitX st_161 0 (by omega) (refute_splitX st_162L 11 (by omega) leaf_164.down (refute_applyPre st_163R pre_165 (refute_splitY st_165 10 (by omega) (refute_splitX st_166L 25 (by omega) leaf_168.down leaf_169.down) leaf_170.down))) leaf_171.down))) leaf_172.down))

private def init_1_1 : Vec32 Box := initBoxes 1 1

private def leaf_173 : PLift (ValidRefute init_1_1) :=
  ⟨refute_of_checkOps init_1_1 [
  0x36c5b4f2406b92e, 0x5e8db37d806b80c, 0x4b90ed819f37d80, 0x5e92ed6cdb16dae, 0x4b90ed818067cdf, 0x5e92ed6cdb16dae, 0x4b90ed818067cdf, 0x16c7cd818067dae,
  0x5e9ae4b90ed6cdb, 0x5e85736c5b1f076, 0x4b81c1f11737c76, 0x5eb5b36cf636c5b, 0x6bb5cd819f6b92e, 0x45c7c1d85716d2e, 0xd73606b92e43b5c, 0x16c07b96406bb5b,
  0xd6cdb4383408076, 0x37ee5901806b97a, 0x90180b121f67d7a, 0xb124487d7a37ee5, 0x87e40881ae01a25, 0x602c4b957a3e8db, 0xb29ae43b5b87d9f, 0x87f6090220602c4,
  0xb1184b96e98a50e, 0x61229b28db87e20, 0x36e1f902206b8df, 0x87d9f602c4b957a, 0x6b90ed8240b12ca, 0xb12ca92ae5896e9, 0x5eae5ba62936e40, 0x8a6c48961fb2a4a,
  0x88180696ca92ae9, 0x4b9a48a61fb1184, 0x15c7c1d93c1f1ce, 0x45c971d93c45c97, 0x25c7615d5d4f07c, 0x4b81e5753c1f117, 0x3d89715c7816c9c, 0x4f09d4b92e4635b,
  0x255d275382e05b, 0xd713c1f15d4749d, 0x4b91725c574e078, 0xd713c1f15d275ae, 0x6b90e3d87615cb8, 0x564db16d5d2f980, 0x5e8be1d89715cb8, 0x4f8be45c972e159,
  0x439385675c4f07c, 0x25d1d2753e6b92e, 0x6b90e1e0dbd7180, 0x16cdf600575e8df, 0x3a82774f63e8db, 0x575c24f1dd57542, 0x601ce4b90ed85a1, 0x601424f1e1685c0,
  0x4f0df709dd5751d, 0x5e9dd57761785a1, 0x601c2509ce4b90e, 0x36f5c477614f8df, 0x9f27a090e3eb5b, 0x70361985e1685ce, 0x78682c1a869190e, 0xa1a46c9e6790261,
  0xc2aeba0ae599706, 0xb9706a1a46c9e67, 0xc9f0acaeeb9af0c, 0xbae6bc32e5c19c6, 0xc1a8671b0a92b2b, 0x9ae8c43b61985a1, 0x919c6c9e6779f2b, 0x785a1b966569706,
  0xc328c439c0d8661, 0xc9de7c2b2bbae6b, 0xa31ced6e82c1a86, 0x509bc785c699e6b, 0x355d2760278602, 0x4f07c775e1485ce, 0x786025087615dbc, 0x7fa025093c5749d,
  0x2fa0258ddd5749d, 0x7f9592f9632e1fe, 0x1f15d8092e4381a, 0x7f8be58cb816d3c, 0x5741c7f8be5655d, 0x5675b2f8f62e05b, 0x4f1e17f9ce4b90e, 0x4f9dd5760270942,
  0x43b61709e3775fe, 0x25d592f8762e15d, 0x784b86f13c7f917, 0x4fa02709595751d, 0x475e34b90ed71fe, 0x4fa02709427755d, 0x4bb5bd71bc4f1fe, 0x709dd475e178dce,
  0x785c2739e173b5c, 0x73b61785c273b61, 0x77661785a1709c2, 0x80942c1a869193c, 0xc9e675749d90282, 0x2e1fe2f963b9665, 0x2fb06a1a46c2b0c, 0x7fae5c9f2bbad59,
  0xa332bbae6bc2b0c, 0x9af0cb9727c1a4a, 0x919c692a8ccaeeb, 0xc9e6779eebc1a86, 0x985e1686e5995a5, 0xc1a86919c6c2b0c, 0x9ae40a0a0270942, 0x9972799de7caeeb,
  0xc328c5766158ee5, 0xc1a86919c6c2a4a, 0xcae6b7fa8280942, 0x785e39972799de7, 0x36e82a1a8c77661, 0x602c49121f67d7a, 0x9121f37ee589640, 0xb9625ba57a3eac4,
  0xb292ed6cdb16e1f, 0x87cdfba4765eac4, 0xd6cdb16cfab12ca, 0x600765e9ce6b92e, 0xb96251f21f37e40, 0xba6ca3ea1fb1244, 0x4bb5b36c5bb12e5, 0x1dae98a6ca739ae,
  0x15c7c90180b124a, 0x45e401d99fb9517, 0x4b8061d8571f2e5, 0x3d8573e8db16c7c, 0x901ae438fad6cdb, 0x912ca87ee58957a, 0x995a58a64ab92c4, 0x6964ab924471ae5,
  0x719c0995c698665, 0x5eb5b36c3b43b61, 0x6026187d9f739ae, 0x87d9f5e8dfb9640, 0x896e990180b1244, 0xb1244b2a1f37ee5, 0x87ee599625ba57a, 0xc2aca92ae9b12ca,
  0x6b801b12e599629, 0x912e587d9f90180, 0x71acab966589640, 0x986e5996e9b1244, 0x696ebc1a46c2a4a, 0xd824091a4ab9665, 0x67e40601ae695ae, 0x9962590244b961f,
  0xba6c4911c6b2ae5, 0x91b0a92a61b9665, 0x92ae5995a5baf06, 0x1a56bb6090246
] (by decide +kernel)⟩

private theorem cert_1_1 : ValidRefute (initBoxes 1 1) :=
  leaf_173.down

private def init_1_2 : Vec32 Box := initBoxes 1 2

private def leaf_174 : PLift (ValidRefute init_1_2) :=
  ⟨refute_of_checkOps init_1_2 [
  0x3f07c576617394e, 0x60100685ce034db, 0x601006859b36cfc, 0x1f1ce5392ed85c0, 0x4019b36d4ed70fc, 0x7394e4bb61685c0, 0x53b5c3f07c17180, 0x6857a7010066cdb,
  0x7394e4b8db37f61, 0x37f616857a70180, 0x4bb5c3f07c1709d, 0x5e99b36d807394e, 0x1f05c274df60097, 0x5e99b36c780e8fc, 0x37d80400d50d897, 0x36c9d155385e83a,
  0x5381b5e83a35436, 0x3557a0e8db3f180, 0xd85c067d7a36cdf, 0xd735d685ce5392e, 0x25c7c1714e701ce, 0x4e0971d87815436, 0xd77617394e4bb5d, 0x17008c1a6173b5c,
  0x4b83436c2125c7c, 0x685ce66f5c3f05c, 0x66cdb60100c1a61, 0xc1a61686e5901c0, 0x9019b36cdf60100, 0x6000791ae59957a, 0x3e83a46cdb3f0df, 0x36f5c170d515436,
  0x1712e154360e91b, 0x66cfc90261905ce, 0x90220701a1b9706, 0xd8661b12e5b2aeb, 0xc1a46c2aca7392e, 0x3f261b9625bae6b, 0x66ec4c1b0ab2a4a, 0x90220ba629bae6b,
  0xb12e5c1a46c2aca, 0x92ae98a6ca92aeb, 0x5749d7b94e691a5, 0x575382e07827497, 0x1e15d275382e097, 0x7d5d275382e097, 0x2e0782647c2f54e, 0x2f94e53939d7117,
  0x2f80a2f9591f15d, 0x4e0782675d2753e, 0x1e35d275ee7394e, 0xa09ee7392e45c97, 0x15c783f07c171a1, 0x7392ed753866c97, 0x400fc171a1a09ee, 0x686407019b36d80,
  0x36cdf60100c1a61, 0x985a15ea407019b, 0x16cfc01cdf60306, 0xd91715c3a46cdb, 0x66cfc985ce17055, 0x99640881c068706, 0xc1a8691b0a986e5, 0xc2acab95e7baf26,
  0xb2b2799eeb9ae82, 0x9ae8cc9b06a1a46, 0xb2a4ab962599eeb, 0x9af06a1a4671b0a, 0xb2a61b962599eeb, 0xa8dfeba6ebb1306, 0x709e3575fe58c0f, 0x785a17b94e4bb62,
  0x7f9a158d5d809c2, 0x66f6270980401e3, 0x3f0df601006852e, 0x709ee0a348a8cdb, 0x99d2e78762a0a02, 0x9868280aa3c9ea7, 0xa1b27a9e67d2288, 0xd2288caf0ca8f06,
  0xa332dc1b27a9e67, 0xc9de7d232bd330c, 0x9af4cc328ccb706, 0xa09c2c9ea779f2b, 0x8234ca32ad4bb62, 0x71b2799de7d2288, 0xd8a82809c2c1a86, 0xc328ccb6ad4b9e1,
  0xc9ea7d2208caf4c, 0xa228cab5eed72a3, 0x2fa0258ddd809e7, 0x275fe809427b80e, 0xa8d6325c787755d, 0x7f8be58d5d2fa02, 0x5749d5392e06aa3, 0x4b83466cfc1f05c,
  0x25d9bd70fc1f05c, 0x809382e2407b836, 0x809c278d637749d, 0xa8dfe4f8be68682, 0x7755d4e0995749d, 0x685e34fa82809c2, 0x5392e0d1a1a09c2, 0xd99bd70fc1715d,
  0xa8dfe901c07b9ce, 0xc1a67a226168682, 0x901c066cdb60100, 0xc1a46985a1b9665, 0x36ee59964060100, 0x90306a1a46c299b, 0xa1a46c2ae5996eb, 0x92ae599eeb9af06,
  0x901c073801a1a46, 0x686e53543636cfc, 0xc1a467197a36e61, 0x696eb5e8df90180, 0xc1a86c2a4ab9665, 0x37da599e6b60100, 0x3ea4060100919c6, 0x36d9f37e616957a,
  0x5e8fa901c060100, 0x701c666d9f985a5, 0x36cfc901c073b61, 0x5e8fa36e61684d5, 0x67cdf9018040246, 0x401a53e99b46cdb, 0xd760278dee538fc, 0x709e37b94e78dee,
  0xd755d7f9a1a0a02, 0x70aa378d637b99b, 0x4b9fe68762a0a02, 0xa8de3a9e67a21ee, 0x985a1d8a82809c2, 0x91aa799e887b92e, 0x3f24098682a8e86, 0x7b99b6964699e88,
  0x809e37bb62809e3, 0x809c278de37bb62, 0xc9ea799d5d7fa82, 0xa1b48a2261a8d63, 0xc9ea799f2bcb706, 0xcaf2dc1b48d330c, 0xc9e6bab74cc328c, 0xd330ca332dc1b48,
  0xc9ea799de79aead, 0xa19c6d22888230c, 0xcaf2da0a0270b06, 0x78d63c9ea799de7, 0x8234cc328c986a3, 0xab682c1a86d2288, 0xa9e6779f2b9af2d, 0x8234ca32a358f27,
  0x4fa8280a86d2288, 0x8215da8d63a9ead, 0x996407019b3f1fe, 0x4030691a61686e5, 0xc299b46ee599640, 0xd70fc1f240c1a46, 0xc289766ee5bad4e, 0x1f11bb96eb90100,
  0x25d9b7394ed70fc, 0x9189d90100985a1, 0xbad1b902e599706, 0xd70fc1f2e5c1b0a, 0xc2aca92aeb7394e, 0x27661686e59ac97, 0x98497703064e078, 0x1c971e09dc1938,
  0x1e11b3f07c2754e, 0x7392e46f5c3f117, 0x90220c1a4666e61, 0x882ca92ae5696eb, 0x3f05c4b9a469629, 0x701ee7399b36f5c, 0x40306985a1a0a40, 0x996407019b36d80,
  0xc1a46c2a61686e5, 0xb9665bae4060100, 0xa1a46c299b36cdf, 0xc2ae5bad7a90306, 0xc1a8692b2bbae6b, 0x99640701ce006e5, 0x90306a1a46985a1, 0xc2a4ab966579eeb,
  0x99f2b9ae82c1a86, 0xc1a8671b0c99727, 0x719ced866199e6b, 0xd83a36cfc37d80, 0xd5
] (by decide +kernel)⟩

private theorem cert_1_2 : ValidRefute (initBoxes 1 2) :=
  leaf_174.down

private def init_1_3 : Vec32 Box := initBoxes 1 3

private def pre_175 : List Nat := [0x320e91a64e6e93a]
private def st_175 : Vec32 Box := applyPre init_1_3 pre_175

private def st_176L : Vec32 Box := splitXL st_175 13
private def st_176R : Vec32 Box := splitXR st_175 13

private def leaf_177 : PLift (ValidRefute st_176L) :=
  ⟨refute_of_checkOps st_176L [
  0x4758068521709ee, 0x785a1485c26f0fc, 0x7b96e53b62a0980, 0x3f16ed751d27682, 0xd8a82709e1485bc, 0x60282685ee5b94e, 0xc9d6ed751d2747d, 0x36e61785216f0fc,
  0x3f100d8a827099b, 0x785a1c9dee5b94e, 0x40362a09c266cdb, 0xd751d2747d2f980, 0x3f1a1c9dee5b94e, 0x686822e19b36dbc, 0x1f4be6010098641, 0xc9e672645b4749d,
  0x66cdb6f0fcc1a86, 0x685213d83615cb8, 0x36c5b6010098641, 0xc1a861d9595e99b, 0x5e8db3f0be37d80, 0x16cdf99cf60d857, 0x70df6017a66cdb, 0x16cfc47580985a1,
  0x354f60d97a66cdb, 0x3f0df60100c1a86, 0xc9e67cad7a66cdb, 0xc1b0c87d9f70180, 0x7018098641785a1, 0x91225c1a46cae1f, 0x87e61905e1d8a82, 0x89706a1a46c9dee,
  0xc328270a44b9665, 0x5b9c591a6792aeb, 0x2647615cb82747d, 0x5b94ed79592e097, 0x1eed775ed89ee
] (by decide +kernel)⟩

private def pre_178 : List Nat := [0xbce4e]
private def st_178 : Vec32 Box := applyPre st_176R pre_178

private def st_179L : Vec32 Box := splitXL st_178 8
private def st_179R : Vec32 Box := splitXR st_178 8

private def pre_180 : List Nat := [0x841a449]
private def st_180 : Vec32 Box := applyPre st_179L pre_180

private def st_181L : Vec32 Box := splitYL st_180 7
private def st_181R : Vec32 Box := splitYR st_180 7

private def pre_182 : List Nat := [0x29cc8]
private def st_182 : Vec32 Box := applyPre st_181L pre_182

private def st_183L : Vec32 Box := splitYL st_182 25
private def st_183R : Vec32 Box := splitYR st_182 25

private def leaf_184 : PLift (ValidRefute st_183L) :=
  ⟨refute_of_checkOps st_183L [
  0x7b9bcd751d1f54e, 0x3f1a148727a09c2, 0xa09c2c1a61785bc, 0x6f0fc401a148727, 0x2267c1a8666e61, 0x16d3c3f11d401a1, 0xd747d3d87615d1b, 0x5387615c5b4f0fc,
  0x47661a0a627b87d, 0x905e170b06c9dbc, 0xa0ae5c1aebc3261, 0xb2b2bbadee53b62, 0xc1a46c328cc9e67, 0xc9f2bbae6b47682, 0xb2a4ac328c6f2e5, 0x99f2bbae619070a,
  0xb2aebc32e5c1b27
] (by decide +kernel)⟩

private def pre_185 : List Nat := [0x1948a2108a7693a, 0x210652292521125, 0x22925]
private def st_185 : Vec32 Box := applyPre st_183R pre_185

private def st_186L : Vec32 Box := splitXL st_185 3
private def st_186R : Vec32 Box := splitXR st_185 3

private def pre_187 : List Nat := [0x13a]
private def st_187 : Vec32 Box := applyPre st_186L pre_187

private def st_188L : Vec32 Box := splitYL st_187 14
private def st_188R : Vec32 Box := splitYR st_187 14

private def leaf_189 : PLift (ValidRefute st_188L) :=
  ⟨refute_of_checkOps st_188L [
  0x809c2d8ea378e0e, 0xd2288539bc68521, 0x6f1a14868270aa3, 0xd332dc9ea7d2288, 0x7080dd332dc9f48, 0x8394ed753c47521, 0xd220883b5dd8ea3, 0x785a14868270b27,
  0xd332d66cfc40261, 0x985a1a0a02c9e67, 0xa9e67d332d70100, 0xc3261a8f06a1b27, 0xa9e6779f48a2208, 0xa332dc1a8671b27, 0x79f48cae6bd330c, 0xa09c278dc6c9ea7,
  0xa32ad985e168521, 0x485c271a6779e88, 0xfc401a1
] (by decide +kernel)⟩

private def pre_190 : List Nat := [0x1ca]
private def st_190 : Vec32 Box := applyPre st_188R pre_190

private def st_191L : Vec32 Box := splitXL st_190 2
private def st_191R : Vec32 Box := splitXR st_190 2

private def pre_192 : List Nat := [0x44]
private def st_192 : Vec32 Box := applyPre st_191L pre_192

private def st_193L : Vec32 Box := splitYL st_192 14
private def st_193R : Vec32 Box := splitYR st_192 14

private def leaf_194 : PLift (ValidRefute st_193L) :=
  ⟨refute_of_checkOps st_193L [
  0xd228870aa378e0e, 0xa2208d3327a9e82, 0xa234ca8f27cb748, 0x8234cc9ea7cb748, 0xc9c12d22a3cb748, 0x71b2748682989c6, 0x71b2709f2dd3121, 0x7bb5d4e13c47521,
  0x79e8cca288a8e0e, 0x475e1485c2c9f48, 0xa8f2783b5da093c, 0xc9ea779f2dd2288, 0xab68270b48d328c, 0xa09c2821e1485e7, 0x485e379d4e4f362, 0xa09c27bb5d475e1,
  0x79d4e6f13cd7762, 0xa1b2799d1d485c2, 0xa9f2b9af0ca0b06, 0x9af4cc328cc1b27, 0xab706a1b488232b, 0xa9e67d330ca332d, 0xc32ada8f06a1b27, 0x79f48a2208cae6b,
  0xc328ccb727a9e67, 0x70b6379f489af4c, 0x485c6a9ead53a82, 0x6f13c3f11d821a1, 0x5399bd75e168763, 0x46d1d485c0401c2
] (by decide +kernel)⟩

private def pre_195 : List Nat := [0x1ca]
private def st_195 : Vec32 Box := applyPre st_193R pre_195

private def st_196L : Vec32 Box := splitXL st_195 2
private def st_196R : Vec32 Box := splitXR st_195 2

private def leaf_197 : PLift (ValidRefute st_196L) :=
  ⟨refute_of_checkOps st_196L [
  0xd85b0711715c78, 0x16cfc60100098f6, 0x36c5b400f666cdb, 0x66cdb16cfc0199b, 0x36c5b400f60d83a, 0xe8fc080360e99b, 0x36c5b60100030d5, 0x354551d8365e8fa,
  0x1d83615d7a0e85b, 0x25d9b46cdb154f6, 0x2e17a3e8fc60076, 0x2e15966d1b36c97, 0xa8dbc7f8be60100, 0x708287085b985e1, 0x6f0fc601a148682, 0x4872766d1b36c5b,
  0x6f13c3f240985e1, 0xa09c2c1a865e85b, 0xc9e67caf5d985a1, 0x99f0c60261c1a86, 0xf0cc9f2bc1a86, 0x3d83615c785ea61, 0xcad7a66d1bc18d5, 0x4f0fc67e4070180,
  0x985e16870ca31bc, 0x7b99bd764070180, 0xc1a86919c6bae6b, 0x60261785a148682, 0x91aeb9ad9f901c0, 0x6f24070282c1a86, 0xc1a4671a6792aeb, 0x6964abae41686e5,
  0x3d83615d7a1f661, 0xcad7a66d1bc18d5, 0x4f0fc67e4070180, 0x985e16870ca31bc, 0x7b99bd764070180, 0xc1a86919c6bae6b, 0x60261785a148682, 0x91aeb9ad9f901c0,
  0x6f24070282c1a86, 0xc1a4671a6792aeb, 0x6964abae41686e5, 0x539bcd8a827b96e, 0x7f8be985c2c9d6e, 0xa09c22647da8de3, 0xd959c9c572e078, 0x78cd566d1b7f8f6,
  0xa09c25e9bc3f2a3, 0xc9e6746cdb98521, 0x99dbc3f261c1a86, 0x99d9b36e61c1a86, 0xcad7a70180c1a86, 0xc1a86c319f98727, 0xc3261c9e67cadc0, 0xa9de7d328ccaf06,
  0x7b96e53b62a0b27, 0xa0a02d328cc9de7, 0x822ad7bb5dd7aa2, 0xa8b48d32a3c9de7, 0x69646046e5902ad, 0x901804024499625, 0xa1836602655e85b, 0x475800217a0e8d5,
  0xd759f5e8db4f0fc, 0x995a590180401ee, 0x4024636c5b67e62, 0x3d8760d8fa90180, 0x3551746cdb67da5, 0x46d1d3e93c3f100, 0x6010067d7a6f180, 0x985e1995a5901c0,
  0x40282a1a4616d9f, 0x995a5a9e4070180, 0xa1a4616d9f985e1, 0xa9c36901c060282, 0x3559f985e1995a5, 0x901c060282a1a46, 0x985e1995a5a9d7a, 0x901c0a1a468219f,
  0x985e1a8e65a9e67, 0x79deed8a8679a88, 0xd8fa36c5b01ee5, 0x15c3a16cd515476, 0x46cdb154f61d836, 0x46c973e8fc1d897, 0x7085b985e16f0fc, 0x3d8571e1bc70003,
  0xc1a869191b985e1, 0x9972799dbca09c2, 0x70b06a1a46985e1, 0x9972799f2bbae82, 0xa1a46c2b0c986e5, 0xc9e67caeeb9af06, 0x92b0ca32e5995a5, 0x70306a1a4671b0a,
  0x6972779f2bbae6b, 0xc328c985e1486e5, 0xc1a86919c6c2a4a, 0x9adee6f1c0d8a82, 0x78665c9e6779f2b, 0x1f5c0a0a86a3261, 0x985e13d93715dbc, 0xc1a86919ee46f5d,
  0x9972799dbca09c2, 0xc1a8691a61785c2, 0x9972799f2bbae82, 0xc1a8691b0ac32e5, 0xa32e5c9f2bbae6b, 0xa1a4671b0a92b0c, 0xc9e6779f2b9af06, 0x71a8c98521995a5,
  0x7b9bc70362a0a86, 0x257a094fc785e7, 0xa8dfe2f9592e09d, 0x3f11d7f96e5381a, 0x709bc475e346dbc, 0x48682709bc985e1, 0xa1a46c9e67985e1, 0x99dbc3f261a0b06,
  0x98665c1a8691b27, 0x99706a1a4699d1b, 0xb9706a1b27caeeb, 0xc9f0a92b2bbaf0c, 0x6964acaeeb9af0c, 0xc1a8691a8cb9665, 0x985e1c9e67badc0, 0xc1a86919c6c2b0c,
  0xc9e6779f2b9ae82, 0xa326178521995a5, 0x6f1c0d89c2a19c6, 0x839ee5b9e179dee, 0x6942b9182c70aa3, 0x16cfc87e4040225, 0x3561f0d984b9625, 0x4761f8940887d7a,
  0x276446111b4f0fc, 0x67da546d3c3f11d, 0x66d1b4f0fc4749d, 0x3f35d275004e0b8, 0x5653c5b94e2e11b, 0x4e09953b5d274be, 0x6111b6f0fc87e25, 0x895a56f26178644,
  0x68521a09c2b9665, 0x919c6c9d9f985e1, 0x7018048682c1a86, 0xc9f2bbaf0c6f240, 0xc321f986e599625, 0x92a4491a4abae6b, 0x799c692ae599646, 0x799c692ae599646,
  0x9868298ae599646, 0x98a65a1a4679a4a, 0xa19e679deed8a82, 0xa9f06a1a4699e62, 0xa9e67d2288a8e08, 0xcaeebc1a4682327, 0xd2288c2b0ca8ee5, 0xa9e67caeeb9af2d,
  0x91b48d330ca3327, 0xcaeeb9af2dc1a86, 0xc328cb9727a9e67, 0xa1a46d230a92b4c, 0xcaeeb9af2dab706, 0xc328cb9727a9e67, 0xd22888230a92b4c, 0xbae6bab706919c6,
  0xb95a5c9e6779f2b, 0xc2a4ad330ca32a3, 0x70b06a1a4671b48, 0x9af2dab500a0a62, 0xc9ea799de7caeeb, 0x69706a1a46799c6, 0xbae6bc328c486e5, 0x799c699de7a224a,
  0x401a1485c269646, 0x6f0fcd751d538fc, 0x485c26f11d7b91b, 0x709bc4f0fc785a1, 0xd751d70100785a1, 0x4f121709ee46cfc, 0x3fd7b46cfc3fd80, 0x3f11b3e8db3f0fc,
  0x5391bd751d2753c, 0x36c5b3f35d4e13c, 0x87d80400f65e99b, 0x87d805e99b36c5b, 0x1d97a36c5b3f007, 0x4f0fc4740806e1f, 0x4f35d4749d45d1b, 0x2f96e091bc2754e,
  0x15cb81e1592675e, 0x839eed7a0e7b96e, 0x785bc3f12170aa3, 0xa09c2c1a8616e61, 0x985a14872799cf6, 0x99dbc3f306a199b, 0xc1a8666e61785a1, 0x985a1c9e67a09c2,
  0xc332799f2bc1a86, 0x7b96e0930ccaf06, 0x839eed7a61a0b27, 0xc3282989c2c1b27, 0xa8f06d1f27a9f2b, 0x9af0cab661905a1, 0x702e5c1a46a22eb, 0x71b2799e4acaeeb,
  0xc3261906e5c1a46, 0xc9dee91a4abae6b, 0xc1b27564be98682, 0xa8f2bc31eed79fe, 0xc32add1f27a9e82, 0xa9e67d2288a8e08, 0xa2208d330ca3327, 0xa9de7caeadc1b48,
  0x7fa82a228ca8f27, 0x3f1217082808ea3, 0xa197a985e136dbc, 0x99e1f37e8270b06, 0xa1a6168521b1327, 0x786676f0fc60306, 0x70b06a199b36e61, 0x6872799d7a60282,
  0xb1306a1a1f37e61, 0x37f2799f2b5e980, 0xc332bb1306c321f, 0x3f11d98706c9c08, 0x15d7a66d1b36c5b, 0x4f0fc87d80c18f6, 0xcad7a66d1b36dbc, 0x87cdf60261686c4,
  0xa1b0c5e8db6f11d, 0x87e61906c491306, 0x8970691b2799f2b, 0xbaf0cb1244612e5, 0x9121f61229b2a4a, 0x3f11d98706c9dc5, 0x986416870666dbc, 0xcaf0cc1a86cae40,
  0xbae6bc3327a9e67, 0x82327a9e8cc1b2b, 0xa3327a9e67a22a3, 0x79e6bc19c6a2208, 0x98641686a3a9e67, 0xa0b06a1a4671a88, 0x92a6190667bae40, 0xc9d6ed8a827ba46,
  0x68572e078264be, 0x4749d1f4be5b94e, 0x5b8572e0996f35d, 0x53b5e7f9592fa61, 0x1f68270aa378dee, 0x6f32779deed751d, 0x99e61a8a8270857, 0x79f06a1a6191b27,
  0xc9ea2a0a46c9e67, 0xa09c26f2407b802, 0xc9f0799de7986a2, 0xc9de7d3306a1a46, 0xd32ada8a82809a5, 0xa8aa3c9f07d2208, 0xd22089af4cab640, 0xa1b48cb6ada8e65,
  0x3d9bc901eea332d, 0x66cdb9868270a25, 0x9197a9018091a67, 0xa09c279dee87e25, 0x70a6779dee6f362, 0x2754e91a6798682, 0xa8d59839ee2e35d, 0x26521a8dfe2f9c2,
  0x985e14e0786f0fc, 0xc1a0e7b85736f5d, 0xa8f273d97aa09c2, 0x66cdb87cdf68521, 0x785a15e9bc3f180, 0xa199b36e1f37e61, 0x5e980a09c2b1306, 0xa1a1f985a1c9e67,
  0x3aa799d80b1306, 0x905e168682709ee, 0x91b2799dc060261, 0x87e619068289706, 0x89706c9e67caf0c, 0xbaf0cb1244612e5, 0xa8d8489629b2a4a, 0xd1f27a9e6798682,
  0xc1a08caf0cab706, 0xc9de7a22a3caf0c, 0x3d4550d83ba0a8c, 0x15dbc3f07666d1b, 0x7083666c5b0ede1, 0x3f1bc7019b46cf5, 0x601005e8fa66cdb, 0x400fa66cdb67cdf,
  0x7011b4753c3f11b, 0x3f120088f616cfc, 0x48100030f616d9c, 0x7019b46d3c3f1c0, 0x66d3c3f35d4749d, 0x6f49d701e17b94e, 0x505c27b94e4e35d, 0x6f1c06852109e40,
  0x275e14f1c068521, 0x2e1ee5b94ed751d, 0x56499d749d2f938, 0x1e0992f9ee5b94e, 0x7b94e45f5d47538, 0x8de147521709bc, 0xd89e16f0fc6f51d, 0xc9dfe2fa827b96e,
  0x4f11b3f0082e099, 0x53b5d4749d785bc, 0x538b86f3627b96e, 0xd749d2f9e17096e, 0xd8a0e7b96e56499, 0x8396e538b8d74be, 0x4775e564be709e3, 0x685bc671c26f1ee,
  0xd89c2b9640985e1, 0xa0a61685ee5b94e, 0x99d6ed749d2fa40, 0x564be918b8b9727, 0xc9e67a09c278dfe, 0x98240c1a46985a1, 0xbaee599706a1a46, 0xc1a86c9e67c2b2b,
  0xa1a6779e6bc328c, 0x2e35d2754e809e7, 0x4f1212f9c2565ee, 0x7396e53b5d4749d, 0x2f921709382e1ee, 0x539592675d4749d, 0x4e0994f0be7b96e, 0x685bc6711d6f5c2,
  0x685c2901c0985e1, 0x7b94ed8a40985e1, 0x685bc6732747682, 0xa1a46901c0985e1, 0x68762a09c299706, 0xc9e677ba40985e1, 0x9868299706a1a46, 0x1d85799e6bc328c,
  0x1cdb6f0fc458f6, 0x3d8760d85736c5b, 0x25c573e91b36c5b, 0x16cfc354f61d836, 0x3f0f615c783e8db, 0x69bc9019b46cdb, 0x6851b6f0fc4754e, 0x7099b6f11d985e1,
  0x6f24070261785a1, 0x68521a09c2c1a86, 0xc1a86c9e67985e1, 0xcaf0c6f0fc98682, 0x46e61c1a86c9e67, 0x70306c9f2bc319b, 0x785a1b972bc3240, 0x7030c66f2740282,
  0x686e59972bbae40, 0xa0b06a1a46985e1, 0xb9665c9e67bae40, 0xc1a86919c6c2b0c, 0x6972779f2bbae6b, 0xa326178521b9665, 0xa1a4671b0a92b0c, 0x6f2407028270b06,
  0x839ee9866599e6b, 0x66dbc6852170aa3, 0x40261785a1485c2, 0x6f0fc1724070180, 0x60261785a1a09c2, 0x1d99b46cdb37dc0, 0xa0b06a1a46c9e67, 0x25c575ea40985e1,
  0x99706a1a46c9e67, 0xb06a1b27a0ae5, 0x9187615e40985ee, 0x25e82b9665c1a86, 0xc9ea799f0acaeeb, 0xab478b970691b47, 0x8230a92b2bbaf0c, 0xbaf0ca3057b9706,
  0x9ae8c45aa3c2b2b, 0xc9ea799f48a232b, 0x79e88a32ad6f347, 0x602617b9e171a67, 0xc1a86919165ea40, 0xbadbc3f282b9665, 0xc1a46c9e67c2b2b, 0x66d7b985e1686e5,
  0xb2a4acaeeb9af0c, 0x60282b970691b0a, 0xbae6bc328c90220, 0x8964699e29b2a4a, 0x184
] (by decide +kernel)⟩

private def leaf_198 : PLift (ValidRefute st_196R) :=
  ⟨refute_of_checkOps st_196R [
  0x3f0f60d91715c7d, 0x1d83615cdb16dbc, 0x3f35e2f96e090f6, 0x16f5e839ee5b959, 0x70aa3839ee538db, 0x15c7d685213d876, 0x985e13d8366f0fc, 0x48727a09c236c5b,
  0x16e61785bc3f1a1, 0x3d876a09c266cdb, 0x4005766da148727, 0x785a10d9bc3f180, 0x708d566cdb16e61, 0x1d8360e98040282, 0x15d9b36c5b68727, 0x5e83a90180400d5,
  0xe8d536c5b37c36, 0x7b82c5e8d50d97a, 0x985a148682919c6, 0x36cfc37e4070180, 0xc1a86919c6c9d1b, 0x4026168521895a5, 0x3f21f37e4070180, 0x5e99b46cdb16d3c,
  0x6970691b27caf0c, 0x601004858499625, 0x4f0fc4759f37e40, 0xc30f63e8db16dbc, 0x685216964671a6b, 0x98a867b8fc47500, 0xc1a86c9ea799e82, 0xa8e08c9ea7caf0c,
  0xa3327a9e67d2288, 0xc1a86d22888234c, 0xc9ea799f2b9af2d, 0xd2288d330ca32a3, 0x99de79af2dab706, 0xa234cc328cc9ea7, 0xcb68298b06a1b48, 0xc3306c9e67cae6b,
  0x1d8db16ea33f1fe, 0x4747d08c3615cf6, 0x203615cdb6f0fc, 0xe91b36c5b3f11d, 0x3f0d53d8760d857, 0x474360e91b36d3c, 0x1f45516c3b4f0fc, 0x70a61785bc4dc76,
  0x71a61785bc71812, 0x99667a09c2a1a46, 0x485bc3f1c698521, 0xc1a8699cf63f05b, 0x78686c9e676f282, 0xc9f2ba09c2c1b0c, 0x69706c9c11caf0c, 0x4032bc319b6f19c,
  0xd8571d8db16d80, 0x67240402256942b, 0x60100895a566c5b, 0x601848943616e40, 0xe8df354db87cdf, 0x36d9c006c487d7a, 0x37d80354550d97a, 0x36e1f3d8765ea1f,
  0x7bb5d1f6404dd9b, 0x4dd211d83670857, 0x6f19c3f11d35455, 0x90180402413d97a, 0x612256959b3f21f, 0xd97a0e8db67180, 0xea1f37d80380d5, 0x8a57a87ec43557a,
  0x7866571706c9d84, 0xd8a82c1a8671a61, 0x78727a9e6779dee, 0xcaf62a0b06a1b0c, 0x822a779e8cc9ea7, 0xc9ea3a9e0ed8a82, 0xc31bcb9665c1a46, 0xc1a86c2a4acaeeb,
  0xc2a4acaeeb9aee5, 0xc328cb9665c9ea7, 0xa1a46caeeb9af4c, 0xbaf4ca32e599706, 0x71b27a9e6779f0a, 0xcae6bc32adc1a86, 0x70b06a19c6a9e67, 0xa9de79af4ca31e1,
  0x6f208ab521a09c6, 0x53a82a21e1a8de3, 0x2e0db3f35d2747d, 0xa8d59839ee0d857, 0x4e099a8dfe2f9c2, 0x70aa3839ee53b5d, 0x3f11715da14847d, 0x16e61784f60d9bc,
  0x68521c9e82708db, 0x36c5b985e16f0fc, 0xd83aa09c2c199b, 0x15d9b687273d876, 0x354db16c36400d5, 0xe8d515c760d83a, 0x785a1709ee03836, 0x66cdb16dc0400e0,
  0x36c5b400e0685c2, 0xc3327a9e820d83a, 0x99de7a22a3bae08, 0xbae8270b06c3327, 0x2ebc1b0c98727
] (by decide +kernel)⟩

private def leaf_199 : PLift (ValidRefute st_191R) :=
  ⟨refute_of_checkOps st_191R [
  0xd93745c571f07d, 0x36c5b6f0fcd74f6, 0xa1c2985e1838f6, 0x3f07c68521a09c2, 0x7872715cdb16dbc, 0x70b06a18f60da61, 0x4872799f2b66e82, 0xa1b0c60100985a1,
  0x36c5b6f0fc1f306, 0x985a1c9e67cad9b, 0xe99b36c5b60100, 0xe99bc1b0c3d836, 0xc328c5eb2b35436, 0x68403c1b27bae6b, 0x1d85766c5b40261, 0xd76a74dd1790286,
  0x986417860e7b9bc, 0xbae8270aa3c1a86, 0x905a1c9ea799e88, 0x99de7a2208a3261, 0xa3240c19c6c9ea7, 0x919c699de7bae6b, 0x98641a0aa3c1a86, 0x919c699e8892aeb,
  0x1f58040261685c5, 0x45c575e99b36c5b, 0x36dbc37e4060036, 0x98641354365e83a, 0x905a1baf067197a, 0x402e5895a5b2a4a, 0xb96258a6ca90180, 0x87d9f602c491184,
  0x696e98a70ab299b, 0x9018091184b9625, 0xd89ee6964abad9f, 0x15c7d5385b3f35d
] (by decide +kernel)⟩

private def leaf_200 : PLift (ValidRefute st_186R) :=
  ⟨refute_of_checkOps st_186R [0x1382649d] (by decide +kernel)⟩

private def leaf_201 : PLift (ValidRefute st_181R) :=
  ⟨refute_of_checkOps st_181R [
  0xc1a86985e16f11d, 0x98521c9e67a09c2, 0x99f2b6f13cc1a86, 0x5bb5d4749d98727, 0x4872b2e1bcc1b0c, 0x4749d4f306c3261, 0x708b86f1ee5bb5d, 0xc9e672fa6148682,
  0xcaf0c4f261c1a86, 0x5bb5d4749dc1b27, 0x2e32bbae6bc31ee, 0x264bea09c2c1a8c, 0x566822e1e1c9d59, 0x5b8082e0992fb27, 0x4e0994f11d274be, 0xa09ee5393cd751d,
  0xc32619072799dbc, 0x92a41bae6bc19c6, 0x715c6
] (by decide +kernel)⟩

private def leaf_202 : PLift (ValidRefute st_179R) :=
  ⟨refute_of_checkOps st_179R [
  0x6f0fcd751d1f54e, 0x70aa3985e1839ee, 0x6f0fc68521c9e82, 0xa09c2c1a86985e1, 0x985a14872799f2b, 0x6f0fc40306a1b0c, 0x66e61c9ea799f2b, 0xd330ca332bc1b0c,
  0x7b802c1b27a9e6b, 0x99e8270a86985e1, 0xa1a08c3261c9ea7, 0xa8f27a9f2b9af06, 0xcb686d2288d328c, 0xa0a88a3327a9de7, 0x47500685e77bb62, 0x3d85716cfc
] (by decide +kernel)⟩

private theorem cert_1_3 : ValidRefute (initBoxes 1 3) :=
  (refute_applyPre init_1_3 pre_175 (refute_splitX st_175 13 (by omega) leaf_177.down (refute_applyPre st_176R pre_178 (refute_splitX st_178 8 (by omega) (refute_applyPre st_179L pre_180 (refute_splitY st_180 7 (by omega) (refute_applyPre st_181L pre_182 (refute_splitY st_182 25 (by omega) leaf_184.down (refute_applyPre st_183R pre_185 (refute_splitX st_185 3 (by omega) (refute_applyPre st_186L pre_187 (refute_splitY st_187 14 (by omega) leaf_189.down (refute_applyPre st_188R pre_190 (refute_splitX st_190 2 (by omega) (refute_applyPre st_191L pre_192 (refute_splitY st_192 14 (by omega) leaf_194.down (refute_applyPre st_193R pre_195 (refute_splitX st_195 2 (by omega) leaf_197.down leaf_198.down)))) leaf_199.down)))) leaf_200.down)))) leaf_201.down)) leaf_202.down))))

private def init_1_4 : Vec32 Box := initBoxes 1 4

private def pre_203 : List Nat := [0xe94288a9bdda]
private def st_203 : Vec32 Box := applyPre init_1_4 pre_203

private def st_204L : Vec32 Box := splitXL st_203 14
private def st_204R : Vec32 Box := splitXR st_203 14

private def leaf_205 : PLift (ValidRefute st_204L) :=
  ⟨refute_of_checkOps st_204L [
  0x4f9a17094278e0e, 0x809c2509e37751d, 0xa8e0e5bb63a8da1, 0x809427751dd793e, 0x70a0e5bb63a8de3, 0x4775e4f89e686a3, 0x6f0fca0a02509dd, 0x5b91d48763a8de3,
  0x78dbc3f20270a0e, 0x4f89e68521d8ea3, 0x7751d70a0e5bb5e, 0xa0a6270aa36f0fc, 0xa207c4f89e68521, 0x6f0fc7751d602a7, 0x989c25091715c78, 0x6f0fc1f1a148682,
  0x401a1a9c9766cdb, 0x1e19b36cfc47580, 0x3f07c4028845c57, 0x601006859b36dbc, 0x4f89e686827080a, 0x45c571e1bc3f11d, 0x47580401a1486a7, 0x66cdb16dbc3f07c,
  0x401e1686880d857, 0x16cfc37e4070180, 0x3543615d7a0e8db, 0x601e168682989c2, 0x91a675e8db37e40, 0x67e406028298a65, 0x685c25b9a591a67, 0x171dd6f51d4f89e,
  0x45c9715c783f07c, 0x27a40401a1989c2, 0x36dbc3f07c1711d, 0x918760d8571e19b, 0x36c5b3f100685a5, 0x3615c3a
] (by decide +kernel)⟩

private def pre_206 : List Nat := [0xc526f]
private def st_206 : Vec32 Box := applyPre st_204R pre_206

private def st_207L : Vec32 Box := splitXL st_206 9
private def st_207R : Vec32 Box := splitXR st_206 9

private def pre_208 : List Nat := [0x2286a]
private def st_208 : Vec32 Box := applyPre st_207L pre_208

private def st_209L : Vec32 Box := splitYL st_208 8
private def st_209R : Vec32 Box := splitYR st_208 8

private def pre_210 : List Nat := [0x320e9]
private def st_210 : Vec32 Box := applyPre st_209L pre_210

private def st_211L : Vec32 Box := splitYL st_210 25
private def st_211R : Vec32 Box := splitYR st_210 25

private def leaf_212 : PLift (ValidRefute st_211L) :=
  ⟨refute_of_checkOps st_211L [
  0x839ddd793e2796e, 0x475c250b48a8de3, 0xa8de3c9e82809dd, 0x7751d485c250b48, 0x2688c9ea76f282, 0x1f15d4753e485c2, 0xd789e45c971e13c, 0x5b8971e07c5751d,
  0x4fa82a8e838389e, 0x98a0278f27d21dd, 0xa8f06c9f0ccb682, 0xbaf4cc320e5bb63, 0xc9e67cb6add2288, 0xd234cc328c4faa3, 0xbae6bcb6ad77706, 0xa234cc328298b2b,
  0xbaf0ccb706c9f48
] (by decide +kernel)⟩

private def st_213L : Vec32 Box := splitXL st_211R 3
private def st_213R : Vec32 Box := splitXR st_211R 3

private def pre_214 : List Nat := [0x65]
private def st_214 : Vec32 Box := applyPre st_213L pre_214

private def st_215L : Vec32 Box := splitXL st_214 3
private def st_215R : Vec32 Box := splitXR st_214 3

private def pre_216 : List Nat := [0x65]
private def st_216 : Vec32 Box := applyPre st_215L pre_216

private def st_217L : Vec32 Box := splitYL st_216 22
private def st_217R : Vec32 Box := splitYR st_216 22

private def leaf_218 : PLift (ValidRefute st_217L) :=
  ⟨refute_of_checkOps st_217L [
  0x8380f79c13b2aeb, 0x5754279d42a0de3, 0xa0de38391dd793e, 0x99e827094299de7, 0xd793ea09c27755d, 0xa0de3476678396e, 0xa09c250a6779dbc, 0x9addd5770699e61,
  0xd793ea09c2a19c6, 0x4868671a6779e0e, 0x485c278e07475e1, 0x99c2dd22a3a0e07, 0x9282ac1a469ac2c, 0x79c2892ae591a29, 0x4753ea09c250a46, 0xa09c26f0fc7755d,
  0x919c6839bcd7a61, 0x81de7985a148686, 0x99d3c3f100a0da5, 0x919c699d1da09c2, 0x6f13c3f1e168521, 0x4750068521709a5, 0x8a6ca80a46bacfc, 0x9c9e028fc47423,
  0x6f07c985a1485c6, 0x1f2616870691878, 0x601a10090069706, 0x15c7866cdb3f240, 0x901c060100b95a5, 0x90180985a1b9665, 0x9962569706919c6, 0x92aeb9adc0402e5,
  0x612e5895a571aca, 0x46d80401a1486c4, 0x6012161229c2aca, 0x36dbc4f0fc1f21f, 0x985a1b1184bad9b, 0x67cdf901c060100, 0x36cfc1f1bd4761f, 0xb2a4a25c575e91b,
  0x996256970691a29, 0x4026168644612e5, 0x1f19f37e4070180, 0x3e99b46cdb4f0fc, 0xbae6b3d91715c78, 0x685416964671a4a, 0x90180684fc47500, 0x694f666cdb3f05c,
  0x16e4070180402e5, 0x985a1b966566cdb, 0x7197a87cdf90180, 0xb9665895a5c1a46, 0x37dc060100b1184, 0x8a6ca92aeb9ae1f, 0xb9665895a5919c6, 0x401a1486c491184,
  0x87d9f37e4070180, 0x5e8fa66d1b36c5b, 0x895a591a29b2a4a, 0x37d80401a148584, 0x3d8fa36c5b3f05c, 0x509e70a1bd505c7, 0x83b5e5751d485c2, 0x7753c47408d22a3,
  0xa06616f13c47602, 0x83b5e4fb06a195d, 0x50aa3a0de3475e7, 0x485c299dc7d21bc, 0xc9e67cb51da0661, 0xcaf4c6f13cc1a86, 0x4fa07d332d57681, 0xa8e8378ead83b5e,
  0x6f1c278dc78211d, 0xd8d6e80b6377a02, 0x476027793e2796e, 0x4860270878775bd, 0x99dc73f281985a1, 0x5ba6168521d8e46, 0x1e1bd4753e279a5, 0x71c973f07ca0661,
  0x685171e19b91a67, 0x9193c3f24040261, 0x4f96e46d1d401a5, 0x78e02839ddd79de, 0x4f9e7a09425bb63, 0x809dd4f942809dd, 0xa09425bb6378e82, 0x91a4a809dd4f9e7,
  0xb966592a44b9625, 0xbae6bb9625c1a46, 0x896468a665b2a4a, 0xb12449962592ae5, 0x8a6c49122591a29, 0xc1a8699e6bb1225, 0xc1a8699e0779e6b, 0xd8e8699e0779e6b,
  0xd8e0779dee5b942, 0xa9e0779d6e57542, 0xd22888216ed8ea3, 0x4f9424f9e75bb63, 0xd234cc9ea7a09dd, 0xa1c604b27a9e88, 0x3f1dd4752170942, 0x4f9a1485c25080e,
  0x685bc4f0fc5751d, 0x4f0fc4753e40261, 0x401a1485c66f19c, 0xa8dc698a023f11d, 0xc9ea7cb521d2288, 0x9f4ccb748d307c, 0x68521a8dc6c9f48, 0x985a1d20786f07c,
  0x1e306918971f180, 0x1f11d9866250828, 0x919c625c786f0fc, 0x1e07c985a148706, 0x895a5c1a46cad17, 0x1f24060100686e5, 0x92b2bbaf4c6f0fc, 0x686e599625696ca,
  0x66cdb7018040261, 0xc1a86919c68a74c, 0x985a148584895a5, 0x46e1f901c060100, 0xc1a8691b27a9eeb, 0x78521612e599625, 0x36dbc3f07c87d80, 0xb2a4acaeebd319b,
  0xa1a46c9ea7d230a, 0xb12e59962569706, 0x40261785a1989c2, 0x36cfc37e4070180, 0xcb6ad45d7a66d1b, 0xc2acacaeebd328c, 0x919c6c9f48a2229, 0x612e599625c1a86,
  0x402617852198a44, 0x66dbc3f19f90180, 0x719e792aeba332d, 0x79da1709a5919e6, 0x6f07c4768280942, 0xd8ea3c9ea725c78, 0x25c781f26168521, 0x91b48a234c8396e,
  0xa8f2779f2d1f306, 0x4768250b48d313e, 0x4753e5080ec9f2d, 0x45c971e13c1f15d, 0x4f07c5751dd78be, 0x7755dd793e2fa0e, 0x27942a8e0e5b899, 0x5b8785751dd793e,
  0x1f35e27b638220e, 0x4753e5b9171e13c, 0xc9ea79868298a02, 0x5bb63a8f06919c6, 0x69748a232bd320e, 0xa332dab5a1486e5, 0x902a3c9de792b4c, 0x79f48a207c4f89e,
  0x4768250a65696a7, 0xc9f48cb6ad45c78, 0xd328c6f11d70286, 0xa9e86822ad986a7, 0x485c28220ed8ea3, 0x4f15d4753e78541, 0x5751dd793e50602, 0x5775e4fa0e5b93c,
  0xd79e178e0e5b9bd, 0xd2288a8e0278e0e, 0xcb748d3327a9f2d, 0x3f11da8f2708f4c, 0x78e0e03cdb3f022, 0x8396e5760250b63, 0xa49e02aa3d7b63, 0x475217094278e08,
  0x47408d79bc3f15d, 0xd793e5747d4f0fc, 0x5747d4f0fc4747d, 0x4747d5bb5e4f85b, 0x1f49715d3c3f09e, 0x25c571d87816c9d, 0x1d87816c7d3d937, 0x70a4671a61785bc,
  0xa216ed8ea398665, 0x1e1dd7793e27a67, 0x6f07c6852171827, 0x985a145c9715c78, 0x15c786f13c3f07c, 0x985a1c1a4645c97, 0x6f13c3f07c60100, 0xc1a4615c7866cdb,
  0x16dbd60100985a1, 0x68521c1a4615d9b, 0x1f24066c5b60100, 0x15e61684db6f0fc, 0x36cf690180c1a46, 0x99c0892ae59019b, 0xb962569706919c6, 0x701804026168541,
  0x36dbc3f1bd37e40, 0x919c692aeb5e99b, 0x87d8068584895a5, 0x785bd5052171a67, 0x506e570a4671a61, 0x70a4671a4a985e1, 0x709c6985e1995bd, 0x839ddd79de4f96e,
  0x8216ed8ea378e02, 0x83b5e4fb6378e02, 0x4f07c4752178ddd, 0x4f1dd6f51d45c78, 0x80b6378ddd6f602, 0xc9ea783a61a0a62, 0xa228ca0aa378e86, 0xd21dd4faa3c9f48,
  0xa8e0e5bb6378e02, 0x809dd6f7484f89e, 0x8396ed8ea378d21, 0x99e8298942d2288, 0x4f89ea8dc6c9ea7, 0xd2288d31dd6f51d, 0x6f07c68521a0a02, 0x78f27a9e67cb478,
  0x25c7c60261686a3, 0xa0b06919c6d2288, 0xa9e67cb6ad45c78, 0x8228c6f26148727, 0x48706919c6d2288, 0xc9e67cb6ad985a1, 0xb962569706919c6, 0x90180985a1486a3,
  0x91a88b2a4abae8c, 0x686e59962569706, 0xbadbc901c060261, 0x919c699e29b2a4a, 0x99d8068584895a5, 0xc9ea7cae6bc1a86, 0xcac28d332dd234c, 0xcb5dd70942c9f48,
  0xc9ea799eadd328c, 0xcb706a1a46d2288, 0xa3327a9e67cae6b, 0xcb6ad91b48a234c, 0xd234ca3327a9e67, 0x99f2b9aeadc1a46, 0x9af06a1a4671b4c, 0x919c6d228cc9ea7,
  0x475217094279ead, 0x401a1485c6030fc, 0x685210345b3f11d, 0x16cfc1f11d70100, 0x4012115c7866d1b, 0x16c9715c5b6f07c, 0x1f0f61d91715c78, 0x66d1b16dbc4f0fc,
  0x484f61d91725c57, 0x1f1dd475c0401a1, 0x1e19b46dbc4f0fc, 0x785a1485c250917, 0x6f13c775bd475c0, 0x509e7775e1a0942, 0x3f11d401a1485c2, 0x68521709c60245b,
  0x4f0fc5751d4f900, 0x5751d1f75e4f85b, 0x4f89e5b85b4f0fc, 0x4f0fc5751d1f75e, 0x2796e1d89715c5b, 0x718571e05b2747d, 0x3f1dd401a1485c2, 0x785a1486027099b,
  0x821a180aa366d00, 0x8220e5bb63a8e88, 0x6853e7094278de7, 0x485c6928fc4011d, 0x71ae5994fc47640, 0x486e5896a7a1a46, 0x8972bbae6bc2a4a, 0xb2a4ad328cb9665,
  0xab706a1a4671b0a, 0xc9ea779e29caeeb, 0xa2208b2b4c48625, 0x8a72d70942b1348, 0xa311da8f2799de7, 0x70942c1a46d234c, 0xb962579e6bab4fc, 0x71a08b2a4a47521,
  0xa8e256f0fc70942, 0x3f240b111d68521, 0xc2acab966569629, 0xcaeeb9af06a1a46, 0x92b4ca32e589727, 0x8a6adb128671aca, 0x486256966781de7, 0x50a83919c6821a1,
  0x6966779dbc901c2, 0x475a1486e599625, 0xc1a86919c6c2aca, 0x90180401c250ac4, 0x8a6eb9adbc4f0fc, 0x486e59962569607, 0x929dd5751d785a1, 0xa0de361286919c6,
  0x901c06010070942, 0x81de76f13c3f13e, 0x785a1485c2509a5, 0x509e346d5d4759f, 0x4753e401a1485c2, 0xcb602c9f48cacfc, 0xd2288ab6a3d328c, 0xd328ccb727a9e67,
  0x9aeadc1a86c9f48, 0xd234ca3327a9f2b, 0xa9e6779f2dab686, 0xab602c1b48a2208, 0x79e08a32a3c9f2b, 0xd8de380a0e5bb63, 0x15d5096ed793e
] (by decide +kernel)⟩

private def leaf_219 : PLift (ValidRefute st_217R) :=
  ⟨refute_of_checkOps st_217R [
  0x8380f79c13d332b, 0x5754279d42a0de3, 0x3f20e4775e4f8be, 0x50a6779e8378c99, 0x709dd57667a09c2, 0x99e0e5bb5e4fa82, 0x79dbc3f28378d1d, 0x99e61a09c250a67,
  0x4fa82709dd5747d, 0x6852199e0e5bb5e, 0xa0de37191d1f661, 0x99de771dbc3f09e, 0x985a14868270942, 0x485c271a671e19b, 0x3f15d4747d401a1, 0x4f0fc4747d4f93c,
  0x1d85716c7d15c5b, 0xb748a8e8381d37, 0xa09e02a460b267, 0x1f53ea09c2509e7, 0x1e1bc3f1dd5751d, 0x839bcd7a61a09c2, 0xd22a3a0f0698706, 0x3f11d485c2036ad,
  0x985a1486a3719c7, 0x66cdb4f0fc47580, 0x90180401a1c1ae6, 0x66cdb16cfc5747d, 0x696ca92b2b9ad7a, 0x5eb5e4fa4060225, 0xb9a46d320e5b857, 0x1f61f902e5895a5,
  0x696ca92aad1d91d, 0x27aa3a0ec4b9625, 0x8a6ca25c574f0fc, 0x91184895c7822e9, 0x36c5b2747d602c4, 0x895a58a64a1d878, 0x985a14868391184, 0x99cf615d7a67cdf,
  0x36cfc37d8069646, 0x5bb63ca2080ba02, 0x4f8091e1dd4f89e, 0x25c781f11d0211d, 0x475171e13c1f117, 0x5775e4f93c7755d, 0x78e0ed7a82809dd, 0xc1f0ca0b28a22a3,
  0x7751d4f95d4f11d, 0x5096ed8de3a0a02, 0x809427775e79e82, 0x839ddd8de399e82, 0x99de7a0a0250a86, 0x822ada0a86775e3, 0x4f942a8e8378f48, 0xa332d6f0fcd211d,
  0xd330cc9dc79af0c, 0x91b2b9af2dab661, 0xab7488234cc328c, 0xc32a3a0de3c9dc7, 0x4854299dc78234c, 0x71b2b9af2d985a1, 0x4764068521a0e46, 0x99dc7a31bc670fc,
  0x4f96e401a169646, 0x7094278e0e7775e, 0x709427751d79e82, 0xd793e5751d78682, 0xa094278ddd4760e, 0xa1a679ad4279d3c, 0x7b96e50b6381de7, 0xa9e0779d3e5095d,
  0x8234c5bb63a8f27, 0x4f9e75bb63d2288, 0xd22a7a09dd4f942, 0xcb748d3327a9e88, 0xab43391b270b34c, 0xd22889af0ca332d, 0xc328ccb6adc9ea7, 0xd2288cae8b9af4c,
  0xcb6ad71aa781de7, 0xd22089af4cc328c, 0xa8e8378dc681de7, 0x8228bab52170942, 0x50a8378dc681de7, 0x6f1dd47661485c2, 0xc921709e3719e7, 0xa9e88bae6bc328c,
  0xa9f48a2e6bc3327, 0xd2288a32ad71b27, 0x8228cab727a9de7, 0x50aa3a0de379f48, 0x485c2509e7d21c2, 0xa0de3820fcab51d, 0x70942c9de7d22a3, 0x821dd47521a32ad,
  0xa0de33f1c2509e7, 0x476616852170942, 0x919c6c1de77755d, 0x4f8be6852170942, 0x6f13c3f07c5751d, 0x6852170942caeeb, 0x36dbc3f07c2fa61, 0x919c6c30972659b,
  0x1f240985a148706, 0x71b2bbae6b1e19b, 0x90121b9625c1a46, 0xcaeeb9af0c25c7c, 0x69706919c6b2a4a, 0x1e07c68521b9625, 0x92b2bbae6bc3117, 0x69706919c68a6ca,
  0x401a1486e599625, 0xc31bc4f0fc90180, 0x71a29b2a4abae6b, 0x685216122569646, 0x36cfc474df60100, 0x66eb9ac31c1c2d, 0x83b63a8e88822ad, 0xd332da8ea7a2208,
  0x36cfc089c604b27, 0x1f2616852171827, 0x985a1918971e1bc, 0x8964645c571e07c, 0x36e61685bc3f07c, 0x69640601009199b, 0x91a4a0598040225, 0x901c0401a1995a5,
  0x68541485a5a19c6, 0x99d9b46dc040261, 0x901414868691b27, 0xa319b6f13c3f07c, 0x9968691b2799f4c, 0x46dbc3f1bd40261, 0x485c699e8ccb517, 0x895a591aca92aeb,
  0x696406010068665, 0x6859b16dc040225, 0x6964671a4060261, 0x486867010099625, 0x87f2746c5b601a1, 0x48584d31bc3f07c, 0xa1b2d15d9b36e61, 0x1f21f37e4060100,
  0x8972799e8c5e8fc, 0x46cdb16e1f37d84, 0x3f07c91b4c45c57, 0x16e6168625cb5bc, 0xa1a46a305746cdb, 0xd97a4f1c060306, 0x8972799eeb3d876, 0x66cdb16e1f37e65,
  0xa1a46b2a4aa3057, 0x5ea40602c461306, 0x697278a4f61d836, 0x66cdb16e1f37e25, 0x402c46134ca3057, 0x1d8365e83a90180, 0x67cdf8972799f2d, 0x91b0ca30db16e1f,
  0x70180b124461286, 0xbacf60d8fa0ea40, 0x6854199625696e9, 0x66d1b16d9f37e61, 0x91286919c6928d5, 0x4f0fc1f24070100, 0x996673d8763e9bc, 0x45d1b6f66150521,
  0x4f80978541485c6, 0xd79e16f1bd5751d, 0x78521709e380a0e, 0x4f0fc809c271a61, 0x476617852178dbc, 0x775bd6f1c27191b, 0x71a6178521809c2, 0x8396ed8d4148602,
  0x71a61785416f53e, 0x78541485bd809c2, 0xd8dbd4760271a61, 0x5b93c985e150521, 0x485bd5751d709c6, 0x6f5c64f13e98541, 0x45c784f07c47521, 0x4f0fc1f1dd6f51d,
  0x476616860245dbc, 0x6f13c3f07c775bd, 0x6860278e4671917, 0x4f0fc775bd47661, 0xa09e389646719bc, 0x775bd90180985a1, 0x919e671b27c1e67, 0x985a148682895a5,
  0xc9f07d324060100, 0xc328ccb59b36cfc, 0xb2a4a90180402eb, 0x895a5c9f0799de7, 0x92b2bbaf0cb9665, 0x996256968691aca, 0x7018040282612e5, 0x8a6ca92aeba3240,
  0x612256964671a67, 0x99cdb37d80401a1, 0xa3327a9f06a1a46, 0xc9ea799f2dab74c, 0x9af06a1a46c328c, 0xd328cc9ea799eeb, 0xc328cc9f2dab646, 0xc1a46929e7bae6b,
  0x3aa378e0e03c2b, 0x4753e509e3822ad, 0x509e383b5e3f15d, 0xd793e709dd575c2, 0x6f0fc78d1d8396e, 0x71a616852170942, 0x7755d4764068521, 0x485c2695bc4f0fc,
  0xab4fc4753e401a1, 0x70942a8de379e08, 0x5751d4f921a0a02, 0x70942a8f2779dbc, 0x80b485775e4f9e1, 0xd32a3cb6ad83b5e, 0x70942a8de382348, 0x775c2509e3d21dd,
  0xd22a3a0de3822ad, 0xcb6ad70942c9e67, 0x5751d6852171b0c, 0x6852170a08baddd, 0x6f13c3f13e901e1, 0x401a1709e36964a, 0x995a591a4a3f11d, 0x79f2b9af06a1900,
  0xd330ca3327a9e67, 0xa9de79aeadc1a46, 0xa1a4671a08995a5, 0xc9e6779e6b40306, 0x919c6a31e3995a5, 0x70120401c250a86, 0x3f11d785a581de7, 0x48100509e346d9c,
  0xc311d5091b4f0fc, 0xd330cc1ea7cae8b, 0xcae6bc332dd232b, 0x79e88a3327a1a8c, 0xab748a8f27a9e07, 0xa2208d330ca332d, 0xa0de3c9ea781de7, 0x50b27c1de7d22a3,
  0x821dd5770cab5c2, 0xd8e8378f5e4f9c2, 0xc1e0779d6e7751d, 0x9af0c6f1c250b27, 0x4753e98521709e3, 0xc9e6b485c2719dd, 0xc9ea7cae8cc1a86, 0xa9f48a234ca3286,
  0xd330ca332dab727, 0xc9ea799de7d2288, 0x8226bd330ccb6ad, 0xc328cc1a8671b48, 0xc9ea799e0779f2b, 0xd32a3a0de3a19c6, 0x71a6781de7d2208, 0xab52170942a8de3,
  0x70942d8e8378e08, 0x5b9bc4f1dd5751d, 0x4f9217094278de7, 0x11d
] (by decide +kernel)⟩

private def leaf_220 : PLift (ValidRefute st_215R) :=
  ⟨refute_of_checkOps st_215R [
  0x4751715d381e09e, 0x25c571e0fc1f1dd, 0x475c2509e30a517, 0xa0a021e0fc1f1dd, 0xd22a378d1725c57, 0xa0a027751d70942, 0x45ea378dbc3f07c, 0x685216f1c250b48,
  0x1f282809c27751d, 0x68521a8de36f0fc, 0x6f0fc1f1c2d2097, 0x45c9715da148478, 0x16e613d9bc3f07c, 0x399b16cf615d9b, 0x5751d4f9e170942, 0x809c2509386f13c,
  0x5751dd79e148682, 0xa8ea78396e4f1dd, 0x7755dd793ea0a02, 0xa8de3a9e888396e, 0x709e38220ed7a02, 0x16cfc401a1a0a02, 0x686a3c9ea715d9b, 0xa234c3d99b16d00,
  0xcb74cc9f2d66f48, 0x7094278f27d200e, 0x47500785a1a0a02, 0x15d9b16dbc4f0fc, 0x809c250aa3c9ea7, 0x47500785a148682, 0x1d85b4f0fc1f15d, 0xa8f27d2288d30f6,
  0x46cfc5775ea0a02, 0xd328ccb60e25d9b, 0x4f35e702a3c9f48, 0xd2288822ad83938, 0x5b95d78763a8ea7, 0xa0a02c9f48cb6ad, 0x8234ca332d83b5e, 0x822ada8de3a9f48,
  0x98b27a0a8d78f48, 0x16cfc4026168682, 0x3d85bc9ea715d9b, 0x79eeb9ad9ba230c, 0xc1a46c328c90327, 0x79eeb9ae82989c2, 0xc3261c1a4671b27, 0x71b0a92b2bbae6b,
  0x9866270a65c1a46, 0x47763a8e0e9af0c, 0x45c975b8783f07c, 0x3f1dd475381e09e, 0x1e35e4f89e5b81a, 0x4f0fc45cf71e01e, 0x278db3f11d46cdb, 0x8220e2796ed7958,
  0x8396e77763a8de3, 0xa0aa378f28a2208, 0x50a6779f28a230c, 0x71a679af0c4f9c2, 0x11d485c2
] (by decide +kernel)⟩

private def leaf_221 : PLift (ValidRefute st_213R) :=
  ⟨refute_of_checkOps st_213R [
  0x15d584e0782749e, 0x3f07c7751dd7917, 0x78c2978e8280917, 0x7751d275c250aa3, 0xa0a02d20783f07c, 0xa8de3c9ea745c57, 0x70942d2288d31bc, 0xc9ea7cb5a148682,
  0x6f0fc1f1dd4749d, 0x4868270b48a234c, 0x15c5b6f0fc1f1a1, 0x15c5b6f327cb517, 0xa332dab59bd30f6, 0xa09c202727d230c, 0x1f11d2750068521, 0x1e19b16dbc4f0fc,
  0x686a73d91725c57, 0x6f13c3f11d27500, 0x15d584e07866c5b, 0xd7900785a13d897, 0x5b95866d1b3f1dd, 0xd79c0a0a0270a0e, 0xa8de3c9ea78393c, 0x70b48a228c775e1,
  0x7872779f2da3682, 0x68521a09c279e8c, 0x16dbc3f07c77500, 0x989c279cf615d9b, 0x3f100985a148682, 0x9af0c90306c9d9b, 0xb972bbaf0691aeb, 0xbae6bc2a4ac328c,
  0xc1b0ac3265c9f2b, 0x5b87c4775ed8e0e, 0x1e09e
] (by decide +kernel)⟩

private def leaf_222 : PLift (ValidRefute st_209R) :=
  ⟨refute_of_checkOps st_209R [
  0xc9ea7a0a027753e, 0xa0942d2288a8de3, 0xa234c7755dc9ea7, 0xc9f2dd793ea0b48, 0xc9f2da0942d31dd, 0x78ddd83b5e4f95d, 0xa9f48a228250aa3, 0xd234ccb55da0b27,
  0xa332d83b5e4fb27, 0xa8de3c9eadd330c, 0x8380ed22a380b48, 0xa21dd5753e50aa3, 0x5775e4fa8250b48, 0xa0b27cb60e5b9dd, 0xa0f2781e8c83b5e, 0xa0a62a8de783a8c,
  0xa328298b2779e88, 0xc3262c1b2779f0c, 0x26b
] (by decide +kernel)⟩

private def leaf_223 : PLift (ValidRefute st_207R) :=
  ⟨refute_of_checkOps st_207R [
  0x3f1dd4775e4f96e, 0xd22a378e8280a0e, 0xa0a027751d70942, 0xd32a378f27a9cfc, 0xcb68270942d2288, 0x7751d68521c9ea7, 0x6f0fca0b48a234c, 0xa332dab74cc9f2d,
  0x78e0e02727d230c, 0x68521a0a0270aa3, 0x66cfc6f55d4753e, 0x985a170aa3a9f48, 0x8399b3f35e90100, 0xa9f2d90100d2288, 0xc328ca8de3b9727, 0xcb682989c2d234c,
  0xc326168646c9e67, 0xbae4b90100c1a46, 0x839a59299bb95a5, 0x4fa82809c2a8de3, 0x50aa3a9de7775bd, 0xa21dd98682989c2, 0x9af0c98b06c9de7
] (by decide +kernel)⟩

private theorem cert_1_4 : ValidRefute (initBoxes 1 4) :=
  (refute_applyPre init_1_4 pre_203 (refute_splitX st_203 14 (by omega) leaf_205.down (refute_applyPre st_204R pre_206 (refute_splitX st_206 9 (by omega) (refute_applyPre st_207L pre_208 (refute_splitY st_208 8 (by omega) (refute_applyPre st_209L pre_210 (refute_splitY st_210 25 (by omega) leaf_212.down (refute_splitX st_211R 3 (by omega) (refute_applyPre st_213L pre_214 (refute_splitX st_214 3 (by omega) (refute_applyPre st_215L pre_216 (refute_splitY st_216 22 (by omega) leaf_218.down leaf_219.down)) leaf_220.down)) leaf_221.down))) leaf_222.down)) leaf_223.down))))

private def init_2_0 : Vec32 Box := initBoxes 2 0

private def leaf_224 : PLift (ValidRefute init_2_0) :=
  ⟨refute_of_checkOps init_2_0 [
  0xe8df702c48b9ae, 0x3e8db401ae0982a, 0x63b60901c066d00, 0x37dc0402c48b9ae, 0xb10fa66cdb8bb5f, 0x8b9ae63b60901c0, 0x8bb5f37dc0402c4, 0x901c0b10fa66cdb,
  0xb122e6b98e46f60, 0x3ea4e8bb5f37dc0, 0x8b98e0d11b36ec4, 0x8b8fad7cdf902c4, 0x9291bb12e5ba64e, 0xc29bc4f265ba70a, 0x4f1c07852103661, 0x7751d7852146dbc,
  0x485c2509bc4f0fc, 0xb966592a4e3f11d, 0x9aee59970690261, 0x919c6c2aca92aeb, 0xc2a61b9665ba706, 0x4024e6b9c69af06, 0x6b99b46f60901c0, 0x701204012193a2e,
  0x6b99b46dbcd8240, 0x98521b126593a2e, 0x6f360901c048100, 0x99706ba64e8b91b, 0xb29bc98521b12e5, 0x9ae61c19c6ba70a, 0x785c0c1b0a9aaeb, 0x37d8e068250e806,
  0x16d00939ae3eb5f, 0x4019b46cfa0e8db, 0x3e83a36c5b785c0, 0x701001559b46c36, 0x6b8201543616de1, 0x1557a0e85b37dc0, 0x6397a3eb5f784d5, 0x6b99b46c5bd7dae,
  0x3d93c3f1c048100, 0x701ae4f14246de1, 0x154363e83a16cdf, 0xe99b46cdb16d00, 0x6f13c700550d8fa, 0x6f13c9852146c5b, 0x3f11d37dae02261, 0x5e83a46cdb16d3c,
  0x4f35f37cd515436, 0xd7dae638f65e85b, 0x6b93c481ae66d1b, 0x91a61485bc70120, 0xb966591a4e03306, 0x997066712098644, 0x9ae4e8b98ed82e5, 0x8970691b0ab2aeb,
  0x8bb5fb1244b9665, 0xc1ae9c2aca92a4e, 0x9aec4912e599625, 0xba629c2aca92aeb, 0x91365b9625c1a46, 0x91a4e6ba4abae4e, 0xd81c0985a191265, 0x98665c1a4693b5f,
  0xb2815b124e8ba6b, 0x8b9aed92c4ba629, 0xb9665c2a4aba64e, 0xb130aba629b2b2b, 0x9972b93a2e6bb64, 0x996e98a6ca92ae5, 0x6bb64c1a8671b0a, 0x92a61caeeb9ae4e,
  0xb9665c1a8671b0a, 0xa19c6c2b2b9adc0, 0x99f2bbae8c98706, 0x442abaf0cc1b27, 0x40261d96656964e, 0x8b98e3e8db16e40, 0x16dc040265a19c6, 0x985e1a19c63e8db,
  0xd7cdf701006381a, 0x985e1938fa0e85b, 0x70100995c666d1b, 0x16de19968671a40, 0x3e83ac9a86a9cdb, 0x1559b46ea779c36, 0x48665901c040142, 0xc9a867191b16de1,
  0xd30366f13ca0a02, 0x8094278521a9de7, 0x8142a9de74f282, 0x5eb5f3557a0e8df, 0x7026593b5f9398e, 0x785213e91b36cdf, 0x8094266d1b6f13c, 0x4f1dd5764040121,
  0x7868280942995bc, 0xc9a86a9d1b7755d, 0x7fa8280942a8d63, 0xa9de78234c4f15d, 0xd2208576a358f27, 0xd2208a8dfe80963, 0x79e88822add332d, 0x93a2ea0a8678e67,
  0x639c0402c4d9665, 0xb12e5a19c6ba62e, 0xc28dfba70a985e1, 0xa19c666f2b9acfa, 0xb9665901c040306, 0x71b0ab28db985e1, 0xba72b9acfac1a86, 0x40306a19c6c299b,
  0xc9f2bbae6b901c0, 0xa319b785a1b9665, 0xa0a86919c6c2aca, 0x79ee9cae4070100, 0x785a1b966569727, 0xa1a46c2a8c66e61, 0x996679ae40a0b06, 0xb2ae50aae9b2ae5,
  0x71827b95c604ae9, 0x6bb5fd8260701a1, 0x786679826168686, 0x986656964e04602, 0xb9665a1a4671900, 0x68521a19c6b29c0, 0xa1a4679ee9985e1, 0x995e71f10078682,
  0x78421ba686b2ae5, 0x9383ad7cdf5e8db, 0x79d00a19c6995a5, 0xa0a8636e6178521, 0x6bb5f37de75e87c, 0xa19c0402650ea4e, 0x37d7a400db785a1, 0x9943a939ae36f5f,
  0x785a15068670100, 0x3e900a091b36c5b, 0x46cdb16f5f37d7a, 0x701009943a939ae, 0x785a150521a19c6, 0x919e746cdb16e61, 0x4f07c78521a0a86, 0x994760d97a3e83a,
  0x66d1b16c7cd7cdf, 0x40286939ae15457, 0x1d8363e83a6f13c, 0x16d00985e148665, 0xa185545c9746cdb, 0xd83a6f13c1f282, 0x15c9d7852179c76, 0x4f07c7094215497,
  0x2649d504764e0b8, 0x16cfc401e1b9497, 0x685216f19b46cdb, 0x40282a1a46985e1, 0x995a579cfc1f1c0, 0x46cdb16e61786e5, 0x40282a19c615d9b, 0x485e71d8366f0fc,
  0x46cdb16e61785a1, 0x70282c1a4615457, 0x638760d83a1f360, 0x786e5997278b9ae, 0x40282c1a86c2aca, 0xe85bc9ee98a4df, 0xbac551d836c2b0c, 0x6bb648a6ca1d857,
  0xcadc0403059964e, 0x46c5b78521a19c6, 0x1d87c485c279e8c, 0xcb0aba629b2ae5, 0x8a6e5b2a4abaf0c, 0x996e993b64b1244, 0x695c6c2aca92ae5, 0x6bb64b11c68a665,
  0x71aca92ae59964e, 0x71aeb9870599629, 0xc2aca6bb64b1286, 0x6b9c0d932b68629, 0x701c279de16868c, 0xb964e6bb64042e5, 0x9382b71a6592900, 0xb2a61b9665d964a,
  0xb11a148629a19c6, 0x686e96b9c040364, 0x995c040202929e1, 0x80a86718db985e1, 0x48727a9de73ea82, 0x3f202a311b78541, 0x48602708dba9de7, 0x70100809e168541,
  0x7091b36de1504fc, 0x487273e93ca0a02, 0x785216f13c46d41, 0xa9de7a0a02a1a61, 0x709428228ca8f27, 0x78541485e379e02, 0xb12446f11d70942, 0x9398ed964ab96e9,
  0xb964e63b6592ae5, 0x93b5f9398ed964a, 0x92aebb9665c1a46, 0xb2aebb9706c2aca, 0xcae6bb96e98a70a, 0x919c6cae6bc2a4a, 0xa19c6bae65c1a86, 0xcae6bc2aca92ae5,
  0x919c6c2a65ba629, 0x93b64b1244c1a86, 0xb96656972bbae6b, 0xa19c6c2aca92a8c, 0x79e8c7872b701a5, 0xd9265695c693810, 0xa19c6939ae701e1, 0xb29c078682b9665,
  0x79ee978682a19e7, 0xcae6bc9f0a92a82, 0x79f06a19c6a32e5, 0x70282709e168727, 0xa1a467872799de7, 0xc1a8691b2799e82, 0xd96e5c9f2bbae6b, 0xc2aca92b0c93a2e,
  0x8bac4d96e5bae46, 0x995a571a4e8a6ca, 0xa19c6ba5c0786c4, 0xc2aca929e1a0ae5, 0x8a72b9ade1a09e7, 0xd9665c9e6779ee9, 0x99e4aa324e63a82, 0x8bb5fd964ed9246,
  0x8a6cab1244b9629, 0xb2a4ad92c4b96e9, 0x6bb64b12e98a70a, 0xb9665c2a4acae4e, 0xc1a8671acacae6b, 0xc2a61786e98a5c0, 0x939aed92c4c1a86, 0xc2aca92ae59972b,
  0x8a72b9af06a19c6, 0x71b0aa3261996e9, 0x6bb64b1306a1a46, 0x9972779f2bbae4e, 0xb2a4aa31e1686e5, 0xa0a65c1a8691b0a, 0x99e29caeeb9adc0, 0x8ba61d964671b27,
  0xc1a46c2acac324e, 0xbae2ed92c4d96e5, 0xd92c48a62e8a6ca, 0x37d8e92a44ba64e, 0xb964e8b9ae3eb5f, 0x66d1b3e8db402c4, 0x785216f13c70100, 0x484fa6f13c46cdb,
  0x6b820485bc4f11b, 0xd7de15e91b37dc0, 0xb966593a2e6b93c, 0x486e9b29c0402c4, 0xc1a4666d1b985e1, 0x985e1b96654f1c0, 0x919c6c2aca929dd, 0xba6eba0942c1a86,
  0x775e168521b9665, 0xa0942c1a86c2a4a, 0x9966779e6b4f1c0, 0x6b9a1709c6775e1, 0x36cfc3e91b37dc0, 0x6f0fcd7d7a3e91b, 0x919bc9864e8b91b, 0x9ae61b12e599706,
  0xbaee5c1a46ba6ca, 0x66d1b3e8df8a6ca, 0x46cdb485bc4f100, 0xd7cdf5e8fa0e93c, 0x4f24e8b9ae6391b, 0x7852170100b103a, 0x3e83a6f13c46cdb, 0x8b9ae46f5f37d7a,
  0xb12e59943a4f24e, 0x66d1b7852170100, 0x77661785bc4f1c0, 0x71ae599542c1a46, 0x50b06985e148686, 0x7024e6b8017753c, 0x985e1486e59951b, 0x919c6c2aca6f13c,
  0x985e148542c1a86, 0xc1ae9bad3c3f1dd, 0x92aeb46de1a0ae5, 0x996299ad3cc2aca, 0xba6c4c1a86919c6, 0x929e168521b95e7, 0x4f0fc7028270b0a, 0x985e16866599e6b,
  0x701c27191b7751d, 0x9951b7024e6b9bc, 0x6f13c985e1486e5, 0xc1a86919c6c2aca, 0x3f1dd985e148542, 0xa0ae5c1ae9bad3c, 0xc2aca92aeb46de1, 0x919c6996299ad3c,
  0xb95e7ba6c4c1a86, 0x70b0a929e168521, 0x99e6b4f0fc70282, 0x7751d985e168665, 0x8b9bc701c27191b, 0xd7f64b92c491229, 0xc2a4a93a2e6b98e, 0xb92c4912e599629,
  0xc2a4a8b9ae63b64, 0x402e4912e599629, 0x92a4e6bb5f37dc0, 0x912e59968671b0a, 0x3e8db70100985e1, 0x985e19968671a6b, 0x3e99b46cdb70100, 0x401e148706a19c6,
  0xb966566d1b901c0, 0x901c0985e168521, 0xa19c6c29ae6f360, 0x985e168682b9706, 0xa19c679f0a9adc0, 0x99e6ba0661a0b06
] (by decide +kernel)⟩

private theorem cert_2_0 : ValidRefute (initBoxes 2 0) :=
  leaf_224.down

private def init_2_1 : Vec32 Box := initBoxes 2 1

private def leaf_225 : PLift (ValidRefute init_2_1) :=
  ⟨refute_of_checkOps init_2_1 [
  0x60100786e5939ce, 0x46c5b400e00305b, 0x87d806122593811, 0xd96e59964461225, 0xd8180b964e739ae, 0x996259118487dce, 0xb964e739aed96e5, 0x9118487dced8180,
  0x6bb65b9665896c4, 0x996259126e939ce, 0x6bb6060121d96e5, 0xb966587e6e939ce, 0xba6ca60100486c4, 0xba5bcb111b3f21f, 0x46e6b3f30ab2921, 0x91229b2aeb6f306,
  0x739aed96e5896c4, 0xd83618a6c4b2a4e, 0x96250aee59124e, 0xba70ab2a4abac16, 0x87d9f60184b9625, 0xd8180401848970a, 0xcae6b9b9ce6b99f, 0xa1a6e7391bd8100,
  0x6f13c3f1e148706, 0x48686c9f2b9ad1b, 0x194279e8c4f1e1, 0x9121f600260e8db, 0xb124487d84896c4, 0xba6c4612ca896e9, 0x4acaba6c4b2a1f, 0x486c4b968671a6e,
  0xc1a86c291b60261, 0xa9f2b6f13c3f121, 0xa1b4ca311b985e1, 0xc29ce02ea74f306, 0x4026178521c19c6, 0xc1a86cadbc67d80, 0x7391bd8100985e1, 0x71aa779f4ca326e,
  0xa9eeb6f13cc1a86, 0xc2aca92a6178521, 0x3f28280942c1a86, 0xa9de78a72bbad3c, 0xd328c46ee589727, 0xab53c50a44c2a4a, 0xb9727a9e6779f2b, 0xd230ad328c7755d,
  0x80942d9b06a19c6, 0x99de7caead73a82, 0x7766178521c9ea7, 0x71b488234cc328c, 0x809c250b66c1a86, 0xab5ce6f13c48682, 0x786a3a9e6779eeb, 0x929bc7755d47661,
  0x809c2d9a86a2208, 0x939ce7fa6178682, 0x78f65d99c699de7, 0xc19c6c29ced85c2, 0xa1b2b6f21f98521, 0xa1ae9a3261b1306, 0xa332b9af0abaf06, 0x73b66c1a8671b0c,
  0xc9e67caeeb9ae6e, 0x99706c1b0ac3261, 0xb2a4abad80b12e5, 0xcaeeb9af068a70a, 0x996258a70ab2a4a, 0xcae6bb1244612e5, 0xc1a8671a29b2a4a, 0x91184d96e599625,
  0xb2a4abae8c73ac4, 0xb9665896868a70a, 0x739ae67de161365, 0xc1a8671b0acae6b, 0x87f606010078521, 0x79f2b9ae8c9b9ce, 0x67d807852161286, 0x7852179e8c46cfc,
  0x7391b6f0fcd8100, 0x739bcd85e1485c2, 0x16f60400e06b9c2, 0x1f1e14866e7391b, 0x6f13c46cdb16cfc, 0x3f07c509dd78521, 0x813c46cdb16d3c, 0x6f07c401e1485ce,
  0x78542354361ec5b, 0x354550d83a4f07c, 0x1d8551d8360e9dd, 0xd810066d1b16cf6, 0x739ae1d93c3f07c, 0x4851766d1b16ddd, 0x4f0fc1f360401e1, 0x509ce6b8f61d9bc,
  0x66d1b1f1e150521, 0x739bc4f36050917, 0x400e07852173941, 0xe8db1ec5b6f07c, 0x4f07c7854215436, 0x66d1b774f61d85b, 0x6b93c3f07cd8100, 0x66d1b16ddd9b9ce,
  0xd810078521a0a86, 0x3d8766f13c3f07c, 0x7852150a679b9ce, 0xa191746d3c1f1dd, 0x509e74f1dda0942, 0x87f606697a37ce0, 0xb2a25ba6c4911ce, 0xb2a1f37ee9b1184,
  0x92ae98a43ab1244, 0x8a72b9aec4c2aca, 0x9b8010e8df91184, 0x9872b9af06a19c6, 0x9ba4e6bb66c1a86, 0xd9b06a1a8ccae6b, 0xcaeeb9bb60d96e5, 0x9ba6bc332799f0a,
  0x9872b9af06a19c6, 0x9ba4e6bb66c1a86, 0xd9b06a1a8ccae6b, 0xcaeeb9bb60d96e5, 0x6126bc332799f0a, 0xb12446121f67d80, 0x896e987d9fd8180, 0x67f60602c4612e5,
  0x91184ba629b2a4a, 0x6ba1f67f60602c4, 0xb11848a6ca92a4e, 0x9264e6b99fd8180, 0xb966592a4ed8365, 0x939ce6bb60d9705, 0xc1a8692b2b9ae6e, 0x739aed9705b9665,
  0xc1a8692b2b9ae4e, 0xd810078521c1665, 0xa9de7cae6b9b9ce, 0x4868280a65c1a86, 0xa9de7a311b3f1e1, 0x3f1e14868280a86, 0xc9ea779d1b6f13c, 0x4f2617852180942,
  0x809c250b06a19bc, 0x739ddd866178682, 0xa8f06c9ea779f2b, 0xcae8c78682809c2, 0xa0aa3c9ea779e08, 0xd81806ba88a32a2, 0xc1ac49126e93a1f, 0xb124487d84b9625,
  0x6130ab2ae5896e9, 0xc2a1fba6299aec4, 0x92ae98a6ebb1306, 0x87ee58a6c4612ca, 0xb12ca
] (by decide +kernel)⟩

private theorem cert_2_1 : ValidRefute (initBoxes 2 1) :=
  leaf_225.down

private def init_2_2 : Vec32 Box := initBoxes 2 2

private def leaf_226 : PLift (ValidRefute init_2_2) :=
  ⟨refute_of_checkOps init_2_2 [
  0x6852180b069b9ee, 0x4040d600261f180, 0x91a6e0493c1f121, 0x87e4060184895a5, 0x87d806126589646, 0x7398489766c1a86, 0xd85a1407069b9ee, 0xb966590180a39ee,
  0xc1a8691b0a87d42, 0xa3a6e7b9ce61366, 0xc1a86c2ae5896eb, 0x7bb616852140542, 0x4f11d90180bae8e, 0x87d42b9625694db, 0x50984c293c7751d, 0xa30dfcaeeb77580,
  0xbad7ac30dbc9cfa, 0xb9665895a592a1f, 0x6024461366c1a46, 0xb9625bae6e7b9ce, 0x9bb61d8a4492a1f, 0x3f0079182cc1a65, 0xcaeeb9af0c05c5b, 0x701a16970691b0a,
  0x6852169646cae40, 0xa328e7b9ce70361, 0xa39ee4f3614874c, 0x5751d80942c9ea7, 0xa9f48d328c4f1dd, 0x58e08ab55d80942, 0x903616850173834, 0xc1ae691ae59966e,
  0x90180612e5895a5, 0xbaf0691a1fb9665, 0x9b80287d84b9625, 0x92a6bc1ae6601a1, 0x92ae5895a5b9a46, 0x37d8460184895a5, 0x87d9f5e8db3ea1f, 0x9ba6ed866570244,
  0x36f06b98f6601a1, 0x895a5b9a4692a6b, 0x60184895a592ae5, 0x5e8db3ea1f37d84, 0xd86657024487d9f, 0x4f20250a8e7ba6e, 0x1f2027751d27542, 0x27602509dd4f0fc,
  0x509dd4f0fc1f11d, 0x485427b80e27602, 0x1e13c3f07c4749d, 0x15c7816c9d25c57, 0x701806852103097, 0x66c5b6f0fc1f11d, 0x60100d85211d857, 0x3d87645c5716c7c,
  0x601a145d9b1f1ce, 0x67dc060361685bc, 0x603616866e73a1f, 0x4862591a6e87e40, 0x4f0fc1f11d27640, 0xb96651d85736c5b, 0x9187625c5716c7c, 0x996406022569497,
  0xbae6bc1a46c2ae5, 0x90180612e5895a5, 0x485848940687ee5, 0xd97a3e83a36c7c, 0xd85515c3a16cf6, 0xe8db16cd53d876, 0x1551725c575e8fa, 0x5e8db16dbc3f07c,
  0x484d53d8760d938, 0x45c975e83a2759f, 0x404786f07c67d80, 0x15cdf9018068521, 0x16dbc37dc0601a5, 0x1d8365e8fa0e8db, 0x16cdf601a1404f6, 0x612250d8570e8db,
  0x6024487d9f5ea1f, 0x6130687ee599625, 0x99625696eb9ae44, 0x61366c1a4a87ee5, 0x995a59adce90244, 0x7b9ce701a1d999f, 0x80a8e7bb62809e3, 0xc9ea7d2288a8f27,
  0xcb6add234cc328c, 0x8234ca3327a9f2b, 0xa3aa3d9eadd2288, 0x5e99b36d0040688, 0xb96655e8df90180, 0x895a5baf0691b0a, 0x9018040184c2ae5, 0x87cdfb96c5996eb,
  0x613068a70a928db, 0xb96c5896eb5eac4, 0x8a64a87cdfb1184, 0xb9625694df91184, 0x9124a87d9f37d84, 0x3ea1f37e4060100, 0x91184b96256957a, 0x9ae6e6964a66d9f,
  0x73b61d9b26c1a86, 0x9af4ca328e9b9ee, 0xd9b26c1a86c9ea7, 0x9af4ca326e7b9ce, 0x80942c9a86c9ea7, 0xd328ca39eed8521, 0x50aa3a1b27a9e08, 0xa9e08ab53c47602,
  0x7755d4760250aa3, 0x8094258f488213c, 0x58f27a9ddd57682, 0x7fb62a0a02a8de3, 0x78f27d2208d31ee, 0xd2208d32ad80aa3, 0xd85a173a08ab6a3, 0xc9ee59968e9ba40,
  0xb9665901a5c1a46, 0x6972bbaf0691b0a, 0xcae40c2a4aa32e5, 0x9af0a92b0cb9727, 0x9030692ae5696eb, 0xb9665901a1b96eb, 0x686e5901c069646, 0xc1a469026e73b61,
  0xc2aeb686e5995a5, 0xbae40702e569706, 0x9b9ced85a1b970a, 0xb9665baf0691a8e, 0xcaeeb9af06c2a4a, 0xc1b0aa32e5995a5, 0xa3b61c9ea7cadc0, 0x367a228c
] (by decide +kernel)⟩

private theorem cert_2_2 : ValidRefute (initBoxes 2 2) :=
  leaf_226.down

private def init_2_3 : Vec32 Box := initBoxes 2 3

private def leaf_227 : PLift (ValidRefute init_2_3) :=
  ⟨refute_of_checkOps init_2_3 [
  0x685c250b27a3a0e, 0x4880e601a109c9d, 0x99e8e04d5d27542, 0x90261685a5919c6, 0x901a16968691a67, 0x7b9a591b67c9ea7, 0xd89c248b27a3a0e, 0xc1a86985a1aba0e,
  0xc9ea799f2b90163, 0xaba8e839ee69767, 0xc9ea7caf0691b0c, 0x83b627094248963, 0x5753e985a1c32ae, 0x90163c1a46718fc, 0x58da5cad5d7f93e, 0xab500d330c7f9a1,
  0xc319bcb4fcd211b, 0xc1a86919c69ae40, 0x6866569767c9e67, 0xc1a46c328e839ee, 0xa3b62d8e659ae40, 0x4740899c2dc9e86, 0x71a67a332d0607c, 0x99e61785a170a46,
  0xd89c2509a5919c6, 0x839ee90261785a1, 0x487625092269646, 0x58e0e5749d701a1, 0x5751d275fe4f921, 0xd894258c781f1dd, 0x1e07c7751d2753e, 0x489ee0d1227b917,
  0xc1a86a3a61d89c2, 0xc1a4671b27c1e67, 0x90306a1a61685a5, 0x6970691b0cc9e67, 0xc1da170a8e00e40, 0x71b0799e6ba3327, 0x6964671a6bc1a46, 0x3f11b90100695a1,
  0xa19e1996407019b, 0x45da170a8ea3b62, 0x99e6ba30fcc9f07, 0x71a6bc1a4671b07, 0x90100695a169646, 0x996407019b3f11b, 0xaba0ea3b62a19e1, 0x7f93e2f96357563,
  0x2f9637f95d4749d, 0x58dfe5751d2753e, 0x1f09d50a0e074be, 0x2f81d2e09d25c57, 0xab82e0d8572e099, 0xc1ea799f68d2288, 0x839ee9864671b27, 0xda348a234ccb6ad,
  0x9864671b07a9e67, 0xda28ccb6ad839ee, 0x685c258e4671a67, 0x919c699e0e7ba61, 0x685c258da5c1a86, 0x91b2799d3e90261, 0x40142995a5c1a86, 0x99e6bc328c47640,
  0x402656970691b27, 0x696469af0c66cfc, 0x684272e0992faa3, 0x2f9e1034992e0be, 0x58dfe5749dd8942, 0x474be020b8264be, 0x6f1a145c976f07c, 0x5751d275a14e0b8,
  0x509dd475384f959, 0x785a17b9bcd89c2, 0x785ee70362709dd, 0x66dbc3f07c48522, 0x4e2407026168497, 0x7766178665c1a46, 0xa1a61a3b62a1a6b, 0x985a1919c699f06,
  0xa332799f2bc1a86, 0xab706919c6d330c, 0x40306d2261685a5, 0xd330ca311b16f2d, 0x16f2799e6bab4fc, 0xcb476c1a8671b48, 0x400e0c305768727, 0x7191b36c5b9ac36,
  0x16da13d8763f07c, 0x3811715d9b46cdb, 0x684360e8fc70100, 0x7183a380d50e8db, 0x99f2bc1a86985c2, 0x985e1caf0671b0c, 0xcaf6250b06a1b0c, 0xc1b4cc315dc9e67,
  0xd330ca332dd22ad, 0xa19c6d22679aead, 0xc328c78727cb706, 0xab6aea3b6250b4c, 0xc19c6d215d99e6b, 0xc328c78563cb5fe, 0xaba8e83b6250b4c, 0x57767c9e679aead,
  0x71b48d32ae839ee, 0xd89c250b2d4f963, 0xa1a8c7b9dd985e1, 0x2e0991f0bea3b62, 0x275382e1bc45c97, 0x7f93e2f9595751d, 0x564997751d2e1bc, 0x985386f1fe2f942,
  0xd89c2509dd5749d, 0x5766158eae839fe, 0x7f93e2f963c1a86, 0x718997755d27667, 0xab9382e36270942, 0x70b06a195977661, 0x99f2baba0e7fb62, 0xa328e98763c9ea7,
  0xc1a8671b48d330c, 0x98727a9f2b9aead, 0xab706d234cc328c, 0xabb67c9ea7caf2d, 0x25c9d50a0ed234c, 0x7f8be565382e09d, 0x4749d4e0b81e099, 0x2f9c2509597755d,
  0x985381e07c7f93e, 0x25d597755d4749d, 0x1f1fe2fb6270942, 0x2766158e0e2e078, 0x4f8bec1a8625d5d, 0xd8e67cad382e1fe, 0xc19c6c320e565dd, 0xcae8e839fed89c2,
  0xc9e67c328e98763, 0x6f0fc48522c3306, 0x60100985a166cdb, 0xc9e67caf06a199b, 0x6972bc1a4671b0c, 0xa1b0c985a148625, 0x3f24060100c1ae6, 0x69727b2a4acae6b,
  0x91b0c66cdbb9625, 0x612e5895a5c1ae6, 0x92a6b5ea4060100, 0x402e599625696ca, 0xb9a46718db87cdf, 0x60184b962569706, 0x996ca9ad7a901c0, 0x60261686c4612e5,
  0x896468a6ca87e40, 0xd9f47c9ea7a328e, 0xab6aea3a0e7bb62, 0xd1f27a9f48c328c, 0xa32ada3a0e7bb67, 0x58f47c9ea7d230c, 0xaba0ed89c250922, 0x98563a9f48c32ad,
  0x3f07c5749d4f8be, 0x5749d7f93e2f963, 0x7f8bea8d632e099, 0x50a0e00f48a8f48, 0x2e0782655d2753e, 0x565382e09d2f897, 0xa220e7bb63a8dfe, 0xd89c250b27a9f48,
  0x99d5d9870ca328e, 0x7fb06d9f47c9ea7, 0xc328cab68e839ee, 0x99e887bb63a8e6b, 0xa328ed89c2c1b27, 0x985c271b279af0c, 0x4f94271a679af0c, 0x45c782647c2747d,
  0xd89dc45d1b3f07c, 0xaba8e98762709ee, 0x71b2799f48c1a86, 0xc9e67caf06a1a61, 0x9aeadc19c6d330c, 0xcb706d234c9872b, 0xc19c6c328ccae6b, 0x70b06c3261c9e6b,
  0x785c699f06a1a61, 0xa39eed89c2c1a61, 0xc1a8671b2799e61, 0xc19c6c9f2bc31c2, 0x70b06caf0c985e1, 0xc9e67aba8e7bb62, 0xc9f2b9af06a1b0c, 0xc1a8671b4cc328c,
  0xd31e1c9f2b9aead, 0xab9eed89c271b48, 0xd8b68786ad
] (by decide +kernel)⟩

private theorem cert_2_3 : ValidRefute (initBoxes 2 3) :=
  leaf_227.down

private def init_2_4 : Vec32 Box := initBoxes 2 4

private def leaf_228 : PLift (ValidRefute init_2_4) :=
  ⟨refute_of_checkOps init_2_4 [
  0x2f9c278d63d22ae, 0x58d4303da170828, 0x99de7a22ae050be, 0x985a1a09c2919c6, 0x70a4671aa799e88, 0x71a67da348985a1, 0x78d43d22ae83a46, 0x68727a9e8270b63,
  0x71b68d2288d3261, 0xd332799f2daba0e, 0x70b2d78d4391b48, 0xc9f0799de747682, 0x70a4671b4c985a1, 0x4f240c31a14872d, 0x685216f0fc475a5, 0x99c086964091a61,
  0x985a1709e350e46, 0x69646719bc47640, 0xa1a4690261685c2, 0xb970691aebc1e67, 0xc1e6792aeba2f0a, 0x50e4699ee591aeb, 0x47640985a1709e3, 0x696467199b6f0fc,
  0x50e0e0d348685c2, 0xa22ae27682d8de3, 0xa09c299de7d2328, 0x79f2dd2288c9ea7, 0xc9e82709c6c9e67, 0xca1c278eae01261, 0x79f28a228cab748, 0x71a6779e8cc9e67,
  0x4753c98521719c2, 0xa9e02a1a61785bc, 0x709e3abb48abb63, 0xa32ad47748ca138, 0xa332799de7ca288, 0x485c6709c699de7, 0x985e16f11d4f261, 0xd22aed8ea780a86,
  0x3a880b89d4f809, 0xd8d6368602709e3, 0x78682709e30a4be, 0x78e6180a8699e61, 0xa1a61785c283b63, 0xabb6378f27a9e02, 0xa22ada0b48a228c, 0x264bed8d6350e0e,
  0x2e0782649dab878, 0x3f07c2f92108a88, 0x3f07c45c571e1bc, 0x2e0782649d025bc, 0x1e1bc3f07c45c57, 0x70a67ca2880b857, 0xc1a6199cbe98682, 0x71a6779f28a202e,
  0x686827092278e46, 0xc1a4671a67c3261, 0xcac7c985a1485c2, 0x6964671a6bc3306, 0x1f100709e168521, 0x15d9b16da14f0fc, 0x275382e07840097, 0x4f0fc15c9946c5b,
  0x25d9b46cf61d878, 0x775e14e13c70117, 0x71b2799f28a22ae, 0x985a14868270a46, 0x919c6c9e67a230c, 0xc307c985a148706, 0xc1a4671a67bae6b, 0x40261785a1485a5,
  0xc1a4625cfc1f240, 0x9010068682709a5, 0x15d381e19b16cfc, 0x16e40401a1c9e67, 0x6970691b0c3d857, 0xb96eb9ad9b90100, 0x995a5919c6901c0, 0xa1a61785a1486e5,
  0x70100985a170b06, 0x99eeb9ad3c3f240, 0x686e599706919c6, 0x9ad9b775c0401e1, 0x685c2695c692aeb, 0xc9e67ca288ab6ae, 0xa230ca3261a09c2, 0x48706919c6c9e67,
  0x99eeb9af0c985a1, 0x785a148706919c6, 0x91a4a4f07c90261, 0x985a1a09c269706, 0xc9e6725cfc90100, 0x6852169706919c6, 0x1e19b16e40401e1, 0x70ae591aebc3138,
  0x4f0fc1f240701a1, 0x6964abacf615d9b, 0x70100785a148665, 0x919c666d1b77640, 0x3f10068521709a5, 0x3f1dd4749d50943, 0x7091715c782653c, 0x1e1bc3f07c27682,
  0x785a1486a745c57, 0x1e19b6f13c3f07c, 0xa09c2a20f645c57, 0x3f07c47500985a1, 0x71a673d85766c5b, 0x1f11d2f922401a1, 0x1e099274971e13c, 0x265fd274974e0b8,
  0xa2327a9e8250d38, 0xa9e8270a6779f48, 0xab748a234c68727, 0x919c6c9e6779f2d, 0xb66168727a09c2, 0xc1e6779f0ca332d, 0x485c28964671b27, 0x99f0c4f11d985a1,
  0x928304752189646, 0x99625696468a6ca, 0x6026168521b12e5, 0x6964671a29b2a40, 0x60100612e599625, 0x901806852161286, 0x895a5c9ea799e1f, 0x70180402c4612e5,
  0xd2229b2b4c3f21f, 0x68521b1184919c6, 0xcb61f37e4060100, 0xb1244612e5895a5, 0x67cdf70180401a1, 0x69629b2a4aa30fc, 0x401219118499625, 0x99de767cdf70180,
  0x89686919e671b27, 0x37dc04012161265, 0x79e8c3e8db6f0fc, 0x61225919e671a67, 0x36cfc37d21405c2, 0xc2b2bbaee6c1f0a, 0x79e6a92aeba2f0c, 0x696e6919c6c1e67,
  0x919c69aa4abae65, 0x79e8ccb5a1709a5, 0xd2261709c6a9e67, 0xab6ae839c699f68, 0x70a0ed8de350f68, 0x4f121475c278d43, 0xaba0eda348ab6ae, 0xaba0eda348cb6ad,
  0x58d43d230ccb6ad, 0x2fa82c332dd8de3, 0x3a82709e704d1d, 0x1f11d48501709e3, 0x48501709bc4f0fc, 0x25d1b3f07c275e1, 0x2e0784f07ca0a02, 0x4749dd8d6350ea7,
  0x2fb68aba0e25c99, 0x1e1bc4f0fc1f09d, 0x4749d48543838b8, 0x4754345d381e099, 0xa9e67a0a6279cfc, 0x99de7abb68a2327, 0xcb68298b48d3327, 0xd330cc1b27a9e67,
  0xc9e88c332dd232b, 0xda348c332dab74c, 0x71b489aeadaba0e, 0xc1b0c98662cb5e3, 0xcb5e6d330ccae6b, 0x50943c1b0c98b2b, 0xd8dbc3f1fd7751d, 0xa9dbc68521a09c2,
  0x50a6779c2da2327, 0x3f11d68521a09c2, 0x485c2c9f07a9dbc, 0x66dbc3f100985a1, 0x3f100985a1d234c, 0x79f4ca332dab59b, 0x9af4cc9f07a9e67, 0x70b06919c6d22eb,
  0x69706c9f07cb682, 0xbae6ba3261785a1, 0x79e40c1a86919c6, 0x99706919c6c1e67, 0x71a4abae61786e5, 0x70aa7985c299646, 0x8391d50e0eda121, 0xab9a1a09c2d8de3,
  0x99de7d2288c9ea7, 0x68727c1ea7a09c2, 0x99de7cb748a234c, 0x99e8270a8cc9f07, 0x9ae8c985a1c9f07, 0xc1e6779e4671aeb, 0xbae6b98706919c6, 0xa0a0270b06919c6,
  0xc9f0799eca929a1, 0x78e2569706919c6, 0x9ae8c90180985a1, 0x895a5c1a4671aeb, 0x901806866270ae5, 0x91b0799eca92aeb, 0x612e59962569706, 0x92aeb87e40601a1,
  0x78d84896468a6ca, 0x809e7a2327a9e82, 0xaba0ed8de3c9e82, 0xc9ea779f48a2282, 0xc9de7d234ccb5e3, 0x78f27d332da0a02, 0xcb748a22ae83b63, 0xab748d328cc9ea7,
  0xd328cc9ea779f2d, 0xd8de379ead80b48, 0xd8f27a0a02aba0e, 0x368ab2ae
] (by decide +kernel)⟩

private theorem cert_2_4 : ValidRefute (initBoxes 2 4) :=
  leaf_228.down

private def init_3_0 : Vec32 Box := initBoxes 3 0

private def leaf_229 : PLift (ValidRefute init_3_0) :=
  ⟨refute_of_checkOps init_3_0 [
  0x37d84996eeb3a4e, 0x602e56964e0ac2a, 0xd96e5996406959f, 0x995a5bbace93a2e, 0xc2aeeb3b64612e5, 0xd96e59959f90180, 0xb9665696ce93a2e, 0x6030abbaced9184,
  0x70365b966567e40, 0xd9184996ce93a2e, 0x9adc0c299fbbace, 0xd95a593a2e06b2b, 0xc2aeeb3a4e90364, 0xcae6bbba4e99769, 0xcae6bc1a8671b0a, 0x9aee5995a571b0a,
  0x901c0c1a8671b2b, 0xd96e59968671a8c, 0xa19e7c2a4e985e1, 0x995a579e6ba0b06, 0x2e86995c0709c6, 0xc2a4abb8160e8df, 0x9ad9f602e569706, 0x67d80995a5c2b2b,
  0xa3306a1b2b9af4c, 0x968cc9ea7a1b4c, 0xbbb64c1a1f61265, 0x67d80995a5a1aeb, 0x901c0c1a86c9ea7, 0x69727a9f2b9ae8c, 0x919c6c2b4cb9665, 0xab64070180c1a86,
  0x69727a9f2bbae6b, 0xa319f985e1b9665, 0xa19c6d236ac2b4c, 0xcaeebab62e70306, 0xa326178727a9de7, 0xd930671b48dab4c, 0x99de7ab6eea0a02, 0xc3261786a3c9ea7,
  0xa0a86d2288c2b4c, 0x682fba727caf2d, 0xbba4e67f646122e, 0x67cdf601006970a, 0x40286995a5901c0, 0x901c036d9f37d80, 0x36d00a1a65694fa, 0x87cdf6126593825,
  0x93a2e87d9fd917a, 0xc2aee93a40d92ee, 0x67d849964e9ae65, 0x67e407018069686, 0x719c0985e1996a7, 0xc1aa7985e1c1a86, 0xa19c6cae6bc2aeb, 0xa0b0a786a7baf06,
  0x71b4ca31e7cae6b, 0x996a779f06a1a46, 0xc1a8693a2e78765, 0x715a5c9ea779e82, 0xc1a8671aeed9265, 0x79f0acadc078726, 0xcae6bd31e1a0aa7, 0xa0b27a9e6779f48,
  0xa9e67d234ccb6ad, 0x92aeeb3a88ab686, 0x5a869972b9af0a, 0x69706c2a4abaeee, 0x9976ac2b2bbae6b, 0xc1a86cae6bd322e, 0xdab0aa1aebd328c, 0xd332ba322ec9ea7,
  0xa9d9f61265a1810, 0xa9e8c901c0a1b27, 0xa1a4671a6569727, 0x7034867ea770180, 0x985e1995a5ab640, 0x70180c1a86919c6, 0xc9ea779f2bbae6b, 0xd328c67e61785a1,
  0xa0a02c19c6d230a, 0xa9e6779f2bab5c0, 0x8234c985e168727, 0x9028280a8691b48, 0xa22a3996a799ead, 0xbbb64996868ba86, 0xdab0a92a8ca1b27, 0x99e8b9af0c8bb27,
  0x6124671a6b995a5, 0x685c56964693b64, 0xb686995c60499f, 0x91a4ed964699e8c, 0x91a4a93b65b9665, 0xd93659182ca9ee5, 0x5080e0e8df02ece, 0x612ce8b83460026,
  0x37d806964067cdf, 0x67cdf601a59019f, 0x602ce8bb6569640, 0x8ba1f37f6461369, 0xc2aee939ae37d84, 0xcae1f601a5c1a46, 0x9380da332ba330a, 0x401e1485c269646,
  0x3ea1f67cdf70180, 0x401e148764611a5, 0x16cfc67cdf70180, 0x4862e3e83a46cdb, 0x4f0fc37dc0401e1, 0x5e8fa0e91b36c5b, 0x474df4854261036, 0x919c69383a36cfc,
  0x701a5a1a61995c5, 0x70b0671a6178640, 0x40282785a148682, 0x36c5b3f0071f180, 0x4f11b16d3c3e91b, 0x70180985a1485bc, 0x36c5b37de13f07c, 0xd83a4f14215d1b,
  0x3f07c1551d27476, 0xd83a15cdb16c76, 0x275420747615476, 0x36c5b4f0fc1f11d, 0x354f60d89715c3a, 0x3e83a36c5b7749d, 0x354551d83625c57, 0x1d91725d1b16d42,
  0x4f0fc1f11d274f6, 0x25d9b46cdb16dbc, 0x985e1685213d917, 0x4f1dd2764070180, 0x719385e83a66dbc, 0x685217094269646, 0x67cdf901c060261, 0x685a5918d56f11d,
  0x1f11d2754237d80, 0x25c3a36c5b4f0fc, 0x25c574e0787749d, 0x4749d508f60d917, 0x16dbc4f0fc1f1dd, 0x45c574e07846cdb, 0x70942354553d836, 0x1f1dd985e168521,
  0x3e83a66cdb16dbc, 0x60261684d53d97a, 0x5e99b46cdf901c0, 0x785216964671917, 0x5e9bc67cdf90180, 0x3fcdf601a1709a5, 0x93a2ed96404019b, 0x9010066d1b3fd84,
  0x4f24e8b91bd953c, 0x6852161305995bc, 0x50b06a19c6985e1, 0x4f0ff70180401c2, 0x475e16852140727, 0x901005099b46ddd, 0x9959b46dbc4f0fc, 0x7026168521d9705,
  0x939bc4f1dd47640, 0x995a5a1a4671b2b, 0x702616852170942, 0x799c699e8c6f11d, 0xce02c9de7a0a02, 0xc332dd1eebc332d, 0xdab2bbae6b92f4c, 0x69646799c6ab62e,
  0x60282809e682265, 0x7032d67e02d1de7, 0xbae6b92eadd330c, 0x69646799c68236a, 0x68662809e68ba65, 0x67d80685c670180, 0xbbb6487d8069640, 0x9964679a6b92f0a,
  0x989e3c1a62809e6, 0xa202e03e08ab66b, 0xa22087a2a2c9ea7, 0xc1a86a2262a8f27, 0xd22a3d22adc9f2b, 0x995a591811bac31, 0x401a57999f60100, 0xa8dc08099f70180,
  0xbba4ed921f09748, 0x919e6a332b9af0a, 0x9972779f2bbaf06, 0x79f0aa328298a02, 0x80aa3c1a8679b27, 0xc9ea7d232bbae6b, 0xc1a8679b0aa332d, 0xc9ea779f2bbae6b,
  0x79e88c2a8ca0a02, 0x98aa378e86c9ea7, 0x695c699e889ae8c, 0x37dc06010068521, 0x98665696407019f, 0x60100c1a86919c6, 0xd9665c9f2bbadc0, 0x36d9f37e6168521,
  0x40306a1b0a8b91b, 0xbad7a3e8fc90180, 0x87d9fd95a5c9f2b, 0x90364c2a8c8b99b, 0xd936599667bba4e, 0xbaf0593b06c2aee, 0xc9de7caf0aa332b, 0x78de7ab602d328c,
  0x99f2d80b48a22a3, 0xa19e6d2288d32a3, 0x80b27a9e6779f2d, 0x99de7d234ca3282, 0xa8de3a1a4679b27, 0x99e88a32ada0a62, 0xcae4bc330591b27, 0xd328ccae8cc1b27,
  0x78f4880aadc9de7, 0xa9e67cb748a22a3, 0xab68679b48d330c, 0xc9e08a0a02a9de7, 0xa230ca3262a8de3, 0xc332799e6b92f06, 0x78de69ae65919e6, 0xa1b48a226280aa3,
  0xa3327a9f2bcb706, 0xcb6add22888230c, 0xa32a3c9ea799eeb, 0xc1a86d2288c2b0c, 0x7019f61327caf2d, 0x7019f7018069640, 0x7018071a6169640, 0x69640701c667e61,
  0x701c667e6170180, 0x87d9f701806840c, 0x87e4060261d9184, 0x90364d964693a2e, 0x61265b3a4e8bb65, 0x8ba61d96407019f, 0xb3b64d9646b3a4e, 0xcae6bc2aebc1a86,
  0xa9eebc1a86d328c, 0xa3327caf0aa3327, 0x601009972b0334c, 0xa9e6bc1a86d319f, 0xab413a9e86a3327, 0xd3142996a779f2b, 0x71427a9eada1b48, 0x36c5b87d80401a1,
  0x9383a37f64610fa, 0xa19a19adc5c2aee, 0x37e4ed918487d80, 0x601a1a183a995c5, 0xd918487de1485c0, 0x3e83a714df93a2e, 0x7018046de168521, 0x3f07c509e14853c,
  0xe93c46cdb16d3c, 0x474df4014279c08, 0x66d1b36c5b3f07c, 0x87cdf4017a3e83a, 0x15d7a0e8db16cfc, 0x509e737d8435436, 0xd9646996416f11d, 0x685c271b4c7164e,
  0x99de7a0a02601e1, 0x919c68230cc9ea7, 0xbae6b809c2c1a86, 0x686a399727a9f2b, 0x8230a92b4cc31e1, 0x60202a1a4671b48, 0xa8f27a9f2bbaead, 0xcb6add22888234c,
  0xa2208d330ca9e67, 0x929e399de7bae46, 0xa0a0270a4671b6a, 0xa8da5c9ea799e2e, 0xa1a46d2288c31a1, 0xcaeeb9af2d60306, 0x87d9f995a5c9e67, 0xd9184c1a46dab0c,
  0x696ebbba2e90180, 0x8b980d9184da99f, 0xc9ea799f2bab61f, 0x6026569706a1a46, 0xd232bbae6bd330c, 0x69706a1a46c9ea7, 0xbaf0ca32ad67e65, 0x995a591a67a236a,
  0x601a591a2e90180, 0x9970691a409961f, 0x696469ae4e8bb65, 0x691846964e8bb65, 0xd9184d95a590180, 0xda6e9b3a2e87d80, 0xcae6bc2a4e8bb64, 0x67d00a1984995a5,
  0x40286995a5901c0, 0x901c036d9f37d80, 0x4028671a65694fa, 0x700db67cdf70180, 0x9706a19c6985e1, 0x7018499706c2a4e, 0x995c69ad7a87cdf, 0x93a2e87d9f98764,
  0xc2a4e9964e90364, 0x9ad9f7018499706, 0x786656968671b2b, 0xa319f901c060261, 0xd9665c1a86919c6, 0x79ece93a2e701e1, 0xa09c299706a19c6, 0xa1a6779f69bade1,
  0xbaeeea0b64d9706, 0x99e6bc1a8699f0a, 0x785a5901c067d84, 0x67de17018071a61, 0xbba4e703646121f, 0x9aee5995a5c29e1, 0x785c06028671b2b, 0xd9306a1a1f67e61,
  0x785e7bba4e70282, 0x71b2b9ae656970a, 0xa324070306a1a46, 0x985e19968679eeb, 0xa09c2c1a8671b0a, 0xd91848ba6199e6b, 0x995a5c2aee9399f, 0x901c067d80cae6b,
  0xa19c6985e1995a5, 0x67de19adc060306, 0xc2a4e02de1701c6, 0x9ae409866569706, 0x99706a1a4671b2b, 0xa19c679eeba31c0, 0xc19e7c2a61785a1, 0xcae6b9018078682,
  0x71a8c67e6569727, 0x184785e770286
] (by decide +kernel)⟩

private theorem cert_3_0 : ValidRefute (initBoxes 3 0) :=
  leaf_229.down

private def init_3_1 : Vec32 Box := initBoxes 3 1

private def leaf_230 : PLift (ValidRefute init_3_1) :=
  ⟨refute_of_checkOps init_3_1 [
  0x69686b2b0ebba6e, 0xb2aee938348a625, 0xb2aeeb136589629, 0x8968671b2bc3a6e, 0x93b658964069426, 0xba6c48a625b2aee, 0x69629bba4edaaca, 0x696e98a6c491225,
  0x8976abba4e90365, 0x985e17024e91365, 0x985e1701a1a19c6, 0xc326e0caa7a19c6, 0x985e1701a169686, 0x79f0ca0b26a19c6, 0x9ba4ea0b6bcade1, 0xc9a8671aeb79f0e,
  0x686c4b2b0c895a5, 0x8a76bcaeeb701e1, 0xb12cac3a6e939e1, 0xc3225c9a868a682, 0xdaf2bbaf0cb1327, 0xc2aeba330ebbae9, 0x79f4ca326ec9f2b, 0xa31e1685a5a1b27,
  0xa19c6c9ea799de7, 0xc9ea7d21c0a0a02, 0x80b48d32ad985e1, 0xc9ea779e08ab682, 0xa8e0270b48d32a3, 0xa0a02d2288821e1, 0xd32a3c9ea799de7, 0x70b6671b48a2208,
  0x99f2dab70e9ba02, 0xd2288d330c986a3, 0xcb70e9bb66c1a86, 0xc328cc9ea799f2b, 0x99e8c9bb66a1b2b, 0x267a22a7
] (by decide +kernel)⟩

private theorem cert_3_1 : ValidRefute (initBoxes 3 1) :=
  leaf_230.down

private def init_3_2 : Vec32 Box := initBoxes 3 2

private def leaf_231 : PLift (ValidRefute init_3_2) :=
  ⟨refute_of_checkOps init_3_2 [
  0xa9ecabaf2ec3a8e, 0x5a4a48625919c6, 0x71a65895a591a4a, 0x4872ec3a8e9bb66, 0x719a6a9de7baf4c, 0x8a5e1486ca92aad, 0x71acab9665895a5, 0x9b900b1244d9a46,
  0x4862569629cba8e, 0x69aa779f4c785a1, 0xa0a0270942911c6, 0x68521696a7ab500, 0x71b4846d00985e1, 0xab68e4f28280b66, 0x78541a8ea781de7, 0xb2a4abad4278e08,
  0x8962992a2591b0a, 0xb2b0e0b2258a6c4, 0x612e58964669a29, 0xb130ab2aeb37ec4, 0x69b0ea3a6eb2b6b, 0x694264868ed99c6, 0x6121f67dc060100, 0xba4df70100b1244,
  0x9299fb9665895a5, 0xd9a46719a6c2aca, 0xbaf0ea3980402c4, 0x486e599625ba76b, 0x719a679e4aa3a6e, 0x919e7a3a4461366, 0x785217094299625, 0x699e767cdf60100,
  0xa09c250984d99c6, 0x67cdf6010078521, 0x3e91b36d3c3f11d, 0x401217094279e8e, 0x60100685a63f11d, 0xa39e1d9a46981c0, 0xb2a4abaee58970e, 0xb9625b2ac4611e7,
  0xdaeebb1184c28df, 0x3eacac3a8e9b8df, 0xa38dbd99c6699e7, 0x709e76010078521, 0x3e9e16852136cdf, 0x87cdf36cfc60100, 0x66ec4911843e8db, 0x60100b9665896e9,
  0x919c6c2a1f981c0, 0x9b99b785a191366, 0x981a170a65daf0e, 0x71a29b2b0e9ba6e, 0xa39e1b1225d9a46, 0xbaf4cba6ebcbb0e, 0xab6a779f0ab2a4a, 0x9b9c2896e98a76b,
  0xd31e1b132ec3a8e, 0x70b6671aa779ee9, 0x8230aab68ea0a02, 0xa09c2a8ea779e88, 0x366d9e88dae61
] (by decide +kernel)⟩

private theorem cert_3_2 : ValidRefute (initBoxes 3 2) :=
  leaf_231.down

private def init_3_3 : Vec32 Box := initBoxes 3 3

private def leaf_232 : PLift (ValidRefute init_3_3) :=
  ⟨refute_of_checkOps init_3_3 [
  0x99de7baf0ccbaae, 0x99e6b05e6b50a46, 0xa3b6779e86919c6, 0x71e08c3142cbaae, 0x92a0250aeb9ade7, 0x79eebc1a86919c6, 0xa3921b9665d9e67, 0x919c669a4acbaae,
  0x71e08c320270942, 0x6852178ee5995e7, 0x50a46719a692aeb, 0x4f26168521a09c2, 0x4866569646719e7, 0x509c66993c475a1, 0x3f11d401a1485c2, 0xbae6bc3100685bc,
  0x92a6b91a67b2b2b, 0x8964692ae589646, 0x71eca92aebcb82d, 0xb96256970691a67, 0x8a6cacaeebc3100, 0x8a6cabaf6cb9625, 0x71ecacbaaea3ac4, 0x7182750aaed9de7,
  0x696407018068625, 0x87d80612e599625, 0x61306a1a4671b0a, 0x9ae1f70180b1244, 0xb96256966771eeb, 0x912468a6ca686c4, 0x6852170a2571e40, 0xaba02d9e67a05e1,
  0xbae6bc330691b2e, 0xb2aebb962569608, 0xb2b2b402c4c1a46, 0xb2b6cb962569629, 0x8211baba8e40229, 0x50aae3f36779dc7, 0x401e3821a148602, 0x6852146dc2508fc,
  0x46cfc901003f11d, 0xa1a466f265895a5, 0x896679028168644, 0xbaf2ea3a4491a65, 0x71b6799de771e4a, 0xcbaae80942b9646, 0xcaeeb9af0cc2b0c, 0x919c6c2a4adb208,
  0x50ae5696aea39e3, 0x71e08c2a4a68602, 0xabaa378f6799de7, 0x6964671a08bae6b, 0x929a1a094278ee5, 0x701426964699de7, 0x19c475204851d
] (by decide +kernel)⟩

private theorem cert_3_3 : ValidRefute (initBoxes 3 3) :=
  leaf_232.down

private def init_3_4 : Vec32 Box := initBoxes 3 4

private def leaf_233 : PLift (ValidRefute init_3_4) :=
  ⟨refute_of_checkOps init_3_4 [
  0x99e888230ccb74e, 0xb2aebc328c0ca8c, 0x99e6ba332799e88, 0xc1a4699e6bc1a46, 0x99e88b2aeb0c66b, 0x91a6792a6bc1a46, 0x92aeb9aee589706, 0x8a64ab962591aca,
  0xb12258a6c489646, 0x509e3896eb03a29, 0x8940e8a6c4b2a02, 0x8964699eca0b542, 0xb122591a2992ae5, 0x91aa799dc7a2013, 0x99dc7da28869686, 0x7a2ae6968691aa7,
  0x91aa799dc7da288, 0xab9c0785a169686, 0x685c2695e771de8, 0x709c6c9e67b2aeb, 0x7094271b4c78521, 0xd3aae0694278521, 0x71b27da2887a34c, 0x99f4e985e1685c2,
  0x985a170b06919c6, 0x9962569706919c6, 0x685a5c1a86cada1, 0x99f2bd328c90180, 0xa234cb95a5c9ea7, 0xd3a86919c699f68, 0xa31a1b9625c9f2d, 0x99eeb60184c2b0c,
  0xcb74e9124692a1f, 0xbae6bd330ca336d, 0xc1a46719a699f2b, 0xcb74e475a1485c2, 0x69aca92aeb9af0c, 0x8a4fc48625695c6, 0x610db3f18040184, 0x3f0fa46cdb3fcdf,
  0x91b27a9e67a228c, 0x91b688224ad32e5, 0xc31e3db72dd3aae, 0xaba6b92f6d7a34c, 0x785c67a265919c6, 0x985a1a09c2895e8, 0x70b06919c6c9e67, 0xa19c6d3261785a1,
  0x68682b962569706, 0xb2a4acaeeb90180, 0x612e5895a5c9e67, 0xd328c90180686c4, 0x895a5a1a468a6ca, 0x87dc060184b9665, 0x919c6a9e67c2b6d, 0x6864461225c1a86,
  0x9aeae87e4060261, 0x79de88964699e88, 0x90261785a1a09c2, 0xc1a86919c6c9e67, 0xa232bd328ca8a65, 0x71b27a9e6779f68, 0xa332dd3aae78686, 0xa232b9af0c79de8,
  0xcae6bd330cc1a67, 0xdb72bd330cc1a67, 0xa22aedb74eabb4c, 0xdb74cc332799f68, 0xa1aa799eaea2e6b, 0xabb6d99e88d3288, 0x99e8cda288cb74e, 0x9af6dcb74cc3327,
  0xa2286a32ae
] (by decide +kernel)⟩

private theorem cert_3_4 : ValidRefute (initBoxes 3 4) :=
  leaf_233.down

private def init_4_0 : Vec32 Box := initBoxes 4 0

private def leaf_234 : PLift (ValidRefute init_4_0) :=
  ⟨refute_of_checkOps init_4_0 [
  0x613698a70abbace, 0x6970a92b2bbba44, 0x92b2bd324461225, 0x91184b9665895a5, 0x6970a92b4c67d80, 0xcae6b67d80b9665, 0xcae6bd32656970a, 0x895a58a6ee0af4c,
  0x87d9f602c491184, 0xb1244895a5da629, 0xbbaeeb9769bba40, 0x9962569629c2a4a, 0xcae6b67d80612e5, 0x6026569706a1b0a, 0xa9f2b9af4ca319f, 0xa32adc1a8671b27,
  0xa32adc9ea7caf4c, 0xd22ada9de7d234c, 0xd230acaf4c036a7, 0xcaf4cab5c0685a5, 0x785c279f4ca31e1, 0xc3327a9e6779e82, 0xcb682a1a46a234c, 0xc3265c9e67caeeb,
  0xd32ebbbae6dab0a, 0x985e171748c2b2b, 0xc1a8671b2bd32ad, 0xa234ca3241a09c2, 0x30ac332db9727
] (by decide +kernel)⟩

private theorem cert_4_0 : ValidRefute (initBoxes 4 0) :=
  leaf_234.down

private def init_4_1 : Vec32 Box := initBoxes 4 1

private def leaf_235 : PLift (ValidRefute init_4_1) :=
  ⟨refute_of_checkOps init_4_1 [
  0xdaa4a8ab2bc3aee, 0xd330e40184995a5, 0x995a5919c6cae6b, 0xa1a4671a6bd3100, 0x401a14866569706, 0xc1a8671b2b9adc0, 0xcaf4ca31c068521, 0xaf4ca3121a19c6,
  0x901a1b96256964a, 0x602e5895a5daa4a, 0x87d80612258aaee, 0xa1a4692b2bc3a2a, 0xa31c0401a1995a5, 0x799c6c9ea79af4c, 0x46dc068521c1a86, 0xa19c6c9ea7cae8c,
  0xd328c3f1c068521, 0x46d0078727a9f48, 0x822a7d2208d32ad, 0x7094278dc603963, 0x3f180785a148602, 0x475008094246d3c, 0xd2288822a34f0fc, 0x71b0c78d6399f2d,
  0x895a5dad3e50a46, 0x6130ebb91d68521, 0x8aa6b6f0fc60100, 0x9199b87e616864a, 0xa0a0279980611a5, 0x8226280aa378de7, 0xa22a3a1a88
] (by decide +kernel)⟩

private theorem cert_4_1 : ValidRefute (initBoxes 4 1) :=
  leaf_235.down

private def init_4_2 : Vec32 Box := initBoxes 4 2

private def leaf_236 : PLift (ValidRefute init_4_2) :=
  ⟨refute_of_checkOps init_4_2 [
  0xbae6b92f4ccbb0e, 0x485a5a19c6b2b6b, 0x71a6779f4ca332e, 0xa9e6779e8c48686, 0x485c250a8671b27, 0xc9ea779f4ca31e1, 0x79f4cab5e170942, 0x71a6b0b2ad50aa7,
  0xdae6b985c2c1a46, 0x92f0e68706919c6, 0xd332e601a169646, 0x70a8671aa799e6b, 0xd228cab47c78521, 0x70942c9ea781de7, 0x79f48d32ad4f1e1, 0x4749d785c250aa7,
  0xd13c1f12180aad, 0x79ecabae6b92f0e, 0x50a256968671a67, 0x9ae4b9018068521, 0x486c4895a571aa7, 0x87e4070180401a1, 0x695c68a53c3f11d, 0x985e1486c461225,
  0x8a53c3f21f60100, 0x60100a094291184, 0x6f13c3f1dd4759f, 0xa0942696a779d9b, 0x6f11d7026168521, 0xab28ccb9c699e88, 0x99e0779e888226b, 0x50922a1a4671aa7,
  0x8224068521405c2, 0x5749d6856369607, 0x25c784f9633f07c, 0x25c783f07c4749d, 0x3f07c2752150807, 0x3d89715c7846c5b, 0x508571e05b1f09d, 0x16c7c2750048501,
  0x25c571e0fa46cdb, 0x571e05b1f09d
] (by decide +kernel)⟩

private theorem cert_4_2 : ValidRefute (initBoxes 4 2) :=
  leaf_236.down

private def init_4_3 : Vec32 Box := initBoxes 4 3

private def leaf_237 : PLift (ValidRefute init_4_3) :=
  ⟨refute_of_checkOps init_4_3 [
  0xdb30ca326cd3b2e, 0x509c6a9de7b2aeb, 0xa9de7a2208ab74e, 0x79f48a2208ab542, 0xab602509e358ea7, 0x8220278d63d2208, 0xa2208a334e05163, 0x8094278d63a9de7,
  0x58e085749d4f8be, 0x58d5d2753e2f942, 0x79e88a326c060be, 0x7094278e4671aa7, 0x78d63719e782202, 0x7195d27661685c2, 0x2f9e16852170a46, 0x2655d276025093e,
  0x2e11d2753e2f963, 0x79e08a300d264be, 0x4f9e1485c250963, 0x1e13c1f1dd4749d, 0x4749d485c2509e7, 0x79e8c9b0571e07c, 0x91a61685c2919c6, 0x901c0686e5995a5,
  0x995a5c9a4671a4a, 0xcb9c69b1c0985a1, 0x92aebdb30ca326c, 0x919c6a9e6779e88, 0xd39c250ae5995a5, 0x99de792aeba326c, 0x50ae5995a5919c6, 0x70261785a1485c2,
  0x79e4aab55d47640, 0x70942995a5919c6, 0x985e168521a0a02, 0x79e086f11d4f9c0, 0xa228cd39c278dc6, 0xdb60278ea779f48, 0xa326cd3b2e78e08, 0x71aa779eebdb30c,
  0xcbb6d70b48b2a46, 0x719e7baf0ca326c, 0x685c2696ca92a46, 0x895a5919c6985e1, 0x70180685c2b9665, 0x895a591aca92a40, 0x87d80686c4612e5, 0x8a6ca
] (by decide +kernel)⟩

private theorem cert_4_3 : ValidRefute (initBoxes 4 3) :=
  leaf_237.down

private def init_4_4 : Vec32 Box := initBoxes 4 4

private def leaf_238 : PLift (ValidRefute init_4_4) :=
  ⟨refute_of_checkOps init_4_4 [
  0xc336dcb6ada374e, 0xc56379e08b2aeb, 0xd330ccb418b2aeb, 0xa368671a67cae6b, 0x71a6779e6bd336d, 0x4de7a374e78686, 0xa2208ab42e509e7, 0x79e08809e358e67,
  0xd220250aa378d63, 0xcb608d3b6dcb6ad, 0xdb72dab748a8d63, 0x9af0c9af2dc334e, 0x50b0699de7a19c6, 0x70a86719e39ae02, 0x50b06719e199de7, 0x786a378e6b809c2,
  0x50a8671b488215d, 0xab68d4fa82809c2, 0x786a378d6379f6d, 0x7fa02d2208d395d, 0x822ada3419a8ead, 0x79e08809e358e67, 0x9ac178094278d63, 0xa1a4671a6779e08,
  0x99de7bae6b50b06, 0x50963c1a86919c6, 0x92aeb9ade1485c2, 0xb9686919c699de7, 0x275e14860270942, 0x70942b964671a4a, 0x1f11d275e148602, 0x27521809429293c,
  0x71a080253c1f11d, 0xa0a02709e358e46, 0x5751d2753e2f921, 0x70963b95e74f07c, 0x4f8be985e168521, 0x9293c1f15d4749d, 0x4752180b06919c6, 0xbac971e13c1f15d,
  0x4f8be486a358ee5, 0x6f07c7755d4749d, 0x80a08928972e078, 0x7f8be985a148682, 0x918972e0782647c, 0x1e07c78d6369706, 0x2653e2f9c225cb8, 0x275a145d382e078,
  0x6f13c1f1dd5751d, 0x985a1a08971e159, 0xc1a462e15d7f8be, 0x995a5bad59264be, 0xa19c6c29381e1fe, 0x809c279d177755d, 0x4fa61785a148682, 0xc1a8691a676f1fe,
  0x985a1a09c2509e3, 0x71b4779e6b77640, 0x99e8d9868299646, 0x7094278d6371a08, 0x5751d4f921a0a02, 0x509e358de74f1dd, 0x4753e78521a09c2, 0xa0942d1de74f1dd,
  0xcaeebc31e7a35dd, 0x509a579e08b2a4a, 0xcb412401a504563, 0xb9665a1a4671a67, 0xa19c679f0a929c2, 0xcaeeb785a1485a5, 0xa0a0270942695e7, 0xc2b4cc31c0401a1,
  0xbaf2dab68d78521, 0x92b4cc320250b2b, 0x78d6399de78230a, 0x6964671aebab55d, 0x4fa82809c250963, 0x58da599de78224a, 0x40261785a1485e3, 0x7195d4753e901c0,
  0x485c250963b95a5, 0x3f11d4fa40401a1, 0x9ac17cb5a59299b, 0xa1a4671a67c2aeb, 0x71a6779f2b9af06, 0x785a1b9706a1a46, 0x79f0a92aeb9af0c, 0xb95a5c1a4671a67,
  0xc324abae40685c2, 0xcb6add32cacaeeb, 0xab68d065638236d, 0x822ad0b96399e08, 0x99de768682709e3, 0x35a5905a1709e3, 0x87e4060241685c2, 0x8aa1fb12e5895a5,
  0x911848a70ab2a4a, 0x67d84696eb602c4, 0x60244612ca8aa1f, 0x6962987d9f901c0, 0x9ae4a90241912e5, 0x905a1709c571a67, 0x686e5695c6a0661, 0x715a5c2a6a92a40,
  0xbae6ba0661906e5, 0xc1a8671a67c2a4a, 0x70261785a1715a5, 0x58c0f709c699e6b, 0xb12290a8be028be, 0x99e6b09e4699c2d, 0x92a40686e5919c6, 0xb2aebb9646c2aca,
  0x70ae591a6771e6b, 0xc2a4a1f1e168521, 0x9010068602509a5, 0xa8ee5696eb9acfc, 0x91a08c291b16d00, 0x9295d58ee5bad3c, 0x4011d275a54f8be, 0x78541484fc1f1c0,
  0x8094215d9b46c5b, 0x4f07c5751d275c0, 0x2f9e1485631d9bc, 0x1e07c5751d2753e, 0x4f8be2794225cb8, 0xa35171e0991f11d, 0x99de7a0a0278de7, 0xbae6bc332da3433,
  0x92a6ba0a4699de7, 0xc2a4ab95a591a67, 0x91a2abae6b401a5, 0x696ebc2a4ab9625, 0x401a5911c04022a, 0x71d00685c2035c0, 0xab68dd39a171a67, 0x78e4699de78226b,
  0x91a6779e8da09c2, 0x92a619068270ae5, 0x7170671a6771e6a, 0x912258aa6b985c2, 0x49e3809e7a1a65, 0xa19e79ae6c91a67, 0x79e8278de7809e3, 0xc1a8699e82a1a67,
  0x9af06a1a4699e6b, 0x9af06a1a4699667, 0x4fb6dd1e8699667, 0x8094278d637f95d, 0x822a358dfe5753e, 0x70942489e358dfe, 0x696416866779e82, 0x929008094248ae5,
  0x9acfc475e358f0a, 0x3f13e70922715a5, 0x905e1685c646d3c, 0x3f11d90100a0661, 0x685c2715a571a67, 0x68682709e382100, 0x35a5905c299de7, 0x87e4060241685c2,
  0x8aa1fb12e5895a5, 0x911848a70ab2a4a, 0x67d84696eb602c4, 0x60244612ca8aa1f, 0x6962987d9f901c0, 0x9ae4a90241912e5, 0x905a1709c571a67, 0x686e5695c6a0661,
  0x715a5c2a6a92a40, 0xbae6ba0661906e5, 0xc1a8671a67c2a4a, 0x70261785a1715a5, 0xcb74e709c699e6b, 0xb2a4ab966591a4a, 0xbaee59968691b0a, 0x99ee9c2aca92b2b,
  0xa374ebaf0cb9726, 0x919c699e6bc332d, 0x99de7bae6bc1a86, 0x78521c1a86919c6, 0x919c679e4abae6b, 0x929e14860270942, 0x78521809c2919c6, 0x719e7c328d03e02,
  0xa0a027094278d63, 0xbad3c5751d4f921, 0x809c2509e358de7, 0x4f15d4753e98521, 0x485c250963c19c6, 0xbad3c5751d4f9e1, 0x4f9635752180942, 0xa09c2509bc7751d,
  0x71a676f11d98521, 0xc1b2bbae6b98706, 0x79e08c328dbaf0c, 0x809c2a8e8378dc6, 0x79e08bae6168682, 0x709e3c1a4671a67, 0xa364abae4b901a1, 0x9aee58970691a67,
  0xb962591aca92aeb, 0x896468a6ca92ac4, 0xa1a6704e258a6c4, 0xd1e67d3b6da3747, 0xdb747d3a86db68d, 0x69b4799e4abae8d, 0x99e8d60225a1a46, 0xc318061225919a6,
  0x4870671a67cae6b, 0x485c6caeeb9af0c, 0x79e08cb6ada374c, 0x9ad63c1a8691a67, 0x71b4cc31e7caeeb, 0x82121baf2dab68d, 0x58f06a1a4699de7, 0xd330c79f2bbae6b,
  0x78521baeada35c6, 0x919a699de782261, 0x719e7809c250a86, 0x809c250aa378d63, 0x719a68226178521, 0x4753e4860258e46, 0x4753e506a3b94fc, 0x576089293c3f15d,
  0x3f11d4013e58da5, 0x919a6982406019b, 0x401a59299fb95a5
] (by decide +kernel)⟩

private theorem cert_4_4 : ValidRefute (initBoxes 4 4) :=
  leaf_238.down

private theorem all_certs (a0 b0 : Fin 5) : ValidRefute (initBoxes a0.val b0.val) := by
  fin_cases a0 <;> fin_cases b0

  · exact cert_0_0
  · exact cert_0_1
  · exact cert_0_2
  · exact cert_0_3
  · exact cert_0_4
  · exact cert_1_0
  · exact cert_1_1
  · exact cert_1_2
  · exact cert_1_3
  · exact cert_1_4
  · exact cert_2_0
  · exact cert_2_1
  · exact cert_2_2
  · exact cert_2_3
  · exact cert_2_4
  · exact cert_3_0
  · exact cert_3_1
  · exact cert_3_2
  · exact cert_3_3
  · exact cert_3_4
  · exact cert_4_0
  · exact cert_4_1
  · exact cert_4_2
  · exact cert_4_3
  · exact cert_4_4

private theorem orient0_false (a0 b0 : Fin 5) (P : Fin 26 → Nat × Nat)
    (hsep : Sep P)
    (hcell : ∀ a b : Fin 5, InBox (P ⟨a.val * 5 + b.val, by omega⟩) (cellBox a.val b.val))
    (hbl : (P ⟨a0.val * 5 + b0.val, by omega⟩).1 ≤ (cellBox a0.val b0.val).x1 - 24 ∧
           (P ⟨a0.val * 5 + b0.val, by omega⟩).2 ≤ (cellBox a0.val b0.val).y1 - 22)
    (htr : (cellBox a0.val b0.val).x0 + 24 ≤ (P ⟨25, by omega⟩).1 ∧
           (P ⟨25, by omega⟩).1 ≤ (cellBox a0.val b0.val).x1 ∧
           (cellBox a0.val b0.val).y0 + 22 ≤ (P ⟨25, by omega⟩).2 ∧
           (P ⟨25, by omega⟩).2 ≤ (cellBox a0.val b0.val).y1) : False := by
  apply all_certs a0 b0 P hsep
  intro k
  unfold initBoxes
  rw [get32_initVec32 _ k.val (by omega)]
  by_cases h1 : k.val = a0.val * 5 + b0.val
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    have h0 := hcell a0 b0
    have hk : k = ⟨a0.val * 5 + b0.val, by omega⟩ := Fin.ext h1
    rw [hk]
    exact ⟨h0.1, hbl.1, h0.2.2.1, hbl.2⟩
  · by_cases h2 : k.val = 25
    · have hne : (k.val == a0.val * 5 + b0.val) = false := beq_false_of_ne h1
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      simp only [h2, beq_self_eq_true, ↓reduceIte]
      have hk : k = ⟨25, by omega⟩ := Fin.ext h2
      rw [hk]
      exact htr
    · have hne1 : (k.val == a0.val * 5 + b0.val) = false := beq_false_of_ne h1
      have hne2 : (k.val == 25) = false := beq_false_of_ne h2
      have hlt : k.val < 25 := by omega
      simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte, hlt]
      have h0 := hcell ⟨k.val / 5, by omega⟩ ⟨k.val % 5, by omega⟩
      have hidx : k.val / 5 * 5 + k.val % 5 = k.val := by omega
      have hk : (⟨k.val / 5 * 5 + k.val % 5, by omega⟩ : Fin 26) = k := Fin.ext hidx
      rw [hk] at h0
      exact h0

private theorem cellBox_of_div {p : Fin 161 × Fin 160} {a b : Fin 5}
    (ha : p.1.val / 33 = a.val) (hb : p.2.val / 32 = b.val) :
    InBox (p.1.val, p.2.val) (cellBox a.val b.val) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold InBox cellBox
  dsimp only
  omega

private theorem width_refl (a b : Nat) (ha : a < 160) (hb : b < 160) :
    width (159 - a) (159 - b) = width a b := by
  unfold width; omega

end OMA.P_oeis_a084617_R2_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a084617_R2_H1_R1_H1_R1.H1 := by
  classical
  open OMA.P_oeis_a084617_R2_H1_R1_H1_R1_H1 in
  intro s hcand hhits hcrowd
  rcases hcand with ⟨hcard, _, _, hdiag⟩
  choose w hw_mem hw_x hw_y using hhits
  let f : Fin 5 × Fin 5 → Fin 161 × Fin 160 := fun ab => w ab.1 ab.2
  have hf_inj : Function.Injective f := by
    rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
    have hx : a1.val = a2.val := by
      rw [← hw_x a1 b1, ← hw_x a2 b2]
      exact congrArg (fun p : Fin 161 × Fin 160 => p.1.val / 33) heq
    have hy : b1.val = b2.val := by
      rw [← hw_y a1 b1, ← hw_y a2 b2]
      exact congrArg (fun p : Fin 161 × Fin 160 => p.2.val / 32) heq
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  let W : Finset (Fin 161 × Fin 160) := Finset.univ.image f
  have hW_sub : W ⊆ s := by
    intro p hp
    obtain ⟨ab, _, rfl⟩ := Finset.mem_image.mp hp
    exact hw_mem ab.1 ab.2
  have hW_card : W.card = 25 := by
    rw [Finset.card_image_of_injective _ hf_inj]
    decide
  have hdiff_pos : 0 < (s \ W).card := by
    rw [Finset.card_sdiff_of_subset hW_sub, hcard, hW_card]
    decide
  obtain ⟨e, he⟩ := Finset.card_pos.mp hdiff_pos
  have he_mem : e ∈ s := (Finset.mem_sdiff.mp he).1
  have he_notW : e ∉ W := (Finset.mem_sdiff.mp he).2
  let a0 : Fin 5 := ⟨e.1.val / 33, by have := e.1.isLt; omega⟩
  let b0 : Fin 5 := ⟨e.2.val / 32, by have := e.2.isLt; omega⟩
  let p0 : Fin 161 × Fin 160 := w a0 b0
  have hp0_mem : p0 ∈ s := hw_mem a0 b0
  have hne_ep : e ≠ p0 := by
    intro h
    apply he_notW
    rw [h]
    exact Finset.mem_image.mpr ⟨(a0, b0), Finset.mem_univ _, rfl⟩
  have hdiag_ep := hdiag p0 hp0_mem e he_mem (Ne.symm hne_ep) (hw_x a0 b0) (hw_y a0 b0)
  have hwid_x : 25 ≤ width p0.1.val e.1.val := hdiag_ep.1
  have hwid_y : 23 ≤ width p0.2.val e.2.val := hdiag_ep.2
  have hp0_box := cellBox_of_div (hw_x a0 b0) (hw_y a0 b0)
  have he_box : InBox (e.1.val, e.2.val) (cellBox a0.val b0.val) :=
    cellBox_of_div (a := a0) (b := b0) rfl rfl
  have hsep_of_pair : ∀ (a b : Fin 161 × Fin 160), a ∈ s → b ∈ s → a ≠ b →
      1600 < width a.1.val b.1.val * width a.1.val b.1.val +
             width a.2.val b.2.val * width a.2.val b.2.val := by
    intro a b ha hb hab
    have h := hcrowd a ha b hb hab
    simpa only [sq, width] using h
  have hneq_x : p0.1.val < e.1.val ∨ e.1.val < p0.1.val := by unfold width at hwid_x; omega
  have hneq_y : p0.2.val < e.2.val ∨ e.2.val < p0.2.val := by unfold width at hwid_y; omega
  let basePts : Fin 26 → Fin 161 × Fin 160 := fun k =>
    if h : k.val < 25 then w ⟨k.val / 5, by omega⟩ ⟨k.val % 5, by omega⟩ else e
  have hbase_mem : ∀ k : Fin 26, basePts k ∈ s := by
    intro k
    dsimp only [basePts]
    split_ifs with hk
    · exact hw_mem _ _
    · exact he_mem
  have hbase_inj : Function.Injective basePts := by
    intro i j hij
    dsimp only [basePts] at hij
    split_ifs at hij with hi hj
    · have hf_eq : f (⟨i.val / 5, by omega⟩, ⟨i.val % 5, by omega⟩) =
                   f (⟨j.val / 5, by omega⟩, ⟨j.val % 5, by omega⟩) := hij
      have := hf_inj hf_eq
      have h1 : i.val / 5 = j.val / 5 := congrArg (fun ab : Fin 5 × Fin 5 => ab.1.val) this
      have h2 : i.val % 5 = j.val % 5 := congrArg (fun ab : Fin 5 × Fin 5 => ab.2.val) this
      exact Fin.ext (by omega)
    · exfalso; apply he_notW; rw [← hij]
      exact Finset.mem_image.mpr ⟨(⟨i.val / 5, by omega⟩, ⟨i.val % 5, by omega⟩), Finset.mem_univ _, rfl⟩
    · exfalso; apply he_notW; rw [hij]
      exact Finset.mem_image.mpr ⟨(⟨j.val / 5, by omega⟩, ⟨j.val % 5, by omega⟩), Finset.mem_univ _, rfl⟩
    · exact Fin.ext (by omega)
  let i0 : Fin 26 := ⟨a0.val * 5 + b0.val, by omega⟩
  let i25 : Fin 26 := ⟨25, by omega⟩
  have hbase_i0 : basePts i0 = p0 := by
    dsimp only [basePts, i0]
    have ha0 := a0.isLt; have hb0 := b0.isLt
    have hlt : a0.val * 5 + b0.val < 25 := by omega
    rw [dif_pos hlt]
    have h1 : (⟨(a0.val * 5 + b0.val) / 5, by omega⟩ : Fin 5) = a0 := Fin.ext (by dsimp only; omega)
    have h2 : (⟨(a0.val * 5 + b0.val) % 5, by omega⟩ : Fin 5) = b0 := Fin.ext (by dsimp only; omega)
    rw [h1, h2]
  have hbase_i25 : basePts i25 = e := by
    dsimp only [basePts, i25]
    rw [dif_neg (by omega)]
  have finish_orient0 : ∀ (sw : Bool),
      let P0 (k : Fin 26) : Fin 161 × Fin 160 :=
        if sw then basePts (Equiv.swap i0 i25 k) else basePts k
      (P0 i0).1.val ≤ (cellBox a0.val b0.val).x1 - 24 →
      (P0 i0).2.val ≤ (cellBox a0.val b0.val).y1 - 22 →
      (cellBox a0.val b0.val).x0 + 24 ≤ (P0 i25).1.val →
      (cellBox a0.val b0.val).y0 + 22 ≤ (P0 i25).2.val → False := by
    intro sw P0 hblx hbly htrx htry
    apply orient0_false a0 b0 (fun k => ((P0 k).1.val, (P0 k).2.val))
    · intro i j hij
      apply hsep_of_pair (P0 i) (P0 j)
      · dsimp only [P0]; split_ifs <;> exact hbase_mem _
      · dsimp only [P0]; split_ifs <;> exact hbase_mem _
      · intro h
        dsimp only [P0] at h
        split_ifs at h
        · exact hij ((Equiv.swap i0 i25).injective (hbase_inj h))
        · exact hij (hbase_inj h)
    · intro a b
      have ha_lt := a.isLt; have hb_lt := b.isLt
      let k : Fin 26 := ⟨a.val * 5 + b.val, by omega⟩
      by_cases hk : k = i0
      · rw [show (⟨a.val * 5 + b.val, by omega⟩ : Fin 26) = i0 from hk]
        have hab : a = a0 ∧ b = b0 := by
          have ha0 := a0.isLt; have hb0 := b0.isLt
          have hv : a.val * 5 + b.val = a0.val * 5 + b0.val := congrArg Fin.val hk
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        rw [hab.1, hab.2]
        dsimp only [P0]
        split_ifs
        · rw [Equiv.swap_apply_left, hbase_i25]; exact he_box
        · rw [hbase_i0]; exact hp0_box
      · have hkne : k ≠ i25 := by intro h; have := congrArg Fin.val h; dsimp only [k, i25] at this; omega
        have hP0k : P0 k = basePts k := by
          dsimp only [P0]; split_ifs
          · rw [Equiv.swap_apply_of_ne_of_ne hk hkne]
          · rfl
        change InBox ((P0 k).1.val, (P0 k).2.val) (cellBox a.val b.val)
        rw [hP0k]
        dsimp only [basePts, k]
        rw [dif_pos (by omega)]
        have ha : (⟨(a.val * 5 + b.val) / 5, by omega⟩ : Fin 5) = a := Fin.ext (by dsimp only; omega)
        have hb : (⟨(a.val * 5 + b.val) % 5, by omega⟩ : Fin 5) = b := Fin.ext (by dsimp only; omega)
        rw [ha, hb]
        exact cellBox_of_div (hw_x a b) (hw_y a b)
    · exact ⟨hblx, hbly⟩
    · have h25box : InBox ((P0 i25).1.val, (P0 i25).2.val) (cellBox a0.val b0.val) := by
        dsimp only [P0]; split_ifs
        · rw [Equiv.swap_apply_right, hbase_i0]; exact hp0_box
        · rw [hbase_i25]; exact he_box
      exact ⟨htrx, h25box.2.1, htry, h25box.2.2.2⟩
  let b0' : Fin 5 := ⟨4 - b0.val, by omega⟩
  have finish_orient1 : ∀ (sw : Bool),
      let P0 (k : Fin 26) : Fin 161 × Fin 160 :=
        if sw then basePts (Equiv.swap i0 i25 k) else basePts k
      (P0 i0).1.val ≤ (cellBox a0.val b0.val).x1 - 24 →
      (cellBox a0.val b0.val).y0 + 22 ≤ (P0 i0).2.val →
      (cellBox a0.val b0.val).x0 + 24 ≤ (P0 i25).1.val →
      (P0 i25).2.val ≤ (cellBox a0.val b0.val).y1 - 22 → False := by
    intro sw P0 htlx htly hbrx hbry
    let perm (k : Fin 26) : Fin 26 :=
      if h : k.val < 25 then ⟨(k.val / 5) * 5 + (4 - k.val % 5), by omega⟩ else i25
    have hperm_inj : Function.Injective perm := by
      intro i j hij
      dsimp only [perm] at hij
      split_ifs at hij with hi hj
      · have hv := congrArg Fin.val hij
        dsimp only at hv
        exact Fin.ext (by omega)
      · have hv := congrArg Fin.val hij; dsimp only [i25] at hv; omega
      · have hv := congrArg Fin.val hij; dsimp only [i25] at hv; omega
      · exact Fin.ext (by omega)
    let Q (k : Fin 26) : Nat × Nat := ((P0 (perm k)).1.val, 159 - (P0 (perm k)).2.val)
    have hperm_i0' : perm ⟨a0.val * 5 + b0'.val, by omega⟩ = i0 := by
      have ha0 := a0.isLt; have hb0 := b0.isLt
      dsimp only [perm, b0', i0]
      rw [dif_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    have hperm_i25 : perm i25 = i25 := by
      dsimp only [perm, i25]
      rw [dif_neg (by omega)]
    have hcell_refl : ∀ (q : Fin 161 × Fin 160) (a b : Fin 5),
        InBox (q.1.val, q.2.val) (cellBox a.val (4 - b.val)) →
        InBox (q.1.val, 159 - q.2.val) (cellBox a.val b.val) := by
      intro q a b hq
      have hb := b.isLt
      unfold InBox cellBox at hq ⊢
      dsimp only at hq ⊢
      omega
    apply orient0_false a0 b0' Q
    · intro i j hij
      have hne_p : P0 (perm i) ≠ P0 (perm j) := by
        intro h
        dsimp only [P0] at h
        split_ifs at h
        · exact hij (hperm_inj ((Equiv.swap i0 i25).injective (hbase_inj h)))
        · exact hij (hperm_inj (hbase_inj h))
      have hs := hsep_of_pair (P0 (perm i)) (P0 (perm j))
        (by dsimp only [P0]; split_ifs <;> exact hbase_mem _)
        (by dsimp only [P0]; split_ifs <;> exact hbase_mem _) hne_p
      dsimp only [Q]
      rw [width_refl (P0 (perm i)).2.val (P0 (perm j)).2.val (P0 (perm i)).2.isLt (P0 (perm j)).2.isLt]
      exact hs
    · intro a b
      have ha_lt := a.isLt; have hb_lt := b.isLt
      let k : Fin 26 := ⟨a.val * 5 + b.val, by omega⟩
      have hpk_val : perm k = ⟨a.val * 5 + (4 - b.val), by omega⟩ := by
        dsimp only [perm, k]
        rw [dif_pos (by omega)]
        exact Fin.ext (by dsimp only; omega)
      change InBox ((P0 (perm k)).1.val, 159 - (P0 (perm k)).2.val) (cellBox a.val b.val)
      apply hcell_refl
      by_cases hpk : perm k = i0
      · rw [hpk]
        have hab : a = a0 ∧ 4 - b.val = b0.val := by
          have ha0 := a0.isLt; have hb0 := b0.isLt
          have hv : (perm k).val = i0.val := congrArg Fin.val hpk
          rw [hpk_val] at hv
          dsimp only [i0] at hv
          exact ⟨Fin.ext (by omega), by omega⟩
        rw [hab.1, hab.2]
        dsimp only [P0]
        split_ifs
        · rw [Equiv.swap_apply_left, hbase_i25]; exact he_box
        · rw [hbase_i0]; exact hp0_box
      · have hpk25 : perm k ≠ i25 := by
          intro h; have hv := congrArg Fin.val h; rw [hpk_val] at hv; dsimp only [i25] at hv; omega
        have hP0pk : P0 (perm k) = basePts (perm k) := by
          dsimp only [P0]; split_ifs
          · rw [Equiv.swap_apply_of_ne_of_ne hpk hpk25]
          · rfl
        rw [hP0pk, hpk_val]
        dsimp only [basePts]
        rw [dif_pos (by omega)]
        have ha : (⟨(a.val * 5 + (4 - b.val)) / 5, by omega⟩ : Fin 5) = a := Fin.ext (by dsimp only; omega)
        have hb : (⟨(a.val * 5 + (4 - b.val)) % 5, by omega⟩ : Fin 5) = ⟨4 - b.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [ha, hb]
        exact cellBox_of_div (hw_x a ⟨4 - b.val, by omega⟩) (hw_y a ⟨4 - b.val, by omega⟩)
    · dsimp only [Q]
      rw [hperm_i0']
      have hb0 := b0.isLt
      unfold cellBox at htlx htly ⊢; dsimp only [b0'] at htlx htly ⊢
      omega
    · dsimp only [Q]
      rw [hperm_i25]
      have hb0 := b0.isLt
      have h25box : InBox ((P0 i25).1.val, (P0 i25).2.val) (cellBox a0.val b0.val) := by
        dsimp only [P0]; split_ifs
        · rw [Equiv.swap_apply_right, hbase_i0]; exact hp0_box
        · rw [hbase_i25]; exact he_box
      unfold InBox at h25box
      unfold cellBox at h25box hbrx hbry ⊢; dsimp only [b0'] at h25box hbrx hbry ⊢
      omega
  have ha0_lt := a0.isLt; have hb0_lt := b0.isLt
  have hp0_bx : InBox (p0.1.val, p0.2.val) (cellBox a0.val b0.val) := hp0_box
  have he_bx : InBox (e.1.val, e.2.val) (cellBox a0.val b0.val) := he_box
  unfold InBox cellBox at hp0_bx he_bx; dsimp only at hp0_bx he_bx
  have hwx : 25 ≤ p0.1.val - e.1.val + (e.1.val - p0.1.val) + 1 := hwid_x
  have hwy : 23 ≤ p0.2.val - e.2.val + (e.2.val - p0.2.val) + 1 := hwid_y
  rcases hneq_x with hxlt | hxgt <;> rcases hneq_y with hylt | hygt
  · apply finish_orient0 false
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i25]; unfold cellBox; dsimp only; omega
  · apply finish_orient1 false
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_neg Bool.false_ne_true, hbase_i25]; unfold cellBox; dsimp only; omega
  · apply finish_orient1 true
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_left, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_left, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_right, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_right, hbase_i0]; unfold cellBox; dsimp only; omega
  · apply finish_orient0 true
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_left, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_left, hbase_i25]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_right, hbase_i0]; unfold cellBox; dsimp only; omega
    · dsimp only; rw [if_pos rfl, Equiv.swap_apply_right, hbase_i0]; unfold cellBox; dsimp only; omega

