import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R1

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R1.H1.R1
-- Credit: @iKzN

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H1_R1

open Finset
open OMA.S_minc_integer_regular_minimum_permanent (IsLineRegular)

private theorem two_cols {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℕ)
    (x y : Fin n) (hxy : x ≠ y)
    (same : ∀ i j, j ≠ x → j ≠ y → Y i j = X i j) :
    Y.permanent =
      ∑ a, Y a x * ∑ b, Y b y * ∑ p : Equiv.Perm (Fin n),
        if p x = a ∧ p y = b then ∏ z ∈ (univ.erase x).erase y, X (p z) z else 0 := by
  let T (p : Equiv.Perm (Fin n)) := ∏ j, Y (p j) j
  have one (p : Equiv.Perm (Fin n)) : T p = Y (p x) x * (Y (p y) y *
      ∏ j ∈ (univ.erase x).erase y, X (p j) j) := by
    have eq : (∏ j ∈ (univ.erase x).erase y, X (p j) j) =
        ∏ j ∈ (univ.erase x).erase y, Y (p j) j := by
      exact prod_congr rfl fun j hj => (same _ j (mem_erase.mp
        (mem_erase.mp hj).2).1 (mem_erase.mp hj).1).symm
    rw [eq, mul_prod_erase _ (fun j => Y (p j) j)
        (mem_erase.mpr ⟨hxy.symm, mem_univ _⟩),
      mul_prod_erase _ (fun j => Y (p j) j) (mem_univ x)]
  have split : Y.permanent = ∑ a, ∑ b, ∑ p : Equiv.Perm (Fin n),
      if p x = a ∧ p y = b then T p else 0 := by
    simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Equiv.Perm (Fin n))))]
    unfold Matrix.permanent
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p x)]
    · simp [T]
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  rw [split]
  simp only [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  split
  · rename_i h; rw [one p, h.1, h.2]
  · simp

private theorem realize {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℕ)
    (hX : IsLineRegular n k X) (x y : Fin n) (hxy : x ≠ y)
    (A B : Fin n → ℕ) (ha : ∑ i, A i = k) (hb : ∑ i, B i = k)
    (h : ∀ i, A i + B i = X i x + X i y) :
    ∃ Y, IsLineRegular n k Y ∧ (∀ i, Y i x = A i) ∧ (∀ i, Y i y = B i) ∧
      ∀ i j, j ≠ x → j ≠ y → Y i j = X i j := by
  let Y : Matrix (Fin n) (Fin n) ℕ := fun i j =>
    if j = x then A i else if j = y then B i else X i j
  have ex (i) : Y i x = A i := by simp [Y]
  have ey (i) : Y i y = B i := by simp [Y,hxy.symm]
  have same (i j) (hx : j ≠ x) (hy : j ≠ y) : Y i j = X i j := by simp [Y,hx,hy]
  refine ⟨Y, ⟨?_, ?_⟩, ex, ey, same⟩
  · intro i
    have eq : ∑ j ∈ (univ.erase x).erase y, Y i j =
        ∑ j ∈ (univ.erase x).erase y, X i j := by
      exact sum_congr rfl fun j hj => same _ _ (mem_erase.mp (mem_erase.mp hj).2).1
        (mem_erase.mp hj).1
    have mem : y ∈ (univ : Finset (Fin n)).erase x := mem_erase.mpr ⟨hxy.symm,mem_univ _⟩
    rw [← hX.1 i, ← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (X i) (mem_univ x),
      ← sum_erase_add _ _ mem, ← sum_erase_add _ (X i) mem, eq, ex, ey]
    have := h i
    omega
  · intro j
    by_cases e : j = x
    · simpa only [e, ex] using ha
    by_cases f : j = y
    · simpa only [f, ey] using hb
    simpa only [fun i => same i j e f] using hX.2 j

/-- Repartition two equal masses into two equal parts, retaining an arbitrary
fixed part on each side. A strict comparison for one repartition suffices for
a strict comparison of the mean. This lemma only uses nonnegative costs. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (C : Fin n → Fin n → ℕ) (f g a b : Fin n → ℕ) (P : ℕ),
    0 < r → (∑ i, a i) = r → (∑ i, b i) = r →
    let q (v w : Fin n → ℕ) := ∑ i, v i * ∑ j, w j * C i j
    let d := a + b
    (∀ v w : Fin n → ℕ, (∑ i, v i) = r → (∑ i, w i) = r → v + w = d →
      P ≤ q (f + v) (g + w)) →
    P < q (f + a) (g + b) →
    (2*r - 1) * (2*P) <
      (2*r - 1) * (2*q f g + q f d + q d g) + r*q d d

/-- At a global minimum with maximum entry two, find a repair of a double
entry and parts of its two resulting columns whose balanced redistribution
has mean permanent at most the original. This test uses just the minor table
for the two chosen columns. The fixed parts need not agree. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℕ,
    IsLineRegular n k X →
    (∀ Y, IsLineRegular n k Y → X.permanent ≤ Y.permanent) →
    (∀ i j, X i j ≤ 2) → (∃ i j, 2 ≤ X i j) →
    ∃ i x y j, 2 ≤ X i x ∧ X i y = 0 ∧ X j x < X j y ∧
      let A (t : Fin n) := if t = i then X t x - 1 else if t = j then X t x + 1 else X t x
      let B (t : Fin n) := if t = i then X t y + 1 else if t = j then X t y - 1 else X t y
      let C (s t : Fin n) := ∑ p : Equiv.Perm (Fin n),
        if p x = s ∧ p y = t then ∏ z ∈ (univ.erase x).erase y, X (p z) z else 0
      let q (v w : Fin n → ℕ) := ∑ s, v s * ∑ t, w t * C s t
      ∃ (r : ℕ) (f g a b : Fin n → ℕ), 0 < r ∧ (∑ t, a t) = r ∧ (∑ t, b t) = r ∧
        f + a = A ∧ g + b = B ∧
        let d := a + b
        (2*r - 1) * (2*q f g + q f d + q d g) + r*q d d ≤
          (2*r - 1) * (2*X.permanent)

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1.H1 := by
  intro avg find n k hk hn X reg minimum cap peak strict
  obtain ⟨i,x,y,j,hix,hiy,hj,h⟩ := find n k hk hn X reg minimum cap peak
  have hij : i ≠ j := by rintro rfl; omega
  have hxy : x ≠ y := by rintro rfl; omega
  let A (t : Fin n) := if t = i then X t x - 1 else if t = j then X t x + 1 else X t x
  let B (t : Fin n) := if t = i then X t y + 1 else if t = j then X t y - 1 else X t y
  let C (s t : Fin n) := ∑ p : Equiv.Perm (Fin n),
    if p x = s ∧ p y = t then ∏ z ∈ (univ.erase x).erase y, X (p z) z else 0
  let q (v w : Fin n → ℕ) := ∑ s, v s * ∑ t, w t * C s t
  obtain ⟨r,f,g,a,b,hr,ha,hb,hA,hB,le⟩ := h
  change f + a = A at hA
  change g + b = B at hB
  have sa : ∑ t, A t = k := by
    have e : (∑ t, (A t + (if t = i then 1 else 0))) =
        ∑ t, (X t x + (if t = j then 1 else 0)) := by
      apply sum_congr rfl
      intro t _
      dsimp [A]
      by_cases hi : t = i
      · subst t; simp [hij]; omega
      · simp [hi]
        split <;> omega
    simpa [sum_add_distrib, reg.2] using e
  have sb : ∑ t, B t = k := by
    have e : (∑ t, (B t + (if t = j then 1 else 0))) =
        ∑ t, (X t y + (if t = i then 1 else 0)) := by
      apply sum_congr rfl
      intro t _
      by_cases hi : t = i
      · subst t; simp [B,hij]
      by_cases he : t = j
      · subst t; simp [B,hij.symm]; omega
      · simp [B,hi,he]
    simpa [sum_add_distrib, reg.2] using e
  have row (t) : A t + B t = X t x + X t y := by
    by_cases hi : t = i
    · subst t; simp [A,B]; omega
    by_cases he : t = j
    · subst t; simp [A,B,hij.symm]; omega
    · simp [A,B,hi,he]
  have low (v w : Fin n → ℕ) (hv : (∑ t, v t) = r) (hw : (∑ t, w t) = r)
      (hd : v + w = a + b) : X.permanent ≤ q (f+v) (g+w) := by
    have sv : ∑ t, (f+v) t = k := by
      rw [← hA] at sa
      simpa only [Pi.add_apply, sum_add_distrib, hv, ha] using sa
    have sw : ∑ t, (g+w) t = k := by
      rw [← hB] at sb
      simpa only [Pi.add_apply, sum_add_distrib, hw, hb] using sb
    have rr (t) : (f+v) t + (g+w) t = X t x + X t y := by
      rw [← row t, ← hA, ← hB]
      have ht := congrFun hd t
      simp only [Pi.add_apply] at ht ⊢
      omega
    obtain ⟨Y,hY,e1,e2,e3⟩ := realize X reg x y hxy _ _ sv sw rr
    have m := minimum Y hY
    rw [two_cols X Y x y hxy e3] at m
    simp only [e1,e2] at m
    exact m
  have up : X.permanent < q (f+a) (g+b) := by
    rw [hA, hB]
    let Y : Matrix (Fin n) (Fin n) ℕ := fun t z =>
      if t = i then (if z = x then X t z - 1 else if z = y then X t z + 1 else X t z)
      else if t = j then (if z = x then X t z + 1 else if z = y then X t z - 1 else X t z)
      else X t z
    have inc : X.permanent < Y.permanent := ((strict i x hix).2 y hiy).2 j hj
    have sx (t) : Y t x = A t := by simp [Y,A]
    have sy (t) : Y t y = B t := by simp [Y,B,hxy.symm]
    have same (t z) (h1 : z ≠ x) (h2 : z ≠ y) : Y t z = X t z := by simp [Y,h1,h2]
    rw [two_cols X Y x y hxy same] at inc
    simp only [sx,sy] at inc
    exact inc
  exact (not_le_of_gt (avg n r C f g a b _ hr ha hb low up)) le

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H1_R1
