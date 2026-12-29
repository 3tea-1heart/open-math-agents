import OMAReductions.R_minc_integer_regular_minimum_permanent_R2_H2_R1

-- Reduction minc-integer-regular-minimum-permanent.R2.H2.R1.H2.R1
-- Credit: @iKzN

namespace OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1

open Finset
open OMA.S_minc_integer_regular_minimum_permanent (IsLineRegular)

private theorem outside {n k : ℕ} (f : Fin n → ℕ) (s : ∑ r, f r = k)
    (x t : Fin n) (hx : t ≠ x) : f t + f x ≤ k := by
  have b := single_le_sum (f := f) (s := univ.erase x) (fun r _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hx,mem_univ t⟩)
  rw [← s, ← sum_erase_add _ f (mem_univ x)]
  omega

private theorem thin {n k : ℕ} (f : Fin n → ℕ) (s : ∑ r, f r = k)
    (x u t : Fin n) (hx : f x + 1 = k) (ux : u ≠ x) (hu : 0 < f u)
    (tx : t ≠ x) (ht : 0 < f t) : t = u ∧ f t = 1 := by
  have := outside f s x t tx
  suffices t = u by exact ⟨this, by omega⟩
  by_contra tu
  have mem : u ∈ univ.erase x := mem_erase.mpr ⟨ux, mem_univ _⟩
  have b := single_le_sum (f := f) (s := (univ.erase x).erase u)
    (fun r _ => Nat.zero_le _)
    (mem_erase.mpr ⟨tu,mem_erase.mpr ⟨tx,mem_univ t⟩⟩)
  rw [← sum_erase_add _ f (mem_univ x), ← sum_erase_add _ f mem] at s
  omega

/-- A strictly uphill repair forces opposite comparisons outside the
rectangle, with a matching of the remaining rows and columns. No regularity
or minimality is needed for this implication. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) ℕ) (i x y j : Fin n),
    2 ≤ X i x → X i y = 0 → X j x < X j y →
    let Y : Matrix (Fin n) (Fin n) ℕ := fun r c =>
      if r = i then (if c = x then X r c - 1 else if c = y then X r c + 1 else X r c)
      else if r = j then (if c = x then X r c + 1 else if c = y then X r c - 1 else X r c)
      else X r c
    X.permanent < Y.permanent →
    ∃ (u z : Fin n) (p : Equiv.Perm (Fin n)), u ≠ i ∧ u ≠ j ∧ z ≠ x ∧ z ≠ y ∧
      p x = i ∧ p y = u ∧ p z = j ∧ (∀ c, c ≠ x → c ≠ y → c ≠ z → 0 < X (p c) c) ∧
      ((X u x < X u y ∧ X j z < X i z) ∨ (X u y < X u x ∧ X i z < X j z))

/-- Search only below k, with a matching witnessing opposite comparisons
for every candidate repair. At a (k-1)-entry the next condition forbids a
positive six-cycle through it (j distinct from u), and bounds the repeated
row case j = u as well. -/
def H2 : Prop :=
  ∀ n k : ℕ, 4 ≤ k → k ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℕ,
    IsLineRegular n k X →
    (∀ Y, IsLineRegular n k Y → X.permanent ≤ Y.permanent) →
    (∃ i x, 3 ≤ X i x) → (∀ i x, X i x < k) →
    (∀ i x u z j y, X i x + 1 = k → u ≠ i → z ≠ x → j ≠ i → y ≠ x → y ≠ z →
      0 < X u x → 0 < X i z → 0 < X j z → 0 < X u y → X j y = 0 ∨ (j = u ∧ X j y = 1)) →
    (∀ i x y j, 2 ≤ X i x → X i y = 0 → X j x < X j y →
      ∃ (u z : Fin n) (p : Equiv.Perm (Fin n)), u ≠ i ∧ u ≠ j ∧ z ≠ x ∧ z ≠ y ∧
        p x = i ∧ p y = u ∧ p z = j ∧ (∀ c, c ≠ x → c ≠ y → c ≠ z → 0 < X (p c) c) ∧
        ((X u x < X u y ∧ X j z < X i z) ∨ (X u y < X u x ∧ X i z < X j z))) →
    ∃ i x y j, 2 ≤ X i x ∧ X i y = 0 ∧ X j x < X j y ∧
      let Y : Matrix (Fin n) (Fin n) ℕ := fun r c =>
        if r = i then (if c = x then X r c - 1 else if c = y then X r c + 1 else X r c)
        else if r = j then (if c = x then X r c + 1 else if c = y then X r c - 1 else X r c)
        else X r c
      Y.permanent ≤ X.permanent

theorem main : H1 → H2 → OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1.H2 := by
  intro obstruction find n k hk hn X reg minimum peak strict
  have matching (i x y j) (hi : 2 ≤ X i x) (hy : X i y = 0) (hj : X j x < X j y) :=
    obstruction n X i x y j hi hy hj (((strict i x hi).2 y hy).2 j hj)
  have cap (i x) : X i x < k := by
    by_contra! h
    have hi : 2 ≤ X i x := by omega
    obtain ⟨y,hy⟩ := (strict i x hi).1
    obtain ⟨j,hj⟩ := ((strict i x hi).2 y hy).1
    obtain ⟨u,z,_,ui,_,zx,_,_,_,_,_,bad⟩ := matching i x y j hi hy hj
    have a := outside (X i) (reg.1 i) x z zx
    have b := outside (fun r => X r x) (reg.2 x) i u ui
    rcases bad with bad | bad <;> omega
  have hk4 : 4 ≤ k := by
    obtain ⟨i,x,h⟩ := peak
    have := cap i x
    omega
  have strip : ∀ i x u z j y, X i x + 1 = k → u ≠ i → z ≠ x → j ≠ i → y ≠ x → y ≠ z →
      0 < X u x → 0 < X i z → 0 < X j z → 0 < X u y → X j y = 0 ∨ (j = u ∧ X j y = 1) := by
    intro i x u z j y he ui zx ji yx yz hux hiz hjz huy
    have hy : X i y = 0 := by
      by_contra! h
      exact yz (thin (X i) (reg.1 i) x z y he zx hiz yx (Nat.pos_of_ne_zero h)).1
    by_cases small : X j y ≤ X j x
    · by_cases zero : X j y = 0
      · exact Or.inl zero
      obtain ⟨eq,one⟩ := thin (fun r => X r x) (reg.2 x) i u j he ui hux ji (by omega)
      exact Or.inr ⟨eq, by omega⟩
    have hj := lt_of_not_ge small
    exfalso
    obtain ⟨a,b,_,ai,_,bx,_,_,_,_,_,bad⟩ :=
      matching i x y j (by omega) hy hj
    rcases bad with ⟨_,lt⟩ | ⟨lt,_⟩
    · obtain ⟨rfl,one⟩ := thin (X i) (reg.1 i) x z b he zx hiz bx (by omega)
      omega
    · obtain ⟨rfl,one⟩ := thin (fun r => X r x) (reg.2 x) i u a he ui hux ai (by omega)
      omega
  obtain ⟨i,x,y,j,hi,hy,hj,le⟩ := find n k hk4 hn X reg minimum peak cap strip matching
  exact not_le_of_gt (((strict i x hi).2 y hy).2 j hj) le

end OMA.R_minc_integer_regular_minimum_permanent_R2_H2_R1_H2_R1
