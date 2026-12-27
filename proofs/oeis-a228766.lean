import OMAStatements.S_oeis_a228766
import Mathlib

-- Credit: @ishaanko (the two circular arrangements)
-- Credit: @StarrySky123123 (direct separation of the unwrapped sums)
-- Source: https://oeis.org/A228766 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/52389
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/3bfd4476aac8f9c2e354a0ca78be12502fdbb2f9

namespace OMA.Sun766

private def edge (m : ℕ) (x : ℕ → ℕ) (p : ℕ) := x p + x (if p=m then 0 else p+1)

/-- The sums lie below twice the modulus. Equality of residues thus
requires either equal sums or a difference of exactly one modulus. -/
private lemma lift (a b n : ℕ) (ha : a < 2*n) (hb : b < 2*n)
    (h : a%n=b%n) : a=b ∨ a=b+n ∨ b=a+n := by
  have r (u) (hu : u < 2*n) : u%n = if u<n then u else u-n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [r a ha, r b hb] at h
  split_ifs at h <;> omega

private lemma build (m : ℕ) (x : ℕ → ℕ) (hx : ∀ i ≤ m, x i ≤ m)
    (hi : ∀ i j, i ≤ m → j ≤ m → x i=x j → i=j)
    (he : ∀ i j, i ≤ m → j ≤ m →
      edge m x i = edge m x j ∨ edge m x i = edge m x j + (m+2) ∨
        edge m x j = edge m x i + (m+2) → i=j) :
    ∃ s : Equiv.Perm (Fin (m+1)), Function.Injective
      (fun k : Fin (m+1) => ((s k).val+1+((s (k+1)).val+1))%(m+2)) := by
  let f : Fin (m+1) → Fin (m+1) := fun i => ⟨x i,(hx i (by omega)).trans_lt (by omega)⟩
  have hinj : Function.Injective f := fun i j h =>
    Fin.ext (hi i j (by omega) (by omega) (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro i j h
  change (x i+1+(x (i+1 : Fin (m+1))+1))%(m+2) =
    (x j+1+(x (j+1 : Fin (m+1))+1))%(m+2) at h
  have bound (p : Fin (m+1)) : x p+1+(x (p+1 : Fin (m+1))+1)<2*(m+2) := by
    have := hx p (by omega)
    have hp := hx (p+1 : Fin (m+1)) (Nat.le_of_lt_succ (p+1).isLt)
    omega
  have e := lift _ _ _ (bound i) (bound j) h
  have nxt (p : Fin (m+1)) : (p+1).val = if p.val=m then 0 else p.val+1 := by
    rw [Fin.val_add_one]
    simp [Fin.ext_iff]
  rw [nxt,nxt] at e
  apply Fin.ext
  apply he i j (by omega) (by omega)
  unfold edge
  omega

end OMA.Sun766

open OMA.Sun766 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228766.main := by
  intro m hm
  rcases Nat.even_or_odd' m with ⟨q,rfl|rfl⟩
  · -- Interleave the two halves. The unwrapped sums increase by one.
    apply build _ (fun p => if p%2=0 then q+p/2 else p/2)
    · intro i hi; split_ifs <;> omega
    · intro i j hi hj h; split_ifs at h <;> omega
    · intro i j hi hj h
      have e (p : ℕ) (hp : p ≤ 2*q) :
          edge (2*q) (fun a => if a%2=0 then q+a/2 else a/2) p = q+p := by
        dsimp only [edge]
        split_ifs <;> omega
      rw [e i hi,e j hj] at h
      omega
  · -- Reflect the middle two arcs of the order 1 through 2(q+1).
    let r := q+1
    let x (p : ℕ) := if p<r/2 then p else if p<r then 2*r-p-1
      else if p<r+r/2 then 3*r-p-1 else p-r
    apply build _ x
    · intro i hi; unfold x; split_ifs <;> omega
    · intro i j hi hj h; unfold x at h; split_ifs at h <;> omega
    · intro i j hi hj h
      have shape (p : ℕ) (hp : p ≤ 2*q+1) :
          let s := edge (2*q+1) x p
          (p+1 < r/2 ∧ s = 2*p+1) ∨
          (p+1 = r/2 ∧ s+2 = 2*r) ∨
          (r/2 < p+1 ∧ p+1 < r ∧ s+2*p+3 = 4*r) ∨
          (p+1 = r ∧ s+1 = 3*r) ∨
          (r < p+1 ∧ p+1 < r+r/2 ∧ s+2*p+3 = 6*r) ∨
          (p+1 = r+r/2 ∧ s=2*r) ∨
          (r+r/2 < p+1 ∧ p+1 < 2*r ∧ s+2*r = 2*p+1) ∨
          (p+1 = 2*r ∧ s+1 = r) := by
        dsimp only [edge, x]
        split_ifs <;> omega
      rcases shape i hi with a|a|a|a|a|a|a|a <;>
        rcases shape j hj with b|b|b|b|b|b|b|b <;> omega
