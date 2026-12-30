import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1

-- Reduction oeis-a177356.R1.H2.R2.H1.R2.H1.R1.H1.R1 of step oeis-a177356.R1.H2.R2.H1.R2.H1.R1.H1
-- Credit: @Schnuffel356

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H1_R1

open OMA.S_oeis_a177356

-- A new low in the integer score can be sought only at a positive
-- quotient. The candidate need not have a smaller absolute residue.
def H1 : Prop :=
  ∀ (b p s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ b^(p+1) →
    0 < s → s ≤ b^(p+1) → b ∣ s →
    let n := b^(p+1)
    let score := fun t => (2*b*rumorSeq b n s t)^2 / (t+n)
    ∀ t : ℕ, 0 < t → (∀ i, 0 < i → i < t → score t < score i) →
      0 < score t →
      ∃ j q : ℕ, t ≤ j ∧ 0 < q ∧ (j+1+n)*q ≤ b*rumorSeq b n s j ∧
        (2*b*(b*rumorSeq b n s j - (j+1+n)*q))^2 < score t * (j+1+n)

-- Discretization of the square-root scale.
def H2 : Prop :=
  ∀ b m x : ℕ, 3 ≤ b → 0 < m → (2*b*x)^2 < m →
    ∃ L : ℕ, (m+L)^2 ≤ m*(b^L)^2 ∧ x*b^L ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1.H1 := by
  intro step scale b p s hb hu hn hs hsn hd
  classical
  let n := b^(p+1)
  let z := rumorSeq b n s
  let score := fun t => (2*b*z t)^2 / (t+n)
  have ex : ∃ k, ∃ t, 0 < t ∧ score t = k := ⟨_,1,by decide,rfl⟩
  let k := Nat.find ex
  have hit : ∃ t, 0 < t ∧ score t = k := Nat.find_spec ex
  let t := Nat.find hit
  obtain ⟨ht,eq⟩ := Nat.find_spec hit
  have low (i : ℕ) (hi : 0 < i) : k ≤ score i :=
    Nat.find_min' ex ⟨i,hi,rfl⟩
  have record (i : ℕ) (hi : 0 < i) (hi' : i < t) : score t < score i := by
    change score t = k at eq
    rw [eq]
    exact lt_of_le_of_ne (low i hi) fun e =>
      (Nat.find_min hit hi') ⟨hi,e.symm⟩
  have zero : score t = 0 := by
    by_contra h
    obtain ⟨j,q,hj,hq,le,bd⟩ := step b p s hb hu hn hs hsn hd t ht record (Nat.pos_of_ne_zero h)
    have rem : z (j+1) ≤ b*z j - (j+1+n)*q := by
      change (b*z j) % (j+1+n) ≤ _
      rw [Nat.mod_eq_sub_mul_div]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le (by omega)).2
        (by rw [Nat.mul_comm]; exact le))) _
    have less : score (j+1) < score t := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < j+1+n)).2
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ rem) 2) bd
    change score t = k at eq
    rw [eq] at less
    exact (Nat.not_lt_of_le (low (j+1) (by omega))) less
  have small : (2*b*z t)^2 < t+n := by
    rw [← Nat.one_mul (t+n), ← Nat.div_lt_iff_lt_mul (by omega : 0 < t+n)]
    change score t < 1
    omega
  obtain ⟨L,sl,cap⟩ := scale b (t+n) (z t) hb (by omega) small
  refine ⟨t,L,ht,?_,?_⟩
  · rw [show t+L+b^(p+1) = t+n+L by unfold n; omega]
    exact sl
  have bound (i : ℕ) : z (t+i) ≤ z t * b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc]
      change (b*z (t+i)) % (t+i+1+n) ≤ _
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ b]
      exact le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_left b ih)
  intro i hi
  change b*z (t+i) < t+i+1+n
  calc
    _ ≤ b*(z t*b^i) := Nat.mul_le_mul_left _ (bound i)
    _ = z t*b^(i+1) := by rw [pow_succ]; ring
    _ ≤ z t*b^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi)
    _ ≤ t+n := cap
    _ < _ := by omega

end OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H1_R1

