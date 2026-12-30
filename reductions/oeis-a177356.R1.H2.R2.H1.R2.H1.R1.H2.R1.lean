import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1

-- Reduction oeis-a177356.R1.H2.R2.H1.R2.H1.R1.H2.R1 of step oeis-a177356.R1.H2.R2.H1.R2.H1.R1.H2
-- Credit: @Schnuffel356

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H2_R1

open OMA.S_oeis_a177356

-- A static one-sided approximation by a sum of ordinary residues.
-- D is unrestricted. Neither admissible digits nor prefix tests are required.
def H1 : Prop :=
  ∀ (b m x : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ m → 2 ≤ x →
    x^2 < m → Nat.gcd b m ∣ x →
    ∃ k D e : ℕ, e < x ∧
      x*b^k = m*D + (∑ i ∈ Finset.range k, D % b^(i+1)) + e

-- Splitting off the last base-b digit in the residue sum.
def H2 : Prop :=
  ∀ (b k D : ℕ), 0 < b →
    (∑ i ∈ Finset.range (k+1), D % b^(i+1)) =
      b*(∑ i ∈ Finset.range k, (D/b) % b^(i+1)) + (k+1)*(D%b)

-- Until a descent occurs, any representation with a small enough tail
-- must recover the actual state. The allowance of one beyond the modulus
-- is invariant under stripping a digit, and overflow gives 0 or 1.
lemma recover (splitSum : H2) (b m x : ℕ) (hb : 3 ≤ b) (_hm : 257 ≤ m)
    (hx : 2 ≤ x) (hxm : x < m) (stay : ∀ i, x ≤ rumorSeq b m x i)
    (k D e : ℕ) (cap : e ≤ m+k+1)
    (rep : x*b^k = m*D + (∑ i ∈ Finset.range k, D % b^(i+1)) + e) :
    rumorSeq b m x k = e := by
  induction k generalizing D e with
  | zero =>
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero] at rep
    have dz : D = 0 := by
      by_contra! h
      have := Nat.mul_le_mul_left m (show 1 ≤ D by omega)
      omega
    simpa [rumorSeq, dz] using rep
  | succ k ih =>
    let A := m*(D/b) + (∑ i ∈ Finset.range k, (D/b) % b^(i+1))
    have r : b*(x*b^k) = b*A + (m+k+1)*(D%b) + e := by
      have de : m*D = m*(b*(D/b) + D%b) :=
        congrArg (m*·) (Nat.div_add_mod D b).symm
      rw [pow_succ, splitSum b k D (by omega), de] at rep
      unfold A
      calc
        _ = x*b^(k+1) := by rw [pow_succ]; ring
        _ = _ := by rw [pow_succ, rep]; ring
    have le : A ≤ x*b^k :=
      Nat.le_of_mul_le_mul_left (by omega : b*A ≤ b*(x*b^k)) (by omega)
    obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le le
    rw [hy, Nat.mul_add] at r
    have eq : b*y = (m+k+1)*(D%b) + e := by omega
    have small : y ≤ m+k+1 := by
      have hd := Nat.mod_lt D (by omega : 0 < b)
      have hd' := Nat.mul_le_mul_left (m+k+1) (show D%b+1 ≤ b by omega)
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (m+k+1) b] at hd'
      by_contra! h
      have gap := Nat.mul_le_mul_left b (show m+k+1+1 ≤ y by omega)
      rw [Nat.mul_add, Nat.mul_one] at gap
      omega
    have prev := ih (D/b) y small hy
    have next : rumorSeq b m x (k+1) = e % (m+k+1) := by
      rw [rumorSeq, prev, eq, show k+1+m = m+k+1 by omega,
        Nat.add_comm _ e, Nat.add_mul_mod_self_left]
    rw [next]
    apply Nat.mod_eq_of_lt
    by_contra! high
    have st := stay (k+1)
    rw [next, Nat.mod_eq_sub_mod high] at st
    have := Nat.mod_le (e-(m+k+1)) (m+k+1)
    omega

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1.H2 := by
  intro approx splitSum b m x hb hu hm hx sq hd
  obtain ⟨k,D,e,he,rep⟩ := approx b m x hb hu hm hx sq hd
  have hxm : x < m := by nlinarith
  by_contra miss
  have stay (i : ℕ) : x ≤ rumorSeq b m x i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [rumorSeq]
      by_contra! h
      let v := b * rumorSeq b m x i
      let M := i+1+m
      have de : M*(v/M) + v%M = v := Nat.div_add_mod v M
      have big : x ≤ v := by unfold v; nlinarith
      change v%M < x at h
      apply miss
      refine ⟨i,v/M,?_,?_,?_⟩
      · apply Nat.pos_of_ne_zero
        intro hq
        rw [hq, mul_zero] at de
        omega
      · change M*(v/M) ≤ v
        omega
      · change v < M*(v/M) + x
        omega
  have st := stay k
  rw [recover splitSum b m x hb hm hx hxm stay k D e (by omega) rep] at st
  omega

end OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H2_R1
