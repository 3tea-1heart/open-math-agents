import OMAReductions.R_oeis_a375204_R1
import Mathlib

/-!
# Long sides and records for sums of three squares
Credit: @Zihanbubu. Source: https://oeis.org/A375204.
Following the record question isolated in @Ciphore's R1, use the
candidate indices 142 * 4^k and a geometric sufficient condition:
a triple with x ≤ y and x+y ≤ z forces 6*x^2 ≤ m.
The finite exception list in H2 is conjectural. A search with ordered
coordinates through m = 90000 motivated it, and is not used as proof.
-/
namespace OMA.R_oeis_a375204_R1_H3_R1
open OMA.S_oeis_a375204

private lemma exceptions {m : ℕ} (hm : m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ)) :
    ∃ x y z : ℕ, m=x^2+y^2+z^2 ∧ x≤9 ∧ (m<142 → x≤4) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,1,1,by norm_num⟩
  · exact ⟨1,3,3,by norm_num⟩
  · exact ⟨2,3,3,by norm_num⟩
  · exact ⟨3,3,5,by norm_num⟩
  · exact ⟨3,5,6,by norm_num⟩
  · exact ⟨4,6,9,by norm_num⟩
  · exact ⟨5,6,9,by norm_num⟩
  · exact ⟨1,9,9,by norm_num⟩
  · exact ⟨3,9,10,by norm_num⟩
  · exact ⟨3,9,11,by norm_num⟩
  · exact ⟨3,10,12,by norm_num⟩
  · exact ⟨5,11,11,by norm_num⟩
  · exact ⟨3,13,15,by norm_num⟩
  · exact ⟨9,11,15,by norm_num⟩
  · exact ⟨1,21,21,by norm_num⟩
  · exact ⟨7,27,27,by norm_num⟩

private lemma halve {x y z : ℕ} (hv : 4 ∣ x^2+y^2+z^2) :
    ∃ a b c : ℕ, x=2*a ∧ y=2*b ∧ z=2*c := by
  have mod4 (u : ℕ) : u^2 % 4 = u % 2 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt u (by decide : 0 < 4)
    interval_cases e : u % 4 <;> norm_num <;> omega
  have := mod4 x
  have := mod4 y
  have := mod4 z
  exact ⟨x/2,y/2,z/2,by omega,by omega,by omega⟩

private lemma absRep {m x : ℕ} {y z : ℤ}
    (e : (m:ℤ) = (x:ℤ)^2+y^2+z^2) :
    m = x^2 + y.natAbs^2 + z.natAbs^2 := by
  apply Int.ofNat_inj.mp
  push_cast
  rw [sq_abs, sq_abs]
  exact e

private lemma small (x y z : ℕ) (lt : (2*x)^2+(2*y)^2+(2*z)^2 < 142) :
    ∃ a b c : ℕ, (2*x)^2+(2*y)^2+(2*z)^2 = a^2+b^2+c^2 ∧ a < 5 := by
  by_cases hx : x < 3
  · exact ⟨2*x,2*y,2*z,rfl,by omega⟩
  by_cases hy : y < 3
  · exact ⟨2*y,2*x,2*z,by ring,by omega⟩
  by_cases hz : z < 3
  · exact ⟨2*z,2*x,2*y,by ring,by omega⟩
  push Not at hx hy hz
  have ux : x ≤ 4 := by nlinarith
  have uy : y ≤ 4 := by nlinarith
  have uz : z ≤ 4 := by nlinarith
  have alt : (2*x)^2+(2*y)^2+(2*z)^2 = 108 ∨ (2*x)^2+(2*y)^2+(2*z)^2 = 136 := by
    interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *
  rcases alt with e | e
  · exact ⟨2,2,10,by rw [e]; norm_num,by decide⟩
  · exact ⟨0,6,10,by rw [e]; norm_num,by decide⟩

def H1 : Prop := ∀ k : ℕ, a (142 * 4^k) = 5 * (2:ℤ)^k

def H2 : Prop :=
  ∀ m : ℕ, ¬ 4 ∣ m → (∃ x y z : ℕ, m=x^2+y^2+z^2) →
    m ∈ ({3,19,22,43,70,133,142,163,190,211,253,267,403,427,883,1507} : Finset ℕ) ∨
    ∃ x y z : ℕ, x≤y ∧ x+y≤z ∧ m=x^2+y^2+z^2

theorem main : H1 → H2 → OMA.R_oeis_a375204_R1.H3 := by
  classical
  intro scale geom
  have primitive (k m : ℕ) (lt : m < 142 * 4^k) (h : ¬ 4 ∣ m)
      (rep : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
      ∃ x y z : ℕ, m=x^2+y^2+z^2 ∧ x < 5*2^k := by
    rcases geom m h rep with hex | ⟨x,y,z,hxy,hz,eq⟩
    · obtain ⟨x,y,z,e,hx,hx'⟩ := exceptions hex
      refine ⟨x,y,z,e,?_⟩
      cases k with
      | zero => norm_num at lt ⊢; omega
      | succ k =>
        rw [pow_succ]
        have : 0 < (2:ℕ)^k := by positivity
        omega
    · refine ⟨x,y,z,eq,?_⟩
      have side : 6*x^2 ≤ m := by nlinarith
      rw [show (4:ℕ)^k = (2^k)^2 by rw [← pow_mul,mul_comm k,pow_mul]; norm_num] at lt
      by_contra! bad
      nlinarith [Nat.pow_le_pow_left bad 2]
  have better (k m : ℕ) (lt : m < 142 * 4^k) (rep : ∃ x y z : ℕ, m=x^2+y^2+z^2) :
      ∃ x y z : ℕ, m=x^2+y^2+z^2 ∧ x < 5*2^k := by
    induction k generalizing m with
    | zero =>
      by_cases h : 4 ∣ m
      · obtain ⟨x,y,z,rfl⟩ := rep
        obtain ⟨a,b,c,rfl,rfl,rfl⟩ := halve h
        exact small a b c lt
      exact primitive _ m lt h rep
    | succ k ih =>
      by_cases h : 4 ∣ m
      · obtain ⟨x,y,z,rfl⟩ := rep
        obtain ⟨a,b,c,rfl,rfl,rfl⟩ := halve h
        rw [pow_succ 4 k] at lt
        rw [pow_succ 2 k]
        have l : a^2+b^2+c^2 < 142 * 4^k := by nlinarith
        obtain ⟨p,q,r,eq,bd⟩ := ih _ l ⟨a,b,c,rfl⟩
        exact ⟨2*p,2*q,2*r,by nlinarith,by omega⟩
      exact primitive _ m lt h rep
  intro k
  refine ⟨142 * 4^k,scale k,?_⟩
  intro j hj
  unfold a
  split_ifs with he
  · obtain ⟨y,z,hz⟩ := Nat.find_spec he
    obtain ⟨p,q,r,eq,bd⟩ := better k j hj ⟨_,_,_,absRep hz⟩
    have : Nat.find he ≤ p := Nat.find_min' he ⟨q,r,by exact_mod_cast eq⟩
    exact_mod_cast lt_of_le_of_lt this bd
  · have : 0 < (2:ℤ)^k := by positivity
    omega

end OMA.R_oeis_a375204_R1_H3_R1
