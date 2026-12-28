import OMAReductions.R_oeis_a351984_R1_H2_R1

/-!
# Two exact obstructions to inversion in the two-sided stabilizer

Credit: @Aranduil
Source: https://oeis.org/A351984

A stabilizing pair (p,q) gives a matrix B obtained by permuting the rows
by p. Its transpose equals B with its columns permuted by c = q p.
Invertibility forces c to be even. In addition c is a simultaneous
automorphism of B. Replacing B by the matrix with rows shifted by c^r
replaces the column permutation by c^(2r+1).

Apply this operation for the odd part of the order of c. The remaining
column permutation has order a power of two, so H2 makes it trivial.
The resulting matrix is now a symmetric maximizer, still admitting c as a
simultaneous automorphism. H1 rules out any nontrivial odd-order symmetry.
The converse is proved in necessary, so the two conditions are exact.
-/

namespace OMA.R_oeis_a351984_R1_H2_R1_H2_R1

open OMA.S_oeis_a351984 OMA.R_oeis_a351984_R1_H2_R1
open Equiv

variable {n : ℕ}

/-- An ordinary symmetry of prime order must be an involution. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ A : BinaryMatrix n, Maximizer A →
    ∀ c : Perm (Fin n), (∀ i j, A (c i) (c j) = A i j) →
      (orderOf c).Prime → orderOf c = 2

/-- After any permutation p of the rows, no nonidentity even permutation c
of power-of-two order can take the matrix to its transpose by permuting
its columns. The equality below is Bᵀ(i,j) = B(i,c(j)) for B(i,j) = A(p(i),j). -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → ∀ A : BinaryMatrix n, Maximizer A →
    ∀ p c : Perm (Fin n), Perm.sign c = 1 → (∃ k : ℕ, c^(2^k) = 1) →
      (∀ i j, A (p j) i = A (p i) (c j)) → c = 1

theorem necessary (h : OMA.R_oeis_a351984_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn A ha c hc hp
    have he := h n hn A ha c c hc
    have h2 : c^2 = 1 := by
      rw [pow_two]
      exact (congrArg (fun x => c*x) he).trans (mul_inv_cancel _)
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h2)).resolve_left hp.ne_one
  · intro n hn A ha p c _ _ ht
    have hp : ∀ i j, A (p i) ((c*p⁻¹) j) = A i j := by
      intro i j
      rw [Perm.mul_apply,← ht]
      simpa using ha.1.1 j i
    exact mul_right_cancel ((h n hn A ha p (c*p⁻¹) hp).trans (one_mul _).symm)

theorem no_odd_order (h1 : H1) (hn : 10 ≤ n) {A : BinaryMatrix n} (ha : Maximizer A)
    (c : Perm (Fin n)) (hc : ∀ i j, A (c i) (c j) = A i j)
    {m : ℕ} (hm : Odd m) (he : c^m = 1) : c = 1 := by
  by_contra hn'
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn')
  let d := c^(orderOf c / p)
  have ho : orderOf d = p := orderOf_pow_orderOf_div (orderOf_pos c).ne' hd
  have hpow (r : ℕ) (i j : Fin n) : A ((c^r) i) ((c^r) j) = A i j := by
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ',Perm.mul_apply,Perm.mul_apply,hc,ih]
  have hfix : ∀ i j, A (d i) (d j) = A i j := hpow _
  have hor := h1 n hn A ha d hfix (ho.symm ▸ hp)
  have hp2 := ho.symm.trans hor
  rw [hp2] at hd
  exact hm.not_two_dvd_nat (dvd_trans hd (orderOf_dvd_of_pow_eq_one he))

theorem transpose_sign {A : BinaryMatrix n} (ha : Maximizer A) (p c : Perm (Fin n))
    (h : ∀ i j, A (p j) i = A (p i) (c j)) : Perm.sign c = 1 := by
  let B := A.submatrix p id
  have he : (realMatrix B).transpose = (realMatrix B).submatrix id c := by
    ext i j
    exact congrArg (fun b : Bool => if b then (1:ℝ) else 0) (h i j)
  have hd := congrArg Matrix.det he
  rw [Matrix.det_transpose,Matrix.det_permute'] at hd
  have hn : (realMatrix B).det ≠ 0 := shuffle_nonsingular ha.1.2 (p,1)
  apply Units.ext
  apply Int.cast_injective (α := ℝ)
  simp only [Units.val_one,Int.cast_one]
  exact mul_right_cancel₀ hn (hd.symm.trans (one_mul _).symm)

/-- A column permutation taking B to its transpose simultaneously
preserves the two indices of B. So do all of its powers. -/
theorem rotating {A : BinaryMatrix n} {p c : Perm (Fin n)}
    (h : ∀ i j, A (p j) i = A (p i) (c j)) (r : ℕ) (i j : Fin n) :
    A (p ((c^r) i)) ((c^r) j) = A (p i) j := by
  have h1 (x y : Fin n) : A (p (c x)) (c y) = A (p x) y :=
    (h (c x) y).symm.trans (h y x).symm
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ',Perm.mul_apply,Perm.mul_apply,h1,ih]

/-- Row shifting by r powers changes the twist to the (2r+1)-st power. -/
theorem odd_shift {A : BinaryMatrix n} {p c : Perm (Fin n)}
    (h : ∀ i j, A (p j) i = A (p i) (c j)) (r : ℕ) (i j : Fin n) :
    A ((p*c^r) j) i = A ((p*c^r) i) ((c^(2*r+1)) j) := by
  have he : c^(2*r+1) = c^r * (c*c^r) := by
    rw [← pow_succ',← pow_add,show r+(r+1)=2*r+1 by omega]
  rw [he,Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,Perm.mul_apply,h]
  exact (rotating h r i (c ((c^r) j))).symm

theorem split_twist (h1 : H1) (h2 : H2) (hn : 10 ≤ n) {A : BinaryMatrix n} (ha : Maximizer A)
    (p c : Perm (Fin n)) (h : ∀ i j, A (p j) i = A (p i) (c j)) : c = 1 := by
  obtain ⟨k,m,hm,ho⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos c).ne'
  obtain ⟨r,hr⟩ := hm
  let u := p*c^r
  have ht : ∀ i j, A (u j) i = A (u i) ((c^m) j) := by
    rw [hr]
    exact odd_shift h r
  have hk : (c^m)^(2^k) = 1 := by
    rw [← pow_mul,Nat.mul_comm,← ho,pow_orderOf_eq_one]
  have hm1 := h2 n hn A ha u (c^m) (transpose_sign ha u (c^m) ht) ⟨k,hk⟩ ht
  let B := A.submatrix u id
  have hb : Maximizer B := by
    refine ⟨⟨?_,shuffle_nonsingular ha.1.2 (u,1)⟩,?_⟩
    · intro i j
      have hh := ht j i
      rw [hm1] at hh
      exact hh
    · intro C hC
      exact (ha.2 C hC).trans_eq (score_shuffle A (u,1)).symm
  have hfix : ∀ i j, B (c i) (c j) = B i j := by
    intro i j
    have e : (c^r) (c i) = c ((c^r) i) := by
      change ((c^r*c) i) = ((c*c^r) i)
      rw [← pow_succ,← pow_succ']
    change A (p ((c^r) (c i))) (c j) = A (p ((c^r) i)) j
    rw [e]
    simpa only [pow_one] using rotating h 1 ((c^r) i) j
  exact no_odd_order h1 hn hb c hfix ⟨r,hr⟩ hm1

theorem main : H1 → H2 → OMA.R_oeis_a351984_R1_H2_R1.H2 := by
  intro h1 h2 n hn A ha p q hpq
  apply eq_inv_of_mul_eq_one_left
  apply split_twist h1 h2 hn ha p (q*p)
  intro i j
  rw [Perm.mul_apply,hpq,ha.1.1]

theorem exact_split : OMA.R_oeis_a351984_R1_H2_R1.H2 ↔ H1 ∧ H2 :=
  ⟨necessary,fun h => main h.1 h.2⟩

end OMA.R_oeis_a351984_R1_H2_R1_H2_R1
