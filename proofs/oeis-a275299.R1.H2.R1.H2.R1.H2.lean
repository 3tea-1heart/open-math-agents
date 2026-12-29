import OMAReductions.R_oeis_a275299_R1_H2_R1_H2_R1

/-!
# A275299: an injective correction of the angular boundary

Source: https://oeis.org/A275299
Credit: @retiredrats

For A²+2B²=p² rotate (i,w), i=±u, by the matrix
  ( A   2B )
  (-B    A ) / p.
Either sign may be taken when both yield integers. The size condition
handles signs and guarantees the new first coordinate is at least d.
The inverse matrix then gives back the input, taking the absolute value
of just the first coordinate. This last point is essential for counting.
-/

namespace Rotate275

private lemma signed {p A B u w : ℤ} (hp : Prime p) (na : ¬ p ∣ A)
    (h : A^2+2*B^2=p^2) (e : p ∣ u^2+2*w^2) :
    ∃ i v z : ℤ, (i=u ∨ i= -u) ∧ A*i+2*B*w=p*v ∧ A*w-B*i=p*z := by
  have prod : p ∣ (A*u+2*B*w)*(A*(-u)+2*B*w) := by
    rw [show (A*u+2*B*w)*(A*(-u)+2*B*w) =
      2*B^2*(u^2+2*w^2)-p^2*u^2 by linear_combination -u^2 * h]
    exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_left
      (dvd_pow_self p (by decide : 2 ≠ 0)) _)
  have signs : ∃ i : ℤ, (i=u ∨ i= -u) ∧ p ∣ A*i+2*B*w := by
    rcases hp.dvd_or_dvd prod with g|g
    · exact ⟨u,Or.inl rfl,g⟩
    · exact ⟨-u,Or.inr rfl,g⟩
  obtain ⟨i,hi,v,hv⟩ := signs
  have dv : p ∣ A*(A*w-B*i) := by
    refine ⟨p*w-B*v,?_⟩
    linear_combination w * h - B * hv
  obtain ⟨z,hz⟩ := (hp.dvd_or_dvd dv).resolve_left na
  exact ⟨i,v,z,hi,hv,hz⟩

private lemma rotate {p A B u w d : ℤ} (hp : Prime p)
    (a : 1 ≤ A) (ap : A < p) (b : 1 ≤ B) (bp : B < p)
    (h : A^2+2*B^2=p^2) (e : p ∣ u^2+2*w^2)
    (hd : 0 ≤ u) (small : u<d) (large : p*d ≤ w) :
    ∃ v z : ℤ, d ≤ v ∧ 0 ≤ z ∧ v^2+2*z^2=u^2+2*w^2 ∧
      (A*v-2*B*z=p*u ∨ A*v-2*B*z= -(p*u)) ∧ B*v+A*z=p*w := by
  have pp : 0 < p := by omega
  have dp : 0 < d := by omega
  have wp : 0 ≤ w := le_trans (mul_nonneg pp.le dp.le) large
  have na : ¬ p ∣ A := by
    intro h'
    have := Int.le_of_dvd (by omega : 0<A) h'
    omega
  obtain ⟨i,v,z,s,hv,hz⟩ := signed hp na h e
  have hi : -d ≤ i ∧ i ≤ d := by omega
  have l₁ : d ≤ v := by
    apply le_of_mul_le_mul_left _ pp
    have t := mul_le_mul_of_nonneg_left hi.1 (by omega : 0≤A)
    linarith only [t,mul_le_mul_of_nonneg_right ap.le dp.le,
      mul_le_mul_of_nonneg_right b wp, large,hv]
  have l₂ : 0 ≤ z := by
    apply le_of_mul_le_mul_left _ pp
    have t := mul_le_mul_of_nonneg_left hi.2 (by omega : 0≤B)
    linarith only [t,mul_le_mul_of_nonneg_right bp.le dp.le,
      mul_le_mul_of_nonneg_right a wp,large,hz]
  have inv₁ : A*v-2*B*z=p*i := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination i * h - A * hv + 2 * B * hz
  have inv₂ : B*v+A*z=p*w := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination w * h - B * hv - A * hz
  refine ⟨v,z,l₁,l₂,?_,?_,inv₂⟩
  · have hu : i^2=u^2 := by rcases s with e|e <;> simp [e]
    apply mul_left_cancel₀ hp.ne_zero
    rw [← hu]
    linear_combination -v*hv - 2*z*hz + i*inv₁ + 2*w*inv₂
  · rw [inv₁]
    rcases s with h'|h'
    · exact Or.inl (by rw [h'])
    · exact Or.inr (by rw [h',mul_neg])

private lemma correction {p A B M u w d : ℕ} (hp : p.Prime)
    (a : 0 < A) (ap : A < p) (b : 0 < B) (bp : B < p)
    (h : A^2+2*B^2=p^2) (e : p ∣ M) (hm : d^2 + 2*(p*d)^2 ≤ M)
    (eq : u^2+2*w^2=M) (small : u<d) :
    ∃ v z : ℕ, (v^2+2*z^2=M ∧ d ≤ v) ∧
      ((A:ℤ)*v-2*B*z).natAbs=p*u ∧ B*v+A*z=p*w := by
  have large : p*d ≤ w := by
    by_contra! ht
    have := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    have := Nat.pow_le_pow_left small.le 2
    omega
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : (p:ℤ) ∣ (u:ℤ)^2+2*(w:ℤ)^2 := by
    rw [← eq] at e
    exact_mod_cast e
  obtain ⟨v,z,l₁,l₂,en,inv₁,inv₂⟩ := rotate (A:=(A:ℤ)) (B:=(B:ℤ)) (d:=(d:ℤ)) hp'
    (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast h) he
    (by omega) (by omega) (by exact_mod_cast large)
  have ev : (v.toNat:ℤ)=v := Int.toNat_of_nonneg (by omega)
  have ez : (z.toNat:ℤ)=z := Int.toNat_of_nonneg l₂
  refine ⟨v.toNat,z.toNat,⟨?_,by omega⟩,?_,?_⟩
  · have E : (v.toNat:ℤ)^2+2*(z.toNat:ℤ)^2 = M := by
      rw [ev,ez,en]
      exact_mod_cast eq
    exact_mod_cast E
  · rw [ev,ez]
    rcases inv₁ with hf|hf <;> simp [hf,Int.natAbs_mul]
  · have E : (B:ℤ)*v.toNat+(A:ℤ)*z.toNat=(p:ℤ)*w := by rwa [ev,ez]
    exact_mod_cast E

end Rotate275

open Rotate275

theorem OMA.solution : OMA.R_oeis_a275299_R1_H2_R1_H2_R1.H2 := by
  intro p A B M d hp a ap b bp h e hm S
  have right (t : ℕ × ℕ) : ∃ z : ℕ × ℕ, t ∈ S →
      (z.1^2+2*z.2^2=M ∧ d ≤ z.1) ∧
      ((A:ℤ)*z.1-2*B*z.2).natAbs=p*t.1 ∧ B*z.1+A*z.2=p*t.2 := by
    by_cases ht : t ∈ S
    · obtain ⟨v,z,g⟩ := correction hp a ap b bp h e hm ht.1 ht.2
      exact ⟨(v,z), fun _ => g⟩
    · exact ⟨t, fun g => (ht g).elim⟩
  choose f hf using right
  refine ⟨f,?_,fun t ht => (hf t ht).1⟩
  intro u hu v hv heq
  have i := (hf u hu).2
  have j := (hf v hv).2
  rw [heq] at i
  exact Prod.ext (Nat.mul_left_cancel hp.pos (i.1.symm.trans j.1))
    (Nat.mul_left_cancel hp.pos (i.2.symm.trans j.2))
