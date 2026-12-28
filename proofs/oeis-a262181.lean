import OMAStatements.S_oeis_a262181
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp

namespace OMA.S_oeis_a262181
open Finset

-- Write w^s as (-1)^s times a power of the primitive p-th root -w.
-- The signed multiplicities are constant. Their sum is odd, so no
-- residue is missed. Thus each is hit exactly once, with positive sign.
lemma directions {p : ℕ} [NeZero p] (hp : p.Prime) (ho : Odd p)
    {w : ℂ} (hw : IsPrimitiveRoot (-w) p) (s : Fin p → ℕ)
    (hs : s 0 = 0) (hz : ∑ k, w^(s k) = 0) :
    (∀ k, s k % 2 = 0) ∧ (∀ i j, s i % p = s j % p → i = j) := by
  let r (k : Fin p) : Fin p := ⟨s k % p,Nat.mod_lt _ hp.pos⟩
  let c (j : Fin p) : ℤ := ∑ k, if r k = j then (-1 : ℤ)^(s k) else 0
  have equal : ∀ i j, c i = c j := by
    apply (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hw c).mp
    simp only [c,Int.cast_sum,sum_mul]
    rw [sum_comm,← hz]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (r k)]
    · have h : (-w)^(r k).val = (-w)^(s k) :=
        pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hw.pow_eq_one
      simp only [if_true,Int.cast_pow,Int.cast_neg,Int.cast_one,h,← mul_pow,neg_mul_neg,one_mul]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have inj : Function.Injective r := by
    apply Finite.injective_iff_surjective.mpr
    intro j
    by_contra! h
    have hj : c j = 0 := sum_eq_zero fun k _ => if_neg (h k)
    have z : (∑ k, (-1 : ℤ)^(s k)) = 0 := calc
      _ = ∑ i, c i := by unfold c;rw [sum_comm];simp
      _ = 0 := sum_eq_zero fun i _ => (equal i j).trans hj
    have bit (k) : ((-1 : ℤ)^(s k)) % 2 = 1 := by
      rcases Nat.even_or_odd (s k) with h|h <;> rw [h.neg_one_pow] <;> decide
    have e := congrArg (fun t : ℤ => t % 2) z
    change (∑ k, (-1 : ℤ)^(s k)) % 2 = 0 % (2:ℤ) at e
    rw [sum_int_mod] at e
    simp only [bit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      Int.zero_emod] at e
    obtain ⟨m,hm⟩ := ho
    omega
  refine ⟨fun k => ?_,fun i j e => inj (Fin.ext e)⟩
  have single (i) : c (r i) = (-1 : ℤ)^(s i) := by simp [c,inj.eq_iff]
  have e := equal (r k) (r 0)
  rw [single,single,hs,pow_zero] at e
  apply Nat.not_odd_iff.mp
  intro h
  rw [h.neg_one_pow] at e
  norm_num at e

-- Include the final turn in the same prefix calculation as the inner turns.
lemma regular {p : ℕ} [NeZero p] (hp : 3 ≤ p) (m : Fin p → ℕ)
    (ht : ∑ k, (p-m k) = 2*p)
    (he : ∀ k, cumTurn p m k % 2 = 0)
    (hi : ∀ i j, cumTurn p m i % p = cumTurn p m j % p → i = j) :
    m = fun _ => p-2 := by
  let T (n : ℕ) := ∑ j : Fin p, if j.val < n then p-m j else 0
  have lower (k : Fin p) : 2 ≤ p-m k := by
    have e : T (k.val+1) = cumTurn p m k + (p-m k) := by
      have h : p-m k = ∑ j : Fin p, if j=k then p-m j else 0 := by simp
      unfold T cumTurn
      rw [h,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [← Fin.val_inj]
      split_ifs <;> omega
    have a := he k
    by_cases hk : k.val+1 < p
    · let j : Fin p := ⟨k.val+1,hk⟩
      change cumTurn p m j = _ at e
      have b := he j
      have hne : cumTurn p m k ≠ cumTurn p m j := by
        intro h
        have := congrArg Fin.val (hi k j (by rw [h]))
        simp [j] at this
      omega
    · have hlast : T (k.val+1) = 2*p := by
        rw [← ht]
        exact sum_congr rfl fun j _ => if_pos (by omega)
      have hne : cumTurn p m k ≠ 2*p := by
        intro h
        have h0 := hi k 0 (by rw [h];simp [cumTurn])
        subst k
        simp at hk
        omega
      omega
  have hsum : (∑ _ : Fin p, (2:ℕ)) = ∑ k, (p-m k) := by rw [ht];simp [mul_comm]
  have h := (sum_eq_sum_iff_of_le (s := univ) (fun k _ => lower k)).mp hsum
  funext k
  have := h k (mem_univ k)
  omega

end OMA.S_oeis_a262181

open OMA.S_oeis_a262181 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a262181.main := by
  intro p hp hp3
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have ho := hp.odd_of_ne_two (by omega)
  let w := Complex.exp (Complex.I * Real.pi / (p:ℂ))
  have turn (s : ℕ) : Complex.exp (Complex.I * (s:ℝ) * Real.pi / (p:ℝ)) = w^s := by
    unfold w
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h₂ : IsPrimitiveRoot (w^2) p := by
    convert! Complex.isPrimitiveRoot_exp p hp.ne_zero using 1
    unfold w
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ⟨fun _ => p-2,?_,?_⟩
  · have h : p-(p-2)=2 := by omega
    refine ⟨fun _ => ⟨by dsimp;omega,by dsimp;omega⟩,by simp [h,mul_comm],?_⟩
    have e (k : Fin p) : cumTurn p (fun _ => p-2) k = 2*k.val := by
      have hf : univ.filter (fun j : Fin p => j.val < k.val) = Iio k := by
        ext j
        simp only [mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def]
      simp only [cumTurn,h,← sum_filter,hf,sum_const,Fin.card_Iio,smul_eq_mul,mul_comm]
    simp_rw [turn,e,pow_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k => (w^2)^k)]
    exact h₂.geom_sum_eq_zero (by omega)
  · rintro m ⟨_,ht,hz⟩
    have wp : w^p = -1 := by
      rw [← turn]
      have h : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [show Complex.I * (p:ℝ) * Real.pi / (p:ℝ) = Real.pi * Complex.I by push_cast;field_simp,
        Complex.exp_pi_mul_I]
    have hw : IsPrimitiveRoot (-w) p := by
      refine ⟨by rw [ho.neg_pow,wp,neg_neg],fun j hj => h₂.dvd_of_pow_eq_one j ?_⟩
      rw [← neg_sq w,← pow_mul,mul_comm 2,pow_mul,hj,one_pow]
    simp_rw [turn] at hz
    obtain ⟨he,hi⟩ := directions hp ho hw (cumTurn p m) (by simp [cumTurn]) hz
    exact regular hp3 m ht he hi
