import OMAStatements.S_oeis_a145879
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Order.Fin.Tuple

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Kurkov

open OMA.S_oeis_a145879

def cons {n : ℕ} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr e).trans (finSuccEquiv' p).symm)

@[simp] theorem cons_zero {n} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    cons p e 0 = p := by simp [cons]
@[simp] theorem cons_succ {n} (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    cons p e i.succ = p.succAbove (e i) := by simp [cons]

def consEquiv (n : ℕ) : (Fin (n+1) × Equiv.Perm (Fin n)) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun v => cons v.1 v.2) <| (Fintype.bijective_iff_injective_and_card _).2 <| by
    constructor
    · rintro ⟨p,e⟩ ⟨q,f⟩ h
      have h0 := DFunLike.congr_fun h 0
      simp only [cons_zero] at h0
      subst q
      refine Prod.ext rfl (Equiv.ext fun i => ?_)
      have hi := DFunLike.congr_fun h i.succ
      simpa using hi
    · simp [Fintype.card_perm, Nat.factorial_succ]

def midAt {n} (q : ℕ) (e : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ((e i).val < q ∨ ∃ j < i, e i < e j) ∧ ∃ k, i < k ∧ e k < e i

def count {n} (q : ℕ) (e : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, if midAt q e i then 1 else 0

lemma before {n} (q : ℕ) (p : Fin (n+1)) (x : Fin n) :
    (p.succAbove x).val < q ∨ p.succAbove x < p ↔ x.val < max (q-1) p.val := by
  by_cases hx : x.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx]
    change (x.val < q ∨ x.val < p.val) ↔ _
    change x.val < p.val at hx
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hx)]
    change (x.val + 1 < q ∨ x.val + 1 < p.val) ↔ _
    change ¬x.val < p.val at hx
    omega

lemma mid_succ {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) (i : Fin n) :
    midAt q (cons p e) i.succ ↔ midAt (max (q-1) p.val) e i := by
  simp [midAt,Fin.exists_fin_succ,(Fin.strictMono_succAbove p).lt_iff_lt,← or_assoc,before]

lemma mid_zero {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    midAt q (cons p e) 0 ↔ 0 < p.val ∧ p.val < q := by
  simp only [midAt, cons_zero, not_lt_zero, false_and, exists_const, or_false]
  constructor
  · rintro ⟨hl,k,_,hk⟩
    exact ⟨by omega,hl⟩
  rintro ⟨hp,hq⟩
  refine ⟨hq,(cons p e).symm 0,?_,by simpa using hp⟩
  by_contra! hn
  have he := congrArg (cons p e) (le_antisymm hn (Fin.zero_le _))
  simp only [Equiv.apply_symm_apply,cons_zero] at he
  simp [← he] at hp

theorem count_cons {n} (q : ℕ) (p : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
    count q (cons p e) = (if 0 < p.val ∧ p.val < q then 1 else 0) + count (max (q-1) p.val) e := by
  simp only [count, Fin.sum_univ_succ, mid_zero,mid_succ]

abbrev P := Polynomial ℕ

def total (n q : ℕ) : P := ∑ e : Equiv.Perm (Fin n), X ^ count q e

def weight (q p : ℕ) : P := if 0 < p ∧ p < q then X else 1

lemma total_succ (n q : ℕ) :
    total (n+1) q = ∑ p ∈ range (n+1), weight q p * total n (max (q-1) p) := by
  unfold total
  rw [← (consEquiv n).sum_comp,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change X ^ count q (cons p e) = _
  rw [count_cons, pow_add]
  by_cases h : 0 < p.val ∧ p.val < q <;> simp [weight, h]

lemma sum_cut (m k : ℕ) (hk : k ≤ m) (f : ℕ → P) :
    (∑ i ∈ range m, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have e : (range m).filter (· < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [e]

lemma low (n q : ℕ) (hq : q ≤ n+1) (f : ℕ → P) :
    (∑ p ∈ range (n+1), if p < q then weight q p * f (q-1) else 0) =
      (if q = 0 then 0 else (1 + (q-1 : ℕ) * (X : P)) * f (q-1)) := by
  rw [sum_cut _ _ hq]
  cases q with
  | zero => simp
  | succ q =>
    simp only [Nat.succ_sub_one, Nat.add_one_ne_zero, if_false, sum_range_succ']
    have eq : (∑ i ∈ range q, weight (q+1) (i+1) * f q) =
        ∑ _i ∈ range q, X * f q := by
      refine sum_congr rfl fun i hi => ?_
      simp [weight, mem_range.mp hi]
    rw [eq]
    simp [weight, nsmul_eq_mul]
    ring

def step (f : ℕ → P) (p : ℕ) : P :=
  (1 + p * (X : P)) * f (p+1) + ∑ j ∈ range (p+1), f j

lemma transpose (n : ℕ) (f g : ℕ → P) :
    (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1), weight q p * g (max (q-1) p)) =
    ∑ p ∈ range (n+1), step f p * g p := by
  have split (q p : ℕ) : weight q p * g (max (q-1) p) =
      (if p < q then weight q p * g (q-1) else 0) +
      (if q < p+1 then g p else 0) := by
    by_cases h : p < q
    · simp [h,show ¬q < p+1 by omega,max_eq_left (show p ≤ q-1 by omega)]
    simp [h,show q < p+1 by omega,max_eq_right (show q-1 ≤ p by omega),weight]
  simp_rw [split, sum_add_distrib, mul_add]
  rw [sum_add_distrib]
  have l : (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1),
          if p < q then weight q p * g (q-1) else 0) =
      ∑ p ∈ range (n+1), (1 + p * (X : P)) * f (p+1) * g p := by
    rw [sum_range_succ']
    simp only [Nat.not_lt_zero, if_false, sum_const_zero, mul_zero, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [low _ _ (by have := mem_range.mp hi; omega)]
    simp
    ring
  rw [l]
  have r : (∑ q ∈ range (n+2), f q * ∑ p ∈ range (n+1), if q < p+1 then g p else 0) =
      ∑ p ∈ range (n+1), (∑ j ∈ range (p+1), f j) * g p := by
    simp_rw [mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_cut _ _ (by have := mem_range.mp hp; omega), Finset.sum_mul]
  rw [r, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [step, add_mul]

def pair (n : ℕ) (f : ℕ → P) : P := ∑ q ∈ range (n+1), f q * total n q

lemma pair_step (n : ℕ) (f : ℕ → P) : pair (n+1) f = pair n (step f) := by
  simpa only [pair,total_succ] using transpose n f (total n)

lemma pair_R (n h : ℕ) : pair n (R h) = R (n+h) 0 := by
  induction n generalizing h with
  | zero => simp [pair,total,count]
  | succ n ih =>
    rw [pair_step]
    change pair n (R (h+1)) = _
    rw [ih]
    rw [show n+(h+1) = n+1+h by omega]

theorem kurkov_polynomial (n : ℕ) :
    total (n+1) 0 = R n 0 := by
  rw [total_succ]
  simpa [weight,pair,R] using pair_R n 0

end Kurkov

open Kurkov OMA.S_oeis_a145879 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145879.main := by
  intro n k
  rw [T,← kurkov_polynomial,total,finsetSum_coeff]
  simp only [coeff_X_pow,Kurkov.count,midAt,Nat.not_lt_zero,false_or,card_filter,eq_comm]

end
