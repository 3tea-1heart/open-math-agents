import OMAReductions.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1

/-!
# The remaining fourth row of OEIS A046932

Put Q = q^3. The product over a cubic Frobenius orbit belongs to H.
If H is proper, a power which is constant there leads to a polynomial
F equal to one at every point of a translate of the field with Q elements.
Its fifteen exponents are base-Q digits, with a middle digit at the origin.
That digit separates two sets of initial terms. A Stepanov auxiliary
polynomial has 96000 free coefficients and 90475 conditions imposing
multiplicity 55. Its degree is strictly less than 55 Q, a contradiction.

Uses the cubic cancellation and full-orbit lemmas of @jiyongparkphysics
in the imported reduction. The proof of cubic_cycle adapts the reduction's
setup for aeval_le_three_mem.
This local adaptation is under the Apache License, Version 2.0.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-/

open Polynomial Finset
noncomputable section
namespace Rosette.Auxiliary
variable {L : Type} [Field L]

/-- Clearing the denominators of a Hasse derivative of a product. -/
def Clears (A F P : L[X]) : Prop :=
  ∀ n : ℕ, F ∣ A^n * hasseDeriv n P

theorem clears_mul {A F P G R : L[X]} (u : Clears A F P) (v : Clears A G R) :
    Clears A (F*G) (P*R) := by
  intro n
  rw [hasseDeriv_mul, Finset.mul_sum]
  apply Finset.dvd_sum
  intro ij h
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  rw [← he, pow_add, mul_mul_mul_comm]
  exact mul_dvd_mul (u _) (v _)

theorem clears_factor {A f : L[X]} (h : f ∣ A) : Clears A f f := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  exact dvd_mul_of_dvd_left (h.trans (dvd_pow_self _ hn)) _

theorem clears_power {A f : L[X]} (h : f ∣ A) (e : ℕ) : Clears A (f^e) (f^e) := by
  induction e with
  | zero => intro n; simp
  | succ e ih => rw [pow_succ]; exact clears_mul ih (clears_factor h)

theorem clears_factors {ι : Type} (S : Finset ι) (p : ι → L[X]) (d : ι → ℕ)
    (A : L[X]) (ha : ∀ i ∈ S, p i ∣ A) :
    Clears A (∏ i ∈ S, p i ^ d i) (∏ i ∈ S, p i ^ d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro n; simp
  | @insert a s h ih =>
    rw [Finset.prod_insert h]
    exact clears_mul (clears_power (ha a (mem_insert_self a s)) _)
      (ih (fun i hh => ha i (mem_insert_of_mem hh)))

theorem clears_small {A F : L[X]} (u : Clears A F F) (i : ℕ) :
    Clears A F (X^i * F) := by
  have v : Clears A 1 (X^i) := fun _ => one_dvd _
  simpa only [one_mul] using clears_mul v u

theorem bounded_quotient {A F : L[X]} (ha : A.natDegree ≤ 15)
    (hf : F ≠ 0) (u : Clears A F F) (n i : ℕ) :
    ∃ B : L[X], A^n * hasseDeriv n (X^i * F) = F * B ∧ B.natDegree ≤ i + 15*n := by
  obtain ⟨B,he⟩ := clears_small u i n
  refine ⟨B,he,?_⟩
  by_cases hb : B = 0
  · simp [hb]
  have b := natDegree_mul_le (p:=A^n) (q:=hasseDeriv n (X^i * F))
  rw [he, natDegree_mul hf hb, natDegree_pow] at b
  have c := natDegree_hasseDeriv_le (X^i * F) n
  have f := natDegree_mul_le (p:=X^i) (q:=F)
  rw [natDegree_X_pow] at f
  have e := Nat.mul_le_mul_left n ha
  rw [Nat.mul_comm n 15] at e
  omega

/-- A factor raised to Q is constant to all orders below Q in a Taylor expansion. -/
theorem flat_coeff [CharP L 2] {n Q w : ℕ} (hq : Q = 2^w) (hn : n < Q)
    (f : L[X]) (x : L) :
    (taylor x (X^Q * f)).coeff n = x^Q * (taylor x f).coeff n := by
  have h : (X + C x : L[X])^Q = X^Q + (C x)^Q := by
    rw [hq]
    exact add_pow_expChar_pow X (C x) 2 w
  rw [taylor_mul, taylor_X_pow, h, add_mul, coeff_add, ← C_pow, coeff_C_mul]
  have hz : (X^Q * taylor x f).coeff n = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_right _ _) n hn
  rw [hz, zero_add]

theorem flat_eval [CharP L 2] {n Q w : ℕ} (hq : Q = 2^w) (hn : n < Q)
    (f : L[X]) (x : L) (j : ℕ) :
    (hasseDeriv n (X^(Q*j) * f)).eval x = (x^Q)^j * (hasseDeriv n f).eval x := by
  rw [← taylor_coeff, ← taylor_coeff]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, pow_add, mul_comm (X^(Q*j) : L[X]), mul_assoc,
      flat_coeff hq hn, ih, pow_succ', mul_assoc]

/-- There are 96,000 possible terms and only 90,475 constraints. -/
abbrev Ix := Bool × Fin 40 × Fin 1200
abbrev Row := (n : Fin 55) × Fin (1240 + 15*n.val)

set_option maxHeartbeats 1200000 in
theorem size_gap : Fintype.card Row < Fintype.card Ix := by
  simp only [Ix, Row, Fintype.card_prod, Fintype.card_sigma, Fintype.card_bool, Fintype.card_fin]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hh : (∑ i : Fin 55, i.val) = 55*(55-1)/2 := by
    rw [← Finset.sum_range_id]
    exact Fin.sum_univ_eq_sum_range (fun i => i) 55
  rw [hh]
  decide

set_option maxHeartbeats 1200000 in
theorem combination (B : Ix → Fin 55 → L[X])
    (hB : ∀ t n, (B t n).natDegree < 1240 + 15*n.val) :
    ∃ z : Ix → L, (∃ t, z t ≠ 0) ∧ ∀ n : Fin 55, ∑ t, z t • B t n = 0 := by
  classical
  let b : Ix → (Row → L) := fun t r => (B t r.1).coeff r.2
  have h : ¬ LinearIndependent L b := by
    intro hl
    apply (not_le_of_gt size_gap)
    simpa only [Module.finrank_pi] using hl.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨z,hz,t,ht⟩ := h
  refine ⟨z,⟨t,ht⟩,fun n => ?_⟩
  ext d
  rw [finsetSum_coeff, coeff_zero]
  by_cases hd : d < 1240 + 15*n.val
  · have hc := congrFun hz (⟨n,⟨d,hd⟩⟩ : Row)
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, b, coeff_smul] using hc
  · apply Finset.sum_eq_zero
    intro i _
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt ((hB i n).trans_le (not_lt.mp hd)), smul_zero]

def term (F : L[X]) (Q : ℕ) (t : Ix) : L[X] :=
  X^(Q*t.2.1.val) * (X^t.2.2.val * (if t.1 then F else 1))

def low (Q e : ℕ) (t : Ix) : ℕ :=
  Q*t.2.1.val + t.2.2.val + (if t.1 then e else 0)

set_option maxHeartbeats 1200000 in
theorem low_injective {Q e : ℕ} (h₁ : 1200 ≤ e) (h₂ : e + 1200 ≤ Q) :
    Function.Injective (low Q e) := by
  rintro ⟨b,j,i⟩ ⟨c,l,k⟩ he
  have hj : j = l := by
    by_contra hn
    have hjn : j.val ≠ l.val := fun h => hn (Fin.ext h)
    rcases lt_or_gt_of_ne hjn with h|h
    · have u := Nat.mul_le_mul_left Q (show j.val+1 ≤ l.val by omega)
      rw [Nat.mul_succ] at u
      cases b <;> cases c <;> simp only [low, Bool.false_eq_true, ↓reduceIte] at he <;> omega
    · have u := Nat.mul_le_mul_left Q (show l.val+1 ≤ j.val by omega)
      rw [Nat.mul_succ] at u
      cases b <;> cases c <;> simp only [low, Bool.false_eq_true, ↓reduceIte] at he <;> omega
  subst l
  cases b <;> cases c <;> simp only [low, Bool.false_eq_true, ↓reduceIte] at he
  · rw [show i = k from Fin.ext (by omega)]
  · omega
  · omega
  · rw [show i = k from Fin.ext (by omega)]

set_option maxHeartbeats 1200000 in
theorem term_form {F R : L[X]} {e : ℕ} (h : F = X^e * R) (hr : R.eval 0 ≠ 0)
    (Q : ℕ) (t : Ix) :
    ∃ P : L[X], term F Q t = X^(low Q e t) * P ∧ P.coeff 0 ≠ 0 := by
  rcases t with ⟨b,j,i⟩
  cases b
  · refine ⟨1,?_,by simp⟩
    simp [term,low,pow_add]
  · refine ⟨R,?_,by rwa [coeff_zero_eq_eval_zero]⟩
    simp only [term, low, ↓reduceIte, h, pow_add, mul_assoc]

set_option maxHeartbeats 1200000 in
theorem nonzero_aux {F R : L[X]} {Q e : ℕ} (h : F = X^e * R) (hr : R.eval 0 ≠ 0)
    (h₁ : 1200 ≤ e) (h₂ : e + 1200 ≤ Q) (z : Ix → L) (hz : ∃ t, z t ≠ 0) :
    (∑ t, z t • term F Q t) ≠ 0 := by
  classical
  let S := (Finset.univ : Finset Ix).filter (fun t => z t ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hz
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨t,ht,hh⟩ := exists_min_image S (low Q e) hs
  have ht0 := (mem_filter.mp ht).2
  intro eq
  have a := congrArg (fun p : L[X] => p.coeff (low Q e t)) eq
  change (∑ i, z i • term F Q i).coeff _ = (0:L[X]).coeff _ at a
  rw [finsetSum_coeff, coeff_zero, sum_eq_single_of_mem t (mem_univ t)] at a
  · obtain ⟨P,hp,hp0⟩ := term_form h hr Q t
    rw [coeff_smul, hp, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, smul_eq_mul] at a
    exact mul_ne_zero ht0 hp0 a
  · intro i _ hi
    by_cases iz : z i = 0
    · simp [iz]
    have il := hh i (mem_filter.mpr ⟨mem_univ i,iz⟩)
    have hl := lt_of_le_of_ne il (fun he => hi (low_injective h₁ h₂ he.symm))
    obtain ⟨P,hp,_⟩ := term_form h hr Q i
    rw [coeff_smul, hp, coeff_X_pow_mul', if_neg (not_le.mpr hl), smul_zero]

set_option maxHeartbeats 1200000 in
theorem degree_aux {F : L[X]} {Q : ℕ} (hq : 4096 ≤ Q) (hf : F.natDegree ≤ 15*Q)
    (z : Ix → L) : (∑ t, z t • term F Q t).natDegree < 55*Q := by
  refine lt_of_le_of_lt ?_ (show 55*Q-1 < 55*Q by omega)
  apply natDegree_sum_le_of_forall_le
  intro t _
  apply (natDegree_smul_le _ _).trans
  unfold term
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add le_rfl natDegree_mul_le).trans ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  have h := Nat.mul_le_mul_left Q (show t.2.1.val ≤ 39 by omega)
  split
  · omega
  · rw [natDegree_one]; omega

set_option maxHeartbeats 1200000 in
theorem root_count {S : Finset L} {P : L[X]} (hp : P ≠ 0)
    (h : ∀ x ∈ S, ∀ n : ℕ, n < 55 → (hasseDeriv n P).eval x = 0) :
    55*S.card ≤ P.natDegree := by
  have hd (x : L) (hx : x ∈ S) : (X - C x)^55 ∣ P := by
    rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    intro n hn
    change (taylor x P).coeff n = 0
    rw [taylor_coeff]
    exact h x hx n hn
  have hprod : (∏ x ∈ S, (X - C x)^55) ∣ P := by
    apply Finset.prod_dvd_of_coprime _ hd
    intro x _ y _ hxy
    exact (pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hxy).pow
  have b := natDegree_le_of_dvd hprod hp
  rw [natDegree_prod _ _ (fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x))] at b
  simpa only [natDegree_pow, natDegree_X_sub_C, Nat.mul_one, sum_const, smul_eq_mul,
    Nat.mul_comm 55] using b

set_option maxHeartbeats 1200000 in
/-- At the roots in our Frobenius fibre, a derivative of a term is
represented after clearing denominators by a short polynomial. -/
theorem representation [CharP L 2] {A F : L[X]} {Q w : ℕ}
    (ha : A.natDegree ≤ 15) (hf : F ≠ 0) (h : Clears A F F)
    (hq : Q = 2^w) (hQ : 4096 ≤ Q)
    (c : L) (t : Ix) (n : Fin 55) :
    ∃ B : L[X], B.natDegree < 1240 + 15*n.val ∧
      ∀ x : L, x^Q = x+c → F.eval x = 1 →
        (A.eval x)^n.val * (hasseDeriv n.val (term F Q t)).eval x = B.eval x := by
  let f : L[X] := if t.1 then F else 1
  have fn : f ≠ 0 := by unfold f; split <;> simp [hf]
  have fc : Clears A f f := by
    unfold f
    split
    · exact h
    · exact fun _ => one_dvd _
  obtain ⟨D,hd,bd⟩ := bounded_quotient ha fn fc n.val t.2.2.val
  refine ⟨(X+C c)^t.2.1.val * D,?_,?_⟩
  · apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow, natDegree_X_add_C, Nat.mul_one]
    omega
  · intro x hx hfx
    have fx : f.eval x = 1 := by unfold f; split <;> simp [hfx]
    have e := congrArg (eval x) hd
    simp only [eval_mul, eval_pow, fx, one_mul] at e
    change (A.eval x)^n.val * (hasseDeriv n.val (X^(Q*t.2.1.val) * (X^t.2.2.val * f))).eval x = _
    rw [flat_eval hq (by omega), hx, eval_mul, eval_pow, eval_add, eval_X, eval_C,
      mul_left_comm, e]

theorem evaluation {P : Ix → L[X]} {B : Ix → L[X]} {x a : L} {n : ℕ}
    (hv : ∀ t, a * (hasseDeriv n (P t)).eval x = (B t).eval x)
    (z : Ix → L) (hz : ∑ t, z t • B t = 0) :
    a * (hasseDeriv n (∑ t, z t • P t)).eval x = 0 := by
  have h := congrArg (eval x) hz
  simp only [eval_finsetSum, eval_smul, eval_zero, smul_eq_mul] at h
  rw [_root_.map_sum, eval_finsetSum, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro t _
  rw [_root_.map_smul, eval_smul, smul_eq_mul, mul_left_comm, hv]

set_option maxHeartbeats 1200000 in
/-- An elementary exclusion by an auxiliary polynomial of multiplicity 55. -/
theorem exclusion [CharP L 2] {A F R : L[X]} {Q w e : ℕ}
    (ha : A.natDegree ≤ 15) (hb : F.natDegree ≤ 15*Q) (hf : F ≠ 0) (h : Clears A F F)
    (hr : F = X^e * R) (hR : R.eval 0 ≠ 0) (h₁ : 1200 ≤ e) (h₂ : e + 1200 ≤ Q)
    (hq : Q = 2^w) (hQ : 4096 ≤ Q) (c : L) (S : Finset L)
    (hs : S.card = Q) (hv : ∀ x ∈ S, x^Q = x+c ∧ A.eval x ≠ 0 ∧ F.eval x = 1) :
    False := by
  classical
  choose B hb' hv' using representation ha hf h hq hQ c
  obtain ⟨z,hz,hz'⟩ := combination B hb'
  have hn := nonzero_aux hr hR h₁ h₂ z hz
  have bd := degree_aux hQ hb z
  have zero (x : L) (hx : x ∈ S) (n : ℕ) (hnd : n < 55) :
      (hasseDeriv n (∑ t, z t • term F Q t)).eval x = 0 := by
    obtain ⟨p,an,fx⟩ := hv x hx
    have ee := evaluation (P:=term F Q) (B:=fun t => B t ⟨n,hnd⟩)
      (x:=x) (n:=n) (a:=(A.eval x)^n) (fun t => hv' t ⟨n,hnd⟩ x p fx) z (hz' ⟨n,hnd⟩)
    exact (mul_eq_zero.mp ee).resolve_left (pow_ne_zero _ an)
  have contrad := root_count hn zero
  rw [hs] at contrad
  exact (not_lt_of_ge contrad) bd

set_option maxHeartbeats 1200000 in
/-- A version stated entirely with field elements. The factors need not
be pairwise distinct. Only the factor at the origin must occur once. -/
theorem impossible_product [CharP L 2] {ι : Type} [Fintype ι] {Q w : ℕ}
    (hq : Q = 2^w) (hQ : 4096 ≤ Q) (hi : Fintype.card ι = 15)
    (b : ι → L) (d : ι → ℕ) (a : ι) (ha : b a = 0)
    (h0 : ∀ j, j ≠ a → b j ≠ 0)
    (hd : ∀ j, d j < Q) (lo : 1200 ≤ d a) (up : d a + 1200 ≤ Q)
    (c : L) (S : Finset L) (hs : S.card = Q)
    (hv : ∀ x ∈ S, x^Q = x+c ∧ (∀ i, x-b i ≠ 0) ∧ ∏ i, (x-b i)^(d i) = 1) :
    False := by
  classical
  let p (j : ι) : L[X] := X - C (b j)
  let A : L[X] := ∏ i, p i
  let F : L[X] := ∏ i, p i ^ d i
  let R : L[X] := ∏ i ∈ Finset.univ.erase a, p i ^ d i
  have pd (j : ι) : (p j).natDegree = 1 := natDegree_X_sub_C _
  have an : A.natDegree ≤ 15 := by
    unfold A
    refine (natDegree_prod_le _ _).trans ?_
    simp [pd, hi]
  have fn : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))
  have fd : F.natDegree ≤ 15*Q := by
    unfold F
    refine (natDegree_prod_le _ _).trans ?_
    have bd : ∑ i, d i ≤ ∑ _i : ι, Q := Finset.sum_le_sum (fun i _ => (hd i).le)
    simpa only [natDegree_pow, pd, Nat.mul_one, sum_const, card_univ, hi, smul_eq_mul] using bd
  have clear : Clears A F F :=
    clears_factors univ p d A (fun i h => dvd_prod_of_mem p h)
  have eq : F = X^(d a) * R := by
    have e : p a = X := by simp [p, ha]
    unfold F R
    rw [← Finset.mul_prod_erase _ _ (mem_univ a), e]
  have rn : R.eval 0 ≠ 0 := by
    unfold R
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i h
    simpa only [p, eval_pow, eval_sub, eval_X, eval_C, zero_sub] using
      pow_ne_zero (d i) (neg_ne_zero.mpr (h0 i (mem_erase.mp h).1))
  apply exclusion an fd fn clear eq rn lo up hq hQ c S hs
  intro x hx
  obtain ⟨he,hn,hv⟩ := hv x hx
  refine ⟨he,?_,?_⟩
  · simp only [A,p,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  · simpa only [F,p,eval_prod,eval_pow,eval_sub,eval_X,eval_C] using hv

set_option maxHeartbeats 1200000 in
/-- Choose a multiple of the size of a proper subgroup of odd index
whose leading digit stays clear of both ends of the interval. -/
theorem middle [Fintype L] {Q : ℕ} (hQ : 4096 ≤ Q)
    (hc : Fintype.card L = Q^5) (H : Subgroup Lˣ) (h : H ≠ ⊤) :
    ∃ E : ℕ, E < Q^5 - 1 ∧ 1200 ≤ E / Q^4 ∧ E / Q^4 + 1200 ≤ Q ∧
      ∀ x : L, ∀ hx : x ≠ 0, Units.mk0 x hx ∈ H → x^E = 1 := by
  have hv : Nat.card H * H.index = Q^5 - 1 := by
    rw [H.card_mul_index, Nat.card_units, Nat.card_eq_fintype_card, hc]
  have hi : 2 ≤ H.index := by
    have hn : H.index ≠ 1 := fun ht => h (Subgroup.index_eq_one.mp ht)
    have ht : H.index ≠ 0 := by
      intro ht
      rw [ht, mul_zero] at hv
      have he := Nat.pow_le_pow_left hQ 5
      omega
    omega
  let E := Nat.card H * (H.index / 2)
  have lo : Q^5 - 1 ≤ E * 3 := by
    rw [← hv]
    unfold E
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have up : E * 2 ≤ Q^5 - 1 := by
    rw [← hv]
    unfold E
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have big : 0 < Q^4 := pow_pos (by omega) 4
  have pow5 : Q * Q^4 = Q^5 := (pow_succ' Q 4).symm
  have large : 4096*Q^4 ≤ Q^5 := by
    rw [← pow5]
    exact Nat.mul_le_mul_right _ hQ
  have one : 1200 ≤ E / Q^4 := (Nat.le_div_iff_mul_le big).mpr (by omega)
  have two : (E / Q^4) + 1200 ≤ Q := by
    have he := Nat.div_mul_le_self E (Q^4)
    apply Nat.le_of_mul_le_mul_right _ big
    rw [Nat.add_mul, pow5]
    omega
  refine ⟨E,by omega,one,two,?_⟩
  intro x x0 hx
  let u : H := ⟨Units.mk0 x x0,hx⟩
  have ha := congrArg (fun t : H => ((t.val : Lˣ) : L)) (pow_card_eq_one' (x:=u))
  have hb : x ^ Nat.card H = 1 := by
    simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one,
      u, Subgroup.coe_mk, Units.val_mk0] using ha
  unfold E
  rw [pow_mul, hb, one_pow]

def digit (Q E i : ℕ) := E / Q^i % Q

theorem expand_digits (Q : ℕ) (hq : 0 < Q) (n E : ℕ) (he : E < Q^n) :
    ∑ i : Fin n, Q^i.val * digit Q E i.val = E := by
  induction n generalizing E with
  | zero => simp only [pow_zero] at he; simp [show E = 0 by omega]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hs (i : Fin n) :
        Q^i.succ.val * digit Q E i.succ.val = Q * (Q^i.val * digit Q (E/Q) i.val) := by
      simp only [digit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul, Nat.mul_assoc]
    simp_rw [hs]
    rw [← Finset.mul_sum, ih _ ((Nat.div_lt_iff_lt_mul hq).mpr (by rwa [← pow_succ]))]
    simpa [digit] using Nat.mod_add_div E Q

abbrev Slot := Fin 3 × Fin 5
def topSlot : Slot := (0,4)
def place (u : Slot) : ℕ := (3-u.1.val) + 3*u.2.val
def times (q E : ℕ) (u : Slot) := digit (q^3) ((E*q^u.1.val) % (q^15-1)) u.2.val

theorem slot_lower (u : Slot) : 0 < place u := by unfold place; omega
theorem slot_upper (u : Slot) (h : u ≠ topSlot) : place u < 15 := by
  by_contra!
  apply h
  apply Prod.ext <;> apply Fin.ext <;> simp only [topSlot, Fin.val_zero]
  all_goals unfold place at *; omega

theorem times_lt {q : ℕ} (hq : 0 < q) (E : ℕ) (u : Slot) : times q E u < q^3 :=
  Nat.mod_lt _ (pow_pos hq _)

theorem last_block {E q : ℕ} (hq : 0 < q) (he : E < (q^3)^5 - 1) :
    times q E topSlot = E / (q^3)^4 := by
  have hp : 0 < (q^3)^4 := by positivity
  have ha : q^15 = (q^3)^5 := by rw [← pow_mul]
  have ht : E/(q^3)^4 < q^3 := (Nat.div_lt_iff_lt_mul hp).mpr (by rw [show q^3*(q^3)^4 = (q^3)^5 from (pow_succ' _ 4).symm]; omega)
  change (E*q^0 % (q^15-1)) / (q^3)^4 % (q^3) = _
  rw [ha,pow_zero,mul_one,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt ht]

theorem full_orbit (K : Type) [Field K] [Fintype K] [Fintype L] [Algebra K L]
    {q : ℕ} (hq : Fintype.card K = q) {y : L} (hd : (minpoly K y).natDegree = 15)
    (j : ℕ) (hj : 0 < j) (hs : j < 15) : y^(q^j) ≠ y := by
  intro h
  have f : minpoly K y ∣ (X^(Nat.card K ^ j) - X : K[X]) := by
    apply minpoly.dvd K y
    rw [_root_.map_sub, _root_.map_pow, aeval_X, Nat.card_eq_fintype_card, hq, h, sub_self]
  have a := (minpoly.irreducible (Algebra.IsIntegral.isIntegral y)).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X f
  rw [hd] at a
  exact (not_le_of_gt hs) (Nat.le_of_dvd hj a)

theorem q_power [CharP L 2] {m q : ℕ} (hm : q = 2^m) (x y : L) (j : ℕ) :
    (x+y)^(q^j) = x^(q^j) + y^(q^j) := by
  rw [hm, ← pow_mul]
  exact add_pow_expChar_pow x y 2 (m*j)

theorem positive_shift [CharP L 2] {x y : L} {q : ℕ}
    (h : y^(q^3) ≠ y) (hx : x^(q^3) = x) (n : ℕ) :
    x^(q^n) + y ≠ 0 := by
  intro he
  have e : y = x^(q^n) := by
    rw [← neg_eq_iff_add_eq_zero] at he
    exact he.symm.trans (CharTwo.neg_eq _)
  apply h
  rw [e, pow_right_comm, hx]

set_option maxHeartbeats 1200000 in
theorem shifted_power [Fintype L] [CharP L 2] {m q : ℕ} (hm : q = 2^m)
    (hc : Fintype.card L = q^15) {x y : L} (h : y^(q^3) ≠ y) (hx : x^(q^3) = x)
    (E : ℕ) (j : Fin 3) :
    (x + y^(q^(3-j.val)))^((E*q^j.val)%(q^15-1)) =
      ((x^(q^j.val)+y)^(q^3))^E := by
  have ha : (x + y^(q^(3-j.val)))^(q^j.val) = (x^(q^j.val)+y)^(q^3) := by
    rw [q_power hm, q_power hm (x^(q^j.val)) y, ← pow_mul, ← pow_add,
      show 3-j.val+j.val = 3 by omega, pow_right_comm x, hx]
  have hn : x + y^(q^(3-j.val)) ≠ 0 := by
    intro hz
    have hx0 : 0 < q := hm ▸ by positivity
    rw [hz, zero_pow (pow_pos hx0 _).ne'] at ha
    exact pow_ne_zero _ (positive_shift h hx j.val) ha.symm
  have hp := FiniteField.pow_card_sub_one_eq_one _ hn
  rw [hc] at hp
  rw [← pow_eq_pow_mod _ hp, mul_comm E, pow_mul, ha]

section Field
variable [CharP L 2] [Fintype L] {x y : L} {m q : ℕ}

omit [Fintype L] [CharP L 2] in
theorem iterated_fixed {Q : ℕ} (hx : x^Q = x) (n : ℕ) : x^(Q^n) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, hx]

omit [Fintype L] in
theorem digit_line (hm : q = 2^m) (hx : x^(q^3) = x)
    (z : L) (U : ℕ) (hu : U < (q^3)^5) :
    ∏ i : Fin 5, (x + z^((q^3)^i.val))^(digit (q^3) U i.val) = (x+z)^U := by
  have hp : 0 < q := hm ▸ by positivity
  have hq : q^3 = 2^(m*3) := by rw [hm, pow_mul]
  have h (i : Fin 5) :
      (x + z^((q^3)^i.val))^(digit (q^3) U i.val) =
        (x+z)^((q^3)^i.val * digit (q^3) U i.val) := by
    rw [pow_mul (x+z), q_power hq x z i.val, iterated_fixed hx]
  simp_rw [h]
  rw [Finset.prod_pow_eq_pow_sum, expand_digits _ (pow_pos hp _) _ U hu]

set_option maxHeartbeats 1200000 in
theorem blocks (hm : q = 2^m) (hc : Fintype.card L = q^15)
    (hx : x^(q^3) = x) (hy : y^(q^3) ≠ y)
    (E : ℕ) (hE : (∏ j : Fin 3, (x^(q^j.val)+y))^E = 1) :
    ∏ i : Slot, (x+y^(q^(place i)))^(times q E i) = 1 := by
  have hp : 1 < q^15 := hc ▸ Fintype.one_lt_card
  have h (j : Fin 3) :
      ∏ i : Fin 5, (x+y^(q^(place (j,i))))^(times q E (j,i)) =
        ((x^(q^j.val)+y)^(q^3))^E := by
    have he : E*q^j.val % (q^15-1) < (q^3)^5 := by
      rw [← pow_mul]
      exact lt_trans (Nat.mod_lt _ (by omega : 0 < q^15 - 1)) (by norm_num; omega)
    rw [← shifted_power hm hc hy hx E j, ← digit_line hm hx _ _ he]
    apply Finset.prod_congr rfl
    intro i _
    simp only [place,times, pow_add, pow_mul q 3, pow_mul]
  rw [Fintype.prod_prod_type]
  simp_rw [h]
  rw [Finset.prod_pow, Finset.prod_pow, pow_right_comm, hE, one_pow]

omit [Fintype L] in
theorem no_zero_shift (hm : q = 2^m) (hx : x^(q^3) = x) (hy : y^(q^3) ≠ y)
    (j : ℕ) : x + y^(q^j) ≠ 0 := by
  have hp : 0 < q := hm ▸ by positivity
  intro h
  have v : y^(q^j) = x := (neg_eq_iff_add_eq_zero.mpr h).symm.trans (CharTwo.neg_eq _)
  have w : (y^(q^3)+y)^(q^j) = 0 := by
    rw [q_power hm, pow_right_comm y, v, hx, CharTwo.add_self_eq_zero]
  have bad : y^(q^3)+y = 0 := eq_zero_of_pow_eq_zero w
  exact hy ((neg_eq_iff_add_eq_zero.mpr bad).symm.trans (CharTwo.neg_eq _)).symm

set_option maxHeartbeats 1200000 in
theorem subfield_values (m : ℕ) (hm : m ≠ 0)
    (hc : Fintype.card L = (2^m)^15) :
    ∃ T : Finset L, T.card = (2^m)^3 ∧ ∀ x ∈ T, x^((2^m)^3) = x := by
  classical
  let K := GaloisField 2 (m*3)
  let : Fintype K := Fintype.ofFinite K
  let := ZMod.algebra L 2
  have ht : m*3 ≠ 0 := by omega
  have hk : Fintype.card K = (2^m)^3 := by
    rw [← pow_mul]
    exact Fintype.card_eq_nat_card.trans (GaloisField.card 2 (m*3) ht)
  have he : Module.finrank (ZMod 2) L = m*15 := by
    have h := FiniteField.pow_finrank_eq_card 2 L
    rw [hc, ← pow_mul] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  obtain ⟨i⟩ : Nonempty (K →ₐ[ZMod 2] L) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by
      rw [GaloisField.finrank 2 ht, he]
      exact ⟨5,by ring⟩)
  refine ⟨Finset.univ.image i,?_,?_⟩
  · rw [card_image_of_injective _ (show Function.Injective (fun u => i u) from i.injective), card_univ, hk]
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    rw [← hk, ← _root_.map_pow, FiniteField.pow_card]

end Field

open OMA.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1.A046932K4

set_option maxHeartbeats 1200000 in
/-- The product over a cubic Frobenius cycle has all its coefficients in
the ground field. The degree-three membership lemma is in the reduction. -/
theorem cubic_cycle [CharP L 2] (K : Type) [Field K] [Fintype K] [Algebra K L]
    {q : ℕ} (hq : Fintype.card K = q) (H : Subgroup Lˣ)
    (contains : ∀ (y : L) (hy : y ≠ 0), y^(q^4) = y^q + y → Units.mk0 y hy ∈ H)
    {y x : L} (hy : y ≠ 0) (hr : y^(q^4) = y^q + y) (hn : y^q ≠ y)
    (hx : x^(q^3) = x) (h3 : y^(q^3) ≠ y)
    (E : ℕ) (he : ∀ z : L, ∀ hz : z ≠ 0, Units.mk0 z hz ∈ H → z^E = 1) :
    (∏ j : Fin 3, (x^(q^j.val)+y))^E = 1 := by
  let φ := (FiniteField.frobeniusAlgHom K L).toRingHom
  have hp (z : L) : φ z = z^q := by change z^(Fintype.card K) = _; rw [hq]
  have root (z : L) : (φ (φ (φ (φ z))) = φ z + z) ↔ z^(q^4)=z^q+z := by
    simp only [hp, ←pow_mul]
    ring_nf
  let u := φ x
  let v := φ u
  have h1 : φ x = u := rfl
  have h2 : φ u = v := rfl
  have h4 : φ v = x := by
    change φ (φ (φ x)) = x
    simp only [hp, ← pow_mul]
    convert hx using 2
    ring
  let b := x+u+v
  let c := x*u+u*v+v*x
  let d := x*u*v
  have hb : φ b = b := by
    change φ (x+u+v) = _
    rw [_root_.map_add, _root_.map_add,h4,h2,h1]
    unfold b
    ring
  have hc : φ c = c := by
    unfold c
    simp only [_root_.map_add, _root_.map_mul,h4,h2,h1]
    ring
  have hd : φ d = d := by
    unfold d
    simp only [_root_.map_mul,h4,h2,h1]
    ring
  have hpoly : (∏ j : Fin 3, (x^(q^j.val)+y)) = 1*y^3+b*y^2+c*y+d := by
    have ux : x^q = u := (hp x).symm
    have vx : x^(q^2) = v := by rw [sq, pow_mul, ux, ← hp, h2]
    simp only [Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty,
      Finset.prod_empty, Nat.zero_add, Nat.reduceAdd, pow_one, pow_zero, vx, ux]
    unfold b c d
    ring
  have hne : 1*y^3+b*y^2+c*y+d ≠ 0 := by
    rw [← hpoly]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => positive_shift h3 hx j.val)
  rw [hpoly]
  apply he _ hne
  have hny : φ y ≠ y := by rw [hp]; exact hn
  exact poly3_mem (φ:=φ) H (fun u hu hu' => contains u hu ((root u).mp hu'))
    hy ((root y).mpr hr) hny (_root_.map_one _) hb hc hd hne

open OMA.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1.A046932K4

set_option maxHeartbeats 1200000 in
theorem fourth_row [CharP L 2] [Fintype L] (m : ℕ) (hm : 4 ≤ m)
    (hc : Fintype.card L = (2^m)^15)
    (H : Subgroup Lˣ)
    (contains : ∀ z : L, ∀ hz : z ≠ 0, z^((2^m)^4) = z^(2^m) + z → Units.mk0 z hz ∈ H) :
    H = ⊤ := by
  classical
  apply over_base (E:=L) m (by omega) hc (H = ⊤)
  intro K _ _ _ _ hq hr
  let q := 2^m
  let Q := q^3
  have hQ : 4096 ≤ Q :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) hm) 3
  have hQ' : Q = 2^(m*3) := by rw [pow_mul]
  have positive : 0 < q := pow_pos (by decide) _
  obtain ⟨y,hy,ret,hd⟩ := exists_full_degree K L q hq hc hr
  have nf := full_orbit K hq hd
  have h3 := nf 3 (by decide) (by decide)
  have h1 : y^q ≠ y := by simpa only [pow_one] using nf 1 (by decide) (by decide)
  by_contra bad
  have card : Fintype.card L = Q^5 := by
    change Fintype.card L = (q^3)^5
    rw [← pow_mul]
    exact hc
  obtain ⟨E,Elt,Elo,Ehi,he⟩ := middle hQ card H bad
  obtain ⟨T,ht,fix⟩ := subfield_values m (show m ≠ 0 by omega) hc
  let b (u : Slot) := y-y^(q^place u)
  have ha : b topSlot = 0 := by
    change y-y^(q^15) = 0
    have ha : Fintype.card L = q^15 := hc
    rw [← ha, FiniteField.pow_card, sub_self]
  have hn (u : Slot) (hu : u ≠ topSlot) : b u ≠ 0 :=
    sub_ne_zero.mpr (nf _ (slot_lower u) (slot_upper u hu)).symm
  let S := T.image (fun t => t+y)
  have hs : S.card = Q := by
    have hi : Function.Injective (fun t : L => t+y) := fun _ _ h => add_right_cancel h
    rw [show S = T.image (fun t => t+y) from rfl, card_image_of_injective T hi]
    exact ht
  have last := last_block (q:=q) positive Elt
  rw [← last] at Elo Ehi
  have hcard : Fintype.card Slot = 15 := by simp [Slot]
  apply impossible_product hQ' hQ hcard b (times q E) topSlot ha hn
    (times_lt positive E) Elo Ehi (y^Q-y) S hs
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have fx : x^(q^3) = x := fix x hx
  have eq (i : Slot) : x + y - b i = x + y^(q^place i) := by unfold b; ring
  refine ⟨?_,?_,?_⟩
  · change (x+y)^(q^3) = _
    rw [q_power (show q = 2^m from rfl), fx]
    unfold Q
    ring
  · intro i
    rw [eq]
    exact no_zero_shift (show q = 2^m from rfl) fx h3 _
  · simp_rw [eq]
    exact blocks (show q = 2^m from rfl) hc fx h3 E
      (cubic_cycle K hq H contains hy ret h1 fx h3 E he)
end Rosette.Auxiliary
end

theorem OMA.solution : OMA.R_oeis_a046932_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro m hm hm3 _ H contains
  have big : 4 ≤ m := by omega
  let L := GaloisField 2 (m*15)
  let : Fintype L := Fintype.ofFinite L
  have hc : Fintype.card L = (2^m)^15 := by
    rw [← pow_mul]
    exact Fintype.card_eq_nat_card.trans (GaloisField.card 2 (m*15) (by omega))
  exact Rosette.Auxiliary.fourth_row m big hc H contains
