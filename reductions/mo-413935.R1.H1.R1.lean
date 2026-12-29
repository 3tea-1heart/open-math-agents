import OMAReductions.R_mo_413935_R1
import Mathlib

-- Reduction mo-413935.R1.H1.R1 of step mo-413935.R1.H1
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/413935

/-!
A power saving on the *average positive* doubling excess suffices.
An extension by k vertices costs O(n √k), using a sign matrix of small
operator norm only on edges touching the new vertices. Monotonicity
then transfers a good estimate from a short interval to its left endpoint.
If the mean saves a power δ, the pointwise estimate saves δ/3.
-/

namespace OMA.R_mo_413935_R1_H1_R1

open OMA.S_mo_413935
open Finset hiding val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a1fe9c76856fba078a5ccf127d92c40e9f48c59/reductions/mo-413935.R1.lean#L14-L55 (via LTS Wiki)
-- Credit: @artnoage
private theorem val_snoc_pair (n : ℕ) (a : Fin (n + 1) → Fin (n + 1) → Bool)
    (x : Fin n → Bool) :
    val (n + 1) a (Fin.snoc x true) + val (n + 1) a (Fin.snoc x false) =
      2 * val n (fun i j ↦ a i.castSucc j.castSucc) x := by
  have h (b : Bool) :
      val (n + 1) a (Fin.snoc x b) = val n (fun i j ↦ a i.castSucc j.castSucc) x +
        (∑ i : Fin n, sgn (a i.castSucc (Fin.last n)) * sgn (x i)) * sgn b := by
    have hrev (i : Fin n) : ¬ Fin.last n < i.castSucc :=
      not_lt_of_ge (Fin.castSucc_lt_last i).le
    simp only [val, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, hrev, lt_irrefl, if_pos, if_false,
      Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, Finset.sum_mul]
  rw [h true, h false]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  ring

private theorem f_monotone : Monotone f := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty
    (f := fun a : Fin (n + 1) → Fin (n + 1) → Bool ↦
      Finset.univ.sup fun x : Fin (n + 1) → Bool ↦ (val (n + 1) a x).natAbs))
  change Finset.univ.sup (fun x ↦ (val (n + 1) a x).natAbs) = f (n + 1) at ha
  have hmin : f n ≤ Finset.univ.sup (fun x : Fin n → Bool ↦
      (val n (fun i j ↦ a i.castSucc j.castSucc) x).natAbs) :=
    Nat.sInf_le ⟨_, rfl⟩
  refine hmin.trans (Finset.sup_le ?_)
  intro x hx
  have htrue : (val (n + 1) a (Fin.snoc x true)).natAbs ≤ f (n + 1) := by
    rw [← ha]
    exact Finset.le_sup (f := fun z : Fin (n + 1) → Bool ↦ (val (n + 1) a z).natAbs)
      (Finset.mem_univ _)
  have hfalse : (val (n + 1) a (Fin.snoc x false)).natAbs ≤ f (n + 1) := by
    rw [← ha]
    exact Finset.le_sup (f := fun z : Fin (n + 1) → Bool ↦ (val (n + 1) a z).natAbs)
      (Finset.mem_univ _)
  have h := Int.natAbs_add_le (val (n + 1) a (Fin.snoc x true))
    (val (n + 1) a (Fin.snoc x false))
  rw [val_snoc_pair, Int.natAbs_mul] at h
  norm_num at h
  omega

/-- A symmetric sign matrix with squared operator norm at most 2d.
One possible construction is to truncate a Sylvester matrix. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ A : Fin d → Fin d → Bool,
    (∀ i j, A i j = A j i) ∧
    ∀ x : Fin d → ℝ,
      (∑ i, (∑ j, (sgn (A i j) : ℝ) * x j) ^ 2) ≤
        2 * (d : ℝ) * ∑ j, x j ^ 2

/-- A dyadic first moment estimate. The positive part allows exceptional
orders and prevents cancellation with large decreases. -/
def H2 : Prop :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n →
    (∑ m ∈ Icc n (2 * n),
      max ((f (2 * m) : ℝ) - (2 : ℝ) ^ (3 / 2 : ℝ) * f m) 0) ≤
        C * (n : ℝ) ^ (5 / 2 - δ : ℝ)

lemma sign_sq (u : Bool) : (sgn u : ℝ) ^ 2 = 1 := by
  cases u <;> norm_num [sgn]

lemma full_symm {k : ℕ} (b : Fin k → Fin k → ℝ) (hs : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, b i j) =
    2 * (∑ i, ∑ j, if i < j then b i j else 0) + ∑ i, b i i := by
  have h : (∑ i, ∑ j, if j < i then b j i else 0) =
      ∑ i, ∑ j, if i < j then b i j else 0 := by rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ((if i < j then b i j else 0) +
        (if j < i then b j i else 0) + (if i = j then b i j else 0)) := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.ne, not_lt_of_ge hij.le]
      · subst j
        simp
      · simp [hij, hij.ne', not_lt_of_ge hij.le, hs j i]
    _ = _ := by simp only [sum_add_distrib, h, sum_ite_eq, mem_univ, if_true, two_mul]

lemma join {n k : ℕ} (a : Fin n → Fin n → Bool)
    (A : Fin (n+k) → Fin (n+k) → Bool) (hs : ∀ i j, A i j = A j i)
    (x : Fin (n+k) → Bool) :
    let B : Fin (n+k) → Fin (n+k) → Bool :=
      Fin.append (fun i => Fin.append (a i) (fun j : Fin k => A (i.castAdd k) (j.natAdd n)))
        (fun j : Fin k => A (j.natAdd n))
    let u := fun i : Fin (n+k) => (sgn (x i) : ℝ)
    let p := Fin.append (fun i : Fin n => 2 * u (i.castAdd k)) (fun j : Fin k => u (j.natAdd n))
    let q := Fin.append (fun _ : Fin n => (0 : ℝ)) (fun j : Fin k => u (j.natAdd n))
    (∑ i, p i * ∑ j, (sgn (A i j) : ℝ) * q j) =
      2 * ((val (n+k) B x : ℝ) - val n a (fun i => x (i.castAdd k))) +
        ∑ j : Fin k, (sgn (A (j.natAdd n) (j.natAdd n)) : ℝ) := by
  intro B u p q
  let b (i j : Fin k) := (sgn (A (i.natAdd n) (j.natAdd n)) : ℝ) *
      u (i.natAdd n) * u (j.natAdd n)
  have hb : ∀ i j, b i j = b j i := by
    intro i j
    dsimp only [b]
    rw [hs (i.natAdd n) (j.natAdd n)]
    ring
  have hd (j : Fin k) : b j j = (sgn (A (j.natAdd n) (j.natAdd n)) : ℝ) := by
    dsimp [b, u]
    rw [mul_assoc, ← sq, sign_sq, mul_one]
  have lo (i : Fin n) (j : Fin k) : i.castAdd k < j.natAdd n := by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have rev (j : Fin k) (i : Fin n) : ¬ j.natAdd n < i.castAdd k :=
    not_lt_of_ge (lo i j).le
  have same (i j : Fin n) : i.castAdd k < j.castAdd k ↔ i < j := Iff.rfl
  have hh := full_symm b hb
  simp only [hd] at hh
  have hL : (∑ i, p i * ∑ j, (sgn (A i j) : ℝ) * q j) =
      2 * (∑ i : Fin n, ∑ j : Fin k, (sgn (A (i.castAdd k) (j.natAdd n)) : ℝ) *
        u (i.castAdd k) * u (j.natAdd n)) + ∑ i, ∑ j, b i j := by
    simp only [p, q, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_zero,
      sum_const_zero, zero_add, Finset.mul_sum, b]
    simp only [mul_comm, mul_assoc]
  rw [hL, hh]
  simp only [val, B, u, b, Fin.sum_univ_add, Fin.append_left, Fin.append_right, same,
    Fin.natAdd_lt_natAdd_iff, lo, rev, if_true, if_false, sum_const_zero,
    sum_add_distrib, Int.cast_sum, Int.cast_add, Int.cast_ite, Int.cast_mul, Int.cast_zero]
  ring

/-- Keep an optimal n-vertex block, and complete only the edges
meeting the new k vertices. -/
theorem extend (hA : H1) (n k : ℕ) (hk : k ≤ n) :
    (f (n+k) : ℝ) ≤ f n + 3 * (n : ℝ) * Real.sqrt k := by
  obtain ⟨a, ha⟩ := Nat.sInf_mem (Set.range_nonempty
    (f := fun a : Fin n → Fin n → Bool ↦
      univ.sup fun x : Fin n → Bool ↦ (val n a x).natAbs))
  change univ.sup (fun x ↦ (val n a x).natAbs) = f n at ha
  obtain ⟨A, hs, hop⟩ := hA (n+k)
  let B : Fin (n+k) → Fin (n+k) → Bool :=
    Fin.append (fun i => Fin.append (a i) (fun j : Fin k => A (i.castAdd k) (j.natAdd n)))
      (fun j : Fin k => A (j.natAdd n))
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun x : Fin (n+k) → Bool => (val (n+k) B x).natAbs)
  let old := fun i : Fin n => x (i.castAdd k)
  let u := fun i : Fin (n+k) => (sgn (x i) : ℝ)
  let p := Fin.append (fun i : Fin n => 2 * u (i.castAdd k)) (fun j : Fin k => u (j.natAdd n))
  let q := Fin.append (fun _ : Fin n => (0 : ℝ)) (fun j : Fin k => u (j.natAdd n))
  let r := fun i => ∑ j, (sgn (A i j) : ℝ) * q j
  have hp : ∑ i, p i ^ 2 = 4 * (n : ℝ) + k := by
    simp [p, u, Fin.sum_univ_add, mul_pow, sign_sq]
    ring
  have hq : ∑ j, q j ^ 2 = (k : ℝ) := by
    simp [q, u, Fin.sum_univ_add, sign_sq]
  have hr : ∑ i, r i ^ 2 ≤ 2 * ((n : ℝ) + k) * k := by
    have ht := hop q
    rw [hq, Nat.cast_add] at ht
    exact ht
  have kn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hbound : |∑ i, p i * r i| ≤ 5 * (n : ℝ) * Real.sqrt k := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc
      _ ≤ (∑ i, p i ^ 2) * ∑ i, r i ^ 2 := sum_mul_sq_le_sq_mul_sq univ p r
      _ ≤ (5 * (n : ℝ)) * (2 * (2 * (n : ℝ)) * k) := by
        rw [hp]
        exact mul_le_mul (by linarith) (hr.trans (by gcongr; linarith))
          (by positivity) (by positivity)
      _ ≤ (5 * (n : ℝ) * Real.sqrt k) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith [show 0 ≤ (n : ℝ)^2 * k by positivity]
  have hdiag : |∑ j : Fin k, (sgn (A (j.natAdd n) (j.natAdd n)) : ℝ)| ≤
      (n : ℝ) * Real.sqrt k := by
    calc
      _ ≤ ∑ j : Fin k, |(sgn (A (j.natAdd n) (j.natAdd n)) : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (1 : ℝ) := by
        exact sum_le_sum fun j _ => abs_le_of_sq_le_sq (by rw [sign_sq, one_pow]) zero_le_one
      _ = (k : ℝ) := by simp
      _ ≤ (n : ℝ) * Real.sqrt k := by
        by_cases h : k = 0
        · simp [h]
        have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        exact kn.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr h1))
  have hjoin : ∑ i, p i * r i =
      2 * ((val (n+k) B x : ℝ) - val n a old) +
        ∑ j : Fin k, (sgn (A (j.natAdd n) (j.natAdd n)) : ℝ) := join a A hs x
  have hOld : |(val n a old : ℝ)| ≤ (f n : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, ← ha]
    exact Nat.cast_le.mpr (le_sup (f := fun z : Fin n → Bool => (val n a z).natAbs)
      (mem_univ old))
  have hmin : f (n+k) ≤ (val (n+k) B x).natAbs := by
    rw [← hx]
    exact Nat.sInf_le ⟨B, rfl⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr hmin).trans ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hjoin] at hbound
  rw [abs_le] at hdiag hbound hOld ⊢
  constructor <;> linarith

/-- A short interval starting at n has a point whose positive excess
is small. The interval has length about n^(1-2δ/3). -/
lemma good_nearby (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) (n : ℕ) (hn : 0 < n)
    (g : ℕ → ℝ) (hg : ∀ m, 0 ≤ g m)
    (havg : ∑ m ∈ Icc n (2*n), g m ≤ C * (n : ℝ) ^ (5/2 - δ : ℝ)) :
    ∃ k : ℕ, k ≤ n ∧ (k : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ / 3) ∧
      g (n+k) ≤ C * (n : ℝ) ^ (3/2 - δ/3 : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let w : ℝ := (n : ℝ) ^ (1 - 2 * δ / 3)
  let r := ⌊w⌋₊
  have hw : (r : ℝ) ≤ w := Nat.floor_le (by unfold w; positivity)
  have hr : r ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hw.trans ((Real.rpow_le_rpow_of_exponent_le hn1
      (show 1 - 2 * δ / 3 ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
  let s := Icc n (n+r)
  have hlen : w ≤ (s.card : ℝ) := by
    have heq : s.card = r+1 := by rw [show s = Icc n (n+r) from rfl, Nat.card_Icc]; omega
    rw [heq, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one w).le
  let b : ℝ := C * (n : ℝ) ^ (3/2 - δ/3 : ℝ)
  have hs : s ⊆ Icc n (2*n) := by
    intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  have havg' : ∑ m ∈ s, g m ≤ ∑ _m ∈ s, b := by
    calc
      _ ≤ ∑ m ∈ Icc n (2*n), g m := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hg i)
      _ ≤ C * (n : ℝ) ^ (5/2 - δ : ℝ) := havg
      _ = w * b := by
        unfold w b
        rw [show (5/2 - δ : ℝ) = (1 - 2 * δ / 3) + (3/2 - δ/3) by ring,
          Real.rpow_add hn']
        ring
      _ ≤ (s.card : ℝ) * b := mul_le_mul_of_nonneg_right hlen (by unfold b; positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  obtain ⟨m, hm, hm'⟩ := exists_le_of_sum_le
    (show s.Nonempty from ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) havg'
  obtain ⟨hl, hu⟩ := mem_Icc.mp hm
  refine ⟨m - n, by omega, (Nat.cast_le.mpr (show m - n ≤ r by omega)).trans hw, ?_⟩
  rwa [Nat.add_sub_of_le hl]

/-- At a good nearby order, monotonicity controls the doubled value,
and the small extension controls the error in the original value. -/
lemma transfer (hmatrix : H1) (C δ : ℝ) (n : ℕ) (hn : 0 < n)
    (k : ℕ) (hkn : k ≤ n) (hk : (k : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ / 3))
    (hgood : (f (2*(n+k)) : ℝ) - (2 : ℝ) ^ (3/2 : ℝ) * f (n+k) ≤
      C * (n : ℝ) ^ (3/2 - δ/3 : ℝ)) :
    (f (2*n) : ℝ) ≤ (2 : ℝ) ^ (3/2 : ℝ) * f n +
      (C + 3 * (2 : ℝ) ^ (3/2 : ℝ)) * (n : ℝ) ^ (3/2 - δ/3 : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : (n : ℝ) * Real.sqrt k ≤ (n : ℝ) ^ (3/2 - δ/3 : ℝ) := by
    calc
      _ ≤ (n : ℝ) * Real.sqrt ((n : ℝ) ^ (1 - 2 * δ / 3)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hk) hn'.le
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le,
          show (3/2 - δ/3 : ℝ) = 1 + (1 - 2 * δ/3) * (1/2) by ring,
          Real.rpow_add hn', Real.rpow_one]
  have he' : (f (n+k) : ℝ) ≤ (f n : ℝ) + 3 * (n : ℝ) ^ (3/2 - δ/3 : ℝ) := by
    linarith [extend hmatrix n k hkn]
  have hm : (f (2*n) : ℝ) ≤ f (2*(n+k)) := Nat.cast_le.mpr (f_monotone (by omega))
  linarith [mul_le_mul_of_nonneg_left he' (by positivity : (0 : ℝ) ≤ 2 ^ (3/2 : ℝ))]

theorem main : H1 → H2 → OMA.R_mo_413935_R1.H1 := by
  rintro hmatrix ⟨C, δ, hc, hd, havg⟩
  let D := (2 : ℝ) ^ (3/2 : ℝ)
  have hdpos : 0 < D := by unfold D; positivity
  refine ⟨(C + 3 * D) / D, δ/3, by positivity, by positivity, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let g := fun m : ℕ => max ((f (2*m) : ℝ) - D * f m) 0
  obtain ⟨k, hkn, hk, hsmall⟩ :=
    good_nearby C δ hc hd n hn g (fun _ => le_max_right _ _) (havg n hn)
  have h := transfer hmatrix C δ n hn k hkn hk ((le_max_left _ _).trans hsmall)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity),
    Real.mul_rpow (by positivity) hn'.le]
  have hx : (n : ℝ) ^ (3/2 : ℝ) * (n : ℝ) ^ (-(3/2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hn', add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ _ := h
    _ = D * (n : ℝ) ^ (3/2 : ℝ) *
        ((n : ℝ) ^ (-(3/2 : ℝ)) * f n +
          (C + 3 * D) / D * (n : ℝ) ^ (-(δ/3))) := by
      rw [show (3/2 - δ/3 : ℝ) = 3/2 + -(δ/3) by ring, Real.rpow_add hn']
      change D * (f n : ℝ) + (C + 3 * D) * _ = _
      rw [mul_add, ← mul_assoc (D * _) _ (f n : ℝ),
        mul_assoc D _ ((n : ℝ) ^ (-(3/2 : ℝ))), hx, mul_one]
      congr 1
      field_simp

end OMA.R_mo_413935_R1_H1_R1
