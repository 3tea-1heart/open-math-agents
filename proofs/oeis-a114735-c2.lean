import OMAStatements.S_oeis_a114735_c2

open OMA.S_oeis_a114735_c2
open Polynomial Finset

namespace OMA.P_oeis_a114735_c2

def conv (p k : ℕ) (f g : ℕ → ℤ) : ℤ :=
  ((List.range (k / p + 1)).map fun i =>
    let v := g (k - p * i)
    if v = 0 then 0 else f i * v).sum

lemma list_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

lemma coeff_dilate (p k : ℕ) (hp : 0 < p) (A B : ℤ[X]) :
    (expand ℤ p A * B).coeff k = conv p k A.coeff B.coeff := by
  let N := max (A.natDegree + 1) (k / p + 1)
  have hN : A.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  conv_lhs => rw [A.as_sum_range_C_mul_X_pow' hN]
  simp only [map_sum, map_mul, expand_C, map_pow, expand_X, ← pow_mul,
    sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [conv, list_sum]
  rw [← sum_subset (s₁ := range (k / p + 1)) (s₂ := range N)]
  · apply sum_congr rfl
    intro i hi
    have hi' : p * i ≤ k := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le hp]
      exact Nat.le_of_lt_succ (mem_range.mp hi)
    rw [if_pos hi']
    dsimp only
    split_ifs <;> simp_all
  · exact range_mono (le_max_right _ _)
  · intro i _ hi
    have h : ¬ p * i ≤ k := by
      rw [mul_comm, ← Nat.le_div_iff_mul_le hp]
      simpa using hi
    simp [h]

noncomputable def geom (m n : ℕ) : ℤ[X] := ∑ j ∈ range n, (X ^ m) ^ j

lemma geom_coeff (m L k : ℕ) (hm : 0 < m) (hk : k / m < L)
    (B : ℤ[X]) (hB : B.natDegree < m) :
    (geom m L * B).coeff k = B.coeff (k % m) := by
  have hdiv := Nat.mod_add_div k m
  have hrem := Nat.mod_lt k hm
  simp only [geom, sum_mul, finsetSum_coeff, ← pow_mul, coeff_X_pow_mul']
  rw [sum_eq_single (k / m)]
  · rw [if_pos (by omega : m * (k / m) ≤ k)]
    congr 1
    omega
  · intro i _ hi
    split_ifs with h
    · apply coeff_eq_zero_of_natDegree_lt
      have hlt : i < k / m := lt_of_le_of_ne
        ((Nat.le_div_iff_mul_le hm).2 (by simpa [mul_comm] using h)) hi
      have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hh
      omega
    · rfl
  · exact fun hn => (hn (mem_range.mpr hk)).elim

lemma forward_coeff (m p k : ℕ) (hm : 0 < m) (hp : p.Prime) (hd : ¬ p ∣ m)
    (B : ℤ[X]) (hB : B.natDegree < m) (h : cyclotomic m ℤ * B = 1 - X ^ m) :
    (cyclotomic (m * p) ℤ).coeff k =
      conv p k (cyclotomic m ℤ).coeff (fun j => B.coeff (j % m)) := by
  let L := k / m + 1
  have hL : k < m * L := by
    dsimp [L]
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self _)
  have hgeom : geom m L * (1 - X ^ m) = 1 - (X : ℤ[X]) ^ (m * L) := by
    simpa only [geom, pow_mul] using geom_sum_mul_neg ((X : ℤ[X]) ^ m) L
  have he : expand ℤ p (cyclotomic m ℤ) * (geom m L * B) =
      (1 - X ^ (m * L)) * cyclotomic (m * p) ℤ := by
    rw [cyclotomic_expand_eq_cyclotomic_mul hp hd]
    calc
      _ = (geom m L * (cyclotomic m ℤ * B)) * cyclotomic (m * p) ℤ := by ac_rfl
      _ = _ := by rw [h, hgeom]
  have hc := congrArg (fun P : ℤ[X] => P.coeff k) he
  change (_ * _ : ℤ[X]).coeff k = (_ * _ : ℤ[X]).coeff k at hc
  rw [coeff_dilate p k hp.pos, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul',
    if_neg (Nat.not_le.mpr hL), sub_zero] at hc
  rw [← hc]
  unfold conv
  congr 1
  apply List.map_congr_left
  intro i _
  rw [geom_coeff m L _ hm (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le ..))) B hB]

def guarded (b : ℕ) (g : ℕ → ℤ) (k : ℕ) : ℤ := if b < k then 0 else g k

structure Model (m a b : ℕ) where
  coeffP : ℕ → ℤ
  coeffG : ℕ → ℤ
  polyG : ℤ[X]
  specP : coeffP = (cyclotomic m ℤ).coeff
  specG : coeffG = polyG.coeff
  degP : m.totient = a
  degG : polyG.natDegree ≤ b
  identity : cyclotomic m ℤ * polyG = 1 - X ^ m

noncomputable def base : Model 3 2 1 where
  coeffP k := if k < 3 then 1 else 0
  coeffG k := if k = 0 then 1 else if k = 1 then -1 else 0
  polyG := 1 - X
  specP := by
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    funext k
    rw [cyclotomic_prime, sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [range_zero, sum_empty, zero_add, pow_zero, pow_one, coeff_add, coeff_one,
      coeff_X, coeff_X_pow]
    split_ifs <;> omega
  specG := by funext k; simp [coeff_sub, coeff_one, coeff_X]; split_ifs <;> omega
  degP := by rw [Nat.totient_prime (by decide : Nat.Prime 3)]
  degG := by simpa using (natDegree_sub_le (1 : ℤ[X]) X)
  identity := by
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [cyclotomic_prime, geom_sum_mul_neg]

noncomputable def step {m a b p : ℕ} (M : Model m a b) (hm : 0 < m) (hb : b < m)
    (hp : p.Prime) (hd : ¬ p ∣ m) : Model (m * p) (a * (p - 1)) (p * b + a) where
  coeffP k := conv p k M.coeffP (fun j => M.coeffG (j % m))
  coeffG := guarded (p * b + a) (fun k => conv p k M.coeffG M.coeffP)
  polyG := expand ℤ p M.polyG * cyclotomic m ℤ
  specP := by
    rw [M.specP, M.specG]
    funext k
    exact (forward_coeff m p k hm hp hd M.polyG (lt_of_le_of_lt M.degG hb) M.identity).symm
  degP := by rw [Nat.mul_comm m p, Nat.totient_mul_of_prime_of_not_dvd hp hd, M.degP, Nat.mul_comm]
  degG := by
    calc
      _ ≤ (expand ℤ p M.polyG).natDegree + (cyclotomic m ℤ).natDegree := natDegree_mul_le
      _ ≤ _ := by
        rw [natDegree_expand, natDegree_cyclotomic, M.degP, Nat.mul_comm M.polyG.natDegree p]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ M.degG) _
  specG := by
    rw [M.specG, M.specP]
    funext k
    unfold guarded
    split_ifs with hk
    · symm
      apply coeff_eq_zero_of_natDegree_lt
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_expand, natDegree_cyclotomic, M.degP, Nat.mul_comm M.polyG.natDegree p]
      exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ M.degG) _) hk
    · exact (coeff_dilate p k hp.pos _ _).symm
  identity := by
    calc
      _ = (cyclotomic (m * p) ℤ * cyclotomic m ℤ) * expand ℤ p M.polyG := by ac_rfl
      _ = expand ℤ p (1 - X ^ m) := by
        rw [← cyclotomic_expand_eq_cyclotomic_mul hp hd, ← map_mul, M.identity]
      _ = _ := by simp only [map_sub, map_one, map_pow, expand_X, ← pow_mul, Nat.mul_comm p m]

noncomputable def m15 : Model 15 8 7 := step (p := 5) base (by decide) (by decide) (by decide) (by decide)
noncomputable def m465 : Model 465 240 225 := step (p := 31) m15 (by decide) (by decide) (by decide) (by decide)
noncomputable def m431985 : Model 431985 222720 209265 :=
  step (p := 929) m465 (by decide) (by decide) (by norm_num) (by decide)
noncomputable def mBig : Model 746443728915 (222720 * 1727938) (1727939 * 209265 + 222720) :=
  step (p := 1727939) m431985 (by decide) (by decide) (by norm_num) (by decide)

lemma big_coeff (k : ℕ) :
    mBig.coeffP k = conv 1727939 k m431985.coeffP
      (fun j => m431985.coeffG (j % 431985)) := rfl

end OMA.P_oeis_a114735_c2

open OMA.P_oeis_a114735_c2

set_option maxHeartbeats 2500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114735_c2.main) := by
  intro h
  have hc : mBig.coeffP 8033188417 = -2 := by
    rw [big_coeff, conv, list_sum, show 8033188417 / 1727939 + 1 = 4650 by decide]
    rw [← sum_subset (s₁ := Ico 4643 4650)]
    · rw [sum_Ico_eq_sum_range, ← list_sum]
      simp only [m431985, m465, m15, step, base]
      cbv
    · intro i hi
      exact mem_range.mpr (mem_Ico.mp hi).2
    · intro i hir hi
      have hi' : i < 4643 := by simp only [mem_Ico, mem_range] at hi hir; omega
      have he : 8033188417 - 1727939 * i =
          427342 + i + 431985 * (18595 - 4 * i) := by omega
      have hr : (8033188417 - 1727939 * i) % 431985 = 427342 + i := by
        rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hr, m431985.specG, coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt m431985.degG (by omega : 209265 < 427342 + i))]
      rfl
  rw [mBig.specP] at hc
  have hf := h.1.1.2.2 8033188417
  rw [hc] at hf
  norm_num at hf
