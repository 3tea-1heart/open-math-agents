import OMAStatements.S_mo_294671_c2

namespace OMA.P_mo_294671_c2

open Polynomial OMA.S_mo_294671_c2 Matrix

/-- one-coordinate character -/
def h (a b : ℤˣ) : ℝ := if b = -1 then ((a : ℤ) : ℝ) else 1

lemma h_mul (a c b : ℤˣ) : h (a * c) b = h a b * h c b := by
  unfold h; split_ifs <;> simp

lemma h_comm (a b : ℤˣ) : h a b = h b a := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [h]

lemma sum_units (f : ℤˣ → ℝ) : ∑ u, f u = f 1 + f (-1) := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]

lemma h_orth (a b : ℤˣ) : ∑ u, h a u * h u b = if a = b then 2 else 0 := by
  rw [sum_units]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    norm_num [h]

variable {n : ℕ}

noncomputable def H (n : ℕ) : Matrix (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ := fun x s => ∏ i, h (x i) (s i)

lemma H_sq : H n * H n = (2 ^ n : ℝ) • (1 : Matrix (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ) := by
  ext x y
  simp only [Matrix.mul_apply, H, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i u => h (x i) u * h u (y i))]
  simp only [h_orth, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases e : x = y
  · subst e; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp e
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), if_neg e, mul_zero]

/-- balanced vectors -/
def bal (z : Fin n → ℤˣ) : Prop := ∑ i, (z i : ℤ) = 0

instance : DecidablePred (bal (n := n)) := fun z => inferInstanceAs (Decidable (_ = _))

noncomputable def lam (s : Fin n → ℤˣ) : ℝ := ∑ z : Fin n → ℤˣ, if bal z then ∏ i, h (z i) (s i) else 0

lemma adj_iff (hn : 0 < n) (x z : Fin n → ℤˣ) :
    (orthogonalityGraph n).Adj x (x * z) ↔ bal z := by
  have e : ∑ i, ((x i : ℤ) : ℚ) * (((x * z) i : ℤ) : ℚ) = ((∑ i, (z i : ℤ) : ℤ) : ℚ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (x i) with h | h <;> simp [h]
  have : (orthogonalityGraph n).Adj x (x * z) ↔ x ≠ x * z ∧
    ∑ i, ((x i : ℤ) : ℚ) * (((x * z) i : ℤ) : ℚ) = 0 := Iff.rfl
  rw [this, e, Int.cast_eq_zero]
  refine ⟨fun h => h.2, fun h => ⟨fun h1 => ?_, h⟩⟩
  have : z = 1 := by simpa using h1.symm
  subst this
  unfold bal at h
  simp at h
  omega

open Classical in
lemma A_mul_H (hn : 0 < n) :
    (orthogonalityGraph n).adjMatrix ℝ * H n = H n * diagonal lam := by
  ext x s
  rw [Matrix.mul_apply, Matrix.mul_diagonal, ← Equiv.sum_comp (Equiv.mulLeft x), lam, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_mulLeft, SimpleGraph.adjMatrix_apply, adj_iff hn, H, Pi.mul_apply, h_mul,
    Finset.prod_mul_distrib]
  split_ifs <;> simp

lemma charPoly_eq (hn : 0 < n) : charPoly n = ∏ s : Fin n → ℤˣ, (X - C (lam s)) := by
  classical
  have h2 : (2 ^ n : ℝ) ≠ 0 := by positivity
  have e1 : H n * ((2 ^ n : ℝ)⁻¹ • H n) = 1 := by
    rw [Matrix.mul_smul, H_sq, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have e2 : ((2 ^ n : ℝ)⁻¹ • H n) * H n = 1 := by
    rw [Matrix.smul_mul, H_sq, smul_smul, inv_mul_cancel₀ h2, one_smul]
  let U : (Matrix (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ)ˣ := ⟨H n, (2 ^ n : ℝ)⁻¹ • H n, e1, e2⟩
  rw [← Matrix.charpoly_diagonal, ← Matrix.charpoly_units_conj U (diagonal lam)]
  unfold charPoly
  have : (U : Matrix (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ) * diagonal lam *
      (U : Matrix (Fin n → ℤˣ) (Fin n → ℤˣ) ℝ)⁻¹ = (orthogonalityGraph n).adjMatrix ℝ := by
    rw [← Matrix.coe_units_inv]
    change H n * diagonal lam * ((2 ^ n : ℝ)⁻¹ • H n) = _
    rw [← A_mul_H hn, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]

/-- number of minus signs -/
def neg (s : Fin n → ℤˣ) : Finset (Fin n) := Finset.univ.filter fun i => s i = -1

lemma sum_eq_neg (z : Fin n → ℤˣ) : ∑ i, (z i : ℤ) = n - 2 * (neg z).card := by
  have : ∀ i, (z i : ℤ) = 1 - 2 * (if z i = -1 then 1 else 0) := fun i => by
    rcases Int.units_eq_one_or (z i) with h | h <;> simp [h]
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, neg]
  simp

lemma prod_h (s : Fin n → ℤˣ) (a b : ℝ[X]) :
    ∏ i, (if s i = -1 then b else a) = a ^ (n - (neg s).card) * b ^ (neg s).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => s i = -1)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  unfold neg
  omega

lemma lam_coeff (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    lam s = ((1 + X : ℝ[X]) ^ (2 * m - (neg s).card) * (1 - X) ^ (neg s).card).coeff m := by
  rw [← prod_h]
  have e : ∀ i, (if s i = -1 then (1 - X : ℝ[X]) else 1 + X) =
      ∑ u : ℤˣ, C (h u (s i)) * X ^ (if u = -1 then 1 else 0) := fun i => by
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, OMA.P_mo_294671_c2.h]
    · simp [sub_eq_add_neg]
  simp only [e]
  rw [Fintype.prod_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul, coeff_X_pow]
  have : (∑ i, if z i = -1 then 1 else 0) = (neg z).card := by simp [neg]
  rw [this]
  have hb : bal z ↔ m = (neg z).card := by
    unfold bal; rw [sum_eq_neg]; push_cast; omega
  simp only [hb]
  split_ifs <;> simp

lemma lam_odd (s : Fin n → ℤˣ) (hs : Odd (neg s).card) : lam s = 0 := by
  have : lam s = - lam s := by
    conv_lhs => rw [lam, ← Equiv.sum_comp (Equiv.neg _)]
    rw [lam, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : bal (Equiv.neg _ z) ↔ bal z := by simp [bal]
    have h2 : ∏ i, h ((Equiv.neg _ z) i) (s i) = - ∏ i, h (z i) (s i) := by
      have : ∀ i, h ((Equiv.neg _ z) i) (s i) = (if s i = -1 then -1 else 1) * h (z i) (s i) := by
        intro i
        unfold h; split_ifs <;> simp
      simp only [this, Finset.prod_mul_distrib]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      change (-1 : ℝ) ^ (neg s).card * _ * _ = _
      rw [hs.neg_one_pow]; simp
    simp only [h1, h2]
    split_ifs <;> simp
  linarith

lemma lam_odd_dim (hn : Odd n) (s : Fin n → ℤˣ) : lam s = 0 := by
  unfold lam
  refine Finset.sum_eq_zero fun z _ => if_neg ?_
  unfold bal; rw [sum_eq_neg]; obtain ⟨k, rfl⟩ := hn; push_cast; omega

/-- Krawtchouk value -/
noncomputable def K (m j : ℕ) : ℝ := ((1 + X : ℝ[X]) ^ (2 * m - 2 * j) * (1 - X) ^ (2 * j)).coeff m

lemma K_step (m j : ℕ) (hj : j < m) :
    ((2 * m - 2 * j - 1 : ℝ)) * K m (j + 1) = -(2 * j + 1) * K m j := by
  obtain ⟨d, rfl⟩ : ∃ d, m = j + d + 1 := ⟨m - j - 1, by omega⟩
  set f : ℝ[X] := (1 + X) ^ (2 * d) * (1 - X) ^ (2 * j) with hf
  set g : ℝ[X] := (1 + X) ^ (2 * d + 1) * (1 - X) ^ (2 * j + 1) with hg
  have k1 : K (j + d + 1) (j + 1) = (f * (1 - X) ^ 2).coeff (j + d + 1) := by
    unfold K; congr 1
    rw [show 2 * (j + d + 1) - 2 * (j + 1) = 2 * d by omega]; rw [hf]; ring
  have k2 : K (j + d + 1) j = (f * (1 + X) ^ 2).coeff (j + d + 1) := by
    unfold K; congr 1
    rw [show 2 * (j + d + 1) - 2 * j = 2 * d + 2 by omega]; rw [hf]; ring
  have dg : derivative g = f * (C (2 * d + 1 : ℝ) * (1 - X) - C (2 * j + 1 : ℝ) * (1 + X)) := by
    rw [hg, hf]
    simp only [derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_one,
      derivative_X, Nat.add_sub_cancel]
    push_cast
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]
    ring
  have xg : (X * derivative g).coeff (j + d + 1) = (j + d + 1 : ℝ) * g.coeff (j + d + 1) := by
    rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have key : C (2 * d + 1 : ℝ) * (f * (1 - X) ^ 2) + C (2 * j + 1 : ℝ) * (f * (1 + X) ^ 2)
      = C (2 * (j + d + 1) : ℝ) * g - C 2 * (X * derivative g) := by
    rw [dg, hg, hf]
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat]
    ring
  have := congrArg (fun p => coeff p (j + d + 1)) key
  simp only [coeff_add, coeff_sub, coeff_C_mul, xg] at this
  rw [k1, k2]
  push_cast
  linarith

lemma mu_step (m j : ℕ) (hj : j < m) :
    ((2 * m - 2 * j - 1 : ℝ)) * mu m (j + 1) = -(2 * j + 1) * mu m j := by
  have a1 : ((m.choose (j + 1) : ℕ) : ℝ) * (j + 1) = m.choose j * (m - j) := by
    have := Nat.choose_succ_right_eq m j
    rw [← Nat.cast_sub hj.le]; exact_mod_cast this
  have a2 : (((2 * m).choose (2 * j + 1) : ℕ) : ℝ) * (2 * j + 1) = (2 * m).choose (2 * j) * (2 * m - 2 * j) := by
    have := Nat.choose_succ_right_eq (2 * m) (2 * j)
    have h : ((2 * m - 2 * j : ℕ) : ℝ) = 2 * m - 2 * j := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h]; exact_mod_cast this
  have a3 : (((2 * m).choose (2 * (j + 1)) : ℕ) : ℝ) * (2 * j + 2) =
      (2 * m).choose (2 * j + 1) * (2 * m - 2 * j - 1) := by
    have := Nat.choose_succ_right_eq (2 * m) (2 * j + 1)
    have h : ((2 * m - (2 * j + 1) : ℕ) : ℝ) = 2 * m - 2 * j - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h]; exact_mod_cast this
  have p1 : (0 : ℝ) < (2 * m).choose (2 * j) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < (2 * m).choose (2 * (j + 1)) := by exact_mod_cast Nat.choose_pos (by omega)
  have hm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  unfold mu
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff p2.ne' p1.ne', pow_succ]
  generalize ((2 * m).choose m : ℝ) = c
  generalize ((2 * m).choose (2 * j) : ℝ) = x at *
  generalize ((2 * m).choose (2 * j + 1) : ℝ) = y at *
  generalize ((2 * m).choose (2 * (j + 1)) : ℝ) = z at *
  generalize (m.choose j : ℝ) = p at *
  generalize (m.choose (j + 1) : ℝ) = q at *
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hq : q = p * (m - j) / (j + 1) := by field_simp; linarith
  have hy : y = x * (2 * m - 2 * j) / (2 * j + 1) := by field_simp; linarith
  have hz : z = y * (2 * m - 2 * j - 1) / (2 * (j + 1)) := by field_simp; linarith
  rw [hz, hy, hq]
  field_simp

lemma K_eq_mu (m j : ℕ) (hj : j ≤ m) : K m j = mu m j := by
  induction j with
  | zero =>
    simp [K, mu, add_comm (1 : ℝ[X]) X, coeff_X_add_one_pow]
  | succ j ih =>
    have h1 := K_step m j hj
    have h2 := mu_step m j hj
    rw [ih (by omega), ← h2] at h1
    have hm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    exact mul_left_cancel₀ (by linarith) h1

lemma lam_even (m j : ℕ) (s : Fin (2 * m) → ℤˣ) (hs : (neg s).card = 2 * j) : lam s = mu m j := by
  have : (neg s).card ≤ 2 * m := by simpa using Finset.card_le_univ (neg s)
  rw [lam_coeff, hs, ← K_eq_mu m j (by omega), K]

/-- sign vectors as subsets -/
def E (n : ℕ) : (Fin n → ℤˣ) ≃ Finset (Fin n) where
  toFun := neg
  invFun t i := if i ∈ t then -1 else 1
  left_inv s := by
    funext i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [neg, h]
  right_inv t := by
    ext i
    by_cases h : i ∈ t <;> simp [neg, h]

lemma prod_card {M : Type*} [CommMonoid M] (F : ℕ → M) :
    ∏ s : Fin n → ℤˣ, F (neg s).card = ∏ k ∈ Finset.range (n + 1), F k ^ n.choose k := by
  have := Finset.sum_powerset_apply_card (α := Additive M) F (x := (Finset.univ : Finset (Fin n)))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
  change ∏ t : Finset (Fin n), F t.card = _ at this
  rw [← Equiv.prod_comp (E n)] at this
  exact this

lemma prod_even_odd {M : Type*} [CommMonoid M] (F : ℕ → M) (m : ℕ) :
    ∏ k ∈ Finset.range (2 * m + 1), F k =
      (∏ j ∈ Finset.range (m + 1), F (2 * j)) * ∏ j ∈ Finset.range m, F (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ (fun j => F (2 * j)) (m + 1),
      Finset.prod_range_succ (fun j => F (2 * j + 1)) m]
    have h : F (2 * (m + 1)) = F (2 * m + 1 + 1) := rfl
    rw [h]
    generalize F (2 * m + 1 + 1) = a
    generalize F (2 * m + 1) = b
    generalize ∏ j ∈ Finset.range (m + 1), F (2 * j) = c
    generalize ∏ j ∈ Finset.range m, F (2 * j + 1) = d
    ac_rfl

open Complex in
lemma I_sum (n : ℕ) : ∑ s : Fin n → ℤˣ, (I : ℂ) ^ (neg s).card = (1 + I) ^ n := by
  have := Fintype.prod_sum (fun (_ : Fin n) (u : ℤˣ) => if u = -1 then I else 1)
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)] at this
  rw [if_neg (by decide), if_pos rfl, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_ite]; simp [neg]

lemma alt_sum (n : ℕ) (hn : 0 < n) : ∑ s : Fin n → ℤˣ, (-1 : ℤ) ^ (neg s).card = 0 := by
  have := Fintype.prod_sum (fun (_ : Fin n) (u : ℤˣ) => (u : ℤ))
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)] at this
  simp [hn.ne'] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : ∀ i, (s i : ℤ) = if s i = -1 then -1 else 1 := fun i => by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  conv_rhs => rw [Finset.prod_congr rfl fun i _ => e i]
  rw [Finset.prod_ite]; simp [neg]

/-- number of `s` with `k(s) ≡ r mod 4` -/
def N (n r : ℕ) : ℤ := ((Finset.univ.filter fun s : Fin n → ℤˣ => (neg s).card % 4 = r).card : ℤ)

lemma N_eq (n r : ℕ) : N n r = ∑ s : Fin n → ℤˣ, if (neg s).card % 4 = r then 1 else 0 := by
  simp [N]

lemma N_sum (n : ℕ) : N n 0 + N n 1 + N n 2 + N n 3 = 2 ^ n := by
  simp only [N_eq, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
  · simp
  · intro s _
    have := Nat.mod_lt (neg s).card (show 0 < 4 by norm_num)
    interval_cases (neg s).card % 4 <;> simp

lemma N_alt (n : ℕ) (hn : 0 < n) : N n 0 - N n 1 + N n 2 - N n 3 = 0 := by
  rw [← alt_sum n hn]
  simp only [N_eq, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← Nat.div_add_mod (neg s).card 4, pow_add, pow_mul]
  have := Nat.mod_lt (neg s).card (show 0 < 4 by norm_num)
  interval_cases (neg s).card % 4 <;> simp

open Complex in
lemma N_I (m : ℕ) : N (2 * m) 0 - N (2 * m) 2 = 2 ^ m * eps m := by
  have h := congrArg re (I_sum (2 * m))
  have e1 : (1 + I) ^ (2 * m) = 2 ^ m * I ^ m := by
    rw [pow_mul, ← mul_pow]; congr 1
    linear_combination I_sq
  have e2 : ∀ k : ℕ, (I ^ k).re = ((if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 : ℤ) : ℝ) := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
    have := Nat.mod_lt k (show 0 < 4 by norm_num)
    interval_cases k % 4 <;> simp [pow_succ]
  rw [e1, re_sum] at h
  simp only [e2] at h
  have e3 : (2 ^ m * I ^ m : ℂ).re = 2 ^ m * (I ^ m).re := by
    rw [show (2 ^ m : ℂ) = ((2 ^ m : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  rw [e3, e2] at h
  have h' : ∑ s : Fin (2 * m) → ℤˣ, (if (neg s).card % 4 = 0 then 1 else
      if (neg s).card % 4 = 2 then -1 else 0 : ℤ) = 2 ^ m * eps m := by
    unfold eps; exact_mod_cast h
  rw [← h']
  simp only [N_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have := Nat.mod_lt (neg s).card (show 0 < 4 by norm_num)
  interval_cases (neg s).card % 4 <;> simp

lemma lam_sign (m : ℕ) (s : Fin (2 * m) → ℤˣ) :
    (0 < lam s ↔ (neg s).card % 4 = 0) ∧ (lam s < 0 ↔ (neg s).card % 4 = 2) ∧
      (lam s = 0 ↔ ((neg s).card % 4 = 1 ∨ (neg s).card % 4 = 3)) := by
  have hc : (neg s).card ≤ 2 * m := by simpa using Finset.card_le_univ (neg s)
  rcases Nat.even_or_odd' (neg s).card with ⟨j, hj | hj⟩
  · rw [lam_even m j s hj, hj]
    have p : (0 : ℝ) < ((2 * m).choose m : ℝ) * (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) := by
      have a := Nat.choose_pos (show m ≤ 2 * m by omega)
      have b := Nat.choose_pos (show j ≤ m by omega)
      have c := Nat.choose_pos (show 2 * j ≤ 2 * m by omega)
      positivity
    have e : mu m j = (-1) ^ j * (((2 * m).choose m : ℝ) * (m.choose j : ℝ) /
        ((2 * m).choose (2 * j) : ℝ)) := by unfold mu; ring
    rw [e]
    generalize ((2 * m).choose m : ℝ) * (m.choose j : ℝ) / ((2 * m).choose (2 * j) : ℝ) = t at p
    rcases Nat.even_or_odd' j with ⟨i, hi | hi⟩
    · have : (-1 : ℝ) ^ j = 1 := Even.neg_one_pow ⟨i, by omega⟩
      rw [this, one_mul]
      exact ⟨⟨fun _ => by omega, fun _ => p⟩, ⟨fun h => by linarith, fun h => by omega⟩,
        ⟨fun h => by linarith, fun h => by omega⟩⟩
    · have : (-1 : ℝ) ^ j = -1 := Odd.neg_one_pow ⟨i, by omega⟩
      rw [this]
      exact ⟨⟨fun h => by linarith, fun _ => by omega⟩, ⟨fun h => by omega, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by omega⟩⟩
  · rw [lam_odd s ⟨j, hj⟩]
    refine ⟨⟨fun h => absurd h (lt_irrefl _), fun h => by omega⟩,
      ⟨fun h => absurd h (lt_irrefl _), fun h => by omega⟩, ⟨fun _ => by omega, fun _ => rfl⟩⟩

lemma roots_card (hn : 0 < n) (p : ℝ → Prop) [DecidablePred p] :
    ((charPoly n).roots.filter p).card =
      (Finset.univ.filter fun s : Fin n → ℤˣ => p (lam s)).card := by
  have : (charPoly n).roots = (Finset.univ : Finset (Fin n → ℤˣ)).val.map lam := by
    rw [charPoly_eq hn]
    have h := roots_multiset_prod_X_sub_C ((Finset.univ : Finset (Fin n → ℤˣ)).val.map lam)
    rw [Multiset.map_map] at h
    exact h
  rw [this, Multiset.filter_map, Multiset.card_map]
  rfl

end OMA.P_mo_294671_c2

open Polynomial OMA.S_mo_294671_c2 OMA.P_mo_294671_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_294671_c2.main := by
  refine ⟨fun m hm => ?_, fun n hn => ?_⟩
  · have hn : 0 < 2 * m := by omega
    have s1 := N_sum (2 * m)
    have s2 := N_alt (2 * m) hn
    have s3 := N_I m
    have t1 : (2 : ℤ) ^ (2 * m) = 4 * 2 ^ (2 * m - 2) := by
      rw [show 2 * m = 2 * m - 2 + 2 by omega, pow_add]; norm_num; ring
    have t2 : (2 : ℤ) ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
      rw [show 2 * m - 1 = 2 * m - 2 + 1 by omega, pow_add]; norm_num; ring
    have t3 : (2 : ℤ) ^ m * eps m = 2 * (eps m * 2 ^ (m - 1)) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]; ring
    have z : (Finset.univ.filter fun s : Fin (2 * m) → ℤˣ => lam s = 0).card =
        N (2 * m) 1 + N (2 * m) 3 := by
      simp only [(lam_sign m _).2.2]
      rw [N_eq, N_eq, ← Finset.sum_add_distrib, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      have := Nat.mod_lt (neg s).card (show 0 < 4 by norm_num)
      interval_cases (neg s).card % 4 <;> simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [charPoly_eq hn]
      obtain ⟨F, hF0⟩ : ∃ F : ℕ → ℝ[X], F = fun k => if k % 2 = 0 then X - C (mu m (k / 2)) else X :=
        ⟨_, rfl⟩
      have hF : ∀ s : Fin (2 * m) → ℤˣ, (X - C (lam s) : ℝ[X]) = F (neg s).card := by
        intro s
        subst hF0
        rcases Nat.even_or_odd' (neg s).card with ⟨j, hj | hj⟩
        · simp [lam_even m j s hj, hj]
        · rw [lam_odd s ⟨j, hj⟩, hj]; simp [Nat.add_mod]
      rw [Finset.prod_congr rfl fun s _ => hF s, prod_card F, prod_even_odd, mul_comm]
      subst hF0
      congr 1
      · have : ∑ j ∈ Finset.range m, (2 * m).choose (2 * j + 1) = 2 ^ (2 * m - 1) := by
          have a1 := prod_even_odd (M := Multiplicative ℤ)
            (fun k => Multiplicative.ofAdd ((2 * m).choose k : ℤ)) m
          have a2 := prod_even_odd (M := Multiplicative ℤ)
            (fun k => Multiplicative.ofAdd ((-1) ^ k * (2 * m).choose k : ℤ)) m
          simp only [← ofAdd_sum, ← ofAdd_add, EmbeddingLike.apply_eq_iff_eq] at a1 a2
          rw [Int.alternating_sum_range_choose_of_ne hn.ne'] at a2
          have a3 := Nat.sum_range_choose (2 * m)
          zify at a3 ⊢
          rw [a3] at a1
          simp only [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_mul,
            Finset.sum_neg_distrib] at a2
          linarith
        rw [← this, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [Nat.add_mod]
      · refine Finset.prod_congr rfl fun j _ => ?_
        simp
    · rw [roots_card hn]
      simp only [(lam_sign m _).1]
      change N (2 * m) 0 = _
      linarith
    · rw [roots_card hn, z]
      linarith
    · rw [roots_card hn]
      simp only [(lam_sign m _).2.1]
      change N (2 * m) 2 = _
      linarith
  · rw [charPoly_eq hn.pos]
    simp [lam_odd_dim hn]
