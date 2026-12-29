import OMAStatements.S_oeis_a026572

open OMA.S_oeis_a026572

-- Centre the rows. At displacement i a horizontal step is allowed
-- exactly when i has the prescribed parity.
private def W : ℕ → ℤ → ℤ
  | 0,i => if i=0 then 1 else 0
  | n+1,i => W n (i-1) + W n (i+1) + if i%2=0 then W n i else 0

private lemma sym (n : ℕ) (i : ℤ) : W n (-i) = W n i := by
  induction n generalizing i with
  | zero => simp [W]
  | succ n ih =>
    rw [W,W,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,
      show -i%2=i%2 by omega,ih,ih,ih]
    ring

private lemma far (n : ℕ) (i : ℤ) (h : n < i) : W n i = 0 := by
  induction n generalizing i with
  | zero => simp [W,show i ≠ 0 by omega]
  | succ n ih => simp (disch := omega) [W,ih]

private lemma edge (n : ℕ) : W n n = 1 ∧ W n (n-1) = ((n+1)/2 : ℕ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [W]
    push_cast
    simp (disch := omega) only [add_sub_cancel_right,ih.1,ih.2,far]
    split_ifs <;> omega

private lemma matchRow (n k : ℕ) (h : k ≤ 2*n) : (T n k : ℤ) = W n ((n:ℤ)-k) := by
  induction n generalizing k with
  | zero => have : k=0 := by omega
            subst k
            decide
  | succ n ih =>
    rw [T,if_neg (by omega)]
    split
    · rename_i e
      rcases e with rfl | rfl
      · simpa using (edge (n+1)).1.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1):ℕ) = -↑(n+1:ℕ) by omega,sym,(edge _).1]
      rfl
    split
    · rename_i e
      rcases e with rfl | rfl
      · exact (edge (n+1)).2.symm
      rw [show (↑(n+1:ℕ):ℤ)- ↑(2*(n+1)-1:ℕ) = -(↑(n+1:ℕ)-1) by omega,sym,(edge _).2]
    rw [W]
    have hh : ((↑(n+1:ℕ):ℤ)-k)%2=0 ↔ (n+1+k)%2=0 := by omega
    rw [if_congr hh rfl rfl]
    split <;> simp (disch := omega) only [Nat.cast_add,ih,Nat.cast_sub (show 2 ≤ k by omega),
      Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,Nat.cast_ofNat] <;> ring_nf

-- Two steps eliminate the odd columns.
private lemma step (n : ℕ) (i : ℤ) :
    W (n+2) (2*i) = W (n+1) (2*i) + W n (2*(i-1)) + 2*W n (2*i) + W n (2*(i+1)) := by
  simp (disch := omega) only [W,if_pos,if_neg]
  ring_nf

private def E : ℕ → ℤ → ℤ
  | 0,i | 1,i => if i=0 then 1 else 0
  | n+2,i => E (n+1) i + E n (i-1) + 2*E n i + E n (i+1)

private lemma negE (n : ℕ) (i : ℤ) : E n (-i) = E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero | one => simp [E]
  | more n ih jh =>
    rw [E,E,show -i-1=-(i+1) by ring,show -i+1=-(i-1) by ring,jh,ih,ih,ih]
    ring

private lemma evenCol (n : ℕ) (i : ℤ) : W n (2*i) = E n i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [W,E]
  | one => simp [W,E]; split_ifs <;> omega
  | more n ih jh => rw [step,jh,ih,ih,ih]; rfl

-- A first-order relation between adjacent columns. Its left side
-- satisfies the same two-step recursion as E, with zero initial rows.
private lemma row (n : ℕ) (i : ℤ) :
    ((n:ℤ)+1+2*i)*E (n+1) i - (n+1+i)*E n i -
    (n+3-2*i)*E (n+1) (i-1) + (n+2-i)*E n (i-1) = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [E]; split_ifs <;> omega
  | one => simp [E]; split_ifs <;> omega
  | more n ih jh =>
    linear_combination (norm := (simp only [E,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      add_sub_cancel_right,sub_add_cancel]; ring))
      jh i + ih (i-1) + 2*ih i + ih (i+1)

private lemma closed (n : ℕ) (h : 3 ≤ n+1) :
    (a (n+1) : ℤ) = E n 1 + E n 2 := by
  rw [a,matchRow _ _ (by omega),show (↑(n+1:ℕ):ℤ)-↑(n+1-3:ℕ)=3 by omega,W]
  norm_num
  exact congrArg₂ (· + ·) (evenCol n 1) (evenCol n 2)

open PowerSeries
private noncomputable def F := mk fun n => (E n 0 : ℚ)

-- Applying the adjacent-column identity at i=1 gives the first-order
-- differential equation for the middle column.
set_option maxHeartbeats 1600000 in
private lemma ode : (1-2*X-3*X^2+4*X^3)*derivative ℚ F + (-1-3*X+6*X^2)*F = 0 := by
  ext n
  rcases n with _|_|_|n <;>
    simp (disch := omega) [sub_mul,add_mul,mul_assoc,← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul',coeff_derivative,F,E,negE,-coeff_zero_eq_constantCoeff] <;> norm_num [E,negE]
  have h := row (n+1) 1
  norm_num [E,negE] at h
  replace h := congrArg (Int.cast (R := ℚ)) h
  push_cast at h
  linear_combination 2*h

private lemma dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

private lemma f0 : constantCoeff F = 1 := by simp [F,← coeff_zero_eq_constantCoeff_apply,E]

private lemma quad : F^2*(1-2*X-3*X^2+4*X^3) = 1 := by
  have h : derivative ℚ (F^2*(1-2*X-3*X^2+4*X^3)) = 0 := by
    simp [Derivation.leibniz,Derivation.leibniz_pow,dnum 2,dnum 3,dnum 4]
    linear_combination 2*F*ode
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,f0]
  | succ n =>
    have z := congrArg (coeff n) h
    rw [coeff_derivative,map_zero,mul_eq_zero] at z
    rw [coeff_one,if_neg (by omega)]
    exact z.resolve_right (by positivity)

private lemma rad_const : constantCoeff ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) = 0 := by
  rw [map_sub, map_mul, PowerSeries.constantCoeff_inv]
  simp

private lemma S_sq : S ^ 2 = (X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ := by
  have ha : HasSubst ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) :=
    HasSubst.of_constantCoeff_zero' rad_const
  rw [S, ← subst_pow ha, pow_two (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)),
    ← PowerSeries.binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num, PowerSeries.binomialSeries_nat, pow_one,
    ← coe_substAlgHom ha, map_add, map_one, coe_substAlgHom ha, subst_X ha]
  ring

private lemma S_const : constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' rad_const
  have h := constantCoeff_subst ha (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))
  rw [finsum_eq_single _ 0] at h
  · refine h.trans ?_
    simp
  · intro d hd
    have h0 : MvPowerSeries.constantCoeff ((X - 1) * (4 * X ^ 2 + X - 1 : PowerSeries ℚ)⁻¹ - 1) = 0 :=
      rad_const
    rw [map_pow, h0, zero_pow hd, smul_zero]

private lemma root : S = (1-X)*F := by
  have hinv : (4 * X ^ 2 + X - 1 : ℚ⟦X⟧) * (4 * X ^ 2 + X - 1 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have h : (S - (1-X)*F) * (S + (1-X)*F) = 0 := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hinv)
    rw [mul_zero]
    linear_combination (4*X^2+X-1)*S_sq + (X-1)*hinv + (1-X)*quad
  rcases mul_eq_zero.mp h with h|h
  · exact sub_eq_zero.mp h
  have e := congrArg constantCoeff h
  simp [S_const,f0] at e

set_option maxHeartbeats 1800000 in
private lemma gf : X ^ 3 * mk (fun n => if 3 ≤ n then (a n : ℚ) else 0) =
    C (1 / 2 : ℚ) * ((-3 * X ^ 2 - X + 1) * S - 1 + X + X ^ 2) := by
  rw [root]
  have e : (-3*X^2-X+1)*((1-X)*F) = (1-2*X-2*X^2+3*X^3)*F := by ring
  rw [e]
  ext n
  rcases n with _|_|_|_|_|_|n <;>
    simp (disch := omega) [sub_mul,add_mul,mul_assoc,← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul',coeff_one,coeff_X_pow,coeff_X,F,E,negE,-coeff_zero_eq_constantCoeff] <;> norm_num [E,negE]
  have t : (a (n+3) : ℚ) = (E (n+2) 1 : ℚ) + E (n+2) 2 := by
    exact_mod_cast closed (n+2) (by omega)
  rw [t]
  norm_num [E,negE]
  ring

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026572.main := by
  refine ⟨gf,?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+6 := ⟨n-6,by omega⟩
  simp only [Nat.reduceSubDiff]
  rw [closed (m+5) (by omega),closed (m+4) (by omega),closed (m+3) (by omega),
    closed (m+2) (by omega),closed (m+1) (by omega),closed m (by omega)]
  linear_combination (norm := (norm_num [E,negE]; ring))
    2*row m 1 - row m 3 + row m 4
