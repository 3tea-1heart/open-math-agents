import OMAStatements.S_oeis_a396806
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Choose

-- Credit: @Volkopat (original proof)
-- Credit: @MMexicann, @matteson and @AbelCz (earlier shortenings)
-- Credit: @StarrySky123123 (finite coefficient congruence via differentiation)
-- Source: https://oeis.org/A396806 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/28365
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/132528

namespace OMA.Hanna806

open PowerSeries

abbrev S := PowerSeries ℚ
noncomputable def jet (f : S) (n : ℕ) := (n.factorial : ℚ) * coeff n f

def congruent (x y : ℚ) := ∃ a b : ℤ, x = (a : ℚ) ∧ y = (b : ℚ) ∧ a ≡ b [ZMOD 2]
def same (n : ℕ) (f g : S) := ∀ i ≤ n, congruent (jet f i) (jet g i)

lemma congruent.mul {x y u v : ℚ} (h : congruent x y) (k : congruent u v) :
    congruent (x*u) (y*v) := by
  obtain ⟨a,b,rfl,rfl,hab⟩ := h
  obtain ⟨c,d,rfl,rfl,hcd⟩ := k
  exact ⟨a*c,b*d, by push_cast; rfl, by push_cast; rfl, hab.mul hcd⟩

lemma congruent.sum (s : Finset ℕ) (f g : ℕ → ℚ)
    (h : ∀ i ∈ s, congruent (f i) (g i)) :
    congruent (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose! a b ha hb hh using h
  exact ⟨∑ i ∈ s, a i, ∑ i ∈ s, b i, by rw [Int.cast_sum]; exact Finset.sum_congr rfl ha,
    by rw [Int.cast_sum]; exact Finset.sum_congr rfl hb, Int.ModEq.sum hh⟩

lemma same.trans {n : ℕ} {f g h : S} (u : same n f g) (v : same n g h) : same n f h := by
  intro i hi
  obtain ⟨a,b,ha,hb,hab⟩ := u i hi
  obtain ⟨c,d,hc,hd,hcd⟩ := v i hi
  have he : b = c := by exact_mod_cast hb.symm.trans hc
  subst c
  exact ⟨a,d,ha,hd,hab.trans hcd⟩

lemma jet_deriv (f : S) (n : ℕ) : jet (derivative ℚ f) n = jet f (n+1) := by
  unfold jet
  rw [coeff_derivative,Nat.factorial_succ]
  push_cast
  ring

lemma jet_mul (f g : S) (n : ℕ) : jet (f*g) n =
    ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ) * jet f j * jet g (n-j) := by
  unfold jet
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℚ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  field_simp

lemma same.mul {n : ℕ} {a b f g : S} (h : same n a b) (k : same n f g) :
    same n (a*f) (b*g) := by
  intro i hi
  rw [jet_mul,jet_mul]
  apply congruent.sum
  intro j hj
  have hz : congruent (i.choose j : ℚ) (i.choose j : ℚ) :=
    ⟨i.choose j, i.choose j, by simp, by simp, Int.ModEq.refl _⟩
  rw [Finset.mem_range] at hj
  exact (hz.mul (h j (by omega))).mul (k _ (by omega))

lemma same.deriv {n : ℕ} {a b : S} (h : same (n+1) a b) :
    same n (derivative ℚ a) (derivative ℚ b) := by
  intro j hj
  rw [jet_deriv,jet_deriv]
  exact h _ (by omega)

lemma coeff0 (f g : S) (hg : constantCoeff g = 0) : coeff 0 (subst g f) = coeff 0 f := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

/-- Congruence through order n is preserved by substitution. The chain rule
reduces this to the product formula one order lower. -/
lemma compose {n : ℕ} {a b f g : S} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (h : same n a b) (k : same n f g) :
    same n (subst a f) (subst b g) := by
  induction n generalizing a b f g with
  | zero =>
    intro j hj
    have hh := k 0 le_rfl
    rw [show j = 0 by omega, jet, jet, coeff0 _ _ ha, coeff0 _ _ hb]
    exact hh
  | succ n ih =>
    intro j hj
    cases j with
    | zero =>
      rw [jet,jet,coeff0 _ _ ha,coeff0 _ _ hb]
      exact k 0 (by omega)
    | succ j =>
      rw [← jet_deriv, ← jet_deriv, derivative_subst (HasSubst.of_constantCoeff_zero ha),
        derivative_subst (HasSubst.of_constantCoeff_zero hb)]
      exact ((ih ha hb (fun i hi => h i (by omega)) k.deriv).mul h.deriv) j (by omega)

noncomputable def F : S := X * exp ℚ

lemma F_zero : constantCoeff F = 0 := by simp [F]

lemma F_coeff (n : ℕ) : coeff n F = (n : ℚ) / n.factorial := by
  cases n with
  | zero => simp [F]
  | succ n =>
    rw [F, coeff_succ_X_mul, coeff_exp,Algebra.algebraMap_self_apply,Nat.factorial_succ]
    push_cast
    field_simp

lemma F_jet (n : ℕ) : jet F n = (n : ℚ) := by
  rw [jet,F_coeff]
  field_simp

lemma double_coeff (n : ℕ) : jet (subst F F) n =
    ((∑ k ∈ Finset.range (n+1), (k : ℤ) * (n.choose k : ℤ) * (k : ℤ)^(n-k) : ℤ) : ℚ) := by
  rw [jet, coeff_subst' (HasSubst.of_constantCoeff_zero F_zero),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1)) ?_,
    Finset.mul_sum, Int.cast_sum]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [F_coeff, F, mul_pow, coeff_X_pow_mul', if_pos hkn, exp_pow_eq_rescale_exp,
      coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul]
    push_cast
    rw [Nat.cast_choose ℚ hkn]
    field_simp
  · intro k hk
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at h
    exact hk (by dsimp only; rw [F,mul_pow,coeff_X_pow_mul',if_neg (by omega),smul_zero])

lemma sum_mul_choose (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), k * Nat.choose n k = n * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, zero_mul, add_zero]
  have h (k : ℕ) : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
    rw [Nat.mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]
  simp_rw [h, ← Finset.mul_sum, Nat.sum_range_choose]

lemma involution (n : ℕ) : same n (subst F F) X := by
  intro i _
  rw [double_coeff]
  refine ⟨_,if i=1 then 1 else 0, rfl, ?_, ?_⟩
  · by_cases h : i=1 <;> simp [jet,coeff_X,h]
  have hp : ∀ k e : ℕ, (k : ℤ) * (k : ℤ)^e ≡ (k : ℤ) [ZMOD 2] := by
    intro k e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, ← mul_assoc]
      apply (ih.mul_right (k : ℤ)).trans
      unfold Int.ModEq
      rw [Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one (k:ℤ) with h|h <;> simp [h]
  apply Int.ModEq.trans (b := ((∑ k ∈ Finset.range (i+1), k * i.choose k : ℕ) : ℤ))
  · rw [Nat.cast_sum]
    apply Int.ModEq.sum
    intro k _
    rw [mul_right_comm, Nat.cast_mul]
    exact (hp k _).mul_right _
  rcases i with _|_|m
  · simp
  · simp [Finset.sum_range_succ]
  rw [sum_mul_choose _ (by omega), if_neg (by omega)]
  have h2 : 2 ∣ (m+2)*2^(m+2-1) :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast h2)

end OMA.Hanna806

open PowerSeries OMA.Hanna806 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396806.main := by
  intro a A hA ha0 hEq
  have ht (n : ℕ) : jet A n = (a n : ℚ) := by
    rw [jet,hA,coeff_mk]
    field_simp
  have h0 : constantCoeff A = 0 := by
    rw [← coeff_zero_eq_constantCoeff, hA, coeff_mk, ha0]
    simp
  have hZ (k : ℕ) : constantCoeff ((subst A)^[k] A) = 0 := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← coeff_zero_eq_constantCoeff, coeff0 _ _ h0,
        coeff_zero_eq_constantCoeff, ih]
  have induction_step (n : ℕ) : same n A F := by
    induction n with
    | zero =>
      intro i hi
      rw [show i=0 by omega, ht, F_jet, ha0]
      exact ⟨0,0,by simp,by simp,Int.ModEq.refl _⟩
    | succ n ih =>
      have even {G : S} (h : same n G F) : same n (subst A G) X :=
        (compose h0 F_zero ih h).trans (involution n)
      have odd {G : S} (h : same n G X) : same n (subst A G) F := by
        simpa only [subst_X (HasSubst.of_constantCoeff_zero F_zero)]
          using compose h0 F_zero ih h
      have h6 : same n ((subst A)^[5] A) X := even (odd (even (odd (even ih))))
      have e : same n (exp ℚ) (exp ℚ) := by
        intro k _
        have he : jet (exp ℚ) k = 1 := by rw [jet,coeff_exp,Algebra.algebraMap_self_apply]; field_simp
        rw [he]
        exact ⟨1,1,by simp,by simp,Int.ModEq.refl _⟩
      have hE := compose (hZ 5) constantCoeff_X h6 e
      rw [X_subst] at hE
      intro j hj
      rcases j with _|j
      · exact ih 0 (by omega)
      have hx : A = X * subst ((subst A)^[5] A) (exp ℚ) := hEq
      have aux (g : S) : jet (X*g) (j+1) = ((j+1 : ℕ) : ℚ) * jet g j := by
        rw [jet,coeff_succ_X_mul,jet,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
      rw [hx,F,aux,aux]
      have hn : congruent ((j+1 : ℕ) : ℚ) ((j+1 : ℕ) : ℚ) :=
        ⟨j+1,j+1,by simp,by simp,Int.ModEq.refl _⟩
      exact hn.mul (hE j (by omega))
  intro n _
  have h := induction_step n n le_rfl
  rw [ht, F_jet] at h
  obtain ⟨u,v,hu,hv,huv⟩ := h
  have ha : a n = u := by exact_mod_cast hu
  have hb : (n : ℤ) = v := by exact_mod_cast hv
  rw [Int.odd_iff,Nat.odd_iff]
  unfold Int.ModEq at huv
  omega
