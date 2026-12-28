import OMAStatements.S_oeis_a396808
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/37748
-- Source: https://oeis.org/A396808
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PowerSeries

abbrev F₂ := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))

-- Frobenius doubles each exponent. Away from the initial X, this
-- reduces the support question to a smaller coefficient.
lemma dyadic {B : F₂} (h : B = X + B^2) (n : ℕ) (hn : 0 < n) :
    coeff n B = 1 ↔ ∃ k : ℕ, n = 2^k := by
  have sqB : B^2 = expand 2 (by decide) B := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := B) 2 (by decide)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h,map_add,sqB,coeff_expand,coeff_X]
    by_cases e : n = 1
    · subst n; exact iff_of_true (by norm_num) ⟨0,rfl⟩
    rw [if_neg e,zero_add]
    constructor
    · intro q
      split at q
      · obtain ⟨j,hj⟩ := (ih (n/2) (by omega) (by omega)).mp q
        exact ⟨j+1,by rw [pow_succ,← hj]; omega⟩
      · exact (zero_ne_one q).elim
    · rintro ⟨_|j,rfl⟩
      · exact (e rfl).elim
      · rw [if_pos (dvd_pow_self 2 (Nat.succ_ne_zero j))]
        apply (ih _ (by omega) (by omega)).mpr
        exact ⟨j,by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]⟩
-- Original proof by @Volkopat.
open OMA.S_oeis_a396808

theorem OMA.solution : type_of% @OMA.S_oeis_a396808.main := by
  intro A z c a n hn
  let B := red A
  have b : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [B,red,coeff_map,z,coeff_zero_eq_constantCoeff]
  have u : coeff 1 B = 1 := by simp [B,red,coeff_map,c]
  have sq (G : F₂) (i : ℕ) : coeff i (G^2) =
      if 2 ∣ i then coeff (i/2) G else 0 := by
    rw [show G^2 = expand 2 (by decide) G by
      simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f:=G) 2 (by decide)).symm,
      coeff_expand]
  have rel (i : ℕ) (h : 1 < i) : ((i:ZMod 2)+1)*coeff i (B^(i+1)) =
      i*coeff i (B^(i+2)) := by
    simpa [B,red,← map_pow,coeff_map] using congrArg (Int.castRingHom (ZMod 2)) (a i h)
  have ev (k) (h : 0 < k) : coeff (2*k) (B^(2*k+1)) = 0 := by
    simpa [show (2:ZMod 2)=0 by decide] using rel (2*k) (by omega)
  have diag (i) (h : 0 < i) : coeff i (B^(i+1)) = 0 := by
    rcases Nat.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [← two_mul]; exact ev k (by omega)
    · rw [show 2*k+1+1 = (k+1)*2 by omega,pow_mul,sq,if_neg (by omega)]
  -- Test the first possible discrepancy after multiplying by an
  -- even power. The other two coefficients reduce to the diagonal.
  rw [← ZMod.intCast_eq_one_iff_odd]
  refine dyadic (B:=B) ?_ n hn
  let D := B-(X+B^2)
  suffices D = 0 from sub_eq_zero.mp this
  ext i
  rw [map_zero]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases l : i ≤ 1
    · obtain _|_|i := i
      · simp [D,coeff_zero_eq_constantCoeff_apply,b]
      · unfold D;rw [map_sub,map_add,coeff_one_X,u,sq,if_neg (by decide)]; simp
      · omega
    have t (k : ℕ) : coeff i D = coeff i (B^(2*k+1)) -
        (coeff i (X*(B^k)^2)+coeff i ((B^(k+1))^2)) := by
      obtain ⟨W,w⟩ := X_pow_dvd_iff.mpr ih
      have f : coeff i D = coeff i (D*(B^k)^2) := by
        rw [w,mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul']
        simp [coeff_zero_eq_constantCoeff_apply,b]
      rw [f,← map_add,← map_sub]
      congr 1
      unfold D; rw [show 2*k+1=k*2+1 by omega,pow_succ B (k*2),pow_mul,pow_succ B k]; ring
    rcases Nat.even_or_odd i with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [← two_mul] at t ⊢
      rw [t k,ev k (by omega),sq,if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (by decide),diag k (by omega)]
      rw [show 2*k = (2*k-1)+1 by omega,coeff_succ_X_mul,sq,if_neg (by omega)]
      simp
    · have g := rel (2*k+1) (by omega)
      have v : coeff (2*k+1) (B^(2*(k+1)+1)) = 0 := by
        rw [show 2*(k+1)+1=2*k+1+2 by omega]
        simpa [one_add_one_eq_two,show (2:ZMod 2)=0 by decide] using g.symm
      rw [t (k+1),v,coeff_succ_X_mul,sq,sq,if_neg (by omega : ¬2 ∣ 2*k+1),
        if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide),diag k (by omega)]
      simp
