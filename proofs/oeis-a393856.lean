import OMAStatements.S_oeis_a393856
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring

open OMA.S_oeis_a393856 PowerSeries Finset
namespace Invert
theorem pow_ps {R : Type*} [CommRing R] (g : ℕ → R) :
    ∀ k n, powSeq g k n = PowerSeries.coeff n ((PowerSeries.mk g) ^ k) := by
  intro k
  induction k with
  | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; rfl
  | succ k ih =>
    intro n
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    show ∑ i ∈ Finset.range (n + 1), g i * powSeq g k (n - i) = _
    apply Finset.sum_congr rfl
    intro i _
    simp only [PowerSeries.coeff_mk, ih]

-- The finite composition hypothesis gives a two-sided inverse.
lemma inverse (a : ℕ → ℤ) (hc : ∀ n, comp a (innerSeq a) n = if n = 1 then 1 else 0) :
    subst (mk a) (mk (innerSeq a)) = X := by
  let G := mk (innerSeq a)
  have z : constantCoeff G=0 := rfl
  have t := HasSubst.of_constantCoeff_zero' z
  have e : subst G (mk a)=X := by
    ext n
    rw [coeff_subst' t,finsum_eq_sum_of_support_subset _ (s:=range (n+1))]
    · rw [coeff_X,←hc]
      simp only [comp,pow_ps,G,coeff_mk,smul_eq_mul]
    · intro k h
      apply mem_range.mpr
      by_contra! d
      have v := pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) k
      exact h (by dsimp only; rw [X_pow_dvd_iff.mp v n (by omega),smul_zero])
  have o : IsUnit (coeff 1 G) := by simp [G,innerSeq]
  let H := G.substInvOfIsUnit o
  have u : HasSubst H := .substInvOfIsUnit G o
  have r : subst H G=X := subst_substInvOfIsUnit_right _ z _
  have eq := congrArg (subst H) e
  rw [subst_comp_subst_apply t u,r,X_subst,subst_X u] at eq
  rw [eq]
  exact r

abbrev S := PowerSeries (ZMod 2)

-- In characteristic two A² = A - X characterizes the desired support
-- in positive degrees, by halving an even degree at each step.
theorem support {A : S} (h : A^2 = A-X) (n : ℕ) (p : 0<n) :
    coeff n A = 1 ↔ ∃ k : ℕ, n=2^k := by
  have sq : expand 2 (by decide) A = A^2 := by
    simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply,expand] using
      (MvPowerSeries.map_frobenius_expand (σ:=Unit) (R:=ZMod 2) 2 (by decide) (f:=A))
  have t : A=expand 2 (by decide) A + X := (sub_eq_iff_eq_add.mp (sq.trans h).symm)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) t
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases l : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg l,add_zero] at e
    by_cases d : 2 ∣ n
    · rw [if_pos d] at e
      rw [e]
      have t₁ := ih (n/2) (by omega) (by omega)
      refine t₁.trans ?_
      constructor
      · rintro ⟨k,w⟩; exact ⟨k+1,by rw [pow_succ]; omega⟩
      · rintro ⟨_|k,w⟩
        · simp [l] at w
        rw [pow_succ] at w; exact ⟨k,by omega⟩
    · rw [if_neg d] at e
      rw [e]
      constructor
      · intro z; contradiction
      rintro ⟨_|k,w⟩
      · simp [l] at w
      rw [pow_succ] at w
      omega

end Invert

open Invert in
theorem OMA.solution : type_of% @OMA.S_oeis_a393856.main := by
  intro a z hc n hn
  let B (p : ℕ) := mk fun j => (a j : ZMod p)
  let G (p : ℕ) := mk fun j => (innerSeq a j : ZMod p)
  have bz (p) : constantCoeff (B p)=0 := by simp [B,z]
  have t (p) := HasSubst.of_constantCoeff_zero' (bz p)
  have eq (p) : subst (B p) (G p) = X := by
    let f := Int.castRingHom (ZMod p)
    have h := congrArg (PowerSeries.map f) (inverse a hc)
    rw [map_X] at h
    have s : HasSubst (mk a) := .of_constantCoeff_zero' (by simp [z])
    have r : PowerSeries.map f (subst (mk a) (mk (innerSeq a))) = subst (B p) (G p) :=
      map_subst s (h:=f) _
    exact r.symm.trans h
  constructor
  · let F := B 5
    have e : F+F*subst (-F) F=X := by
      have g : G 5=X+X*rescale (-1) F := by
        ext j
        rcases j with _|_|j
        · simp [G,innerSeq,coeff_zero_eq_constantCoeff_apply]
        · simp [G,innerSeq,coeff_succ_X_mul,F,B,z]
        · simp [G,F,B,innerSeq,coeff_succ_X_mul,coeff_X,pow_succ,show (4:ZMod 5)=-1 by decide]
      have u : HasSubst (-X : PowerSeries (ZMod 5)) := .of_constantCoeff_zero' (by simp)
      have b := eq 5
      rw [g,subst_add (t 5),subst_mul (t 5),subst_X (t 5),rescale_eq_subst,neg_one_smul,
        subst_comp_subst_apply u (t 5),← coe_substAlgHom (t 5),map_neg,substAlgHom_X] at b
      exact b
    -- D = F-X-XF satisfies D(X) = -F(X) D(-F(X)).
    have h (k : ℕ) : X^k ∣ F-X-X*F := by
      induction k with
      | zero => simp
      | succ k ih =>
        have m : constantCoeff (-F)=0 := by simp [F,bz]
        let φ := substAlgHom (R:=ZMod 5) (HasSubst.of_constantCoeff_zero' m)
        have x : φ X = -F := substAlgHom_X _
        have d := map_dvd φ ih
        rw [map_pow,x] at d
        have a : X ∣ -F := X_dvd_iff.mpr m
        rw [pow_succ',show F-X-X*F = -F*φ (F-X-X*F) by
          rw [map_sub,map_sub,map_mul,x,←e]
          simp only [φ,coe_substAlgHom]
          ring]
        exact mul_dvd_mul a ((pow_dvd_pow_of_dvd a k).trans d)
    have diff (i : ℕ) : coeff (i+1) F - (if i+1=1 then 1 else 0) - coeff i F=0 := by
      have d := X_pow_dvd_iff.mp (h (i+2)) (i+1) (by omega)
      rwa [map_sub,map_sub,coeff_succ_X_mul,coeff_X] at d
    have one (i : ℕ) : coeff (i+1) F=1 := by
      induction i with
      | zero => simpa [F,B,z,sub_eq_zero] using diff 0
      | succ i ih => simpa [ih,sub_eq_zero] using diff (i+1)
    have b : (a n : ZMod 5)=↑(1:ℤ) := by
      obtain _|j := n
      · omega
      rw [Int.cast_one]
      simpa only [F,B,coeff_mk] using one j
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (a n) 1 5).mp b
  · have c : a 1=1 := by simpa [comp,sum_range_succ,powSeq,z,innerSeq] using hc 1
    have g : G 2=X-X^2 := by
      ext j
      rcases j with _|_|_|j <;>
        simp [G,innerSeq,coeff_X,coeff_X_pow,c,show (4:ZMod 2)=0 by decide]
    have d := eq 2
    rw [g,subst_sub (t 2),subst_pow (t 2),subst_X (t 2)] at d
    rw [← ZMod.intCast_eq_one_iff_odd]
    have t₂ : B 2 ^ 2 = B 2 - X := by rw [←d]; ring
    simpa only [B,coeff_mk] using support t₂ n hn
