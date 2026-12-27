import OMAStatements.S_oeis_a374568
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Two

open OMA.S_oeis_a374568 PowerSeries

abbrev S := PowerSeries (ZMod 2)
noncomputable abbrev φ := map (Int.castRingHom (ZMod 2))

theorem minus (a b : S) : a-b = a+b := by
  ext
  rw [map_sub,map_add,CharTwo.sub_eq_add]

theorem frob (f : S) : expand 2 (by decide) f = f^2 := by
  simpa [expand] using (MvPowerSeries.map_frobenius_expand (f:=f) 2 (by decide))

-- The finite coefficient formula is the usual power series substitution.
theorem compose (A G : PowerSeries ℤ) (g : constantCoeff G = 0) :
    φ (psComp A G) = (φ A).subst (φ G) := by
  have p := HasSubst.of_constantCoeff_zero g
  have e : psComp A G = A.subst G := by
    ext n
    rw [psComp,coeff_mk,coeff_subst' p]
    simp only [smul_eq_mul]
    symm
    refine finsum_eq_sum_of_support_subset _ fun k h => ?_
    obtain ⟨B,rfl⟩ := X_dvd_iff.mpr g
    by_contra b
    simp only [Finset.mem_coe,Finset.mem_range] at b
    exact h (by dsimp only; rw [mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero])
  rw [e]
  exact map_subst p A

theorem support {A : S} (h : A^4=A-X) (n : ℕ) (hn : 0<n) :
    coeff n A=1 ↔ ∃ k : ℕ, n=4^k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have q : expand 4 (by decide) A = A^4 := by
      change expand (2*2) (Nat.mul_ne_zero (by decide) (by decide)) A = A^(2*2)
      rw [expand_mul 2 (by decide) 2 (by decide),frob,frob,pow_mul]
    have e := congrArg (coeff n) (sub_eq_iff_eq_add.mp (q.trans h).symm)
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases p : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg p,add_zero] at e
    rw [e]
    constructor
    · split
      · intro l
        obtain ⟨k,r⟩ := (ih (n/4) (by omega) (by omega)).mp l
        exact ⟨k+1,by rw [pow_succ]; omega⟩
      · simp
    · rintro ⟨_|k,hk⟩
      · simp [p] at hk
      rw [pow_succ] at hk
      rw [if_pos (by omega)]
      exact (ih (n/4) (by omega) (by omega)).mpr ⟨k,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a374568.main := by
  intro A ⟨z,h⟩ n
  let G : S := X+X^2
  have g : constantCoeff G = 0 := by simp [G]
  have o : IsUnit (coeff 1 G) := by simp [G,coeff_X_pow]
  let F : S := (φ A).subst G
  have e : X = F - F^2 := by
    have p := congrArg φ h
    rw [map_X,map_sub,map_pow,compose _ _ (by simp),compose _ _ (by simp),
      map_add,map_sub,map_pow,map_X,minus (X:S)] at p
    exact p
  -- Squaring X = F-F² and adding yields the fourth-power equation at G.
  have d : F^4 = F-G := by
    have p := congrArg (expand 2 (by decide)) e
    rw [map_sub,frob,frob,frob,← pow_mul] at p
    unfold G
    change X^2=F^2-F^4 at p
    rw [p,e]; ring
  let B := G.substInvOfIsUnit o
  have q : HasSubst B := .substInvOfIsUnit G o
  have a : G.subst B = X := subst_substInvOfIsUnit_right G g o
  have r : F.subst B = φ A := by
    unfold F
    rw [subst_comp_subst_apply (.of_constantCoeff_zero g) q,a,X_subst]
  have l := congrArg (substAlgHom (R:=ZMod 2) q) d
  rw [map_pow,map_sub,coe_substAlgHom,r,a] at l
  rw [← Int.odd_iff,← ZMod.intCast_eq_one_iff_odd]
  change (Int.castRingHom (ZMod 2)) (coeff n A)=1 ↔ _
  rw [← coeff_map]
  by_cases hn : 0<n
  · exact support l n hn
  obtain rfl : n=0 := by omega
  rw [coeff_map,z,map_zero]
  simp
  exact fun k => (pow_ne_zero k (by decide : (4:ℕ)≠0)).symm
