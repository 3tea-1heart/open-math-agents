import OMAStatements.S_mo_323635
import Mathlib

-- Problem: mo-323635
-- Upstream: https://mathoverflow.net/questions/323635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



section

open OMA.S_mo_323635

namespace OMA.Aux_mo_323635

lemma exactQuad (p q : ℤ) (n : ℕ) (hg : Int.gcd (p^2 - 4 * q) n = 1) (k : ℕ) :
    IsExactAt (hochschildQuad p q n) k := by
  obtain ⟨u,v,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hu := congrArg (Int.cast : ℤ → ZMod n) h
  simp at hu
  intro ⟨a,b⟩ hx
  obtain hk | hk := Nat.mod_two_eq_zero_or_one k
  · refine ⟨((u : ZMod n) * (p * a - 2 * q * b), u * (2 * a - p * b)), ?_⟩
    simp [hochschildQuad, Nat.add_mod, hk, quadDerivMul, zmodSqAb]
    exact ⟨by linear_combination a * hu, by linear_combination b * hu⟩
  · refine ⟨(0,0), ?_⟩
    simp [hochschildQuad, Nat.add_mod, hk, quadDerivMul, zmodSqAb] at hx ⊢
    exact ⟨by linear_combination a * hu - u * p * hx.1 + 2 * u * q * hx.2,
      by linear_combination b * hu - 2 * u * hx.1 + u * p * hx.2⟩

lemma res (p q : ℤ) (k : ℕ) : IsExactAt (quadFreeRes p q) k := by
  intro ⟨a,b,c,d⟩ h
  refine ⟨if k % 2 = 0 then (b,0,d,0) else (b,d,0,0), ?_⟩
  rcases k with _|j
  · simp [quadFreeRes, quadEnvMu, quadEnvMulU, quadRingAb] at h ⊢
    grind
  obtain hj | hj := Nat.mod_two_eq_zero_or_one j <;>
    simp [quadFreeRes, Nat.add_mod, hj, quadEnvMulU, quadEnvMulV, quadEnvAb] at h ⊢ <;> grind

lemma ram (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) (k : ℕ) :
    HomologySuccIso (hochschildQuad 0 1 n) k (zmodSqAb 2) := by
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero he
  obtain hk | hk := Nat.mod_two_eq_zero_or_one k
  · let f := ZMod.castHom hd (ZMod 2)
    have twice (x : ZMod n) : f x = 0 ↔ ∃ y : ZMod n, 2*y = x := by
      constructor
      · obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
        rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        rintro ⟨t,rfl⟩
        exact ⟨t, by push_cast; rfl⟩
      · rintro ⟨y,rfl⟩
        rw [map_mul, map_ofNat]
        exact zero_mul _
    refine ⟨fun x => (f x.1, f x.2), fun _ _ _ _ => Prod.ext (map_add f _ _) (map_add f _ _), fun (a,b) => ?_, fun (a,b) _ => ?_⟩
    · obtain ⟨s,rfl⟩ := ZMod.castHom_surjective hd a
      obtain ⟨t,rfl⟩ := ZMod.castHom_surjective hd b
      exact ⟨(s,t), by simp [hochschildQuad,hk], rfl⟩
    · simp [hochschildQuad, Nat.add_mod, hk, quadDerivMul, zmodSqAb, Prod.ext_iff, twice]
      exact fun _ _ => ⟨fun ⟨s,h⟩ => ⟨-s, by simp [← h]⟩, fun ⟨s,h⟩ => ⟨-s, by simp [← h]⟩⟩
  · have : NeZero n := ⟨by omega⟩
    let c : ZMod n := ↑(n/2)
    have hc : c ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have kill : c + c = 0 := by
      rw [← Nat.cast_add, show n/2 + n/2 = n by omega, ZMod.natCast_self]
    have two (x : ZMod n) (hx : 2*x = 0) : x = 0 ∨ x = c :=
      ((ZMod.neg_eq_self_iff x).1 (neg_eq_of_add_eq_zero_left (by rwa [← two_mul]))).imp_right
        fun h => by simp only [c, show n/2 = x.val by omega, ZMod.natCast_zmod_val]
    let f (x : ZMod n) : ZMod 2 := if x = 0 then 0 else 1
    have sec (t : ZMod 2) : ∃ y : ZMod n, 2*y = 0 ∧ f y = t := by
      fin_cases t
      exacts [⟨0, mul_zero _, if_pos rfl⟩, ⟨c, by simp [two_mul, kill], if_neg hc⟩]
    refine ⟨fun x => (f x.1, f x.2), fun (a,b) (c,d) hx hy => ?_, fun (a,b) => ?_, fun (a,b) _ => ?_⟩
    · simp [hochschildQuad,hk,quadDerivMul,zmodSqAb] at hx hy
      have add (x y : ZMod n) (hx : 2*x = 0) (hy : 2*y = 0) : f (x+y) = f x + f y := by
        rcases two x hx with rfl | rfl <;> rcases two y hy with rfl | rfl <;> simp [f, kill, hc]; try rfl
      exact Prod.ext (add a c hx.2 hy.2) (add b d hx.1 hy.1)
    · obtain ⟨x, hx, rfl⟩ := sec a
      obtain ⟨y, hy, rfl⟩ := sec b
      exact ⟨(x,y), by simp [hochschildQuad,hk,quadDerivMul,zmodSqAb,hx,hy], rfl⟩
    · simp [hochschildQuad,Nat.add_mod,hk,zmodSqAb,f,Prod.ext_iff,eq_comm]

end OMA.Aux_mo_323635

open OMA.Aux_mo_323635

theorem OMA.solution : type_of% @OMA.S_mo_323635.main := by
  refine ⟨fun n _ => ⟨?_, fun k x hx => ⟨x, by
      obtain h | h := Nat.mod_two_eq_zero_or_one k <;> simp [hochschildZ, Nat.add_mod, h] at hx ⊢
      exacts [rfl, hx.symm]⟩⟩,
    fun p q => ⟨fun (a,b) => ⟨(a,b,0,0), by simp [quadEnvMu,quadRingAb]⟩, res p q⟩,
    fun p q n _ => ⟨?_, exactQuad p q n⟩,
    fun n hn => ⟨fun ho => exactQuad 0 1 n ((Nat.coprime_two_left.2 (Nat.odd_iff.2 ho)).pow_left 2), ram n hn⟩⟩
  all_goals exact ⟨⟨id, fun _ _ => rfl⟩, fun h => ⟨h,rfl⟩, fun z =>
    ⟨fun h => ⟨z,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩⟩

end
