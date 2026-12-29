import OMAStatements.S_mo_323921
import Mathlib

-- Problem: mo-323921
-- Upstream: https://mathoverflow.net/questions/323921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_323921
open OMA.S_mo_323921 Module

lemma sg (n : ℕ) : inSemigroup n ↔ (n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n) := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> omega
  · intro h
    obtain h | h | h | h | h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    exacts [⟨n/5,0,0,0,by omega⟩, ⟨n/5-1,1,0,0,by omega⟩, ⟨n/5-1,0,1,0,by omega⟩,
      ⟨n/5-1,0,0,1,by omega⟩, ⟨n/5-2,0,2,0,by omega⟩]

lemma si (z : ℤ) : inSemigroupInt z ↔ z = 0 ∨ (5 ≤ z ∧ z ≤ 8) ∨ 10 ≤ z := by
  simp only [inSemigroupInt, sg]
  exact ⟨fun ⟨n,h,g⟩ => by omega, fun h => ⟨z.toNat,by omega,by omega⟩⟩

instance : DecidablePred inSemigroupInt := fun z => decidable_of_iff _ (si z).symm

lemma hom (d : ℤ) (v : Fin 5 → ℚ) : v ∈ HomSub d ↔
    (∀ i, ¬ inSemigroupInt (genWeight i + d) → v i = 0) ∧
    v 1 = v 0 + v 2 ∧ v 4 = v 1 + v 3 := by
  change (_ ∧ syzMat.mulVec v = 0) ↔ _
  refine and_congr_right fun _ => ?_
  simp [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, syzMat]
  exact ⟨fun ⟨a,b,c⟩ => by constructor <;> linarith, fun ⟨a,b⟩ => by refine ⟨?_,?_,?_⟩ <;> linarith⟩

lemma hsj : syzMat * jacMat = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [syzMat, jacMat, Fin.sum_univ_succ] <;> norm_num

lemma incl (d : ℤ) : JacSub d ≤ HomSub d := by
  rintro _ ⟨c,hc,rfl⟩
  refine ⟨fun i hi => show ∑ k, jacMat i k * c k = 0 from Finset.sum_eq_zero fun k _ => ?_,
    (Matrix.mulVec_mulVec c _ _).trans (by rw [hsj, Matrix.zero_mulVec])⟩
  by_cases h : jacMat i k = 0
  · rw [h, zero_mul]
  have g : inSemigroupInt (genWeight i - varWeight k) := by
    revert h
    fin_cases i <;> fin_cases k <;> decide
  refine mul_eq_zero_of_right _ (hc k fun g' => hi ?_)
  rw [si] at g g' ⊢
  omega

lemma dim {n : ℕ} {ι : Type} [Fintype ι] (S : Submodule ℚ (Fin n → ℚ)) (p : ι → Fin n)
    (inj : ∀ v ∈ S, (∀ i, v (p i) = 0) → v = 0)
    (sur : ∀ x : ι → ℚ, ∃ v ∈ S, ∀ i, v (p i) = x i) : finrank ℚ S = Fintype.card ι := by
  rw [← finrank_fintype_fun_eq_card ℚ]
  refine (LinearEquiv.ofBijective ((LinearMap.funLeft ℚ ℚ p).domRestrict S) ⟨?_, fun x => ?_⟩).finrank_eq
  · exact LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v h => Subtype.ext (inj v v.2 (congrFun h)))
  · obtain ⟨v,hv,h⟩ := sur x
    exact ⟨⟨v,hv⟩,funext h⟩

lemma supp {n : ℕ} (S : Submodule ℚ (Fin n → ℚ)) (P : Fin n → Prop) [DecidablePred P]
    (h : ∀ v, v ∈ S ↔ ∀ i, ¬ P i → v i = 0) : finrank ℚ S = (Finset.univ.filter P).card := by
  rw [← Fintype.card_subtype]
  refine dim S Subtype.val (fun v hv g => funext fun i => ?_) fun x =>
    ⟨fun i => if hi : P i then x ⟨i,hi⟩ else 0, (h _).2 fun i hi => dif_neg hi, fun i => dif_pos i.2⟩
  by_cases hi : P i
  exacts [g ⟨i,hi⟩, (h v).1 hv i hi]

lemma jdim (d : ℤ) (j : Fin 4) (hj : ¬ inSemigroupInt (varWeight j + d)) :
    finrank ℚ (JacSub d) = (Finset.univ.filter fun j => inSemigroupInt (varWeight j + d)).card := by
  rw [← supp (DerSub d) _ fun _ => Iff.rfl, JacSub, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun c h => ?_))
  have := c.2 j hj
  change jacMat.mulVec c.1 = 0 at h
  simp [jacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, funext_iff, Fin.forall_fin_succ] at h
  obtain ⟨_,_,_,_,_⟩ := h
  ext i
  fin_cases j <;> fin_cases i <;> simp at this ⊢ <;> linarith

lemma hdim (d : ℤ) (h1 : -9 ≤ d) (h2 : d ≤ -2) : finrank ℚ (HomSub d) + 2 =
    (Finset.univ.filter fun i => inSemigroupInt (genWeight i + d)).card := by
  let V : Submodule ℚ (Fin 5 → ℚ) := Submodule.pi {i | ¬ inSemigroupInt (genWeight i + d)} fun _ => ⊥
  let f := (Matrix.mulVecLin !![(-1 : ℚ),1,-1,0,0; 0,-1,0,-1,1]).domRestrict V
  have m : ∀ j a, inSemigroupInt (genWeight j + d) → Pi.single j a ∈ V :=
    fun j a hj i hi => by
      have : i ≠ j := fun h => hi (h ▸ hj)
      simp [this]
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨j,hj⟩ : ∃ j : Fin 2, inSemigroupInt (genWeight (![0,2] j) + d) := by
      interval_cases d <;> decide
    obtain ⟨k,hk⟩ : ∃ k : Fin 2, inSemigroupInt (genWeight (![3,4] k) + d) := by
      interval_cases d <;> decide
    refine ⟨⟨_, V.add_mem (m _ (-x 0) hj) (m _ (![-x 1, x 1] k) hk)⟩, ?_⟩
    ext i
    fin_cases j <;> fin_cases k <;> fin_cases i <;> simp [f, Matrix.mulVec_add, Matrix.mulVec_single]
  have hk : LinearMap.ker f = (HomSub d).comap V.subtype := by
    ext v
    have : v.1 ∈ HomSub d ↔ v.1 1 = v.1 0 + v.1 2 ∧ v.1 4 = v.1 1 + v.1 3 :=
      (hom d v.1).trans (and_iff_right v.2)
    simp [f, this, funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_succ]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [← supp V (fun i => inSemigroupInt (genWeight i + d)) fun _ => Iff.rfl,
    ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 hf, finrank_top, finrank_fin_fun, hk,
    (Submodule.comapSubtypeEquivOfLe (show HomSub d ≤ V from fun v hv => hv.1)).finrank_eq, add_comm]

lemma rankEq (d : ℤ) : finrank ℚ (T1Space d) + finrank ℚ (JacSub d) =
    finrank ℚ (HomSub d) := by
  rw [← (Submodule.comapSubtypeEquivOfLe (incl d)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

lemma low (d : ℤ) (hd : d < -10) : finrank ℚ (T1Space d) = 0 := by
  have hz : HomSub d = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    obtain ⟨h,a,b⟩ := (hom d v).1 hv
    ext i
    by_contra hi
    have e : ∀ j, j ≠ i → v j = 0 := fun j hj => h j fun hs => hj (by
      have := not_imp_comm.1 (h i) hi
      rw [si] at this hs
      fin_cases i <;> fin_cases j <;> simp [genWeight] at this hs ⊢ <;> omega)
    fin_cases i <;> simp_all
  have := Submodule.finrank_eq_zero.2 hz
  have := rankEq d
  omega

lemma mid (d : ℤ) (h1 : -9 ≤ d) (h2 : d ≤ -2) : finrank ℚ (T1Space d) =
    (Finset.univ.filter fun i => inSemigroupInt (genWeight i + d)).card - 2 -
    (Finset.univ.filter fun j => inSemigroupInt (varWeight j + d)).card := by
  obtain ⟨j,hj⟩ : ∃ j, ¬ inSemigroupInt (varWeight j + d) := by interval_cases d <;> decide
  rw [← hdim d h1 h2, ← jdim d j hj, ← rankEq d]
  omega

lemma high (d : ℤ) (hd : -1 ≤ d) : finrank ℚ (T1Space d) = 0 := by
  have : HomSub d ≤ JacSub d := by
    intro v hv
    obtain ⟨_,a,b⟩ := (hom d v).1 hv
    obtain ⟨j,hj⟩ : ∃ j : Fin 4, ∀ i, ¬ inSemigroupInt (varWeight i + d) → i = j :=
      ⟨if d = 1 then 3 else if d = 2 then 2 else if d = 3 then 1 else 0, fun i hi => by
        rw [si] at hi
        fin_cases i <;> simp [varWeight] at hi ⊢ <;> split_ifs <;> omega⟩
    let c : Fin 4 → ℚ := ![0, (3*v 0+v 2-v 3)/5, (v 0+2*v 2-2*v 3)/5, -(v 0+2*v 2+3*v 3)/5]
    let w : Fin 4 → ℚ := ![5,6,7,8]
    refine ⟨c - (c j / w j) • w, fun i hi => ?_, ?_⟩
    · rw [← hj i hi]
      fin_cases i <;> simp [c,w]
    · rw [Matrix.mulVecLin_apply]
      ext i
      fin_cases i <;> simp [c, w, jacMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith
  have := Submodule.finrank_mono this
  have := rankEq d
  omega

lemma total : (∑ k ∈ Finset.range 9, finrank ℚ (T1Space ((k : ℤ) - 10))) = 10 := by
  have h10 : finrank ℚ (T1Space ((0 : ℕ) - 10)) = 1 := by
    have h : finrank ℚ (HomSub (-10)) = 1 := by
      refine dim (HomSub (-10)) ![(3 : Fin 5)] (fun v hv g => ?_) fun x =>
        ⟨![0,0,0,x 0,x 0], by simp [hom, Fin.forall_fin_succ, genWeight, si], Fin.forall_fin_one.2 rfl⟩
      obtain ⟨h,a,b⟩ := (hom _ v).1 hv
      have := h 0 (by decide)
      have := h 1 (by decide)
      have := h 2 (by decide)
      have : v 3 = 0 := g 0
      ext i
      fin_cases i <;> simp <;> linarith
    have := rankEq (-10)
    rw [h, jdim (-10) 0 (by decide)] at this
    exact this
  rw [Finset.sum_range_succ', h10, Finset.sum_congr rfl fun k (hk : k ∈ Finset.range 8) =>
    mid ((k+1 : ℕ) - 10) (by simp at hk; omega) (by simp at hk; omega)]
  decide

end OMA.Aux_mo_323921

open OMA.S_mo_323921 OMA.Aux_mo_323921 in
theorem OMA.solution : type_of% @OMA.S_mo_323921.main := by
  refine ⟨⟨sg, fun n hn => by rw [sg, sg]; omega, {1,2,3,4,9}, by decide, fun n => by simp [sg]; omega⟩,
    ⟨?_, ?_, hsj⟩, ⟨⟨{0,2,3,4,5}, by decide, fun k => by simp [sg, Fin.forall_fin_succ]; omega⟩, incl,
    fun d hd => hd.elim (low d) (high d), total⟩, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [beMatrix]
  · ext i : 1
    fin_cases i <;> simp [beMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, curveGens] <;> ring
  · intros
    rw [total] at *
    omega
