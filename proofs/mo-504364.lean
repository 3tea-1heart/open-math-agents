import OMAStatements.S_mo_504364
import Mathlib

open OMA.S_mo_504364
open scoped BigOperators

namespace OMA.P_mo_504364

lemma zeq {x y : ZPhi} (h : x.re = y.re) (h' : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

lemma sf3 (f : Fin 3 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2) := rfl
lemma sf4 (f : Fin 4 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2)) (f 3) := rfl
lemma sf5 (f : Fin 5 → ZPhi) : sumFin f = ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add ZPhi.zero (f 0)) (f 1)) (f 2)) (f 3)) (f 4) := rfl

def tr (z : ZPhi) : Int := 2 * z.re + z.im
def q (z : ZPhi) : Int := tr (ZPhi.mul z z)

lemma tr_sum {n : Nat} (f : Fin n → ZPhi) : tr (sumFin f) = ∑ i, tr (f i) := by
  induction n with
  | zero => simp [sumFin, tr, ZPhi.zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sumFin]
    have h := ih (fun i => f i.castSucc)
    simp only [tr, ZPhi.add] at *; omega

lemma q_nn (z : ZPhi) : 0 ≤ q z := by
  unfold q tr ZPhi.mul; nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im]

lemma q_z (z : ZPhi) (h : q z = 0) : z = ZPhi.zero := by
  change 2 * (z.re * z.re + z.im * z.im) + (z.re * z.im + z.im * z.re + z.im * z.im) = 0 at h
  have hi : z.im = 0 := (mul_eq_zero.mp (by nlinarith [sq_nonneg (2 * z.re + z.im), sq_nonneg z.im] : z.im * z.im = 0)).elim id id
  rw [hi] at h
  exact zeq ((mul_eq_zero.mp (by nlinarith : z.re * z.re = 0)).elim id id) hi

lemma trIP {n : Nat} (w : Fin n → Nat) (f : Fin n → ZPhi) :
    tr (scaledIP w f f) = ∑ i, (w i : Int) * q (f i) := by
  rw [scaledIP, tr_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [tr, q, ZPhi.mul, ZPhi.smulNat]; ring

lemma green : GreenIsometryExtendsInduction := by
  intro m n idx H G Ind g _ hr hn hg hd θ ht
  have hs := congrArg tr ((hg θ θ).trans (hn θ ht).symm)
  rw [trIP, trIP] at hs
  have hsum : ∑ i : Fin n, (G.classSize i : Int) * (q (g θ i) - q (Ind θ i)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hs, sub_self]
  have eqs (i : Fin n) (h : G.isPReg i = false) : g θ i = Ind θ i := by
    have e := hd θ ht i h
    have er := congrArg ZPhi.re e; have ei := congrArg ZPhi.im e
    simp [cfSub, ZPhi.sub, ZPhi.zero] at er ei; exact zeq (by omega) (by omega)
  have hnon (i : Fin n) : 0 ≤ (G.classSize i : Int) * (q (g θ i) - q (Ind θ i)) := by
    cases h : G.isPReg i
    · rw [eqs i h, sub_self, mul_zero]
    · rw [hr θ ht i h, show q ZPhi.zero = 0 from rfl, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (q_nn _)
  funext i; cases h : G.isPReg i
  · exact eqs i h
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnon i).mp hsum i (Finset.mem_univ i)
    rw [hr θ ht i h] at hz ⊢
    rw [show q ZPhi.zero = 0 from rfl, sub_zero] at hz
    have hp : (0 : Int) < G.classSize i := by exact_mod_cast G.classSize_pos i
    exact q_z _ ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hp))

set_option maxHeartbeats 4000000 in
lemma tables : CharacterTableLaws := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro α β; apply zeq <;> simp [scaledIP, sf3, sf5, a5ClassSize, s3ClassSize, indS3, resS3,
      ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero] <;> ring
  · intro α β; apply zeq <;> simp [scaledIP, sf4, sf5, a5ClassSize, d10ClassSize, indD10, resD10,
      ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero] <;> ring

def g3 (a : Fin 3 → ZPhi) : Fin 5 → ZPhi := ![a 0, ZPhi.zero, ZPhi.zero, a 1, a 2]
def g5 (a : Fin 4 → ZPhi) : Fin 5 → ZPhi := ![a 0, ZPhi.neg (a 3), ZPhi.neg (a 2), ZPhi.neg (a 1), ZPhi.zero]

set_option maxHeartbeats 8000000 in
lemma positive : A5_P3_PositiveIsometry := by
  refine ⟨g3, ![0,3,4], ⟨fun f g => funext fun i => by fin_cases i <;> rfl,
    fun a f => funext fun i => by fin_cases i <;> simp [g3, cfSmul, ZPhi.mul, ZPhi.zero]⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β; apply zeq <;> simp [scaledIP, evalA5, evalS3, evalChar, sf3, sf5, g3, a5ClassSize,
      s3ClassSize, a5Char, s3Char, ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one,
      ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar] <;> ring
  · intro i; funext x; revert i x; decide
  · intro θ h
    have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    have e0 := congrArg ZPhi.re h0; have e1 := congrArg ZPhi.re h1
    have e2 := congrArg ZPhi.im h0; have e3 := congrArg ZPhi.im h1
    simp [evalS3, evalChar, sf3, s3Char, ZPhi.mul, ZPhi.add, ZPhi.zero, ZPhi.one, ZPhi.ofInt] at e0 e1 e2 e3
    funext x; fin_cases x <;> apply zeq <;>
      simp [evalA5, evalS3, evalChar, sf3, sf5, g3, a5Char, s3Char, indS3,
        ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar] <;> omega
  · intro i
    refine ⟨natLinComb (![![0,1,0,0], ![0,0,1,1], ![0,1,1,1]] i) a5PIM3, ⟨_, rfl⟩,
      fun x h => by revert i x h; decide, funext fun x => by revert i x; decide⟩
  · intro i
    refine ⟨natLinComb (![![0,0], ![1,0], ![1,0]] i) s3PIM3, ⟨_, rfl⟩,
      fun x h => by revert i x h; decide, funext fun x => by revert i x; decide⟩
  · intro x y; revert x y; unfold ZPhi.dvdInt; decide

set_option maxHeartbeats 8000000 in
lemma signed : A5_P5_SignedPerfectIsometry := by
  refine ⟨g5, ![1,-1,-1,-1], ![0,3,2,1],
    ⟨fun f g => funext fun i => by fin_cases i <;> apply zeq <;> simp [g5, cfAdd, ZPhi.add, ZPhi.neg, ZPhi.zero] <;> ring,
     fun a f => funext fun i => by fin_cases i <;> apply zeq <;> simp [g5, cfSmul, ZPhi.mul, ZPhi.neg, ZPhi.zero] <;> ring⟩,
    by decide, ?_, fun i => funext fun x => by revert i x; decide, ?_,
    fun x y => by revert x y; unfold ZPhi.dvdInt; decide⟩
  · intro α β; apply zeq <;> simp [scaledIP, evalA5, evalD10, evalChar, sf4, sf5, g5, a5ClassSize,
      d10ClassSize, a5Char, d10Char, ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one,
      ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar, ZPhi.neg, ZPhi.sub] <;> ring
  · intro θ h
    have e0 := congrArg ZPhi.re (h 0 (by decide)); have e1 := congrArg ZPhi.re (h 1 (by decide))
    have e2 := congrArg ZPhi.im (h 0 (by decide)); have e3 := congrArg ZPhi.im (h 1 (by decide))
    simp [evalD10, evalChar, sf4, d10Char, ZPhi.mul, ZPhi.add, ZPhi.zero, ZPhi.one, ZPhi.ofInt,
      ZPhi.sub, ZPhi.phi, ZPhi.phiBar] at e0 e1 e2 e3
    funext x; fin_cases x <;> apply zeq <;>
      simp [evalA5, evalD10, evalChar, sf4, sf5, g5, a5Char, d10Char, indD10,
        ZPhi.mul, ZPhi.add, ZPhi.smulNat, ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.phi, ZPhi.phiBar, ZPhi.neg, ZPhi.sub] <;> omega

lemma u5 (m : Fin 5 → ℕ) (h : ∑ i, m i ^ 2 = 1) : ∃ i, m = fun j => if j = i then 1 else 0 := by
  have ⟨i, hi⟩ : ∃ i : Fin 5, m i ≠ 0 := by by_contra! hz; simp [hz] at h
  have h1 : m i = 1 := by
    have := Finset.single_le_sum (f := fun j => m j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    nlinarith [Nat.pos_of_ne_zero hi]
  refine ⟨i, funext fun j => ?_⟩
  by_cases hj : j = i
  · simp [hj, h1]
  · have := Finset.add_le_sum (f := fun k => m k ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hj)
    simp [hj]; nlinarith

set_option maxHeartbeats 8000000 in
lemma gen_unit (f : Fin 5 → ZPhi) (h : IsGenuineA5Char f)
    (hn : scaledIP a5ClassSize f f = ZPhi.ofNat 60) : ∃ i, f = a5Char i := by
  obtain ⟨m, rfl⟩ := h
  have he := congrArg ZPhi.re hn
  simp [scaledIP, natLinComb, sf5, a5ClassSize, a5Char, ZPhi.add, ZPhi.mul, ZPhi.smulNat,
    ZPhi.zero, ZPhi.one, ZPhi.ofInt, ZPhi.ofNat, ZPhi.phi, ZPhi.phiBar] at he
  have hsq : ∑ i : Fin 5, m i ^ 2 = 1 := by
    have : (m 0 : Int)^2 + (m 1)^2 + (m 2)^2 + (m 3)^2 + (m 4)^2 = 1 := by ring_nf at he ⊢; linarith
    rw [Fin.sum_univ_five]; exact_mod_cast this
  obtain ⟨i, rfl⟩ := u5 m hsq
  exact ⟨i, by funext x; revert i x; decide⟩

lemma evalAdd (a b : Fin 5 → ZPhi) : evalA5 (cfAdd a b) = cfAdd (evalA5 a) (evalA5 b) := by
  funext x; apply zeq <;> simp [evalA5, evalChar, sf5, cfAdd, ZPhi.add, ZPhi.mul, ZPhi.zero] <;> ring

lemma evalNeg (a : Fin 5 → ZPhi) : evalA5 (cfSmul (ZPhi.ofInt (-1)) a) =
    cfSmul (ZPhi.ofInt (-1)) (evalA5 a) := by
  funext x; apply zeq <;> simp [evalA5, evalChar, sf5, cfSmul, ZPhi.add, ZPhi.mul, ZPhi.zero, ZPhi.ofInt] <;> ring

set_option maxHeartbeats 8000000 in
lemma noPositive : A5_P5_NoPositiveIsometry := by
  rintro ⟨g, ⟨ga, gs⟩, gi, gp, ge⟩
  have hh (i : Fin 4) : ∃ j, evalA5 (g (stdBasis i)) = a5Char j :=
    gen_unit _ (gp i) (by rw [gi]; fin_cases i <;> decide)
  obtain ⟨j0, h0⟩ := hh 0; obtain ⟨j1, h1⟩ := hh 1; obtain ⟨j2, h2⟩ := hh 2; obtain ⟨j3, h3⟩ := hh 3
  have e23 := gi (stdBasis 2) (stdBasis 3)
  rw [h2, h3, (by decide : ZPhi.smulNat 6 (scaledIP d10ClassSize (evalD10 (stdBasis 2)) (evalD10 (stdBasis 3))) = ZPhi.zero)] at e23
  have er := ge (cfAdd (stdBasis 2) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 3)))
    fun x hx => by revert x hx; decide
  rw [ga, gs, evalAdd, evalNeg, h2, h3] at er
  have ed := ge (cfAdd (cfAdd (stdBasis 0) (stdBasis 1)) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 2)))
    fun x hx => by revert x hx; decide
  rw [ga, ga, gs, evalAdd, evalAdd, evalNeg, h0, h1, h2] at ed
  have hbad : ∀ a b c d : Fin 5,
      scaledIP a5ClassSize (a5Char c) (a5Char d) = ZPhi.zero →
      (cfAdd (a5Char c) (cfSmul (ZPhi.ofInt (-1)) (a5Char d))) 0 =
        indD10 (evalD10 (cfAdd (stdBasis 2) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 3)))) 0 →
      (cfAdd (cfAdd (a5Char a) (a5Char b)) (cfSmul (ZPhi.ofInt (-1)) (a5Char c))) 0 =
        indD10 (evalD10 (cfAdd (cfAdd (stdBasis 0) (stdBasis 1)) (cfSmul (ZPhi.ofInt (-1)) (stdBasis 2)))) 0 → False := by
    decide +kernel
  exact hbad j0 j1 j2 j3 e23 (congrFun er 0) (congrFun ed 0)

end OMA.P_mo_504364

open OMA.P_mo_504364 in
theorem OMA.solution : type_of% @OMA.S_mo_504364.main :=
  ⟨tables, green, positive, signed, noPositive⟩
