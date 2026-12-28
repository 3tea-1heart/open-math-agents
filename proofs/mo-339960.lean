import OMAStatements.S_mo_339960
import Mathlib

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
open OMA.S_mo_339960

namespace RootIndex

noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]

/- 有限生成性。对有限自由 ℤ-代数用乘法算子的行列式度量元素。
主理想的商基数直接由格的指数给出，因而不要求 R 整闭。 -/
private def ht (a : R) := (Algebra.norm ℤ a).natAbs

@[simp] private lemma ht_mul (a b : R) : ht (a*b) = ht a * ht b := by
  simp [ht, Int.natAbs_mul]

@[simp] private lemma ht_zero : ht (0 : R) = 0 := by simp [ht]

private lemma ht_pos {a : R} (ha : a ≠ 0) : 0 < ht a :=
  Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.Free.chooseBasis ℤ R)).mpr ha)

private lemma ht_unit (u : Rˣ) : ht (u : R) = 1 := by
  have h := ht_mul (u : R) (↑(u⁻¹) : R)
  rw [Units.mul_inv] at h
  exact Nat.eq_one_of_mul_eq_one_right (by simpa [ht] using h.symm : ht (u : R) * ht (↑(u⁻¹) : R) = 1)

private lemma card_span {x : R} (hx : x ≠ 0) :
    (Ideal.span {x}).cardQuot = ht x := by
  let b := Module.Free.chooseBasis ℤ R
  let e := b.equiv (Ideal.basisSpanSingleton b hx) (Equiv.refl _)
  unfold ht
  rw [Algebra.norm_apply]
  change ((Ideal.span {x}).restrictScalars ℤ).cardQuot = _
  rw [Submodule.cardQuot_apply, ← Submodule.natAbs_det_equiv ((Ideal.span {x}).restrictScalars ℤ) e]
  congr 2
  refine b.ext fun i => ?_
  change (↑(e (b i)) : R) = x * b i
  unfold e
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Ideal.basisSpanSingleton_apply]

private lemma small_reps (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Module.Finite ℤ R] (n : ℕ) :
    ∃ s : Set R, s.Finite ∧ (∀ x ∈ s, x ≠ 0) ∧
    ∀ x : R, x ≠ 0 → ht x ≤ n → ∃ u : Rˣ, x * u.val ∈ s := by
  let S := {x : R | x ≠ 0 ∧ ht x ≤ n}
  let f := fun x : R => Ideal.span {x}
  have hs : (f '' S).Finite := by
    apply (Ring.HasFiniteQuotients.finite_cardQuot_le n).subset
    rintro _ ⟨x, ⟨hx, hn⟩, rfl⟩
    exact (card_span hx).trans_le hn
  obtain ⟨s,hsub,hfin,he⟩ := hs.exists_subset_finite_image_eq (Set.Subset.refl _)
  refine ⟨s,hfin,fun x hx => (hsub hx).1, fun x hx hn => ?_⟩
  have hmem : f x ∈ f '' s := he.symm ▸ (Set.mem_image_of_mem f (show x ∈ S from ⟨hx,hn⟩))
  obtain ⟨y,hy,heq⟩ := hmem
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp heq.symm
  exact ⟨u, hu.symm ▸ hy⟩

private lemma approximation (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Module.Finite ℤ R] :
    ∃ M : R, M ≠ 0 ∧ ∀ a b : R, b ≠ 0 →
    ∃ r q : R, r ∣ M ∧ ht (r*a-q*b) < ht b := by
  let B := Module.Free.chooseBasis ℤ R
  let adm := AbsoluteValue.absIsAdmissible
  refine ⟨_, ClassGroup.prod_finsetApprox_ne_zero B adm, ?_⟩
  intro a b hb
  obtain ⟨q,r,hr,lt⟩ := ClassGroup.exists_mem_finset_approx' B adm a hb
  refine ⟨algebraMap ℤ R r, q, map_dvd _ (Finset.dvd_prod_of_mem _ hr), ?_⟩
  rw [← Algebra.smul_def]
  unfold ht
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact lt

private lemma fg_units_aux (K : Type) [Field K] [CharZero K] [Algebra R K]
    [IsFractionRing R K] : Group.FG Rˣ := by
  let : NumberField K := {
    to_finiteDimensional := Module.finite_of_finrank_pos (by
      rw [IsFractionRing.finrank_eq ℤ ℚ R K]
      exact Module.finrank_pos) }
  let f : R →+* NumberField.RingOfIntegers K :=
    (algebraMap R K).codRestrict _ fun x =>
      (IsIntegral.of_finite ℤ x).map (algebraMap R K).toIntAlgHom
  have hf : Function.Injective f := fun _ _ h =>
    IsFractionRing.injective R K (congrArg Subtype.val h)
  let F := (Units.map f.toMonoidHom).toAdditive.toIntLinearMap
  have : Module.Finite ℤ (Additive Rˣ) := Module.Finite.of_injective F
    (Units.map_injective (f := f.toMonoidHom) hf)
  exact AddGroup.fg_iff_mul_fg.mp (Module.Finite.iff_addGroup_fg.mp this)

private lemma fg_units : Group.FG Rˣ := fg_units_aux (R := R) (FractionRing R)

private def good (D : R) (v : Fin 2 → R) := ∃ x y : R, x * v 0 + y * v 1 = D

private def wedge (v w : Fin 2 → R) := v 0 * w 1 - w 0 * v 1

/- 固定 D 使得每一步都能选出一个坐标生成的理想包含 D 的向量。
给定 v，先用带有限分母的近似降低第二坐标的范数。若新向量的
坐标理想不含 D，就取该理想中范数最小的非零元 z，并将向量乘以 M/z。
这样既保持整性，又控制相邻向量的行列式。 -/
set_option maxHeartbeats 1200000 in
private lemma descent_bound (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Module.Finite ℤ R] :
    ∃ D : R, D ≠ 0 ∧ ∃ n : ℕ, ∀ v : Fin 2 → R, good D v → v 1 ≠ 0 →
      ∃ w, good D w ∧ ht (w 1) < ht (v 1) ∧ wedge v w ≠ 0 ∧ ht (wedge v w) ≤ n := by
  classical
  obtain ⟨M,hM,app⟩ := approximation R
  obtain ⟨s,hs,hnz,hrep⟩ := small_reps R (ht M)
  let D := M * ∏ x ∈ hs.toFinset, x
  have hD : D ≠ 0 := mul_ne_zero hM <| Finset.prod_ne_zero_iff.mpr fun x hx =>
    hnz x (hs.mem_toFinset.mp hx)
  have md : M ∣ D := dvd_mul_right _ _
  refine ⟨D,hD, ht (M*(M*D)), ?_⟩
  rintro v ⟨x,y,hxy⟩ hb
  obtain ⟨r,q,hr,hlt⟩ := app x _ hb
  let c := -(r*y) - q*v 0
  let d := r*x-q*v 1
  have he : v 0 * d - c * v 1 = r*D := by unfold c d; rw [← hxy]; ring
  have hne : r*D ≠ 0 := mul_ne_zero (ne_zero_of_dvd_ne_zero hM hr) hD
  let J := Ideal.span {c,d}
  have hj : J ≠ ⊥ := by
    have mem : r*D ∈ J := Ideal.mem_span_pair.mpr ⟨-v 1,v 0,by rw [← he]; ring⟩
    exact J.ne_bot_iff.mpr ⟨_,mem,hne⟩
  obtain ⟨z,hz,hz0,hmin⟩ := ClassGroup.exists_min (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)
    (S := R) ⟨J,mem_nonZeroDivisors_iff_ne_zero.mpr hj⟩
  obtain ⟨p,t,hpt⟩ := Ideal.mem_span_pair.mp (show z ∈ J from hz)
  have dw : ∀ a ∈ J, z ∣ M * a := by
    intro a ha
    obtain ⟨k,l,hk,hklt⟩ := app a z hz0
    have eq : k*a - l*z = 0 := by
      apply hmin _ (J.sub_mem (J.mul_mem_left _ ha) (J.mul_mem_left _ hz))
      change |Algebra.norm ℤ _| < |Algebra.norm ℤ _|
      simpa only [ht, ← Int.ofNat_lt, Int.natCast_natAbs] using hklt
    exact dvd_trans (show z ∣ k*a from ⟨l, (sub_eq_zero.mp eq).trans (mul_comm ..)⟩)
      (mul_dvd_mul_right hk _)
  have bd : r*D ∣ M*D := mul_dvd_mul_right hr _
  have normle : ∀ a b : R, a ∣ b → b ≠ 0 → ht a ≤ ht b := by
    rintro a _ ⟨k,rfl⟩ h
    rw [ht_mul]
    exact Nat.le_mul_of_pos_right _ (ht_pos (right_ne_zero_of_mul h))
  by_cases hsmall : ht z ≤ ht M
  · obtain ⟨u,hu⟩ := hrep z hz0 hsmall
    have zd : z ∣ D := dvd_trans (dvd_mul_right z u.val) <| dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem id (hs.mem_toFinset.mpr hu)) M
    obtain ⟨l,hl⟩ := zd
    refine ⟨![c,d], ⟨l*p,l*t,?_⟩,hlt,?_,?_⟩
    · change l*p*c + l*t*d = D
      rw [hl,← hpt]; ring
    · change v 0*d-c*v 1 ≠ 0
      rwa [he]
    · change ht (v 0*d-c*v 1) ≤ _
      rw [he]
      exact normle _ _ (dvd_mul_of_dvd_right bd _) (by simp [hM,hD])
  obtain ⟨C,hC⟩ := dw c (Ideal.subset_span (by simp))
  obtain ⟨E,hE⟩ := dw d (Ideal.subset_span (by simp))
  obtain ⟨l,hl⟩ := md
  have hw : z*(v 0*E-C*v 1) = M*(r*D) := by
    rw [← he]
    linear_combination v 1 * hC - v 0 * hE
  refine ⟨![C,E], ⟨l*p,l*t,?_⟩,?_,?_,?_⟩
  · change l*p*C+l*t*E = D
    apply mul_left_cancel₀ hz0
    rw [hl]
    linear_combination -l*p*hC - l*t*hE + l*M*hpt
  · change ht E < ht (v 1)
    have eq := congrArg ht hE
    rw [ht_mul, ht_mul] at eq
    exact lt_of_le_of_lt (le_of_mul_le_mul_left (by
      rw [← eq]; exact Nat.mul_le_mul_right _ (le_of_not_ge hsmall)) (ht_pos hz0)) hlt
  · exact right_ne_zero_of_mul (hw.symm ▸ mul_ne_zero hM hne : z*(v 0*E-C*v 1) ≠ 0)
  · exact normle _ _ (dvd_trans (show v 0*E-C*v 1 ∣ M*(r*D) by rw [← hw]; exact dvd_mul_left ..)
      (mul_dvd_mul_left M bd)) (by simp [hM,hD])

-- 行列式相同且模行列式同余的两个矩阵在同一个左轨道中。
private lemma same_edge {D : R} (hD : D ≠ 0) (A B : Matrix (Fin 2) (Fin 2) R)
    (hA : A.det = D) (hB : B.det = D)
    (he : A.map (Ideal.Quotient.mk (Ideal.span {D})) =
      B.map (Ideal.Quotient.mk (Ideal.span {D}))) :
    ∃ g : SL(2,R), g.val * A = B := by
  have hd : ∀ i j, ∃ x, B i j - A i j = D*x := fun i j =>
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun (congrFun he.symm i) j))
  choose X hX using hd
  have h : B - A = D • Matrix.of X := Matrix.ext fun i j => hX i j
  let L := 1 + (Matrix.of X) * A.adjugate
  have hL : L * A = B := by
    unfold L
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,adjugate_mul,hA,Matrix.mul_smul,
      Matrix.mul_one,← h,add_sub_cancel]
  have de := congrArg Matrix.det hL
  rw [det_mul,hA,hB] at de
  exact ⟨⟨L,mul_right_cancel₀ hD (de.trans (one_mul _).symm)⟩,hL⟩

set_option maxHeartbeats 1200000 in
private lemma edge_reps (D : R) (hD : D ≠ 0) :
    ∃ T : Set (Fin 2 → R), T.Finite ∧ (∀ v ∈ T, v ≠ 0) ∧
      ∀ v w : Fin 2 → R, wedge v w = D →
        ∃ g : SL(2,R), ∃ a ∈ T, ∃ b ∈ T, g • a = v ∧ g • b = w := by
  classical
  let J := Ideal.span {D}
  have : Finite (R ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp hD)
  let f := fun A : Matrix (Fin 2) (Fin 2) R => A.map (Ideal.Quotient.mk J)
  let S := {A : Matrix (Fin 2) (Fin 2) R | A.det = D}
  obtain ⟨s,hsub,hfin,he⟩ := (Set.toFinite (f '' S)).exists_subset_finite_image_eq
    (Set.Subset.refl _)
  let col := fun (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) => A j i
  refine ⟨(col 0 '' s ∪ col 1 '' s) \ {0},
    ((hfin.image _).union (hfin.image _)).sdiff,fun _ h => h.2,?_⟩
  intro v w h
  let B : Matrix (Fin 2) (Fin 2) R := !![v 0,w 0;v 1,w 1]
  have hB : B.det = D := by simpa [B,det_fin_two,wedge] using h
  have hb : f B ∈ f '' s := he.symm ▸ Set.mem_image_of_mem _ (show B ∈ S from hB)
  obtain ⟨A,ha,heq⟩ := hb
  have hA : A.det = D := hsub ha
  obtain ⟨g,hg⟩ := same_edge hD A B hA hB heq
  have hn : ∀ i, col i A ∉ ({0} : Set (Fin 2 → R)) := by
    intro i hi
    have e := congrFun (show col i A = 0 from hi) 0
    have e' := congrFun (show col i A = 0 from hi) 1
    apply hD
    fin_cases i <;> simp [col] at e e' <;> simp [← hA,det_fin_two,e,e']
  refine ⟨g,_,⟨Or.inl (Set.mem_image_of_mem _ ha), hn 0⟩,
    _,⟨Or.inr (Set.mem_image_of_mem _ ha), hn 1⟩,?_,?_⟩
  · funext i
    change (g.val * A) i 0 = v i
    rw [hg]; fin_cases i <;> rfl
  · funext i
    change (g.val * A) i 1 = w i
    rw [hg]; fin_cases i <;> rfl

set_option maxHeartbeats 1200000 in
private lemma stab_add {v : Fin 2 → R} (hv : v ≠ 0) {A B : SL(2,R)}
    (ha : A • v = v) (hb : B • v = v) :
    (A*B).val - 1 = (A.val - 1) + (B.val - 1) := by
  have h (i : Fin 2) : (A.val i 0 - (1 : Matrix (Fin 2) (Fin 2) R) i 0) * v 0 +
      (A.val i 1 - (1 : Matrix (Fin 2) (Fin 2) R) i 1) * v 1 = 0 := by
    have hh : (A.val - 1) *ᵥ v = 0 := by
      rw [sub_mulVec,one_mulVec,show A.val *ᵥ v = v from ha,sub_self]
    simpa [mulVec,dotProduct,Fin.sum_univ_two] using congrFun hh i
  have h' (j : Fin 2) : v 1 * (B.val 0 j - (1 : Matrix (Fin 2) (Fin 2) R) 0 j) =
      v 0 * (B.val 1 j - (1 : Matrix (Fin 2) (Fin 2) R) 1 j) := by
    have hbi : (B⁻¹).val *ᵥ v = v := inv_smul_eq_iff.mpr hb.symm
    have t := congrFun hbi (1-j)
    fin_cases j <;> simp [Matrix.one_apply,adjugate_fin_two,mulVec,dotProduct,
      Fin.sum_univ_two] at t ⊢ <;> norm_num at * <;> grind -verbose
  suffices hh : (A.val-1)*(B.val-1) = 0 by
    rw [coe_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul] at hh
    exact sub_eq_zero.mp (by convert hh using 1; abel)
  ext i j
  rw [mul_apply,Fin.sum_univ_two,Matrix.zero_apply]
  simp only [Matrix.sub_apply]
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext k; fin_cases k <;> assumption)
    apply mul_left_cancel₀ h1
    linear_combination (B.val 1 j - (1 : Matrix (Fin 2) (Fin 2) R) 1 j) * h i +
      (A.val i 0 - (1 : Matrix (Fin 2) (Fin 2) R) i 0) * h' j
  apply mul_left_cancel₀ h0
  linear_combination (B.val 0 j - (1 : Matrix (Fin 2) (Fin 2) R) 0 j) * h i -
    (A.val i 1 - (1 : Matrix (Fin 2) (Fin 2) R) i 1) * h' j

private lemma stab_fg {v : Fin 2 → R} (hv : v ≠ 0) :
    (MulAction.stabilizer (SL(2,R)) v).FG := by
  let H := MulAction.stabilizer (SL(2,R)) v
  let f : H →* Multiplicative (Matrix (Fin 2) (Fin 2) R) :=
    { toFun := fun g => Multiplicative.ofAdd (g.val.val - 1)
      map_one' := by change Multiplicative.ofAdd ((1 : Matrix (Fin 2) (Fin 2) R)-1) = 1; rw [sub_self]; rfl
      map_mul' := fun g h => congrArg Multiplicative.ofAdd (stab_add hv g.prop h.prop) }
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (sub_left_inj.mp
      (show x.val.val - 1 = y.val.val - 1 from h)))
  have hfg : Group.FG f.range := by
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff_add_fg]
    change f.range.toAddSubgroup'.FG
    rw [← AddSubgroup.toIntSubmodule_toAddSubgroup f.range.toAddSubgroup',
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  exact (Group.fg_iff_subgroup_fg H).mp (Group.fg_of_surjective
    (f := (MonoidHom.ofInjective hf).symm.toMonoidHom) (MonoidHom.ofInjective hf).symm.surjective)

private def diagonals : Rˣ →* SL(2,R) where
  toFun u := ⟨!![u.val,0;0,(u⁻¹).val], by simp [det_fin_two]⟩
  map_one' := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u w := by
    apply Subtype.ext
    change !![(u*w).val,0;0,((u*w)⁻¹).val] =
      !![u.val,0;0,(u⁻¹).val] * !![w.val,0;0,(w⁻¹).val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

-- 有限个向量之间的所有变换均落在一个有限生成子群中。
private lemma transport {T : Set (Fin 2 → R)} (hf : T.Finite) (hn : ∀ v ∈ T, v ≠ 0) :
    ∃ H : Subgroup (SL(2,R)), H.FG ∧ (diagonals (R := R)).range ≤ H ∧
      ∀ v ∈ T, ∀ w ∈ T, ∀ g : SL(2,R), g • v = w → g ∈ H := by
  classical
  have : Group.FG Rˣ := fg_units
  have h : ∀ p : T × T, ∃ s : Set (SL(2,R)), s.Finite ∧
      ∀ g : SL(2,R), g • p.1.val = p.2.val → g ∈ Subgroup.closure s := by
    rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    obtain ⟨s,hs,hf'⟩ := (Subgroup.fg_iff _).mp (stab_fg (hn v hv))
    by_cases he : ∃ g : SL(2,R), g • v = w
    · obtain ⟨g,hg⟩ := he
      refine ⟨insert g s,hf'.insert g,fun a ha => ?_⟩
      have hm : g⁻¹*a ∈ Subgroup.closure s := by
        rw [hs,MulAction.mem_stabilizer_iff,mul_smul,inv_smul_eq_iff]
        exact ha.trans hg.symm
      simpa using (Subgroup.closure (insert g s)).mul_mem
        (Subgroup.subset_closure (Set.mem_insert g s)) (Subgroup.closure_mono
          (Set.subset_insert g s) hm)
    exact ⟨∅,Set.finite_empty,fun a ha => (he ⟨a,ha⟩).elim⟩
  choose s hfin hcl using h
  have : Finite T := hf
  let U := ⋃ p, s p
  have hU : U.Finite := Set.finite_iUnion hfin
  have hfg : (Subgroup.closure U).FG := (Subgroup.fg_iff _).mpr ⟨_,rfl,hU⟩
  have hd : (diagonals (R := R)).range.FG := (Group.fg_iff_subgroup_fg _).mp inferInstance
  refine ⟨_,hd.sup hfg,le_sup_left,fun v hv w hw g hg => le_sup_right
    (a := (diagonals (R := R)).range) ?_⟩
  exact Subgroup.closure_mono (Set.subset_iUnion s (⟨v,hv⟩,⟨w,hw⟩)) (hcl _ g hg)

/- 取有限组相邻向量的轨道代表。归纳时允许用单位缩放下一向量，
以便把行列式化为选定的代表。终点用对角矩阵处理。 -/
set_option maxHeartbeats 1200000 in
private lemma sl2_fg : Group.FG (SL(2,R)) := by
  classical
  obtain ⟨D,hD,n,step⟩ := descent_bound R
  obtain ⟨s,hs,hnz,hrep⟩ := small_reps R n
  obtain ⟨t,htf,htn,htrep⟩ := small_reps R (ht D)
  have hed (z : s) := edge_reps z.val (hnz _ z.prop)
  choose E hE hnE cover using hed
  have : Finite s := hs
  let T := insert ![(1:R),0] ((fun a : R => ![a,0]) '' t ∪ ⋃ z, E z)
  have hTf : T.Finite := ((htf.image _).union (Set.finite_iUnion hE)).insert _
  have hTn : ∀ v ∈ T, v ≠ 0 := by
    rintro v (rfl|⟨a,ha,rfl⟩|h)
    · exact fun he => one_ne_zero (congrFun he 0)
    · exact fun he => htn _ ha (congrFun he 0)
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
    exact hnE z v hz
  obtain ⟨H,hfg,hdiag,htr⟩ := transport hTf hTn
  have reduce : ∀ k : ℕ, ∀ g : SL(2,R), ∀ a ∈ T, good D (g • a) →
      ht ((g • a) 1) = k → g ∈ H := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro g a ha hg hk
      let v := g • a
      by_cases h0 : v 1 = 0
      · obtain ⟨x,y,he⟩ := hg
        change x*v 0 + y*v 1 = D at he
        rw [h0,mul_zero,add_zero] at he
        have hne : x*v 0 ≠ 0 := he.symm ▸ hD
        obtain ⟨u,hu⟩ := htrep (v 0) (right_ne_zero_of_mul hne)
          (by rw [← he,ht_mul]; exact Nat.le_mul_of_pos_left _ (ht_pos (left_ne_zero_of_mul hne)))
        have hmem := htr a ha ![v 0*u.val,0]
          (Set.mem_insert_of_mem _ (Or.inl (Set.mem_image_of_mem _ hu))) (diagonals u * g)
        have heq : (diagonals u * g) • a = ![v 0*u.val,0] := by
          rw [mul_smul]
          change (!![u.val,0;0,(u⁻¹).val] *ᵥ v) = _
          ext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_two,h0,mul_comm]
        exact (H.mul_mem_cancel_left (hdiag (show diagonals u ∈ (diagonals (R := R)).range from
          ⟨u,rfl⟩))).mp (hmem heq)
      obtain ⟨w,hw,hlt,hw0,hwn⟩ := step v hg h0
      obtain ⟨u,hu⟩ := hrep _ hw0 hwn
      let z : s := ⟨_,hu⟩
      obtain ⟨l,b,hb,c,hc,hlb,hlc⟩ := cover z v (u.val • w) (by
        change _ = wedge v w * u.val
        simp only [wedge,Pi.smul_apply,smul_eq_mul]; ring)
      have hmem (x) (hx : x ∈ E z) : x ∈ T :=
        Set.mem_insert_of_mem _ (Or.inr (Set.mem_iUnion.mpr ⟨z,hx⟩))
      have hl : l ∈ H := by
        apply ih (ht ((l • c) 1)) _ l c (hmem _ hc) _ rfl
        · rw [hlc,Pi.smul_apply,smul_eq_mul,ht_mul,ht_unit,one_mul,← hk]
          exact hlt
        · rw [hlc]
          obtain ⟨p,q,hpq⟩ := hw
          refine ⟨p*(u⁻¹).val,q*(u⁻¹).val,?_⟩
          simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_assoc (u⁻¹).val u.val,
            Units.inv_mul,one_mul,hpq]
      have heq : (l⁻¹*g) • a = b := by rw [mul_smul,inv_smul_eq_iff]; exact hlb.symm
      simpa using H.mul_mem hl (htr _ ha _ (hmem _ hb) _ heq)
  have htop : H = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    apply reduce _ g ![1,0] (Set.mem_insert _ _) _ rfl
    refine ⟨D*g.val 1 1,-(D*g.val 0 1),?_⟩
    have he := g.prop
    rw [det_fin_two] at he
    simp only [Matrix.SpecialLinearGroup.smul_def,smul_eq_mulVec,mulVec,dotProduct,
      Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,mul_zero,add_zero]
    linear_combination D*he
  exact Group.fg_def.mpr (htop ▸ hfg)

-- 在有限商环 R/(a) 中利用幂的重复来选取消元系数。
set_option maxHeartbeats 1200000 in
private lemma stable {a x y : R} (ha : a ≠ 0)
    (h : ∃ u v w : R, u*a+v*x+w*y = 1) : ∃ t : R, IsCoprime a (x+t*y) := by
  have : Finite (R ⧸ Ideal.span {a}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp ha)
  let f := fun n : ℕ => Ideal.Quotient.mk (Ideal.span {a}) (x^n)
  obtain ⟨m,n,hmn,he⟩ : ∃ m n, m < n ∧ f m = f n := by
    obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact ⟨i,j,h',e⟩
    exact ⟨j,i,h',e.symm⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt hmn
  have eq := Ideal.Quotient.eq.mp he
  rw [hk,show m+k+1 = m+(k+1) by omega,pow_add,← mul_one (x^m)] at eq
  have hpow : x^m * (1-x^(k+1)) ∈ Ideal.span {a} := by
    simpa [mul_sub] using eq
  refine ⟨1-x^(k+1),?_⟩
  by_contra hbad
  have hnt : Ideal.span {a,x+(1-x^(k+1))*y} ≠ ⊤ := by
    intro ht'
    exact hbad (Ideal.mem_span_pair.mp (ht'.symm ▸ Submodule.mem_top : (1:R) ∈ Ideal.span {a,x+(1-x^(k+1))*y}))
  obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal _ hnt
  have hap : a ∈ P := hle (Ideal.subset_span (by simp))
  have hxp : x+(1-x^(k+1))*y ∈ P := hle (Ideal.subset_span (by simp))
  have hpp := ((Ideal.span_singleton_le_iff_mem P).mpr hap) hpow
  have hxx : x ∈ P := by
    rcases hP.isPrime.mem_or_mem hpp with hp|hp
    · exact hP.isPrime.mem_of_pow_mem _ hp
    simpa using P.sub_mem hxp (P.mul_mem_right y hp)
  have hyy : y ∈ P := by
    have := P.add_mem (P.sub_mem hxp hxx)
      (P.mul_mem_right y (P.pow_mem_of_mem hxx _ (Nat.succ_pos k)))
    simpa [sub_mul] using this
  obtain ⟨u,v,w,hu⟩ := h
  exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr (hu ▸ P.add_mem
    (P.add_mem (P.mul_mem_left u hap) (P.mul_mem_left v hxx)) (P.mul_mem_left w hyy)))

section Elementary
omit [IsDomain R] [CharZero R] [Module.Finite ℤ R]

variable {n : ℕ} {G : Type} [Group G]
private abbrev tr {i j : Fin n} (h : i ≠ j) (a : R) := Matrix.SpecialLinearGroup.transvection h a

private def padMat (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons 0 (A i)))

private lemma det_split (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (ha : A 0 0 = 1) (hb : ∀ i : Fin n, A i.succ 0 = 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [det_succ_column_zero,Fin.sum_univ_succ]
  simp [ha,hb]

private def pad : SL(n,R) →* SL(n+1,R) where
  toFun A := ⟨padMat A.val, by
    rw [det_split _ (by simp [padMat]) (by simp [padMat])]
    have e : (padMat A.val).submatrix Fin.succ Fin.succ = A.val := by ext; simp [padMat]
    rw [e,det_coe]⟩
  map_one' := by
    apply Subtype.ext
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [padMat,Matrix.one_apply,Ne.symm (Fin.succ_ne_zero _)]
  map_mul' A B := by
    apply Subtype.ext
    change padMat (A.val * B.val) = padMat A.val * padMat B.val
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [padMat,Matrix.mul_apply,Fin.sum_univ_succ]

private lemma pad_tr {i j : Fin n} (h : i ≠ j) (x : R) :
    pad (tr h x) = tr (Fin.succ_injective _ |>.ne h) x := by
  apply Subtype.ext
  change padMat _ = _
  ext a b; cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [padMat,tr,transvection_coe,Matrix.one_apply,Matrix.single_apply,Ne.symm (Fin.succ_ne_zero _)]

/- 初等矩阵的共轭。用秩一矩阵计算交换子，证明系数在 (t²) 中的
初等矩阵属于原生成子群的正规核，其中 t 是 I 中的任意元素。 -/
private def lies (H : Subgroup (SL(n,R))) (A : Matrix (Fin n) (Fin n) R) :=
  ∃ g ∈ H, g.val = A

private lemma lies.mul {H : Subgroup (SL(n,R))} {A B} (ha : lies H A) (hb : lies H B) :
    lies H (A * B) := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  exact ⟨_,H.mul_mem ha hb,rfl⟩

private lemma lies.one (H : Subgroup (SL(n,R))) : lies H 1 := ⟨_,H.one_mem,rfl⟩

private lemma lies.mem {H : Subgroup (SL(n,R))} {A : SL(n,R)} (h : lies H A.val) :
    A ∈ H := by
  obtain ⟨g,hg,he⟩ := h
  exact (Subtype.ext he : g = A) ▸ hg

private lemma lies.sum {ι : Type} [Fintype ι] {H : Subgroup (SL(n,R))}
    (A : ι → Matrix (Fin n) (Fin n) R) (ha : ∀ i, lies H (1+A i))
    (hz : ∀ i j, A i * A j = 0) : lies H (1 + ∑ i, A i) := by
  classical
  suffices ∀ s : Finset ι, lies H (1 + ∑ i ∈ s, A i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using lies.one H
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi,Matrix.add_mul,Matrix.mul_add,Finset.mul_sum,hz,add_assoc]
      using (ha i).mul ih

private abbrev basis (i : Fin n) : Fin n → R := Pi.single i 1
private def rootsIn (I : Ideal R) (H : Subgroup (SL(n,R))) :=
  ∀ {i j : Fin n} (h : i ≠ j) {a : R}, a ∈ I → tr h a ∈ H

private lemma row_lies {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    {i : Fin n} {y : Fin n → R} (hy : ∀ j, y j ∈ I) (hz : y i = 0) :
    lies H (1 + vecMulVec (basis i) y) := by
  have e : vecMulVec (basis i) y = ∑ j, Matrix.single i j (y j) := by
    ext a b
    simp [vecMulVec_apply,basis,Pi.single_apply,Matrix.sum_apply,Matrix.single_apply,
      ite_and,eq_comm]
  rw [e]
  apply lies.sum
  · intro j
    by_cases ij : i = j
    · subst j; simpa [hz] using lies.one H
    exact ⟨_,h ij (hy j),rfl⟩
  intro j k
  by_cases ij : j = i
  · subst j; simp [hz]
  exact Matrix.single_mul_single_of_ne _ _ _ _ ij _

private lemma col_lies {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    {i : Fin n} {y : Fin n → R} (hy : ∀ j, y j ∈ I) (hz : y i = 0) :
    lies H (1 + vecMulVec y (basis i)) := by
  have e : vecMulVec y (basis i) = ∑ j, Matrix.single j i (y j) := by
    ext a b
    simp [vecMulVec_apply,basis,Pi.single_apply,Matrix.sum_apply,Matrix.single_apply,
      ite_and,eq_comm]
  rw [e]
  apply lies.sum
  · intro j
    by_cases ij : j = i
    · subst j; simpa [hz] using lies.one H
    exact ⟨_,h ij (hy j),rfl⟩
  intro j k
  by_cases ik : i = k
  · subst k; simp [hz]
  exact Matrix.single_mul_single_of_ne _ _ _ _ ik _

private lemma outer_mul {x y u v : Fin n → R} (h : y ⬝ᵥ u = 0) :
    vecMulVec x y * vecMulVec u v = 0 := by
  rw [vecMulVec_mul_vecMulVec,h,zero_smul,vecMulVec_zero]

private lemma shear_comm {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    {k : Fin n} {x y : Fin n → R} (hx : ∀ j, x j ∈ I) (hy : ∀ j, y j ∈ I)
    (hxk : x k = 0) (hyk : y k = 0) (ho : y ⬝ᵥ x = 0) :
    lies H (1 + vecMulVec x y) := by
  let A := vecMulVec x (basis k)
  let B := vecMulVec (basis k) y
  have aa : A*A = 0 := outer_mul (by simp [basis,hxk])
  have ba : B*A = 0 := outer_mul ho
  have bb : B*B = 0 := outer_mul (by simp [basis,hyk])
  have ab : A*B = vecMulVec x y := by simp [A,B,vecMulVec_mul_vecMulVec,basis]
  have e : (1+A)*(1+B)*(1+(-A))*(1+(-B)) = 1+A*B := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,aa,ba,bb,Matrix.mul_zero,Matrix.zero_mul]
    abel
  rw [← ab,← e]
  refine (((col_lies h hx hxk).mul (row_lies h hy hyk)).mul ?_).mul ?_
  · simpa [A,neg_vecMulVec] using col_lies h (y := -x)
      (fun i => I.neg_mem (hx i)) (by simp [hxk] : (-x) k = 0)
  · simpa [B,vecMulVec_neg] using row_lies h (y := -y)
      (fun i => I.neg_mem (hy i)) (by simp [hyk] : (-y) k = 0)

private lemma shear {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    {k : Fin n} {x y : Fin n → R} (hx : ∀ j, x j ∈ I) (hy : ∀ j, y j ∈ I)
    (hyk : y k = 0) (ho : y ⬝ᵥ x = 0) :
    lies H (1 + vecMulVec x y) := by
  let u := x k • (basis k : Fin n → R)
  have hu : ∀ j, u j ∈ I := fun j => I.mul_mem_right _ (hx k)
  have hz : y ⬝ᵥ u = 0 := by simp [u,basis,dotProduct_smul,hyk]
  have h1 := shear_comm h (x := x-u) (fun i => I.sub_mem (hx i) (hu i)) hy
    (by simp [u,basis]) hyk (by rw [dotProduct_sub,hz,ho,sub_self])
  have h2 : lies H (1 + vecMulVec u y) := by
    rw [show u = x k • basis k from rfl,smul_vecMulVec,← vecMulVec_smul]
    exact row_lies h (fun i => I.mul_mem_left _ (hy i)) (by simp [hyk])
  have ht := h1.mul h2
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    outer_mul hz,add_zero,sub_vecMulVec] at ht
  convert ht using 1
  abel

private lemma shear_sum {ι : Type} [Fintype ι] {H : Subgroup (SL(n,R))} {x : Fin n → R}
    (Y : ι → Fin n → R) (hy : ∀ i, Y i ⬝ᵥ x = 0)
    (hm : ∀ i, lies H (1 + vecMulVec x (Y i))) :
    lies H (1 + vecMulVec x (∑ i, Y i)) := by
  have e : vecMulVec x (∑ i, Y i) = ∑ i, vecMulVec x (Y i) := by
    ext a b; simp [Matrix.sum_apply,Finset.sum_apply,vecMulVec_apply,Finset.mul_sum]
  rw [e]
  exact lies.sum _ hm (fun i _ => outer_mul (hy i))

-- 将正交行向量分解为每项至多有两个非零坐标的和。
set_option maxHeartbeats 1200000 in
private lemma tits_aux {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    (hn : 3 ≤ n) {x y z : Fin n → R} (hy : ∀ j, y j ∈ I)
    (hxy : y ⬝ᵥ x = 0) (hz : z ⬝ᵥ x = 1) {t : R} (ht : t ∈ I) :
    lies H (1 + vecMulVec (t • x) y) := by
  let Y := fun i j : Fin n =>
    (z i * y j * x i) • (basis j : Fin n → R) - (z i * y j * x j) • (basis i : Fin n → R)
  have hsum : y = ∑ i, ∑ j, Y i j := by
    funext l
    simp only [Finset.sum_apply,Y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
      basis,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,if_true]
    calc
      _ = (z ⬝ᵥ x) * y l - z l * (y ⬝ᵥ x) := by rw [hz,hxy]; ring
      _ = _ := by
        simp [dotProduct,Finset.mul_sum,mul_left_comm,mul_comm]
  have ho : ∀ i j, Y i j ⬝ᵥ (t • x) = 0 := by
    intro i j
    simp [Y,sub_dotProduct,smul_dotProduct,basis]
    ring
  rw [hsum]
  apply shear_sum _ (fun i => by rw [sum_dotProduct]; simp [ho])
  intro i
  apply shear_sum _ (ho i)
  intro j
  obtain ⟨k,ki,kj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
  refine shear h (fun l => I.mul_mem_right _ ht) (fun l => ?_) (k := k) ?_ (ho i j)
  · exact I.sub_mem (I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ (hy j))))
      (I.mul_mem_right _ (I.mul_mem_right _ (I.mul_mem_left _ (hy j))))
  simp [Y,basis,ki,kj]

set_option maxHeartbeats 1200000 in
private lemma core_roots (hn : 3 ≤ n) (I : Ideal R) {t : R} (ht : t ∈ I) :
    rootsIn (Ideal.span {t*t}) (elementaryRootSubgroup n R I).normalCore := by
  intro i j hij a ha g
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp ha
  let x := g.val.col i
  let y := (g⁻¹).val.row j
  let z := (g⁻¹).val.row i
  have eq (k : Fin n) : (g⁻¹).val.row k ⬝ᵥ x = (1 : Matrix (Fin n) (Fin n) R) k i := by
    change ((g⁻¹).val * g.val) k i = _
    rw [← coe_mul,inv_mul_cancel,coe_one]
  have he : (g * tr hij (t*t*r) * g⁻¹).val = 1 + vecMulVec (t • x) ((t*r) • y) := by
    have e : Matrix.single i j (t*t*r) =
        vecMulVec (t • (basis i : Fin n → R)) ((t*r) • basis j) := by
      ext a b
      by_cases h1 : a = i <;> by_cases h2 : b = j <;>
        simp [Matrix.single_apply,vecMulVec_apply,basis,h1,h2,mul_assoc] <;> grind
    rw [coe_mul,coe_mul,transvection_coe,e,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
      ← coe_mul,mul_inv_cancel,coe_one,mul_vecMulVec,vecMulVec_mul,mulVec_smul,smul_vecMul]
    simp [x,y,basis]
  apply lies.mem
  rw [he]
  have root : rootsIn I (elementaryRootSubgroup n R I) :=
    fun {i j} ij {a} ha => Subgroup.subset_closure (show tr ij a ∈ elementaryRootGeneratingSet n R I
      from ⟨i,j,ij,a,ha,rfl⟩)
  exact tits_aux root hn (z := z) (y := (t*r) • y) (fun l => I.mul_mem_right _ (I.mul_mem_right r ht))
    (by unfold y; rw [smul_dotProduct,eq]; simp [hij.symm])
    (by unfold z; rw [eq,Matrix.one_apply_eq]) ht

private abbrev red (n : ℕ) (J : Ideal R) : SL(n,R) →* SL(n,R ⧸ J) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk J)

private lemma red_entry {J : Ideal R} {a : SL(n,R)} (ha : red n J a = 1) (i j : Fin n) :
    a.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ J := by
  apply Ideal.Quotient.eq.mp
  have h : Ideal.Quotient.mk J (a.val i j) = (1 : Matrix (Fin n) (Fin n) (R ⧸ J)) i j :=
    congrArg (fun g : SL(n,R ⧸ J) => g.val i j) ha
  rw [h]; simp [Matrix.one_apply,apply_ite (Ideal.Quotient.mk J)]

private lemma red_root (J : Ideal R) : rootsIn J (red n J).ker := by
  intro i j hij a ha
  apply MonoidHom.mem_ker.mpr
  ext k l
  change Ideal.Quotient.mk J ((tr hij a).val k l) = (1 : Matrix (Fin n) (Fin n) (R ⧸ J)) k l
  simp [tr,transvection_coe,Matrix.one_apply,Matrix.single_apply,apply_ite (Ideal.Quotient.mk J),
    Ideal.Quotient.eq_zero_iff_mem.mpr ha]

private lemma row_move {H : Subgroup (SL(n,R))} {I : Ideal R} (h : rootsIn I H)
    (v : Fin n → R) {i : Fin n} {y : Fin n → R} (hy : ∀ j, y j ∈ I) (hz : y i = 0) :
    ∃ g ∈ H, ∀ l, (g • v) l = v l + if l = i then y ⬝ᵥ v else 0 := by
  obtain ⟨g,hg,he⟩ := row_lies h hy hz
  refine ⟨g,hg,fun l => ?_⟩
  rw [Matrix.SpecialLinearGroup.smul_def,smul_eq_mulVec,he,add_mulVec,one_mulVec,
    vecMulVec_mulVec]
  by_cases e : l = i <;> simp [basis,e]

end Elementary

variable {n : ℕ} {G : Type} [Group G]

set_option maxHeartbeats 1200000 in
private lemma pivot_aux {H : Subgroup (SL(n,R))} {J : Ideal R} (h : rootsIn J H)
    {i j k : Fin n} (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    {v z : Fin n → R} (hz : z ⬝ᵥ v = 1) (ha : v i ≠ 0)
    (hai : 1 - v i ∈ J) (hc : v k ∈ J) :
    ∃ g ∈ H, (g • v) i + (g • v) k = 1 := by
  let y := z - z i • (basis i : Fin n → R) - z j • basis j
  have hy : y ⬝ᵥ v = 1 - z i*v i - z j*v j := by
    simp only [y,basis,sub_dotProduct,hz,smul_dotProduct,single_one_dotProduct,smul_eq_mul]
  obtain ⟨t,hcp⟩ := stable (x := v j) (y := (1-v i)*(y ⬝ᵥ v)) ha
    ⟨z i + y ⬝ᵥ v,z j,1,by rw [hy]; ring⟩
  obtain ⟨a,b,hab⟩ := hcp
  obtain ⟨g,hg,e⟩ := row_move h v (i := j) (y := (t*(1-v i)) • y)
    (fun l => J.mul_mem_right _ (J.mul_mem_left _ hai)) (by simp [y,basis,ij.symm])
  have ei : (g • v) i = v i := by simp [e,ij]
  have ek : (g • v) k = v k := by simp [e,kj]
  have ej : (g • v) j = v j + t*((1-v i)*(y ⬝ᵥ v)) := by
    simp only [e,if_true,smul_dotProduct,smul_eq_mul,mul_assoc]
  let d := 1-v i-v k
  have hd : d ∈ J := J.sub_mem hai hc
  let w := (d*a) • (basis i : Fin n → R) + (d*b) • basis j
  obtain ⟨l,hl,el⟩ := row_move h (g • v) (i := k) (y := w) (fun r =>
    J.add_mem (J.mul_mem_right _ (J.mul_mem_right _ hd)) (J.mul_mem_right _ (J.mul_mem_right _ hd)))
    (by simp [w,basis,ki,kj])
  refine ⟨_,H.mul_mem hl hg,?_⟩
  rw [mul_smul,el,el,if_neg ki.symm,if_pos rfl,ei,ek]
  simp only [w,basis,add_dotProduct,smul_dotProduct,smul_eq_mul,single_one_dotProduct,ei,ej]
  unfold d
  linear_combination (1-v i-v k)*hab

-- 先将第 k 行从第 0 行中减去，再用正规性把行变换共轭回来。
set_option maxHeartbeats 1200000 in
private lemma pivot [NeZero n] {H : Subgroup (SL(n,R))} [H.Normal] {J : Ideal R}
    (hn : 3 ≤ n) (h : rootsIn J H) (hj : J ≠ ⊤)
    {g : SL(n,R)} (hg : red n J g = 1) :
    ∃ l ∈ H, (l*g).val 0 0 = 1 := by
  obtain ⟨j,hj0⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin n) (by simp; omega) 0
  obtain ⟨k,hk0,hkj⟩ := Fin.exists_ne_and_ne_of_two_lt 0 j hn
  let T := tr hk0.symm (1:R)
  let A := T⁻¹*g
  let v := A.val.col 0
  have v0 : v 0 = g.val 0 0 - g.val k 0 := by
    change ((T⁻¹).val * g.val) 0 0 = _
    unfold T tr
    rw [transvection_inv,transvection_coe,Matrix.add_mul,Matrix.one_mul]
    simp [Matrix.mul_apply,Matrix.single_apply,sub_eq_add_neg]
  have vk : v k = g.val k 0 := by
    change ((T⁻¹).val * g.val) k 0 = _
    unfold T tr
    rw [transvection_inv,transvection_coe,Matrix.add_mul,Matrix.one_mul]
    simp [Matrix.mul_apply,hk0.symm]
  have hc : v k ∈ J := by simpa [vk,Matrix.one_apply,hk0] using red_entry hg k 0
  have hai : 1-v 0 ∈ J := by
    rw [v0,sub_sub_eq_add_sub,add_sub_right_comm]
    exact J.add_mem (by simpa using J.neg_mem (red_entry hg 0 0)) (vk ▸ hc)
  have ha : v 0 ≠ 0 := fun h0 => hj ((Ideal.eq_top_iff_one J).mpr (by simpa [h0] using hai))
  have hz : (A⁻¹).val.row 0 ⬝ᵥ v = 1 := by
    change ((A⁻¹).val * A.val) 0 0 = _
    rw [← coe_mul,inv_mul_cancel,coe_one,Matrix.one_apply_eq]
  obtain ⟨l,hl,e⟩ := pivot_aux h hj0.symm hk0 hkj hz ha hai hc
  refine ⟨_,Subgroup.Normal.conj_mem (show H.Normal from inferInstance) l hl T,?_⟩
  rw [mul_assoc,mul_assoc]
  change (T.val * (l*A).val) 0 0 = 1
  unfold T tr
  rw [transvection_coe,Matrix.add_mul,Matrix.one_mul]
  simpa [Matrix.mul_apply,Matrix.single_apply] using
    (show (l*A).val 0 0 + (l*A).val k 0 = 1 from e)

set_option maxHeartbeats 1200000 in
private lemma first_col {J : Ideal R} (f : SL(n+1,R) →* G) (h : rootsIn J f.ker)
    (hn : 3 ≤ n+1) (hj : J ≠ ⊤) {g : SL(n+1,R)} (hg : red (n+1) J g = 1) :
    ∃ A : SL(n+1,R), f A = f g ∧ red (n+1) J A = 1 ∧ A.val.col 0 = basis 0 := by
  let H := f.ker ⊓ (red (n+1) J).ker
  have hr : rootsIn J H := fun {i j} ij {a} ha => ⟨h ij ha,red_root J ij ha⟩
  obtain ⟨l,hl,he⟩ := pivot hn hr hj hg
  let A := l*g
  have ha : red (n+1) J A = 1 := by
    rw [show A = l*g from rfl,map_mul,MonoidHom.mem_ker.mp hl.2,hg,one_mul]
  let x := A.val.col 0
  have hx : x 0 = 1 := he
  have hm : ∀ i, ((basis 0 : Fin (n+1) → R) - x) i ∈ J := by
    intro i
    simpa [x,basis,Pi.single_apply,Matrix.one_apply,Matrix.col] using J.neg_mem (red_entry ha i 0)
  obtain ⟨B,hb,eb⟩ := col_lies hr hm (show ((basis 0 : Fin (n+1) → R) - x) 0 = 0 by simp [basis,hx])
  refine ⟨B*A,?_,?_,?_⟩
  · rw [map_mul,MonoidHom.mem_ker.mp hb.1,one_mul,show A = l*g from rfl,
      map_mul,MonoidHom.mem_ker.mp hl.1,one_mul]
  · rw [map_mul,MonoidHom.mem_ker.mp hb.2,ha,one_mul]
  change B.val *ᵥ x = basis 0
  rw [eb,add_mulVec,one_mulVec,vecMulVec_mulVec]
  simp [basis,hx]

-- 在同余子群中逐次剥离首行和首列，保留在 f 下的像。
set_option maxHeartbeats 1200000 in
private lemma reduce_rank {J : Ideal R} (f : SL(n+1,R) →* G) (h : rootsIn J f.ker)
    (hn : 3 ≤ n+1) (hj : J ≠ ⊤) {g : SL(n+1,R)} (hg : red (n+1) J g = 1) :
    ∃ B : SL(n,R), red n J B = 1 ∧ f (pad B) = f g := by
  obtain ⟨A,he,ha,hc⟩ := first_col f h hn hj hg
  have h0 : A.val 0 0 = 1 := by simpa [Matrix.col,basis] using congrFun hc 0
  have hs (i : Fin n) : A.val i.succ 0 = 0 := by
    simpa [Matrix.col,basis] using congrFun hc i.succ
  let B : SL(n,R) := ⟨A.val.submatrix Fin.succ Fin.succ,(det_split _ h0 hs).symm.trans A.prop⟩
  refine ⟨B,?_,?_⟩
  · ext i j
    change Ideal.Quotient.mk J (A.val i.succ j.succ) = (1 : Matrix (Fin n) (Fin n) (R ⧸ J)) i j
    rw [Ideal.Quotient.eq.mpr (red_entry ha i.succ j.succ)]
    simp [Matrix.one_apply,apply_ite (Ideal.Quotient.mk J)]
  let y := A.val.row 0 - basis 0
  have hy : ∀ i, y i ∈ J := by
    intro i
    simpa [y,basis,Pi.single_apply,Matrix.one_apply,Matrix.row,eq_comm] using red_entry ha 0 i
  obtain ⟨L,hL,eL⟩ := row_lies h hy (show y 0 = 0 by simp [y,Matrix.row,basis,h0])
  have eq : pad B * L = A := by
    apply Subtype.ext
    change padMat B.val * L.val = _
    rw [eL,Matrix.mul_add,Matrix.mul_one,mul_vecMulVec]
    have hcol : padMat B.val *ᵥ basis 0 = basis 0 := by
      rw [basis,mulVec_single_one]
      ext i; cases i using Fin.cases <;> simp [Matrix.col,padMat]
    rw [hcol]
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.add_apply,padMat,B,y,vecMulVec_apply,basis,Matrix.row,h0,hs]
  rw [← he,← eq,map_mul,MonoidHom.mem_ker.mp hL,mul_one]

private lemma finite_from_kernel {A B : Type} [Group A] [Group B] [Finite B]
    (f : A →* G) (r : A →* B) (hf : (f '' (r.ker : Set A)).Finite) : Finite f.range := by
  classical
  have he : (Set.range f).Finite := by
    obtain ⟨s,_,hs,he⟩ := (Set.toFinite (r '' Set.univ)).exists_subset_finite_image_eq
      (Set.Subset.refl _)
    apply (hs.biUnion (fun a _ => hf.image (fun y => f a * y))).subset
    rintro _ ⟨a,rfl⟩
    have hm : r a ∈ r '' s := by rw [he]; exact Set.mem_image_of_mem _ (Set.mem_univ _)
    obtain ⟨b,hb,h⟩ := hm
    refine Set.mem_iUnion₂.mpr ⟨b,hb,_,⟨b⁻¹*a,?_,rfl⟩,?_⟩
    · change r (b⁻¹*a) = 1
      rw [map_mul,map_inv,h,inv_mul_cancel]
    simp
  exact he

/- 三阶情形。采用 Bass–Milnor–Serre 第 5 节的 Mennicke 符号计算。
Rep J f a b g 表示首行为 (a,b) 的二阶同余矩阵嵌入三阶后像为 g。
乘法公式只需配合有限生成性和有限商环，无需计算符号群的精确阶。 -/
section Three

section Identities
omit [IsDomain R] [CharZero R] [Module.Finite ℤ R]

variable {J : Ideal R} {f : SL(3,R) →* G}
private def lo (p q : R) : SL(3,R) := ⟨!![1,0,0;p,1,0;q,0,1],by simp [det_fin_three]⟩
private def up (p q : R) : SL(3,R) := ⟨!![1,p,q;0,1,0;0,0,1],by simp [det_fin_three]⟩

private lemma pad_val (A : SL(2,R)) : (pad A).val =
    !![1,0,0;0,A.val 0 0,A.val 0 1;0,A.val 1 0,A.val 1 1] := by
  change padMat _ = _
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma lo_kill (h : rootsIn J f.ker) {p q : R} (hp : p ∈ J) (hq : q ∈ J) :
    f (lo p q) = 1 := by
  apply MonoidHom.mem_ker.mp
  apply lies.mem
  have e : (lo p q).val = 1 + vecMulVec ![0,p,q] (basis 0) := by
    ext i j; rw [Matrix.add_apply,vecMulVec_apply]; fin_cases i <;> fin_cases j <;> simp [lo,basis]
  rw [e]
  exact col_lies h (fun i => by fin_cases i <;> simp [hp,hq]) rfl

private lemma up_kill (h : rootsIn J f.ker) {p q : R} (hp : p ∈ J) (hq : q ∈ J) :
    f (up p q) = 1 := by
  apply MonoidHom.mem_ker.mp
  apply lies.mem
  have e : (up p q).val = 1 + vecMulVec (basis 0) ![0,p,q] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [up,basis]
  rw [e]
  exact row_lies h (fun i => by fin_cases i <;> simp [hp,hq]) rfl

set_option maxHeartbeats 1200000 in
private lemma lo_comm (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) (p q : R) :
    Commute (f (pad A)) (f (lo p q)) := by
  let x := (A.val 0 0-1)*p + A.val 0 1*q
  let y := A.val 1 0*p + (A.val 1 1-1)*q
  have hx : x ∈ J := J.add_mem (J.mul_mem_right _ (by simpa using red_entry ha 0 0))
    (J.mul_mem_right _ (by simpa using red_entry ha 0 1))
  have hy : y ∈ J := J.add_mem (J.mul_mem_right _ (by simpa using red_entry ha 1 0))
    (J.mul_mem_right _ (by simpa using red_entry ha 1 1))
  have e : pad A * lo p q = lo x y * lo p q * pad A := by
    apply Subtype.ext
    change (pad A).val * (lo p q).val = (lo x y).val * (lo p q).val * (pad A).val
    rw [pad_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lo,mul_apply,Fin.sum_univ_three,x,y] <;> ring
  simpa [Commute,SemiconjBy,map_mul,lo_kill h hx hy] using congrArg f e

set_option maxHeartbeats 1200000 in
private lemma up_comm (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) (p q : R) :
    Commute (f (pad A)) (f (up p q)) := by
  let x := p*(A.val 0 0-1) + q*A.val 1 0
  let y := p*A.val 0 1 + q*(A.val 1 1-1)
  have hx : x ∈ J := J.add_mem (J.mul_mem_left _ (by simpa using red_entry ha 0 0))
    (J.mul_mem_left _ (by simpa using red_entry ha 1 0))
  have hy : y ∈ J := J.add_mem (J.mul_mem_left _ (by simpa using red_entry ha 0 1))
    (J.mul_mem_left _ (by simpa using red_entry ha 1 1))
  have e : up p q * pad A = pad A * up x y * up p q := by
    apply Subtype.ext
    change (up p q).val * (pad A).val = (pad A).val * (up x y).val * (up p q).val
    rw [pad_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [up,mul_apply,Fin.sum_univ_three,x,y] <;> ring
  simpa [Commute,SemiconjBy,map_mul,up_kill h hx hy] using (congrArg f e).symm

private def rot (p q : R) := up p q * lo (-p) (-q) * up p q

private lemma rot_comm (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) (p q : R) :
    Commute (f (pad A)) (f (rot p q)) := by
  rw [rot,map_mul,map_mul]
  exact ((up_comm h ha _ _).mul_right (lo_comm h ha _ _)).mul_right (up_comm h ha _ _)

set_option maxHeartbeats 1200000 in
private lemma rot1 : (rot (1:R) 0).val = !![0,1,0;-1,0,0;0,0,1] := by
  change (up 1 0).val * (lo (-1) (-0)).val * (up 1 0).val = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [up,lo,mul_apply,Fin.sum_univ_three]

set_option maxHeartbeats 1200000 in
private lemma rot12 : (rot (1:R) 0 * rot 0 1).val = !![0,1,0;0,0,-1;-1,0,0] := by
  change (rot (1:R) 0).val * ((up 0 1).val * (lo (-0) (-1)).val * (up 0 1).val) = _
  rw [rot1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [up,lo,mul_apply,Fin.sum_univ_three]

private abbrev lower (t : R) := tr (show (1 : Fin 2) ≠ 0 by decide) t
private abbrev upper (t : R) := tr (show (0 : Fin 2) ≠ 1 by decide) t

set_option maxHeartbeats 1200000 in
private lemma lower_comm (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) (t : R) :
    Commute (f (pad A)) (f (pad (lower t))) := by
  have e : lo 0 t * up 1 0 = pad (lower t) * (up 1 0 * lo 0 t) := by
    apply Subtype.ext
    change (lo 0 t).val * (up 1 0).val = (pad (lower t)).val * ((up 1 0).val * (lo 0 t).val)
    rw [pad_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lo,up,lower,tr,transvection_coe,mul_apply,Fin.sum_univ_three]
  have he := congrArg f e
  simp only [map_mul] at he
  rw [eq_mul_inv_of_mul_eq he.symm]
  exact ((lo_comm h ha _ _).mul_right (up_comm h ha _ _)).mul_right
    (((up_comm h ha _ _).mul_right (lo_comm h ha _ _)).inv_right)

private lemma det2 (A : SL(2,R)) :
    A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 := (det_fin_two A.val).symm.trans A.prop

private def Q (B : SL(2,R)) : SL(3,R) :=
  ⟨!![B.val 0 0,-B.val 0 1,0;-B.val 1 0,B.val 1 1,0;0,0,1],
    by simpa [det_fin_three] using det2 B⟩

private def S (B : SL(2,R)) : SL(3,R) :=
  ⟨!![B.val 0 0,0,B.val 0 1;0,1,0;B.val 1 0,0,B.val 1 1],
    by simpa [det_fin_three] using det2 B⟩

set_option maxHeartbeats 1200000 in
private lemma image_Q (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) :
    f (Q A) = f (pad A) := by
  let W := rot (1:R) 0 * rot 0 1
  have e : Q A * W = W * pad A := by
    apply Subtype.ext
    change (Q A).val * W.val = W.val * (pad A).val
    unfold W
    rw [rot12,pad_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q,mul_apply,Fin.sum_univ_three]
  apply mul_right_cancel (b := f W)
  rw [← map_mul,e,map_mul]
  unfold W
  rw [map_mul]
  exact ((rot_comm h ha _ _).mul_right (rot_comm h ha _ _)).symm.eq

set_option maxHeartbeats 1200000 in
private lemma image_S (h : rootsIn J f.ker) {A : SL(2,R)} (ha : red 2 J A = 1) :
    f (S A) = f (pad A) := by
  let W := rot (1:R) 0
  have e : S A * W = W * pad A := by
    apply Subtype.ext
    change (S A).val * W.val = W.val * (pad A).val
    unfold W
    rw [rot1,pad_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S,mul_apply,Fin.sum_univ_three]
  apply mul_right_cancel (b := f W)
  rw [← map_mul,e,map_mul]
  exact (rot_comm h ha _ _).symm.eq

private lemma kill_pad (h : rootsIn J f.ker) {i j : Fin 2} (ij : i ≠ j)
    {t : R} (ht : t ∈ J) : f (pad (tr ij t)) = 1 := by
  rw [pad_tr]
  exact MonoidHom.mem_ker.mp (h _ ht)

private def Rep (J : Ideal R) (f : SL(3,R) →* G) (a b : R) (g : G) :=
  ∃ A : SL(2,R), red 2 J A = 1 ∧ A.val 0 0 = a ∧ A.val 0 1 = b ∧ f (pad A) = g

variable {a b c d : R} {g l : G}

set_option maxHeartbeats 1200000 in
private lemma Rep.unique (h : rootsIn J f.ker) (hg : Rep J f a b g) (hl : Rep J f a b l) :
    g = l := by
  obtain ⟨A,ha,rfl,rfl,rfl⟩ := hg
  obtain ⟨B,hb,h0,h1,rfl⟩ := hl
  let t := B.val 1 0 * A.val 1 1 - B.val 1 1 * A.val 1 0
  have ht : t ∈ J := J.sub_mem (J.mul_mem_right _ (by simpa using red_entry hb 1 0))
    (J.mul_mem_left _ (by simpa using red_entry ha 1 0))
  have e : B*A⁻¹ = lower t := by
    have hd := det2 B
    rw [h0,h1] at hd
    apply Subtype.ext
    change B.val * A.val.adjugate = (lower t).val
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two,lower,tr,transvection_coe,mul_apply,Fin.sum_univ_two,h0,h1,t] <;>
      first | ring1 | linear_combination det2 A | linear_combination hd
  have hm := congrArg (fun x => f (pad x)) e
  simp only [map_mul,map_inv] at hm
  exact (mul_inv_eq_one.mp (hm.trans (kill_pad h _ ht))).symm

private lemma Rep.shiftB (h : rootsIn J f.ker) (hg : Rep J f a b g) {t : R} (ht : t ∈ J) :
    Rep J f a (b+t*a) g := by
  obtain ⟨A,ha,rfl,rfl,rfl⟩ := hg
  refine ⟨A*upper t,?_,?_,?_,?_⟩
  · rw [map_mul,ha,one_mul]
    exact MonoidHom.mem_ker.mp (red_root J _ ht)
  · change (A.val * (upper t).val) 0 0 = _
    simp [upper,tr,transvection_coe,mul_apply,Fin.sum_univ_two]
  · change (A.val * (upper t).val) 0 1 = _
    simp [upper,tr,transvection_coe,mul_apply,Fin.sum_univ_two]; ring
  rw [map_mul,map_mul,kill_pad h _ ht,mul_one]

set_option maxHeartbeats 1200000 in
private lemma Rep.shiftA (h : rootsIn J f.ker) (hg : Rep J f a b g) (t : R) :
    Rep J f (a+t*b) b g := by
  obtain ⟨A,ha,rfl,rfl,rfl⟩ := hg
  refine ⟨(lower t)⁻¹ * A * lower t,?_,?_,?_,?_⟩
  · simp [map_mul,ha]
  · change ((lower t).val.adjugate * A.val * (lower t).val) 0 0 = _
    simp [adjugate_fin_two,lower,tr,transvection_coe,mul_apply,vecMul,dotProduct,Fin.sum_univ_two,mul_comm]
  · change ((lower t).val.adjugate * A.val * (lower t).val) 0 1 = _
    simp [adjugate_fin_two,lower,tr,transvection_coe,mul_apply,vecMul,dotProduct,Fin.sum_univ_two]
  simp only [map_mul,map_inv]
  exact (lower_comm h ha t).symm.inv_mul_cancel

private lemma red2 {A : SL(2,R)} (h0 : A.val 0 0 - 1 ∈ J) (h1 : A.val 0 1 ∈ J)
    (h2 : A.val 1 0 ∈ J) (h3 : A.val 1 1 - 1 ∈ J) : red 2 J A = 1 := by
  ext i j
  change Ideal.Quotient.mk J (A.val i j) = (1 : Matrix (Fin 2) (Fin 2) (R ⧸ J)) i j
  fin_cases i <;> fin_cases j <;> simp [Ideal.Quotient.eq.mpr h0,Ideal.Quotient.eq.mpr h3,
    Ideal.Quotient.eq_zero_iff_mem.mpr h1,Ideal.Quotient.eq_zero_iff_mem.mpr h2]

-- Mennicke 的乘法公式，两个矩阵共享左上角元素。
set_option maxHeartbeats 1200000 in
private lemma menn_calc (A B C : SL(2,R))
    (ha : B.val 0 0 = A.val 0 0)
    (e0 : C.val 0 0 = A.val 0 0) (e1 : C.val 0 1 = A.val 0 1 * B.val 0 1)
    (e2 : C.val 1 0 = -(A.val 1 0 * B.val 1 0))
    (e3 : C.val 1 1 = A.val 1 1 - A.val 0 1 * A.val 1 0 * B.val 1 1) :
    lo (B.val 1 0) 0 * pad A * Q B =
      up (-B.val 0 1) 0 * pad (lower (A.val 1 0 * B.val 1 1)) *
        (S C * pad (upper (A.val 0 1))) := by
  have hd := det2 B
  rw [ha] at hd
  apply Subtype.ext
  change (lo (B.val 1 0) 0).val * (pad A).val * (Q B).val =
    (up (-B.val 0 1) 0).val * (pad (lower (A.val 1 0 * B.val 1 1))).val *
      ((S C).val * (pad (upper (A.val 0 1))).val)
  rw [pad_val,pad_val,pad_val]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q,S,lo,up,lower,upper,tr,transvection_coe,mul_apply,Fin.sum_univ_three,ha,e0,e1,e2,e3] <;>
    first | ring1 | linear_combination hd

set_option maxHeartbeats 1200000 in
private lemma Rep.mul (h : rootsIn J f.ker) (hg : Rep J f a b g) (hl : Rep J f a d l) :
    Rep J f a (b*d) (g*l) := by
  obtain ⟨A,ha,rfl,rfl,rfl⟩ := hg
  obtain ⟨B,hb,he,rfl,rfl⟩ := hl
  have hd := det2 B
  rw [he] at hd
  let C : SL(2,R) := ⟨!![A.val 0 0,A.val 0 1 * B.val 0 1;
    -(A.val 1 0 * B.val 1 0),A.val 1 1 - A.val 0 1 * A.val 1 0 * B.val 1 1],by
    simp [det_fin_two]
    linear_combination det2 A - A.val 0 1 * A.val 1 0 * hd⟩
  have h1 : A.val 0 1 ∈ J := by simpa using red_entry ha 0 1
  have h2 : A.val 1 0 ∈ J := by simpa using red_entry ha 1 0
  have h3 : B.val 0 1 ∈ J := by simpa using red_entry hb 0 1
  have h4 : B.val 1 0 ∈ J := by simpa using red_entry hb 1 0
  have hc : red 2 J C = 1 := by
    apply red2
    · exact (by simpa using red_entry ha 0 0 : A.val 0 0 - 1 ∈ J)
    · exact J.mul_mem_right _ h1
    · exact J.neg_mem (J.mul_mem_right _ h2)
    · change A.val 1 1 - A.val 0 1 * A.val 1 0 * B.val 1 1 - 1 ∈ J
      rw [sub_right_comm]
      exact J.sub_mem (by simpa using red_entry ha 1 1)
        (J.mul_mem_right _ (J.mul_mem_right _ h1))
  refine ⟨C,hc,rfl,rfl,?_⟩
  have hm := congrArg f (menn_calc A B C he rfl rfl rfl rfl)
  rw [map_mul,map_mul,map_mul,map_mul,map_mul,lo_kill h h4 J.zero_mem,
    up_kill h (J.neg_mem h3) J.zero_mem,image_Q h hb,image_S h hc,
    kill_pad h _ (J.mul_mem_right (B.val 1 1) h2),kill_pad h _ h1] at hm
  simpa using hm.symm

private lemma Rep.data (hg : Rep J f a b g) : a - 1 ∈ J ∧ b ∈ J ∧ IsCoprime a b := by
  obtain ⟨A,ha,rfl,rfl,rfl⟩ := hg
  refine ⟨by simpa using red_entry ha 0 0, by simpa using red_entry ha 0 1,
    A.val 1 1,-A.val 1 0,?_⟩
  linear_combination det2 A

private lemma Rep.nonzero (hg : Rep J f a b g) (hj : J ≠ ⊤) : a ≠ 0 := by
  intro he
  exact hj ((Ideal.eq_top_iff_one J).mpr (by simpa [he] using J.neg_mem hg.data.1))

end Identities

variable {J : Ideal R} {f : SL(3,R) →* G} {a b c d : R} {g l : G}

private lemma Rep.torsion {q : R} (hq : q ≠ 0) (hj : Ideal.span {q} ≠ ⊤)
    (h : rootsIn (Ideal.span {q}) f.ker) (hg : Rep (Ideal.span {q}) f a b g) :
    IsOfFinOrder g := by
  have hp (n : ℕ) : Rep (Ideal.span {q}) f a (b^(n+1)) (g^(n+1)) := by
    induction n with
    | zero => simpa using hg
    | succ n ih => rw [pow_succ b (n+1),pow_succ g (n+1)]; exact Rep.mul h ih hg
  let K := Ideal.span {a*q}
  have : Finite (R ⧸ K) := Ring.HasFiniteQuotients.finiteQuotient
    (mt Ideal.span_singleton_eq_bot.mp (mul_ne_zero (hg.nonzero hj) hq))
  obtain ⟨i,j,hij,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Ideal.Quotient.mk K (b^(i+1)))
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  have he : b^(j+1)+(q*t)*a = b^(i+1) := by linear_combination -ht
  have hu := Rep.shiftB h (hp j) (show q*t ∈ Ideal.span {q} from
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  rw [he] at hu
  have heq := Rep.unique h (hp i) hu
  by_contra hn
  exact hij (Nat.succ.inj (injective_pow_iff_not_isOfFinOrder.mpr hn heq))

-- 先调整两个右上角元素，再用 Bézout 等式使左上角元素相等。
private lemma Rep.comm_aux {q : R} (h : rootsIn (Ideal.span {q}) f.ker)
    (hg : Rep (Ideal.span {q}) f a b g) (hl : Rep (Ideal.span {q}) f c d l) (hd : d ≠ 0) :
    Commute g l := by
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hg.data.2.1
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hl.data.2.1
  have hv0 : v ≠ 0 := fun he => hd (by rw [hv,he,mul_zero])
  have hcp := hg.data.2.2.of_isCoprime_of_dvd_right (show u ∣ b by rw [hu]; exact dvd_mul_left ..)
  obtain ⟨x,y,he⟩ := hcp
  obtain ⟨t,hs⟩ := stable (x := u) (y := a) hv0 ⟨0,y,x,by linear_combination he⟩
  obtain ⟨r,s,hrs⟩ := hs
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp
    (show c-a ∈ Ideal.span {q} by
      simpa using (Ideal.span {q}).sub_mem hl.data.1 hg.data.1)
  have e : a + (w*s)*(b+q*t*a) = c + (-(w*r))*d := by
    rw [hu,hv]
    linear_combination q*w*hrs - hw
  have h1 := Rep.shiftA h (Rep.shiftB h hg
    (show q*t ∈ Ideal.span {q} from Ideal.mem_span_singleton.mpr (dvd_mul_right ..))) (w*s)
  rw [e] at h1
  have h2 := Rep.shiftA h hl (-(w*r))
  have h3 := Rep.mul h h2 h1
  rw [mul_comm d] at h3
  exact Rep.unique h (Rep.mul h h1 h2) h3

private lemma Rep.comm {q : R} (hq : q ≠ 0) (hj : Ideal.span {q} ≠ ⊤)
    (h : rootsIn (Ideal.span {q}) f.ker)
    (hg : Rep (Ideal.span {q}) f a b g) (hl : Rep (Ideal.span {q}) f c d l) :
    Commute g l := by
  by_cases hd : d = 0
  · apply Rep.comm_aux h hg (Rep.shiftB h hl (show q ∈ Ideal.span {q} from
      Ideal.subset_span (Set.mem_singleton _)))
    rw [hd,zero_add]
    exact mul_ne_zero hq (hl.nonzero hj)
  exact Rep.comm_aux h hg hl hd

set_option maxHeartbeats 1200000 in
private lemma finite_symbols {q : R} (hq : q ≠ 0) (hj : Ideal.span {q} ≠ ⊤)
    (h : rootsIn (Ideal.span {q}) f.ker) :
    ((f.comp (pad (n := 2))) '' ((red 2 (Ideal.span {q})).ker : Set (SL(2,R)))).Finite := by
  let C := (red 2 (Ideal.span {q})).ker
  let L := (f.comp pad).comp C.subtype
  have hr (x : L.range) : ∃ a b : R, Rep (Ideal.span {q}) f a b x.val := by
    obtain ⟨x,⟨A,rfl⟩⟩ := x
    exact ⟨_,_,A.val,MonoidHom.mem_ker.mp A.prop,rfl,rfl,rfl⟩
  have cm (x y : L.range) : x*y = y*x := by
    obtain ⟨a,b,hx⟩ := hr x
    obtain ⟨c,d,hy⟩ := hr y
    exact Subtype.ext (Rep.comm hq hj h hx hy).eq
  let : CommGroup L.range := { (inferInstance : Group L.range) with mul_comm := cm }
  have : Finite (R ⧸ Ideal.span {q}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hq)
  have : Group.FG (SL(2,R)) := sl2_fg
  have : C.FiniteIndex := Subgroup.finiteIndex_ker _
  have : Group.FG C := inferInstance
  have : Group.FG L.range := Group.fg_of_surjective L.rangeRestrict_surjective
  have hf : Finite L.range := by
    apply CommGroup.finite_of_fg_isMulTorsion
    intro x
    obtain ⟨a,b,hx⟩ := hr x
    obtain ⟨m,hm,hm'⟩ := (Rep.torsion hq hj h hx).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext hm'⟩
  apply (show (L.range : Set G).Finite from hf).subset
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨⟨A,hA⟩,rfl⟩

end Three

private lemma finite_image {q : R} (hq : q ≠ 0) (hj : Ideal.span {q} ≠ ⊤)
    (n : ℕ) (hn : 3 ≤ n) (f : SL(n,R) →* G) (h : rootsIn (Ideal.span {q}) f.ker) :
    Finite f.range := by
  have : Finite (R ⧸ Ideal.span {q}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hq)
  induction n, hn using Nat.le_induction with
  | base =>
    apply finite_from_kernel f (red 3 (Ideal.span {q}))
    apply (finite_symbols hq hj h).subset
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨B,hb,he⟩ := reduce_rank f h (by decide) hj (MonoidHom.mem_ker.mp hg)
    exact ⟨B,hb,he⟩
  | succ n hn ih =>
    have hp : rootsIn (Ideal.span {q}) (f.comp pad).ker := by
      intro i j ij x hx
      change f (pad (tr ij x)) = 1
      rw [pad_tr]
      exact MonoidHom.mem_ker.mp (h _ hx)
    have hf := ih (f.comp pad) hp
    apply finite_from_kernel f (red (n+1) (Ideal.span {q}))
    apply (show ((f.comp pad).range : Set G).Finite from hf).subset
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨B,_,he⟩ := reduce_rank f h (by omega) hj (MonoidHom.mem_ker.mp hg)
    exact ⟨B,he⟩

private lemma root_index (m : ℕ) (hm : 3 ≤ m) (I : Ideal R) (hi : I ≠ ⊥) :
    (elementaryRootSubgroup m R I).FiniteIndex := by
  obtain ⟨r,hr,hr0⟩ := I.ne_bot_iff.mp hi
  let t := (2:R)*r
  have ht : t ∈ I := I.mul_mem_left _ hr
  have ht0 : t ≠ 0 := mul_ne_zero (by norm_num) hr0
  have hq : t*t ≠ 0 := mul_ne_zero ht0 ht0
  have hj : Ideal.span {t*t} ≠ ⊤ := by
    intro he
    have hu := (IsUnit.mul_iff.mp (Ideal.span_singleton_eq_top.mp he)).1
    have h2 : IsUnit (2:R) := (IsUnit.mul_iff.mp hu).1
    have hu' := h2.map (Algebra.norm ℤ (S := R))
    rw [show (2:R) = ((2:ℕ):R) by norm_num,Algebra.norm_natCast] at hu'
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℤ) (M := R)).ne'
    rw [hk,pow_succ,IsUnit.mul_iff] at hu'
    have bad := hu'.2
    norm_num [Int.isUnit_iff] at bad
  let H := (elementaryRootSubgroup m R I).normalCore
  let F := QuotientGroup.mk' H
  have h : rootsIn (Ideal.span {t*t}) F.ker := by
    rw [show F = QuotientGroup.mk' H from rfl,QuotientGroup.ker_mk']
    exact core_roots hm I ht
  have : Finite F.range := finite_image hq hj m hm F h
  have hfi : F.ker.FiniteIndex := Subgroup.finiteIndex_ker F
  rw [show F = QuotientGroup.mk' H from rfl,QuotientGroup.ker_mk'] at hfi
  exact Subgroup.finiteIndex_of_le (Subgroup.normalCore_le _)

end
end RootIndex

theorem OMA.solution : type_of% @OMA.S_mo_339960.main := by
  intro m hm α hα I hi
  have : Module.Finite ℤ (Algebra.adjoin ℤ ({α} : Set ℂ)) :=
    Algebra.finite_adjoin_simple_of_isIntegral hα
  have : Module.Finite ℤ (intAdjoin α) :=
    Module.Finite.equiv (Subring.closureEquivAdjoinInt ({α} : Set ℂ)).symm.toLinearEquiv
  exact RootIndex.root_index m hm I hi
