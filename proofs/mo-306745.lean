import OMAStatements.S_mo_306745

open OMA.S_mo_306745
open scoped TensorProduct
noncomputable section
namespace IntegralCoordinates

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Fin r → ℤ}

def swapGen : Gen r → Gen r
  | .E i => .F i
  | .F i => .E i
  | .K i => .Kinv i
  | .Kinv i => .K i

def swapT (r : ℕ) : T r →ₐ[Kq] T r :=
  FreeAlgebra.lift Kq (fun x => FreeAlgebra.ι Kq (swapGen x))

@[simp] lemma swE (i : Fin r) : swapT r (gE i) = gF i := by simp [swapT, gE, gF, swapGen]
@[simp] lemma swF (i : Fin r) : swapT r (gF i) = gE i := by simp [swapT, gE, gF, swapGen]
@[simp] lemma swK (i : Fin r) : swapT r (gK i) = gKinv i := by simp [swapT, gK, gKinv, swapGen]
@[simp] lemma swI (i : Fin r) : swapT r (gKinv i) = gK i := by simp [swapT, gK, gKinv, swapGen]

lemma swapT_sq (x : T r) : swapT r (swapT r x) = x := by
  have h : (swapT r).comp (swapT r) = AlgHom.id Kq (T r) := by
    ext g
    cases g <;> simp [swapT, swapGen]
  exact DFunLike.congr_fun h x

lemma rel {x y : T r} (h : UqRel C d x y) : mkU C d x = mkU C d y :=
  RingQuot.mkAlgHom_rel Kq h

lemma ki (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) (i : Fin r) :
    mkU C d (gK i) * mkU C d (gKinv i) = 1 ∧
    mkU C d (gKinv i) * mkU C d (gK i) = 1 := by
  constructor
  · simpa only [map_mul, map_one] using rel (C := C) (d := d) (.K_Kinv i)
  · simpa only [map_mul, map_one] using rel (C := C) (d := d) (.Kinv_K i)

lemma invconj {A : Type} [Ring A] [Algebra Kq A] {a b x : A} {z : ℤ}
    (h : b * a = 1) (e : a * x * b = q ^ z • x) : b * x * a = q ^ (-z) • x := by
  have hq : q ≠ 0 := RatFunc.X_ne_zero
  have e' := congrArg (fun y => b * y * a) e
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one,
      mul_smul_comm, smul_mul_assoc] at e'
  rw [zpow_neg]
  exact ((inv_smul_eq_iff₀ (zpow_ne_zero _ hq)).mpr e').symm

lemma swap_respects (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) :
    ∀ ⦃x y⦄, UqRel C d x y →
      (mkU C d).comp (swapT r) x = (mkU C d).comp (swapT r) y := by
  let u : Fin r → (Uq C d)ˣ := fun i =>
    ⟨mkU C d (gK i), mkU C d (gKinv i), (ki C d i).1, (ki C d i).2⟩
  intro x y h
  cases h <;> simp only [AlgHom.comp_apply, map_mul, map_sub, map_smul, map_one,
    swK, swI, swE, swF]
  · exact (ki C d _).2
  · exact (ki C d _).1
  · rename_i i j
    have e : Commute (↑(u i) : Uq C d) (↑(u j)) := by
      change mkU C d (gK i) * mkU C d (gK j) = mkU C d (gK j) * mkU C d (gK i)
      simpa only [map_mul] using rel (C := C) (d := d) (.K_K i j)
    exact (e.units_inv_left.units_inv_right).eq
  · rename_i i j
    have e := rel (C := C) (d := d) (.K_F i j)
    simp only [map_mul, map_smul] at e
    simpa only [neg_neg] using invconj (ki C d i).2 e
  · rename_i i j
    have e := rel (C := C) (d := d) (.K_E i j)
    simp only [map_mul, map_smul] at e
    exact invconj (ki C d i).2 e
  · rename_i i
    have e := rel (C := C) (d := d) (.E_F_same i)
    simp only [map_mul, map_sub, map_smul] at e
    rw [← neg_sub, e, smul_sub, neg_sub, smul_sub]
  · rename_i i j hij
    simpa only [map_mul] using (rel (C := C) (d := d) (.E_F_diff j i hij.symm)).symm
  · rename_i i j hij
    simpa only [map_sum, map_mul, map_smul, map_pow, swE, map_zero] using
      rel (C := C) (d := d) (.serre_F i j hij)
  · rename_i i j hij
    simpa only [map_sum, map_mul, map_smul, map_pow, swF, map_zero] using
      rel (C := C) (d := d) (.serre_E i j hij)

def swapU (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) : Uq C d →ₐ[Kq] Uq C d :=
  RingQuot.liftAlgHom Kq ⟨_, swap_respects C d⟩

@[simp] lemma swapU_mk (x : T r) : swapU C d (mkU C d x) = mkU C d (swapT r x) :=
  RingQuot.liftAlgHom_mkAlgHom_apply Kq _ (swap_respects C d) _

lemma swapUA {x : Uq C d} (hx : x ∈ UA C d) : swapU C d x ∈ UA C d := by
  unfold UA at *
  induction hx using Subring.closure_induction with
  | mem x hx =>
    apply Subring.subset_closure
    rcases hx with (((((⟨a, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩))
    · exact .inl (.inl (.inl (.inl ⟨a, ((swapU C d).commutes _).symm⟩)))
    · exact .inl (.inl (.inr ⟨p, by simp [divE, divF]⟩))
    · exact .inl (.inl (.inl (.inr ⟨p, by simp [divE, divF]⟩)))
    · exact .inr ⟨i, by simp⟩
    · exact .inl (.inr ⟨i, by simp⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ h k => rw [map_add]; exact add_mem h k
  | neg x _ h => rw [map_neg]; exact neg_mem h
  | mul x y _ _ h k => rw [map_mul]; exact mul_mem h k

lemma swapType {n : ℕ} {ρ : Uq C d →ₐ[Kq] Matrix (Fin n) (Fin n) Kq} (h : IsType1 ρ) :
    IsType1 (ρ.comp (swapU C d)) := by
  apply top_unique
  unfold IsType1 at h
  rw [← h]
  apply iSup_le
  intro w
  apply le_iSup_of_le (-w)
  intro v hv
  simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero,
    AlgHom.comp_apply, swapU_mk, swK, Pi.neg_apply, zpow_neg] at hv ⊢
  intro i
  have hz : qi d i ≠ 0 := zpow_ne_zero _ (show q ≠ 0 from RatFunc.X_ne_zero)
  have e := congrArg (fun u => (ρ (mkU C d (gKinv i))).mulVec u) (hv i)
  rw [Matrix.mulVec_mulVec, ← map_mul, (ki C d i).2, map_one, Matrix.one_mulVec,
    Matrix.mulVec_smul] at e
  exact (inv_smul_eq_iff₀ (zpow_ne_zero _ hz)).mpr e |>.symm

lemma swapOq {f : Uq C d →ₗ[Kq] Kq} (hf : f ∈ Oq C d) :
    f.comp (swapU C d).toLinearMap ∈ Oq C d := by
  unfold Oq at *
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, ρ, a, b, ht, hi, rfl⟩ := hf
    refine Submodule.subset_span ⟨n, ρ.comp (swapU C d), a, b, swapType ht, ?_, rfl⟩
    intro i
    simpa only [AlgHom.comp_apply, swapU_mk, swE, swF] using And.symm (hi i)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ h k => exact Submodule.add_mem _ h k
  | smul a x _ h => exact Submodule.smul_mem _ a h

abbrev Dual (r : ℕ) := WithConv (T r →ₗ[Kq] Kq)

def sw (f : Dual r) : Dual r :=
  WithConv.toConv (f.ofConv.comp (swapT r).toLinearMap)

lemma sw_sq (f : Dual r) : sw (sw f) = f := by
  apply WithConv.ext
  ext x
  exact congrArg f.ofConv (swapT_sq x)

lemma sw_one : sw (1 : Dual r) = 1 := by
  have h : (counitT r).comp (swapT r) = counitT r := by
    ext x
    cases x <;> simp [swapT, swapGen, counitT, counitGen]
  apply WithConv.ext
  ext x
  exact DFunLike.congr_fun h x

def swTensor (r : ℕ) : T r ⊗[Kq] T r →ₐ[Kq] T r ⊗[Kq] T r :=
  (Algebra.TensorProduct.comm Kq (T r) (T r)).toAlgHom.comp
    (Algebra.TensorProduct.map (swapT r) (swapT r))

lemma sw_comul (x : T r) : comulT r (swapT r x) = swTensor r (comulT r x) := by
  have h : (comulT r).comp (swapT r) = (swTensor r).comp (comulT r) := by
    ext g
    cases g <;> simp [comulT, comulGen, swTensor, swapT, swapGen, gE, gF, gK, gKinv, add_comm]
  exact DFunLike.congr_fun h x

lemma sw_mul (f g : Dual r) : sw (f * g) = sw g * sw f := by
  apply WithConv.ext
  ext x
  change LinearMap.mul' Kq Kq (TensorProduct.map f.ofConv g.ofConv (comulT r (swapT r x))) =
    LinearMap.mul' Kq Kq (TensorProduct.map (sw g).ofConv (sw f).ofConv (comulT r x))
  rw [sw_comul]
  generalize comulT r x = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [swTensor, sw, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

lemma sw_mem {f : Dual r} (hf : f ∈ OA C d) : sw f ∈ OA C d := by
  unfold OA at hf
  induction hf using Subring.closure_induction with
  | mem x h =>
    obtain ⟨g, hg, hi, rfl⟩ := h
    refine Subring.subset_closure ⟨_, swapOq hg, fun u hu => hi _ (swapUA hu), ?_⟩
    apply WithConv.ext
    ext x
    exact congrArg g (swapU_mk x).symm
  | zero => exact (OA C d).zero_mem
  | one => rw [sw_one]; exact one_mem _
  | add x y _ _ h k => exact (OA C d).add_mem h k
  | neg x _ h => exact (OA C d).neg_mem h
  | mul x y _ _ h k => rw [sw_mul]; exact mul_mem k h

def oppositeHom (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) :
    OA C d →+* (OA C d)ᵐᵒᵖ where
  toFun f := MulOpposite.op ⟨sw f.val, sw_mem f.property⟩
  map_one' := congrArg MulOpposite.op (Subtype.ext sw_one)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := congrArg MulOpposite.op (Subtype.ext (sw_mul f.val g.val))

theorem both_sides (h : IsNoetherianRing (OA C d)) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ := by
  refine ⟨h, isNoetherianRing_of_surjective _ _ (oppositeHom C d) ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective y
  exact ⟨⟨sw x.val, sw_mem x.property⟩, congrArg MulOpposite.op (Subtype.ext (sw_sq x.val))⟩


lemma counit_respects (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) :
    ∀ ⦃x y⦄, UqRel C d x y → counitT r x = counitT r y := by
  intro x y h
  cases h <;> simp [counitT, counitGen, gK, gKinv, gF, gE]

def epsU (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) : Uq C d →ₐ[Kq] Kq :=
  RingQuot.liftAlgHom Kq ⟨_, counit_respects C d⟩

@[simp] lemma epsU_mk (x : T r) : epsU C d (mkU C d x) = counitT r x :=
  RingQuot.liftAlgHom_mkAlgHom_apply Kq _ (counit_respects C d) _

lemma eps_integral {x : Uq C d} (hx : x ∈ UA C d) : epsU C d x ∈ Aq := by
  unfold UA at hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (((((⟨a, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨⟨i, n⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩))
    · rw [AlgHom.commutes]; exact a.property
    · cases n <;> simp [divE, counitT, gE, counitGen, qFact]
    · cases n <;> simp [divF, counitT, gF, counitGen, qFact]
    · simp [counitT, gK, counitGen]
    · simp [counitT, gKinv, counitGen]
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ h k => rw [map_add]; exact add_mem h k
  | neg x _ h => rw [map_neg]; exact neg_mem h
  | mul x y _ _ h k => rw [map_mul]; exact mul_mem h k

lemma eps_mem (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) :
    (epsU C d).toLinearMap ∈ Oq C d := by
  let rho : Uq C d →ₐ[Kq] Matrix (Fin 1) (Fin 1) Kq :=
    (Algebra.ofId Kq _).comp (epsU C d)
  refine Submodule.subset_span ⟨1, rho, 0, 0, ?_, ?_, ?_⟩
  · apply top_unique
    apply le_iSup_of_le 0
    unfold weightSpace
    apply le_iInf
    intro i
    simp [rho, gK, counitT, counitGen]
  · intro i
    simp [rho, gE, gF, counitT, counitGen, IsNilpotent.zero]
  · ext x
    change epsU C d x = algebraMap Kq (Matrix (Fin 1) (Fin 1) Kq) (epsU C d x) 0 0
    simp [Algebra.algebraMap_eq_smul_one]

def scalars (r : ℕ) : Aq →+* Dual r := (algebraMap Kq (Dual r)).comp Aq.subtype

lemma scalars_mem (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) (a : Aq) :
    scalars r a ∈ OA C d := by
  refine Subring.subset_closure ⟨_, (Oq C d).smul_mem (a : Kq) (eps_mem C d), ?_, ?_⟩
  · intro u hu
    exact Aq.mul_mem a.property (eps_integral hu)
  · apply WithConv.ext
    ext x
    change (a : Kq) * counitT r x = (a : Kq) * epsU C d (mkU C d x)
    rw [epsU_mk]

theorem base_noetherian : IsNoetherianRing Aq :=
  is_noetherian_subring_closure _ (Set.finite_singleton _ |>.insert _)

lemma range_zero (C : Matrix (Fin 0) (Fin 0) ℤ) (d : Fin 0 → ℤ) :
    OA C d ≤ (scalars 0).range := by
  refine Subring.closure_le.mpr ?_
  rintro _ ⟨g, _, hi, rfl⟩
  refine ⟨⟨g 1, hi 1 (one_mem _)⟩, ?_⟩
  apply WithConv.ext
  ext x
  have hx : ∃ a, algebraMap Kq (T 0) a = x := by
    induction x using FreeAlgebra.induction Kq (Gen 0) with
    | grade0 a => exact ⟨a, rfl⟩
    | grade1 g => cases g <;> exact Fin.elim0 ‹Fin 0›
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  change g 1 * counitT 0 x = g (mkU C d x)
  obtain ⟨a, rfl⟩ := hx
  rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one (A := Uq C d), map_smul]
  exact mul_comm _ _

theorem rank_zero (C : Matrix (Fin 0) (Fin 0) ℤ) (d : Fin 0 → ℤ) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ := by
  apply both_sides
  have := base_noetherian
  have eq : OA C d = (scalars 0).range :=
    le_antisymm (range_zero C d) (by rintro _ ⟨a, rfl⟩; exact scalars_mem C d a)
  rw [eq]
  infer_instance


section Leading

variable {B R : Type} [Ring B] [Ring R]
variable {ι : Type} [Preorder ι]

/-- 用良基顺序消去首项。指标上的偏序表示单项式的整除关系。 -/
structure Straightening (B R ι : Type) [Ring B] [Ring R] [Preorder ι] where
  scalar : B →+* R
  mon : ι → R
  earlier : ι → ι → Prop
  wf : WellFounded earlier
  lower : ι → AddSubgroup R
  stable : ∀ i b x, x ∈ lower i → scalar b * x ∈ lower i
  cover : ∀ x : R, x ≠ 0 → ∃ i b, x - scalar b * mon i ∈ lower i
  decrease : ∀ i x, x ∈ lower i → x ≠ 0 →
    ∃ j, earlier j i ∧ ∃ b, x - scalar b * mon j ∈ lower j
  shift : ∀ i j, i ≤ j → ∀ x b, x - scalar b * mon i ∈ lower i →
    ∃ t : R, t * x - scalar b * mon j ∈ lower j

namespace Straightening

variable (s : Straightening B R ι)

def coefficients (I : Ideal R) (i : ι) : Ideal B where
  carrier := {a | ∃ x ∈ I, x - s.scalar a * s.mon i ∈ s.lower i}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
    refine ⟨x + y, add_mem hx hy, ?_⟩
    rw [map_add, add_mul, add_sub_add_comm]
    exact add_mem ex ey
  smul_mem' := by
    rintro a b ⟨x, hx, ex⟩
    refine ⟨s.scalar a * x, I.mul_mem_left _ hx, ?_⟩
    rw [smul_eq_mul, map_mul, mul_assoc, ← mul_sub]
    exact s.stable i a _ ex

lemma increase {I J : Ideal R} {i j : ι} (h : I ≤ J) (e : i ≤ j) :
    s.coefficients I i ≤ s.coefficients J j := by
  rintro b ⟨x, hx, ex⟩
  obtain ⟨t, ht⟩ := s.shift i j e x b ex
  exact ⟨t * x, J.mul_mem_left t (h hx), ht⟩

lemma reflect {I J : Ideal R} (h : J ≤ I)
    (e : ∀ i, s.coefficients I i ≤ s.coefficients J i) : I ≤ J := by
  have aux : ∀ i, ∀ x ∈ I, (∃ b, x - s.scalar b * s.mon i ∈ s.lower i) → x ∈ J := by
    intro i
    induction i using s.wf.induction with
    | h i ih =>
      rintro x hx ⟨b, hb⟩
      obtain ⟨y, hy, ey⟩ := e i (show b ∈ s.coefficients I i from ⟨x, hx, hb⟩)
      have hx' : x - y ∈ s.lower i := by
        simpa only [sub_sub_sub_cancel_right] using (s.lower i).sub_mem hb ey
      by_cases he : x - y = 0
      · exact sub_eq_zero.mp he ▸ hy
      obtain ⟨j, hj, ej⟩ := s.decrease i (x-y) hx' he
      simpa only [sub_add_cancel] using J.add_mem (ih j hj _ (I.sub_mem hx (h hy)) ej) hy
  intro x hx
  by_cases he : x = 0
  · rw [he]; exact J.zero_mem
  obtain ⟨i, hi⟩ := s.cover x he
  exact aux i x hx hi

theorem noetherian [WellQuasiOrderedLE ι] [IsNoetherianRing B] (s : Straightening B R ι) : IsNoetherianRing R := by
  rw [IsNoetherianRing, isNoetherian_iff', WellFoundedGT, isWellFounded_iff,
    RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  intro f
  have hf : StrictMono (fun n : ℕ => (f n : Ideal R)) := fun _ _ h => f.map_rel_iff.mpr h
  have step : ∀ n : ℕ, ∃ i, s.coefficients (f n) i < s.coefficients (f (n+1)) i := by
    intro n
    have h := hf (Nat.lt_succ_self n)
    by_contra! hn
    apply h.not_ge
    apply s.reflect h.le
    intro i
    exact (eq_of_le_of_not_lt (s.increase h.le (le_refl i)) (hn i)).ge
  choose v hv using step
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq v
  apply not_strictMono_of_wellFoundedGT (fun n => s.coefficients (f (g n)) (v (g n)))
  intro a b hab
  exact (hv (g a)).trans_le (s.increase (hf.monotone (g.strictMono hab)) (hg a b hab.le))

end Straightening
end Leading


namespace Words

variable {σ B R : Type} [DecidableEq σ] [CommRing B] [Ring R] [Algebra B R]
variable (g : σ → R) (m : MonomialOrder σ)

def val (l : List σ) : R := (l.map g).prod

omit [DecidableEq σ] in
theorem append (l k : List σ) : val g (l ++ k) = val g l * val g k := by
  simp [val]

def deg (l : List σ) : σ →₀ ℕ := (l : Multiset σ).toFinsupp

lemma deg_append (l k : List σ) : deg (l ++ k) = deg l + deg k :=
  by unfold deg; rw [← Multiset.coe_add, map_add]

lemma deg_perm {l k : List σ} : deg l = deg k ↔ List.Perm l k :=
  Multiset.toFinsupp.injective.eq_iff.trans Multiset.coe_eq_coe

def rep (i : σ →₀ ℕ) := i.toMultiset.toList

@[simp] lemma deg_rep (i : σ →₀ ℕ) : deg (rep i) = i := by
  unfold deg rep
  rw [Multiset.coe_toList]
  exact Multiset.toFinsupp.apply_symm_apply i

variable (B) in
def below (i : σ →₀ ℕ) : Submodule B R :=
  Submodule.span B {x | ∃ l, m.toSyn (deg l) < m.toSyn i ∧ x = val g l}

lemma left {i : σ →₀ ℕ} {x : R} (l : List σ) (hx : x ∈ below B g m i) :
    val g l * x ∈ below B g m (deg l + i) := by
  unfold below at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, hk, rfl⟩ := h
    exact Submodule.subset_span ⟨l ++ k, by rw [deg_append, map_add, map_add]; gcongr, (append g l k).symm⟩
  | zero => simp
  | add x y _ _ h k => rw [mul_add]; exact add_mem h k
  | smul a x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

lemma right {i : σ →₀ ℕ} {x : R} (l : List σ) (hx : x ∈ below B g m i) :
    x * val g l ∈ below B g m (i + deg l) := by
  unfold below at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, hk, rfl⟩ := h
    exact Submodule.subset_span ⟨k ++ l, by rw [deg_append, map_add, map_add]; gcongr, (append g k l).symm⟩
  | zero => simp
  | add x y _ _ h k => rw [add_mul]; exact add_mem h k
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

variable (B) in
def Triangular : Prop :=
  ∀ a b : σ, ∃ u : Bˣ,
    val g [a,b] - (u : B) • val g [b,a] ∈ below B g m (deg [a,b])

lemma perm (h : Triangular B g m) {l k : List σ} (e : List.Perm l k) :
    ∃ u : Bˣ, val g l - (u : B) • val g k ∈ below B g m (deg l) := by
  induction e with
  | nil => exact ⟨1, by simp⟩
  | cons a p ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u, ?_⟩
    have t := left g m [a] hu
    rw [mul_sub, mul_smul_comm, ← append, ← append, ← deg_append] at t
    exact t
  | swap a b l =>
    obtain ⟨u, hu⟩ := h b a
    refine ⟨u, ?_⟩
    have t := right g m l hu
    rw [sub_mul, smul_mul_assoc, ← append, ← append, ← deg_append] at t
    exact t
  | trans p _ ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    rw [← deg_perm.mpr p] at hv
    refine ⟨u * v, ?_⟩
    have t := add_mem hu (Submodule.smul_mem _ (u : B) hv)
    rwa [smul_sub, smul_smul, sub_add_sub_cancel, ← Units.val_mul] at t


lemma lower_mono {i j : σ →₀ ℕ} (e : m.toSyn i ≤ m.toSyn j) :
    below B g m i ≤ below B g m j := by
  apply Submodule.span_mono
  rintro x ⟨l, hl, rfl⟩
  exact ⟨l, hl.trans_le e, rfl⟩

lemma raise {i j : σ →₀ ℕ} {x : R} {a : B}
    (h : x - a • val g (rep i) ∈ below B g m i) (e : m.toSyn i ≤ m.toSyn j) :
    ∃ b : B, x - b • val g (rep j) ∈ below B g m j := by
  rcases e.eq_or_lt with he | he
  · obtain rfl := m.toSyn.injective he
    exact ⟨a, h⟩
  have hm : val g (rep i) ∈ below B g m j :=
    Submodule.subset_span ⟨rep i, by rwa [deg_rep], rfl⟩
  refine ⟨0, ?_⟩
  simpa using add_mem (lower_mono g m he.le h) ((below B g m j).smul_mem a hm)

lemma reduce (h : Triangular B g m) (P : (σ →₀ ℕ) → Prop)
    {x : R} (hx : x ∈ Submodule.span B {x | ∃ l, P (deg l) ∧ x = val g l}) :
    x = 0 ∨ ∃ i, P i ∧ ∃ b : B, x - b • val g (rep i) ∈ below B g m i := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨u, hu⟩ := perm g m h (deg_perm.mp (deg_rep (deg l)).symm)
    exact .inr ⟨_, hl, u, hu⟩
  | zero => exact .inl rfl
  | add x y _ _ p q =>
    rcases p with rfl | ⟨i, hi, a, ha⟩
    · simpa only [zero_add] using q
    rcases q with rfl | ⟨j, hj, b, hb⟩
    · rw [add_zero]; exact .inr ⟨_, hi, a, ha⟩
    right
    rcases le_total (m.toSyn i) (m.toSyn j) with e | e
    · obtain ⟨c, hc⟩ := raise g m ha e
      exact ⟨j, hj, c + b, by rw [add_smul, add_sub_add_comm]; exact add_mem hc hb⟩
    · obtain ⟨c, hc⟩ := raise g m hb e
      exact ⟨i, hi, a + c, by rw [add_smul, add_sub_add_comm]; exact add_mem ha hc⟩
  | smul a x _ p =>
    rcases p with rfl | ⟨i, hi, b, hb⟩
    · exact .inl (smul_zero _)
    exact .inr ⟨i, hi, a * b, by rw [← smul_smul, ← smul_sub]; exact Submodule.smul_mem _ a hb⟩

lemma shift (h : Triangular B g m) (i j : σ →₀ ℕ) (e : i ≤ j)
    (x : R) (a : B) (hx : x - a • val g (rep i) ∈ below B g m i) :
    ∃ t : R, t * x - a • val g (rep j) ∈ below B g m j := by
  let l := rep (j-i)
  have hd : deg l + i = j := by simp only [l, deg_rep, tsub_add_cancel_of_le e]
  have he : deg (l ++ rep i) = j := by rw [deg_append, deg_rep i, hd]
  obtain ⟨u, hu⟩ := perm g m h (deg_perm.mp (he.trans (deg_rep j).symm))
  rw [he] at hu
  have hy := left g m l hx
  rw [hd, mul_sub, mul_smul_comm, ← append] at hy
  have hz := add_mem hy ((below B g m j).smul_mem a hu)
  rw [smul_sub, sub_add_sub_cancel] at hz
  refine ⟨(↑u⁻¹ : B) • val g l, ?_⟩
  have ht := (below B g m j).smul_mem (↑u⁻¹ : B) hz
  rwa [smul_sub, smul_comm (↑u⁻¹ : B) a, smul_smul (↑u⁻¹ : B) (u : B), Units.inv_mul, one_smul, ← smul_mul_assoc] at ht

omit [DecidableEq σ] in
lemma generated (gen : Algebra.adjoin B (Set.range g) = ⊤) (x : R) :
    x ∈ Submodule.span B {x | ∃ l, True ∧ x = val g l} := by
  have hx : x ∈ (Algebra.adjoin B (Set.range g)).toSubmodule := by rw [gen]; exact Submodule.mem_top
  rw [Algebra.adjoin_eq_span] at hx
  refine Submodule.span_mono ?_ hx
  intro y hy
  change y ∈ Submonoid.closure (Set.range g) at hy
  change ∃ l, True ∧ y = val g l
  induction hy using Submonoid.closure_induction with
  | mem y h =>
    obtain ⟨a, rfl⟩ := h
    exact ⟨[a], trivial, by simp [val]⟩
  | one => exact ⟨[], trivial, rfl⟩
  | mul y z _ _ p q =>
    obtain ⟨l, _, rfl⟩ := p
    obtain ⟨k, _, rfl⟩ := q
    exact ⟨l ++ k, trivial, (append g l k).symm⟩

def system (h : Triangular B g m) (gen : Algebra.adjoin B (Set.range g) = ⊤) :
    Straightening B R (σ →₀ ℕ) where
  scalar := algebraMap B R
  mon i := val g (rep i)
  earlier i j := m.toSyn i < m.toSyn j
  wf := InvImage.wf m.toSyn wellFounded_lt
  lower i := (below B g m i).toAddSubgroup
  stable i a x hx := by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hx
  cover x hx := by
    obtain ⟨i, _, b, hb⟩ := (reduce g m h (fun _ => True) (generated g gen x)).resolve_left hx
    exact ⟨i, b, by rw [← Algebra.smul_def]; exact hb⟩
  decrease i x hx he := by
    obtain ⟨j, hj, b, hb⟩ := (reduce g m h (fun t => m.toSyn t < m.toSyn i) hx).resolve_left he
    exact ⟨j, hj, b, by rw [← Algebra.smul_def]; exact hb⟩
  shift i j e x a hx := by
    rw [← Algebra.smul_def] at hx
    obtain ⟨t, ht⟩ := shift g m h i j e x a hx
    exact ⟨t, by rw [← Algebra.smul_def]; exact ht⟩

theorem noetherian [Finite σ] [IsNoetherianRing B] (h : Triangular B g m)
    (gen : Algebra.adjoin B (Set.range g) = ⊤) : IsNoetherianRing R :=
  (system g m h gen).noetherian

end Words


local instance coordAlgebra (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) : Algebra Aq (OA C d) :=
  ((scalars r).codRestrict (OA C d) (scalars_mem C d)).toAlgebra'
    (fun a f => Subtype.ext (Algebra.commutes (a : Kq) (f : Dual r)))

def HasGenerators (C : Matrix (Fin r) (Fin r) ℤ) (d : Fin r → ℤ) : Prop :=
  ∃ (n : ℕ) (g : Fin n → OA C d) (m : MonomialOrder.{0,0} (Fin n)),
    Words.Triangular Aq g m ∧ Algebra.adjoin Aq (Set.range g) = ⊤

theorem sufficient
    (h : ∀ (n : ℕ) (C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (d : Fin (n+1) → ℤ),
      IsFiniteTypeCartan C d → IsMinimalSymmetrizer C d → HasGenerators C d) :
    type_of% @OMA.S_mo_306745.main := by
  intro r C d hc hd
  cases r with
  | zero => exact rank_zero C d
  | succ n =>
    have := base_noetherian
    obtain ⟨k, g, m, triangular, gen⟩ := h n C d hc hd
    exact both_sides (Words.noetherian g m triangular gen)

end IntegralCoordinates


namespace IntegralCoordinates.Cuts

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

/-- 对权分解的截断。lo n 保留权小于 n 的所有分量。 -/
structure Grading (R M : Type) [Ring R] [AddCommGroup M] [Module R M] where
  lo : ℤ → M →+ M
  cut : ∀ i j x, lo i (lo j x) = lo (min i j) x
  bounded : ∀ x, ∃ c : ℕ, lo (-c) x = 0 ∧ lo c x = x
  shift : ∀ P : R → Prop, (∀ a b, P a → P b → P (a+b)) →
    (∀ a : R, ∀ e : ℤ, (∀ k x, lo k (a • x) = a • lo (k-e) x) → P a) → ∀ a, P a

namespace Grading

variable (D : Grading R M)

def part (i : ℤ) := D.lo (i+1) - D.lo i

lemma part_apply (i : ℤ) (x : M) : D.part i x = D.lo (i+1) x - D.lo i x := rfl

lemma zero_of_le {x : M} {i j : ℤ} (h : D.lo j x = 0) (e : i ≤ j) : D.lo i x = 0 := by
  rw [← min_eq_left e, ← D.cut, h, map_zero]

lemma eq_of_le {x : M} {i j : ℤ} (h : D.lo i x = x) (e : i ≤ j) : D.lo j x = x := by
  calc D.lo j x = D.lo j (D.lo i x) := congrArg _ h.symm
       _ = x := by rw [D.cut, min_eq_right e, h]

lemma cut_part (i j : ℤ) (x : M) :
    D.lo j (D.part i x) = if i < j then D.part i x else 0 := by
  rw [part_apply, map_sub, D.cut, D.cut]
  split
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
  · rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

lemma part_part (i j : ℤ) (x : M) :
    D.part j (D.part i x) = if i = j then D.part i x else 0 := by
  rw [part_apply, cut_part, cut_part]
  split_ifs <;> first | omega | abel

lemma block (n : ℤ) (c : ℕ) (x : M) :
    ∑ i : Fin c, D.part (n + i.val) x = D.lo (n+c) x - D.lo n x := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_succ, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, part_apply]
    abel

variable (S N : Submodule R M)

def BoundedCut (c : ℕ) (x : M) : Prop :=
  ∀ i : ℤ, ∃ y ∈ N, D.lo i x - y ∈ S ∧ D.lo i y = y ∧ D.lo (i-c) y = 0

lemma cut_add {c : ℕ} {x y : M} (p : D.BoundedCut S N c x) (q : D.BoundedCut S N c y) :
    D.BoundedCut S N c (x+y) := by
  intro i
  obtain ⟨u, hu, eu, pu, qu⟩ := p i
  obtain ⟨v, hv, ev, pv, qv⟩ := q i
  exact ⟨u+v, add_mem hu hv, by rw [map_add, add_sub_add_comm]; exact add_mem eu ev,
    by rw [map_add, pu, pv], by rw [map_add, qu, qv, add_zero]⟩

lemma cut_smul {c : ℕ} {x : M} (p : D.BoundedCut S N c x) (a : R) :
    D.BoundedCut S N c (a • x) := by
  refine D.shift (fun r => D.BoundedCut S N c (r • x)) ?_ ?_ a
  · intro a b u v; rw [add_smul]; exact D.cut_add S N u v
  · intro a e ha i
    obtain ⟨u, hu, eu, pu, qu⟩ := p (i-e)
    refine ⟨a • u, N.smul_mem a hu, ?_, ?_, ?_⟩
    · rw [ha, ← smul_sub]; exact S.smul_mem a eu
    · rw [ha, pu]
    · rw [ha, show i - (c : ℤ) - e = i - e - c by omega, qu, smul_zero]

lemma uniform [IsNoetherian R N] (hn : ∀ i, ∀ x ∈ N, D.lo i x ∈ N) :
    ∃ c : ℕ, ∀ x ∈ N ⊓ S, D.BoundedCut S N c x := by
  have hfg : (N ⊓ S).FG := Submodule.FG.of_le_of_isNoetherian inf_le_left
  obtain ⟨t, ht⟩ := hfg
  choose b hb using D.bounded
  let c := ∑ x ∈ t, b x
  refine ⟨2*c, ?_⟩
  intro x hx
  rw [← ht] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hm : x ∈ N ⊓ S := ht ▸ (Submodule.subset_span hx : x ∈ Submodule.span R (↑t : Set M))
    have he : b x ≤ c := Finset.single_le_sum (f := b) (fun i _ => Nat.zero_le (b i)) hx
    intro i
    by_cases h : (b x : ℤ) ≤ i
    · exact ⟨0, N.zero_mem, by rw [D.eq_of_le (hb x).2 h, sub_zero]; exact hm.2,
        map_zero _, map_zero _⟩
    refine ⟨D.lo i x, hn _ _ hm.1, by simp, by rw [D.cut, min_self], ?_⟩
    rw [D.cut]
    exact D.zero_of_le (hb x).1 (by omega)
  | zero => exact fun i => ⟨0, N.zero_mem, by simp, map_zero _, map_zero _⟩
  | add _ _ _ _ h k => exact D.cut_add S N h k
  | smul a _ _ h => exact D.cut_smul S N h a


def Matches (c : ℕ) (x : M) (v : Fin (c+1) → N) : Prop :=
  ∀ k : ℤ, D.part k x - ∑ j : Fin (c+1), D.part (k-c+j.val) (v j) ∈ S

lemma matches_add {c : ℕ} {x y : M} {u v : Fin (c+1) → N}
    (p : D.Matches S N c x u) (q : D.Matches S N c y v) :
    D.Matches S N c (x+y) (u+v) := by
  intro k
  simp only [map_add, Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib, add_sub_add_comm]
  exact S.add_mem (p k) (q k)

lemma matches_smul {c : ℕ} {x : M} {u : Fin (c+1) → N}
    (p : D.Matches S N c x u) (a : R) : D.Matches S N c (a • x) (a • u) := by
  refine D.shift (fun r => D.Matches S N c (r • x) (r • u)) ?_ ?_ a
  · intro a b h k
    rw [add_smul, add_smul]
    exact D.matches_add S N h k
  · intro a e he k
    have hp (n : ℤ) (y : M) : D.part n (a • y) = a • D.part (n-e) y := by
      rw [part_apply, he, he, part_apply, smul_sub, show n+1-e=n-e+1 by omega]
    have he' (i : Fin (c+1)) : k-c+i.val-e=k-e-c+i.val := by omega
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, hp, he', ← Finset.smul_sum, ← smul_sub]
    exact S.smul_mem _ (p (k-e))

def TwoLifts : Prop :=
  ∀ i x, ∃ y ∈ N, ∃ z ∈ N,
    D.part i x - y ∈ S ∧ D.part i x - z ∈ S ∧ D.lo (i+1) y = y ∧ D.lo i z = 0

lemma one_component (hn : ∀ i, ∀ x ∈ N, D.lo i x ∈ N)
    (hl : D.TwoLifts S N) {c : ℕ} (hc : ∀ x ∈ N ⊓ S, D.BoundedCut S N c x) (i : ℤ) (x : M) :
    ∃ u : Fin (c+1) → N, D.Matches S N c (D.part i x) u := by
  obtain ⟨y, hy, z, hz, ey, ez, py, pz⟩ := hl i x
  have h : y - z ∈ N ⊓ S := ⟨N.sub_mem hy hz, by simpa using S.sub_mem ez ey⟩
  obtain ⟨w, hw, ew, pw, qw⟩ := hc _ h i
  rw [map_sub, pz, sub_zero] at ew
  let t := w + D.part i y
  have pn (k : ℤ) (m : M) (hm : m ∈ N) : D.part k m ∈ N :=
    N.sub_mem (hn _ _ hm) (hn _ _ hm)
  have ht : t ∈ N := N.add_mem hw (pn i y hy)
  have et : D.part i x - t ∈ S := by
    unfold t
    rw [D.part_apply i y, py, show D.part i x - (w + (y - D.lo i y)) =
      D.part i x - y + (D.lo i y - w) by abel]
    exact S.add_mem ey ew
  have pt : D.lo (i+1) t = t := by
    unfold t
    rw [map_add, D.eq_of_le pw (by omega : i ≤ i+1), cut_part, if_pos (by omega)]
  have qt : D.lo (i-c) t = 0 := by
    unfold t
    rw [map_add, qw, cut_part, if_neg (by omega), add_zero]
  refine ⟨fun j => ⟨D.part (i-c+j.val) t, pn _ t ht⟩, ?_⟩
  intro k
  by_cases e : i = k
  · subst k
    simp only [part_part, if_true]
    rw [block, show i - (c : ℤ) + ↑(c+1 : ℕ) = i+1 by omega, pt, qt, sub_zero]
    exact et
  · have ne (j : Fin (c+1)) : i-c+j.val ≠ k-c+j.val := by omega
    simp only [part_part, if_neg e, if_neg (ne _), Finset.sum_const_zero, sub_zero, S.zero_mem]

lemma all_components [IsNoetherian R N] (hn : ∀ i, ∀ x ∈ N, D.lo i x ∈ N)
    (hl : D.TwoLifts S N) :
    ∃ c : ℕ, ∀ x, ∃ u : Fin (c+1) → N, D.Matches S N c x u := by
  obtain ⟨c, hc⟩ := D.uniform S N hn
  refine ⟨c, fun x => ?_⟩
  have h : ∀ (k : ℤ) (n : ℕ), ∃ u, D.Matches S N c (D.lo (k+n) x - D.lo k x) u := by
    intro k n
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      intro i
      simp
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := D.one_component S N hn hl hc (k+n) x
      rw [Nat.cast_succ, ← add_assoc, ← sub_add_sub_cancel _ (D.lo (k+n) x)]
      exact ⟨v+u, D.matches_add S N hv hu⟩
  obtain ⟨a, p, q⟩ := D.bounded x
  simpa only [show -(a : ℤ) + ((a+a : ℕ) : ℤ) = a by omega, p, q, sub_zero] using h (-a) (a+a)


variable (K : Submodule R M)

def image (c : ℕ) (L : Submodule R (M ⧸ K)) : Submodule R (Fin (c+1) → N) where
  carrier := {v | ∃ x, K.mkQ x ∈ L ∧ D.Matches S N c x v}
  zero_mem' := ⟨0, by simp, by intro i; simp⟩
  add_mem' := by
    rintro u v ⟨x, hx, p⟩ ⟨y, hy, q⟩
    exact ⟨x+y, by rw [map_add]; exact add_mem hx hy, D.matches_add S N p q⟩
  smul_mem' := by
    rintro a v ⟨x, hx, p⟩
    exact ⟨a • x, by rw [map_smul]; exact L.smul_mem a hx, D.matches_smul S N p a⟩

theorem descend [IsNoetherian R N] (hn : ∀ i, ∀ x ∈ N, D.lo i x ∈ N)
    (hl : D.TwoLifts S N) (hk : ∀ x, (∀ i, D.part i x ∈ S) → x ∈ K) :
    IsNoetherian R (M ⧸ K) := by
  obtain ⟨c, hc⟩ := D.all_components S N hn hl
  have refl (L P : Submodule R (M ⧸ K)) (e : D.image S N K c L ≤ D.image S N K c P) :
      L ≤ P := by
    intro x hx
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    obtain ⟨v, hv⟩ := hc y
    obtain ⟨z, hz, hv'⟩ := e (show v ∈ D.image S N K c L from ⟨y, hx, hv⟩)
    have he : K.mkQ y = K.mkQ z := by
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      apply hk
      intro i
      simpa only [map_sub, sub_sub_sub_cancel_right] using S.sub_mem (hv i) (hv' i)
    rwa [he]
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  let g : ℕ →o Submodule R (Fin (c+1) → N) :=
    ⟨fun n => D.image S N K c (f n), by
      rintro i j hij v ⟨x, hx, p⟩
      exact ⟨x, f.monotone hij hx, p⟩⟩
  obtain ⟨n, hn'⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  exact ⟨n, fun m e => le_antisymm (f.monotone e) (refl _ _ (hn' m e).ge)⟩

end Grading
end IntegralCoordinates.Cuts





namespace IntegralCoordinates

section Filtration
variable {A R M Γ : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]

/-- 非零元素在某一层有非零的像。每个齐次乘积都可由原环中的左乘实现。 -/
structure Symbols (A R M Γ : Type) [Ring A] [Ring R] [AddCommGroup M] [Module A M] where
  earlier : Γ → Γ → Prop
  wf : WellFounded earlier
  atLevel : Γ → R → M → Prop
  zero : ∀ i, atLevel i 0 0
  add : ∀ i x y u v, atLevel i x u → atLevel i y v → atLevel i (x+y) (u+v)
  sub : ∀ i x y u, atLevel i x u → atLevel i y u → atLevel i (x-y) 0
  exhaustive : ∀ x, x ≠ 0 → ∃ i u, atLevel i x u ∧ u ≠ 0
  lower : ∀ i x, atLevel i x 0 → x ≠ 0 → ∃ j, earlier j i ∧ ∃ v, atLevel j x v ∧ v ≠ 0
  project : Γ → M →+ M
  pure : ∀ i x u, atLevel i x u → project i u = u
  multiply : ∀ j x u, atLevel j x u → ∀ i (a : A), ∃ t, atLevel i (t*x) (project i (a • u))

namespace Symbols

variable (F : Symbols A R M Γ)

def initial (I : Ideal R) : Submodule A M :=
  Submodule.span A {u | ∃ j x, x ∈ I ∧ F.atLevel j x u}

lemma lift (I : Ideal R) (i : Γ) {u : M} (hu : u ∈ F.initial I) (a : A) :
    ∃ x ∈ I, F.atLevel i x (F.project i (a • u)) := by
  unfold initial at hu
  induction hu using Submodule.span_induction generalizing a with
  | mem u h =>
    obtain ⟨j, x, hx, hxu⟩ := h
    obtain ⟨t, ht⟩ := F.multiply j x u hxu i a
    exact ⟨t*x, I.mul_mem_left _ hx, ht⟩
  | zero => exact ⟨0, I.zero_mem, by rw [smul_zero, map_zero]; exact F.zero i⟩
  | add u v _ _ h k =>
    obtain ⟨x, hx, px⟩ := h a
    obtain ⟨y, hy, py⟩ := k a
    exact ⟨x+y, I.add_mem hx hy, by rw [smul_add, map_add]; exact F.add _ _ _ _ _ px py⟩
  | smul b u _ h => rw [← mul_smul]; exact h (a*b)

lemma compare {I J : Ideal R} (h : J ≤ I) (e : F.initial I ≤ F.initial J) : I ≤ J := by
  have aux (i : Γ) : ∀ x ∈ I, ∀ u, F.atLevel i x u → x ∈ J := by
    induction i using F.wf.induction with
    | h i ih =>
      intro x hx u hu
      have hmem : u ∈ F.initial I := Submodule.subset_span ⟨i,x,hx,hu⟩
      obtain ⟨y, hy, hv⟩ := F.lift J i (e hmem) 1
      rw [one_smul, F.pure i x u hu] at hv
      by_cases he : x-y=0
      · exact sub_eq_zero.mp he ▸ hy
      obtain ⟨j, hj, v, p, _⟩ := F.lower i _ (F.sub i x y u hu hv) he
      simpa only [sub_add_cancel] using J.add_mem (ih j hj _ (I.sub_mem hx (h hy)) v p) hy
  intro x hx
  by_cases he : x = 0
  · rw [he]; exact J.zero_mem
  obtain ⟨i, u, hu, _⟩ := F.exhaustive x he
  exact aux i x hx u hu

theorem noetherian [IsNoetherian A M] (F : Symbols A R M Γ) : IsNoetherianRing R := by
  apply monotone_stabilizes_iff_noetherian.mp
  intro f
  let g : ℕ →o Submodule A M :=
    ⟨fun n => F.initial (f n), by
      intro i j h
      apply Submodule.span_mono
      rintro u ⟨k, x, hx, hu⟩
      exact ⟨k, x, f.monotone h hx, hu⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance g
  exact ⟨n, fun m e => le_antisymm (f.monotone e) (F.compare (f.monotone e) (hn m e).ge)⟩

end Symbols
end Filtration

namespace Cuts
variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]

structure Step (K L : Submodule A M) where
  D : Grading A M
  S : Submodule A M
  T : M ≃+ M
  U : M ≃+ M
  graded : ∀ i, ∀ x ∈ K, D.lo i x ∈ K
  common : ∀ x, (T x ∈ K ↔ x ∈ S) ∧ (U x ∈ K ↔ x ∈ S)
  down : ∀ i x, D.lo i x = x ↔ D.lo i (T x) = T x
  up : ∀ i x, D.lo i x = 0 ↔ D.lo (1-i) (U x) = U x
  kernel : ∀ x, (∀ i, D.part i x ∈ S) → x ∈ L
  finite : ∀ t : Finset M, ∃ B N : Submodule A M, N.FG ∧ (↑t : Set M) ⊆ B ∧
    (∀ i, ∀ x ∈ B, D.lo i x ∈ B) ∧ (∀ i, ∀ x ∈ N, D.lo i x ∈ N) ∧
    (∀ x ∈ B, T.symm x ∈ N) ∧ (∀ x ∈ B, U.symm x ∈ N)

theorem advance [IsNoetherianRing A] {K L : Submodule A M} (s : Step K L)
    [IsNoetherian A (M ⧸ K)] : IsNoetherian A (M ⧸ L) := by
  classical
  obtain ⟨t, ht⟩ := (isNoetherian_def.mp (inferInstance : IsNoetherian A (M ⧸ K))) ⊤
  choose f hf using K.mkQ_surjective
  obtain ⟨B, N, fg, hN, hb, hn, ht', hu'⟩ := s.finite (t.image f)
  have eq : B.map K.mkQ = ⊤ := by
    apply top_unique
    rw [← ht]
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨f x, hN (Finset.mem_image_of_mem f hx), hf x⟩
  have lift (i : ℤ) (x : M) (e : s.D.lo i x = x) :
      ∃ y ∈ B, x-y ∈ K ∧ s.D.lo i y = y := by
    obtain ⟨z, hz, ez⟩ := (show K.mkQ x ∈ B.map K.mkQ by rw [eq]; exact Submodule.mem_top)
    have ep : x-z ∈ K := by
      simpa only [Submodule.ker_mkQ] using (show x-z ∈ LinearMap.ker K.mkQ by
        rw [LinearMap.mem_ker, map_sub, ez, sub_self])
    have v := s.graded i _ ep
    rw [map_sub, e] at v
    exact ⟨_, hb i z hz, v, by rw [s.D.cut, min_self]⟩
  have := isNoetherian_of_fg_of_noetherian N fg
  refine s.D.descend s.S N L hn ?_ s.kernel
  intro i x
  obtain ⟨y, hy, ey, py⟩ := lift (i+1) _ ((s.down (i+1) (s.D.part i x)).mp
    (by rw [s.D.cut_part, if_pos (by omega)]))
  obtain ⟨z, hz, ez, pz⟩ := lift (1-i) _ ((s.up i (s.D.part i x)).mp
    (by rw [s.D.cut_part, if_neg (by omega)]))
  refine ⟨_, ht' y hy, _, hu' z hz, (s.common _).1.mp ?_, (s.common _).2.mp ?_,
    (s.down _ _).mpr ?_, (s.up _ _).mpr ?_⟩
  · rwa [map_sub, AddEquiv.apply_symm_apply]
  · rwa [map_sub, AddEquiv.apply_symm_apply]
  · rwa [AddEquiv.apply_symm_apply]
  · rwa [AddEquiv.apply_symm_apply]

end Cuts
end IntegralCoordinates


namespace IntegralCoordinates

theorem filtered {A M Γ : Type} [Ring A] [AddCommGroup M] [Module A M] [Algebra Aq A]
    {n : ℕ} (g : Fin n → A) (m : MonomialOrder.{0,0} (Fin n))
    (hg : Words.Triangular Aq g m) (hgen : Algebra.adjoin Aq (Set.range g) = ⊤)
    (F : Symbols A (OA C d) M Γ) (K : Submodule A M) (hK : Module.Finite A (M ⧸ K))
    (h : Relation.ReflTransGen (fun P Q => Nonempty (Cuts.Step (A := A) (M := M) P Q)) K ⊥) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ := by
  have := base_noetherian
  have := Words.noetherian g m hg hgen
  have go (L : Submodule A M)
      (p : Relation.ReflTransGen (fun P Q => Nonempty (Cuts.Step (A := A) (M := M) P Q)) K L) :
      IsNoetherian A (M ⧸ L) := by
    induction p with
    | refl => infer_instance
    | tail _ step ih => exact Cuts.advance step.some
  have := (isNoetherian_iff_submodule_quotient (⊥ : Submodule A M)).mpr
    ⟨inferInstance, go _ h⟩
  exact both_sides F.noetherian

end IntegralCoordinates

namespace IntegralCoordinates

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Fin r → ℤ}

namespace Spectrum
open scoped Coalgebra
abbrev Wt (r : ℕ) := Fin r → ℤ
abbrev Tor (r : ℕ) := FreeMonoid (Fin r)

lemma q_nonzero : q ≠ 0 := RatFunc.X_ne_zero

lemma distinct : Function.Injective (fun i : ℤ => q ^ i) := by
  classical
  intro i j e
  have h := congrArg (RatFunc.inftyValuation ℚ) e
  change RatFunc.inftyValuation ℚ (RatFunc.X ^ i) =
    RatFunc.inftyValuation ℚ (RatFunc.X ^ j) at h
  simpa only [RatFunc.inftyValuation.X_zpow, WithZero.exp_inj] using h

def tor (r : ℕ) : Tor r →* T r := FreeMonoid.lift gK

def charHom (d : Wt r) (w : Wt r) : Tor r →* Kq :=
  FreeMonoid.lift (fun i => qi d i ^ w i)

def charFn (d : Wt r) (w : Wt r) : Tor r → Kq := charHom d w

lemma independent (hd : ∀ i, 0 < d i) : LinearIndependent Kq (charFn d) := by
  refine (linearIndependent_monoidHom (Tor r) Kq).comp (charHom d) ?_
  intro v w h
  funext i
  have e := DFunLike.congr_fun h (FreeMonoid.of i)
  change (q ^ d i) ^ v i = (q ^ d i) ^ w i at e
  rw [← zpow_mul, ← zpow_mul] at e
  exact mul_left_cancel₀ (ne_of_gt (hd i)) (distinct e)

lemma char_add (d u v : Wt r) : charFn d (u+v) = charFn d u * charFn d v := by
  have e : charHom d (u+v) = charHom d u * charHom d v := by
    apply FreeMonoid.hom_eq
    intro i
    change (qi d i) ^ (u i + v i) = (qi d i) ^ u i * (qi d i) ^ v i
    exact zpow_add₀ (zpow_ne_zero _ q_nonzero) _ _
  exact congrArg DFunLike.coe e

lemma char_zero (d : Wt r) : charFn d 0 = 1 := by
  have e : charHom d 0 = 1 := by
    apply FreeMonoid.hom_eq
    intro i
    exact zpow_zero _
  exact congrArg DFunLike.coe e

lemma tor_grouplike (z : Tor r) :
    comulT r (tor r z) = tor r z ⊗ₜ[Kq] tor r z ∧ counitT r (tor r z) = 1 := by
  induction z using FreeMonoid.inductionOn with
  | one => simp [Algebra.TensorProduct.one_def]
  | of i => simp [tor, comulT, counitT, gK, comulGen, counitGen]
  | mul a b h k => simp only [map_mul, h.1, h.2, k.1, k.2,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]; simp

def series (f : Dual r) (x y : T r) (z : Tor r) : Kq :=
  f.ofConv (x * tor r z * y)

def band (d : Wt r) (s : Set (Wt r)) : Submodule Kq (Tor r → Kq) :=
  Submodule.span Kq (charFn d '' s)

def Regular (d : Wt r) (f : Dual r) : Prop :=
  ∃ s : Set (Wt r), s.Finite ∧ ∀ x y, series f x y ∈ band d s

variable {f g : Dual r}

lemma add_reg (h : Regular d f) (k : Regular d g) : Regular d (f+g) := by
  obtain ⟨s, hs, p⟩ := h
  obtain ⟨t, ht, q'⟩ := k
  refine ⟨s ∪ t, hs.union ht, fun x y => ?_⟩
  change series f x y + series g x y ∈ _
  exact Submodule.add_mem _ (Submodule.span_mono (Set.image_mono Set.subset_union_left) (p x y))
    (Submodule.span_mono (Set.image_mono Set.subset_union_right) (q' x y))

lemma smul_reg (a : Kq) (h : Regular d f) : Regular d (a • f) := by
  obtain ⟨s, hs, p⟩ := h
  exact ⟨s, hs, fun x y => (band d s).smul_mem a (p x y)⟩

lemma one_reg (d : Wt r) : Regular d 1 := by
  refine ⟨{0}, Set.finite_singleton _, fun x y => ?_⟩
  have h : series 1 x y = (counitT r x * counitT r y) • charFn d 0 := by
    rw [char_zero]
    funext z
    change counitT r (x * tor r z * y) = (counitT r x * counitT r y) * 1
    rw [map_mul, map_mul, (tor_grouplike z).2, mul_one, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl, rfl⟩)

lemma band_mul {s t : Set (Wt r)} {p q' : Tor r → Kq} (hp : p ∈ band d s) (hq : q' ∈ band d t) :
    p * q' ∈ band d (Set.image2 (· + ·) s t) := by
  unfold band at hp hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, hu, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, hv, rfl⟩ := hz
      exact Submodule.subset_span ⟨u+v, ⟨u, hu, v, hv, rfl⟩, char_add _ _ _⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h k => rw [mul_add]; exact add_mem h k
    | smul a _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | smul a _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h

def midRepr {ι κ : Type} {x y : T r} (p : Coalgebra.Repr Kq x ι) (q' : Coalgebra.Repr Kq y κ)
    (z : Tor r) : Coalgebra.Repr Kq (x * tor r z * y) (ι × κ) where
  index := p.index ×ˢ q'.index
  left a := p.left a.1 * tor r z * q'.left a.2
  right a := p.right a.1 * tor r z * q'.right a.2
  eq := by
    have h : comulT r x = _ := p.eq.symm
    have k : comulT r y = _ := q'.eq.symm
    refine Eq.trans ?_ (show comulT r (x * tor r z * y) = _ from rfl)
    rw [map_mul, map_mul, h, k, (tor_grouplike z).1, Finset.sum_product]
    simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_comm]

lemma series_mul (f g : Dual r) {ι κ : Type} {x y : T r}
    (p : Coalgebra.Repr Kq x ι) (q' : Coalgebra.Repr Kq y κ) :
    series (f*g) x y = ∑ a ∈ p.index ×ˢ q'.index,
      series f (p.left a.1) (q'.left a.2) * series g (p.right a.1) (q'.right a.2) := by
  funext z
  rw [Finset.sum_apply]
  exact (midRepr p q' z).convMul_apply f g

lemma mul_reg (h : Regular d f) (k : Regular d g) : Regular d (f*g) := by
  obtain ⟨s, hs, p⟩ := h
  obtain ⟨t, ht, q'⟩ := k
  refine ⟨_, hs.image2 (· + ·) ht, fun x y => ?_⟩
  rw [series_mul f g (ℛ Kq x) (ℛ Kq y)]
  exact Submodule.sum_mem _ (fun _ _ => band_mul (p _ _) (q' _ _))

open CompleteLattice
variable {n : ℕ} (ρ : Uq C d →ₐ[Kq] Matrix (Fin n) (Fin n) Kq)

lemma tor_eigen {w : Wt r} {v : Fin n → Kq} (hv : v ∈ weightSpace ρ w) (z : Tor r) :
    (ρ (mkU C d (tor r z))).mulVec v = charHom d w z • v := by
  induction z using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul i z ih =>
    rw [map_mul, map_mul, map_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      map_mul, mul_comm, mul_smul]
    simp only [weightSpace, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.toLin'_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    rw [show tor r (FreeMonoid.of i) = gK i from rfl, hv i]
    rfl

lemma finite_weights (ht : IsType1 ρ) :
    ∃ s : Finset (Wt r), ∀ v, v ∈ ⨆ i : ↥s, weightSpace ρ i := by
  classical
  have h := (Submodule.fg_iff_compact (⊤ : Submodule Kq (Fin n → Kq))).mp Module.Finite.fg_top
  obtain ⟨s, hs⟩ := h.exists_finset_of_le_iSup _ (weightSpace ρ) (ge_of_eq ht)
  refine ⟨s, fun v => ?_⟩
  rw [iSup_subtype]
  exact hs Submodule.mem_top

lemma coeff_reg (a b : Fin n) (ht : IsType1 ρ) :
    Regular d (toConvT C d (matCoeff ρ a b)) := by
  obtain ⟨s, hs⟩ := finite_weights ρ ht
  refine ⟨s, s.finite_toSet, fun x y => ?_⟩
  let L := ρ (mkU C d x)
  let v := (ρ (mkU C d y)).mulVec (Pi.single b 1)
  let eval (v : Fin n → Kq) (z : Tor r) :=
    L.mulVec ((ρ (mkU C d (tor r z))).mulVec v) a
  have e : series (toConvT C d (matCoeff ρ a b)) x y = eval v := by
    funext z
    change ρ (mkU C d (x * tor r z * y)) a b = _
    unfold eval v L
    rw [map_mul, map_mul, map_mul, map_mul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, mul_assoc]
    rfl
  rw [e]
  refine Submodule.iSup_induction _ (motive := fun w => eval w ∈ band d s) (hs v) ?_ ?_ ?_
  · intro w u hu
    have e' : eval u = L.mulVec u a • charFn d w := by
      funext z
      simp only [eval, tor_eigen ρ hu, Matrix.mulVec_smul, Pi.smul_apply, charFn, smul_eq_mul]
      exact mul_comm _ _
    rw [e']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, w.property, rfl⟩)
  · have hz : eval 0 = 0 := by ext z; simp [eval]
    rw [hz]; exact zero_mem _
  · intro u w h k
    have ha : eval (u+w) = eval u + eval w := by ext z; simp [eval, Matrix.mulVec_add]
    rw [ha]; exact add_mem h k

lemma zero_reg (d : Wt r) : Regular d 0 :=
  ⟨∅, Set.finite_empty, fun _ _ => (band d ∅).zero_mem⟩

lemma span_reg {g : Uq C d →ₗ[Kq] Kq} (h : g ∈ Oq C d) : Regular d (toConvT C d g) := by
  unfold Oq at h
  induction h using Submodule.span_induction with
  | mem g h =>
    obtain ⟨n, ρ, a, b, ht, _, rfl⟩ := h
    exact coeff_reg ρ a b ht
  | zero => exact zero_reg d
  | add _ _ _ _ h k => exact add_reg h k
  | smul a _ _ h => exact smul_reg a h

lemma oa_reg (h : f ∈ OA C d) : Regular d f := by
  unfold OA at h
  induction h using Subring.closure_induction with
  | mem f h =>
    obtain ⟨g, hg, _, rfl⟩ := h
    exact span_reg hg
  | zero => exact zero_reg d
  | one => exact one_reg d
  | add _ _ _ _ p q' => exact add_reg p q'
  | neg f _ p => simpa using smul_reg (-1) p
  | mul _ _ _ _ p q' => exact mul_reg p q'


def coeffs (d : Wt r) : (Tor r → Kq) →ₗ[Kq] Wt r →₀ Kq :=
  (Finsupp.linearCombination Kq (charFn d)).leftInverse

lemma coeffs_char (hd : ∀ i, 0 < d i) (w : Wt r) :
    coeffs d (charFn d w) = Finsupp.single w 1 := by
  have h := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (independent hd).finsuppLinearCombination_injective) (Finsupp.single w 1)
  simpa only [Finsupp.linearCombination_single, one_smul] using! h

lemma recover (hd : ∀ i, 0 < d i) {s : Set (Wt r)} {p : Tor r → Kq} (hp : p ∈ band d s) :
    Finsupp.linearCombination Kq (charFn d) (coeffs d p) = p := by
  unfold band at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨w, _, rfl⟩ := hp
    rw [coeffs_char hd, Finsupp.linearCombination_single, one_smul]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | smul a _ _ h => rw [map_smul, map_smul, h]

lemma vanish (hd : ∀ i, 0 < d i) {s : Set (Wt r)} {p : Tor r → Kq}
    (hp : p ∈ band d s) {w : Wt r} (hw : w ∉ s) : coeffs d p w = 0 := by
  unfold band at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v, hv, rfl⟩ := hp
    rw [coeffs_char hd, Finsupp.single_eq_of_ne (show w ≠ v by rintro rfl; exact hw hv)]
  | zero => rw [map_zero]; rfl
  | add _ _ _ _ h k => simp [h,k]
  | smul a _ _ h => simp [h]

def piece (d w : Wt r) (f : Dual r) (x y : T r) : Kq :=
  coeffs d (series f x y) w

def weights (d : Wt r) (f : Dual r) : Set (Wt r) :=
  {w | ∃ x y, piece d w f x y ≠ 0}

lemma weights_finite (hd : ∀ i, 0 < d i) (h : Regular d f) : (weights d f).Finite := by
  obtain ⟨s, hs, h⟩ := h
  apply hs.subset
  rintro w ⟨x, y, hxy⟩
  by_contra hw
  exact hxy (vanish hd (h x y) hw)

lemma weights_nonempty (hd : ∀ i, 0 < d i) (h : Regular d f) (hf : f ≠ 0) :
    (weights d f).Nonempty := by
  obtain ⟨s, _, h⟩ := h
  by_contra hn
  apply hf
  apply WithConv.ext
  ext x
  have e : coeffs d (series f x 1) = 0 := by
    ext w
    exact not_ne_iff.mp fun he => hn ⟨w, x, 1, he⟩
  have ht := recover hd (h x 1)
  rw [e, map_zero] at ht
  simpa only [series, map_one, mul_one, Pi.zero_apply] using! congrFun ht.symm 1

lemma mem_band (hd : ∀ i, 0 < d i) (h : Regular d f) (x y : T r) :
    series f x y ∈ band d (weights d f) := by
  obtain ⟨s, _, h⟩ := h
  rw [← recover hd (h x y), Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨w, ⟨x, y, Finsupp.mem_support_iff.mp hw⟩, rfl⟩)

lemma weights_mul (hd : ∀ i, 0 < d i) (hf : Regular d f) (hg : Regular d g) :
    weights d (f*g) ⊆ Set.image2 (· + ·) (weights d f) (weights d g) := by
  rintro w ⟨x, y, h⟩
  by_contra hn
  apply h
  unfold piece
  apply vanish hd _ hn
  rw [series_mul f g (ℛ Kq x) (ℛ Kq y)]
  exact Submodule.sum_mem _ fun _ _ => band_mul (mem_band hd hf _ _) (mem_band hd hg _ _)


lemma unique_mul (hd : ∀ i, 0 < d i) {s t : Set (Wt r)} {u v : Wt r}
    (top : ∀ a ∈ s, ∀ b ∈ t, a+b = u+v → a = u ∧ b = v)
    {p q' : Tor r → Kq} (hp : p ∈ band d s) (hq : q' ∈ band d t) :
    coeffs d (p*q') (u+v) = coeffs d p u * coeffs d q' v := by
  classical
  unfold band at hp hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a, ha, rfl⟩ := hp
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      rw [← char_add, coeffs_char hd, coeffs_char hd, coeffs_char hd]
      by_cases e : a+b = u+v
      · obtain ⟨rfl, rfl⟩ := top a ha b hb e
        simp
      rw [Finsupp.single_eq_of_ne (Ne.symm e)]
      by_cases e' : u = a
      · subst a
        rw [Finsupp.single_eq_of_ne (show v ≠ b by rintro rfl; exact e rfl), mul_zero]
      · rw [Finsupp.single_eq_of_ne e', zero_mul]
    | zero => simp
    | add _ _ _ _ h k => simp only [mul_add, map_add, Finsupp.add_apply, h, k]
    | smul a _ _ h => simp only [mul_smul_comm, map_smul, Finsupp.smul_apply, h]
  | zero => simp
  | add _ _ _ _ h k => simp only [add_mul, map_add, Finsupp.add_apply, h, k]
  | smul a _ _ h => simp only [smul_mul_assoc, map_smul, Finsupp.smul_apply, h]

theorem piece_mul (hd : ∀ i, 0 < d i) (hf : Regular d f) (hg : Regular d g)
    {u v : Wt r} (top : ∀ a ∈ weights d f, ∀ b ∈ weights d g,
      a+b = u+v → a = u ∧ b = v) {ι κ : Type} {x y : T r}
    (p : Coalgebra.Repr Kq x ι) (q' : Coalgebra.Repr Kq y κ) :
    piece d (u+v) (f*g) x y = ∑ a ∈ p.index ×ˢ q'.index,
      piece d u f (p.left a.1) (q'.left a.2) * piece d v g (p.right a.1) (q'.right a.2) := by
  unfold piece
  rw [series_mul f g p q', map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    unique_mul hd top (mem_band hd hf _ _) (mem_band hd hg _ _)

lemma piece_add (d w : Wt r) (f g : Dual r) (x y : T r) :
    piece d w (f+g) x y = piece d w f x y + piece d w g x y := by
  change coeffs d (series f x y + series g x y) w = _
  rw [map_add]; rfl

lemma piece_sub (d w : Wt r) (f g : Dual r) (x y : T r) :
    piece d w (f-g) x y = piece d w f x y - piece d w g x y := by
  change coeffs d (series f x y - series g x y) w = _
  rw [map_sub]; rfl

lemma piece_zero (d w : Wt r) (x y : T r) : piece d w 0 x y = 0 := by
  change coeffs d 0 w = _
  rw [map_zero]; rfl


lemma series_tor (f : Dual r) (x y : T r) (i : Fin r) :
    series f x (gK i * y) = fun z => series f x y (z * FreeMonoid.of i) := by
  funext z
  simp only [series, map_mul, mul_assoc, show tor r (FreeMonoid.of i) = gK i from rfl]

lemma coeffs_shift (hd : ∀ i, 0 < d i) {s : Set (Wt r)} {p : Tor r → Kq} (hp : p ∈ band d s)
    (w : Wt r) (j : Fin r) :
    coeffs d (fun z => p (z * FreeMonoid.of j)) w = (qi d j ^ w j) * coeffs d p w := by
  classical
  let sh : (Tor r → Kq) →ₗ[Kq] (Tor r → Kq) :=
    { toFun := fun f z => f (z * FreeMonoid.of j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  change coeffs d (sh p) w = _
  unfold band at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v, _, rfl⟩ := hp
    have ht : sh (charFn d v) = (qi d j ^ v j) • charFn d v := by
      funext z
      change charHom d v (z * FreeMonoid.of j) = (qi d j ^ v j) * charHom d v z
      rw [map_mul, mul_comm]
      rfl
    rw [ht, map_smul, Finsupp.smul_apply, coeffs_char hd]
    by_cases h : w = v
    · subst w; rfl
    · simp [h]
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add, Finsupp.add_apply, h, k, mul_add]
  | smul a _ _ h => simp only [map_smul, Finsupp.smul_apply, h, mul_smul_comm]

lemma piece_K (hd : ∀ i, 0 < d i) (hf : Regular d f) (w : Wt r) (x y : T r) (i : Fin r) :
    piece d w f x (gK i * y) = qi d i ^ w i * piece d w f x y := by
  unfold piece
  rw [series_tor, coeffs_shift hd (mem_band hd hf x y)]


def trans (f : Dual r) (x y : T r) : Dual r :=
  WithConv.toConv (f.ofConv ∘ₗ LinearMap.mulRight Kq y ∘ₗ LinearMap.mulLeft Kq x)

lemma trans_apply (f : Dual r) (x y a : T r) :
    (trans f x y).ofConv a = f.ofConv (x*a*y) := rfl

def pair (f g : Dual r) : T r ⊗[Kq] T r →ₗ[Kq] Kq :=
  LinearMap.mul' Kq Kq ∘ₗ TensorProduct.map f.ofConv g.ofConv

lemma pair_tmul (f g : Dual r) (a b : T r) :
    pair f g (a ⊗ₜ[Kq] b) = f.ofConv a * g.ofConv b := by simp [pair]

lemma trans_mul (f g : Dual r) {ι κ : Type} {x y : T r}
    (p : Coalgebra.Repr Kq x ι) (t : Coalgebra.Repr Kq y κ) :
    trans (f*g) x y = ∑ a ∈ p.index, ∑ b ∈ t.index,
      trans f (p.left a) (t.left b) * trans g (p.right a) (t.right b) := by
  apply WithConv.ext
  ext z
  have h : comulT r x = _ := p.eq.symm
  have k : comulT r y = _ := t.eq.symm
  rw [trans_apply]
  simp only [WithConv.ofConv_sum, LinearMap.sum_apply]
  have eq (f g : Dual r) (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  simp only [eq, map_mul, h, k]
  generalize comulT r z = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [mul_add, add_mul, map_add, Finset.sum_add_distrib, hu, hv]
  | tmul a b =>
    rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, trans_apply]

structure Laws (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (f : Dual r) : Prop where
  ki (i : Fin r) : f.ofConv (gK i * gKinv i) = f.ofConv 1
  ik (i : Fin r) : f.ofConv (gKinv i * gK i) = f.ofConv 1
  ke (i j : Fin r) : f.ofConv (gK i * gE j) = q ^ (d i * C i j) * f.ofConv (gE j * gK i)
  kf (i j : Fin r) : f.ofConv (gK i * gF j) = q ^ (-(d i * C i j)) * f.ofConv (gF j * gK i)
  ie (i : Fin r) : f.ofConv (gKinv i * gE i) = q ^ (-(d i * C i i)) * f.ofConv (gE i * gKinv i)
  ef (i : Fin r) : f.ofConv (gE i * gF i) - f.ofConv (gF i * gE i) =
    (qi d i - (qi d i)⁻¹)⁻¹ * (f.ofConv (gK i) - f.ofConv (gKinv i))

  kk (i j : Fin r) : f.ofConv (gK i * gK j) = f.ofConv (gK j * gK i)
  kI (i j : Fin r) : f.ofConv (gK i * gKinv j) = f.ofConv (gKinv j * gK i)

lemma comul_K (i : Fin r) : comulT r (gK i) = gK i ⊗ₜ[Kq] gK i := by
  simp [comulT, gK, comulGen]
lemma comul_I (i : Fin r) : comulT r (gKinv i) = gKinv i ⊗ₜ[Kq] gKinv i := by
  simp [comulT, gKinv, comulGen]
lemma comul_E (i : Fin r) : comulT r (gE i) = gE i ⊗ₜ[Kq] 1 + gK i ⊗ₜ[Kq] gE i := by
  simp [comulT, gE, gK, comulGen]
lemma comul_F (i : Fin r) : comulT r (gF i) = gF i ⊗ₜ[Kq] gKinv i + 1 ⊗ₜ[Kq] gF i := by
  simp [comulT, gF, gKinv, comulGen]

lemma laws_mul (hf : Laws C d f) (hg : Laws C d g) : Laws C d (f*g) := by
  have eq (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  constructor <;> intros <;>
    simp only [eq, map_mul, comul_K, comul_I, comul_E, comul_F, mul_add, add_mul,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, pair_tmul, map_one, Algebra.TensorProduct.one_def,
      one_mul, mul_one, hf.ki, hg.ki, hf.ik, hg.ik, hf.ke, hg.ke, hf.kf, hg.kf, hf.ie, hg.ie, hf.kk, hg.kk, hf.kI, hg.kI]
  all_goals try ring1
  rename_i i
  linear_combination g.ofConv (gKinv i) * hf.ef i + f.ofConv (gK i) * hg.ef i

lemma laws_sum {ι : Type} {p : ι → Dual r} {s : Finset ι}
    (hp : ∀ i, Laws C d (p i)) : Laws C d (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; constructor <;> intros <;> simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := hp a
    constructor <;> intros <;>
      simp only [WithConv.ofConv_add, LinearMap.add_apply, h.ki, ih.ki, h.ik, ih.ik,
        h.ke, ih.ke, h.kf, ih.kf, h.ie, ih.ie, mul_add, h.kk, ih.kk, h.kI, ih.kI]
    rename_i i
    linear_combination h.ef i + ih.ef i


def AllLaws (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (f : Dual r) : Prop :=
  ∀ x y, Laws C d (trans f x y)

lemma fromU (u : Uq C d →ₗ[Kq] Kq) : AllLaws C d (toConvT C d u) := by
  let p := mkU C d
  have lift {a b : T r} (h : UqRel C d a b) : p a = p b :=
    RingQuot.mkAlgHom_rel Kq h
  have ki (i : Fin r) : p (gK i) * p (gKinv i) = 1 := by
    rw [← map_mul, lift (.K_Kinv i), map_one]
  have ik (i : Fin r) : p (gKinv i) * p (gK i) = 1 := by
    rw [← map_mul, lift (.Kinv_K i), map_one]
  have comm (i : Fin r) (a : T r) (z : ℤ) (e : p (gK i * a * gKinv i) = p (q ^ z • a)) :
      p (gK i * a) = q ^ z • p (a * gK i) := by
    rw [map_mul, map_mul] at e
    rw [map_mul, map_mul, ← mul_one (p (gK i) * p a), ← ik i, ← mul_assoc, e,
      map_smul, smul_mul_assoc]
  have ke (i j : Fin r) := comm i (gE j) (d i * C i j) (lift (.K_E i j))
  have kf (i j : Fin r) := comm i (gF j) (-(d i * C i j)) (lift (.K_F i j))
  have ie (i : Fin r) : p (gKinv i * gE i) = q ^ (-(d i * C i i)) • p (gE i * gKinv i) := by
    have e := ke i i
    rw [map_mul, map_mul] at e
    rw [zpow_neg, map_mul, map_mul, eq_comm, inv_smul_eq_iff₀ (zpow_ne_zero _ q_nonzero)]
    rw [← mul_one (p (gKinv i) * p (gE i)), ← ki i, ← mul_assoc, mul_assoc (p (gKinv i)),
      ← smul_mul_assoc, ← mul_smul_comm, ← e, ← mul_assoc, ik, one_mul]
  have kI (i j : Fin r) : p (gK i * gKinv j) = p (gKinv j * gK i) := by
    have e := lift (.K_K i j)
    rw [map_mul, map_mul] at e
    rw [map_mul, map_mul, ← one_mul (p (gK i) * p (gKinv j)), ← ik j, mul_assoc,
      ← mul_assoc (p (gK j)), ← e, mul_assoc (p (gK i)), ki, mul_one]
  intro x y
  let v := u ∘ₗ LinearMap.mulRight Kq (p y) ∘ₗ LinearMap.mulLeft Kq (p x)
  have hv (a : T r) : (trans (toConvT C d u) x y).ofConv a = v (p a) := by
    change u (p (x * a * y)) = _
    rw [map_mul p, map_mul p]; rfl
  constructor
  · intro i; rw [hv, hv, lift (.K_Kinv i)]
  · intro i; rw [hv, hv, lift (.Kinv_K i)]
  · intro i j; rw [hv, hv, ke, map_smul, smul_eq_mul]
  · intro i j; rw [hv, hv, kf, map_smul, smul_eq_mul]
  · intro i; rw [hv, hv, ie, map_smul, smul_eq_mul]
  · intro i
    rw [hv, hv, hv, hv, ← map_sub, ← map_sub, lift (.E_F_same i), map_smul, map_smul, smul_eq_mul, map_sub p, map_sub v]
  · intro i j; rw [hv, hv, lift (.K_K i j)]
  · intro i j; rw [hv, hv, kI]


lemma oa_laws (h : f ∈ OA C d) : AllLaws C d f := by
  unfold OA at h
  induction h using Subring.closure_induction with
  | mem f h =>
    obtain ⟨g, _, _, rfl⟩ := h
    exact fromU g
  | zero =>
    intro x y
    change Laws C d 0
    constructor <;> intros <;> simp
  | one =>
    intro x y
    have he (a : T r) : (trans 1 x y).ofConv a = counitT r x * counitT r a * counitT r y := by
      change counitT r (x * a * y) = _
      rw [map_mul, map_mul]
    constructor <;> intros <;> simp only [he] <;>
      simp [counitT, gE, gF, gK, gKinv, counitGen]
  | add f g _ _ hf hg =>
    intro x y
    have h := hf x y
    have k := hg x y
    change Laws C d (trans f x y + trans g x y)
    constructor <;> intros <;>
      simp only [WithConv.ofConv_add, LinearMap.add_apply, h.ki, k.ki, h.ik, k.ik,
        h.ke, k.ke, h.kf, k.kf, h.ie, k.ie, mul_add, h.kk, k.kk, h.kI, k.kI]
    rename_i i
    linear_combination h.ef i + k.ef i
  | neg f _ hf =>
    intro x y
    have h := hf x y
    change Laws C d (-trans f x y)
    constructor <;> intros <;>
      simp only [WithConv.ofConv_neg, LinearMap.neg_apply, h.ki, h.ik,
        h.ke, h.kf, h.ie, mul_neg, h.kk, h.kI]
    rename_i i
    linear_combination - h.ef i
  | mul f g _ _ hf hg =>
    intro x y
    rw [trans_mul f g (ℛ Kq x) (ℛ Kq y)]
    exact laws_sum fun _ => laws_sum fun _ => laws_mul (hf _ _) (hg _ _)

def alpha (C : Matrix (Fin r) (Fin r) ℤ) (i : Fin r) : Wt r := fun j => C j i

lemma commute_tor {a : T r} {v : Wt r}
    (h : ∀ x y i, (trans f x y).ofConv (gK i * a) =
      (qi d i ^ v i) * (trans f x y).ofConv (a * gK i)) (x y : T r) :
    series f x (a*y) = charFn d v * series f (x*a) y := by
  funext z
  change f.ofConv (x * tor r z * (a*y)) = charHom d v z * f.ofConv (x*a * tor r z * y)
  induction z using FreeMonoid.inductionOn' generalizing x with
  | one => simp [mul_assoc]
  | of_mul j z ih =>
    have e := h x (tor r z * y) j
    simp only [trans_apply, mul_assoc] at e
    rw [map_mul (tor r), map_mul (charHom d v), show tor r (FreeMonoid.of j) = gK j from rfl,
      ← mul_assoc x (gK j), ih]
    rw [show charHom d v (FreeMonoid.of j) = qi d j ^ v j from rfl]
    simp only [mul_assoc, e]
    ring

lemma coeffs_translate (hd : ∀ i, 0 < d i) {s : Set (Wt r)} {p : Tor r → Kq} (hp : p ∈ band d s)
    (w v : Wt r) : coeffs d (charFn d v * p) w = coeffs d p (w-v) := by
  classical
  unfold band at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨u, _, rfl⟩ := hp
    rw [← char_add, coeffs_char hd, coeffs_char hd, Finsupp.single_apply, Finsupp.single_apply]
    simp [eq_sub_iff_add_eq, add_comm]
  | zero => simp
  | add _ _ _ _ h k => simp only [mul_add, map_add, Finsupp.add_apply, h, k]
  | smul a _ _ h => simp only [mul_smul_comm, map_smul, Finsupp.smul_apply, h]

lemma piece_E (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d) (w : Wt r) (x y : T r) (i : Fin r) :
    piece d w f x (gE i * y) = piece d (w-alpha C i) f (x*gE i) y := by
  unfold piece
  have h (a b : T r) (j : Fin r) := (oa_laws hf a b).ke j i
  rw [commute_tor (v := alpha C i) (d := d) (by simpa only [qi, alpha, ← zpow_mul] using h),
    coeffs_translate hd (mem_band hd (oa_reg hf) _ _)]

lemma piece_F (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d) (w : Wt r) (x y : T r) (i : Fin r) :
    piece d w f x (gF i * y) = piece d (w+alpha C i) f (x*gF i) y := by
  unfold piece
  have h (a b : T r) (j : Fin r) := (oa_laws hf a b).kf j i
  rw [commute_tor (v := -alpha C i) (d := d) (by
        simpa only [qi, alpha, Pi.neg_apply, ← zpow_mul, mul_neg] using h),
    coeffs_translate hd (mem_band hd (oa_reg hf) _ _), sub_neg_eq_add]


lemma piece_I (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d) (w : Wt r) (x y : T r) (i : Fin r) :
    piece d w f x (gKinv i * y) = (qi d i ^ w i)⁻¹ * piece d w f x y := by
  have ne : qi d i ^ w i ≠ 0 := zpow_ne_zero _ (zpow_ne_zero _ q_nonzero)
  symm
  apply (inv_smul_eq_iff₀ ne).mpr
  rw [smul_eq_mul, ← piece_K hd (oa_reg hf)]
  unfold piece
  apply congrArg (fun p => coeffs d p w)
  funext z
  have h := (oa_laws hf (x * tor r z) y).ki i
  simpa only [trans_apply, series, mul_one, mul_assoc] using h.symm

def bracket (t : Kq) (j : ℤ) : Kq :=
  (t - t⁻¹)⁻¹ * (t ^ j - (t ^ j)⁻¹)

lemma piece_EF (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d) (w : Wt r) (x y : T r) (i : Fin r) :
    piece d w f x (gE i * (gF i * y)) - piece d w f x (gF i * (gE i * y)) =
      bracket (qi d i) (w i) * piece d w f x y := by
  have h : series f x (gE i * (gF i * y)) - series f x (gF i * (gE i * y)) =
      (qi d i - (qi d i)⁻¹)⁻¹ • (series f x (gK i * y) - series f x (gKinv i * y)) := by
    funext z
    simpa only [trans_apply, series, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      using (oa_laws hf (x * tor r z) y).ef i
  have e := congrArg (fun v => coeffs d v w) h
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at e
  unfold piece
  rw [e]
  change _ * (piece d w f x (gK i*y) - piece d w f x (gKinv i*y)) = _
  rw [piece_K hd (oa_reg hf), piece_I hd hf]
  unfold bracket piece
  ring

lemma qi_ne (d : Wt r) (i : Fin r) : qi d i ≠ 0 := zpow_ne_zero _ q_nonzero

lemma bracket_ne (hd : ∀ i, 0 < d i) (i : Fin r) {j : ℤ} (hj : j ≠ 0) :
    bracket (qi d i) j ≠ 0 := by
  have ne (m : ℤ) (hm : m ≠ 0) : qi d i ^ m - (qi d i ^ m)⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ← zpow_neg, qi, ← zpow_mul, ← zpow_mul]
    intro e
    have := mul_left_cancel₀ (ne_of_gt (hd i)) (distinct e)
    omega
  exact mul_ne_zero (inv_ne_zero (by simpa using ne 1 one_ne_zero)) (ne j hj)

lemma bracket_step (t : Kq) (ht : t ≠ 0) (n z : ℤ) :
    bracket t (n+1) * bracket t (z-n) =
      bracket t n * bracket t (z-(n-1)) + bracket t (z-2*n) := by
  by_cases h : t - t⁻¹ = 0
  · simp [bracket, h]
  unfold bracket
  rw [zpow_add₀ ht, zpow_sub₀ ht, zpow_sub₀ ht, zpow_sub₀ ht,
    zpow_sub₀ ht, mul_comm (2:ℤ) n, zpow_mul, zpow_one, zpow_ofNat]
  field_simp
  ring


lemma dominant (hc : ∀ j, C j j = 2) (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d)
    {w : Wt r} (hw : w ∈ weights d f) (i : Fin r)
    (upper : w + alpha C i ∉ weights d f) : 0 ≤ w i := by
  by_contra! hneg
  let u (n : ℕ) := w - n • alpha C i
  let a (n : ℕ) := bracket (qi d i) n * bracket (qi d i) (w i - (n-1 : ℤ))
  have uval (n : ℕ) : u n i = w i - 2 * (n : ℤ) := by
    simp [u, alpha, hc, mul_comm]
  have next (n : ℕ) : u (n+1) = u n - alpha C i := by
    unfold u
    rw [succ_nsmul, ← sub_sub]
  have induct (n : ℕ) : ∃ x, (∃ y, piece d (u n) f x y ≠ 0) ∧
      ∀ y, piece d (u n) f x (gF i * (gE i*y)) = a n * piece d (u n) f x y := by
    induction n with
    | zero =>
      obtain ⟨x, y, h⟩ := hw
      have u0 : u 0 = w := by simp [u]
      have a0 : a 0 = 0 := by simp [a, bracket]
      rw [u0, a0]
      refine ⟨x, ⟨y,h⟩, fun v => ?_⟩
      rw [piece_F hd hf, zero_mul]
      exact not_ne_iff.mp fun he => upper ⟨_, _, he⟩
    | succ n ih =>
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := ih
      have e : a (n+1) = a n + bracket (qi d i) (u n i) := by
        unfold a
        rw [Nat.cast_succ, add_sub_cancel_right, uval]
        exact bracket_step (qi d i) (qi_ne d i) n (w i)
      have step (v : T r) : piece d (u (n+1)) f (x*gE i) (gF i*v) =
          a (n+1) * piece d (u n) f x v := by
        rw [next, ← piece_E hd hf, e, add_mul, ← hx]
        exact sub_eq_iff_eq_add'.mp (piece_EF hd hf (u n) x v i)
      refine ⟨x*gE i, ⟨gF i*y, ?_⟩, fun v => ?_⟩
      · rw [step]
        exact mul_ne_zero (mul_ne_zero (bracket_ne hd i (by omega))
          (bracket_ne hd i (by omega))) hy
      · rw [step, piece_E hd hf, next]
  have hi : Function.Injective u := by
    intro m n he
    have h := congrFun he i
    rw [uval, uval] at h
    omega
  apply Set.infinite_of_injective_forall_mem hi _ (weights_finite hd (oa_reg hf))
  intro n
  obtain ⟨x, hx, _⟩ := induct n
  exact ⟨x, hx⟩


abbrev Key (r : ℕ) := ℝ ×ₗ Lex (Wt r)
abbrev Dom (r : ℕ) := {w : Wt r // ∀ i, 0 ≤ w i}

structure OrderingKey (C : Matrix (Fin r) (Fin r) ℤ) where
  rank : Wt r →+ Key r
  injective : Function.Injective rank
  mono : Monotone rank
  roots : ∀ i, 0 < rank (alpha C i)

lemma pos_solve (A : Matrix (Fin r) (Fin r) ℝ) (h : A.PosDef)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) :
    ∃ x : Fin r → ℝ, A.mulVec x = 1 ∧ ∀ i, 0 ≤ x i := by
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h.isUnit 1
  refine ⟨x, hx, ?_⟩
  let y := fun j => min (x j) 0
  have he : y = 0 := by
    by_contra hn
    have hh := h.dotProduct_mulVec_pos hn
    apply (not_le_of_gt hh)
    unfold dotProduct
    apply Finset.sum_nonpos
    intro i _
    rw [Pi.star_apply, star_trivial]
    by_cases hi : 0 ≤ x i
    · simp [y, min_eq_right hi]
    have hxy : A.mulVec x i ≤ A.mulVec y i := by
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_le_sum
      intro j _
      by_cases e : i = j
      · subst j
        simp [y, min_eq_left (le_of_not_ge hi)]
      exact mul_le_mul_of_nonpos_left (min_le_left _ _) (off _ _ e)
    rw [hx, Pi.one_apply] at hxy
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) (zero_le_one.trans hxy)
  intro i
  exact (le_min_iff.mp (show (0:ℝ) ≤ min (x i) 0 from (congrFun he i).symm.le)).1

lemma key_exists (h : IsFiniteTypeCartan C d) : Nonempty (OrderingKey C) := by
  obtain ⟨_, off, hd, sym, pos⟩ := h
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ((d i * C i j : ℤ) : ℝ)
  obtain ⟨x, hx, hn⟩ := pos_solve A pos (by
    intro i j hij
    change ((d i * C i j : ℤ) : ℝ) ≤ 0
    exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (hd i).le (off i j hij))
  let ht : Wt r →+ ℝ :=
    { toFun := fun w => ∑ i, x i * ((d i : ℝ) * w i)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib] }
  let ra : Wt r →+ Key r :=
    { toFun := fun w => toLex (ht w, toLex w)
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intros; rw [map_add]; rfl }
  refine ⟨ra, ?_, ?_, ?_⟩
  · intro u v huv
    exact congrArg (fun z : Key r => ofLex (ofLex z).2) huv
  · intro u v huv
    apply Prod.Lex.toLex_mono
    refine Prod.mk_le_mk.mpr ⟨?_, Pi.toLex_monotone huv⟩
    change ∑ i, x i * ((d i : ℝ) * u i) ≤ ∑ i, x i * ((d i : ℝ) * v i)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Int.cast_le.mpr (huv i)) (show 0 ≤ (d i : ℝ) by exact_mod_cast (hd i).le)) (hn i)
  · intro j
    change (toLex ((0:ℝ), (0 : Lex (Wt r)))) < toLex (ht (alpha C j), toLex (alpha C j))
    apply Prod.Lex.toLex_lt_toLex.mpr
    left
    have e : ht (alpha C j) = A.mulVec x j := by
      change ∑ i, x i * ((d i : ℝ) * (C i j : ℝ)) = ∑ i, A j i * x i
      apply Finset.sum_congr rfl
      intro i _
      change _ = ((d j * C j i : ℤ) : ℝ) * x i
      rw [sym j i, Int.cast_mul, mul_comm]
    change 0 < ht (alpha C j)
    rw [e, hx, Pi.one_apply]
    exact zero_lt_one

variable (o : OrderingKey C)

lemma wf_dom : WellFounded (fun a b : Dom r => o.rank a < o.rank b) := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  constructor
  intro e
  obtain ⟨i, j, h, k⟩ := wellQuasiOrdered_le
    (fun n : ℕ => fun a : Fin r => ((e n).val a).toNat)
  apply (show o.rank (e j).val < o.rank (e i).val from e.map_rel_iff.mpr h).not_ge
  apply o.mono
  intro a
  have hh : (((e i).val a).toNat : ℤ) ≤ (((e j).val a).toNat : ℤ) := Int.ofNat_le.mpr (k a)
  rwa [Int.toNat_of_nonneg ((e i).property a), Int.toNat_of_nonneg ((e j).property a)] at hh

def At (d : Wt r) (w : Wt r) (f : Dual r) : Prop :=
  ∀ v ∈ weights d f, o.rank v ≤ o.rank w

lemma maximum (h : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hne : f ≠ 0) :
    ∃ w : Dom r, w.val ∈ weights d f ∧ At o d w f := by
  have hd := h.2.2.1
  obtain ⟨w, hw, hm⟩ := Set.exists_max_image _ o.rank (weights_finite hd (oa_reg hf))
    (weights_nonempty hd (oa_reg hf) hne)
  refine ⟨⟨w, fun i => dominant h.1 hd hf hw i ?_⟩, hw, hm⟩
  intro he
  have he' := hm _ he
  rw [map_add] at he'
  exact (lt_add_of_pos_right _ (o.roots i)).not_ge he'

lemma at_mul {v w : Wt r} (hd : ∀ i, 0 < d i) (hf : Regular d f) (hg : Regular d g)
    (p : At o d v f) (t : At o d w g) : At o d (v+w) (f*g) := by
  intro u hu
  obtain ⟨a, ha, b, hb, rfl⟩ := weights_mul hd hf hg hu
  rw [map_add, map_add]
  exact add_le_add (p a ha) (t b hb)

lemma at_unique {v w : Wt r} (p : At o d v f) (t : At o d w g)
    (a : Wt r) (ha : a ∈ weights d f) (b : Wt r) (hb : b ∈ weights d g) (e : a+b=v+w) :
    a = v ∧ b = w := by
  have eq := congrArg o.rank e
  rw [map_add, map_add] at eq
  have ev : a = v := o.injective <| (p _ ha).eq_or_lt.resolve_right fun lt =>
    (add_lt_add_of_lt_of_le lt (t _ hb)).ne eq
  exact ⟨ev, add_left_cancel (ev ▸ e : v+b=v+w)⟩


lemma at_zero (d : Wt r) (v : Wt r) : At o d v 0 := by
  rintro w ⟨x,y,h⟩
  exact (h (piece_zero _ _ _ _)).elim

lemma at_add {v : Wt r} (hf : At o d v f) (hg : At o d v g) : At o d v (f+g) := by
  rintro w ⟨x,y,h⟩
  rw [piece_add] at h
  by_cases e : piece d w f x y = 0
  · rw [e, zero_add] at h; exact hg _ ⟨_,_,h⟩
  exact hf _ ⟨_,_,e⟩

lemma at_sub {v : Wt r} (hf : At o d v f) (hg : At o d v g) : At o d v (f-g) := by
  rintro w ⟨x,y,h⟩
  rw [piece_sub] at h
  by_cases e : piece d w f x y = 0
  · rw [e, zero_sub, neg_ne_zero] at h; exact hg _ ⟨_,_,h⟩
  exact hf _ ⟨_,_,e⟩

abbrev Block (r : ℕ) := T r → T r → Kq

def prod (a b : Block r) : Block r := fun x y =>
  ∑ p ∈ (ℛ Kq x).index ×ˢ (ℛ Kq y).index,
    a p.1.1 p.2.1 * b p.1.2 p.2.2

theorem lead_prod {u v : Wt r} (hd : ∀ i, 0 < d i) (hf : Regular d f) (hg : Regular d g)
    (hu : At o d u f) (hv : At o d v g) :
    piece d (u+v) (f*g) = prod (piece d u f) (piece d v g) := by
  funext x y
  exact piece_mul hd hf hg (at_unique o hu hv) (ℛ Kq x) (ℛ Kq y)

lemma prod_zero (a : Block r) : prod a 0 = 0 := by
  funext x y
  simp [prod]

lemma prod_add (a b c : Block r) : prod a (b+c) = prod a b + prod a c := by
  funext x y
  simp [prod, mul_add, Finset.sum_add_distrib]

end Spectrum
end IntegralCoordinates


namespace IntegralCoordinates.Spectrum

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r}
variable (o : OrderingKey C)

def values (d : Wt r) (I : Ideal (OA C d)) (v : Wt r) : AddSubgroup (Block r) where
  carrier := {b | ∃ f ∈ I, At o d v f.val ∧ piece d v f.val = b}
  zero_mem' := ⟨0, I.zero_mem, at_zero o d v, by funext x y; exact piece_zero _ _ _ _⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,p,rfl⟩ ⟨g,hg,t,rfl⟩
    exact ⟨f+g, I.add_mem hf hg, at_add o p t, by funext x y; exact piece_add _ _ _ _ _ _⟩
  neg_mem' := by
    rintro _ ⟨f,hf,p,rfl⟩
    refine ⟨0-f, I.sub_mem I.zero_mem hf, at_sub o (at_zero o d _) p, ?_⟩
    funext x y
    change piece d v (0-f.val) x y = -piece d v f.val x y
    rw [piece_sub, piece_zero, zero_sub]

def graded (d : Wt r) : AddSubgroup (Wt r → Block r) where
  carrier := {m | (Function.support m).Finite ∧ ∀ w, m w ∈ values o d ⊤ w}
  zero_mem' := ⟨by simp, fun w => (values o d ⊤ w).zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf,p⟩ ⟨hg,t⟩
    exact ⟨(hf.union hg).subset (Function.support_add _ _), fun w => add_mem (p w) (t w)⟩
  neg_mem' := by
    rintro f ⟨hf,p⟩
    exact ⟨by simpa using hf, fun w => neg_mem (p w)⟩

def pure (v : Wt r) (b : Block r) (hb : b ∈ values o d ⊤ v) : graded o d := by
  classical
  refine ⟨Pi.single v b, (Set.finite_singleton v).subset ?_, ?_⟩
  · intro w h
    by_contra e
    apply h
    rw [Pi.single_eq_of_ne (show w ≠ v from e)]
  · intro w
    by_cases e : w = v
    · subst w; simpa using hb
    · rw [Pi.single_eq_of_ne e]; exact zero_mem _

def project (d : Wt r) (v : Wt r) : graded o d →+ graded o d where
  toFun m := pure o v (m.val v) (m.property.2 v)
  map_zero' := by apply Subtype.ext; funext i; simp [pure]
  map_add' f g := by
    classical
    apply Subtype.ext
    funext i
    by_cases hi : i = v <;> simp [pure, hi]

lemma project_at (v : Wt r) (m : graded o d) (w : Wt r) :
    (project o d v m).val w = if w = v then m.val v else 0 := by
  by_cases e : w = v <;> simp [project, pure, e]

def Realizes (w : Wt r) (f : OA C d) (m : graded o d) : Prop :=
  At o d w f.val ∧ m.val w = piece d w f.val ∧ ∀ v, v ≠ w → m.val v = 0

lemma realizes_exists (w : Wt r) (f : OA C d) (hf : At o d w f.val) :
    ∃ m, Realizes o w f m := by
  classical
  refine ⟨pure o w _ ⟨f, Submodule.mem_top, hf, rfl⟩, hf, ?_, ?_⟩
  · simp [pure]
  · intro v h; simp [pure, h]

lemma project_pure (w : Wt r) (f : OA C d) (m : graded o d) (h : Realizes o w f m) :
    project o d w m = m := by
  apply Subtype.ext
  funext v
  rw [project_at]
  split
  · subst v; rfl
  · exact (h.2.2 _ ‹_›).symm

end IntegralCoordinates.Spectrum


namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)

section Act
variable {A : Type} [Ring A] [Module A (graded o d)]

def Preserves (a : A) : Prop :=
  ∀ (I : Ideal (OA C d)) (m : graded o d), (∀ w, m.val w ∈ values o d I w) →
    ∀ w, (a • m : graded o d).val w ∈ values o d I w

def ActsBy (a : A) (v : Wt r) (f : OA C d) : Prop :=
  At o d v f.val ∧ ∀ (m : graded o d) (w : Wt r),
    (a • m : graded o d).val (v+w) = prod (piece d v f.val) (m.val w)

lemma preserves_of_action (hd : ∀ i, 0 < d i) {a : A} {v : Wt r} {f : OA C d}
    (h : ActsBy o a v f) : Preserves (d := d) o a := by
  intro I m hm z
  obtain ⟨w, rfl⟩ : ∃ w, v+w = z := ⟨z-v, add_sub_cancel _ _⟩
  obtain ⟨g, hg, p, e⟩ := hm w
  refine ⟨f*g, I.mul_mem_left _ hg, at_mul o hd (oa_reg f.property) (oa_reg g.property) h.1 p, ?_⟩
  rw [h.2, ← e]
  exact lead_prod o hd (oa_reg f.property) (oa_reg g.property) h.1 p

lemma preserves_all [Algebra Aq A] {n : ℕ} {g : Fin n → A}
    (hd : ∀ i, 0 < d i) (gen : Algebra.adjoin Aq (Set.range g) = ⊤)
    (hsc : ∀ b, Preserves (d := d) o (algebraMap Aq A b))
    (hgen : ∀ j, ∃ v f, ActsBy (d := d) o (g j) v f) (a : A) : Preserves (d := d) o a := by
  have ha : a ∈ Algebra.adjoin Aq (Set.range g) := by rw [gen]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, rfl⟩ := ha
    obtain ⟨v, f, h⟩ := hgen j
    exact preserves_of_action o hd h
  | algebraMap b => exact hsc b
  | add a b _ _ p q' =>
    intro I m hm w
    rw [add_smul]
    exact (values o d I w).add_mem (p I m hm w) (q' I m hm w)
  | mul a b _ _ p q' =>
    intro I m hm w
    rw [mul_smul]
    exact p I _ (q' I _ hm) w

end Act
end IntegralCoordinates.Spectrum


namespace IntegralCoordinates.Spectrum

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)
variable {A : Type} [Ring A] [Module A (graded o d)]

lemma realizes_ne (w : Wt r) (f : OA C d) (hw : w ∈ weights d f.val)
    (m : graded o d) (e : Realizes o w f m) : m ≠ 0 := by
  rintro rfl
  obtain ⟨x,y,h⟩ := hw
  exact h (congrFun (congrFun e.2.1.symm x) y)

lemma realizes_initial (h : IsFiniteTypeCartan C d) (f : OA C d) (hf : f ≠ 0) :
    ∃ w : Dom r, ∃ m, Realizes o w f m ∧ m ≠ 0 := by
  obtain ⟨w, hw, e⟩ := maximum o h f.property (fun p => hf (Subtype.ext p))
  obtain ⟨m, p⟩ := realizes_exists o w f e
  exact ⟨w, m, p, realizes_ne o w f hw m p⟩

def symbolSystem (h : IsFiniteTypeCartan C d)
    (act : ∀ a : A, Preserves (d := d) o a) :
    Symbols A (OA C d) (graded o d) (Dom r) where
  earlier v w := o.rank v < o.rank w
  wf := wf_dom o
  atLevel w := Realizes o w
  zero w := ⟨at_zero o _ _, by funext x y; exact (piece_zero _ _ _ _).symm, fun _ _ => rfl⟩
  add w f g p q' hf hg := by
    refine ⟨at_add o hf.1 hg.1, ?_, fun v hv => ?_⟩
    · change p.val w + q'.val w = piece _ _ (f.val + g.val)
      rw [hf.2.1, hg.2.1]
      funext x y
      exact (piece_add _ _ _ _ _ _).symm
    · change p.val v + q'.val v = 0
      rw [hf.2.2 _ hv, hg.2.2 _ hv, add_zero]
  sub w f g p hf hg := by
    refine ⟨at_sub o hf.1 hg.1, ?_, fun _ _ => rfl⟩
    change 0 = piece _ _ (f.val-g.val)
    funext x y
    rw [piece_sub, ← hf.2.1, ← hg.2.1, sub_self]; rfl
  exhaustive := realizes_initial o h
  lower i x hx he := by
    obtain ⟨w, hw, e⟩ := maximum o h x.property (fun p => he (Subtype.ext p))
    obtain ⟨m, hm⟩ := realizes_exists o w x e
    refine ⟨w, (hx.1 _ hw).lt_of_ne ?_, m, hm, realizes_ne o w x hw m hm⟩
    intro eq
    have heq := o.injective eq
    rw [heq] at hw
    obtain ⟨u,v,hu⟩ := hw
    exact hu (congrFun (congrFun hx.2.1.symm u) v)
  project i := project o d i
  pure i x u := project_pure o i x u
  multiply j x u hx i a := by
    let I : Ideal (OA C d) := Ideal.span {x}
    have hu (w : Wt r) : u.val w ∈ values o d I w := by
      by_cases he : w = j.val
      · subst w
        exact ⟨x, Ideal.mem_span_singleton_self _, hx.1, hx.2.1.symm⟩
      · rw [hx.2.2 _ he]; exact zero_mem _
    obtain ⟨y, hy, py, ey⟩ := act a I u hu i
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨t, py, by rw [project_at, if_pos rfl, ey], fun v hv => by rw [project_at, if_neg hv]⟩

theorem spectrum_noetherian (h : IsFiniteTypeCartan C d) [Algebra Aq A]
    {n : ℕ} (g : Fin n → A) (m : MonomialOrder.{0,0} (Fin n))
    (hg : Words.Triangular Aq g m) (gen : Algebra.adjoin Aq (Set.range g) = ⊤)
    (hsc : ∀ b, Preserves (d := d) o (algebraMap Aq A b))
    (hgen : ∀ j, ∃ v f, ActsBy (d := d) o (g j) v f)
    (K : Submodule A (graded o d)) (hK : Module.Finite A ((graded o d) ⧸ K))
    (steps : Relation.ReflTransGen
      (fun P Q : Submodule A (graded o d) => Nonempty (Cuts.Step P Q)) K ⊥) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ :=
  filtered g m hg gen (symbolSystem o h (preserves_all o h.2.2.1 gen hsc hgen)) K hK steps

end IntegralCoordinates.Spectrum

namespace IntegralCoordinates

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Fin r → ℤ}
namespace Spectrum
lemma int_bracket (t : Kq) (n : ℕ) : qInt t n = bracket t n := by
  simp [qInt, bracket, inv_pow, div_eq_mul_inv, mul_comm]

lemma int_nonzero (hd : ∀ i, 0 < d i) (i : Fin r) (n : ℕ) : qInt (qi d i) (n+1) ≠ 0 := by
  rw [int_bracket]; exact bracket_ne hd i (by omega)

lemma fact_succ (t : Kq) (n : ℕ) : qFact t (n+1) = qFact t n * qInt t (n+1) :=
  Finset.prod_range_succ _ _

lemma fact_nonzero (hd : ∀ i, 0 < d i) (i : Fin r) (n : ℕ) : qFact (qi d i) n ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun k _ => int_nonzero hd i k

lemma qInt_add (t : Kq) (a b : ℕ) :
    qInt t (a+b) = t^b * qInt t a + (t^a)⁻¹ * qInt t b := by
  simp only [qInt, pow_add, inv_pow, div_eq_mul_inv]
  rw [show t^b * ((t^a - (t^a)⁻¹) * (t - t⁻¹)⁻¹) + (t^a)⁻¹ * ((t^b - (t^b)⁻¹) * (t - t⁻¹)⁻¹) =
    (t^a * t^b - (t^a)⁻¹ * (t^b)⁻¹) * (t - t⁻¹)⁻¹ by ring]

lemma int_inv (t : Kq) (n : ℕ) : qInt t⁻¹ n = qInt t n := by
  simp only [qInt, inv_inv]
  rw [← neg_sub (t^n), ← neg_sub t, neg_div_neg_eq]

section Skew
variable {R : Type} [Ring R] [Algebra Kq R]
variable (D P : R →ₗ[Kq] R) (t : Kq)

def partD (n : ℕ) (x : R) := (qFact t n)⁻¹ • (D ^ n) x

lemma partD_next (ht : ∀ n, qInt t (n+1) ≠ 0) (n : ℕ) (x : R) :
    D (partD D t n x) = qInt t (n+1) • partD D t (n+1) x := by
  unfold partD
  rw [map_smul, smul_smul, fact_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ (ht n), mul_one,
    pow_succ', Module.End.mul_apply]

lemma calc_skew (ht : t ≠ 0) (n : ℕ) (A : ℕ → ℕ → R) :
    qInt t (n+1) • (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), t^(p.1*p.2) • A p.1 p.2) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, t^(p.1*p.2) •
      (((t^2)^p.2 * qInt t (p.1+1)) • A (p.1+1) p.2 + qInt t (p.2+1) • A p.1 (p.2+1)) := by
  have e :
      qInt t (n+1) • (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1), t^(p.1*p.2) • A p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+1),
          (((t^p.2 * qInt t p.1) * t^(p.1*p.2)) • A p.1 p.2 +
          (((t^p.1)⁻¹ * qInt t p.2) * t^(p.1*p.2)) • A p.1 p.2) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, qInt_add t, smul_smul, add_mul, add_smul]
  rw [e, Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ' (f := fun p =>
      (((t^p.1)⁻¹ * qInt t p.2) * t^(p.1*p.2)) • A p.1 p.2)]
  have hz : qInt t 0 = 0 := by simp [qInt]
  simp only [hz, mul_zero, zero_mul, zero_smul, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨a,b⟩ _ => ?_
  simp only [smul_add, smul_smul]
  congr 2
  · rw [Nat.succ_mul, pow_add, ← pow_mul, two_mul, pow_add]
    ring
  · rw [Nat.mul_succ, pow_add]
    have hn := pow_ne_zero a ht
    field_simp

lemma partD_mul (ht : t ≠ 0) (hnt : ∀ n, qInt t (n+1) ≠ 0)
    (deriv : ∀ x y, D (x*y) = D x * y + P x * D y)
    (x y : R) (comm : ∀ a b : ℕ, D ((P ^ b) (partD D t a x)) =
      (t^2)^b • (P ^ b) (D (partD D t a x))) (n : ℕ) :
    partD D t n (x*y) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      t^(p.1*p.2) • ((P ^ p.2) (partD D t p.1 x) * partD D t p.2 y) := by
  induction n with
  | zero => simp [partD, qFact]
  | succ n ih =>
    apply (smul_right_inj (hnt n)).mp
    rw [← partD_next D t hnt, ih,
      calc_skew t ht n (fun a b => (P ^ b) (partD D t a x) * partD D t b y), map_sum]
    refine Finset.sum_congr rfl fun ⟨a,b⟩ _ => ?_
    rw [map_smul, deriv, comm, partD_next D t hnt, partD_next D t hnt,
      map_smul, smul_smul, smul_mul_assoc, mul_smul_comm, pow_succ' P, Module.End.mul_apply]
end Skew
variable {f g : Dual r}
def tr (b : Bool) (a : T r) : Dual r →ₗ[Kq] Dual r where
  toFun f := WithConv.toConv
    (f.ofConv.comp (if b then LinearMap.mulRight Kq a else LinearMap.mulLeft Kq a))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tr_l (a : T r) (f : Dual r) (x : T r) : (tr false a f).ofConv x = f.ofConv (a*x) := rfl
lemma tr_r (a : T r) (f : Dual r) (x : T r) : (tr true a f).ofConv x = f.ofConv (x*a) := rfl

lemma tr_pow (b : Bool) (a : T r) (n : ℕ) :
    (tr b a)^n = tr b (a^n) := by
  induction n with
  | zero =>
    apply LinearMap.ext
    intro f
    apply WithConv.ext
    ext x
    change f.ofConv x = _
    cases b <;> simp only [tr_l, tr_r, pow_zero, one_mul, mul_one]
  | succ n ih =>
    rw [pow_succ', ih, pow_succ]
    apply LinearMap.ext
    intro f
    apply WithConv.ext
    ext x
    cases b <;> simp only [Module.End.mul_apply, tr_l, tr_r, mul_assoc]
    rw [← pow_succ', pow_succ]

lemma tr_smul (b : Bool) (a : T r) (z : Kq) (f : Dual r) :
    tr b (z • a) f = z • tr b a f := by
  apply WithConv.ext
  ext x
  cases b <;> simp only [tr_l, tr_r, smul_mul_assoc, mul_smul_comm, map_smul,
    WithConv.ofConv_smul, LinearMap.smul_apply]

lemma tr_trans (b : Bool) (a : T r) (f : Dual r) (x y : T r) :
    trans (tr b a f) x y =
    if b then trans f x (y*a) else trans f (a*x) y := by
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] <;> apply WithConv.ext <;>
    ext z <;> simp only [trans_apply, tr_l, tr_r, mul_assoc]

lemma laws_tr (b : Bool) (a : T r) (h : AllLaws C d f) : AllLaws C d (tr b a f) := by
  intro x y
  rw [tr_trans]
  split <;> apply h

lemma tr_mul_E (b : Bool) (i : Fin r) (f g : Dual r) :
    tr b (gE i) (f*g) = tr b (gE i) f * g + tr b (gK i) f * tr b (gE i) g := by
  have eq (f g : Dual r) (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  apply WithConv.ext
  ext z
  cases b <;>
    simp only [tr_l, tr_r, WithConv.ofConv_add, LinearMap.add_apply, eq, map_mul, comul_E] <;>
    generalize comulT r z = w <;> induction w using TensorProduct.induction_on
  all_goals simp_all only [add_mul, mul_add, zero_mul, mul_zero, map_add, map_zero,
    Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, tr_l, tr_r, one_mul, mul_one, add_zero]
  all_goals
    first | solve | abel1 | (rename_i p q' hp hq; linear_combination hp + hq)

def parameter (d : Wt r) (b : Bool) (i : Fin r) := if b then (qi d i)⁻¹ else qi d i

lemma tr_comm (hc : ∀ i, C i i = 2) (b : Bool) (i : Fin r) (h : AllLaws C d f) :
    tr b (gE i) (tr b (gK i) f) =
      parameter d b i ^ 2 • tr b (gK i) (tr b (gE i) f) := by
  have eq : q ^ (d i * C i i) = qi d i ^ 2 := by rw [hc, zpow_mul, zpow_ofNat]; rfl
  apply WithConv.ext
  ext x
  cases b
  · have e := (h 1 x).ke i i
    simpa only [tr_l, trans_apply, one_mul, WithConv.ofConv_smul, LinearMap.smul_apply,
      smul_eq_mul, parameter, Bool.false_eq_true, if_false, mul_assoc, eq] using e
  · have e := (h x 1).ke i i
    simp only [tr_r, trans_apply, mul_one, WithConv.ofConv_smul, LinearMap.smul_apply,
      parameter, if_true, inv_pow, mul_assoc, eq] at e ⊢
    exact ((inv_smul_eq_iff₀ (pow_ne_zero _ (qi_ne d i))).mpr e).symm

lemma tr_comm_pow (hc : ∀ i, C i i = 2) (b : Bool) (i : Fin r) (h : AllLaws C d f) (n : ℕ) :
    tr b (gE i) ((tr b (gK i) ^ n) f) =
      (parameter d b i ^ 2)^n • (tr b (gK i) ^ n) (tr b (gE i) f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : AllLaws C d ((tr b (gK i) ^ n) f) := by
      rw [tr_pow]; exact laws_tr b _ h
    rw [pow_succ' (tr _ _), Module.End.mul_apply, tr_comm hc b i ht, ih, map_smul, smul_smul,
      pow_succ' (parameter d b i ^ 2), Module.End.mul_apply]

lemma param_ne (d : Wt r) (b : Bool) (i : Fin r) : parameter d b i ≠ 0 := by
  unfold parameter
  split
  · exact inv_ne_zero (qi_ne d i)
  · exact qi_ne d i

lemma param_int (d : Wt r) (b : Bool) (i : Fin r) (n : ℕ) :
    qInt (parameter d b i) n = qInt (qi d i) n := by
  unfold parameter
  split
  · exact int_inv _ _
  · rfl

def divT (d : Wt r) (a : T r) (i : Fin r) (n : ℕ) : T r := (qFact (qi d i) n)⁻¹ • (a^n)

lemma divT_part (d : Wt r) (b : Bool) (i : Fin r) (n : ℕ) (f : Dual r) :
    partD (tr b (gE i)) (parameter d b i) n f = tr b (divT d (gE i) i n) f := by
  simp only [partD, divT, tr_pow, tr_smul, qFact, param_int]

lemma divT_E_mul (hc : IsFiniteTypeCartan C d) (b : Bool) (i : Fin r)
    (hf : f ∈ OA C d) (g : Dual r) (n : ℕ) :
    tr b (divT d (gE i) i n) (f*g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      parameter d b i ^ (p.1 * p.2) •
        (tr b (gK i ^ p.2) (tr b (divT d (gE i) i p.1) f) * tr b (divT d (gE i) i p.2) g) := by
  have nn (k : ℕ) : qInt (parameter d b i) (k+1) ≠ 0 := by
    rw [param_int]; exact int_nonzero hc.2.2.1 i k
  have law (k : ℕ) : AllLaws C d (partD (tr b (gE i)) (parameter d b i) k f) := by
    rw [divT_part]
    exact laws_tr b _ (oa_laws hf)
  simpa only [divT_part, tr_pow] using partD_mul (tr b (gE i)) (tr b (gK i)) (parameter d b i)
    (param_ne d b i) nn (tr_mul_E b i) f g (fun a k => tr_comm_pow hc.1 b i (law a) k) n

def pre (b : Bool) (a : Uq C d) (u : Uq C d →ₗ[Kq] Kq) :=
  u.comp (if b then LinearMap.mulRight Kq a else LinearMap.mulLeft Kq a)

lemma pre_Oq (b : Bool) (a : Uq C d) {u : Uq C d →ₗ[Kq] Kq} (h : u ∈ Oq C d) :
    pre b a u ∈ Oq C d := by
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨n, ρ, i, j, ht, hi, rfl⟩ := hu
    cases b
    · have e : pre false a (matCoeff ρ i j) = ∑ k, ρ a i k • matCoeff ρ k j := by
        ext z
        change ρ (a*z) i j = _
        simp only [map_mul, Matrix.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, matCoeff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [e]
      exact Submodule.sum_mem _ fun k _ => (Oq C d).smul_mem _
        (Submodule.subset_span ⟨n, ρ, k, j, ht, hi, rfl⟩)
    · have e : pre true a (matCoeff ρ i j) = ∑ k, ρ a k j • matCoeff ρ i k := by
        ext z
        change ρ (z*a) i j = _
        simp only [map_mul, Matrix.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, matCoeff, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]
      exact Submodule.sum_mem _ fun k _ => (Oq C d).smul_mem _
        (Submodule.subset_span ⟨n, ρ, i, k, ht, hi, rfl⟩)
  | zero => exact (Oq C d).zero_mem
  | add _ _ _ _ p q' => exact (Oq C d).add_mem p q'
  | smul z _ _ p => exact (Oq C d).smul_mem z p

lemma tr_generator (b : Bool) (a : T r) (ha : mkU C d a ∈ UA C d)
    {u : Uq C d →ₗ[Kq] Kq} (hu : u ∈ Oq C d) (hi : ∀ v ∈ UA C d, u v ∈ Aq) :
    tr b a (toConvT C d u) ∈ OA C d := by
  refine Subring.subset_closure ⟨_, pre_Oq b (mkU C d a) hu, ?_, ?_⟩
  · intro v hv
    cases b
    · exact hi _ (mul_mem ha hv)
    · exact hi _ (mul_mem hv ha)
  · apply WithConv.ext
    ext x
    cases b
    · exact congrArg u (map_mul (mkU C d) a x)
    · exact congrArg u (map_mul (mkU C d) x a)


lemma tr_K_mul (b : Bool) (i : Fin r) (f g : Dual r) :
    tr b (gK i) (f*g) = tr b (gK i) f * tr b (gK i) g := by
  have eq (f g : Dual r) (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  apply WithConv.ext
  ext z
  cases b <;> simp only [tr_l, tr_r, eq, map_mul, comul_K] <;>
    generalize comulT r z = w <;> induction w using TensorProduct.induction_on
  all_goals simp_all only [add_mul, mul_add, zero_mul, mul_zero, map_add, map_zero,
    Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, tr_l, tr_r]

end Spectrum

namespace Spectrum
variable {f g : Dual r}

lemma oa_scalar {z : Kq} (hz : z ∈ Aq) (h : f ∈ OA C d) : z • f ∈ OA C d := by
  rw [Algebra.smul_def]
  exact (OA C d).mul_mem (scalars_mem C d ⟨z, hz⟩) h

lemma tr_unit {a : T r} (ha : mkU C d a ∈ UA C d) (b : Bool) :
    tr b a 1 ∈ OA C d := by
  have e : toConvT C d (epsU C d).toLinearMap = 1 := by
    apply WithConv.ext
    ext x
    exact epsU_mk _
  rw [← e]
  exact tr_generator b a ha (eps_mem C d) (fun _ => eps_integral)

lemma tr_K (b : Bool) (i : Fin r) (hf : f ∈ OA C d) : tr b (gK i) f ∈ OA C d := by
  have hK : mkU C d (gK i) ∈ UA C d := Subring.subset_closure (.inl (.inr ⟨i, rfl⟩))
  unfold OA at hf
  induction hf using Subring.closure_induction with
  | mem f h =>
    obtain ⟨u, hu, hi, rfl⟩ := h
    exact tr_generator b _ hK hu hi
  | zero => rw [map_zero]; exact zero_mem _
  | one => exact tr_unit hK b
  | add _ _ _ _ h k => rw [map_add]; exact add_mem h k
  | neg _ _ h => rw [map_neg]; exact neg_mem h
  | mul _ _ _ _ h k => rw [tr_K_mul]; exact mul_mem h k

lemma tr_K_pow (b : Bool) (i : Fin r) (n : ℕ) (hf : f ∈ OA C d) :
    tr b (gK i ^ n) f ∈ OA C d := by
  rw [← tr_pow]
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact tr_K b i ih

lemma q_mem (z : ℤ) : q^z ∈ Aq := by
  have h : q ∈ Aq := Subring.subset_closure (Set.mem_insert _ _)
  have k : q⁻¹ ∈ Aq := Subring.subset_closure (Set.mem_insert_of_mem _ rfl)
  cases z with
  | ofNat n => simpa using Aq.pow_mem h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact Aq.pow_mem k _

lemma param_mem (d : Wt r) (b : Bool) (i : Fin r) : parameter d b i ∈ Aq := by
  cases b
  · exact q_mem _
  · exact (show (q ^ d i)⁻¹ ∈ Aq by rw [← zpow_neg]; exact q_mem _)

lemma tr_divE (hc : IsFiniteTypeCartan C d) (b : Bool) (i : Fin r) (n : ℕ)
    (hf : f ∈ OA C d) : tr b (divT d (gE i) i n) f ∈ OA C d := by
  have he (n : ℕ) : mkU C d (divT d (gE i) i n) ∈ UA C d := by
    rw [divT, map_smul, map_pow]
    exact Subring.subset_closure (.inl (.inl (.inl (.inr ⟨(i,n), rfl⟩))))
  unfold OA at hf
  induction hf using Subring.closure_induction generalizing n with
  | mem f h =>
    obtain ⟨u, hu, hi, rfl⟩ := h
    exact tr_generator b _ (he n) hu hi
  | zero => rw [map_zero]; exact zero_mem _
  | one => exact tr_unit (he _) b
  | add _ _ _ _ h k => rw [map_add]; exact add_mem (h n) (k n)
  | neg _ _ h => rw [map_neg]; exact neg_mem (h n)
  | mul x y hx _ h k =>
    rw [divT_E_mul hc b i hx]
    exact Subring.sum_mem _ fun p _ => oa_scalar (Aq.pow_mem (param_mem d b i) _)
      (mul_mem (tr_K_pow b i _ (h _)) (k _))

lemma tr_sw (b : Bool) (a : T r) (f : Dual r) :
    sw (tr b a (sw f)) = tr b (swapT r a) f := by
  apply WithConv.ext
  ext x
  cases b <;> simp only [sw, WithConv.ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    tr_l, tr_r, map_mul, swapT_sq]

lemma tr_divF (hc : IsFiniteTypeCartan C d) (b : Bool) (i : Fin r) (n : ℕ)
    (hf : f ∈ OA C d) : tr b (divT d (gF i) i n) f ∈ OA C d := by
  have h := sw_mem (tr_divE hc b i n (sw_mem hf))
  rwa [tr_sw, divT, map_smul, map_pow, swE] at h

lemma tr_I (b : Bool) (i : Fin r) (hf : f ∈ OA C d) : tr b (gKinv i) f ∈ OA C d := by
  have h := sw_mem (tr_K b i (sw_mem hf))
  rwa [tr_sw, swK] at h

end Spectrum
end IntegralCoordinates

namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f : Dual r}

lemma eval_at_one (hf : f ∈ OA C d) : f.ofConv 1 ∈ Aq := by
  unfold OA at hf
  induction hf using Subring.closure_induction with
  | mem f h =>
    obtain ⟨u, _, hu, rfl⟩ := h
    change u (mkU C d 1) ∈ _
    rw [map_one]; exact hu _ (one_mem _)
  | zero => exact Aq.zero_mem
  | one =>
    change counitT r 1 ∈ _
    rw [map_one]; exact Aq.one_mem
  | add _ _ _ _ h k => exact Aq.add_mem h k
  | neg _ _ h => exact Aq.neg_mem h
  | mul f g _ _ h k =>
    change pair f g (comulT r 1) ∈ _
    rw [map_one, Algebra.TensorProduct.one_def, pair_tmul]
    exact Aq.mul_mem h k

lemma tr_piece_left (d w : Wt r) (a : T r) (f : Dual r) (x y : T r) :
    piece d w (tr false a f) x y = piece d w f (a*x) y := by
  unfold piece
  apply congrArg (fun v => coeffs d v w)
  funext z
  simp only [series, tr_l, mul_assoc]

lemma tr_piece_right (d w : Wt r) (a : T r) (f : Dual r) (x y : T r) :
    piece d w (tr true a f) x y = piece d w f x (y*a) := by
  unfold piece
  apply congrArg (fun v => coeffs d v w)
  funext z
  simp only [series, tr_r, mul_assoc]

lemma tr_smaller (d : Wt r) (b : Bool) (a : T r) (f : Dual r) :
    weights d (tr b a f) ⊆ weights d f := by
  rintro w ⟨x,y,h⟩
  cases b
  · rw [tr_piece_left] at h
    exact ⟨_,_,h⟩
  · rw [tr_piece_right] at h
    exact ⟨_,_,h⟩

lemma weight_sum (hd : ∀ i, 0 < d i) (h : Regular d f)
    {s : Finset (Wt r)} (hs : weights d f ⊆ (s : Set (Wt r))) (x y : T r) :
    ∑ w ∈ s, piece d w f x y = f.ofConv (x*y) := by
  have hz : coeffs d (series f x y) ∈ Finsupp.supported Kq Kq (↑s : Set (Wt r)) :=
    fun w hw => hs ⟨x,y,Finsupp.mem_support_iff.mp hw⟩
  have e := recover hd (mem_band hd h x y)
  rw [Finsupp.linearCombination_apply_of_mem_supported _ hz] at e
  simpa only [piece, Finset.sum_apply, Pi.smul_apply, charFn, map_one, smul_eq_mul, mul_one,
    series] using congrFun e 1

def chooseQ (t : Kq) (z : ℤ) (n : ℕ) :=
  (∏ j ∈ Finset.range n, bracket t (z - j)) / qFact t n

@[simp] lemma chooseQ_zero (t : Kq) (z : ℤ) : chooseQ t z 0 = 1 := by
  simp [chooseQ, qFact]

lemma chooseQ_right (hd : ∀ j, 0 < d j) (i : Fin r) (z : ℤ) (n : ℕ) :
    qInt (qi d i) (n+1) * chooseQ (qi d i) z (n+1) =
    bracket (qi d i) (z-n) * chooseQ (qi d i) z n := by
  have hn := int_nonzero hd i n
  unfold chooseQ
  rw [fact_succ, Finset.prod_range_succ]
  field_simp

lemma chooseQ_both (hd : ∀ j, 0 < d j) (i : Fin r) (z : ℤ) (n : ℕ) :
    qInt (qi d i) (n+1) * chooseQ (qi d i) (z+1) (n+1) =
    bracket (qi d i) (z+1) * chooseQ (qi d i) z n := by
  have hn := int_nonzero hd i n
  unfold chooseQ
  rw [fact_succ, Finset.prod_range_succ']
  simp only [Nat.cast_succ, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]
  field_simp

lemma bracket_split (t : Kq) (ht : t ≠ 0) (z n : ℤ) :
    bracket t z = t ^ (-n) * bracket t (z-n) + t ^ (z-n) * bracket t n := by
  unfold bracket
  rw [zpow_neg, zpow_sub₀ ht]
  field_simp
  ring

lemma chooseQ_pascal (hd : ∀ j, 0 < d j) (i : Fin r) (z : ℤ) (n : ℕ) :
    chooseQ (qi d i) (z+1) (n+1) =
      qi d i ^ (-(n+1 : ℤ)) * chooseQ (qi d i) z (n+1) +
      qi d i ^ (z - n) * chooseQ (qi d i) z n := by
  apply mul_left_cancel₀ (int_nonzero hd i n)
  rw [chooseQ_both hd, mul_add, mul_left_comm, chooseQ_right hd,
    mul_left_comm (qInt _ _) (_ ^ (_ : ℤ)), int_bracket, Nat.cast_succ,
    bracket_split _ (qi_ne d i) (z+1) (n+1), add_sub_add_right_eq_sub]
  ring

lemma bracket_cross (t : Kq) (ht : t ≠ 0) (a k j : ℤ) :
    bracket t a * bracket t (k-j) = bracket t (a-(j+1)) * bracket t (k+1) +
      bracket t (k+1-a) * bracket t (j+1) := by
  unfold bracket
  simp only [zpow_sub₀ ht, zpow_add₀ ht, zpow_one]
  field_simp
  ring

lemma chooseQ_cross (hd : ∀ j, 0 < d j) (i : Fin r) (k a : ℤ) (j : ℕ) :
    bracket (qi d i) a * chooseQ (qi d i) k (j+1) =
    bracket (qi d i) (a-(j+1)) * chooseQ (qi d i) (k+1) (j+1) +
      bracket (qi d i) (k+1-a) * chooseQ (qi d i) k j := by
  apply mul_left_cancel₀ (int_nonzero hd i j)
  rw [mul_left_comm, chooseQ_right hd, mul_add, mul_left_comm (qInt _ _) (bracket _ _),
    chooseQ_both hd, int_bracket, Nat.cast_succ, ← mul_assoc,
    bracket_cross _ (qi_ne d i)]
  ring

lemma chooseQ_merge (hd : ∀ j, 0 < d j) (i : Fin r) (k : ℤ) (a : ℕ) (u : ℕ → Kq) :
    qInt (qi d i) (a+1) * (∑ j ∈ Finset.range (a+2), chooseQ (qi d i) k j * u j) =
    (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (k+1) j *
        (qInt (qi d i) (a+1-j) * u j)) +
    bracket (qi d i) (k-a) * (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) k j * u (j+1)) := by
  have hh : (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (k+1) j *
        (qInt (qi d i) (a+1-j) * u j)) =
      ∑ j ∈ Finset.range (a+2), chooseQ (qi d i) (k+1) j *
        (qInt (qi d i) (a+1-j) * u j) := by
    rw [Finset.sum_range_succ _ (a+1)]
    simp [qInt]
  rw [hh, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ' _ (a+1)]
  simp only [chooseQ_zero, one_mul, Nat.sub_zero]
  rw [add_right_comm _ (qInt _ _ * _) _, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [← mul_assoc, int_bracket, Nat.cast_succ, chooseQ_cross hd, int_bracket, Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  ring

lemma chooseQ_diag (hd : ∀ j, 0 < d j) (i : Fin r) (n : ℕ) :
    chooseQ (qi d i) (n : ℤ) n = 1 := by
  induction n with
  | zero => exact chooseQ_zero _ _
  | succ n ih =>
    apply mul_left_cancel₀ (int_nonzero hd i n)
    rw [Nat.cast_succ, chooseQ_both hd, ih, int_bracket, Nat.cast_succ]

lemma chooseQ_lt (t : Kq) (z : ℤ) (n : ℕ) (hz : 0 ≤ z) (hn : z < n) :
    chooseQ t z n = 0 := by
  unfold chooseQ
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr (show z.toNat < n by omega))
    (by simp [Int.toNat_of_nonneg hz, bracket]), zero_div]

lemma qi_mem (d : Wt r) (i : Fin r) (z : ℤ) : qi d i ^ z ∈ Aq := by
  rw [qi, ← zpow_mul]
  exact q_mem _

lemma chooseQ_mem (hd : ∀ j, 0 < d j) (i : Fin r) (z : ℤ) (n : ℕ) :
    chooseQ (qi d i) z n ∈ Aq := by
  induction n generalizing z with
  | zero => rw [chooseQ_zero]; exact Aq.one_mem
  | succ n ih =>
    induction z using Int.induction_on with
    | zero => rw [chooseQ_lt _ _ _ le_rfl (by omega)]; exact Aq.zero_mem
    | succ k hk =>
      rw [chooseQ_pascal hd]
      exact Aq.add_mem (Aq.mul_mem (qi_mem d i _) hk) (Aq.mul_mem (qi_mem d i _) (ih _))
    | pred k hk =>
      have e := chooseQ_pascal hd i (-(k:ℤ)-1) n
      rw [sub_add_cancel] at e
      have h := Aq.sub_mem hk (Aq.mul_mem (qi_mem d i (-(k:ℤ)-1-n)) (ih (-(k:ℤ)-1)))
      rw [e, add_sub_cancel_right] at h
      have g := Aq.mul_mem (qi_mem d i (n+1)) h
      rwa [← mul_assoc, ← zpow_add₀ (qi_ne d i), add_neg_cancel, zpow_zero, one_mul] at g


lemma piece_smulR (d w : Wt r) (f : Dual r) (x y : T r) (z : Kq) :
    piece d w f x (z • y) = z * piece d w f x y := by
  have e : series f x (z • y) = z • series f x y := by
    funext a
    simp only [series, mul_smul_comm, map_smul, Pi.smul_apply]
  rw [piece, e, map_smul, Finsupp.smul_apply, smul_eq_mul, piece]

lemma piece_smulL (d w : Wt r) (f : Dual r) (x y : T r) (z : Kq) :
    piece d w f (z • x) y = z * piece d w f x y := by
  have e : series f (z • x) y = z • series f x y := by
    funext a
    simp only [series, smul_mul_assoc, map_smul, Pi.smul_apply]
  rw [piece, e, map_smul, Finsupp.smul_apply, smul_eq_mul, piece]

lemma piece_E_F_pow (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (n : ℕ) :
    piece d w f x (gE i * (gF i ^ (n+1) * y)) =
      piece d w f x (gF i ^ (n+1) * (gE i*y)) +
      qInt (qi d i) (n+1) * bracket (qi d i) (w i + n) * piece d w f x (gF i ^ n * y) := by
  have hd := hc.2.2.1
  induction n generalizing w x with
  | zero =>
    have h := int_nonzero hd i 0
    have e : qInt (qi d i) 1 = 1 := by
      simp only [Nat.zero_add, qInt, pow_one] at h ⊢
      apply div_self
      intro he
      rw [he, div_zero] at h
      contradiction
    simp only [pow_one, pow_zero, one_mul, Nat.cast_zero, add_zero, zero_add, e]
    exact sub_eq_iff_eq_add'.mp (piece_EF hd hf w x y i)
  | succ n ih =>
    have e := bracket_step (qi d i) (qi_ne d i) (n+1) (w i + 2*(n+1))
    rw [show w i + 2*(n+1) - (n+1) = w i + ↑(n+1 : ℕ) by omega,
      show w i + 2*(n+1) - (n+1-1) = (w+alpha C i) i + n by
        simp only [Pi.add_apply, alpha, hc.1]; omega, add_sub_cancel_right] at e
    rw [pow_succ' _ (n+1), mul_assoc, mul_assoc, sub_eq_iff_eq_add'.mp (piece_EF hd hf w x _ i),
      piece_F hd hf, ih, ← piece_F hd hf, ← piece_F hd hf, ← mul_assoc (gF i) (gF i ^ n),
      ← pow_succ', int_bracket, int_bracket] 
    simp only [Nat.cast_succ] at e ⊢
    rw [e]
    ring

lemma piece_E_divF (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (n : ℕ) :
    piece d w f x (gE i * (divT d (gF i) i (n+1) * y)) =
      piece d w f x (divT d (gF i) i (n+1) * (gE i*y)) +
      bracket (qi d i) (w i + n) * piece d w f x (divT d (gF i) i n * y) := by
  simp only [divT, smul_mul_assoc, mul_smul_comm, piece_smulR, piece_E_F_pow hc hf]
  have h := int_nonzero hc.2.2.1 i n
  have h' := fact_nonzero hc.2.2.1 i n
  rw [fact_succ]
  field_simp

lemma piece_divE (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (n : ℕ) :
    piece d w f x (divT d (gE i) i n * y) =
      piece d (w - n • alpha C i) f (x * divT d (gE i) i n) y := by
  simp only [divT, smul_mul_assoc, mul_smul_comm, piece_smulR, piece_smulL]
  congr 1
  induction n generalizing w x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, piece_E hc.2.2.1 hf, ih, mul_assoc, succ_nsmul, add_comm (_ • _),
      ← sub_sub]

lemma piece_divF (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (n : ℕ) :
    piece d w f x (divT d (gF i) i n * y) =
      piece d (w + n • alpha C i) f (x * divT d (gF i) i n) y := by
  simp only [divT, smul_mul_assoc, mul_smul_comm, piece_smulR, piece_smulL]
  congr 1
  induction n generalizing w x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, piece_F hc.2.2.1 hf, ih, mul_assoc, succ_nsmul, add_comm (_ • _),
      add_assoc]

lemma divT_next (hd : ∀ j, 0 < d j) (u : T r) (i : Fin r) (n : ℕ) :
    divT d u i n * u = qInt (qi d i) (n+1) • divT d u i (n+1) := by
  rw [divT, divT, smul_mul_assoc, ← pow_succ, smul_smul, fact_succ, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ (int_nonzero hd i n), one_mul]

@[simp] lemma divT_zero (d : Wt r) (u : T r) (i : Fin r) : divT d u i 0 = 1 := by
  simp [divT, qFact]

lemma div_step (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (a b : ℕ) :
    qInt (qi d i) (a+1) *
    piece d w f x (divT d (gE i) i (a+1) * (divT d (gF i) i (b+1) * y)) =
    piece d w f x (divT d (gE i) i a * (divT d (gF i) i (b+1) * (gE i * y))) +
    bracket (qi d i) (w i - 2*a + b) *
      piece d w f x (divT d (gE i) i a * (divT d (gF i) i b * y)) := by
  rw [← piece_smulR, ← smul_mul_assoc, ← divT_next hc.2.2.1, mul_assoc,
    piece_divE hc hf, piece_E_divF hc hf, ← piece_divE hc hf, ← piece_divE hc hf]
  simp [alpha, hc.1, mul_comm]

lemma piece_divEF (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r)
    (x y : T r) (i : Fin r) (a b : ℕ) (hab : a ≤ b) :
    piece d w f x (divT d (gE i) i a * (divT d (gF i) i b * y)) =
    ∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (w i + b - a) j *
      piece d w f x (divT d (gF i) i (b-j) * (divT d (gE i) i (a-j) * y)) := by
  induction a generalizing b y with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have hd := hc.2.2.1
      apply mul_left_cancel₀ (int_nonzero hd i a)
      rw [div_step hc hf, ih _ (b+1) (by omega), ih _ b (by omega)]
      have h := chooseQ_merge hd i (w i+b-a) a (fun j =>
        piece d w f x (divT d (gF i) i (b+1-j) * (divT d (gE i) i (a+1-j) * y)))
      rw [Nat.cast_succ, Nat.cast_succ, show w i + (↑b+1) - (↑a+1) = w i+↑b-↑a by omega, h]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [← mul_assoc (divT _ (gE i) _ _), divT_next hd, smul_mul_assoc, mul_smul_comm,
          piece_smulR, show a+1-j = a-j+1 by omega, show w i + (↑b+1) - ↑a = w i+↑b-↑a+1 by omega]
      · rw [show w i-2*↑a+↑b = w i+↑b-↑a-↑a by omega]
        simp only [Nat.add_sub_add_right]


def Diagonal (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (p : Wt r → Kq) : Prop :=
  ∀ f ∈ OA C d, ∃ g ∈ OA C d, ∀ w y, piece d w g 1 y = p w * piece d w f 1 y

lemma Diagonal.one : Diagonal C d (fun _ => 1) :=
  fun f hf => ⟨f, hf, fun _ _ => (one_mul _).symm⟩

lemma Diagonal.mul {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w * s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hs f hf
  obtain ⟨u,hu,eu⟩ := hp g hg
  exact ⟨u,hu,fun w y => by rw [eu, eg, mul_assoc]⟩

lemma Diagonal.add {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w + s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hp f hf
  obtain ⟨u,hu,eu⟩ := hs f hf
  exact ⟨g+u,add_mem hg hu,fun w y => by rw [piece_add, eg, eu, add_mul]⟩

lemma Diagonal.sub {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w - s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hp f hf
  obtain ⟨u,hu,eu⟩ := hs f hf
  exact ⟨g-u,sub_mem hg hu,fun w y => by rw [piece_sub, eg, eu, sub_mul]⟩

lemma piece_sum {ι : Type} (d w : Wt r) (s : Finset ι) (h : ι → Dual r) (x y : T r) :
    piece d w (∑ j ∈ s, h j) x y = ∑ j ∈ s, piece d w (h j) x y := by
  classical
  induction s using Finset.induction with
  | empty => simp [piece_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, piece_add, ih, Finset.sum_insert ha]


lemma diagonal_choose (hc : IsFiniteTypeCartan C d) (i : Fin r) (n : ℕ) :
    Diagonal C d (fun w => chooseQ (qi d i) (w i) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf
    let E := fun m => divT d (gE i) i m
    let F := fun m => divT d (gF i) i m
    have low (j : ℕ) (hj : j < n) :
        ∃ g ∈ OA C d, ∀ w y, piece d w g 1 y = chooseQ (qi d i) (w i) j *
          piece d w f 1 (F (n-j) * (E (n-j) * y)) := by
      obtain ⟨g,hg,eg⟩ := ih j hj f hf
      refine ⟨_, tr_divE hc false i (n-j) (tr_divF hc false i (n-j) hg), fun w y => ?_⟩
      rw [tr_piece_left, tr_piece_left, mul_one, ← one_mul (divT _ (gF i) i (n-j)),
        ← add_sub_cancel_right w ((n-j) • alpha C i), ← piece_divE hc hg, ← piece_divF hc hg, eg,
        add_sub_cancel_right]
    choose! g hg eg using low
    have sum_mem := Subring.sum_mem (OA C d) (t := Finset.range n)
      (f := g) fun j hj => hg j (Finset.mem_range.mp hj)
    refine ⟨_, sub_mem (tr_divF hc false i n (tr_divE hc false i n hf)) sum_mem, fun w y => ?_⟩
    rw [piece_sub, tr_piece_left, tr_piece_left, mul_one, ← one_mul (divT _ (gE i) i n),
      ← sub_add_cancel w (n • alpha C i), ← piece_divF hc hf, ← piece_divE hc hf,
      sub_add_cancel, piece_divEF hc hf _ _ _ _ _ _ le_rfl, add_sub_cancel_right, piece_sum,
      Finset.sum_range_succ]
    simp only [tsub_self, divT_zero, one_mul]
    rw [add_sub_right_comm, sub_eq_zero.mpr (Finset.sum_congr rfl fun j hj =>
      (eg j (Finset.mem_range.mp hj) w y).symm), zero_add]

lemma Diagonal.const {a : Kq} (ha : a ∈ Aq) : Diagonal C d (fun _ => a) := by
  intro f hf
  refine ⟨_, oa_scalar ha hf, fun w y => ?_⟩
  have e : series (a • f) 1 y = a • series f 1 y := rfl
  rw [piece, e, map_smul, Finsupp.smul_apply, smul_eq_mul, piece]

lemma Diagonal.coord (hc : IsFiniteTypeCartan C d) (i : Fin r) :
    Diagonal C d (fun w => qi d i ^ w i) := by
  intro f hf
  refine ⟨_, tr_K false i hf, fun w y => ?_⟩
  rw [tr_piece_left, mul_one, ← one_mul (gK i)]
  have h : piece d w f (1*gK i) y = piece d w f 1 (gK i * y) := by
    unfold piece
    rw [commute_tor (v := 0) (d := d) (by
      intro a b j
      simpa only [Pi.zero_apply, zpow_zero, one_mul] using (oa_laws hf a b).kk j i),
      char_zero, one_mul, one_mul]
  rw [h, piece_K hc.2.2.1 (oa_reg hf)]


lemma diagonal_shift (hc : IsFiniteTypeCartan C d) (i : Fin r) (l n : ℕ) :
    Diagonal C d (fun w => chooseQ (qi d i) (w i + l) n) := by
  induction l generalizing n with
  | zero => simpa only [Nat.cast_zero, add_zero] using diagonal_choose hc i n
  | succ l ih =>
    cases n with
    | zero => simp only [chooseQ_zero]; exact Diagonal.one
    | succ n =>
      have a := Diagonal.const (C := C) (d := d) (qi_mem d i (-(n+1:ℤ)))
      have b := Diagonal.const (C := C) (d := d) (qi_mem d i (l-(n:ℤ)))
      have h := (a.mul (ih (n+1))).add (((Diagonal.coord hc i).mul b).mul (ih n))
      convert h using 1
      funext w
      rw [Nat.cast_succ, ← add_assoc, chooseQ_pascal hc.2.2.1,
        ← zpow_add₀ (qi_ne d i), add_sub_assoc]

lemma diagonal_lt (hc : IsFiniteTypeCartan C d) {v w : Wt r} (i : Fin r) (hlt : v i < w i) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ p v = 0 := by
  let k := (-v i).toNat
  let n := (w i + k).toNat
  refine ⟨_, diagonal_shift hc i k n, ?_, chooseQ_lt _ _ _ (by unfold k; omega) (by unfold n k; omega)⟩
  rw [show w i + k = (n : ℤ) by unfold n k; omega]
  exact chooseQ_diag hc.2.2.1 _ _

lemma diagonal_sep (hc : IsFiniteTypeCartan C d) {v w : Wt r} (hne : v ≠ w) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ p v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hi with h|h
  · exact diagonal_lt hc i h
  · obtain ⟨p,hp,ev,ew⟩ := diagonal_lt hc i h
    exact ⟨_, Diagonal.one.sub hp, by rw [ew, sub_zero], by rw [ev, sub_self]⟩

lemma diagonal_fin (hc : IsFiniteTypeCartan C d) (w : Wt r) (s : Finset (Wt r)) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ ∀ v ∈ s, v ≠ w → p v = 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨_, Diagonal.one, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p,hp,ew,es⟩ := ih
    by_cases haw : a = w
    · subst a
      exact ⟨p,hp,ew,fun v hv h => es v ((Finset.mem_insert.mp hv).resolve_left h) h⟩
    obtain ⟨u,hu,uw,ua⟩ := diagonal_sep hc haw
    refine ⟨_,hp.mul hu,by rw [ew,uw,one_mul],fun v hv h => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [ua,mul_zero]
    · rw [es v hv h,zero_mul]

lemma weight_proj (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r) :
    ∃ g ∈ OA C d, ∀ y, g.ofConv y = piece d w f 1 y := by
  classical
  have hd := hc.2.2.1
  let s := (weights_finite hd (oa_reg hf)).toFinset
  obtain ⟨p,hp,ew,es⟩ := diagonal_fin hc w s
  obtain ⟨g,hg,eg⟩ := hp f hf
  refine ⟨g,hg,fun y => ?_⟩
  let t := insert w (weights_finite hd (oa_reg hg)).toFinset
  have sub : weights d g ⊆ (t : Set (Wt r)) := by
    intro a ha
    exact Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr ha)
  have h := weight_sum hd (oa_reg hg) sub 1 y
  rw [one_mul] at h
  rw [← h, Finset.sum_eq_single_of_mem w (Finset.mem_insert_self _ _), eg, ew, one_mul]
  intro v _ hv
  rw [eg]
  by_cases hs : v ∈ s
  · rw [es v hs hv, zero_mul]
  have hv' : v ∉ weights d f := fun ha => hs ((Set.Finite.mem_toFinset _).mpr ha)
  rw [show piece d v f 1 y = 0 from not_ne_iff.mp fun h => hv' ⟨_,_,h⟩, mul_zero]

lemma piece_integral (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r) :
    piece d w f 1 1 ∈ Aq := by
  obtain ⟨_,hg,eg⟩ := weight_proj hc hf w
  rw [← eg]
  exact eval_at_one hg

end IntegralCoordinates.Spectrum


namespace IntegralCoordinates.Spectrum

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)

def ev (m : graded o d) (w : Wt r) := m.val w 1 1

lemma ev_integral (h : IsFiniteTypeCartan C d) (m : graded o d) (w : Wt r) :
    ev o m w ∈ Aq := by
  obtain ⟨f,_,_,e⟩ := m.property.2 w
  rw [ev, ← e]
  exact piece_integral h f.property w

lemma ev_dom (h : IsFiniteTypeCartan C d) (m : graded o d) (w : Wt r)
    (he : ev o m w ≠ 0) : ∀ i, 0 ≤ w i := by
  obtain ⟨f,_,p,e⟩ := m.property.2 w
  rw [ev, ← e] at he
  intro i
  apply dominant h.1 h.2.2.1 f.property (w := w) ⟨1,1,he⟩ i
  intro hx
  have := p _ hx
  rw [map_add] at this
  exact (lt_add_of_pos_right _ (o.roots i)).not_ge this

lemma ev_mul {u v : Wt r} {f g : Dual r} (hd : ∀ i, 0 < d i)
    (hf : Regular d f) (hg : Regular d g) (hu : At o d u f) (hv : At o d v g) :
    prod (piece d u f) (piece d v g) 1 1 =
      piece d u f 1 1 * piece d v g 1 1 := by
  have e : series (f*g) 1 1 = series f 1 1 * series g 1 1 := by
    funext z
    simp only [series, one_mul, mul_one, Pi.mul_apply]
    change pair f g (comulT r (tor r z)) = _
    rw [(tor_grouplike z).1, pair_tmul]
  rw [← lead_prod o hd hf hg hu hv, piece, e]
  exact unique_mul hd (at_unique o hu hv) (mem_band hd hf _ _) (mem_band hd hg _ _)

lemma ev_unit (hd : ∀ i, 0 < d i) :
    ∃ m : graded o d, ∀ w, ev o m w = if w = 0 then 1 else 0 := by
  have he (x y : T r) : series 1 x y = (counitT r x * counitT r y) • charFn d 0 := by
    rw [char_zero]
    funext z
    change counitT r (x * tor r z * y) = (counitT r x * counitT r y) * 1
    rw [map_mul, map_mul, (tor_grouplike z).2, mul_one, mul_one]
  have p : At o d 0 1 := by
    rintro w ⟨x,y,hw⟩
    by_cases e : w = 0
    · exact le_of_eq (congrArg o.rank e)
    rw [piece, he, map_smul, coeffs_char hd, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne e, smul_zero] at hw
    contradiction
  obtain ⟨m,_,e,es⟩ := realizes_exists o 0 (1 : OA C d) p
  refine ⟨m,fun w => ?_⟩
  by_cases hw : w = 0
  · subst w
    rw [ev, e, if_pos rfl]
    change piece d 0 1 1 1 = 1
    rw [piece, he, map_one, one_mul, one_smul, coeffs_char hd, Finsupp.single_eq_same]
  · rw [ev, es _ hw, if_neg hw]
    rfl

variable {A : Type} [Ring A] [Module A (graded o d)]

lemma ev_shift {a : A} {v : Wt r} {f : OA C d} (hd : ∀ i, 0 < d i)
    (ha : ActsBy o a v f) (m : graded o d) (w : Wt r) :
    ev o (a • m) (v+w) = piece d v f.val 1 1 * ev o m w := by
  obtain ⟨g,_,p,e⟩ := m.property.2 w
  rw [ev, ha.2, ev, ← e]
  exact ev_mul o hd (oa_reg f.property) (oa_reg g.property) ha.1 p

def delta (i : Fin r) : Wt r := Pi.single i 1

def Normalized (A : Type) [Ring A] [Module A (graded o d)] : Prop :=
  ∀ i, ∃ (a : A) (f : OA C d), ActsBy o a (delta i) f ∧ piece d (delta i) f.val 1 1 = 1

lemma ev_basis (hd : ∀ i, 0 < d i) (hb : Normalized (d := d) o A) (m : graded o d)
    (hm : ∀ w, ev o m w = if w = 0 then 1 else 0) (v : Dom r) :
    ∃ a : A, ∀ w, ev o (a • m) w = if w = v.val then 1 else 0 := by
  induction v using (wf_dom o).induction with
  | h v ih =>
    by_cases hv : v.val = 0
    · exact ⟨1, fun w => by rw [one_smul, hm, hv]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v.val i ≠ 0 at hi
    have hvi := v.property i
    have dep (j : Fin r) : 0 ≤ (v.val - delta i) j := by
      by_cases e : j = i
      · subst j; simp [delta]; omega
      · simpa [delta,e] using v.property j
    let u : Dom r := ⟨_,dep⟩
    have hu : o.rank u.val < o.rank v.val := by
      refine lt_of_le_of_ne (o.mono (show u.val ≤ v.val from sub_le_self _ ?_)) ?_
      · intro j
        by_cases e : j = i <;> simp [delta,e]
      · intro h
        have e := congrFun (o.injective h) i
        simp [u,delta] at e
    obtain ⟨a,ha⟩ := ih u hu
    obtain ⟨b,f,hb,ef⟩ := hb i
    refine ⟨b*a,fun w => ?_⟩
    obtain ⟨z,rfl⟩ : ∃ z, delta i + z = w := ⟨w-delta i, add_sub_cancel _ _⟩
    rw [mul_smul, ev_shift o hd hb, ef, one_mul, ha]
    have e : delta i + z = v.val ↔ z = u.val := by
      change _ ↔ z = v.val - delta i
      rw [eq_sub_iff_add_eq, add_comm z]
    simp only [e]


variable [Algebra Aq A]

def ScalarActs (A : Type) [Ring A] [Module A (graded o d)] [Algebra Aq A] : Prop :=
  ∀ (b : Aq) (m : graded o d) (w : Wt r),
    (algebraMap Aq A b • m : graded o d).val w = (b : Kq) • m.val w

def atOne (w : Wt r) : (graded o d) →+ Kq where
  toFun m := ev o m w
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ev_expand (h : IsFiniteTypeCartan C d) (hb : Normalized (d := d) o A)
    (hs : ScalarActs (d := d) o A) (m : graded o d)
    (hm : ∀ w, ev o m w = if w = 0 then 1 else 0) (x : graded o d) :
    ∃ a : A, ∀ w, ev o (a • m) w = ev o x w := by
  classical
  have aux (v : Wt r) : ∃ a : A, ∀ w, ev o (a • m) w = if w = v then ev o x v else 0 := by
    by_cases e : ev o x v = 0
    · refine ⟨0,fun w => ?_⟩
      rw [zero_smul, e]
      split <;> rfl
    let b : Aq := ⟨_, ev_integral o h x v⟩
    obtain ⟨a,ha⟩ := ev_basis o h.2.2.1 hb m hm ⟨v, ev_dom o h x v e⟩
    refine ⟨algebraMap Aq A b * a,fun w => ?_⟩
    rw [mul_smul, ev, hs]
    change ev o x v * ev o (a • m) w = _
    rw [ha]
    split <;> simp
  choose a ha using aux
  let s := x.property.1.toFinset
  refine ⟨∑ v ∈ s, a v, fun w => ?_⟩
  rw [Finset.sum_smul]
  change atOne o w _ = _
  rw [map_sum]
  change ∑ v ∈ s, ev o (a v • m) w = ev o x w
  simp only [ha, Finset.sum_ite_eq]
  split
  · rfl
  · rename_i he
    have hv : x.val w = 0 := not_ne_iff.mp fun hn => he ((Set.Finite.mem_toFinset _).mpr hn)
    rw [ev, hv]; rfl

theorem ev_finite (h : IsFiniteTypeCartan C d) (hb : Normalized (d := d) o A)
    (hs : ScalarActs (d := d) o A) (K : Submodule A (graded o d))
    (hk : ∀ x, (∀ w, ev o x w = 0) → x ∈ K) :
    Module.Finite A ((graded o d) ⧸ K) := by
  obtain ⟨m,hm⟩ := ev_unit o h.2.2.1
  let L : A →ₗ[A] ((graded o d) ⧸ K) :=
    { toFun := fun a => a • K.mkQ m
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  apply Module.Finite.of_surjective L
  intro y
  obtain ⟨x,rfl⟩ := K.mkQ_surjective y
  obtain ⟨a,ha⟩ := ev_expand o h hb hs m hm x
  refine ⟨a, ?_⟩
  change a • K.mkQ m = K.mkQ x
  rw [← map_smul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact hk _ fun w => sub_eq_zero.mpr (ha w)

lemma ScalarActs.preserves (hs : ScalarActs (d := d) o A) (b : Aq) :
    Preserves (d := d) o (algebraMap Aq A b) := by
  intro I m hm w
  obtain ⟨f,hf,p,e⟩ := hm w
  rw [hs, ← e]
  let c : OA C d := ⟨_,scalars_mem C d b⟩
  have he : (c*f).val = (b:Kq) • f.val := (Algebra.smul_def (b:Kq) f.val).symm
  have hp (v : Wt r) (x y : T r) :
      piece d v (c*f).val x y = (b:Kq) * piece d v f.val x y := by
    rw [he]
    have eq : series ((b:Kq) • f.val) x y = (b:Kq) • series f.val x y := rfl
    rw [piece, eq, map_smul, Finsupp.smul_apply, smul_eq_mul, piece]
  refine ⟨c*f, I.mul_mem_left _ hf, ?_, by funext x y; exact hp _ _ _⟩
  rintro v ⟨x,y,hn⟩
  rw [hp] at hn
  exact p v ⟨x,y,right_ne_zero_of_mul hn⟩

def evKernel {n : ℕ} (hd : ∀ i, 0 < d i) (hs : ScalarActs (d := d) o A) (g : Fin n → A)
    (gen : Algebra.adjoin Aq (Set.range g) = ⊤)
    (hg : ∀ j, ∃ v f, ActsBy (d := d) o (g j) v f) :
    Submodule A (graded o d) where
  carrier := {x | ∀ w, ev o x w = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy w
    exact (map_add (atOne o w) x y).trans (by change ev o x w + ev o y w = 0; rw [hx w,hy w,add_zero])
  smul_mem' := by
    intro a
    have ha : a ∈ Algebra.adjoin Aq (Set.range g) := by rw [gen]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨j,rfl⟩ := ha
      obtain ⟨v,f,hf⟩ := hg j
      intro x hx w
      obtain ⟨z,rfl⟩ : ∃ z, v+z=w := ⟨w-v,add_sub_cancel _ _⟩
      rw [ev_shift o hd hf, hx z, mul_zero]
    | algebraMap b =>
      intro x hx w
      rw [ev,hs]
      change (b:Kq) * ev o x w = 0
      rw [hx w,mul_zero]
    | mul a b _ _ p q' =>
      intro x hx
      rw [mul_smul]
      exact p (q' hx)
    | add a b _ _ p q' =>
      intro x hx w
      rw [add_smul]
      change ev o (a • x) w + ev o (b • x) w = 0
      rw [p hx w,q' hx w,add_zero]


theorem by_fundamental (h : IsFiniteTypeCartan C d)
    {n : ℕ} (g : Fin n → A) (m : MonomialOrder.{0,0} (Fin n))
    (hg : Words.Triangular Aq g m) (gen : Algebra.adjoin Aq (Set.range g) = ⊤)
    (hs : ScalarActs (d := d) o A) (hb : Normalized (d := d) o A)
    (hgen : ∀ j, ∃ v f, ActsBy (d := d) o (g j) v f)
    (steps : Relation.ReflTransGen
      (fun P Q : Submodule A (graded o d) => Nonempty (Cuts.Step P Q))
        (evKernel o h.2.2.1 hs g gen hgen) ⊥) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ :=
  spectrum_noetherian o h g m hg gen (ScalarActs.preserves o hs) hgen _
    (ev_finite o h hb hs (evKernel o h.2.2.1 hs g gen hgen) (fun _ e => e)) steps

end IntegralCoordinates.Spectrum


namespace IntegralCoordinates
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Fin r → ℤ}
namespace Spectrum
open scoped Coalgebra
lemma chooseQ_eq (hd : ∀ i, 0 < d i) (i : Fin r) (n k : ℕ) (h : k ≤ n) :
    chooseQ (qi d i) n k = qBinom (qi d i) n k := by
  induction k generalizing n with
  | zero =>
    have := fact_nonzero hd i n
    rw [chooseQ_zero, qBinom, Nat.sub_zero, show qFact (qi d i) 0 = 1 by simp [qFact],
      one_mul, div_self this]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      apply mul_left_cancel₀ (int_nonzero hd i k)
      have h0 := fact_nonzero hd i k
      have h1 := fact_nonzero hd i (n-k)
      have h2 := int_nonzero hd i k
      rw [Nat.cast_succ, chooseQ_both hd, ih n (by omega), qBinom, qBinom, fact_succ, fact_succ,
        Nat.succ_sub_succ_eq_sub, int_bracket _ (n+1), Nat.cast_succ]
      field_simp

lemma alternate (hd : ∀ i, 0 < d i) (i : Fin r) (n : ℕ) :
    ∑ s ∈ Finset.range (n+2), (-1)^s * qBinom (qi d i) (n+1) s *
      (qi d i ^ (-(n:ℤ))) ^ s = 0 := by
  let t := qi d i
  let v (s : ℕ) := (-1)^s * chooseQ t n s * (t ^ (-(n:ℤ)-1))^s
  let u (s : ℕ) := (-1)^s * qBinom t (n+1) s * (t ^ (-(n:ℤ))) ^ s
  have h0 : u 0 = v 0 := by
    unfold v u t
    rw [← chooseQ_eq hd i _ _ (Nat.zero_le _)]
    simp
  have he (s : ℕ) (hs : s ∈ Finset.range (n+1)) : u (s+1) = v (s+1) - v s := by
    have hs' := Finset.mem_range.mp hs
    unfold u v t
    rw [← chooseQ_eq hd i _ _ (by omega), Nat.cast_succ, chooseQ_pascal hd,
      zpow_sub₀ (qi_ne d i) (-(n:ℤ)) 1, zpow_one, zpow_neg, zpow_neg,
      zpow_add₀ (qi_ne d i), zpow_one, zpow_sub₀ (qi_ne d i)]
    simp only [zpow_natCast, pow_succ, div_pow]
    have h := qi_ne d i
    field_simp
    ring
  change ∑ s ∈ Finset.range (n+2), u s = 0
  rw [Finset.sum_range_succ', Finset.sum_congr rfl he, Finset.sum_range_sub v, h0,
    sub_add_cancel]
  unfold v
  rw [chooseQ_lt _ _ _ (by omega) (by omega), mul_zero, zero_mul]

lemma alternate_pos (hd : ∀ i, 0 < d i) (i : Fin r) (n : ℕ) :
    ∑ s ∈ Finset.range (n+2), (-1)^s * qBinom (qi d i) (n+1) s *
      (qi d i ^ (n:ℤ)) ^ s = 0 := by
  rw [← Finset.sum_range_reflect]
  let a := qi d i ^ (n:ℤ)
  have ha : a ≠ 0 := zpow_ne_zero _ (qi_ne d i)
  have h := congrArg (fun x => ((-1:Kq)^(n+1) * a^(n+1)) * x) (alternate hd i n)
  rw [mul_zero, Finset.mul_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hq : qBinom (qi d i) (n+1) (n+1-j) = qBinom (qi d i) (n+1) j := by
    rw [qBinom, qBinom, Nat.sub_sub_self hle, mul_comm (qFact _ (n+1-j))]
  rw [show n+2-1=n+1 by omega, hq, zpow_neg, pow_sub₀ _ (show (-1:Kq) ≠ 0 by simp) hle,
    pow_sub₀ a ha hle, inv_pow, ← inv_pow (-1:Kq), inv_neg, inv_one]
  ring

lemma alternate_bracket (hc : IsFiniteTypeCartan C d) (i j : Fin r) (m : ℕ)
    (hm : C i j = -(m:ℤ)) (z : ℤ) :
    ∑ s ∈ Finset.range (m+2), (-1)^s * qBinom (qi d i) (m+1) s *
      bracket (qi d j) (z - s * C j i) = 0 := by
  have hq : qi d j ^ C j i = qi d i ^ (-(m:ℤ)) := by
    rw [qi, qi, ← zpow_mul, ← zpow_mul, ← hm, hc.2.2.2.1]
  have e (s : ℕ) : qi d j ^ (z - s * C j i) = qi d j ^ z * (qi d i ^ (m:ℤ)) ^ s := by
    rw [zpow_sub₀ (qi_ne d j), mul_comm (s:ℤ), zpow_mul, hq, zpow_neg,
      zpow_natCast, inv_pow, div_inv_eq_mul]
  have hd := hc.2.2.1
  have h := alternate hd i m
  rw [zpow_neg] at h
  let a := (qi d j - (qi d j)⁻¹)⁻¹
  convert congrArg₂ (· - ·) (congrArg ((a * qi d j ^ z) * ·) (alternate_pos hd i m))
    (congrArg ((a * (qi d j ^ z)⁻¹) * ·) h) using 1
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [bracket, e, mul_inv, inv_pow]
    unfold a
    ring
  · simp


section Strings
variable {V : Type} [AddCommGroup V] [Module Kq V]

structure Strings (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (V : Type)
    [AddCommGroup V] [Module Kq V] where
  H : Wt r → V → Prop
  E : Fin r → Module.End Kq V
  F : Fin r → Module.End Kq V
  up : ∀ {w x}, H w x → ∀ i, H (w + alpha C i) (E i x)
  down : ∀ {w x}, H w x → ∀ i, H (w - alpha C i) (F i x)
  same : ∀ {w x}, H w x → ∀ i, E i (F i x) = F i (E i x) + bracket (qi d i) (w i) • x
  diff : ∀ {w x}, H w x → ∀ i j, i ≠ j → E i (F j x) = F j (E i x)

namespace Strings
variable (R : Strings C d V) {w : Wt r} {x : V}

def opposite : Strings C d V where
  H w x := R.H (-w) x
  E := R.F
  F := R.E
  up := by
    intro w x hx i
    rw [neg_add, ← sub_eq_add_neg]; exact R.down hx i
  down := by
    intro w x hx i
    rw [neg_sub, sub_eq_add_neg, add_comm]; exact R.up hx i
  same := by
    intro w x hx i
    have e : bracket (qi d i) ((-w) i) = -bracket (qi d i) (w i) := by
      rw [Pi.neg_apply, bracket, zpow_neg, inv_inv, ← neg_sub (qi d i ^ w i), mul_neg, bracket]
    rw [R.same hx, e, neg_smul, add_assoc, neg_add_cancel, add_zero]
  diff := fun hx i j h => (R.diff hx j i (Ne.symm h)).symm

lemma down_pow (hx : R.H w x) (i : Fin r) (n : ℕ) :
    R.H (w - n • alpha C i) ((R.F i ^ n) x) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, succ_nsmul, ← sub_sub]
    exact R.down ih i

lemma diff_pow (hx : R.H w x) {j i : Fin r} (hne : j ≠ i) (n : ℕ) :
    R.E j ((R.F i ^ n) x) = (R.F i ^ n) (R.E j x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, R.diff (R.down_pow hx i n) j i hne, ih, Module.End.mul_apply]

lemma same_pow (hc : IsFiniteTypeCartan C d) (hx : R.H w x) (i : Fin r) (n : ℕ) :
    R.E i ((R.F i ^ (n+1)) x) = (R.F i ^ (n+1)) (R.E i x) +
      (qInt (qi d i) (n+1) * bracket (qi d i) (w i - n)) • (R.F i ^ n) x := by
  induction n with
  | zero =>
    have h := int_nonzero hc.2.2.1 i 0
    have e : qInt (qi d i) 1 = 1 := by
      simp only [Nat.zero_add, qInt, pow_one] at h ⊢
      apply div_self
      intro he
      rw [he, div_zero] at h
      contradiction
    simpa [e] using R.same hx i
  | succ n ih =>
    have e := bracket_step (qi d i) (qi_ne d i) (n+1) (w i)
    rw [add_sub_cancel_right] at e
    have v : (w - (n+1) • alpha C i) i = w i - 2 * ((n:ℤ)+1) := by simp [alpha, hc.1, mul_comm]
    rw [pow_succ' _ (n+1), Module.End.mul_apply, R.same (R.down_pow hx i (n+1)),
      ih, map_add, map_smul, Module.End.mul_apply, ← Module.End.mul_apply (R.F i) (R.F i ^ n),
      ← pow_succ', v, int_bracket, int_bracket, Nat.cast_succ, Nat.cast_succ, Nat.cast_succ, e, add_smul, add_assoc]


def serreTerm (i j : Fin r) (n s : ℕ) (x : V) :=
  (R.F i ^ (n-s)) (R.F j ((R.F i ^ s) x))

def signBin (d : Wt r) (i : Fin r) (n s : ℕ) : Kq :=
  (-1)^s * qBinom (qi d i) n s

def serre (i j : Fin r) (n : ℕ) : Module.End Kq V :=
  ∑ s ∈ Finset.range (n+1), signBin d i n s • (R.F i ^ (n-s) * R.F j * R.F i ^ s)

lemma serre_apply (i j : Fin r) (n : ℕ) (x : V) :
    R.serre i j n x = ∑ s ∈ Finset.range (n+1), signBin d i n s • R.serreTerm i j n s x := by
  simp only [serre, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, serreTerm]

lemma serre_other (hc : IsFiniteTypeCartan C d) (hx : R.H w x) {i j k : Fin r}
    (hki : k ≠ i) (m : ℕ) (hm : C i j = -(m:ℤ)) :
    R.E k (R.serre i j (m+1) x) = R.serre i j (m+1) (R.E k x) := by
  rw [serre_apply, serre_apply, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  by_cases hkj : k = j
  · subst k
    have h := alternate_bracket hc i j m hm (w j)
    rw [← zero_smul Kq ((R.F i ^ (m+1)) x), ← h, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have e : (w - s • alpha C i) j = w j - ↑s * C j i := by simp [alpha]
    rw [map_smul, ← smul_sub, serreTerm, serreTerm, R.diff_pow (R.down (R.down_pow hx i s) j) hki,
      R.same (R.down_pow hx i s), e, map_add, R.diff_pow hx hki, add_sub_cancel_left, map_smul,
      ← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hs', smul_smul, signBin, mul_assoc]
  · apply Finset.sum_eq_zero
    intro s _
    rw [map_smul, serreTerm, serreTerm, R.diff_pow (R.down (R.down_pow hx i s) j) hki,
      R.diff (R.down_pow hx i s) _ _ hkj, R.diff_pow hx hki, sub_self]

lemma sign_next (hd : ∀ j, 0 < d j) (i : Fin r) (m s : ℕ) (hs : s ≤ m) :
    signBin d i (m+1) (s+1) * qInt (qi d i) (s+1) =
    -(signBin d i (m+1) s * qInt (qi d i) (m-s+1)) := by
  have h₁ := int_nonzero hd i s
  have h₂ := int_nonzero hd i (m-s)
  have h₃ := fact_nonzero hd i s
  have h₄ := fact_nonzero hd i (m-s)
  rw [signBin, signBin, pow_succ, qBinom, qBinom, Nat.succ_sub_succ_eq_sub, show m+1-s=m-s+1 by omega,
    fact_succ _ s, fact_succ _ (m-s)]
  field_simp


lemma serre_same (hc : IsFiniteTypeCartan C d) (hx : R.H w x) {i j : Fin r}
    (hij : i ≠ j) (m : ℕ) (hm : C i j = -(m:ℤ)) :
    R.E i (R.serre i j (m+1) x) = R.serre i j (m+1) (R.E i x) := by
  let A (s : ℕ) := signBin d i (m+1) s • R.E i (R.serreTerm i j (m+1) s x)
  let B (s : ℕ) := signBin d i (m+1) s •
    (R.F i ^ (m+1-s)) (R.F j (R.E i ((R.F i ^ s) x)))
  let D (s : ℕ) := signBin d i (m+1) s • R.serreTerm i j (m+1) s (R.E i x)
  have tail : A (m+1) = B (m+1) := by
    simp only [A,B,serreTerm,tsub_self,pow_zero,Module.End.one_apply,
      R.diff (R.down_pow hx i (m+1)) _ _ hij]
  have head : B 0 = D 0 := rfl
  have step (s : ℕ) (hs : s ∈ Finset.range (m+1)) :
      A s - B s = D (s+1) - B (s+1) := by
    have hs' : s ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have he : (w - s • alpha C i - alpha C j) i - ↑(m-s) = w i - s := by
      simp [alpha, hc.1, hm]; omega
    unfold A B D serreTerm
    rw [show m+1-s=m-s+1 by omega, Nat.succ_sub_succ_eq_sub,
      R.same_pow hc (R.down (R.down_pow hx i s) j), he,
      R.diff (R.down_pow hx i s) _ _ hij,
      R.same_pow hc hx, map_add, map_smul, map_add, map_smul, ← smul_sub, add_sub_cancel_left,
      ← smul_sub, sub_add_cancel_left, smul_neg, smul_smul, smul_smul, ← mul_assoc,
      ← mul_assoc (signBin _ _ _ (s+1)), sign_next hc.2.2.1 i m s hs', neg_mul, neg_smul, neg_neg]
  rw [serre_apply, serre_apply, map_sum]
  simp only [map_smul]
  change ∑ s ∈ Finset.range (m+2), A s = ∑ s ∈ Finset.range (m+2), D s
  suffices (∑ s ∈ Finset.range (m+2), A s) - (∑ s ∈ Finset.range (m+2), B s) =
      (∑ s ∈ Finset.range (m+2), D s) - (∑ s ∈ Finset.range (m+2), B s) from sub_left_inj.mp this
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
    tail, sub_self, add_zero, Finset.sum_congr rfl step, Finset.sum_range_succ' _ (m+1),
    head, sub_self, add_zero]

lemma serre_comm (hc : IsFiniteTypeCartan C d) (hx : R.H w x) {i j : Fin r}
    (hij : i ≠ j) (k : Fin r) :
    R.E k (R.serre i j (1 - C i j).toNat x) = R.serre i j (1 - C i j).toNat (R.E k x) := by
  have h := hc.2.1 i j hij
  let m := (-C i j).toNat
  have hm : C i j = -(m:ℤ) := by unfold m; omega
  rw [show (1 - C i j).toNat = m+1 by omega]
  by_cases hk : k = i
  · subst k; exact R.serre_same hc hx hij m hm
  exact R.serre_other hc hx hk m hm

end Strings
end Strings


namespace Highest
abbrev Space (r : ℕ) := List (Fin r) → Kq
variable (C d) (u : Wt r)

def wt : List (Fin r) → Wt r
  | [] => u
  | i::l => wt l - alpha C i

def raise (i : Fin r) : Module.End Kq (Space r) where
  toFun f l := f (i::l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lowerAt (i : Fin r) : List (Fin r) → (Space r →ₗ[Kq] Kq)
  | [] => 0
  | j::l => (lowerAt i l).comp (raise j) +
      (if j = i then bracket (qi d i) (wt C u l i) else 0) • LinearMap.proj l

def lower (i : Fin r) : Module.End Kq (Space r) :=
  LinearMap.pi (lowerAt C d u i)

def homogeneous (w : Wt r) (f : Space r) := ∀ l, f l ≠ 0 → wt C u l = w

lemma lower_nil (i : Fin r) (f : Space r) : lower C d u i f [] = 0 := rfl

lemma lower_cons (i j : Fin r) (f : Space r) (l : List (Fin r)) :
    lower C d u i f (j::l) = lower C d u i (raise j f) l +
      (if j = i then bracket (qi d i) (wt C u l i) else 0) * f l := by
  change (lowerAt C d u i (j::l)) f = _
  rw [lowerAt]
  rfl

variable {C d u} {f : Space r} {w : Wt r}
lemma raise_hom (h : homogeneous C u w f) (i : Fin r) :
    homogeneous C u (w + alpha C i) (raise i f) := by
  intro l hl
  have he := h (i::l) hl
  rw [wt] at he
  exact sub_eq_iff_eq_add.mp he

lemma lower_hom (d : Wt r) (h : homogeneous C u w f) (i : Fin r) :
    homogeneous C u (w - alpha C i) (lower C d u i f) := by
  intro l
  induction l generalizing w f with
  | nil => simp [lower_nil]
  | cons j l ih =>
    rw [lower_cons, wt]
    intro he
    by_cases ha : lower C d u i (raise j f) l = 0
    · rw [ha,zero_add] at he
      have hj : j = i := by by_contra hn; simp [hn] at he
      rw [hj,h l (right_ne_zero_of_mul he)]
    rw [ih (raise_hom h j) ha]
    abel

def rep (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) : Strings C d (Space r) where
  H := homogeneous C u
  E := raise
  F := lower C d u
  up h := raise_hom h
  down h := lower_hom d h
  same := by
    intro w f h i
    funext l
    change lower C d u i f (i::l) = lower C d u i (raise i f) l + bracket (qi d i) (w i) * f l
    rw [lower_cons, if_pos rfl]
    by_cases e : f l = 0
    · simp [e]
    rw [h l e]
  diff := by
    intro w f _ i j h
    funext l
    change lower C d u j f (i::l) = lower C d u j (raise i f) l
    rw [lower_cons, if_neg h, zero_mul, add_zero]


lemma serreF (hc : IsFiniteTypeCartan C d) (h : homogeneous C u w f)
    {i j : Fin r} (hij : i ≠ j) :
    (rep C d u).serre i j (1-C i j).toNat f = 0 := by
  funext l
  change _ = (0:Kq)
  induction l generalizing f w with
  | nil =>
    rw [Strings.serre_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    rw [Pi.smul_apply, smul_eq_mul, Strings.serreTerm]
    generalize (1-C i j).toNat - s = a
    cases a with
    | zero => rw [mul_eq_zero]; exact .inr rfl
    | succ n => rw [pow_succ', Module.End.mul_apply, mul_eq_zero]; exact .inr rfl
  | cons k l ih =>
    change ((rep C d u).E k ((rep C d u).serre i j (1-C i j).toNat f)) l = 0
    rw [Strings.serre_comm _ hc (w := w) h hij]
    exact ih (raise_hom h k)

def high (r : ℕ) : Space r := Pi.single [] 1

lemma high_hom (C : Matrix (Fin r) (Fin r) ℤ) (u : Wt r) : homogeneous C u u (high r) := by
  intro l hl
  cases l
  · rfl
  · simp [high] at hl

lemma raise_high (i : Fin r) : raise i (high r) = 0 := by
  funext l
  change high r (i::l) = 0
  simp [high]

lemma test_zero (x : Space r) (h : x [] = 0) (k : ∀ i, raise i x = 0) : x = 0 := by
  funext l
  cases l with
  | nil => exact h
  | cons j l => exact congrFun (k j) l

lemma high_kill (hc : IsFiniteTypeCartan C d) (i : Fin r) (hu : 0 ≤ u i) :
    ((rep C d u).F i ^ ((u i).toNat + 1)) (high r) = 0 := by
  let R := rep C d u
  have h : R.H u (high r) := high_hom C u
  apply test_zero
  · rw [pow_succ', Module.End.mul_apply]
    rfl
  intro j
  have hj : R.E j (high r) = 0 := raise_high j
  change R.E j ((R.F i ^ _) (high r)) = 0
  by_cases he : j = i
  · subst j
    rw [R.same_pow hc h, hj, map_zero, Int.toNat_of_nonneg hu, sub_self]
    simp [bracket]
  rw [R.diff_pow h he, hj, map_zero]

lemma kill_more {V : Type} [AddCommGroup V] [Module Kq V] {F : Module.End Kq V}
    {x : V} {a b : ℕ} (ha : (F ^ a) x = 0) (h : a ≤ b) : (F ^ b) x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, pow_add, Module.End.mul_apply, ha, map_zero]

lemma kill_other (hc : IsFiniteTypeCartan C d) (h : homogeneous C u w f)
    {i j : Fin r} (hij : i ≠ j) (n : ℕ) (hn : ((rep C d u).F i ^ n) f = 0) :
    ((rep C d u).F i ^ (n * (1-C i j).toNat)) ((rep C d u).F j f) = 0 := by
  let R := rep C d u
  let N := (1-C i j).toNat
  induction n generalizing w f with
  | zero =>
    change f = 0 at hn
    rw [hn,map_zero,map_zero]
  | succ n ih =>
    have e := congrArg ⇑(R.F i ^ (n*N)) (serreF hc h hij)
    rw [Strings.serre_apply,map_sum,map_zero,Finset.sum_range_succ'] at e
    have low (s : ℕ) (hs : s ∈ Finset.range N) :
        (R.F i ^ (n*N)) (Strings.signBin d i N (s+1) • R.serreTerm i j N (s+1) f) = 0 := by
      have hx : homogeneous C u (w - (s+1) • alpha C i) ((R.F i ^ (s+1)) f) :=
        R.down_pow (w := w) h i (s+1)
      have hy : (R.F i ^ n) ((R.F i ^ (s+1)) f) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add]
        exact kill_more hn (by omega)
      have hz := ih hx hy
      rw [map_smul, Strings.serreTerm, ← Module.End.mul_apply, ← pow_add,
        kill_more hz (Nat.le_add_right (n*N) _), smul_zero]
    rw [Finset.sum_eq_zero low, zero_add] at e
    have hone : Strings.signBin d i N 0 = 1 := by
      rw [Strings.signBin, ← chooseQ_eq hc.2.2.1 i _ _ (Nat.zero_le _), chooseQ_zero, pow_zero, one_mul]
    change (R.F i ^ (n*N)) (Strings.signBin d i N 0 • R.serreTerm i j N 0 f) = 0 at e
    rw [hone, one_smul, Strings.serreTerm, Nat.sub_zero, pow_zero, Module.End.one_apply,
       ← Module.End.mul_apply, ← pow_add, ← Nat.succ_mul] at e
    exact e


def vec (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) : List (Fin r) → Space r
  | [] => high r
  | i::l => (rep C d u).F i (vec C d u l)

lemma vec_hom (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (l : List (Fin r)) :
    homogeneous C u (wt C u l) (vec C d u l) := by
  induction l with
  | nil => exact high_hom C u
  | cons i l ih => exact lower_hom d ih i

lemma vec_kill (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) (l : List (Fin r)) (i : Fin r) :
    ∃ n : ℕ, ((rep C d u).F i ^ n) (vec C d u l) = 0 := by
  induction l with
  | nil => exact ⟨_, high_kill hc i (hu i)⟩
  | cons j l ih =>
    obtain ⟨n,hn⟩ := ih
    rw [vec]
    by_cases h : i = j
    · subst j
      exact ⟨n, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hn, map_zero]⟩
    exact ⟨_, kill_other hc (vec_hom C d u l) h n hn⟩

def cyclic (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) : Submodule Kq (Space r) :=
  Submodule.span Kq (Set.range (vec C d u))

lemma mem_cyclic (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (l : List (Fin r)) :
    vec C d u l ∈ cyclic C d u :=
  Submodule.subset_span ⟨l,rfl⟩

lemma cyclic_F (hf : f ∈ cyclic C d u) (i : Fin r) :
    (rep C d u).F i f ∈ cyclic C d u := by
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h
    exact mem_cyclic C d u (i::l)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q' => rw [map_add]; exact add_mem p q'
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma cyclic_E (hf : f ∈ cyclic C d u) (i : Fin r) :
    (rep C d u).E i f ∈ cyclic C d u := by
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h
    induction l with
    | nil => rw [show (rep C d u).E i (vec C d u []) = 0 from raise_high i]; exact zero_mem _
    | cons j l ih =>
      have h : (rep C d u).H (wt C u l) (vec C d u l) := vec_hom C d u l
      rw [vec]
      by_cases e : i = j
      · subst j
        rw [Strings.same _ h]
        exact add_mem (cyclic_F ih i) (Submodule.smul_mem _ _ (mem_cyclic C d u l))
      rw [Strings.diff _ h _ _ e]
      exact cyclic_F ih j
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q' => rw [map_add]; exact add_mem p q'
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

lemma cyclic_kill (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) (hf : f ∈ cyclic C d u) (i : Fin r) :
    ∃ n : ℕ, ((rep C d u).F i ^ n) f = 0 := by
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h; exact vec_kill hc hu l i
  | zero => exact ⟨0, rfl⟩
  | add x y _ _ p q' =>
    obtain ⟨a,ha⟩ := p
    obtain ⟨b,hb⟩ := q'
    exact ⟨a+b, by rw [map_add,kill_more ha (by omega),kill_more hb (by omega),add_zero]⟩
  | smul a x _ h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,by rw [map_smul, hn, smul_zero]⟩


lemma reflect_aux (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i)
    (hf : f ∈ cyclic C d u) (hw : homogeneous C u w f)
    (i : Fin r) (n a : ℕ) (hle : w i + ↑n ≤ (a:ℤ)) (ha : ((rep C d u).F i ^ a) f ≠ 0) :
    ((rep C d u).E i ^ n) f ≠ 0 := by
  classical
  let R := rep C d u
  induction n generalizing a f w with
  | zero =>
    change f ≠ 0
    exact fun e => ha (by rw [e,map_zero])
  | succ n ih =>
    have hz := cyclic_kill hc hu hf i
    let b := Nat.find hz - 1
    have hfind : a < Nat.find hz :=
      lt_of_not_ge fun e => ha (kill_more (Nat.find_spec hz) e)
    have hb : (R.F i ^ (b+1)) f = 0 := by
      rw [show b+1 = Nat.find hz by unfold b; omega]
      exact Nat.find_spec hz
    have hn : (R.F i ^ b) f ≠ 0 := Nat.find_min hz (show b < Nat.find hz by unfold b; omega)
    have hn' : (R.F i ^ (b+1)) (R.E i f) ≠ 0 := by
      intro he
      have e := R.same_pow hc (w := w) hw i b
      rw [hb, he, map_zero, zero_add] at e
      exact (smul_ne_zero (mul_ne_zero (int_nonzero hc.2.2.1 i b)
        (bracket_ne hc.2.2.1 i (j := w i - ↑b) (by unfold b; omega))) hn) e.symm
    rw [pow_succ, Module.End.mul_apply]
    apply ih (cyclic_E hf i) (raise_hom hw i) (b+1) _ hn'
    rw [Pi.add_apply, show alpha C i i = 2 from hc.1 i]
    unfold b
    omega

def cnt : List (Fin r) → Wt r
  | [] => 0
  | i::l => cnt l + Pi.single i 1

lemma cnt_nonneg (l : List (Fin r)) (i : Fin r) : 0 ≤ cnt l i := by
  induction l with
  | nil => exact le_refl _
  | cons j l ih =>
    rw [cnt,Pi.add_apply]
    exact add_nonneg ih (by by_cases h : i=j <;> simp [h])

lemma cnt_sum (l : List (Fin r)) : ∑ i, cnt l i = l.length := by
  induction l with
  | nil => simp [cnt]
  | cons i l ih =>
    rw [cnt,List.length_cons]
    simp [Finset.sum_add_distrib, ih, Pi.single_apply]

lemma cnt_wt (C : Matrix (Fin r) (Fin r) ℤ) (u : Wt r) (l : List (Fin r)) (i : Fin r) :
    ∑ j, C i j * cnt l j = u i - wt C u l i := by
  induction l with
  | nil => simp [cnt,wt]
  | cons j l ih =>
    rw [cnt,wt]
    simp [mul_add, Finset.sum_add_distrib, ih, Pi.single_apply, alpha]
    ring

def supportedAt (f : Space r) (c : Wt r) := ∀ l, f l ≠ 0 → cnt l = c

lemma raise_supported {c : Wt r} (h : supportedAt f c) (i : Fin r) :
    supportedAt (raise i f) (c - Pi.single i 1) := by
  intro l hl
  rw [← h (i::l) hl, cnt, add_sub_cancel_right]

lemma lower_supported (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) {c : Wt r}
    (h : supportedAt f c) (i : Fin r) : supportedAt (lower C d u i f) (c + Pi.single i 1) := by
  intro l
  induction l generalizing c f with
  | nil => simp [lower_nil]
  | cons j l ih =>
    intro hl
    rw [lower_cons] at hl
    rw [cnt]
    by_cases e : lower C d u i (raise j f) l = 0
    · rw [e,zero_add] at hl
      have hj : j = i := by by_contra hn; simp [hn] at hl
      rw [hj,h l (right_ne_zero_of_mul hl)]
    rw [ih (raise_supported h j) e]
    abel

lemma vec_supported (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (l : List (Fin r)) :
    supportedAt (vec C d u l) (cnt l) := by
  induction l with
  | nil =>
    rintro (_|⟨i,l⟩) hl
    · rfl
    · simp [vec,high] at hl
  | cons i l ih => exact lower_supported C d u ih i

lemma raise_many {c : Wt r} (h : supportedAt f c) (i : Fin r) (n : ℕ) :
    supportedAt ((raise i ^ n) f) (c - Pi.single i (n:ℤ)) := by
  induction n generalizing f c with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply]
    have hh := ih (raise_supported h i)
    rw [sub_sub, ← Pi.single_add, add_comm (1:ℤ), ← Nat.cast_succ] at hh
    exact hh


def cost (d u c w : Wt r) : ℤ := ∑ j, d j * c j * (u j + w j)

lemma cost_refl (hc : IsFiniteTypeCartan C d) {c : Wt r}
    (he : ∀ i, ∑ j, C i j * c j = u i - w i) (i : Fin r) (z : ℤ) (hz : w i = -z) :
    cost d u (c - Pi.single i z) (w + z • alpha C i) = cost d u c w := by
  have e (j : Fin r) :
      d j * (c - Pi.single i z : Wt r) j * (u j + (w + z • alpha C i) j) =
      d j * c j * (u j + w j) + z * d i * (C i j * c j) -
        (if j = i then z*d i*(u i + w i + 2*z) else 0) := by
    by_cases h : j = i
    · subst j; simp [alpha,hc.1]; ring
    simp [h,alpha]
    linear_combination z * c j * hc.2.2.2.1 j i
  unfold cost
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he]
  simp [hz]
  ring

lemma cost_nonneg (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i)
    (hf : f ∈ cyclic C d u) (hw : homogeneous C u w f) {c : Wt r} (h : supportedAt f c)
    (hne : f ≠ 0) : 0 ≤ cost d u c w := by
  induction c using WellFounded.induction (InvImage.wf (fun c : Wt r => (∑ i, c i).toNat)
      Nat.lt_wfRel.wf) generalizing w f with
  | h c ih =>
    obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
    have hc0 (i : Fin r) : 0 ≤ c i := (h l hl) ▸ cnt_nonneg l i
    have he (i : Fin r) : ∑ j, C i j * c j = u i - w i := by
      rw [← h l hl, ← hw l hl]
      exact cnt_wt C u l i
    by_cases hd : ∀ i, 0 ≤ w i
    · exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hc.2.2.1 i).le (hc0 i)) (add_nonneg (hu i) (hd i))
    push Not at hd
    obtain ⟨i,hi⟩ := hd
    let n := (-w i).toNat
    have hn : w i = -(n:ℤ) := by unfold n; omega
    have hn' : ((raise i ^ n) f) ≠ 0 :=
      reflect_aux hc hu hf hw i n 0 (by omega) hne
    have hm : ((raise i ^ n) f) ∈ cyclic C d u ∧
        homogeneous C u (w + (n:ℤ) • alpha C i) ((raise i ^ n) f) := by
      suffices ∀ k : ℕ, ((raise i ^ k) f) ∈ cyclic C d u ∧
          homogeneous C u (w + (k:ℤ) • alpha C i) ((raise i ^ k) f) from this n
      intro k
      induction k with
      | zero => simpa using And.intro hf hw
      | succ k ih =>
        rw [pow_succ',Module.End.mul_apply,Nat.cast_succ,add_smul,one_smul,← add_assoc]
        exact ⟨cyclic_E ih.1 i,raise_hom ih.2 i⟩
    rw [← cost_refl hc he i _ hn]
    refine ih _ ?_ hm.1 hm.2 (raise_many h i n) hn'
    change (∑ j, (c - Pi.single i (↑n:ℤ) : Wt r) j).toNat < (∑ j, c j).toNat
    have hs : 0 < ∑ j, c j := by
      rw [← h l hl,cnt_sum]
      cases l with
      | nil => rw [← hw [] hl, wt] at hi; exact False.elim ((hu i).not_gt hi)
      | cons => simp
    simp [Pi.single_apply, Finset.sum_sub_distrib]
    omega


open scoped Matrix

lemma vec_bound (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) :
    ∃ N : ℕ, ∀ l : List (Fin r), vec C d u l ≠ 0 → l.length < N := by
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ((d i * C i j : ℤ) : ℝ)
  have ha : A.PosDef := hc.2.2.2.2
  let y : Fin r → ℝ := fun i => (d i:ℝ) * u i + 1
  obtain ⟨b,hb⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ha.isUnit y
  obtain ⟨N,hN⟩ := exists_nat_gt (b ⬝ᵥ y)
  refine ⟨N,fun l hl => ?_⟩
  let a : Fin r → ℝ := fun i => cnt l i
  have he (i : Fin r) : (A *ᵥ a) i = (d i : ℝ) * ((u i:ℝ) - wt C u l i) := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, a, Int.cast_mul, mul_assoc,
      ← Finset.mul_sum]
    exact_mod_cast congrArg (fun z => d i * z) (cnt_wt C u l i)
  have hx := cost_nonneg hc hu (mem_cyclic C d u l) (vec_hom C d u l) (vec_supported C d u l) hl
  have hp := ha.posSemidef.dotProduct_mulVec_nonneg (b-a)
  have hab : b ⬝ᵥ (A *ᵥ a) = a ⬝ᵥ (A *ᵥ b) := by
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h : A j i = A i j := by simp only [A,Matrix.of_apply,hc.2.2.2.1 j i]
    rw [h]; ring
  have es : star (b-a) = b-a := by ext; simp
  rw [es, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hab, hb] at hp
  have e : 2 * (a ⬝ᵥ y) - a ⬝ᵥ (A *ᵥ a) = (cost d u (cnt l) (wt C u l) : ℝ) + 2 * l.length := by
    unfold cost
    rw [← Int.cast_natCast (R := ℝ) l.length, ← cnt_sum]
    simp only [dotProduct, he, Int.cast_sum, Int.cast_mul, Int.cast_add, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold a y
    ring
  have hx' : (0:ℝ) ≤ cost d u (cnt l) (wt C u l) := by exact_mod_cast hx
  exact_mod_cast (show (l.length:ℝ) < N by linarith [Nat.cast_nonneg (α := ℝ) l.length])

lemma finite_cyclic (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) :
    Module.Finite Kq (cyclic C d u) := by
  obtain ⟨N,hN⟩ := vec_bound hc hu
  have e : cyclic C d u =
      Submodule.span Kq (vec C d u '' {l : List (Fin r) | l.length < N}) := by
    apply le_antisymm _ (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    by_cases h : vec C d u l = 0
    · rw [h]; exact zero_mem _
    exact Submodule.subset_span ⟨l,hN l h,rfl⟩
  rw [e]
  exact Module.Finite.span_of_finite Kq ((List.finite_length_lt _ N).image _)


lemma serreE (hc : IsFiniteTypeCartan C d) (l : List (Fin r)) {i j : Fin r} (hij : i ≠ j) :
    (rep C d u).opposite.serre i j (1-C i j).toNat (vec C d u l) = 0 := by
  let R := (rep C d u).opposite
  induction l with
  | nil =>
    rw [Strings.serre_apply]
    apply Finset.sum_eq_zero
    intro s _
    have h : R.F j (vec C d u []) = 0 := raise_high j
    have h' : R.F i (vec C d u []) = 0 := raise_high i
    change _ • (R.F i ^ _) (R.F j ((R.F i ^ s) (vec C d u []))) = _
    cases s with
    | zero => rw [pow_zero,Module.End.one_apply,h,map_zero,smul_zero]
    | succ s => rw [pow_succ,Module.End.mul_apply,h',map_zero,map_zero,map_zero,smul_zero]
  | cons k l ih =>
    have hh : R.H (-(wt C u l)) (vec C d u l) := by
      change homogeneous C u (- -wt C u l) _
      rw [neg_neg]
      exact vec_hom _ _ _ _
    change R.serre i j (1-C i j).toNat (R.E k (vec C d u l)) = _
    rw [← R.serre_comm hc hh hij k, ih, map_zero]

def scale (C : Matrix (Fin r) (Fin r) ℤ) (u : Wt r) (z : Wt r → Kq) :
    Module.End Kq (Space r) where
  toFun f l := z (wt C u l) * f l
  map_add' f g := by funext; exact mul_add _ _ _
  map_smul' a f := by funext; exact mul_left_comm _ a _

lemma scale_hom (h : homogeneous C u w f) (z : Wt r → Kq) : scale C u z f = z w • f := by
  funext l
  change z (wt C u l) * f l = z w * f l
  by_cases hl : f l = 0
  · rw [hl,mul_zero,mul_zero]
  rw [h l hl]

lemma scale_mem (hf : f ∈ cyclic C d u) (z : Wt r → Kq) : scale C u z f ∈ cyclic C d u := by
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h
    rw [scale_hom (vec_hom C d u l)]
    exact Submodule.smul_mem _ _ (mem_cyclic C d u l)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q' => rw [map_add]; exact add_mem p q'
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

def action (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) :
    T r →ₐ[Kq] Module.End Kq (Space r) :=
  FreeAlgebra.lift Kq fun
    | .E i => (rep C d u).E i
    | .F i => (rep C d u).F i
    | .K i => scale C u (fun w => qi d i ^ w i)
    | .Kinv i => scale C u (fun w => (qi d i ^ w i)⁻¹)

lemma act_E (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (i : Fin r) :
    action C d u (gE i) = (rep C d u).E i := by simp [action,gE]
lemma act_F (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (i : Fin r) :
    action C d u (gF i) = (rep C d u).F i := by simp [action,gF]
lemma act_K (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (i : Fin r) :
    action C d u (gK i) = scale C u (fun w => qi d i ^ w i) := by simp [action,gK]
lemma act_I (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (i : Fin r) :
    action C d u (gKinv i) = scale C u (fun w => (qi d i ^ w i)⁻¹) := by simp [action,gKinv]

lemma act_mem (hf : f ∈ cyclic C d u) (x : T r) : action C d u x f ∈ cyclic C d u := by
  induction x using FreeAlgebra.induction generalizing f with
  | grade0 a =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ hf
  | grade1 a =>
    cases a with
    | E i => rw [show FreeAlgebra.ι Kq (Gen.E i) = gE i from rfl, act_E]; exact cyclic_E hf i
    | F i => rw [show FreeAlgebra.ι Kq (Gen.F i) = gF i from rfl, act_F]; exact cyclic_F hf i
    | K i => rw [show FreeAlgebra.ι Kq (Gen.K i) = gK i from rfl, act_K]; exact scale_mem hf _
    | Kinv i => rw [show FreeAlgebra.ι Kq (Gen.Kinv i) = gKinv i from rfl, act_I]; exact scale_mem hf _
  | add a b p q' => rw [map_add,LinearMap.add_apply]; exact add_mem (p hf) (q' hf)
  | mul a b p q' => rw [map_mul,Module.End.mul_apply]; exact p (q' hf)

lemma act_rel_vec (hc : IsFiniteTypeCartan C d) (u : Wt r) (l : List (Fin r))
    {x y : T r} (h : UqRel C d x y) :
    action C d u x (vec C d u l) = action C d u y (vec C d u l) := by
  have hh := vec_hom C d u l
  have hR : (rep C d u).H (wt C u l) (vec C d u l) := hh
  cases h <;> simp only [map_mul,map_sub,map_sum,map_pow,map_smul,map_zero,map_one,
    Module.End.one_apply,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    act_K,act_I,act_E,act_F,scale_hom hh]
  case K_Kinv i => rw [smul_smul,
    inv_mul_cancel₀ (zpow_ne_zero _ (qi_ne d i)),one_smul]
  case Kinv_K i => rw [smul_smul,
    mul_inv_cancel₀ (zpow_ne_zero _ (qi_ne d i)),one_smul]
  case K_K i j => rw [smul_comm]
  case K_E i j =>
    rw [scale_hom (show homogeneous C u (wt C u l + alpha C j) ((rep C d u).E j (vec C d u l)) from raise_hom hh j),smul_smul,Pi.add_apply,
      zpow_add₀ (qi_ne d i),inv_mul_cancel_left₀ (zpow_ne_zero _ (qi_ne d i))]
    simp only [qi,alpha,← zpow_mul]
  case K_F i j =>
    rw [scale_hom (show homogeneous C u (wt C u l - alpha C j) ((rep C d u).F j (vec C d u l)) from lower_hom d hh j),smul_smul,Pi.sub_apply,
      sub_eq_add_neg,zpow_add₀ (qi_ne d i),inv_mul_cancel_left₀ (zpow_ne_zero _ (qi_ne d i))]
    simp only [qi,alpha,← zpow_mul,mul_neg]
  case E_F_same i =>
    rw [Strings.same _ hR,add_sub_cancel_left,← sub_smul,smul_smul,bracket]
  case E_F_diff i j e => exact Strings.diff _ hR i j e
  case serre_E i j e => exact serreE (u := u) hc l e
  case serre_F i j e => exact serreF hc hh e


def restrictAct (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) :
    T r →ₐ[Kq] Module.End Kq (cyclic C d u) where
  toFun x := (action C d u x).restrict (fun _ hf => act_mem hf x)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp
  commutes' a := by ext; simp [Algebra.algebraMap_eq_smul_one]

lemma restrict_rel (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    ∀ ⦃x y⦄, UqRel C d x y → restrictAct C d u x = restrictAct C d u y := by
  intro x y h
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change action C d u x v.val = action C d u y v.val
  obtain ⟨f,hf⟩ := v
  change action C d u x f = action C d u y f
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨l,rfl⟩ := hf; exact act_rel_vec hc u l h
  | zero => rw [map_zero,map_zero]
  | add a b _ _ p q' => rw [map_add,map_add,p,q']
  | smul a x _ ih => rw [map_smul,map_smul,ih]

def rho (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    Uq C d →ₐ[Kq] Module.End Kq (cyclic C d u) :=
  RingQuot.liftAlgHom Kq ⟨_, restrict_rel hc u⟩

lemma rho_mk (hc : IsFiniteTypeCartan C d) (u : Wt r) (x : T r) :
    rho hc u (mkU C d x) = restrictAct C d u x :=
  RingQuot.liftAlgHom_mkAlgHom_apply Kq _ (restrict_rel hc u) _

lemma rho_apply (hc : IsFiniteTypeCartan C d) (u : Wt r) (x : T r) (v : cyclic C d u) :
    (rho hc u (mkU C d x) v).val = action C d u x v.val := by rw [rho_mk]; rfl

section Basis
variable {V : Type} [AddCommGroup V] [Module Kq V] [Module.Finite Kq V]

lemma nil_finite (F : Module.End Kq V) (h : ∀ x, ∃ n : ℕ, (F ^ n) x = 0) : IsNilpotent F := by
  choose n hn using h
  let b := Module.finBasis Kq V
  refine ⟨∑ i, n (b i), b.ext fun i => ?_⟩
  have hle : n (b i) ≤ ∑ j, n (b j) := Finset.single_le_sum
    (f := fun j => n (b j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  generalize he : (∑ j, n (b j)) = N at *
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm,pow_add,Module.End.mul_apply,hn,map_zero]
  rfl

def coefficient (ρ : Uq C d →ₐ[Kq] Module.End Kq V) (v : V) (l : V →ₗ[Kq] Kq) :
    Uq C d →ₗ[Kq] Kq where
  toFun x := l (ρ x v)
  map_add' x y := by rw [map_add,LinearMap.add_apply,map_add]
  map_smul' a x := by simp

lemma mat_span {n : ℕ} (ρ : Uq C d →ₐ[Kq] Matrix (Fin n) (Fin n) Kq)
    (ht : IsType1 ρ) (hi : IsIntegrable ρ) (v : Fin n → Kq) (l : (Fin n → Kq) →ₗ[Kq] Kq)
    (f : Uq C d →ₗ[Kq] Kq) (hf : ∀ x, f x = l ((ρ x).mulVec v)) : f ∈ Oq C d := by
  have e : f = ∑ a, ∑ b, (l (Pi.single a 1) * v b) • matCoeff ρ a b := by
    ext x
    rw [hf]
    have ex (z : Fin n → Kq) : z = ∑ a, z a • (Pi.single a 1 : Fin n → Kq) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    rw [ex ((ρ x).mulVec v),map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,Matrix.mulVec,dotProduct,smul_eq_mul,Finset.sum_mul,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro b _
    change ρ x a b * v b * l (Pi.single a 1) = l (Pi.single a 1) * v b * ρ x a b
    ring
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,ρ,a,b,ht,hi,rfl⟩)

lemma coeff_mem (ρ : Uq C d →ₐ[Kq] Module.End Kq V) (v : V) (l : V →ₗ[Kq] Kq)
    {ι : Type} (b : ι → V) (hb : Submodule.span Kq (Set.range b) = ⊤)
    (ht : ∀ j, ∃ w : Wt r, ∀ i, ρ (mkU C d (gK i)) (b j) = qi d i ^ w i • b j)
    (hi : ∀ i, IsNilpotent (ρ (mkU C d (gE i))) ∧ IsNilpotent (ρ (mkU C d (gF i)))) :
    coefficient ρ v l ∈ Oq C d := by
  let n := Module.finrank Kq V
  let e : V ≃ₗ[Kq] (Fin n → Kq) := (Module.finBasis Kq V).equivFun
  let p := (LinearMap.toMatrixAlgEquiv' (n := Fin n) (R := Kq))
  let L := ((e.conjAlgEquiv Kq).trans p).toAlgHom
  let R := L.comp ρ
  have he (x : Uq C d) (z : V) : Matrix.toLin' (R x) (e z) = e (ρ x z) := by
    change (Matrix.toLinAlgEquiv' (LinearMap.toMatrixAlgEquiv' ((e.conjAlgEquiv Kq) (ρ x)))) (e z) = _
    rw [Matrix.toLinAlgEquiv'_toMatrixAlgEquiv', LinearEquiv.conjAlgEquiv_apply]
    simp
  apply mat_span R _ _ (e v) (l.comp e.symm.toLinearMap)
  · intro x
    change l (ρ x v) = l (e.symm (Matrix.toLin' (R x) (e v)))
    rw [he,LinearEquiv.symm_apply_apply]
  · apply top_unique
    intro y hy
    clear hy
    obtain ⟨z,rfl⟩ := e.surjective y
    have hz : z ∈ Submodule.span Kq (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      obtain ⟨w,hw⟩ := ht j
      apply Submodule.mem_iSup_of_mem w
      rw [weightSpace,Submodule.mem_iInf]
      intro i
      rw [LinearMap.mem_ker,map_sub,map_smul,LinearMap.sub_apply,he,hw,map_smul,
        LinearMap.smul_apply,Matrix.toLin'_one,LinearMap.id_apply,sub_self]
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ h k => rw [map_add]; exact add_mem h k
    | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  · intro i
    exact ⟨(hi i).1.map L,(hi i).2.map L⟩

end Basis

def vector (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (l : List (Fin r)) : cyclic C d u :=
  ⟨_, mem_cyclic C d u l⟩

lemma vectors_span (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) :
    Submodule.span Kq (Set.range (vector C d u)) = ⊤ := by
  apply top_unique
  rintro ⟨v,hv⟩ ht
  clear ht
  unfold cyclic at hv
  induction hv using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h
    exact Submodule.subset_span ⟨l,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ h k => exact Submodule.add_mem _ h k
  | smul a x _ h => exact Submodule.smul_mem _ a h

lemma nil_generator (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i)
    (a : T r) (h : ∀ l, ∃ n : ℕ, (action C d u a ^ n) (vec C d u l) = 0) :
    IsNilpotent (rho hc u (mkU C d a)) := by
  have := finite_cyclic hc hu
  apply nil_finite
  intro x
  suffices ∃ n : ℕ, (action C d u a ^ n) x.val = 0 by
    obtain ⟨n,hn⟩ := this
    refine ⟨n,Subtype.ext ?_⟩
    rw [← map_pow,← map_pow,rho_apply,map_pow,hn]
    rfl
  obtain ⟨f,hf⟩ := x
  change ∃ n : ℕ, (action C d u a ^ n) f = 0
  unfold cyclic at hf
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨l,rfl⟩ := hx; exact h l
  | zero => exact ⟨0,rfl⟩
  | add x y _ _ p q' =>
    obtain ⟨b,hb⟩ := p
    obtain ⟨c,hc'⟩ := q'
    exact ⟨b+c,by rw [map_add,kill_more hb (by omega),kill_more hc' (by omega),add_zero]⟩
  | smul b x _ h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,by rw [map_smul,hn,smul_zero]⟩


def topCoeff (hc : IsFiniteTypeCartan C d) (u : Wt r) : Uq C d →ₗ[Kq] Kq :=
  coefficient (rho hc u) (vector C d u []) ((LinearMap.proj []).comp (cyclic C d u).subtype)

lemma topCoeff_Oq (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) :
    topCoeff hc u ∈ Oq C d := by
  have := finite_cyclic hc hu
  refine coeff_mem _ _ _ _ (vectors_span C d u) ?_ ?_
  · intro l
    refine ⟨wt C u l,fun i => Subtype.ext ?_⟩
    rw [rho_apply, act_K]
    exact scale_hom (vec_hom C d u l) _
  intro i
  constructor
  · apply nil_generator hc hu
    intro l
    let n := (cnt l i).toNat + 1
    refine ⟨n, ?_⟩
    rw [act_E]
    change (raise i ^ n) (vec C d u l) = 0
    funext a
    by_contra he
    have e := congrFun (raise_many (vec_supported C d u l) i n a he) i
    rw [Pi.sub_apply,Pi.single_eq_same] at e
    have h := cnt_nonneg a i
    unfold n at e
    omega
  · apply nil_generator hc hu
    rw [act_F]; exact fun l => vec_kill hc hu l i

lemma topCoeff_apply (hc : IsFiniteTypeCartan C d) (u : Wt r) (x : T r) :
    topCoeff hc u (mkU C d x) = action C d u x (high r) [] := by
  exact congrFun (rho_apply hc u x (vector C d u [])) []

end Highest
section Strings
variable {V : Type} [AddCommGroup V] [Module Kq V]

namespace Strings
variable (R : Strings C d V) {w : Wt r} {x : V}
lemma merge_action (hd : ∀ j, 0 < d j) (i : Fin r) (k : ℤ) (a : ℕ) (v : ℕ → V) :
    qInt (qi d i) (a+1) • (∑ j ∈ Finset.range (a+2), chooseQ (qi d i) k j • v j) =
    (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (k+1) j •
        (qInt (qi d i) (a+1-j) • v j)) +
    bracket (qi d i) (k-a) • (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) k j • v (j+1)) := by
  have hh : (∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (k+1) j •
        (qInt (qi d i) (a+1-j) • v j)) =
      ∑ j ∈ Finset.range (a+2), chooseQ (qi d i) (k+1) j •
        (qInt (qi d i) (a+1-j) • v j) := by
    rw [Finset.sum_range_succ _ (a+1)]
    simp [qInt]
  rw [hh, Finset.smul_sum, Finset.sum_range_succ', Finset.sum_range_succ' _ (a+1)]
  simp only [chooseQ_zero, one_smul, Nat.sub_zero]
  rw [add_right_comm _ (qInt _ _ • _) _, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [smul_smul, int_bracket, Nat.cast_succ, chooseQ_cross hd, int_bracket, Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
  rw [smul_smul,smul_smul,← add_smul]
  congr 1
  ring

def dp (d : Wt r) (i : Fin r) (D : Module.End Kq V) (n : ℕ) : Module.End Kq V :=
  (qFact (qi d i) n)⁻¹ • (D ^ n)

@[simp] lemma dp_zero (d : Wt r) (i : Fin r) (D : Module.End Kq V) : dp d i D 0 = 1 := by
  simp [dp,qFact]

lemma dp_next (hd : ∀ i, 0 < d i) (i : Fin r) (D : Module.End Kq V) (n : ℕ) (x : V) :
    dp d i D n (D x) = qInt (qi d i) (n+1) • dp d i D (n+1) x := by
  rw [dp,dp,LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,fact_succ,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ (int_nonzero hd i n),one_mul,pow_succ,Module.End.mul_apply]

lemma same_dp (hc : IsFiniteTypeCartan C d) (hx : R.H w x) (i : Fin r) (n : ℕ) :
    R.E i (dp d i (R.F i) (n+1) x) = dp d i (R.F i) (n+1) (R.E i x) +
      bracket (qi d i) (w i - n) • dp d i (R.F i) n x := by
  simp only [dp,LinearMap.smul_apply,map_smul,R.same_pow hc hx,smul_add,smul_smul]
  congr 2
  rw [fact_succ]
  have h := int_nonzero hc.2.2.1 i n
  have h' := fact_nonzero hc.2.2.1 i n
  field_simp

def times (i : Fin r) (a b j : ℕ) (x : V) :=
  if j ≤ b then dp d i (R.F i) (b-j) (dp d i (R.E i) (a-j) x) else 0

lemma straight (hc : IsFiniteTypeCartan C d) (hx : R.H w x) (i : Fin r) (a b : ℕ) :
    dp d i (R.E i) a (dp d i (R.F i) b x) =
    ∑ j ∈ Finset.range (a+1), chooseQ (qi d i) (w i + a - b) j • R.times i a b j x := by
  induction a generalizing x w b with
  | zero => simp [times]
  | succ a ih =>
    cases b with
    | zero =>
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp [times]
      · intro j _ hj; simp [times,hj]
    | succ b =>
      have hd := hc.2.2.1
      apply (smul_right_injective V (int_nonzero hd i a))
      dsimp only
      rw [← dp_next hd, R.same_dp hc hx, map_add, map_smul,
        ih (R.up hx i) (b+1), ih hx b]
      have e := merge_action hd i (w i+a-b) a (fun j => R.times i (a+1) (b+1) j x)
      rw [Nat.cast_succ,Nat.cast_succ,show w i+(↑a+1)-(↑b+1) = w i+↑a-↑b by omega, e]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have := Finset.mem_range.mp hj
        rw [Pi.add_apply,show alpha C i i = 2 from hc.1 i,
          show w i + 2 + ↑a - (↑b+1) = w i+↑a-↑b+1 by omega]
        by_cases hjb : j ≤ b+1
        · rw [times,times,if_pos hjb,if_pos hjb, show a+1-j = a-j+1 by omega, dp_next hd,map_smul]
        simp [times,hjb]
      · simp only [show w i+↑a-↑b-↑a = w i-↑b by omega,times,
          Nat.add_sub_add_right, Nat.add_le_add_iff_right]

lemma straight_diff (hx : R.H w x) {i j : Fin r} (h : i ≠ j) (a b : ℕ) :
    dp d i (R.E i) a (dp d j (R.F j) b x) =
      dp d j (R.F j) b (dp d i (R.E i) a x) := by
  have e : (R.E i ^ a) ((R.F j ^ b) x) = (R.F j ^ b) ((R.E i ^ a) x) := by
    induction a generalizing x w with
    | zero => rfl
    | succ a ih =>
      rw [pow_succ,Module.End.mul_apply,Module.End.mul_apply,R.diff_pow hx h b,ih (R.up hx i)]
  simp only [dp,LinearMap.smul_apply,map_smul,e]
  rw [smul_comm]

end Strings
end Strings
namespace Highest
variable {u w : Wt r} {f : Space r}
open Strings

inductive Seed (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) : Wt r → Space r → Prop
  | start : Seed C d u u (high r)
  | next {w : Wt r} {f : Space r} (h : Seed C d u w f) (i : Fin r) (n : ℕ) :
    Seed C d u (w - n • alpha C i) (dp d i ((rep C d u).F i) n f)

lemma Seed.hom (h : Seed C d u w f) : homogeneous C u w f := by
  induction h with
  | start => exact high_hom _ _
  | @next v g h i n ih =>
    intro l hl
    simp only [dp,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul] at hl
    have hx := (rep C d u).down_pow (w := v) (x := g) ih i n
    exact hx l (right_ne_zero_of_mul hl)

def lattice (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) : Submodule Aq (Space r) :=
  Submodule.span Aq {g | ∃ w, Seed C d u w g}

lemma Seed.mem (h : Seed C d u w f) : f ∈ lattice C d u := Submodule.subset_span ⟨_,h⟩

lemma lattice_eval (h : f ∈ lattice C d u) : f [] ∈ Aq := by
  unfold lattice at h
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨w,h⟩ := h
    induction h with
    | start => simp [high]
    | next h i n ih =>
      cases n with
      | zero => rw [dp_zero,Module.End.one_apply]; exact ih
      | succ n =>
        rw [dp,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,pow_succ',Module.End.mul_apply]
        change _ * lower C d u i _ [] ∈ Aq
        rw [lower_nil,mul_zero]; exact Aq.zero_mem
  | zero => exact Aq.zero_mem
  | add x y _ _ p q' => exact Aq.add_mem p q'
  | smul a x _ p => exact Aq.mul_mem a.property p

lemma preserve_lattice (D : Module.End Kq (Space r))
    (h : ∀ {w f}, Seed C d u w f → D f ∈ lattice C d u)
    (hf : f ∈ lattice C d u) : D f ∈ lattice C d u := by
  unfold lattice at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨_,h'⟩ := hf; exact h h'
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ p q' => rw [map_add]; exact add_mem p q'
  | smul a x _ p =>
    change D ((a : Kq) • x) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ a p

lemma lattice_F (h : f ∈ lattice C d u) (i : Fin r) (n : ℕ) :
    dp d i ((rep C d u).F i) n f ∈ lattice C d u :=
  preserve_lattice _ (fun h => (h.next i n).mem) h

lemma lattice_scale (h : f ∈ lattice C d u) (z : Wt r → Kq) (hz : ∀ w, z w ∈ Aq) :
    scale C u z f ∈ lattice C d u := by
  apply preserve_lattice _ _ h
  intro w g hg
  rw [scale_hom hg.hom]
  exact Submodule.smul_mem _ (⟨_,hz w⟩ : Aq) hg.mem

lemma lattice_E (hc : IsFiniteTypeCartan C d) (hf : f ∈ lattice C d u) (i : Fin r) (a : ℕ) :
    dp d i ((rep C d u).E i) a f ∈ lattice C d u := by
  apply preserve_lattice _ _ hf
  intro w g hg
  induction hg generalizing a with
  | start =>
    cases a with
    | zero => rw [dp_zero,Module.End.one_apply]; exact Seed.mem .start
    | succ a =>
      rw [dp,LinearMap.smul_apply,pow_succ,Module.End.mul_apply,
        show (rep C d u).E i (high r) = 0 from raise_high i,map_zero,smul_zero]
      exact zero_mem _
  | @next v g h j b ih =>
    have hx : (rep C d u).H v g := h.hom
    by_cases e : i = j
    · subst j
      rw [Strings.straight _ hc hx]
      apply Submodule.sum_mem
      intro k _
      refine Submodule.smul_mem (lattice C d u)
        (⟨_,chooseQ_mem hc.2.2.1 i _ k⟩ : Aq) ?_
      rw [times]
      split
      · exact lattice_F (ih _) _ _
      · exact zero_mem _
    rw [Strings.straight_diff _ hx e]
    exact lattice_F (ih _) _ _

lemma lattice_UA (hc : IsFiniteTypeCartan C d) {x : Uq C d} (hx : x ∈ UA C d)
    (v : cyclic C d u) (hv : v.val ∈ lattice C d u) :
    (rho hc u x v).val ∈ lattice C d u := by
  unfold UA at hx
  induction hx using Subring.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with (((((⟨a, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨⟨i, n⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩))
    · rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply]
      exact Submodule.smul_mem _ a hv
    · change (rho hc u (divE C d i n) v).val ∈ lattice C d u
      rw [divE,← map_pow, ← map_smul,rho_apply,map_smul,map_pow,act_E]
      exact lattice_E hc hv _ _
    · change (rho hc u (divF C d i n) v).val ∈ lattice C d u
      rw [divF,← map_pow, ← map_smul,rho_apply,map_smul,map_pow,act_F]
      exact lattice_F hv _ _
    · rw [rho_apply,act_K]
      exact lattice_scale hv _ fun w => qi_mem d i (w i)
    · rw [rho_apply,act_I]
      exact lattice_scale hv _ fun w => by rw [← zpow_neg]; exact qi_mem d i _
  | zero => rw [map_zero,LinearMap.zero_apply]; exact (lattice C d u).zero_mem
  | one => rw [map_one,Module.End.one_apply]; exact hv
  | add x y _ _ p q' => rw [map_add, LinearMap.add_apply]; exact (lattice C d u).add_mem (p v hv) (q' v hv)
  | neg x _ p => rw [map_neg,LinearMap.neg_apply]; exact (lattice C d u).neg_mem (p v hv)
  | mul x y _ _ p q' => rw [map_mul,Module.End.mul_apply]; exact p _ (q' v hv)

lemma topCoeff_integral (hc : IsFiniteTypeCartan C d) (u : Wt r) (x : Uq C d) (hx : x ∈ UA C d) :
    topCoeff hc u x ∈ Aq :=
  lattice_eval (lattice_UA hc hx (vector C d u []) (Seed.mem .start))

def topDual (hc : IsFiniteTypeCartan C d) (u : Wt r) : Dual r :=
  toConvT C d (topCoeff hc u)

lemma topDual_mem (hc : IsFiniteTypeCartan C d) (hu : ∀ i, 0 ≤ u i) :
    topDual hc u ∈ OA C d :=
  Subring.subset_closure ⟨_, topCoeff_Oq hc hu, topCoeff_integral hc u, rfl⟩

lemma topDual_eval (hc : IsFiniteTypeCartan C d) (u : Wt r) (x : T r) :
    (topDual hc u).ofConv x = action C d u x (high r) [] := topCoeff_apply hc u x


lemma topDual_one (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    (topDual hc u).ofConv 1 = 1 := by rw [topDual_eval,map_one,Module.End.one_apply]; simp [high]

lemma topDual_E (hc : IsFiniteTypeCartan C d) (u : Wt r) (i : Fin r) (x : T r) :
    (topDual hc u).ofConv (x * gE i) = 0 := by
  rw [topDual_eval,map_mul,Module.End.mul_apply,act_E,show (rep C d u).E i (high r) = 0
    from raise_high i, map_zero]; rfl

lemma topDual_F (hc : IsFiniteTypeCartan C d) (u : Wt r) (i : Fin r) (x : T r) :
    (topDual hc u).ofConv (gF i * x) = 0 := by
  rw [topDual_eval,map_mul,Module.End.mul_apply,act_F]; rfl

lemma topDual_K (hc : IsFiniteTypeCartan C d) (u : Wt r) (i : Fin r) (x : T r) :
    (topDual hc u).ofConv (gK i * x) = qi d i ^ u i * (topDual hc u).ofConv x ∧
    (topDual hc u).ofConv (x * gK i) = qi d i ^ u i * (topDual hc u).ofConv x := by
  rw [topDual_eval,topDual_eval,topDual_eval,map_mul,map_mul,act_K,Module.End.mul_apply,
    Module.End.mul_apply,scale_hom (high_hom C u),map_smul]
  exact ⟨rfl,rfl⟩


lemma act_tor (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (h : homogeneous C u w f)
    (z : Tor r) : action C d u (tor r z) f = charHom d w z • f := by
  induction z using FreeMonoid.inductionOn with
  | one => simp
  | of i =>
    change action C d u (gK i) f = qi d i ^ w i • f
    rw [act_K,scale_hom h]
  | mul a b ha hb => rw [map_mul,map_mul,Module.End.mul_apply,hb,map_smul,ha,
      smul_smul,mul_comm,map_mul]

lemma topDual_piece (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    piece d u (topDual hc u) 1 1 = 1 := by
  have e : series (topDual hc u) 1 1 = charFn d u := by
    funext z
    rw [series,one_mul,mul_one,topDual_eval,act_tor _ _ (high_hom C u)]
    simp [high,charFn]
  rw [piece,e,coeffs_char hc.2.2.1,Finsupp.single_eq_same]

lemma topDual_at (o : OrderingKey C) (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    At o d u (topDual hc u) := by
  let s := {w | o.rank w ≤ o.rank u}
  have hw (l : List (Fin r)) : wt C u l ∈ s := by
    change o.rank (wt C u l) ≤ o.rank u
    induction l with
    | nil => exact le_rfl
    | cons i l ih =>
      rw [wt,map_sub]
      exact (sub_le_self _ (o.roots i).le).trans ih
  have h (x : T r) (v : Space r) (hv : v ∈ cyclic C d u) :
      (fun z => action C d u x (action C d u (tor r z) v) []) ∈ band d s := by
    unfold cyclic at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l,rfl⟩ := hv
      have e : (fun z => action C d u x (action C d u (tor r z) (vec C d u l)) []) =
          action C d u x (vec C d u l) [] • charFn d (wt C u l) := by
        funext z
        rw [act_tor C d (vec_hom _ _ _ _),map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
          smul_eq_mul,mul_comm]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hw l,rfl⟩)
    | zero =>
      simp only [map_zero,Pi.zero_apply]
      exact (band d s).zero_mem
    | add a b _ _ p q' =>
      simp only [map_add,Pi.add_apply]
      exact (band d s).add_mem p q'
    | smul a b _ p =>
      simp only [map_smul,Pi.smul_apply]
      exact (band d s).smul_mem a p
  rintro w ⟨x,y,he⟩
  by_contra hh
  apply he
  apply vanish hc.2.2.1 (s := s) _ hh
  have es : series (topDual hc u) x y =
      (fun z => action C d u x (action C d u (tor r z) (action C d u y (high r))) []) := by
    funext z
    rw [series,topDual_eval,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply]
  rw [es]
  exact h x _ (act_mem (mem_cyclic C d u []) y)

end Highest
end Spectrum
end IntegralCoordinates

namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)

lemma piece_scalar (d w : Wt r) (z : Kq) (f : Dual r) :
    piece d w (z • f) = z • piece d w f := by
  funext x y
  have e : series (z • f) x y = z • series f x y := rfl
  rw [piece, e, map_smul, Finsupp.smul_apply]
  rfl

lemma at_scalar {f : Dual r} {w : Wt r} (hf : At o d w f) (z : Kq) : At o d w (z • f) := by
  rintro v ⟨x,y,h⟩
  rw [piece_scalar, Pi.smul_apply, Pi.smul_apply,smul_eq_mul] at h
  exact hf v ⟨x,y,right_ne_zero_of_mul h⟩

def gradedMod (d : Wt r) : Submodule Aq (Wt r → Block r) where
  __ := graded o d
  smul_mem' := by
    intro b m hm
    constructor
    · apply hm.1.subset
      intro v hv e
      apply hv
      rw [Pi.smul_apply,show m v = 0 from e, smul_zero]
    intro v
    obtain ⟨f,_,p,e⟩ := hm.2 v
    refine ⟨⟨_,oa_scalar b.property f.property⟩, Submodule.mem_top, at_scalar o p _, ?_⟩
    change piece d v ((b:Kq) • f.val) = (b:Kq) • m v
    rw [piece_scalar,e]

instance gradedModule (d : Wt r) : Module Aq (graded o d) :=
  inferInstanceAs (Module Aq (gradedMod o d))

lemma scalar_val (a : Aq) (m : graded o d) (w : Wt r) :
    (a • m : graded o d).val w = (a:Kq) • m.val w := rfl

lemma prod_scalar (a b : Block r) (c : Kq) :
    prod a (c • b) = c • prod a b := by
  funext x y
  simp only [prod,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

abbrev EndRing (d : Wt r) := Module.End Aq (graded o d)

def left (hd : ∀ i, 0 < d i) (v : Wt r) (f : OA C d) (hf : At o d v f.val) :
    EndRing o d where
  toFun m := ⟨fun w => prod (piece d v f.val) (m.val (w-v)), by
    constructor
    · apply (m.property.1.image (v+·)).subset
      intro w hw
      refine ⟨w-v, ?_, add_sub_cancel _ _⟩
      intro e
      apply hw
      change prod _ (m.val (w-v)) = 0
      rw [show m.val (w-v) = 0 from e, prod_zero]
    intro w
    obtain ⟨u,rfl⟩ : ∃ u, v+u = w := ⟨w-v,add_sub_cancel _ _⟩
    obtain ⟨g,_,p,e⟩ := m.property.2 u
    refine ⟨f*g,Submodule.mem_top,at_mul o hd (oa_reg f.property) (oa_reg g.property) hf p,?_⟩
    dsimp only
    rw [add_sub_cancel_left,← e]
    exact lead_prod o hd (oa_reg f.property) (oa_reg g.property) hf p⟩
  map_add' m n := by
    apply Subtype.ext
    funext w
    exact prod_add _ _ _
  map_smul' c m := by
    apply Subtype.ext
    funext w
    exact prod_scalar _ _ (c:Kq)

lemma left_acts (hd : ∀ i, 0 < d i) (v : Wt r) (f : OA C d) (hf : At o d v f.val) :
    ActsBy o (left o hd v f hf) v f := by
  refine ⟨hf,fun m w => ?_⟩
  change prod _ (m.val (v+w-v)) = _
  rw [add_sub_cancel_left]

lemma acts_unique {a b : EndRing o d} {v : Wt r} {f g : OA C d}
    (ha : ActsBy o a v f) (hb : ActsBy o b v g) (e : piece d v f.val = piece d v g.val) :
    a = b := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext w
  obtain ⟨u,rfl⟩ : ∃ u, v+u = w := ⟨w-v,add_sub_cancel _ _⟩
  exact (ha.2 m u).trans (by rw [e,← hb.2];rfl)

lemma acts_mul (hd : ∀ i, 0 < d i) {a b : EndRing o d} {u v : Wt r} {f g : OA C d}
    (ha : ActsBy o a u f) (hb : ActsBy o b v g) :
    ActsBy o (a*b) (u+v) (f*g) := by
  have p := at_mul o hd (oa_reg f.property) (oa_reg g.property) ha.1 hb.1
  refine ⟨p,fun m w => ?_⟩
  rw [mul_smul,add_assoc,ha.2,hb.2]
  obtain ⟨h,_,t,e⟩ := m.property.2 w
  rw [← e,← lead_prod o hd (oa_reg g.property) (oa_reg h.property) hb.1 t,
    ← lead_prod o hd (oa_reg f.property) (mul_reg (oa_reg g.property) (oa_reg h.property))
      ha.1 (at_mul o hd (oa_reg g.property) (oa_reg h.property) hb.1 t),
    ← lead_prod o hd (oa_reg (f*g).property) (oa_reg h.property) p t,
    ← add_assoc,← mul_assoc]
  rfl


lemma acts_zero {a : EndRing o d} {v : Wt r} {f : OA C d}
    (ha : ActsBy o a v f) (e : piece d v f.val = 0) : a = 0 := by
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext z
  obtain ⟨w,rfl⟩ : ∃ w, v+w=z := ⟨z-v,add_sub_cancel _ _⟩
  change (a • m : graded o d).val (v+w) = 0
  rw [ha.2,e]
  funext x y
  simp [prod]

lemma acts_add {a b : EndRing o d} {v : Wt r} {f g : OA C d}
    (ha : ActsBy o a v f) (hb : ActsBy o b v g) :
    ActsBy o (a+b) v (f+g) := by
  refine ⟨at_add o ha.1 hb.1,fun m w => ?_⟩
  change (a • m : graded o d).val (v+w) + (b • m : graded o d).val (v+w) =
    prod (piece d v (f.val+g.val)) (m.val w)
  rw [ha.2,hb.2]
  funext x y
  simp [prod,piece_add,add_mul,Finset.sum_add_distrib]

lemma acts_scalar {a : EndRing o d} {v : Wt r} {f : OA C d}
    (ha : ActsBy o a v f) (b : Aq) :
    ActsBy o (b • a) v ⟨_,oa_scalar b.property f.property⟩ := by
  refine ⟨at_scalar o ha.1 _,fun m w => ?_⟩
  change (b • (a • m) : graded o d).val (v+w) =
    prod (piece d v ((b:Kq) • f.val)) (m.val w)
  rw [scalar_val,ha.2,piece_scalar]
  funext x y
  simp [prod,Finset.mul_sum,mul_assoc]

lemma acts_subring (A : Subalgebra Aq (EndRing o d)) (a : A) (v : Wt r) (f : OA C d)
    (ha : ActsBy o a.val v f) : ActsBy o a v f := ha


def baseAct (hc : IsFiniteTypeCartan C d) (i : Fin r) : EndRing o d :=
  left o hc.2.2.1 (delta i)
    ⟨Highest.topDual hc (delta i), Highest.topDual_mem hc (fun j => by
      by_cases e : j = i <;> simp [delta,e])⟩ (Highest.topDual_at o hc _)

lemma normalized_of_mem (hc : IsFiniteTypeCartan C d) (A : Subalgebra Aq (EndRing o d))
    (hb : ∀ i, baseAct o hc i ∈ A) : Normalized (d := d) o A := by
  intro i
  refine ⟨⟨_,hb i⟩,⟨_, Highest.topDual_mem hc (u := delta i) (fun j => by
    by_cases e : j = i <;> simp [delta,e])⟩,?_,Highest.topDual_piece hc _⟩
  exact acts_subring o A _ _ _ (left_acts o hc.2.2.1 (delta i) _ (Highest.topDual_at o hc _))

lemma scalar_subring (A : Subalgebra Aq (EndRing o d)) :
    ScalarActs (d := d) o A := by
  intro b m w
  change ((algebraMap Aq (EndRing o d) b) m).val w = _
  rw [Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,Module.End.one_apply]
  exact scalar_val o b m w

end IntegralCoordinates.Spectrum

namespace IntegralCoordinates.Spectrum

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}

open scoped Coalgebra

def Diff (f : Dual r) : Prop :=
  ∀ i j, i ≠ j → f.ofConv (gE i * gF j) = f.ofConv (gF j * gE i)

lemma diff_mul (hc : IsFiniteTypeCartan C d) (hf : Laws C d f)
    (hg : Laws C d (sw g)) (p : Diff f) (t : Diff g) : Diff (f*g) := by
  intro i j hij
  have hi : g.ofConv (gKinv j * gE i) = q ^ (-(d i * C i j)) * g.ofConv (gE i * gKinv j) := by
    simpa only [sw, WithConv.ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      map_mul, swK, swF, hc.2.2.2.1 j i] using hg.kf j i
  have eq (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  simp only [eq, map_mul, comul_E, comul_F, mul_add, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, map_add, pair_tmul, one_mul, mul_one,
    hf.kf, hi, p i j hij, t i j hij]
  ring

lemma diff_sum {ι : Type} {p : ι → Dual r} {s : Finset ι}
    (hp : ∀ i, Diff (p i)) : Diff (∑ i ∈ s, p i) := by
  intro i j h
  simp only [WithConv.ofConv_sum, LinearMap.sum_apply, fun k => hp k i j h]

lemma oa_diff (hc : IsFiniteTypeCartan C d) (h : f ∈ OA C d) :
    ∀ x y, Diff (trans f x y) := by
  unfold OA at h
  induction h using Subring.closure_induction with
  | mem f h =>
    obtain ⟨g,_,_,rfl⟩ := h
    intro x y i j hij
    change g (mkU C d (x * (gE i * gF j) * y)) = g (mkU C d (x * (gF j * gE i) * y))
    rw [map_mul (mkU C d),map_mul (mkU C d),rel (UqRel.E_F_diff (C := C) (d := d) i j hij),← map_mul (mkU C d),← map_mul (mkU C d)]
  | zero => exact fun _ _ _ _ _ => rfl
  | one =>
    intro x y i j _
    change counitT r (x * (gE i * gF j) * y) = counitT r (x * (gF j * gE i) * y)
    rw [map_mul,map_mul,map_mul,map_mul,map_mul,map_mul,mul_comm (counitT r (gE i))]
  | add f g _ _ p t =>
    intro x y i j hij
    exact congrArg₂ (· + ·) (p x y i j hij) (t x y i j hij)
  | neg f _ p =>
    intro x y i j hij
    exact congrArg Neg.neg (p x y i j hij)
  | mul f g hf hg p t =>
    intro x y
    rw [trans_mul f g (ℛ Kq x) (ℛ Kq y)]
    have s (a b : T r) : Laws C d (sw (trans g a b)) := by
      have e : sw (trans g a b) = trans (sw g) (swapT r a) (swapT r b) := by
        apply WithConv.ext
        ext z
        simp only [sw,trans,WithConv.ofConv_toConv,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
          LinearMap.mulLeft_apply,LinearMap.mulRight_apply,map_mul,swapT_sq]
      rw [e]; exact oa_laws (sw_mem hg) _ _
    exact diff_sum fun _ => diff_sum fun _ =>
      diff_mul hc (oa_laws hf _ _) (s _ _) (p _ _) (t _ _)


def side (d : Wt r) (b : Bool) (w : Wt r) (f : Dual r) : Prop :=
  ∀ i, tr b (gK i) f = qi d i ^ w i • f

def upT (b : Bool) (i : Fin r) := if b then gE i else gF i
def dnT (b : Bool) (i : Fin r) := if b then gF i else gE i
def up (b : Bool) (i : Fin r) := tr b (upT b i)
def dn (b : Bool) (i : Fin r) := tr b (dnT b i)

lemma tr_opp (b : Bool) (a c : T r) (f : Dual r) :
    tr (!b) a (tr b c f) = tr b c (tr (!b) a f) := by
  apply WithConv.ext
  ext x
  cases b <;> simp only [Bool.not_true,Bool.not_false,tr_l,tr_r,mul_assoc]

lemma side_other {b : Bool} {w : Wt r} (hw : side d (!b) w f) (a : T r) :
    side d (!b) w (tr b a f) := by
  intro i
  rw [tr_opp,hw i,map_smul]

lemma tr_same (hf : AllLaws C d f) (b : Bool) (i : Fin r) :
    up b i (dn b i f) = dn b i (up b i f) +
      (qi d i - (qi d i)⁻¹)⁻¹ • (tr b (gK i) f - tr b (gKinv i) f) := by
  apply WithConv.ext
  ext x
  cases b
  · simpa only [up,dn,upT,dnT,Bool.false_eq_true,if_false,tr_l,WithConv.ofConv_add,
      WithConv.ofConv_smul,WithConv.ofConv_sub,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      smul_eq_mul,trans_apply,one_mul,mul_assoc] using sub_eq_iff_eq_add'.mp ((hf 1 x).ef i)
  · simpa only [up,dn,upT,dnT,if_true,tr_r,WithConv.ofConv_add,WithConv.ofConv_smul,
      WithConv.ofConv_sub,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      smul_eq_mul,trans_apply,mul_one,mul_assoc] using sub_eq_iff_eq_add'.mp ((hf x 1).ef i)

lemma tr_diff (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (b : Bool)
    {i j : Fin r} (h : i ≠ j) : up b i (dn b j f) = dn b j (up b i f) := by
  apply WithConv.ext
  ext x
  cases b
  · simpa only [up,dn,upT,dnT,Bool.false_eq_true,if_false,tr_l,trans_apply,one_mul,mul_assoc]
      using oa_diff hc hf 1 x j i h.symm
  · simpa only [up,dn,upT,dnT,if_true,tr_r,trans_apply,mul_one,mul_assoc]
      using oa_diff hc hf x 1 i j h

lemma side_inv {b : Bool} {w : Wt r} (hf : AllLaws C d f) (hw : side d b w f) (i : Fin r) :
    tr b (gKinv i) f = (qi d i ^ w i)⁻¹ • f := by
  symm
  apply (inv_smul_eq_iff₀ (zpow_ne_zero _ (qi_ne d i))).mpr
  rw [← map_smul, ← hw i]
  apply WithConv.ext
  ext x
  cases b
  · simpa only [tr_l, trans_apply, one_mul,mul_assoc] using ((hf 1 x).ki i).symm
  · simpa only [tr_r, trans_apply, mul_one,mul_assoc] using ((hf x 1).ik i).symm

lemma side_up {b : Bool} {w : Wt r} (hf : AllLaws C d f) (hw : side d b w f) (i : Fin r) :
    side d b (w + alpha C i) (up b i f) := by
  intro j
  rw [Pi.add_apply,zpow_add₀ (qi_ne d j),mul_comm,← smul_smul,← map_smul,← hw j]
  apply WithConv.ext
  ext x
  cases b
  · have e := (hf 1 x).kf j i
    simp only [up,upT,Bool.false_eq_true,if_false,tr_l,WithConv.ofConv_smul,LinearMap.smul_apply,
      smul_eq_mul,trans_apply,one_mul,mul_assoc,zpow_neg,alpha,qi,← zpow_mul] at e ⊢
    rw [e,mul_inv_cancel_left₀ (zpow_ne_zero _ q_nonzero)]
  · simpa only [up,upT,if_true,tr_r,WithConv.ofConv_smul,LinearMap.smul_apply,smul_eq_mul,
      trans_apply,mul_one,mul_assoc,alpha,qi,← zpow_mul] using (hf x 1).ke j i

lemma side_dn {b : Bool} {w : Wt r} (hf : AllLaws C d f) (hw : side d b w f) (i : Fin r) :
    side d b (w - alpha C i) (dn b i f) := by
  intro j
  rw [Pi.sub_apply,sub_eq_add_neg,zpow_add₀ (qi_ne d j),mul_comm,← smul_smul,← map_smul,← hw j]
  apply WithConv.ext
  ext x
  cases b
  · have e := (hf 1 x).ke j i
    simp only [dn,dnT,Bool.false_eq_true,if_false,tr_l,WithConv.ofConv_smul,LinearMap.smul_apply,
      smul_eq_mul,trans_apply,one_mul,mul_assoc,zpow_neg,alpha,qi,← zpow_mul] at e ⊢
    rw [e,inv_mul_cancel_left₀ (zpow_ne_zero _ q_nonzero)]
  · simpa only [dn,dnT,if_true,tr_r,WithConv.ofConv_smul,LinearMap.smul_apply,smul_eq_mul,
      trans_apply,mul_one,mul_assoc,alpha,qi,← zpow_mul,mul_neg] using (hf x 1).kf j i

lemma tr_basic (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (b : Bool) (i : Fin r) :
    tr b (gE i) f ∈ OA C d ∧ tr b (gF i) f ∈ OA C d := by
  have h := int_nonzero hc.2.2.1 i 0
  have e : qInt (qi d i) 1 = 1 := by
    simp only [Nat.zero_add, qInt, pow_one] at h ⊢
    apply div_self
    intro he
    rw [he, div_zero] at h
    contradiction
  simpa [divT,qFact,e] using And.intro (tr_divE hc b i 1 hf) (tr_divF hc b i 1 hf)

def stringsAt (hc : IsFiniteTypeCartan C d) (b : Bool) : Strings C d (Dual r) where
  H w f := f ∈ OA C d ∧ side d b w f
  E := up b
  F := dn b
  up := by
    intro w f h i
    refine ⟨?_,side_up (oa_laws h.1) h.2 i⟩
    unfold up upT
    split
    · exact (tr_basic hc h.1 b i).1
    · exact (tr_basic hc h.1 b i).2
  down := by
    intro w f h i
    refine ⟨?_,side_dn (oa_laws h.1) h.2 i⟩
    unfold dn dnT
    split
    · exact (tr_basic hc h.1 b i).2
    · exact (tr_basic hc h.1 b i).1
  same := by
    intro w f h i
    rw [tr_same (oa_laws h.1),h.2 i,side_inv (oa_laws h.1) h.2,← sub_smul,smul_smul,bracket]
  diff := fun h _ _ e => tr_diff hc h.1 b e

abbrev Root (r : ℕ) := Bool × Fin r
abbrev Weight (r : ℕ) := Bool → Wt r

def rt (C : Matrix (Fin r) (Fin r) ℤ) (i : Root r) : Weight r :=
  fun b => if b = i.1 then alpha C i.2 else 0

def outerWt (d : Wt r) (v : Weight r) (f : Dual r) := ∀ b, side d b (v b) f
variable {v : Weight r}

def raiseAt (i : Root r) := up i.1 i.2
def lowerAt (i : Root r) := dn i.1 i.2

lemma raise_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (i : Root r) :
    raiseAt i f ∈ OA C d := by
  unfold raiseAt up upT
  split
  · exact (tr_basic hc hf i.1 i.2).1
  · exact (tr_basic hc hf i.1 i.2).2

lemma lower_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (i : Root r) :
    lowerAt i f ∈ OA C d := by
  unfold lowerAt dn dnT
  split
  · exact (tr_basic hc hf i.1 i.2).2
  · exact (tr_basic hc hf i.1 i.2).1

lemma raise_weight (hf : f ∈ OA C d) (hw : outerWt d v f) (i : Root r) :
    outerWt d (v+rt C i) (raiseAt i f) := by
  intro b
  rw [Pi.add_apply, rt]
  by_cases e : b = i.1
  · subst b; rw [if_pos rfl]; exact side_up (oa_laws hf) (hw _) _
  obtain rfl : b = !i.1 := by cases b <;> cases h : i.1 <;> simp_all
  rw [if_neg e, add_zero]
  exact side_other (hw _) _

lemma lower_weight (hf : f ∈ OA C d) (hw : outerWt d v f) (i : Root r) :
    outerWt d (v-rt C i) (lowerAt i f) := by
  intro b
  rw [Pi.sub_apply, rt]
  by_cases e : b = i.1
  · subst b; rw [if_pos rfl]; exact side_dn (oa_laws hf) (hw _) _
  obtain rfl : b = !i.1 := by cases b <;> cases h : i.1 <;> simp_all
  rw [if_neg e, sub_zero]
  exact side_other (hw _) _

lemma commute_outer (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hw : outerWt d v f)
    (i j : Root r) : raiseAt i (lowerAt j f) = lowerAt j (raiseAt i f) +
      (if i = j then bracket (qi d i.2) (v i.1 i.2) else 0) • f := by
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  by_cases he : a = b
  · subst a
    by_cases hi : i = j
    · subst j
      rw [if_pos rfl]
      exact (stringsAt hc b).same (w := v b) (x := f) ⟨hf,hw b⟩ i
    rw [if_neg (by simp [hi]),zero_smul,add_zero]
    exact tr_diff hc hf b hi
  rw [if_neg (by simp [he]),zero_smul,add_zero]
  have : a = !b := by cases a <;> cases b <;> simp_all
  subst a
  exact tr_opp b _ _ _

def chain : List (Root r) → Module.End Kq (Dual r)
  | [] => 1
  | i::l => chain l * raiseAt i

@[simp] lemma chain_nil (f : Dual r) : chain [] f = f := rfl
lemma chain_cons (i : Root r) (l : List (Root r)) (f : Dual r) :
    chain (i::l) f = chain l (raiseAt i f) := rfl

def unseen (p : Dual r →ₗ[Kq] Kq) (f : Dual r) := ∀ l, p (chain l f) = 0

lemma unseen_raise {p : Dual r →ₗ[Kq] Kq} (h : unseen p f) (i : Root r) :
    unseen p (raiseAt i f) := fun l => h (i::l)

lemma unseen_lower (hc : IsFiniteTypeCartan C d) {p : Dual r →ₗ[Kq] Kq}
    (hf : f ∈ OA C d) (hw : outerWt d v f) (h : unseen p f)
    (h0 : ∀ l i, p (lowerAt i (chain l f)) = 0) (i : Root r) : unseen p (lowerAt i f) := by
  intro l
  induction l generalizing v f with
  | nil => exact h0 [] i
  | cons j l ih =>
    rw [chain_cons,commute_outer hc hf hw,map_add,map_smul,map_add,map_smul,h l,smul_zero,add_zero]
    exact ih (raise_mem hc hf j) (raise_weight hf hw j) (unseen_raise h j)
      (fun k => h0 (j::k))


lemma tr_closed {S : Submodule Kq (Dual r)} (b : Bool)
    (h : ∀ (i : Gen r) (g), g ∈ S → tr b (FreeAlgebra.ι Kq i) g ∈ S) (a : T r)
    (hf : f ∈ S) : tr b a f ∈ S := by
  induction a using FreeAlgebra.induction generalizing f with
  | grade0 z =>
    have e : tr b (algebraMap Kq (T r) z) f = z • f := by
      apply WithConv.ext
      ext x
      cases b <;> simp only [tr_l,tr_r,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,
        one_mul,mul_one,map_smul,WithConv.ofConv_smul,LinearMap.smul_apply]
    rw [e]; exact S.smul_mem _ hf
  | grade1 i => exact h i f hf
  | add a c ha hc =>
    have e : tr b (a+c) f = tr b a f + tr b c f := by
      apply WithConv.ext
      ext x
      cases b <;> simp only [tr_l,tr_r,add_mul,mul_add,map_add,WithConv.ofConv_add,LinearMap.add_apply]
    rw [e]; exact add_mem (ha hf) (hc hf)
  | mul a c ha hc =>
    cases b
    · have e : tr false (a*c) f = tr false c (tr false a f) := by
        apply WithConv.ext; ext x; rw [tr_l,tr_l,tr_l,mul_assoc]
      rw [e]; exact hc (ha hf)
    · have e : tr true (a*c) f = tr true a (tr true c f) := by
        apply WithConv.ext; ext x; rw [tr_r,tr_r,tr_r,mul_assoc]
      rw [e]; exact ha (hc hf)

lemma on_generators (b : Bool) (g : Gen r) :
    (∃ i, tr b (FreeAlgebra.ι Kq g) = raiseAt i) ∨
    (∃ i, tr b (FreeAlgebra.ι Kq g) = lowerAt i) ∨
    (∃ i, tr b (FreeAlgebra.ι Kq g) = tr b (gK i)) ∨
    (∃ i, tr b (FreeAlgebra.ι Kq g) = tr b (gKinv i)) := by
  cases g with
  | K i => exact .inr (.inr (.inl ⟨i,rfl⟩))
  | Kinv i => exact .inr (.inr (.inr ⟨i,rfl⟩))
  | E i => cases b; exact .inr (.inl ⟨(false,i),rfl⟩); exact .inl ⟨(true,i),rfl⟩
  | F i => cases b; exact .inl ⟨(false,i),rfl⟩; exact .inr (.inl ⟨(true,i),rfl⟩)

lemma chain_stable (hc : IsFiniteTypeCartan C d) {P : Dual r → Prop}
    (ha : ∀ f ∈ OA C d, P f → ∀ b x, P (tr b x f))
    (hf : f ∈ OA C d) (hp : P f) (l : List (Root r)) :
    chain l f ∈ OA C d ∧ P (chain l f) := by
  induction l generalizing f with
  | nil => exact ⟨hf,hp⟩
  | cons i l ih =>
    exact ih (raise_mem hc hf i) (ha f hf hp _ _)

lemma unseen_tr (hc : IsFiniteTypeCartan C d) {p : Dual r →ₗ[Kq] Kq} {P : Dual r → Prop}
    (ha : ∀ f ∈ OA C d, P f → ∀ b x, P (tr b x f))
    (h0 : ∀ f ∈ OA C d, P f → ∀ i, p (lowerAt i f) = 0)
    (hf : f ∈ OA C d) (hp : P f) (hw : outerWt d v f) (h : unseen p f)
    (x y : T r) : p (tr true y (tr false x f)) = 0 := by
  let s : Set (Dual r) := {g | g ∈ OA C d ∧ P g ∧ (∃ w, outerWt d w g) ∧ unseen p g}
  let S := Submodule.span Kq s
  have stable (b : Bool) (i : Gen r) (g : Dual r) (hg : g ∈ S) :
      tr b (FreeAlgebra.ι Kq i) g ∈ S := by
    unfold S at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      have hmem : g ∈ S := Submodule.subset_span hg
      obtain ⟨ho,he,⟨w,hv⟩,hu⟩ := hg
      rcases on_generators b i with ⟨j,ej⟩|⟨j,ej⟩|⟨j,ej⟩|⟨j,ej⟩
      · rw [ej]
        exact Submodule.subset_span ⟨raise_mem hc ho j,ha g ho he _ _,
          ⟨_,raise_weight ho hv j⟩,unseen_raise hu j⟩
      · rw [ej]
        refine Submodule.subset_span ⟨lower_mem hc ho j,ha g ho he _ _,
          ⟨_,lower_weight ho hv j⟩,unseen_lower hc ho hv hu ?_ j⟩
        intro l
        obtain ⟨a,c⟩ := chain_stable hc ha ho he l
        exact h0 _ a c
      · rw [ej,hv b j]; exact S.smul_mem _ hmem
      · rw [ej,side_inv (oa_laws ho) (hv b)]; exact S.smul_mem _ hmem
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b _ _ h k => rw [map_add]; exact S.add_mem h k
    | smul a x _ h => rw [map_smul]; exact S.smul_mem _ h
  have hk : S ≤ LinearMap.ker p := Submodule.span_le.mpr fun _ hg => hg.2.2.2 []
  have hm : f ∈ S := Submodule.subset_span ⟨hf,hp,⟨_,hw⟩,h⟩
  exact hk (tr_closed true (stable true) y (tr_closed false (stable false) x hm))


def center (d v : Wt r) : Dual r →ₗ[Kq] Kq where
  toFun f := piece d v f 1 1
  map_add' _ _ := piece_add _ _ _ _ _ _
  map_smul' a f := by rw [piece_scalar];rfl

lemma center_lower (hc : IsFiniteTypeCartan C d) (o : OrderingKey C) {w : Wt r}
    (hf : f ∈ OA C d) (p : At o d w f) (i : Root r) :
    center d w (lowerAt i f) = 0 := by
  have no (j : Fin r) : w + alpha C j ∉ weights d f := by
    intro h
    have he := p _ h
    rw [map_add] at he
    exact (lt_add_of_pos_right _ (o.roots j)).not_ge he
  change piece _ _ _ _ _ = 0
  rcases i with ⟨(_|_),j⟩
  · change piece d w (tr false (gE j) f) 1 1 = 0
    rw [tr_piece_left,mul_one,← one_mul (gE j)]
    have h := piece_E hc.2.2.1 hf (w+alpha C j) 1 1 j
    rw [add_sub_cancel_right] at h
    rw [← h]; exact not_ne_iff.mp fun e => no j ⟨_,_,e⟩
  · change piece d w (tr true (gF j) f) 1 1 = 0
    rw [tr_piece_right,one_mul,← mul_one (gF j),piece_F hc.2.2.1 hf]
    exact not_ne_iff.mp fun e => no j ⟨_,_,e⟩

lemma test_words (hc : IsFiniteTypeCartan C d) (o : OrderingKey C) {w : Wt r}
    (hf : f ∈ OA C d) (hp : At o d w f) (hw : outerWt d v f)
    (h : unseen (center d w) f) : piece d w f = 0 := by
  have ha (g : Dual r) (_ : g ∈ OA C d) (p : At o d w g) (b : Bool) (x : T r) :
      At o d w (tr b x g) := fun a h => p a (tr_smaller d b x g h)
  funext x y
  have e := unseen_tr hc ha (fun _ h p => center_lower hc o h p) hf hp hw h x y
  change piece d w (tr true y (tr false x f)) 1 1 = 0 at e
  rw [tr_piece_right,tr_piece_left,one_mul,mul_one] at e
  exact e


lemma tr_prod (b : Bool) (x y : T r) (f : Dual r) :
    tr b (x*y) f = if b then tr b x (tr b y f) else tr b y (tr b x f) := by
  apply WithConv.ext
  ext z
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false,tr_l,tr_r,mul_assoc]

lemma tor_tr {b : Bool} {w : Wt r} (h : side d b w f) (z : Tor r) :
    tr b (tor r z) f = charHom d w z • f := by
  induction z using FreeMonoid.inductionOn with
  | one =>
    rw [map_one,map_one,one_smul]
    apply WithConv.ext
    ext x
    cases b <;> simp [tr_l,tr_r]
  | of i => exact h i
  | mul x y hx hy =>
    rw [map_mul,map_mul,tr_prod]
    split
    · rw [hy,map_smul,hx,smul_smul,mul_comm]
    · rw [hx,map_smul,hy,smul_smul]

lemma center_weight (hd : ∀ i, 0 < d i) {w : Wt r} (hw : outerWt d v f)
    (he : center d w f ≠ 0) (b : Bool) : v b = w := by
  have e : series f 1 1 = f.ofConv 1 • charFn d (v b) := by
    funext z
    have h := congrArg (fun g : Dual r => g.ofConv 1) (tor_tr (hw b) z)
    cases b <;> simpa only [series,charFn,one_mul,mul_one,Pi.smul_apply,tr_l,tr_r,
      WithConv.ofConv_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm (f.ofConv 1)] using h
  by_contra h
  change piece d w f 1 1 ≠ 0 at he
  rw [piece,e,map_smul,coeffs_char hd,Finsupp.smul_apply,Finsupp.single_eq_of_ne (Ne.symm h),
    smul_zero] at he
  contradiction

lemma outer_mul {v w : Weight r} (hv : outerWt d v f) (hw : outerWt d w g) :
    outerWt d (v+w) (f*g) := by
  intro b i
  rw [tr_K_mul,hv b i,hw b i,Pi.add_apply,Pi.add_apply,zpow_add₀ (qi_ne d i),
    smul_mul_assoc,mul_smul_comm,smul_smul]

lemma outer_sub {v : Weight r} (hf : outerWt d v f) (hg : outerWt d v g) (a : Kq) :
    outerWt d v (f-a • g) := by
  intro b i
  rw [map_sub,map_smul,hf b i,hg b i,smul_sub,smul_comm a]

lemma tr_mul_F (b : Bool) (i : Fin r) (f g : Dual r) :
    tr b (gF i) (f*g) = tr b (gF i) f * tr b (gKinv i) g + f * tr b (gF i) g := by
  have eq (f g : Dual r) (z : T r) : (f*g).ofConv z = pair f g (comulT r z) := rfl
  apply WithConv.ext
  ext z
  cases b <;>
    simp only [tr_l, tr_r, WithConv.ofConv_add, LinearMap.add_apply, eq, map_mul, comul_F] <;>
    generalize comulT r z = w <;> induction w using TensorProduct.induction_on
  all_goals simp_all only [add_mul, mul_add, zero_mul, mul_zero, map_add, map_zero,
    Algebra.TensorProduct.tmul_mul_tmul, pair_tmul, tr_l, tr_r, one_mul, mul_one, add_zero]
  all_goals
    first | solve | abel1 | (rename_i p q' hp hq; linear_combination hp + hq)

def score (d u : Wt r) : List (Root r) → ℤ
  | [] => 0
  | i::l => d i.2 * u i.2 + score d u l

def diagWt (u : Wt r) : Weight r := fun _ => u

lemma score_map (hc : IsFiniteTypeCartan C d) (u : Wt r) :
    ∃ p : Weight r →+ ℝ, ∀ i, p (rt C i) = ((d i.2 * u i.2 : ℤ) : ℝ) := by
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ((d i * C i j : ℤ) : ℝ)
  have h : A.PosDef := hc.2.2.2.2
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h.isUnit
    (fun j => ((d j * u j:ℤ) : ℝ))
  let t : Wt r →+ ℝ := {
    toFun w := ∑ j, (w j:ℝ) * d j * y j
    map_zero' := by simp
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib] }
  have ht (i : Fin r) : t (alpha C i) = ((d i * u i:ℤ) : ℝ) := by
    rw [← show (A.mulVec y) i = ((d i * u i:ℤ) : ℝ) from congrFun hy i]
    change ∑ j, (C j i:ℝ) * d j * y j = ∑ j, A i j * y j
    apply Finset.sum_congr rfl
    intro j _
    rw [show A i j = ((d i * C i j : ℤ):ℝ) from rfl,hc.2.2.2.1 i j,Int.cast_mul,mul_comm (C j i:ℝ)]
  refine ⟨{ toFun w := t (w false) + t (w true)
            map_zero' := by simp
            map_add' := by intros; simp only [Pi.add_apply,map_add]; abel }, ?_⟩
  rintro ⟨(_|_),i⟩ <;> simp [rt,ht]

lemma chain_score (hc : IsFiniteTypeCartan C d) (u : Wt r)
    {p : Weight r →+ ℝ} (hp : ∀ i, p (rt C i) = ((d i.2 * u i.2 : ℤ) : ℝ))
    (hf : f ∈ OA C d) (hw : outerWt d v f) {w : Wt r} (l : List (Root r))
    (he : center d w (chain l f) ≠ 0) :
    (score d u l : ℝ) = p (diagWt w) - p v := by
  induction l generalizing f v with
  | nil =>
    have hv : v = diagWt w := funext (center_weight hc.2.2.1 hw he)
    rw [score,hv,sub_self,Int.cast_zero]
  | cons i l ih =>
    have e := ih (raise_mem hc hf i) (raise_weight hf hw i) he
    rw [score,Int.cast_add,e,map_add,hp]
    ring


variable (o : OrderingKey C)

lemma center_mul (hc : IsFiniteTypeCartan C d) {u w : Wt r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (pf : At o d u f) (pg : At o d w g) :
    center d (u+w) (f*g) = center d u f * center d w g := by
  rw [show center d (u+w) (f*g) = piece d (u+w) (f*g) 1 1 from rfl,
    lead_prod o hc.2.2.1 (oa_reg hf) (oa_reg hg) pf pg]
  exact ev_mul o hc.2.2.1 (oa_reg hf) (oa_reg hg) pf pg

lemma at_raise {w : Wt r} (p : At o d w g) (i : Root r) :
    At o d w (raiseAt i g) := fun a h => p a (tr_smaller d _ _ _ h)

lemma chain_center (hc : IsFiniteTypeCartan C d) {u w : Wt r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (pf : At o d u f) (pg : At o d w g)
    (hu : outerWt d (diagWt u) f) (hz : ∀ i, raiseAt i f = 0)
    (l : List (Root r)) :
    center d (u+w) (chain l (f*g)) =
      q ^ score d u l * center d (u+w) (chain l (g*f)) ∧
    (center d w (chain l g) = 0 → center d (u+w) (chain l (g*f)) = 0) := by
  induction l generalizing g with
  | nil =>
    have h := center_mul o hc hg hf pg pf
    rw [add_comm w u] at h
    rw [chain_nil,chain_nil,chain_nil,score,zpow_zero,one_mul,center_mul o hc hf hg pf pg,h]
    exact ⟨mul_comm _ _,fun e => by rw [e,zero_mul]⟩
  | cons j l ih =>
    obtain ⟨h,k⟩ := ih (raise_mem hc hg j) (at_raise o pg j)
    have hj := hz j
    rw [chain_cons,chain_cons,chain_cons,score,zpow_add₀ q_nonzero]
    rcases j with ⟨b,i⟩
    cases b
    · change tr false (gF i) f = 0 at hj
      have e : tr false (gKinv i) f = (q ^ (d i * u i))⁻¹ • f := by
        rw [side_inv (oa_laws hf) (hu false),diagWt,qi,← zpow_mul]
      simp only [raiseAt,up,upT,Bool.false_eq_true,if_false,tr_mul_F,hj,zero_mul,zero_add,
        e,mul_smul_comm,mul_zero,add_zero,map_smul,smul_eq_mul] at h k ⊢
      refine ⟨?_, fun z => by rw [k z,mul_zero]⟩
      rw [h]
      have hne := zpow_ne_zero (d i * u i) q_nonzero
      field_simp
    · change tr true (gE i) f = 0 at hj
      have e : tr true (gK i) f = q ^ (d i * u i) • f := by
        rw [hu true i,diagWt,qi,← zpow_mul]
      simp only [raiseAt,up,upT,if_true,tr_mul_E,hj,zero_mul,zero_add,e,smul_mul_assoc,
        mul_zero,add_zero,map_smul,smul_eq_mul] at h k ⊢
      exact ⟨by rw [h,mul_assoc],k⟩

lemma quasi (hc : IsFiniteTypeCartan C d) {u w : Wt r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (pf : At o d u f) (pg : At o d w g)
    (hu : outerWt d (diagWt u) f) (hv : outerWt d v g) (hz : ∀ i, raiseAt i f = 0) :
    ∃ n : ℤ, piece d (u+w) (f*g) = q ^ n • piece d (u+w) (g*f) := by
  obtain ⟨p,hp⟩ := score_map hc u
  let n : ℤ := ⌊p (diagWt w) - p v⌋
  have hm := outer_mul hv hu
  rw [add_comm] at hm
  have ha := at_mul o hc.2.2.1 (oa_reg hg) (oa_reg hf) pg pf
  rw [add_comm] at ha
  have ht : unseen (center d (u+w)) (f*g - q^n • (g*f)) := by
    intro l
    obtain ⟨h,k⟩ := chain_center o hc hf hg pf pg hu hz l
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,h]
    by_cases e : center d w (chain l g) = 0
    · rw [k e,mul_zero,mul_zero,sub_zero]
    have en : n = score d u l := by
      unfold n
      rw [← chain_score hc u hp hg hv l e,Int.floor_intCast]
    rw [en,sub_self]
  have he := test_words hc o ((OA C d).sub_mem (mul_mem hf hg) (oa_scalar (q_mem n) (mul_mem hg hf)))
    (at_sub o (at_mul o hc.2.2.1 (oa_reg hf) (oa_reg hg) pf pg) (at_scalar o ha _))
    (outer_sub (outer_mul hu hv) hm _) ht
  refine ⟨n,?_⟩
  funext x y
  have e := congrFun (congrFun he x) y
  rw [piece_sub,piece_scalar] at e
  exact sub_eq_zero.mp e

end IntegralCoordinates.Spectrum
namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}
variable {v : Weight r} (o : OrderingKey C)
def lowerDiv (d : Wt r) (i : Root r) (n : ℕ) := tr i.1 (divT d (dnT i.1 i.2) i.2 n)
def raiseDiv (d : Wt r) (i : Root r) (n : ℕ) := tr i.1 (divT d (upT i.1 i.2) i.2 n)

lemma lowerDiv_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (i : Root r) (n : ℕ) :
    lowerDiv d i n f ∈ OA C d := by
  unfold lowerDiv dnT
  split
  · exact tr_divF hc _ _ _ hf
  · exact tr_divE hc _ _ _ hf

lemma raiseDiv_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (i : Root r) (n : ℕ) :
    raiseDiv d i n f ∈ OA C d := by
  unfold raiseDiv upT
  split
  · exact tr_divE hc _ _ _ hf
  · exact tr_divF hc _ _ _ hf

lemma lowerDiv_pow (d : Wt r) (i : Root r) (n : ℕ) (f : Dual r) :
    lowerDiv d i n f = (qFact (qi d i.2) n)⁻¹ • (lowerAt i ^ n) f := by
  rw [lowerDiv,divT,tr_smul,← tr_pow]; rfl

lemma raiseDiv_pow (d : Wt r) (i : Root r) (n : ℕ) (f : Dual r) :
    raiseDiv d i n f = (qFact (qi d i.2) n)⁻¹ • (raiseAt i ^ n) f := by
  rw [raiseDiv,divT,tr_smul,← tr_pow]; rfl

lemma outer_scalar (hw : outerWt d v f) (a : Kq) : outerWt d v (a • f) := by
  intro b i
  rw [map_smul,hw b i,smul_comm]

lemma lowerDiv_weight (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d)
    (hw : outerWt d v f) (i : Root r) (n : ℕ) :
    outerWt d (v-n • rt C i) (lowerDiv d i n f) := by
  rw [lowerDiv_pow]
  apply outer_scalar
  induction n generalizing f v with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,succ_nsmul,add_comm (_ • _),← sub_sub]
    exact ih (lower_mem hc hf i) (lower_weight hf hw i)

lemma raiseDiv_weight (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d)
    (hw : outerWt d v f) (i : Root r) (n : ℕ) :
    outerWt d (v+n • rt C i) (raiseDiv d i n f) := by
  rw [raiseDiv_pow]
  apply outer_scalar
  induction n generalizing f v with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,succ_nsmul,add_comm (_ • _),← add_assoc]
    exact ih (raise_mem hc hf i) (raise_weight hf hw i)

inductive Desc (d : Wt r) (f : Dual r) : ℕ → Dual r → Prop
  | base : Desc d f 0 f
  | step {a : ℕ} {g : Dual r} (h : Desc d f a g) (i : Root r) (n : ℕ) :
      Desc d f (a+(n+1)) (lowerDiv d i (n+1) g)

lemma Desc.more {a : ℕ} (h : Desc d f a g) (i : Root r) (n : ℕ) :
    Desc d f (a+n) (lowerDiv d i n g) := by
  cases n with
  | zero => simpa [lowerDiv_pow,qFact] using h
  | succ n => exact h.step i n

lemma Desc.mem (hc : IsFiniteTypeCartan C d) {a : ℕ} (h : Desc d f a g) (hf : f ∈ OA C d) :
    g ∈ OA C d := by
  induction h with
  | base => exact hf
  | step h i n ih => exact lowerDiv_mem hc ih _ _

lemma Desc.outer (hc : IsFiniteTypeCartan C d) {a : ℕ} (h : Desc d f a g)
    (hf : f ∈ OA C d) (hw : outerWt d v f) : ∃ w, outerWt d w g := by
  induction h with
  | base => exact ⟨_,hw⟩
  | step h i n ih =>
    obtain ⟨w,hw'⟩ := ih
    exact ⟨_,lowerDiv_weight hc (h.mem hc hf) hw' _ _⟩

lemma finite_desc (d : Wt r) (f : Dual r) (a : ℕ) : {g | Desc d f a g}.Finite := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    let v (b : ℕ) (i : Root r) := lowerDiv d i (a-b) '' {g | Desc d f b g}
    have hv : (⋃ b ∈ Finset.range a, ⋃ i, v b i).Finite := by
      refine (Finset.finite_toSet _).biUnion fun b hb => Set.finite_iUnion fun i => ?_
      exact (ih b (Finset.mem_range.mp hb)).image _
    refine (hv.insert f).subset ?_
    intro g h
    change Desc d f a g at h
    cases h with
    | base => exact Set.mem_insert f _
    | @step b g h i n =>
      apply Set.mem_insert_of_mem
      refine Set.mem_iUnion₂.mpr ⟨b,Finset.mem_range.mpr (by omega),Set.mem_iUnion.mpr ⟨i,?_⟩⟩
      exact ⟨g,h,by rw [Nat.add_sub_cancel_left]⟩


lemma Desc.smaller {a : ℕ} (h : Desc d f a g) : weights d g ⊆ weights d f := by
  induction h with
  | base => exact Set.Subset.rfl
  | step h i n ih => exact (tr_smaller d _ _ _).trans ih

lemma Desc.atTop (o : OrderingKey C) {w : Wt r} {a : ℕ} (h : Desc d f a g) (p : At o d w f) :
    At o d w g := fun u hu => p u (h.smaller hu)

lemma side_weight {b : Bool} {w : Wt r} (hd : ∀ i, 0 < d i) (hf : f ≠ 0)
    (hw : side d b w f) : w ∈ weights d f := by
  have e : ∃ x, f.ofConv x ≠ 0 := by
    by_contra! h
    exact hf (WithConv.ext (LinearMap.ext h))
  obtain ⟨x,hx⟩ := e
  let a := if b then x else 1
  let c := if b then 1 else x
  refine ⟨a,c,?_⟩
  have hs : series f a c = f.ofConv x • charFn d w := by
    funext z
    have h := congrArg (fun g : Dual r => g.ofConv x) (tor_tr hw z)
    unfold a c
    cases b <;> simpa only [series,charFn,one_mul,mul_one,Pi.smul_apply,tr_l,tr_r,
      WithConv.ofConv_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm (f.ofConv x),
      Bool.false_eq_true,if_true,if_false] using h
  rwa [piece,hs,map_smul,coeffs_char hd,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

lemma desc_bound (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hw : outerWt d v f) :
    ∃ N : ℕ, ∀ a g, Desc d f a g → g ≠ 0 → a < N := by
  obtain ⟨p,hp⟩ := score_map hc 1
  have hd := hc.2.2.1
  have hh {a : ℕ} {g : Dual r} (h : Desc d f a g) :
      ∃ w : Weight r, outerWt d w g ∧ (a:ℝ) ≤ p v - p w := by
    induction h with
    | base => exact ⟨v,hw,by simp⟩
    | step h i n ih =>
      obtain ⟨w,he,hb⟩ := ih
      refine ⟨_,lowerDiv_weight hc (h.mem hc hf) he i (n+1), ?_⟩
      rw [map_sub,map_nsmul,hp,Pi.one_apply,mul_one,nsmul_eq_mul,Nat.cast_add]
      have h₁ : (1:ℝ) ≤ d i.2 := by exact_mod_cast (show 1 ≤ d i.2 from hd _)
      nlinarith [Nat.cast_nonneg (α := ℝ) (n+1)]
  have ht := weights_finite hd (oa_reg hf)
  have hs : {w : Weight r | ∀ b, w b ∈ weights d f}.Finite := Set.Finite.pi' fun _ => ht
  obtain ⟨B,hB⟩ := (hs.image (fun w => p v - p w)).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt B
  refine ⟨N,fun a g h hn => ?_⟩
  obtain ⟨w,he,hb⟩ := hh h
  have hle : p v - p w ≤ B := hB ⟨w,fun b => h.smaller (side_weight hd hn (he b)),rfl⟩
  exact_mod_cast (hb.trans hle).trans_lt hN

lemma desc_finite (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hw : outerWt d v f) :
    {z : ℕ × Dual r | Desc d f z.1 z.2 ∧ z.2 ≠ 0}.Finite := by
  obtain ⟨N,hN⟩ := desc_bound hc hf hw
  have hh : (⋃ a ∈ Finset.range N, Prod.mk a '' {g | Desc d f a g}).Finite :=
    (Finset.finite_toSet _).biUnion fun a _ => (finite_desc d f a).image _
  apply hh.subset
  rintro ⟨a,g⟩ ⟨h,e⟩
  exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_range.mpr (hN a g h e),g,h,rfl⟩
lemma divT_F_mul (hc : IsFiniteTypeCartan C d) (b : Bool) (i : Fin r)
    (f : Dual r) (hg : g ∈ OA C d) (n : ℕ) :
    tr b (divT d (gF i) i n) (f*g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      parameter d b i ^ (p.2 * p.1) •
        (tr b (divT d (gF i) i p.1) f * tr b (gKinv i ^ p.1) (tr b (divT d (gF i) i p.2) g)) := by
  let S : Dual r →ₗ[Kq] Dual r := {toFun := sw, map_add' := by intros;rfl, map_smul' := by intros;rfl}
  have he (a : T r) (f : Dual r) : S (tr b a f) = tr b (swapT r a) (S f) := by
    change sw _ = tr _ _ (sw f)
    simpa only [sw_sq] using (tr_sw b a (sw f))
  have hm (a c : Dual r) : S (a*c) = S c * S a := sw_mul _ _
  have hs (f : Dual r) : S (sw f) = f := sw_sq f
  have h := congrArg S (divT_E_mul hc b i (sw_mem hg) (sw f) n)
  rw [map_sum,← Finset.Nat.sum_antidiagonal_swap] at h
  simp only [he,hm,hs,divT,map_smul,map_pow,swE,swK,Prod.snd_swap,Prod.fst_swap] at h ⊢
  exact h

lemma tor_pow_eq {b : Bool} {w : Wt r} (hw : side d b w f) (i : Fin r) (n : ℕ) :
    tr b (gK i ^ n) f = (qi d i ^ w i) ^ n • f := by
  rw [← tr_pow]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Module.End.mul_apply,hw,map_smul,ih,smul_smul,pow_succ']

lemma tor_inv_pow_eq {b : Bool} {w : Wt r} (hf : AllLaws C d f) (hw : side d b w f)
    (i : Fin r) (n : ℕ) :
    tr b (gKinv i ^ n) f = (qi d i ^ (-(w i))) ^ n • f := by
  rw [← tr_pow,zpow_neg]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,Module.End.mul_apply,side_inv hf hw,map_smul,ih,smul_smul,pow_succ']

lemma lower_mul (hc : IsFiniteTypeCartan C d) {w : Weight r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (hv : outerWt d v f) (hw : outerWt d w g)
    (i : Root r) (n : ℕ) :
    ∃ e : ℕ × ℕ → ℤ, lowerDiv d i n (f*g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      q ^ e p • (lowerDiv d i p.1 f * lowerDiv d i p.2 g) := by
  rcases i with ⟨(_|_),i⟩
  · let k (p : ℕ × ℕ) := (v - p.1 • rt C (false,i)) false i
    refine ⟨fun p => d i * ↑(p.1*p.2) + (d i * k p) * ↑p.2, ?_⟩
    change tr false (divT d (gE i) i n) (f*g) = _
    rw [divT_E_mul hc _ _ hf]
    apply Finset.sum_congr rfl
    intro p _
    have h := tor_pow_eq (lowerDiv_weight hc hf hv (false,i) p.1 false) i p.2
    change tr false (gK i ^ p.2) (tr false (divT d (gE i) i p.1) f) =
      (qi d i ^ k p) ^ p.2 • _ at h
    rw [h,smul_mul_assoc,smul_smul,zpow_add₀ q_nonzero,zpow_mul,zpow_mul,zpow_mul,
      zpow_natCast,zpow_natCast]
    rfl
  · let k (p : ℕ × ℕ) := (w - p.2 • rt C (true,i)) true i
    refine ⟨fun p => (-d i) * ↑(p.2*p.1) + (d i * (-k p)) * ↑p.1, ?_⟩
    change tr true (divT d (gF i) i n) (f*g) = _
    rw [divT_F_mul hc _ _ _ hg]
    apply Finset.sum_congr rfl
    intro p _
    have h := tor_inv_pow_eq (oa_laws (lowerDiv_mem hc hg (true,i) p.2))
      (lowerDiv_weight hc hg hw (true,i) p.2 true) i p.1
    change tr true (gKinv i ^ p.1) (tr true (divT d (gF i) i p.2) g) =
      (qi d i ^ (-k p)) ^ p.1 • _ at h
    rw [h,mul_smul_comm,smul_smul,zpow_add₀ q_nonzero,zpow_mul,zpow_mul,zpow_mul,zpow_neg q (d i),
      zpow_natCast,zpow_natCast]
    rfl


def orderPair (b : Bool) (x y : Dual r) := if b then y*x else x*y

lemma lower_order (hc : IsFiniteTypeCartan C d) {w : Weight r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (hv : outerWt d v f) (hw : outerWt d w g)
    (i : Root r) (n : ℕ) (b : Bool) :
    ∃ e : ℕ × ℕ → ℤ, lowerDiv d i n (orderPair b f g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      q ^ e p • orderPair b (lowerDiv d i p.1 f) (lowerDiv d i p.2 g) := by
  cases b
  · exact lower_mul hc hf hg hv hw i n
  obtain ⟨e,h⟩ := lower_mul hc hg hf hw hv i n
  rw [← Finset.Nat.sum_antidiagonal_swap] at h
  exact ⟨fun p => e p.swap,h⟩

inductive Err (d u : Wt r) (f g : Dual r) (a b : ℕ) : Dual r → Prop
  | null {x : Dual r} (h : piece d u x = 0) : Err d u f g a b x
  | add {x y : Dual r} (h : Err d u f g a b x) (k : Err d u f g a b y) : Err d u f g a b (x+y)
  | sc {x : Dual r} {z : Kq} (hz : z ∈ Aq) (h : Err d u f g a b x) : Err d u f g a b (z • x)
  | term {c m : ℕ} {x y : Dual r} (e : c+m=a+b) (lt : c<a) (p : Desc d f c x)
      (t : Desc d g m y) (s : Bool) : Err d u f g a b (orderPair s x y)

variable {a b : ℕ} {u : Wt r} {x y : Dual r}

lemma Err.sub (p : Err d u f g a b x) (t : Err d u f g a b y) :
    Err d u f g a b (x-y) := by
  rw [sub_eq_add_neg,← neg_one_smul Kq y]
  exact p.add (t.sc (Aq.neg_mem Aq.one_mem))

lemma err_sum {ι : Type} {s : Finset ι} {t : ι → Dual r}
    (h : ∀ i ∈ s, Err d u f g a b (t i)) : Err d u f g a b (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact .null (by funext x y; exact piece_zero _ _ _ _)
  | insert i s he ih =>
    rw [Finset.sum_insert he]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))


variable {v₁ v₂ : Weight r}

lemma Err.lower (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hg : g ∈ OA C d)
    (hv : outerWt d v₁ f) (hw : outerWt d v₂ g) (e : Err d u f g a b x)
    (i : Root r) (n : ℕ) : Err d u f g (a+n) b (lowerDiv d i n x) := by
  induction e with
  | null h =>
    apply Err.null
    funext z t
    rcases i with ⟨(_|_),j⟩
    · change piece _ _ (tr false _ _) _ _ = _
      rw [tr_piece_left,h];rfl
    · change piece _ _ (tr true _ _) _ _ = _
      rw [tr_piece_right,h];rfl
  | add _ _ h k => rw [map_add]; exact h.add k
  | sc hz _ h => rw [map_smul]; exact h.sc hz
  | @term c m x y e lt p t s =>
    obtain ⟨_,hx⟩ := p.outer hc hf hv
    obtain ⟨_,hy⟩ := t.outer hc hg hw
    obtain ⟨z,he⟩ := lower_order hc (p.mem hc hf) (t.mem hc hg) hx hy i n s
    rw [he]
    apply err_sum
    intro j hj
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    exact Err.sc (q_mem _) (.term (by omega) (by omega) (p.more i j.1) (t.more i j.2) s)

lemma leading_lower (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hg : g ∈ OA C d)
    (hv : outerWt d v₁ f) (hw : outerWt d v₂ g) (p : Desc d f a x) (t : Desc d g b y)
    (i : Root r) (n : ℕ) (s : Bool) (u : Wt r) :
    ∃ z : ℤ, Err d u f g (a+(n+1)) b (lowerDiv d i (n+1) (orderPair s x y) -
      q ^ z • orderPair s (lowerDiv d i (n+1) x) y) := by
  obtain ⟨_,hx⟩ := p.outer hc hf hv
  obtain ⟨_,hy⟩ := t.outer hc hg hw
  obtain ⟨z,he⟩ := lower_order hc (p.mem hc hf) (t.mem hc hg) hx hy i (n+1) s
  refine ⟨z (n+1,0), ?_⟩
  rw [he,Finset.Nat.sum_antidiagonal_succ',
    show lowerDiv d i 0 y = y by simp [lowerDiv_pow,qFact],add_sub_cancel_left]
  apply err_sum
  intro k hk
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  exact Err.sc (q_mem _) (.term (by omega) (by omega) (p.more i k.1) (t.more i (k.2+1)) s)


lemma solve_exchange (i j k : ℤ) {y' x' : Dual r}
    (p : Err d u f g a b (x - q ^ i • y))
    (t : Err d u f g a b (x - q ^ j • x'))
    (h : Err d u f g a b (y - q ^ k • y')) :
    Err d u f g a b (x' - q ^ (i+k-j) • y') := by
  have e := ((p.sub t).add (h.sc (q_mem i))).sc (q_mem (-j))
  rw [smul_sub (q ^ i),smul_smul (q ^ i),← zpow_add₀ q_nonzero] at e
  rw [show x - q ^ i • y - (x - q ^ j • x') + (q ^ i • y - q ^ (i+k) • y') =
      q ^ j • x' - q ^ (i+k) • y' by abel,smul_sub,smul_smul,smul_smul,← zpow_add₀ q_nonzero,
      ← zpow_add₀ q_nonzero,neg_add_cancel,zpow_zero,one_smul,show -j + (i+k) = i+k-j by omega] at e
  exact e

theorem exchange (hc : IsFiniteTypeCartan C d) {w : Wt r}
    (hf : f ∈ OA C d) (hg : g ∈ OA C d) (pf : At o d u f) (pg : At o d w g)
    (hv : outerWt d (diagWt u) f) (hw : outerWt d v g) (hz : ∀ i, raiseAt i f = 0)
    (p : Desc d f a x) (t : Desc d g b y) :
    ∃ n : ℤ, Err d (u+w) f g a b (x*y - q ^ n • (y*x)) := by
  induction p with
  | base =>
    obtain ⟨_,hy⟩ := t.outer hc hg hw
    obtain ⟨n,h⟩ := quasi o hc hf (t.mem hc hg) pf (t.atTop o pg) hv hy hz
    refine ⟨n,.null ?_⟩
    funext z a
    rw [piece_sub,h,piece_scalar,sub_self]
    rfl
  | @step a x p i n ih =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨j,hj⟩ := leading_lower hc hf hg hv hw p t i n false (u+w)
    obtain ⟨l,hl⟩ := leading_lower hc hf hg hv hw p t i n true (u+w)
    have he := h.lower hc hf hg hv hw i (n+1)
    rw [map_sub,map_smul] at he
    exact ⟨_,solve_exchange k j l he hj hl⟩

end IntegralCoordinates.Spectrum
namespace IntegralCoordinates.Words

variable {n : ℕ}
def sortKey (w : Fin n → ℕ) : (Fin n →₀ ℕ) →+ ℕ ×ₗ Lex (Fin n →₀ ℕ) where
  toFun x := toLex (Finsupp.weight w x, toLex x)
  map_zero' := by simp
  map_add' x y := by simp; rfl

def weightOrder (w : Fin n → ℕ) : MonomialOrder.{0,0} (Fin n) where
  syn := ↥(AddMonoidHom.mrange (sortKey w))
  toSyn := AddEquiv.ofLeftInverse' (sortKey w) (g := fun p => ofLex (ofLex p).2) (fun _ => rfl)
  toSyn_monotone := by
    intro a b h
    have hle : Finsupp.weight w a ≤ Finsupp.weight w b := by
      rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa only [smul_eq_mul] using Nat.mul_le_mul_right (w i) (h i)
    change toLex (Finsupp.weight w a, toLex a) ≤ toLex (Finsupp.weight w b, toLex b)
    rcases hle.eq_or_lt with e|e
    · rw [e]; exact Prod.Lex.right _ (Finsupp.toLex_monotone h)
    exact Prod.Lex.left _ _ e

lemma wt_pair (w : Fin n → ℕ) (a b : Fin n) : Finsupp.weight w (deg [a,b]) = w a + w b := by
  rw [show [a,b] = [a] ++ [b] from rfl,deg_append,map_add]
  simp [deg,Multiset.toFinsupp_singleton,Finsupp.weight_single]

lemma weight_lt (w : Fin n → ℕ) (a b c d : Fin n) (h : w c + w d < w a + w b) :
    (weightOrder w).toSyn (deg [c,d]) < (weightOrder w).toSyn (deg [a,b]) := by
  change toLex (Finsupp.weight w (deg [c,d]), toLex (deg [c,d])) <
    toLex (Finsupp.weight w (deg [a,b]), toLex (deg [a,b]))
  rw [wt_pair,wt_pair]
  exact Prod.Lex.left _ _ h

def curved (h : Fin n → ℕ) (i : Fin n) := (∑ j, h j)^2 - (h i)^2

lemma curved_lt (h : Fin n → ℕ) (a b c d : Fin n) (e : h c+h d = h a+h b)
    (h1 : h a ≤ h b) (h2 : h c < h a) :
    curved h c + curved h d < curved h a + curved h b := by
  have le (i : Fin n) : (h i)^2 ≤ (∑ j, h j)^2 :=
    Nat.pow_le_pow_left (Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _
  have hs : (h a)^2 + (h b)^2 < (h c)^2 + (h d)^2 := by
    zify at *
    have h₃ : (h a:ℤ) < h d := by omega
    nlinarith [mul_pos (sub_pos.mpr h2) (sub_pos.mpr h₃),
      congrArg (fun t : ℤ => t^2) e,congrArg (fun t : ℤ => t*(h a:ℤ)) e]
  unfold curved
  have := le a
  have := le b
  have := le c
  have := le d
  omega

end IntegralCoordinates.Words
namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)
variable {n : ℕ} {seed : Fin r → Dual r}
variable {A : Subalgebra Aq (EndRing o d)} {G : Fin n → A}

structure Family (seed : Fin r → Dual r) (G : Fin n → A) where
  root : Fin n → Fin r
  deg : Fin n → ℕ
  elt : Fin n → OA C d
  acts : ∀ i, ActsBy o (G i).val (delta (root i)) (elt i)
  desc : ∀ i, Desc d (seed (root i)) (deg i) (elt i).val
  cover : ∀ i a x, Desc d (seed i) a x → x ≠ 0 →
    ∃ j, root j = i ∧ deg j = a ∧ (elt j).val = x

def Effect (a : A) (w : Wt r) (f : Dual r) :=
  ∀ (m : graded o d) (z : Wt r), (a.val m).val (w+z) = prod (piece d w f) (m.val z)

variable {w : Wt r} {a b : A} {f g : Dual r}

lemma Effect.unique (h : Effect o a w f) (k : Effect o b w f) : a = b := by
  apply Subtype.ext
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  funext z
  obtain ⟨x,rfl⟩ : ∃ x, w+x=z := ⟨z-w,add_sub_cancel _ _⟩
  rw [h,k]

lemma Effect.zero (h : piece d w f = 0) : Effect o (0 : A) w f := by
  intro m z
  rw [h]
  change (0 : Block r) = prod _ _
  funext x y
  simp [prod]

lemma Effect.add (h : Effect o a w f) (k : Effect o b w g) : Effect o (a+b) w (f+g) := by
  intro m z
  change (a.val m).val (w+z) + (b.val m).val (w+z) = _
  rw [h,k]
  funext x y
  simp [prod,piece_add,add_mul,Finset.sum_add_distrib]

lemma Effect.sub (h : Effect o a w f) (k : Effect o b w g) : Effect o (a-b) w (f-g) := by
  intro m z
  change (a.val m).val (w+z) - (b.val m).val (w+z) = _
  rw [h,k]
  funext x y
  simp [prod,piece_sub,sub_mul,Finset.sum_sub_distrib]

lemma Effect.smul (h : Effect o a w f) (c : Aq) : Effect o (c • a) w ((c:Kq) • f) := by
  intro m z
  change (c • a.val m : graded o d).val (w+z) = _
  rw [scalar_val,h,piece_scalar]
  funext x y
  simp [prod,Finset.mul_sum,mul_assoc]

def qUnit (j : ℤ) : Aqˣ where
  val := ⟨_,q_mem j⟩
  inv := ⟨_,q_mem (-j)⟩
  val_inv := Subtype.ext (show q^j * q^(-j) = 1 by rw [← zpow_add₀ q_nonzero,add_neg_cancel,zpow_zero])
  inv_val := Subtype.ext (show q^(-j) * q^j = 1 by rw [← zpow_add₀ q_nonzero,neg_add_cancel,zpow_zero])

open Words
variable (H : Family o seed G)

lemma Family.pair (hd : ∀ i, 0 < d i) (i j : Fin n) :
    Effect o (G i * G j) (delta (H.root i) + delta (H.root j))
      ((H.elt i).val * (H.elt j).val) :=
  (acts_mul o hd (H.acts i) (H.acts j)).2

lemma Family.error (hd : ∀ i, 0 < d i) (i j : Fin n) (hij : H.deg i ≤ H.deg j)
    (h : Err d (delta (H.root i) + delta (H.root j))
      (seed (H.root i)) (seed (H.root j)) (H.deg i) (H.deg j) f) :
    ∃ a ∈ below Aq G (weightOrder (curved H.deg)) (Words.deg [i,j]),
      Effect o a (delta (H.root i) + delta (H.root j)) f := by
  induction h with
  | null he => exact ⟨0,zero_mem _,Effect.zero o he⟩
  | add _ _ p t =>
    obtain ⟨x,hx,ex⟩ := p
    obtain ⟨y,hy,ey⟩ := t
    exact ⟨_,add_mem hx hy,Effect.add o ex ey⟩
  | @sc x z hz _ p =>
    obtain ⟨x,hx,ex⟩ := p
    exact ⟨_,Submodule.smul_mem _ (⟨z,hz⟩ : Aq) hx, Effect.smul o ex ⟨_,hz⟩⟩
  | @term c m x y he lt p t s =>
    by_cases hx : x = 0
    · refine ⟨0,zero_mem _,Effect.zero o ?_⟩
      funext u v
      cases s <;> simp [orderPair,hx,piece_zero]
    by_cases hy : y = 0
    · refine ⟨0,zero_mem _,Effect.zero o ?_⟩
      funext u v
      cases s <;> simp [orderPair,hy,piece_zero]
    obtain ⟨k,hk,ek,rfl⟩ := H.cover _ _ _ p hx
    obtain ⟨l,hl,el,rfl⟩ := H.cover _ _ _ t hy
    have hh := curved_lt H.deg i j k l (by rw [ek,el,he]) hij (by rw [ek];exact lt)
    cases s
    · refine ⟨G k * G l,Submodule.subset_span ⟨[k,l],weight_lt _ _ _ _ _ hh, by simp [val]⟩, ?_⟩
      rw [← hk,← hl]
      exact Family.pair o H hd k l
    · refine ⟨G l * G k,Submodule.subset_span ⟨[l,k],weight_lt _ _ _ _ _ (by rw [add_comm];exact hh),
        by simp [val]⟩, ?_⟩
      rw [← hk,← hl,add_comm]
      exact Family.pair o H hd l k

lemma Family.relations (hd : ∀ i, 0 < d i)
    (he : ∀ i j, H.deg i ≤ H.deg j → ∃ z : ℤ,
      Err d (delta (H.root i)+delta (H.root j)) (seed (H.root i)) (seed (H.root j))
        (H.deg i) (H.deg j) ((H.elt i).val * (H.elt j).val - q ^ z • ((H.elt j).val * (H.elt i).val))) :
    Triangular Aq G (weightOrder (curved H.deg)) := by
  let m := weightOrder (curved H.deg)
  have ordered (i j : Fin n) (h : H.deg i ≤ H.deg j) :
      ∃ u : Aqˣ, G i * G j - (u : Aq) • (G j * G i) ∈ below Aq G m (Words.deg [i,j]) := by
    obtain ⟨z,hz⟩ := he i j h
    obtain ⟨a,ha,ea⟩ := Family.error o H hd i j h hz
    have e := Family.pair o H hd j i
    rw [add_comm] at e
    have eq := Effect.unique o (Effect.sub o (Family.pair o H hd i j)
      (Effect.smul o e (qUnit z).val)) ea
    refine ⟨qUnit z, ?_⟩
    rw [eq]; exact ha
  intro i j
  simp only [val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rcases le_total (H.deg i) (H.deg j) with h|h
  · exact ordered i j h
  obtain ⟨u,hu⟩ := ordered j i h
  rw [deg_perm.mpr (List.Perm.swap i j [])] at hu
  have t := (below Aq G m (Words.deg [i,j])).neg_mem
    (Submodule.smul_mem _ (↑u⁻¹ : Aq) hu)
  rw [smul_sub, smul_smul,Units.inv_mul,one_smul,neg_sub] at t
  exact ⟨u⁻¹,t⟩


lemma family_exists (hd : ∀ i, 0 < d i)
    (finite : {z : Fin r × ℕ × Dual r | Desc d (seed z.1) z.2.1 z.2.2 ∧ z.2.2 ≠ 0}.Finite)
    (ok : ∀ i a x, Desc d (seed i) a x → x ∈ OA C d ∧ At o d (delta i) x) :
    ∃ (n : ℕ) (A : Subalgebra Aq (EndRing o d)) (G : Fin n → A),
       Algebra.adjoin Aq (Set.range G) = ⊤ ∧ Nonempty (Family o seed G) := by
  classical
  let Z := {z : Fin r × ℕ × Dual r | Desc d (seed z.1) z.2.1 z.2.2 ∧ z.2.2 ≠ 0}
  let _ : Fintype Z := finite.fintype
  let N := Fintype.card Z
  let e : Fin N ≃ Z := (Fintype.equivFin Z).symm
  let root (i : Fin N) := (e i).val.1
  let deg (i : Fin N) := (e i).val.2.1
  let x (i : Fin N) := (e i).val.2.2
  have hd' (i : Fin N) : Desc d (seed (root i)) (deg i) (x i) := (e i).property.1
  let coeff (i : Fin N) : OA C d := ⟨x i,(ok _ _ _ (hd' i)).1⟩
  let act (i : Fin N) := left o hd (delta (root i)) (coeff i) (ok _ _ _ (hd' i)).2
  let R := Algebra.adjoin Aq (Set.range act)
  let g (i : Fin N) : R := ⟨act i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨N,R,g,?_,⟨root,deg,coeff,fun i => left_acts o hd _ (coeff i) (ok _ _ _ (hd' i)).2, hd', ?_⟩⟩
  · have sub : R ≤ (Algebra.adjoin Aq (Set.range g)).map R.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact ⟨g i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩
    apply top_unique
    intro a _
    obtain ⟨b,hb,he⟩ := sub a.property
    exact (Subtype.ext he : b = a) ▸ hb
  · intro i a y h hy
    obtain ⟨j,hj⟩ := e.surjective ⟨(i,a,y),h,hy⟩
    refine ⟨j,?_⟩
    change (e j).val.1 = i ∧ (e j).val.2.1 = a ∧ (e j).val.2.2 = y
    rw [hj]; exact ⟨rfl,rfl,rfl⟩


end IntegralCoordinates.Spectrum

namespace IntegralCoordinates.Spectrum

variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)

def seeds (hc : IsFiniteTypeCartan C d) (i : Fin r) : Dual r := Highest.topDual hc (delta i)

lemma seeds_mem (hc : IsFiniteTypeCartan C d) (i : Fin r) : seeds hc i ∈ OA C d :=
  Highest.topDual_mem hc (fun j => by by_cases e : j = i <;> simp [delta,e])

lemma seeds_wt (hc : IsFiniteTypeCartan C d) (i : Fin r) :
    outerWt d (diagWt (delta i)) (seeds hc i) := by
  intro b j
  apply WithConv.ext
  ext x
  cases b
  · exact (Highest.topDual_K hc (delta i) j x).1
  · exact (Highest.topDual_K hc (delta i) j x).2

lemma seeds_top (hc : IsFiniteTypeCartan C d) (i : Fin r) :
    At o d (delta i) (seeds hc i) := Highest.topDual_at o hc _

lemma seeds_raise (hc : IsFiniteTypeCartan C d) (i : Fin r) (j : Root r) :
    raiseAt j (seeds hc i) = 0 := by
  apply WithConv.ext
  ext x
  rcases j with ⟨(_|_),j⟩
  · exact Highest.topDual_F hc (delta i) j x
  · exact Highest.topDual_E hc (delta i) j x

lemma build_family (hc : IsFiniteTypeCartan C d) :
    ∃ (n : ℕ) (A : Subalgebra Aq (EndRing o d)) (G : Fin n → A),
       Algebra.adjoin Aq (Set.range G) = ⊤ ∧ Nonempty (Family o (seeds hc) G) := by
  apply family_exists o hc.2.2.1
  · have h := Set.finite_iUnion fun i : Fin r =>
      (desc_finite hc (seeds_mem hc i) (seeds_wt hc i)).image (Prod.mk i)
    apply h.subset
    rintro ⟨i,a,x⟩ ⟨p,t⟩
    exact Set.mem_iUnion.mpr ⟨i,(a,x),⟨p,t⟩,rfl⟩
  · intro i a x h
    exact ⟨h.mem hc (seeds_mem hc i),h.atTop o (seeds_top o hc i)⟩

variable {n : ℕ} {A : Subalgebra Aq (EndRing o d)} {G : Fin n → A}
variable (hc : IsFiniteTypeCartan C d) (H : Family o (seeds hc) G)

include H in
theorem family_triangular : Words.Triangular Aq G (Words.weightOrder (Words.curved H.deg)) := by
  apply Family.relations o H hc.2.2.1
  intro i j _
  exact exchange o hc (seeds_mem hc _) (seeds_mem hc _) (seeds_top o hc _) (seeds_top o hc _)
    (seeds_wt hc _) (seeds_wt hc _) (seeds_raise hc _) (H.desc i) (H.desc j)

include H in
theorem family_normalized : Normalized (d := d) o A := by
  intro i
  have hne : seeds hc i ≠ 0 := by
    intro e
    have h : (seeds hc i).ofConv 1 = 1 := Highest.topDual_one hc _
    rw [e] at h
    exact zero_ne_one h
  obtain ⟨j,hj,_,ej⟩ := H.cover i 0 (seeds hc i) .base hne
  have h := H.acts j
  rw [hj] at h
  refine ⟨G j,H.elt j,acts_subring o A _ _ _ h,?_⟩
  rw [ej]
  exact Highest.topDual_piece hc _

include H in
lemma witnesses (j : Fin n) : ∃ v f, ActsBy (d := d) o (G j) v f :=
  ⟨_,_,acts_subring o A _ _ _ (H.acts j)⟩

variable (gen : Algebra.adjoin Aq (Set.range G) = ⊤)

include H gen in
theorem family_noetherian : IsNoetherianRing A :=
  let _ := base_noetherian
  Words.noetherian G _ (family_triangular o hc H) gen

include H gen in
theorem finish_steps
    (steps : Relation.ReflTransGen
      (fun P Q : Submodule A (graded o d) => Nonempty (Cuts.Step P Q))
        (evKernel o hc.2.2.1 (scalar_subring o A) G gen (witnesses o hc H)) ⊥) :
    IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ :=
  by_fundamental o hc G _ (family_triangular o hc H) gen (scalar_subring o A)
    (family_normalized o hc H) (witnesses o hc H) steps

end IntegralCoordinates.Spectrum


namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}
variable {v : Weight r}

lemma sAt (hc : IsFiniteTypeCartan C d) (b : Bool) :
    ∃ S : Strings C d (Dual r), (∀ w f, S.H w f ↔ f ∈ OA C d ∧ side d b w f) ∧
    S.E = up b ∧ S.F = dn b := ⟨stringsAt hc b, fun _ _ => Iff.rfl, rfl,rfl⟩

namespace Gauss
open Strings
variable {V : Type} [AddCommGroup V] [Module Kq V]

def tri : ℕ → ℤ
  | 0 => 0
  | n+1 => tri n + n

lemma tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  induction b with
  | zero => simp [tri]
  | succ b h => rw [← Nat.add_assoc,tri,tri,h,Nat.cast_add,Nat.cast_succ]; ring

lemma twice_tri (n : ℕ) : 2*tri n = (n:ℤ)^2 - n := by
  induction n with
  | zero => simp [tri]
  | succ n h => rw [tri,Nat.cast_succ]; linear_combination h

def exponent (rev : Bool) (w : ℤ) (a b : ℕ) :=
  if rev then tri a + tri b - (b:ℤ)^2 + b*w else
    -tri a - tri b - (a:ℤ)^2 - a*w + 2*a*b

def coef (t : Kq) (rev : Bool) (w : ℤ) (a b : ℕ) :=
  (-1)^a * t ^ exponent rev w a b

lemma coef_add (t : Kq) (ht : t ≠ 0) (rev : Bool) (w : ℤ) (a b j : ℕ) :
    coef t rev w (a+j) (b+j) =
      coef t rev w a b * ((-1)^j * (t ^ (if rev then w + a - b - 1 else -(w+a-b-1))) ^ j) := by
  have he : exponent rev w (a+j) (b+j) = exponent rev w a b +
      (if rev then w + a - b - 1 else -(w+a-b-1)) * j := by
    cases rev <;> simp only [exponent, Bool.false_eq_true, if_true, if_false, tri_add, Nat.cast_add]
    · linear_combination -(twice_tri j)
    · linear_combination twice_tri j
  rw [coef,coef,he,zpow_add₀ ht,zpow_mul,zpow_natCast,pow_add]
  ring

omit [Module Kq V] in
lemma triangle (K : ℕ) (f : ℕ → ℕ → V) :
    (∑ s ∈ Finset.range K, ∑ j ∈ Finset.range (s+1), f s j) =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (K-k), f (k+j) j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun p _ => ⟨p.1-p.2,p.2⟩) (fun p _ => ⟨p.1+p.2,p.2⟩)
  all_goals
    rintro ⟨s,j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Nat.add_sub_cancel] at *
  all_goals first | omega | rw [Nat.sub_add_cancel (by omega : j ≤ s)]

lemma alternating (hd : ∀ i, 0 < d i) (i : Fin r) (rev : Bool) {N : ℤ}
    (hN : 0 < N) (K : ℕ) (hk : N < K) :
    ∑ j ∈ Finset.range K, (-1)^j * chooseQ (qi d i) N j *
      (qi d i ^ (if rev then N-1 else -(N-1))) ^ j = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, N = ↑(n+1:ℕ) := ⟨(N-1).toNat,by omega⟩
  rw [← Finset.sum_subset (Finset.range_mono (by omega : n+2 ≤ K))]
  · have h : (∑ j ∈ Finset.range (n+2), (-1)^j * qBinom (qi d i) (n+1) j *
        (qi d i ^ (if rev then (n:ℤ) else -(n:ℤ))) ^ j) = 0 := by
      cases rev
      · exact alternate hd i n
      · exact alternate_pos hd i n
    rw [← h]
    apply Finset.sum_congr rfl
    intro j hj
    rw [chooseQ_eq hd i _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),Nat.cast_succ,add_sub_cancel_right]
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [chooseQ_lt _ _ _ (by omega) (by omega),mul_zero,zero_mul]

lemma diagonal (R : Strings C d V) (hc : IsFiniteTypeCartan C d) {w : Wt r} {x : V}
    (hx : R.H w x) (i : Fin r) (rev : Bool) (a b K : ℕ) (h : a = 0 ∨ b = 0)
    (hp : 0 < w i + a - b)
    (hn : ∀ s : ℕ, K ≤ (s:ℤ) + (w i + a - b) → dp d i (R.E i) (a+s) x = 0) :
    ∑ s ∈ Finset.range K, coef (qi d i) rev (w i) (a+s) (b+s) •
      dp d i (R.E i) (a+s) (dp d i (R.F i) (b+s) x) = 0 := by
  let N := w i + a - b
  let y (s : ℕ) := dp d i (R.F i) (b+s) (dp d i (R.E i) (a+s) x)
  let c (s : ℕ) := coef (qi d i) rev (w i) (a+s) (b+s)
  have eq (s : ℕ) : dp d i (R.E i) (a+s) (dp d i (R.F i) (b+s) x) =
      ∑ j ∈ Finset.range (s+1), chooseQ (qi d i) N j • y (s-j) := by
    rw [R.straight hc hx i,show w i + ↑(a+s) - ↑(b+s) = N by dsimp [N]; omega,
      ← Finset.sum_subset (Finset.range_mono (by omega : s+1 ≤ a+s+1))]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [times,y,if_pos (by omega : j ≤ b+s),Nat.add_sub_assoc (by omega : j ≤ s)]
    intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    simp [times,if_neg (by omega : ¬ j ≤ b+s)]
  simp_rw [eq, Finset.smul_sum]
  rw [triangle K (fun s j => c s • chooseQ (qi d i) N j • y (s-j))]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Nat.add_sub_cancel]
  by_cases he : (K:ℤ) ≤ k + N
  · simp [y,hn k he]
  have alt := alternating hc.2.2.1 i rev hp (K-k) (by dsimp [N] at *; omega)
  conv_rhs => rw [← smul_zero (c k), ← zero_smul Kq (y k), ← alt,Finset.sum_smul, Finset.smul_sum]
  have h0 : w i + ↑(a+k) - ↑(b+k) = N := by dsimp [N]; omega
  simp only [c, ← Nat.add_assoc,coef_add _ (qi_ne d i) rev _ (a+k) (b+k),h0]
  simp only [smul_smul, mul_assoc]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  dsimp [N]
  ring


lemma combine (hd : ∀ i, 0 < d i) (i : Fin r) (D : Module.End Kq V) (a b : ℕ) (x : V) :
    dp d i D a (dp d i D b x) = qBinom (qi d i) (a+b) a • dp d i D (a+b) x := by
  simp only [dp,qBinom,LinearMap.smul_apply,map_smul,pow_add,Module.End.mul_apply,
    smul_smul, Nat.add_sub_cancel_left]
  congr 1
  have h := fact_nonzero hd i (a+b)
  field_simp

def factor (t : Kq) (lower inv : Bool) (k : ℤ) (n : ℕ) : Kq :=
  (if lower = inv then (1:Kq) else (-1)^n) *
  t ^ ((if inv then tri n else -tri n) + (if lower then n*k - (n:ℤ)^2 else 0))

def moved (lower : Bool) (k : ℤ) (n : ℕ) := if lower then k-2*n else k+2*n

lemma inverse_terms (hd : ∀ i, 0 < d i) (i : Fin r) (lower inv : Bool) (k : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1),
      factor (qi d i) lower (!inv) (moved lower k j) (n-j) *
      factor (qi d i) lower inv k j * qBinom (qi d i) n j) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [factor,moved,tri,qBinom,qFact]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    let t := qi d i
    let z : ℤ := if inv then n else -(n:ℤ)
    have hh : ∑ j ∈ Finset.range (n+2), (-1)^j * qBinom t (n+1) j * (t^z)^j = 0 := by
      cases inv
      · exact alternate hd i n
      · exact alternate_pos hd i n
    conv_rhs => rw [← mul_zero (factor t lower (!inv) k (n+1)), ← hh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have le : j ≤ n+1 := by simp only [Finset.mem_range] at hj; omega
    have ht : t ≠ 0 := qi_ne d i
    have he : tri (n+1-j) = tri (n+1) + tri j - n*j := by
      have h := tri_add (n+1-j) j
      rw [Nat.sub_add_cancel le,Nat.cast_sub le,Nat.cast_succ] at h
      linear_combination -h - twice_tri j
    have hs : (-1:Kq)^(n+1-j) = (-1)^(n+1)*(-1)^j := by
      rw [pow_sub₀ _ (by simp) le, ← inv_pow,inv_neg,inv_one]
    change factor t _ _ _ _ * factor t _ _ _ _ * qBinom t _ _ = _
    rw [← zpow_natCast (t^z),← zpow_mul]
    let e (b : Bool) (w : ℤ) (m : ℕ) : ℤ :=
      (if b then tri m else -tri m) + (if lower then m*w - (m:ℤ)^2 else 0)
    have ex : e (!inv) (moved lower k j) (n+1-j) + e inv k j =
        e (!inv) k (n+1) + z*j := by
      cases lower <;> cases inv <;>
        simp only [e,moved,z,Bool.not_true,Bool.not_false,Bool.false_eq_true,
          if_true,if_false,he,Nat.cast_sub le,Nat.cast_succ] <;> ring
    let u (b : Bool) (m : ℕ) : Kq := if lower = b then 1 else (-1)^m
    have sign : u (!inv) (n+1-j) * u inv j = u (!inv) (n+1) * (-1)^j := by
      cases lower <;> cases inv <;> simp [u,hs]
    change (u (!inv) (n+1-j) * t ^ e (!inv) (moved lower k j) (n+1-j)) *
        (u inv j * t ^ e inv k j) * _ = u (!inv) (n+1) * t ^ e (!inv) k (n+1) * _
    rw [mul_mul_mul_comm,← zpow_add₀ ht,ex,zpow_add₀ ht,sign]
    ring


lemma factor_mem (d : Wt r) (i : Fin r) (l p : Bool) (k : ℤ) (n : ℕ) :
    factor (qi d i) l p k n ∈ Aq := by
  apply Aq.mul_mem _ (qi_mem d i _)
  split
  · exact Aq.one_mem
  · exact Aq.pow_mem (Aq.neg_mem Aq.one_mem) _

lemma factor_ne (d : Wt r) (i : Fin r) (l p : Bool) (k : ℤ) (n : ℕ) :
    factor (qi d i) l p k n ≠ 0 := by
  apply mul_ne_zero _ (zpow_ne_zero _ (qi_ne d i))
  split <;> simp

lemma factor_pair (t : Kq) (ht : t ≠ 0) (rev : Bool) (k : ℤ) (a b : ℕ) :
    factor t (!rev) rev (moved rev k b) a * factor t rev rev k b =
      coef t rev (if rev then k else -k) a b := by
  cases rev <;> simp only [coef,factor,moved,exponent,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,one_mul,mul_assoc,← zpow_add₀ ht] <;>
      congr 2 <;> ring


def total {ι : Type} : (ι → V) →ₗ[Kq] V :=
  (Finsupp.lsum Kq (fun _ : ι => (LinearMap.id : V →ₗ[Kq] V))).comp
    (Finsupp.lcoeFun (R := Kq)).leftInverse

lemma total_eq {ι : Type} (f : ι → V) (s : Finset ι) (h : ∀ i, i ∉ s → f i = 0) :
    total f = ∑ i ∈ s, f i := by
  classical
  let g := ∑ i ∈ s, Finsupp.single i (f i)
  have eg : Finsupp.lcoeFun (R := Kq) g = f := by
    ext j
    simp only [g,Finsupp.lcoeFun_apply,Finsupp.finsetSum_apply]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj, Finsupp.single_eq_same]
      intro i _ e
      exact Finsupp.single_eq_of_ne (Ne.symm e)
    rw [h j hj]
    exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (by rintro rfl;contradiction)
  have hi : Function.Injective (Finsupp.lcoeFun (R := Kq) (α := ι) (M := V)) :=
    fun a b e => Finsupp.ext fun j => congrFun e j
  conv_lhs => rw [← eg,total,LinearMap.comp_apply,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
  simp only [g,map_sum,Finsupp.lsum_single,LinearMap.id_apply]

def Ends {V : Type} [Zero V] (x : ℕ → V) := ∃ n : ℕ, ∀ k, n ≤ k → x k = 0

lemma Ends.map {V W : Type} [Zero V] [Zero W] {x : ℕ → V} (h : Ends x)
    {y : ℕ → W} (p : ∀ i, x i = 0 → y i = 0) : Ends y := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,fun k hk => p k (hn k hk)⟩

lemma trunc (f : ℕ → V) (n : ℕ) (h : ∀ k, n ≤ k → f k = 0) :
    total f = ∑ i ∈ Finset.range n, f i :=
  total_eq f _ fun k hk => h k (le_of_not_gt (mt Finset.mem_range.mpr hk))

lemma total_map {W : Type} [AddCommGroup W] [Module Kq W] (L : V →ₗ[Kq] W)
    {f : ℕ → V} (h : Ends f) : L (total f) = total fun i => L (f i) := by
  obtain ⟨n,hn⟩ := h
  rw [trunc _ n hn,map_sum,trunc _ n (fun i hi => by rw [hn i hi,map_zero])]

lemma total_smul (a : Kq) (f : ℕ → V) :
    a • total f = total fun i => a • f i := (map_smul total a f).symm

lemma total_tri (f : ℕ → ℕ → V) (N : ℕ) (h : ∀ j k, N ≤ j+k → f j k = 0) :
    total (fun j => total (f j)) =
      ∑ s ∈ Finset.range N, ∑ j ∈ Finset.range (s+1), f j (s-j) := by
  rw [triangle N (fun s j => f j (s-j))]
  simp only [Nat.add_sub_cancel]
  rw [trunc _ N (by
    intro j hj
    rw [show f j = 0 by ext k; exact h j k (by omega),map_zero])]
  trans ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range (N-j), f j k
  · exact Finset.sum_congr rfl fun j _ => trunc _ _ fun k hk => h j k (by omega)
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun p _ => ⟨p.2,p.1⟩) (fun p _ => ⟨p.2,p.1⟩)
  all_goals rintro ⟨s,j⟩ hs; simp only [Finset.mem_sigma, Finset.mem_range] at * <;> omega


lemma total_diag (f : ℕ → ℕ → V) (a b : ℕ) (h0 : a = 0 ∨ b = 0)
    (h : ∀ j k, k+b ≠ j+a → f j k = 0)
    (N : ℕ) (hn : ∀ j k, N ≤ j → f j k = 0) :
    total (fun j => total (f j)) = total fun s => f (b+s) (a+s) := by
  rw [trunc _ (b+N) (by
    intro j hj; rw [show f j = 0 by ext k; exact hn j k (by omega),map_zero]),
    trunc _ N (fun s hs => hn _ _ (by omega)), Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range b),zero_add]
  · apply Finset.sum_congr rfl
    intro s _
    rw [total_eq _ {a+s} (by intro k hk; simp only [Finset.mem_singleton] at hk; exact h _ _ (by omega)),
      Finset.sum_singleton]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show f j = 0 by ext k; exact h j k (by omega),map_zero]

def shift (side : Bool) (k : ℤ) : ℤ := if side then -((k+1)^2 / 4) else 0

def amp (t : Kq) (side lower inv : Bool) (k : ℤ) (n : ℕ) :=
  t ^ (shift side (moved lower k n) - shift side k) * factor t lower inv k n

lemma shift_up (k : ℤ) (n : ℕ) :
    shift true (moved false k n) - shift true k = -(n:ℤ)*k - (n:ℤ)^2 - n := by
  simp only [shift,moved,if_true,Bool.false_eq_true,if_false]
  rw [show (k+2*(n:ℤ)+1)^2 = (k+1)^2 + (n*k+(n:ℤ)^2+n)*4 by ring,
    Int.add_mul_ediv_right _ _ (by decide : (4:ℤ) ≠ 0)]
  ring

lemma moved_add (l : Bool) (k : ℤ) (a b : ℕ) :
    moved l (moved l k b) a = moved l k (a+b) := by
  cases l <;> simp [moved] <;> ring

lemma amp_mem (d : Wt r) (i : Fin r) (s l p : Bool) (k : ℤ) (n : ℕ) :
    amp (qi d i) s l p k n ∈ Aq := Aq.mul_mem (qi_mem _ _ _) (factor_mem _ _ _ _ _ _)

lemma amp_inv_mem (d : Wt r) (i : Fin r) (s l p : Bool) (k : ℤ) (n : ℕ) :
    (amp (qi d i) s l p k n)⁻¹ ∈ Aq := by
  rw [amp,mul_inv_rev, factor,mul_inv_rev,← zpow_neg,← zpow_neg]
  apply Aq.mul_mem _ (qi_mem d i _)
  apply Aq.mul_mem (qi_mem d i _)
  split
  · rw [inv_one]; exact Aq.one_mem
  · rw [← inv_pow,inv_neg,inv_one]; exact Aq.pow_mem (Aq.neg_mem Aq.one_mem) _

lemma amp_ne (d : Wt r) (i : Fin r) (s l p : Bool) (k : ℤ) (n : ℕ) :
    amp (qi d i) s l p k n ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (qi_ne d i)) (factor_ne _ _ _ _ _ _)

lemma inverse_sum (hd : ∀ i, 0 < d i) (i : Fin r) (s l p : Bool) (k : ℤ)
    (D : Module.End Kq V) (x : V) (hn : Ends (fun n => dp d i D n x)) :
    total (fun b => total fun a =>
      (amp (qi d i) s l (!p) (moved l k b) a * amp (qi d i) s l p k b) •
        dp d i D a (dp d i D b x)) = x := by
  obtain ⟨N,hN⟩ := hn
  dsimp only at hN
  rw [total_tri _ (N+1) (by
    intro b a hab; rw [combine hd, hN (a+b) (by omega),smul_zero,smul_zero])]
  have eq (n : ℕ) :
      (∑ b ∈ Finset.range (n+1),
      (amp (qi d i) s l (!p) (moved l k b) (n-b) * amp (qi d i) s l p k b) •
        dp d i D (n-b) (dp d i D b x)) =
      (qi d i ^ (shift s (moved l k n) - shift s k)) •
        (if n = 0 then (1:Kq) else 0) • dp d i D n x := by
    rw [← inverse_terms hd i l p k n,Finset.sum_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have sym : qBinom (qi d i) n (n-b) = qBinom (qi d i) n b := by
      rw [qBinom,qBinom,Nat.sub_sub_self le,mul_comm (qFact _ (n-b))]
    rw [combine hd,Nat.sub_add_cancel le,sym,amp,amp,moved_add,Nat.sub_add_cancel le,
      mul_mul_mul_comm,← zpow_add₀ (qi_ne d i),sub_add_sub_cancel,smul_smul,smul_smul]
    rw [mul_assoc]
  simp_rw [eq]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · have e : moved l k 0 = k := by cases l <;> simp [moved]
    simp [e]
  intro b _ hb; simp [hb]


lemma flip_sum (R : Strings C d V) (hc : IsFiniteTypeCartan C d) {w : Wt r} {x : V}
    (hx : R.H w x) (i : Fin r) (s p : Bool) (k j : ℤ) (hw : w i = if p then k else -k)
    (hp : if p then 0 < k+j else k+j < 0)
    (he : Ends (fun n => dp d i (R.E i) n x)) (hf : Ends (fun n => dp d i (R.F i) n x)) :
    total (fun b => total fun a =>
      if moved (!p) (moved p k b) a = j then
        (amp (qi d i) s (!p) p (moved p k b) a * amp (qi d i) s p p k b) •
          dp d i (R.E i) a (dp d i (R.F i) b x) else 0) = 0 := by
  by_cases hj : ∃ a b, moved (!p) (moved p k b) a = j
  case neg =>
    push Not at hj
    simp only [if_neg (hj _ _),show (fun _ : ℕ => (0:V)) = 0 from rfl,map_zero]
  obtain ⟨A,B,hAB⟩ := hj
  let a := A-B
  let b := B-A
  have h : a = 0 ∨ b = 0 := by dsimp [a,b];omega
  have eq (m n : ℕ) : moved (!p) (moved p k m) n = j ↔ n+b = m+a := by
    cases p <;> simp only [moved,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,a,b] at * <;> omega
  have pos : 0 < w i + a - b := by
    cases p <;> simp only [moved,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,a,b] at * <;> omega
  obtain ⟨M,hM⟩ := hf
  obtain ⟨N,hN⟩ := he
  dsimp only at hM hN
  let L := M+N+(w i+a-b).toNat
  rw [total_diag _ a b h (by intro m n hn; rw [if_neg (mt (eq m n).mp hn)]) L (by
    intro m n hm
    rw [hM m (by dsimp [L] at hm;omega),map_zero,smul_zero,ite_self])]
  rw [trunc _ L (by
    intro m hm
    rw [hM (b+m) (by dsimp [L] at hm;omega),map_zero,smul_zero,ite_self])]
  have dg := diagonal R hc hx i p a b L h pos (fun m hm => hN _ (by dsimp [L] at hm;omega))
  conv_rhs => rw [← smul_zero (qi d i ^ (shift s j - shift s k)), ← dg, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have e := (eq (b+m) (a+m)).mpr (by omega)
  rw [if_pos e,amp,amp,e,mul_mul_mul_comm,← zpow_add₀ (qi_ne d i),sub_add_sub_cancel,
    factor_pair _ (qi_ne d i),hw,smul_smul]

end Gauss
namespace RightSide
def Diagonal (C : Matrix (Fin r) (Fin r) ℤ) (d : Wt r) (p : Wt r → Kq) : Prop :=
  ∀ f ∈ OA C d, ∃ g ∈ OA C d, ∀ w y, piece d w g y 1 = p w * piece d w f y 1

lemma Diagonal.one : Diagonal C d (fun _ => 1) :=
  fun f hf => ⟨f, hf, fun _ _ => (one_mul _).symm⟩

lemma Diagonal.mul {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w * s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hs f hf
  obtain ⟨u,hu,eu⟩ := hp g hg
  exact ⟨u,hu,fun w y => by rw [eu, eg, mul_assoc]⟩

lemma Diagonal.add {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w + s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hp f hf
  obtain ⟨u,hu,eu⟩ := hs f hf
  exact ⟨g+u,add_mem hg hu,fun w y => by rw [piece_add, eg, eu, add_mul]⟩

lemma Diagonal.sub {p s : Wt r → Kq} (hp : Diagonal C d p) (hs : Diagonal C d s) :
    Diagonal C d (fun w => p w - s w) := by
  intro f hf
  obtain ⟨g,hg,eg⟩ := hp f hf
  obtain ⟨u,hu,eu⟩ := hs f hf
  exact ⟨g-u,sub_mem hg hu,fun w y => by rw [piece_sub, eg, eu, sub_mul]⟩

lemma diagonal_choose (hc : IsFiniteTypeCartan C d) (i : Fin r) (n : ℕ) :
    Diagonal C d (fun w => chooseQ (qi d i) (w i) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf
    let E := fun m => divT d (gE i) i m
    let F := fun m => divT d (gF i) i m

    have low (j : ℕ) (hj : j < n) :
        ∃ g ∈ OA C d, ∀ w y, piece d w g y 1 = chooseQ (qi d i) (w i) j *
          piece d w f y (F (n-j) * (E (n-j) * 1)) := by
      obtain ⟨g,hg,eg⟩ := ih j hj _ (tr_divF hc true i (n-j) (tr_divE hc true i (n-j) hf))
      refine ⟨g,hg,fun w y => ?_⟩
      rw [eg,tr_piece_right,tr_piece_right,one_mul,mul_one]
    choose! g hg eg using low
    have sum_mem := Subring.sum_mem (OA C d) (t := Finset.range n)
      (f := g) fun j hj => hg j (Finset.mem_range.mp hj)
    refine ⟨_, sub_mem (tr_divE hc true i n (tr_divF hc true i n hf)) sum_mem, fun w y => ?_⟩
    rw [piece_sub, tr_piece_right, tr_piece_right, one_mul, ← mul_one (divT _ (gF i) i n),
      piece_divEF hc hf _ _ _ _ _ _ le_rfl, add_sub_cancel_right, piece_sum,
      Finset.sum_range_succ]
    simp only [tsub_self, divT_zero, one_mul]
    rw [add_sub_right_comm, sub_eq_zero.mpr (Finset.sum_congr rfl fun j hj =>
      (eg j (Finset.mem_range.mp hj) w y).symm), zero_add]

lemma Diagonal.const {a : Kq} (ha : a ∈ Aq) : Diagonal C d (fun _ => a) := by
  intro f hf
  refine ⟨_, oa_scalar ha hf, fun w y => ?_⟩
  have e : series (a • f) y 1 = a • series f y 1 := rfl
  rw [piece, e, map_smul, Finsupp.smul_apply, smul_eq_mul, piece]


lemma Diagonal.coord (hc : IsFiniteTypeCartan C d) (i : Fin r) :
    Diagonal C d (fun w => qi d i ^ w i) := by
  intro f hf
  refine ⟨_, tr_K true i hf, fun w y => ?_⟩
  rw [tr_piece_right,one_mul,← mul_one (gK i),piece_K hc.2.2.1 (oa_reg hf)]

lemma diagonal_shift (hc : IsFiniteTypeCartan C d) (i : Fin r) (l n : ℕ) :
    Diagonal C d (fun w => chooseQ (qi d i) (w i + l) n) := by
  induction l generalizing n with
  | zero => simpa only [Nat.cast_zero, add_zero] using diagonal_choose hc i n
  | succ l ih =>
    cases n with
    | zero => simp only [chooseQ_zero]; exact Diagonal.one
    | succ n =>
      have a := Diagonal.const (C := C) (d := d) (qi_mem d i (-(n+1:ℤ)))
      have b := Diagonal.const (C := C) (d := d) (qi_mem d i (l-(n:ℤ)))
      have h := (a.mul (ih (n+1))).add (((Diagonal.coord hc i).mul b).mul (ih n))
      convert h using 1
      funext w
      rw [Nat.cast_succ, ← add_assoc, chooseQ_pascal hc.2.2.1,
        ← zpow_add₀ (qi_ne d i), add_sub_assoc]

lemma diagonal_lt (hc : IsFiniteTypeCartan C d) {v w : Wt r} (i : Fin r) (hlt : v i < w i) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ p v = 0 := by
  let k := (-v i).toNat
  let n := (w i + k).toNat
  refine ⟨_, diagonal_shift hc i k n, ?_, chooseQ_lt _ _ _ (by unfold k; omega) (by unfold n k; omega)⟩
  rw [show w i + k = (n : ℤ) by unfold n k; omega]
  exact chooseQ_diag hc.2.2.1 _ _

lemma diagonal_sep (hc : IsFiniteTypeCartan C d) {v w : Wt r} (hne : v ≠ w) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ p v = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hi with h|h
  · exact diagonal_lt hc i h
  · obtain ⟨p,hp,ev,ew⟩ := diagonal_lt hc i h
    exact ⟨_, Diagonal.one.sub hp, by rw [ew, sub_zero], by rw [ev, sub_self]⟩

lemma diagonal_fin (hc : IsFiniteTypeCartan C d) (w : Wt r) (s : Finset (Wt r)) :
    ∃ p, Diagonal C d p ∧ p w = 1 ∧ ∀ v ∈ s, v ≠ w → p v = 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨_, Diagonal.one, rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨p,hp,ew,es⟩ := ih
    by_cases haw : a = w
    · subst a
      exact ⟨p,hp,ew,fun v hv h => es v ((Finset.mem_insert.mp hv).resolve_left h) h⟩
    obtain ⟨u,hu,uw,ua⟩ := diagonal_sep hc haw
    refine ⟨_,hp.mul hu,by rw [ew,uw,one_mul],fun v hv h => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [ua,mul_zero]
    · rw [es v hv h,zero_mul]

lemma weight_proj (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (w : Wt r) :
    ∃ g ∈ OA C d, ∀ y, g.ofConv y = piece d w f y 1 := by
  classical
  have hd := hc.2.2.1
  let s := (weights_finite hd (oa_reg hf)).toFinset
  obtain ⟨p,hp,ew,es⟩ := diagonal_fin hc w s
  obtain ⟨g,hg,eg⟩ := hp f hf
  refine ⟨g,hg,fun y => ?_⟩
  let t := insert w (weights_finite hd (oa_reg hg)).toFinset
  have sub : weights d g ⊆ (t : Set (Wt r)) := by
    intro a ha
    exact Finset.mem_insert_of_mem (Set.Finite.mem_toFinset _ |>.mpr ha)
  have h := weight_sum hd (oa_reg hg) sub y 1
  rw [mul_one] at h
  rw [← h, Finset.sum_eq_single_of_mem w (Finset.mem_insert_self _ _), eg, ew, one_mul]
  intro v _ hv
  rw [eg]
  by_cases hs : v ∈ s
  · rw [es v hs hv, zero_mul]
  have hv' : v ∉ weights d f := fun ha => hs ((Set.Finite.mem_toFinset _).mpr ha)
  rw [show piece d v f y 1 = 0 from not_ne_iff.mp fun h => hv' ⟨_,_,h⟩, mul_zero]


end RightSide

lemma split_side (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (b : Bool) :
    ∃ (s : Finset (Wt r)) (g : Wt r → Dual r), f = ∑ w ∈ s, g w ∧
      ∀ w, g w ∈ OA C d ∧ side d b w (g w) := by
  classical
  have hd := hc.2.2.1
  let s := (weights_finite hd (oa_reg hf)).toFinset
  have h (x y : T r) := weight_sum hd (oa_reg hf)
    (s := s) (fun _ hw => (Set.Finite.mem_toFinset _).mpr hw) x y
  cases b
  · choose g hg eg using weight_proj hc hf
    refine ⟨s,g,?_,fun w => ⟨hg w,fun i => ?_⟩⟩
    · apply WithConv.ext
      ext x
      simp only [WithConv.ofConv_sum,LinearMap.sum_apply,eg,h,one_mul]
    apply WithConv.ext
    ext x
    rw [tr_l,eg,piece_K hd (oa_reg hf),WithConv.ofConv_smul,LinearMap.smul_apply,eg,smul_eq_mul]
  choose g hg eg using RightSide.weight_proj hc hf
  refine ⟨s,g,?_,fun w => ⟨hg w,fun i => ?_⟩⟩
  · apply WithConv.ext
    ext x
    simp only [WithConv.ofConv_sum,LinearMap.sum_apply,eg,h,mul_one]
  apply WithConv.ext
  ext x
  have e : piece d w f x (gK i * 1) = piece d w f (x*gK i) 1 := by
    unfold piece
    rw [commute_tor (v := 0) (d := d) (by
      intro a b j
      simpa only [Pi.zero_apply,zpow_zero,one_mul] using (oa_laws hf a b).kk j i),
      char_zero,one_mul]
  rw [tr_r,eg,← e,piece_K hd (oa_reg hf),WithConv.ofConv_smul,LinearMap.smul_apply,eg,smul_eq_mul]

lemma split_vanish (hd : ∀ i, 0 < d i) {b : Bool} {s : Finset (Wt r)} {g : Wt r → Dual r}
    (e : f = ∑ w ∈ s, g w) (hg : ∀ w, g w ∈ OA C d ∧ side d b w (g w))
    (w : Wt r) (hw : w ∈ s) (L : Dual r →ₗ[Kq] Kq) (hL : ∀ z, L (tr b (tor r z) f) = 0) :
    L (g w) = 0 := by
  classical
  have hh : (∑ v ∈ s, L (g v) • charFn d v) = 0 := by
    ext z
    specialize hL z
    rw [e,map_sum,map_sum] at hL
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,charFn]
    simpa only [tor_tr (hg _).2,map_smul,smul_eq_mul,mul_comm] using hL
  have h := DFunLike.congr_fun (congrArg (coeffs d) hh) w
  simp only [map_sum,map_smul,coeffs_char hd,map_zero,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Finsupp.zero_apply] at h
  rw [Finset.sum_eq_single_of_mem w hw,Finsupp.single_eq_same,smul_eq_mul,mul_one] at h
  · exact h
  intro v _ hv; rw [Finsupp.single_eq_of_ne (Ne.symm hv),smul_zero]

variable (o : OrderingKey C)
lemma split_at (hd : ∀ i, 0 < d i) {b : Bool} {s : Finset (Wt r)} {g : Wt r → Dual r}
    (e : f = ∑ w ∈ s, g w) (hg : ∀ w, g w ∈ OA C d ∧ side d b w (g w))
    {u : Wt r} (h : At o d u f) (w : Wt r) (hw : w ∈ s) : At o d u (g w) := by
  rintro a ⟨x,y,hxy⟩
  apply h
  by_contra hn
  let L : Dual r →ₗ[Kq] Kq := {
    toFun := fun f => piece d a f x y
    map_add' := fun f g => piece_add d a f g x y
    map_smul' := by
      intro c f
      rw [piece, show series (c • f) x y = c • series f x y from rfl,map_smul,Finsupp.smul_apply]
      rfl }
  exact hxy (split_vanish hd e hg w hw L (fun z => not_ne_iff.mp fun ha =>
    hn (tr_smaller d b (tor r z) f ⟨x,y,ha⟩)))

lemma outer_induct (hc : IsFiniteTypeCartan C d) {u : Wt r} (hf : f ∈ OA C d)
    (h : At o d u f) {P : Dual r → Prop} (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ g, g ∈ OA C d → At o d u g → ∀ v, outerWt d v g → P g) : P f := by
  have hd := hc.2.2.1
  obtain ⟨s,g,e,hg⟩ := split_side hc hf false
  rw [e]
  apply Finset.sum_induction _ P ha hz
  intro a ha'
  obtain ⟨t,y,ey,hy⟩ := split_side hc (hg a).1 true
  rw [ey]
  apply Finset.sum_induction _ P ha hz
  intro b hb
  apply hp _ (hy b).1 (split_at o hd ey hy (split_at o hd e hg h a ha') b hb)
    (fun c => if c then b else a)
  rintro (_|_)
  · intro i
    apply WithConv.ext
    ext x
    let L : Dual r →ₗ[Kq] Kq := {
      toFun := fun v => (tr false (gK i) v).ofConv x - (qi d i ^ a i • v : Dual r).ofConv x
      map_add' := by intros; simp only [map_add,smul_add,WithConv.ofConv_add,LinearMap.add_apply]; abel
      map_smul' := by
        intro c v
        rw [map_smul, smul_comm _ c, WithConv.ofConv_smul,LinearMap.smul_apply,WithConv.ofConv_smul,
          LinearMap.smul_apply,smul_sub]; rfl }
    apply sub_eq_zero.mp
    apply split_vanish hd ey hy b hb L
    intro z
    have hs : side d false a (tr true (tor r z) (g a)) := side_other (b := true) (hg a).2 _
    dsimp only [L,LinearMap.coe_mk,AddHom.coe_mk]
    rw [hs i,sub_self]
  · exact (hy b).2


end IntegralCoordinates.Spectrum
namespace IntegralCoordinates.Spectrum
open Strings Gauss
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}
variable {v : Weight r} {u : Wt r} (o : OrderingKey C)

abbrev Z (r : ℕ) := Wt r → Block r

def tag (d u : Wt r) : Dual r →ₗ[Kq] Z r where
  toFun f w := if w = u then piece d u f else 0
  map_add' a b := by
    funext w x y
    by_cases e : w = u <;> simp [e,piece_add]
  map_smul' a b := by
    funext w
    by_cases e : w = u <;> simp [e,piece_scalar]

lemma tag_eq (d u : Wt r) (f : Dual r) (w : Wt r) :
    tag d u f w = if w = u then piece d u f else 0 := rfl

lemma tag_mem (hf : f ∈ OA C d) (h : At o d u f) : tag d u f ∈ graded o d := by
  constructor
  · apply (Set.finite_singleton u).subset
    intro w hw
    by_contra he
    exact hw (if_neg (show w ≠ u from he))
  intro w
  rw [tag_eq]
  split
  · subst w; exact ⟨⟨_,hf⟩,Submodule.mem_top,h,rfl⟩
  exact zero_mem _

lemma tag_induct (hc : IsFiniteTypeCartan C d) {P : Z r → Prop} (hz : P 0)
    (ha : ∀ a b, P a → P b → P (a+b))
    (hp : ∀ u f, f ∈ OA C d → At o d u f → ∀ v, outerWt d v f → P (tag d u f))
    {x : Z r} (hx : x ∈ graded o d) : P x := by
  classical
  let s := hx.1.toFinset
  have e : x = ∑ w ∈ s, Pi.single w (x w) := by
    funext w
    rw [Finset.sum_apply]
    by_cases h : w ∈ s
    · rw [Finset.sum_eq_single_of_mem w h,Pi.single_eq_same]
      intro y _ hy; rw [Pi.single_eq_of_ne (Ne.symm hy)]
    rw [show x w = 0 from not_ne_iff.mp fun hn => h ((Set.Finite.mem_toFinset _).mpr hn)]
    symm
    exact Finset.sum_eq_zero fun y hy => Pi.single_eq_of_ne (by rintro rfl; contradiction) _
  rw [e]
  apply Finset.sum_induction _ P ha hz
  intro w _
  obtain ⟨f,_,hw,he⟩ := hx.2 w
  have eq : Pi.single w (x w) = tag d w f.val := by
    funext v; rw [tag_eq,he]; by_cases e : v = w <;> simp [e]
  rw [eq]
  exact outer_induct o hc f.property hw (P := fun g => P (tag d w g))
    (by rw [map_zero];exact hz) (fun a b p q => by rw [map_add];exact ha _ _ p q) (hp w)

def move (b : Bool) (a : T r) : Module.End Kq (Z r) where
  toFun z w x y := if b then z w x (y*a) else z w (a*x) y
  map_add' p q := by cases b <;> rfl
  map_smul' p q := by cases b <;> rfl

lemma move_tag (d u : Wt r) (b : Bool) (a : T r) (f : Dual r) :
    move b a (tag d u f) = tag d u (tr b a f) := by
  funext w x y
  by_cases e : w = u <;> cases b <;> simp [move,tag_eq,e,tr_piece_left,tr_piece_right]

def scales (d : Wt r) (b : Bool) (p : Wt r → Kq) : Module.End Kq (Z r) where
  toFun x u a c := Finsupp.linearCombination Kq p
    (coeffs d (fun z => move b (tor r z) x u a c))
  map_add' x y := by
    funext u a c
    simp only [map_add,Pi.add_apply,← Pi.add_def]
  map_smul' t x := by
    funext u a c
    simp only [map_smul,Pi.smul_apply,← Pi.smul_def,RingHom.id_apply]

lemma scales_tag (hd : ∀ i, 0 < d i) (b : Bool) (p : Wt r → Kq) (h : outerWt d v f) :
    scales d b p (tag d u f) = p (v b) • tag d u f := by
  funext w a c
  have e : (fun z => move b (tor r z) (tag d u f) w a c) =
      tag d u f w a c • charFn d (v b) := by
    funext z
    rw [move_tag,tor_tr (h b),map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,charFn,mul_comm]
  change Finsupp.linearCombination Kq p (coeffs d _) = _
  rw [e,map_smul,coeffs_char hd,map_smul,Finsupp.linearCombination_single,one_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_comm]


def rootVal (v : Weight r) (i : Root r) := v i.1 i.2
def rootMove (C : Matrix (Fin r) (Fin r) ℤ) (v : Weight r) (i : Root r) (l : Bool) (n : ℕ) :=
  if l then v - n • rt C i else v + n • rt C i

lemma rootVal_move (hc : IsFiniteTypeCartan C d) (v : Weight r) (i : Root r) (l : Bool) (n : ℕ) :
    rootVal (rootMove C v i l n) i = moved l (rootVal v i) n := by
  cases l <;> simp [rootVal,rootMove,rt,moved,alpha,hc.1,mul_comm]

def stepT (d : Wt r) (i : Root r) (l : Bool) (n : ℕ) :=
  divT d (if l then dnT i.1 i.2 else upT i.1 i.2) i.2 n
def divAct (d : Wt r) (i : Root r) (l : Bool) (n : ℕ) := tr i.1 (stepT d i l n)
def D (d : Wt r) (i : Root r) (l : Bool) (n : ℕ) := move i.1 (stepT d i l n)

lemma D_tag (d u : Wt r) (i : Root r) (l : Bool) (n : ℕ) (f : Dual r) :
    D d i l n (tag d u f) = tag d u (divAct d i l n f) := move_tag _ _ _ _ _

lemma divAct_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (i : Root r) (l : Bool) (n : ℕ) :
    divAct d i l n f ∈ OA C d := by
  cases l
  · exact raiseDiv_mem hc hf i n
  · exact lowerDiv_mem hc hf i n

lemma divAct_weight (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (l : Bool) (n : ℕ) : outerWt d (rootMove C v i l n) (divAct d i l n f) := by
  cases l
  · exact raiseDiv_weight hc hf h i n
  · exact lowerDiv_weight hc hf h i n

lemma divAct_at (p : At o d u f) (i : Root r) (l : Bool) (n : ℕ) :
    At o d u (divAct d i l n f) := fun w hw => p w (tr_smaller d _ _ _ hw)

lemma divAct_dp (d : Wt r) (i : Root r) (l : Bool) (n : ℕ) :
    divAct d i l n = dp d i.2 (if l then lowerAt i else raiseAt i) n := by
  apply LinearMap.ext
  intro x
  cases l
  · exact raiseDiv_pow d i n x
  · exact lowerDiv_pow d i n x

lemma divAct_ends (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (l : Bool) : Ends (fun n => divAct d i l n f) := by
  have hd := hc.2.2.1
  have ht := (weights_finite hd (oa_reg hf)).image (fun w => w i.2)
  obtain ⟨a,ha⟩ := ht.bddAbove
  obtain ⟨b,hb⟩ := ht.bddBelow
  refine ⟨(a-rootVal v i).toNat+(rootVal v i-b).toNat+1,fun n hn => ?_⟩
  by_contra he
  have h1 := tr_smaller d i.1 (stepT d i l n) f
    (side_weight hd he (divAct_weight hc hf h i l n i.1))
  have h2 : rootVal (rootMove C v i l n) i ∈ (fun w : Wt r => w i.2) '' weights d f :=
    ⟨_,h1,rfl⟩
  rw [rootVal_move hc] at h2
  have hh := ha h2
  have hl := hb h2
  cases l <;> simp only [moved,Bool.false_eq_true,if_true,if_false] at hh hl <;> omega

def byWeight (d : Wt r) (i : Root r) (p : ℤ → Kq) :=
  scales d i.1 (fun w => p (w i.2))

lemma byWeight_tag (hd : ∀ i, 0 < d i) (i : Root r) (p : ℤ → Kq) (h : outerWt d v f) :
    byWeight d i p (tag d u f) = p (rootVal v i) • tag d u f :=
  scales_tag hd _ _ h

def expOp (d : Wt r) (i : Root r) (l p : Bool) : Module.End Kq (Z r) :=
  total.comp (LinearMap.pi (fun n => (D d i l n).comp
    (byWeight d i (fun k => amp (qi d i.2) i.1 l p k n))))

def term (d : Wt r) (i : Root r) (l p : Bool) (k : ℤ) (f : Dual r) (n : ℕ) :=
  amp (qi d i.2) i.1 l p k n • divAct d i l n f

lemma term_ends (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (l p : Bool) : Ends (term d i l p (rootVal v i) f) :=
  (divAct_ends hc hf h i l).map (fun n hn => by rw [term,hn,smul_zero])

lemma exp_tag (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (l p : Bool) :
    expOp d i l p (tag d u f) = tag d u (total (term d i l p (rootVal v i) f)) := by
  rw [total_map _ (term_ends hc hf h i l p),expOp,LinearMap.comp_apply]
  apply congrArg total
  funext n
  rw [LinearMap.pi_apply, LinearMap.comp_apply, byWeight_tag hc.2.2.1 _ _ h,map_smul,D_tag,
    term,map_smul]


lemma exp_double (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (l p m q' : Bool) (g : ℤ → Kq) :
    byWeight d i g (expOp d i m q' (expOp d i l p (tag d u f))) =
      tag d u (total fun b => total fun a =>
        g (moved m (moved l (rootVal v i) b) a) •
          (amp (qi d i.2) i.1 m q' (moved l (rootVal v i) b) a *
            amp (qi d i.2) i.1 l p (rootVal v i) b) •
          divAct d i m a (divAct d i l b f)) := by
  obtain ⟨N,hN⟩ := divAct_ends hc hf h i l
  dsimp only at hN
  rw [exp_tag hc hf h,trunc _ N (by intro k hk; rw [term,hN k hk,smul_zero]),
    map_sum,map_sum,map_sum,trunc _ N (by
      intro k hk
      simp only [hN k hk,map_zero,smul_zero,show (fun _ : ℕ => (0 : Dual r)) = 0 from rfl]),map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hb := divAct_mem hc hf i l b
  have hwb := divAct_weight hc hf h i l b
  obtain ⟨M,hM⟩ := divAct_ends hc hb hwb i m
  dsimp only at hM
  rw [term,map_smul,map_smul,exp_tag hc hb hwb,trunc _ M (by intro a ha; rw [term,hM a ha,smul_zero]),
    map_sum, Finset.smul_sum,map_sum,trunc _ M (by intro a ha; rw [hM a ha,smul_zero,smul_zero]),map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [term,map_smul,map_smul,map_smul,byWeight_tag hc.2.2.1 _ _ (divAct_weight hc hb hwb i m a),
    rootVal_move hc,rootVal_move hc,rootVal_move hc,map_smul,map_smul]
  simp only [smul_smul]
  congr 1
  ring

variable {x : Z r}

lemma mul_mem_graded (hc : IsFiniteTypeCartan C d) {z : Kq} (hz : z ∈ Aq)
    (hx : x ∈ graded o d) : z • x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => z • x ∈ graded o d) (by simp)
    (fun a b p q => by rw [smul_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [← map_smul]
  exact tag_mem o (oa_scalar hz hf) (at_scalar o h z)

lemma D_mem (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool) (n : ℕ)
    (hx : x ∈ graded o d) : D d i l n x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => D d i l n x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [D_tag]; exact tag_mem o (divAct_mem hc hf i l n) (divAct_at o h i l n)

lemma exp_mem (hc : IsFiniteTypeCartan C d) (i : Root r) (l p : Bool)
    (hx : x ∈ graded o d) : expOp d i l p x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => expOp d i l p x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  obtain ⟨N,hN⟩ := term_ends hc hf hw i l p
  rw [exp_tag hc hf hw,trunc _ N hN,map_sum]
  apply AddSubgroup.sum_mem
  intro n _
  rw [term,map_smul,← D_tag]
  exact mul_mem_graded o hc (amp_mem _ _ _ _ _ _ _) (D_mem o hc i l n (tag_mem o hf h))

lemma byWeight_one (hc : IsFiniteTypeCartan C d) (i : Root r)
    (hx : x ∈ graded o d) : byWeight d i (fun _ => 1) x = x := by
  refine tag_induct o hc (P := fun z => byWeight d i (fun _ => 1) z = z) (map_zero _)
    (fun a b p q => by rw [map_add,p,q]) ?_ hx
  intro u f hf h v hw; rw [byWeight_tag hc.2.2.1 _ _ hw,one_smul]

lemma exp_inverse (hc : IsFiniteTypeCartan C d) (i : Root r) (l p : Bool)
    (hx : x ∈ graded o d) : expOp d i l (!p) (expOp d i l p x) = x := by
  refine tag_induct o hc (P := fun z => expOp d i l (!p) (expOp d i l p z) = z) (by simp)
    (fun a b p q => by rw [map_add,map_add,p,q]) ?_ hx
  intro u f hf h v hw
  have hn := divAct_ends hc hf hw i l
  simp_rw [divAct_dp] at hn
  have e := exp_double (u := u) hc hf hw i l p l (!p) (fun _ => 1)
  rw [byWeight_one o hc _ (exp_mem o hc _ _ _ (exp_mem o hc _ _ _ (tag_mem o hf h)))] at e
  simp only [one_smul,divAct_dp,inverse_sum hc.2.2.1 _ _ _ _ _ _ _ hn] at e
  exact e


def spot (d : Wt r) (i : Root r) (k : ℤ) :=
  byWeight d i (fun j => if j = k then 1 else 0)

lemma spot_tag (hd : ∀ i, 0 < d i) (i : Root r) (k : ℤ) (hw : outerWt d v f) :
    spot d i k (tag d u f) = if rootVal v i = k then tag d u f else 0 := by
  rw [spot,byWeight_tag hd _ _ hw]
  split <;> simp

def flipOp (d : Wt r) (i : Root r) (p : Bool) := (expOp d i (!p) p).comp (expOp d i p p)

lemma flip_tag (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : outerWt d v f)
    (i : Root r) (p : Bool) (j : ℤ) (hp : if p then 0 < rootVal v i+j else rootVal v i+j < 0) :
    spot d i j (flipOp d i p (tag d u f)) = 0 := by
  obtain ⟨R,hR,eE,eF⟩ := sAt hc i.1
  let S := if p then R else R.opposite
  let w := if p then v i.1 else -v i.1
  have hh : S.H w f := by
    cases p
    · change R.H (- -v i.1) f
      rw [neg_neg]; exact (hR _ _).mpr ⟨hf,h i.1⟩
    exact (hR _ _).mpr ⟨hf,h i.1⟩
  have hw : w i.2 = if p then rootVal v i else -rootVal v i := by cases p <;> rfl
  have e₁ (n : ℕ) : divAct d i (!p) n = dp d i.2 (S.E i.2) n := by
    rw [divAct_dp]; cases p
    · change dp _ _ (lowerAt i) _ = dp _ _ (R.F i.2) _;rw [eF];rfl
    · change dp _ _ (raiseAt i) _ = dp _ _ (R.E i.2) _;rw [eE];rfl
  have e₂ (n : ℕ) : divAct d i p n = dp d i.2 (S.F i.2) n := by
    rw [divAct_dp]; cases p
    · change dp _ _ (raiseAt i) _ = dp _ _ (R.E i.2) _;rw [eE];rfl
    · change dp _ _ (lowerAt i) _ = dp _ _ (R.F i.2) _;rw [eF];rfl
  have hn₁ := divAct_ends hc hf h i (!p)
  have hn₂ := divAct_ends hc hf h i p
  simp_rw [e₁] at hn₁
  simp_rw [e₂] at hn₂
  rw [spot,flipOp,LinearMap.comp_apply,exp_double hc hf h]
  simp only [ite_smul,one_smul,zero_smul,e₁,e₂,flip_sum S hc hh i.2 i.1 p _ j hw hp hn₁ hn₂,map_zero]

def cut (d : Wt r) (i : Root r) (k : ℤ) :=
  byWeight d i (fun j => if -j < k then 1 else 0)

lemma cut_tag (hd : ∀ i, 0 < d i) (i : Root r) (k : ℤ) (hw : outerWt d v f) :
    cut d i k (tag d u f) = if -rootVal v i < k then tag d u f else 0 := by
  rw [cut,byWeight_tag hd _ _ hw]; split <;> simp

lemma cut_mem (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ)
    (hx : x ∈ graded o d) : cut d i k x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => cut d i k x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [cut_tag hc.2.2.1 _ _ hw];split
  · exact tag_mem o hf h
  exact zero_mem _

lemma spot_sub (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ)
    (hx : x ∈ graded o d) : cut d i (k+1) x - cut d i k x = spot d i (-k) x := by
  refine tag_induct o hc (P := fun x => cut d i (k+1) x - cut d i k x = spot d i (-k) x)
    (by simp) (fun a b p q => by rw [map_add,map_add,map_add,← p,← q];abel) ?_ hx
  intro u f hf h v hw
  rw [cut_tag hc.2.2.1 _ _ hw,cut_tag hc.2.2.1 _ _ hw,spot_tag hc.2.2.1 _ _ hw]
  split_ifs <;> first | omega | abel

lemma spot_mem (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ)
    (hx : x ∈ graded o d) : spot d i k x ∈ graded o d := by
  rw [← neg_neg k,← spot_sub o hc i (-k) hx]
  exact sub_mem (cut_mem o hc _ _ hx) (cut_mem o hc _ _ hx)

lemma bounded_cut (hc : IsFiniteTypeCartan C d) (i : Root r) (hx : x ∈ graded o d) :
    ∃ n : ℕ, ∀ k : ℤ, (k ≤ -n → cut d i k x = 0) ∧ (n ≤ k → cut d i k x = x) := by
  refine tag_induct o hc (P := fun x => ∃ n : ℕ, ∀ k : ℤ, (k ≤ -n → cut d i k x = 0) ∧
    (n ≤ k → cut d i k x = x)) ⟨0,by simp⟩ ?_ ?_ hx
  · rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,fun k => ?_⟩
    rw [map_add]
    constructor <;> intro hk
    · rw [(hm k).1 (by omega),(hn k).1 (by omega),add_zero]
    rw [(hm k).2 (by omega),(hn k).2 (by omega)]
  intro u f hf h v hw
  refine ⟨(rootVal v i).natAbs+1,fun k => ?_⟩
  rw [cut_tag hc.2.2.1 _ _ hw]
  constructor
  · intro hk; rw [if_neg (by omega)]
  · intro hk; rw [if_pos (by omega)]

lemma sum_spots (hc : IsFiniteTypeCartan C d) (i : Root r) (hx : x ∈ graded o d) :

    ∃ n : ℕ, x = ∑ k ∈ Finset.range (n+n), spot d i (-(-↑n + k)) x := by
  obtain ⟨n,hn⟩ := bounded_cut o hc i hx
  refine ⟨n,?_⟩
  simp_rw [← spot_sub o hc _ _ hx]
  let F (k : ℕ) := cut d i (-↑n+k) x
  have e (k : ℕ) : cut d i (-↑n+k+1) x = F (k+1) := by simp [F,add_assoc]
  simp_rw [e]
  change x = ∑ k ∈ Finset.range (n+n), (F (k+1) - F k)
  rw [Finset.sum_range_sub]; dsimp only [F]; rw [(hn _).2 (by omega),(hn _).1 (by omega),sub_zero]


lemma cut_spot (hc : IsFiniteTypeCartan C d) (i : Root r) (j k : ℤ) (hx : x ∈ graded o d) :
    cut d i j (spot d i k x) = if -k < j then spot d i k x else 0 := by
  refine tag_induct o hc (P := fun x => cut d i j (spot d i k x) =
    if -k < j then spot d i k x else 0) (by simp)
    (fun a b p q => by rw [map_add,map_add,p,q];split <;> simp) ?_ hx
  intro u f hf h v hw
  rw [spot_tag hc.2.2.1 _ _ hw]
  split
  · subst k; rw [cut_tag hc.2.2.1 _ _ hw]
  simp

lemma spot_cut (hc : IsFiniteTypeCartan C d) (i : Root r) (j k : ℤ) (hx : x ∈ graded o d) :
    spot d i k (cut d i j x) = if -k < j then spot d i k x else 0 := by
  refine tag_induct o hc (P := fun x => spot d i k (cut d i j x) =
    if -k < j then spot d i k x else 0) (by simp)
    (fun a b p q => by rw [map_add,map_add,p,q];split <;> simp) ?_ hx
  intro u f hf h v hw
  rw [cut_tag hc.2.2.1 _ _ hw]
  split <;> simp only [map_zero,spot_tag hc.2.2.1 _ _ hw] <;> split_ifs <;> first | omega | rfl

lemma cut_test (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ) (hx : x ∈ graded o d) :
    (cut d i k x = x ↔ ∀ j : ℤ, k ≤ -j → spot d i j x = 0) ∧
    (cut d i k x = 0 ↔ ∀ j : ℤ, -j < k → spot d i j x = 0) := by
  obtain ⟨n,hn⟩ := sum_spots o hc i hx
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro e j hj
    simpa only [e,if_neg (not_lt.mpr hj)] using spot_cut o hc i k j hx
  · intro e
    rw [hn,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [cut_spot o hc _ _ _ hx]; split
    · rfl
    exact (e _ (by omega)).symm
  · intro e j hj
    simpa only [e,if_pos hj,map_zero] using (spot_cut o hc i k j hx).symm
  intro e
  rw [hn,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [cut_spot o hc _ _ _ hx]; split
  · exact e _ (by omega)
  rfl

lemma total_zero' {V : Type} [AddCommGroup V] [Module Kq V] :
    total (fun _ : ℕ => (0 : V)) = 0 := total_eq _ ∅ (fun _ _ => rfl) |>.trans (Finset.sum_empty)

lemma spot_exp (hc : IsFiniteTypeCartan C d) (i : Root r) (l p : Bool) (k j : ℤ)
    (hx : x ∈ graded o d) :
    spot d i j (expOp d i l p (spot d i k x)) =
      total fun n => if moved l k n = j then
        amp (qi d i.2) i.1 l p k n • D d i l n (spot d i k x) else 0 := by
  refine tag_induct o hc (P := fun x => spot d i j (expOp d i l p (spot d i k x)) =
    total fun n => if moved l k n = j then
      amp (qi d i.2) i.1 l p k n • D d i l n (spot d i k x) else 0)
    (by simp only [map_zero,smul_zero,ite_self,total_zero']) ?_ ?_ hx
  · intro a b ha hb
    rw [map_add,map_add,map_add,ha,hb,← map_add]
    apply congrArg total
    funext n; rw [Pi.add_apply,map_add,smul_add];split <;> simp
  intro u f hf h v hw
  rw [spot_tag hc.2.2.1 _ _ hw]
  split
  case isFalse => simp only [map_zero,smul_zero,ite_self,total_zero']
  subst k
  obtain ⟨N,hN⟩ := divAct_ends hc hf hw i l
  dsimp only at hN
  rw [exp_tag hc hf hw,trunc _ N (fun n hn => by rw [term,hN n hn,smul_zero]),
    map_sum,map_sum,trunc _ N (fun n hn => by rw [D_tag,hN n hn,map_zero,smul_zero,ite_self])]
  apply Finset.sum_congr rfl
  intro n _
  rw [term,map_smul,map_smul,spot_tag hc.2.2.1 _ _ (divAct_weight hc hf hw i l n),rootVal_move hc,D_tag]
  split <;> simp

lemma spot_exp_term (hc : IsFiniteTypeCartan C d) (i : Root r) (l p : Bool) (k : ℤ) (n : ℕ)
    (hx : x ∈ graded o d) :
    spot d i (moved l k n) (expOp d i l p (spot d i k x)) =
      amp (qi d i.2) i.1 l p k n • D d i l n (spot d i k x) := by
  rw [spot_exp o hc _ _ _ _ _ hx, total_eq _ {n},Finset.sum_singleton,if_pos rfl]
  intro a ha
  rw [Finset.mem_singleton] at ha
  rw [if_neg (by cases l <;> simp [moved,ha])]

lemma spot_flip (hc : IsFiniteTypeCartan C d) (i : Root r) (p : Bool) (k j : ℤ)
    (hp : if p then 0 < k+j else k+j < 0) (hx : x ∈ graded o d) :
    spot d i j (flipOp d i p (spot d i k x)) = 0 := by
  refine tag_induct o hc (P := fun x => spot d i j (flipOp d i p (spot d i k x)) = 0)
    (by simp) (fun a b pa pb => by rw [map_add,map_add,map_add,pa,pb,add_zero]) ?_ hx
  intro u f hf h v hw
  rw [spot_tag hc.2.2.1 _ _ hw]
  split
  · subst k; exact flip_tag hc hf hw i p j hp
  simp

lemma flip_mem (hc : IsFiniteTypeCartan C d) (i : Root r) (p : Bool)
    (hx : x ∈ graded o d) : flipOp d i p x ∈ graded o d :=
  exp_mem o hc i (!p) p (exp_mem o hc i p p hx)

lemma flip_inv (hc : IsFiniteTypeCartan C d) (i : Root r) (p : Bool)
    (hx : x ∈ graded o d) : flipOp d i (!p) (flipOp d i p x) = x := by
  simp only [flipOp,LinearMap.comp_apply,Bool.not_not]
  rw [exp_inverse o hc i (!p) p (exp_mem o hc _ _ _ hx),exp_inverse o hc i p p hx]

lemma cut_down (hc : IsFiniteTypeCartan C d) (i : Root r) (p : Bool) (k : ℤ)
    (hx : x ∈ graded o d) (e : cut d i k x = x) : cut d i k (expOp d i false p x) =
      expOp d i false p x := by
  apply (cut_test o hc i k (exp_mem o hc _ _ _ hx)).1.mpr
  intro j hj
  obtain ⟨n,hn⟩ := sum_spots o hc i hx
  rw [hn,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  let t := -(-(n:ℤ)+a)
  by_cases et : k ≤ -t
  · rw [(cut_test o hc i k hx).1.mp e t et,map_zero,map_zero]
  rw [spot_exp o hc i false p t j hx]
  have eq (b : ℕ) : moved false t b ≠ j := by simp only [moved,Bool.false_eq_true,if_false];omega
  simp only [if_neg (eq _),total_zero']

lemma cut_flip (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ) (hx : x ∈ graded o d) :
    cut d i k x = 0 ↔ cut d i (1-k) (flipOp d i false x) = flipOp d i false x := by
  constructor
  · intro h
    apply (cut_test o hc i (1-k) (flip_mem o hc i false hx)).1.mpr
    intro j hj
    obtain ⟨n,hn⟩ := sum_spots o hc i hx
    rw [hn,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro a _
    let t := -(-(n:ℤ)+a)
    by_cases et : -t < k
    · rw [(cut_test o hc i k hx).2.mp h t et,map_zero,map_zero]
    exact spot_flip o hc i false t j (show t+j < 0 by omega) hx
  intro h
  apply (cut_test o hc i k hx).2.mpr
  intro j hj
  let y := flipOp d i false x
  have hy : y ∈ graded o d := flip_mem o hc i false hx
  obtain ⟨n,hn⟩ := sum_spots o hc i hy
  have e : flipOp d i true y = x := flip_inv o hc i false hx
  rw [← e,hn,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  let t := -(-(n:ℤ)+a)
  by_cases et : 1-k ≤ -t
  · rw [(cut_test o hc i (1-k) hy).1.mp h t et,map_zero,map_zero]
  exact spot_flip o hc i true t j (show 0 < t+j by omega) hy

lemma cut_cut (hc : IsFiniteTypeCartan C d) (i : Root r) (j k : ℤ) (hx : x ∈ graded o d) :
    cut d i j (cut d i k x) = cut d i (min j k) x := by
  refine tag_induct o hc (P := fun x => cut d i j (cut d i k x) = cut d i (min j k) x)
    (by simp) (fun a b p q => by rw [map_add,map_add,map_add,p,q]) ?_ hx
  intro u f hf h v hw
  rw [cut_tag hc.2.2.1 _ _ hw,cut_tag hc.2.2.1 _ _ hw]
  split <;> simp only [map_zero,cut_tag hc.2.2.1 _ _ hw] <;> split_ifs <;> first | omega | rfl

lemma cut_both (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ) (hx : x ∈ graded o d) :
    cut d i k x = x ↔ cut d i k (expOp d i false false x) = expOp d i false false x := by
  refine ⟨cut_down o hc _ _ _ hx, fun he => ?_⟩
  have e := cut_down o hc i (!false) k (exp_mem o hc i false false hx) he
  rwa [exp_inverse o hc _ _ _ hx] at e


def upZ (i : Root r) := move i.1 (upT i.1 i.2)
def dnZ (i : Root r) := move i.1 (dnT i.1 i.2)

lemma up_tag (d u : Wt r) (i : Root r) (f : Dual r) :
    upZ i (tag d u f) = tag d u (raiseAt i f) := move_tag _ _ _ _ _
lemma dn_tag (d u : Wt r) (i : Root r) (f : Dual r) :
    dnZ i (tag d u f) = tag d u (lowerAt i f) := move_tag _ _ _ _ _

lemma up_mem (hc : IsFiniteTypeCartan C d) (i : Root r)
    (hx : x ∈ graded o d) : upZ i x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => upZ i x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [up_tag]
  exact tag_mem o (raise_mem hc hf i) (fun a ha => h a (tr_smaller d _ _ _ ha))

lemma dn_mem (hc : IsFiniteTypeCartan C d) (i : Root r)
    (hx : x ∈ graded o d) : dnZ i x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => dnZ i x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [dn_tag]
  exact tag_mem o (lower_mem hc hf i) (fun a ha => h a (tr_smaller d _ _ _ ha))

lemma D_pow (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool) (n : ℕ)
    (hx : x ∈ graded o d) :
    D d i l n x = (qFact (qi d i.2) n)⁻¹ • ((if l then dnZ i else upZ i) ^ n) x := by
  refine tag_induct o hc (P := fun x => D d i l n x =
    (qFact (qi d i.2) n)⁻¹ • ((if l then dnZ i else upZ i) ^ n) x)
    (by simp) (fun a b p q => by rw [map_add,map_add,smul_add,p,q]) ?_ hx
  intro u f hf h v hw
  rw [D_tag,divAct_dp,dp,LinearMap.smul_apply,map_smul]
  congr 1
  clear hx
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',Module.End.mul_apply,← ih]
    cases l
    · exact (up_tag _ _ _ _).symm
    · exact (dn_tag _ _ _ _).symm

lemma byWeight_mem (hc : IsFiniteTypeCartan C d) (i : Root r) {p : ℤ → Kq} (hp : ∀ k, p k ∈ Aq)
    (hx : x ∈ graded o d) : byWeight d i p x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => byWeight d i p x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro u f hf h v hw
  rw [byWeight_tag hc.2.2.1 _ _ hw]
  exact mul_mem_graded o hc (hp _) (tag_mem o hf h)

def shiftRoot (C : Matrix (Fin r) (Fin r) ℤ) (i j : Root r) := rootVal (rt C i) j

lemma up_shift (hc : IsFiniteTypeCartan C d) (i j : Root r) (p : ℤ → Kq)
    (hx : x ∈ graded o d) : upZ i (byWeight d j p x) =
      byWeight d j (fun k => p (k - shiftRoot C i j)) (upZ i x) := by
  refine tag_induct o hc (P := fun x => upZ i (byWeight d j p x) =
    byWeight d j (fun k => p (k - shiftRoot C i j)) (upZ i x))
    (by simp) (fun a b p q => by rw [map_add,map_add,map_add,map_add,p,q]) ?_ hx
  intro u f hf h v hw
  rw [byWeight_tag hc.2.2.1 _ _ hw,map_smul,up_tag,byWeight_tag hc.2.2.1 _ _ (raise_weight hf hw i)]
  simp only [rootVal,Pi.add_apply,shiftRoot,add_sub_cancel_right]

lemma comm_z (hc : IsFiniteTypeCartan C d) (i j : Root r)
    (hx : x ∈ graded o d) : upZ i (dnZ j x) =
    dnZ j (upZ i x) + byWeight d i (fun k => if i = j then bracket (qi d i.2) k else 0) x := by
  refine tag_induct o hc (P := fun x => upZ i (dnZ j x) =
    dnZ j (upZ i x) + byWeight d i (fun k => if i = j then bracket (qi d i.2) k else 0) x)
    (by simp) (fun a b p q => by rw [map_add,map_add,map_add,map_add,map_add,p,q];abel) ?_ hx
  intro u f hf h v hw
  rw [dn_tag,up_tag,up_tag,dn_tag,byWeight_tag hc.2.2.1 _ _ hw,
    commute_outer hc hf hw,map_add,map_smul]; rfl

abbrev Test (r : ℕ) := Submodule Kq (Z r)

def extendK (K : Test r) (i : Root r) : Test r :=
  ⨅ n : ℕ, K.comap (upZ i ^ n)

variable {K : Test r}
lemma extend_iff (i : Root r) : x ∈ extendK K i ↔ ∀ n : ℕ, (upZ i ^ n) x ∈ K := by
  simp only [extendK,Submodule.mem_iInf,Submodule.mem_comap]

structure Borel (d : Wt r) (K : Test r) : Prop where
  diag : ∀ i p, (∀ k, p k ∈ Aq) → ∀ {x : Z r}, x ∈ graded o d → x ∈ K → byWeight d i p x ∈ K
  down : ∀ i, ∀ {x : Z r}, x ∈ graded o d → x ∈ K → dnZ i x ∈ K

lemma bracket_mem (hd : ∀ i, 0 < d i) (i : Fin r) (k : ℤ) :
    bracket (qi d i) k ∈ Aq := by
  have h := int_nonzero hd i 0
  have e : qInt (qi d i) 1 = 1 := by
    simp only [Nat.zero_add, qInt, pow_one] at h ⊢
    apply div_self
    intro he
    rw [he, div_zero] at h
    contradiction
  simpa [chooseQ,qFact,e] using chooseQ_mem hd i k 1

lemma extend_sub (i : Root r) : extendK K i ≤ K :=
  fun _ h => (extend_iff i).mp h 0

lemma extend_up (i : Root r) (h : x ∈ extendK K i) : upZ i x ∈ extendK K i := by
  apply (extend_iff i).mpr
  intro n
  simpa only [pow_succ,Module.End.mul_apply] using (extend_iff i).mp h (n+1)

lemma Borel.next (hc : IsFiniteTypeCartan C d) (h : Borel o d K) (i : Root r) :
    Borel o d (extendK K i) := by
  have diag (j : Root r) (p : ℤ → Kq) (hp : ∀ k, p k ∈ Aq)
      {x : Z r} (hx : x ∈ graded o d) (he : x ∈ extendK K i) :
      byWeight d j p x ∈ extendK K i := by
    apply (extend_iff i).mpr
    intro n
    induction n generalizing x p with
    | zero => exact h.diag j p hp hx (extend_sub i he)
    | succ n ih =>
      rw [pow_succ,Module.End.mul_apply,up_shift o hc _ _ _ hx]
      exact ih _ (fun k => hp _) (up_mem o hc i hx) (extend_up i he)
  refine ⟨diag,?_⟩
  intro j x hx he
  apply (extend_iff i).mpr
  intro n
  induction n generalizing x with
  | zero => exact h.down j hx (extend_sub i he)
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,comm_z o hc i j hx,map_add]
    apply K.add_mem (ih (up_mem o hc i hx) (extend_up i he))
    apply (extend_iff i).mp (diag i _ _ hx he) n
    intro k; split
    · exact bracket_mem hc.2.2.1 _ _
    exact zero_mem _


def checkZ (u : Wt r) : Z r →ₗ[Kq] Kq where
  toFun x := x u 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma check_tag (d u w : Wt r) (g : Dual r) :
    checkZ w (tag d u g) = if w = u then center d u g else 0 := by
  change tag d u g w 1 1 = _
  rw [tag_eq]; split <;> rfl

def topK (r : ℕ) : Test r := ⨅ u : Wt r, LinearMap.ker (checkZ u)

lemma top_iff : x ∈ topK r ↔ ∀ w, checkZ w x = 0 := by
  simp only [topK,Submodule.mem_iInf,LinearMap.mem_ker]

lemma check_diag (hc : IsFiniteTypeCartan C d) (w : Wt r) (i : Root r) (p : ℤ → Kq)
    (hx : x ∈ graded o d) : checkZ w (byWeight d i p x) = p (w i.2) * checkZ w x := by
  refine tag_induct o hc (P := fun x => checkZ w (byWeight d i p x) = p (w i.2) * checkZ w x)
    (by simp) (fun a b s t => by rw [map_add,map_add,map_add,s,t,mul_add]) ?_ hx
  intro u f hf h v hw
  rw [byWeight_tag hc.2.2.1 _ _ hw,map_smul,smul_eq_mul,check_tag]
  split
  · subst w
    by_cases e : center d u f = 0
    · rw [e,mul_zero,mul_zero]
    rw [rootVal,center_weight hc.2.2.1 hw e]
  rw [mul_zero,mul_zero]

lemma check_dn (hc : IsFiniteTypeCartan C d) (w : Wt r) (i : Root r)
    (hx : x ∈ graded o d) : checkZ w (dnZ i x) = 0 := by
  refine tag_induct o hc (P := fun x => checkZ w (dnZ i x) = 0)
    (by simp) (fun a b s t => by rw [map_add,map_add,s,t,add_zero]) ?_ hx
  intro u f hf h v hw
  rw [dn_tag,check_tag,center_lower hc o hf h,ite_self]

lemma top_borel (hc : IsFiniteTypeCartan C d) : Borel o d (topK r) where
  diag := by
    intro i p hp x hx he
    exact top_iff.mpr fun w => by rw [check_diag o hc _ _ _ hx,top_iff.mp he,mul_zero]
  down := fun i _ hx _ => top_iff.mpr fun w => check_dn o hc _ i hx

def testK : List (Root r) → Test r
  | [] => topK r
  | i::l => extendK (testK l) i

lemma test_borel (hc : IsFiniteTypeCartan C d) (l : List (Root r)) :
    Borel o d (testK l) := by
  induction l with
  | nil => exact top_borel o hc
  | cons i l h => exact Borel.next o hc h i

lemma D_iff (hc : IsFiniteTypeCartan C d) (i : Root r) (hx : x ∈ graded o d) :
    x ∈ extendK K i ↔ ∀ n, D d i false n x ∈ K := by
  rw [extend_iff]
  apply forall_congr'
  intro n
  rw [D_pow o hc _ _ _ hx]
  constructor
  · exact fun h => K.smul_mem _ h
  intro h
  have e := K.smul_mem (qFact (qi d i.2) n) h
  rw [smul_smul,mul_inv_cancel₀ (fact_nonzero hc.2.2.1 _ _),one_smul] at e
  exact e

lemma exp_stable (hc : IsFiniteTypeCartan C d) (h : Borel o d K) (i : Root r) (p : Bool)
    (hx : x ∈ graded o d) (he : x ∈ K) : expOp d i true p x ∈ K := by
  obtain ⟨n,hn⟩ := sum_spots o hc i hx
  rw [hn,map_sum]
  apply K.sum_mem
  intro a _
  let k : ℤ := -(-↑n+a)
  have ek : spot d i k x ∈ K :=
    h.diag i _ (by intro t; split <;> simp) hx he
  have hk := spot_mem o hc i k hx
  have hp : ∀ b : ℕ, (dnZ i ^ b) (spot d i k x) ∈ graded o d ∧ (dnZ i ^ b) (spot d i k x) ∈ K := by
    intro b
    induction b with
    | zero => exact ⟨hk,ek⟩
    | succ b ih =>
      rw [pow_succ',Module.End.mul_apply]
      exact ⟨dn_mem o hc _ ih.1,h.down i ih.1 ih.2⟩
  obtain ⟨m,hm⟩ := sum_spots o hc i (exp_mem o hc i true p hk)
  rw [hm]
  apply K.sum_mem
  intro b _
  let j : ℤ := -(-↑m+b)
  by_cases e : ∃ c, moved true k c = j
  · obtain ⟨c,ec⟩ := e
    change spot d i j _ ∈ K
    rw [← ec,spot_exp_term o hc i true p k c hx,D_pow o hc i true c hk]
    exact K.smul_mem _ (K.smul_mem _ (hp c).2)
  push Not at e
  rw [spot_exp o hc i true p k j hx]
  simp only [if_neg (e _),total_zero',zero_mem]

lemma kernel_exp (hc : IsFiniteTypeCartan C d) (h : Borel o d K) (i : Root r)
    (hx : x ∈ graded o d) (he : ∀ k, expOp d i false false (spot d i k x) ∈ K) :
    x ∈ extendK K i := by
  apply (D_iff o hc i hx).mpr
  intro n
  obtain ⟨m,hm⟩ := sum_spots o hc i hx
  rw [hm,map_sum]
  apply K.sum_mem
  intro a _
  let k := -(-(m:ℤ)+a)
  have hp : spot d i (moved false k n) (expOp d i false false (spot d i k x)) ∈ K :=
    h.diag i _ (by intro z;split <;> simp) (exp_mem o hc i false false (spot_mem o hc i k hx)) (he k)
  rw [spot_exp_term o hc i false false k n hx] at hp
  have ep := K.smul_mem (amp (qi d i.2) i.1 false false k n)⁻¹ hp
  rwa [smul_smul,inv_mul_cancel₀ (amp_ne _ _ _ _ _ _ _),one_smul] at ep

lemma flip_test (hc : IsFiniteTypeCartan C d) (h : Borel o d K) (i : Root r)
    (hx : x ∈ graded o d) : flipOp d i false x ∈ K ↔ expOp d i false false x ∈ K := by
  have hm := exp_mem o hc i false false hx
  refine ⟨fun he => ?_,exp_stable o hc h i false hm⟩
  have ht := exp_stable o hc h i (!false) (exp_mem o hc i true false hm) he
  rw [exp_inverse o hc i true false hm] at ht
  exact ht


end IntegralCoordinates.Spectrum
namespace IntegralCoordinates.Spectrum
open Strings Gauss
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}
variable {v w : Weight r} {u t : Wt r} (o : OrderingKey C) {x : Z r}

def leftZ (d u : Wt r) (f : Dual r) : Module.End Kq (Z r) where
  toFun x w := prod (piece d u f) (x (w-u))
  map_add' x y := by funext w; exact prod_add _ _ _
  map_smul' a x := by funext w; exact prod_scalar _ _ _

lemma leftZ_tag (hd : ∀ i, 0 < d i) (hf : f ∈ OA C d) (hg : g ∈ OA C d)
    (h : At o d u f) (k : At o d t g) :
    leftZ d u f (tag d t g) = tag d (u+t) (f*g) := by
  funext w
  change prod _ (tag d t g (w-u)) = _
  rw [tag_eq,tag_eq,lead_prod o hd (oa_reg hf) (oa_reg hg) h k]
  by_cases e : w = u+t
  · subst w; rw [if_pos rfl,add_sub_cancel_left,if_pos rfl]
  rw [if_neg e,if_neg (show w-u ≠ t by intro e';apply e;rw [← e',add_sub_cancel]),prod_zero]

lemma leftZ_mem (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : At o d u f)
    (hx : x ∈ graded o d) : leftZ d u f x ∈ graded o d := by
  refine tag_induct o hc (P := fun x => leftZ d u f x ∈ graded o d) (by simp)
    (fun a b p q => by rw [map_add];exact add_mem p q) ?_ hx
  intro t g hg k w hw
  rw [leftZ_tag o hc.2.2.1 hf hg h k]
  exact tag_mem o (mul_mem hf hg) (at_mul o hc.2.2.1 (oa_reg hf) (oa_reg hg) h k)

lemma left_shift (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : At o d u f)
    (hv : outerWt d v f) (i : Root r) (p : ℤ → Kq) (hx : x ∈ graded o d) :
    byWeight d i p (leftZ d u f x) =
      leftZ d u f (byWeight d i (fun k => p (rootVal v i+k)) x) := by
  refine tag_induct o hc (P := fun x => byWeight d i p (leftZ d u f x) =
    leftZ d u f (byWeight d i (fun k => p (rootVal v i+k)) x)) (by simp)
    (fun a b p q => by rw [map_add,map_add,map_add,map_add,p,q]) ?_ hx
  intro t g hg k w hw
  rw [byWeight_tag hc.2.2.1 _ _ hw,map_smul,leftZ_tag o hc.2.2.1 hf hg h k,
    byWeight_tag hc.2.2.1 _ _ (outer_mul hv hw)]; rfl

def crossExp (s l : Bool) (v w : ℤ) (a b : ℕ) : ℤ :=
  (if s then -((a:ℤ)*b) else a*b) +
    (if s = l then -w*a else moved l v a * b)

lemma param_pow (d : Wt r) (s : Bool) (i : Fin r) (a b : ℕ) :
    parameter d s i ^ (a*b) = qi d i ^ (if s then -((a:ℤ)*b) else (a:ℤ)*b) := by
  rw [← Nat.cast_mul]
  cases s <;> simp only [parameter,Bool.false_eq_true,if_true,if_false,zpow_neg,zpow_natCast,inv_pow]

lemma cross_mul (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hg : g ∈ OA C d)
    (hv : outerWt d v f) (hw : outerWt d w g) (i : Root r) (l : Bool) (n : ℕ) :
    divAct d i l n (f*g) = ∑ a ∈ Finset.range (n+1),
      qi d i.2 ^ crossExp i.1 l (rootVal v i) (moved l (rootVal w i) (n-a)) a (n-a) •
        (divAct d i l a f * divAct d i l (n-a) g) := by
  have e (a : ℕ) (b : ℕ) :
      tr i.1 (gK i.2 ^ b) (divAct d i l a f) =
        (qi d i.2 ^ moved l (rootVal v i) a) ^ b • divAct d i l a f := by
    rw [← rootVal_move hc]
    exact tor_pow_eq (divAct_weight hc hf hv i l a i.1) i.2 b
  have h (a : ℕ) (b : ℕ) :
      tr i.1 (gKinv i.2 ^ a) (divAct d i l b g) =
        (qi d i.2 ^ (-(moved l (rootVal w i) b))) ^ a • divAct d i l b g := by
    rw [← rootVal_move hc]
    exact tor_inv_pow_eq (oa_laws (divAct_mem hc hg i l b)) (divAct_weight hc hg hw i l b i.1) i.2 a
  by_cases hs : i.1 = l
  · have eq (n : ℕ) : divAct d i l n = tr i.1 (divT d (gF i.2) i.2 n) := by
      cases l <;> simp [divAct,stepT,upT,dnT,hs]
    rw [eq,divT_F_mul hc _ _ _ hg,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    rw [← eq,← eq,h,mul_smul_comm,smul_smul,Nat.mul_comm (n-a),param_pow,crossExp,
      if_pos hs,zpow_add₀ (qi_ne d i.2),zpow_mul,zpow_natCast]
  have eq (n : ℕ) : divAct d i l n = tr i.1 (divT d (gE i.2) i.2 n) := by
    cases l
    · have hs' : i.1 = true := by simpa using hs
      simp [divAct,stepT,upT,hs']
    · have hs' : i.1 = false := by simpa using hs
      simp [divAct,stepT,dnT,hs']
  rw [eq,divT_E_mul hc _ _ hf,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [← eq,← eq,e,smul_mul_assoc,smul_smul,param_pow,crossExp,if_neg hs,zpow_add₀ (qi_ne d i.2),
    zpow_mul,zpow_natCast]

def crossScale (d : Wt r) (i : Root r) (l : Bool) (z : ℤ) (a b : ℕ) (w : ℤ) : Kq :=
  qi d i.2 ^ crossExp i.1 l z w a b

lemma cross_Z (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : At o d u f)
    (hv : outerWt d v f) (i : Root r) (l : Bool) (n : ℕ) (hx : x ∈ graded o d) :
    D d i l n (leftZ d u f x) =
      ∑ a ∈ Finset.range (n+1), leftZ d u (divAct d i l a f)
        (byWeight d i (crossScale d i l (rootVal v i) a (n-a)) (D d i l (n-a) x)) := by
  refine tag_induct o hc (P := fun x => D d i l n (leftZ d u f x) =
    ∑ a ∈ Finset.range (n+1), leftZ d u (divAct d i l a f)
      (byWeight d i (crossScale d i l (rootVal v i) a (n-a)) (D d i l (n-a) x))) (by simp)
    (fun a b p q => by simp only [map_add,Finset.sum_add_distrib,p,q]) ?_ hx
  intro t g hg k w hw
  rw [leftZ_tag o hc.2.2.1 hf hg h k,D_tag,cross_mul hc hf hg hv hw,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [D_tag,byWeight_tag hc.2.2.1 _ _ (divAct_weight hc hg hw _ _ _),rootVal_move hc,map_smul,
    map_smul,leftZ_tag o hc.2.2.1 (divAct_mem hc hf _ _ _) (divAct_mem hc hg _ _ _)
      (divAct_at o h _ _ _) (divAct_at o k _ _ _)]
  rfl

lemma amp_mult (t : Kq) (ht : t ≠ 0) (s : Bool) (v w : ℤ) (a b : ℕ) :
    amp t s false false (v+w) (a+b) * t ^ crossExp s false v (moved false w b) a b =
      amp t s false false v a * (t ^ (-(moved false w b)*(a:ℤ)) * amp t s false false w b) := by
  simp only [amp,factor,if_true,if_false,Bool.false_eq_true,one_mul,add_zero,← zpow_add₀ ht]
  congr 1
  cases s <;> simp only [shift_up,crossExp,tri_add,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,Nat.cast_add] <;> simp [moved,shift] <;> ring

def twist (d : Wt r) (i : Root r) (a : ℕ) (k : ℤ) := qi d i.2 ^ (-k*(a:ℤ))

lemma exp_mul_tag (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hg : g ∈ OA C d)
    (hv : outerWt d v f) (hw : outerWt d w g) (i : Root r) :
    total (term d i false false (rootVal (v+w) i) (f*g)) =
      total fun a => total fun b =>
        amp (qi d i.2) i.1 false false (rootVal v i) a •
        (divAct d i false a f *
          (twist d i a (moved false (rootVal w i) b) • term d i false false (rootVal w i) g b)) := by
  obtain ⟨M,hM⟩ := divAct_ends hc hf hv i false
  obtain ⟨N,hN⟩ := divAct_ends hc hg hw i false
  obtain ⟨L,hL⟩ := term_ends hc (mul_mem hf hg) (outer_mul hv hw) i false false
  dsimp only at hM hN
  rw [trunc _ (M+N+L) (fun a ha => hL a (by omega)),
    total_tri _ (M+N+L) (by
      intro a b h
      by_cases h' : M ≤ a
      · rw [hM a h',zero_mul,smul_zero]
      rw [term,hN b (by omega),smul_zero,smul_zero,mul_zero,smul_zero])]
  apply Finset.sum_congr rfl
  intro n _
  rw [term,cross_mul hc hf hg hv hw,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [term,twist,mul_smul_comm,mul_smul_comm,smul_smul,smul_smul,smul_smul]
  have h := amp_mult (qi d i.2) (qi_ne _ _) i.1 (rootVal v i) (rootVal w i) a (n-a)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))] at h
  rw [show rootVal (v+w) i = rootVal v i + rootVal w i from rfl,h,mul_assoc]

lemma leftZ_zero (d u : Wt r) (x : Z r) : leftZ d u 0 x = 0 := by
  funext v a b
  simp [leftZ,prod,piece_zero]

lemma exp_left (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (h : At o d u f)
    (hv : outerWt d v f) (i : Root r) (hx : x ∈ graded o d) :
    expOp d i false false (leftZ d u f x) =
      total fun a => amp (qi d i.2) i.1 false false (rootVal v i) a •
        leftZ d u (divAct d i false a f) (byWeight d i (twist d i a) (expOp d i false false x)) := by
  obtain ⟨M,hM⟩ := divAct_ends hc hf hv i false
  dsimp only at hM
  rw [trunc _ M (fun a ha => by rw [hM a ha,leftZ_zero,smul_zero])]
  refine tag_induct o hc (P := fun x => expOp d i false false (leftZ d u f x) =
      ∑ a ∈ Finset.range M, amp (qi d i.2) i.1 false false (rootVal v i) a •
        leftZ d u (divAct d i false a f) (byWeight d i (twist d i a) (expOp d i false false x)))
    (by simp) (fun a b p q => by simp only [map_add,smul_add,Finset.sum_add_distrib,p,q]) ?_ hx
  intro t g hg k w hw
  rw [leftZ_tag o hc.2.2.1 hf hg h k,exp_tag hc (mul_mem hf hg) (outer_mul hv hw),
    exp_mul_tag hc hf hg hv hw,exp_tag hc hg hw,
    trunc _ M (fun a ha => by simp only [hM a ha,zero_mul,smul_zero,total_zero']),map_sum]
  apply Finset.sum_congr rfl
  intro a _
  obtain ⟨N,hN⟩ := term_ends hc hg hw i false false
  rw [trunc _ N (fun b hb => by rw [hN b hb,smul_zero,mul_zero,smul_zero]),trunc _ N hN,
    map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [term,map_smul,map_smul,map_smul,
    byWeight_tag hc.2.2.1 _ _ (divAct_weight hc hg hw i false b),rootVal_move hc,
    mul_smul_comm,mul_smul_comm,map_smul,map_smul,map_smul,map_smul,
    leftZ_tag o hc.2.2.1 (divAct_mem hc hf _ _ _) (divAct_mem hc hg _ _ _)
      (divAct_at o h _ _ _) (divAct_at o k _ _ _)]
  simp only [smul_smul];congr 1;ring


def orbit (d : Wt r) (f : Dual r) := Submodule.span Aq {g | ∃ a, Desc d f a g}

lemma orbit_dn (hg : g ∈ orbit d f) (j : Root r) (n : ℕ) :
    lowerDiv d j n g ∈ orbit d f := by
  unfold orbit at hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨a,ha⟩ := h; exact Submodule.subset_span ⟨_,ha.more _ _⟩
  | zero => rw [map_zero];exact zero_mem _
  | add x y _ _ p q' => rw [map_add];exact add_mem p q'
  | smul a x _ p =>
    change lowerDiv d j n ((a:Kq) • x) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ a p

lemma orbit_up (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hw : outerWt d v f)
    (hz : ∀ i, raiseAt i f = 0) {n : ℕ} (hg : Desc d f n g) (i : Root r) (a : ℕ) :
    raiseDiv d i a g ∈ orbit d f := by
  induction hg generalizing a with
  | base =>
    rw [raiseDiv_pow]
    cases a with
    | zero =>
      simp only [qFact,Finset.range_zero,Finset.prod_empty,inv_one,pow_zero,Module.End.one_apply,one_smul]
      exact Submodule.subset_span ⟨_,.base⟩
    | succ a => rw [pow_succ,Module.End.mul_apply,hz,map_zero,smul_zero];exact zero_mem _
  | @step n g h j b ih =>
    by_cases e : i.1 = j.1
    case neg =>
      have ht : i.1 = !j.1 := by
        revert e
        generalize i.1 = c
        generalize j.1 = b'
        cases c <;> cases b' <;> decide
      have eq : raiseDiv d i a (lowerDiv d j (b+1) g) = lowerDiv d j (b+1) (raiseDiv d i a g) := by
        rw [raiseDiv,lowerDiv,ht,tr_opp]
      rw [eq]
      exact orbit_dn (ih a) _ _
    obtain ⟨w,hw'⟩ := h.outer hc hf hw
    obtain ⟨R,hR,eE,eF⟩ := sAt hc i.1
    have hx := (hR (w i.1) g).mpr ⟨h.mem hc hf,hw' i.1⟩
    have ra (n : ℕ) : raiseDiv d i n = dp d i.2 (R.E i.2) n := by
      rw [eE];exact divAct_dp d i false n
    have rb (n : ℕ) : lowerDiv d j n = dp d j.2 (R.F j.2) n := by
      rw [eF,e];exact divAct_dp d j true n
    rw [ra,rb]
    by_cases ee : i.2 = j.2
    · rw [← ee, R.straight hc hx]
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem (orbit d f) (⟨_,chooseQ_mem hc.2.2.1 i.2 _ k⟩ : Aq)
      rw [times]
      split
      · rw [← ra,ee,← rb]
        exact orbit_dn (ih _) _ _
      exact zero_mem _
    rw [R.straight_diff hx ee,← ra,← rb]
    exact orbit_dn (ih _) _ _

lemma orbit_div (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (hw : outerWt d v f)
    (hz : ∀ i, raiseAt i f = 0) {n : ℕ} (hg : Desc d f n g) (i : Root r) (l : Bool) (a : ℕ) :
    divAct d i l a g ∈ orbit d f := by
  cases l
  · exact orbit_up hc hf hw hz hg i a
  · exact Submodule.subset_span ⟨_,hg.more i a⟩

section Control
variable {A : Type} [Ring A] [Algebra Aq A] [Module A (graded o d)]
variable {n : ℕ} (G : Fin n → A)

def Handles (a : A) (u : Wt r) (f : Dual r) :=
  ∀ x : graded o d, (a • x : graded o d).val = leftZ d u f x.val

structure Control where
  gen : Algebra.adjoin Aq (Set.range G) = ⊤
  sc : ScalarActs (d := d) o A
  u : Fin n → Wt r
  f : Fin n → Dual r
  v : Fin n → Weight r
  mem : ∀ j, f j ∈ OA C d
  bound : ∀ j, At o d (u j) (f j)
  wt : ∀ j, outerWt d (v j) (f j)
  act : ∀ j, Handles (d := d) o (G j) (u j) (f j)
  closure : ∀ j i l a, ∃ b : A, Handles (d := d) o b (u j) (divAct d i l a (f j))

variable {G}

omit [Algebra Aq A] in
lemma Handles.ofActs {a : A} {f : OA C d} (ha : ActsBy o a u f) :
    Handles (d := d) o a u f.val := by
  intro x
  funext w
  obtain ⟨t,rfl⟩ : ∃ t, u+t=w := ⟨w-u,add_sub_cancel _ _⟩
  rw [ha.2]
  change _ = prod _ (x.val (u+t-u))
  rw [add_sub_cancel_left]

lemma Handles.orbit (sc : ScalarActs (d := d) o A)
    (h : ∀ j g, Desc d f j g → g ≠ 0 → ∃ a : A, Handles (d := d) o a u g)
    (hg : g ∈ orbit d f) : ∃ a : A, Handles (d := d) o a u g := by
  have h0 : Handles (d := d) o (0 : A) u 0 := by
    intro x; rw [zero_smul,leftZ_zero];rfl
  unfold Spectrum.orbit at hg
  induction hg using Submodule.span_induction with
  | mem g p =>
    obtain ⟨j,p⟩ := p
    by_cases e : g = 0
    · subst g; exact ⟨_,h0⟩
    exact h _ _ p e
  | zero => exact ⟨_,h0⟩
  | add f g _ _ hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b,fun x => ?_⟩
    rw [add_smul,AddSubgroup.coe_add,ha,hb]
    funext w y z
    simp [leftZ,prod,piece_add,add_mul,Finset.sum_add_distrib]
  | smul c g _ hg =>
    obtain ⟨a,ha⟩ := hg
    refine ⟨algebraMap Aq A c * a,fun x => ?_⟩
    rw [mul_smul]
    funext w y z
    change (algebraMap Aq A c • (a • x) : graded o d).val w y z =
      leftZ d u ((c:Kq) • g) x.val w y z
    rw [sc,ha]
    simp [leftZ,prod,piece_scalar,Finset.mul_sum,mul_assoc]

variable (B : Control (d := d) o G)

include B in
lemma Control.scalar (b : Aq) (x : graded o d) :
    (algebraMap Aq A b • x : graded o d).val = (b:Kq) • x.val := funext (B.sc b x)

lemma Control.extend {P : Z r → Prop} (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : Kq), c ∈ Aq → ∀ x, P x → P (c • x))
    (hg : ∀ j x, x ∈ graded o d → P x → P (leftZ d (B.u j) (B.f j) x))
    (a : A) (x : graded o d) (hx : P x.val) : P (a • x : graded o d).val := by
  have e : a ∈ Algebra.adjoin Aq (Set.range G) := by rw [B.gen]; exact Algebra.mem_top
  induction e using Algebra.adjoin_induction generalizing x with
  | mem a h =>
    obtain ⟨j,rfl⟩ := h
    rw [B.act j];exact hg _ _ x.property hx
  | algebraMap b =>
    rw [Control.scalar o B];exact hs _ b.property _ hx
  | add a b _ _ p q =>
    rw [add_smul]
    exact ha _ _ (p x hx) (q x hx)
  | mul a b _ _ p q =>
    rw [mul_smul]
    exact p _ (q x hx)


def Invar (A : Type) [Ring A] [Module A (graded o d)] (P : Z r → Prop) :=
  ∀ (a : A) (x : graded o d), P x.val → P (a • x : graded o d).val

structure Good (A : Type) [Ring A] [Module A (graded o d)] (P : Z r → Prop) : Prop where
  zero : P 0
  add : ∀ x y, P x → P y → P (x+y)
  scalar : ∀ c : Kq, c ∈ Aq → ∀ x, P x → P (c • x)
  diag : ∀ i p, (∀ k, p k ∈ Aq) → ∀ {x : Z r}, x ∈ graded o d → P x → P (byWeight d i p x)
  inv : Invar (d := d) o A P

variable {P : Z r → Prop}

omit [Algebra Aq A] in
lemma Good.sum (h : Good (d := d) o A P) {ι : Type} (s : Finset ι) (f : ι → Z r)
    (hf : ∀ i ∈ s, P (f i)) : P (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ h.add h.zero hf

lemma Control.div (hc : IsFiniteTypeCartan C d) (h : Good (d := d) o A P)
    (j : Fin n) (i : Root r) (l : Bool) (hx : x ∈ graded o d)
    (he : ∀ a, P (D d i l a x)) (a : ℕ) : P (D d i l a (leftZ d (B.u j) (B.f j) x)) := by
  rw [cross_Z o hc (B.mem j) (B.bound j) (B.wt j) i l a hx]
  apply Good.sum o h
  intro b _
  obtain ⟨c,hc'⟩ := B.closure j i l b
  have hm := D_mem o hc i l (a-b) hx
  have hd (k : ℤ) : crossScale d i l (rootVal (B.v j) i) b (a-b) k ∈ Aq := qi_mem _ _ _
  rw [← hc' ⟨_,byWeight_mem o hc i hd hm⟩]
  exact h.inv c _ (h.diag i _ hd hm (he _))

lemma Control.exp (hc : IsFiniteTypeCartan C d) (h : Good (d := d) o A P)
    (j : Fin n) (i : Root r) (hx : x ∈ graded o d)
    (he : P (expOp d i false false x)) : P (expOp d i false false (leftZ d (B.u j) (B.f j) x)) := by
  obtain ⟨m,hm⟩ := divAct_ends hc (B.mem j) (B.wt j) i false
  dsimp only at hm
  rw [exp_left o hc (B.mem j) (B.bound j) (B.wt j) i hx,
    trunc _ m (fun a ha => by rw [hm a ha,leftZ_zero,smul_zero])]
  apply Good.sum o h
  intro a _
  apply h.scalar _ (amp_mem _ _ _ _ _ _ _)
  obtain ⟨c,hc'⟩ := B.closure j i false a
  have ht := exp_mem o hc i false false hx
  have hd (k : ℤ) : twist d i a k ∈ Aq := qi_mem _ _ _
  rw [← hc' ⟨_,byWeight_mem o hc i hd ht⟩]
  exact h.inv c _ (h.diag i _ hd ht he)

include B in
lemma Control.div_inv (hc : IsFiniteTypeCartan C d) (h : Good (d := d) o A P)
    (i : Root r) (l : Bool) :
    Invar (d := d) o A (fun x => ∀ n, P (D d i l n x)) := by
  refine Control.extend o B (P := fun x => ∀ n, P (D d i l n x)) ?_ ?_ ?_
  · intro x y hx hy n
    rw [map_add];exact h.add _ _ (hx n) (hy n)
  · intro c hc x hx n
    rw [map_smul];exact h.scalar _ hc _ (hx n)
  · intro j x hx he
    exact Control.div o B hc h j i l hx he

include B in
lemma Control.exp_inv (hc : IsFiniteTypeCartan C d) (h : Good (d := d) o A P)
    (i : Root r) : Invar (d := d) o A (fun x => P (expOp d i false false x)) := by
  refine Control.extend o B (P := fun x => P (expOp d i false false x)) ?_ ?_ ?_
  · intro x y hx hy
    rw [map_add];exact h.add _ _ hx hy
  · intro c hc x hx
    rw [map_smul];exact h.scalar _ hc _ hx
  · intro j x hx he
    exact Control.exp o B hc h j i hx he


def holds (N : Submodule A (graded o d)) (z : Z r) := ∃ x ∈ N, (x : graded o d).val = z

omit [Algebra Aq A] in
lemma holds_iff {N : Submodule A (graded o d)} {x : graded o d} :
    holds o N x.val ↔ x ∈ N := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,e⟩
  rwa [← show y = x from Subtype.ext e]

variable (N : Submodule A (graded o d))

omit [Algebra Aq A] in
lemma holds_zero : holds o N 0 := ⟨0,N.zero_mem,rfl⟩
omit [Algebra Aq A] in
lemma holds_add (x y : Z r) (hx : holds o N x) (hy : holds o N y) : holds o N (x+y) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨a+b,N.add_mem ha hb,rfl⟩

include B in
lemma holds_scalar (c : Kq) (hc : c ∈ Aq) (x : Z r) (hx : holds o N x) :
    holds o N (c • x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨_,N.smul_mem (algebraMap Aq A ⟨c,hc⟩) ha, Control.scalar o B ⟨c,hc⟩ a⟩

def Atom (x : graded o d) : Prop :=
  ∃ u f, f ∈ OA C d ∧ At o d u f ∧ (∃ v, outerWt d v f) ∧ x.val = tag d u f

omit [Algebra Aq A] in
lemma span_property {s : Set (graded o d)} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hi : Invar (d := d) o A P)
    (hs : ∀ x ∈ s, P (x : graded o d).val) (x : graded o d)
    (hx : x ∈ Submodule.span A s) : P x.val := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hs x h
  | zero => exact h0
  | add a b _ _ p q => exact ha _ _ p q
  | smul c a _ p => exact hi c a p

include B in
lemma good_span (hc : IsFiniteTypeCartan C d) {s : Set (graded o d)}
    (hs : ∀ x ∈ s, Atom o x) :
    Good (d := d) o A (holds o (Submodule.span A s)) := by
  let L := Submodule.span A s
  have hi : Invar (d := d) o A (holds o L) :=
    fun a x h => (holds_iff o).mpr (L.smul_mem a ((holds_iff o).mp h))
  refine ⟨holds_zero o L,holds_add o L,holds_scalar o B L,?_,hi⟩
  let Q := fun x : Z r => ∀ i p, (∀ k, p k ∈ Aq) → holds o L (byWeight d i p x)
  have h0 : Q 0 := fun i p _ => by rw [map_zero]; exact holds_zero o L
  have ha : ∀ x y, Q x → Q y → Q (x+y) := by
    intro x y hx hy i p hp
    rw [map_add]; exact holds_add o L _ _ (hx i p hp) (hy i p hp)
  have hq : Invar (d := d) o A Q := by
    refine Control.extend o B (P := Q) ha ?_ ?_
    · intro c hc x hx i p hp
      rw [map_smul]; exact holds_scalar o B L c hc _ (hx i p hp)
    intro j x hx he i p hp
    rw [left_shift o hc (B.mem j) (B.bound j) (B.wt j) i p hx]
    have hv := he i (fun k => p (rootVal (B.v j) i+k)) (fun k => hp _)
    obtain ⟨y,hy,e⟩ := hv
    rw [← e,← B.act j]
    exact (holds_iff o).mpr (L.smul_mem _ hy)
  have ht (x : graded o d) (hx : x ∈ s) : Q x.val := by
    obtain ⟨u,f,hf,h,⟨v,hv⟩,e⟩ := hs x hx
    intro i p hp
    rw [e,byWeight_tag hc.2.2.1 _ _ hv,← e]
    exact holds_scalar o B L _ (hp _) _ ((holds_iff o).mpr (Submodule.subset_span hx))
  rintro i p hp x hx ⟨y,hy,rfl⟩
  exact span_property o (P := Q) h0 ha hq ht y hy i p hp

omit [Algebra Aq A] in
lemma enough_atoms (hc : IsFiniteTypeCartan C d) (x : graded o d) :
    x ∈ Submodule.span A {y : graded o d | Atom o y} := by
  let L := Submodule.span A {y : graded o d | Atom o y}
  apply (holds_iff o).mp
  refine tag_induct o hc (holds_zero o L) (holds_add o L) ?_ x.property
  intro u f hf h v hw
  let y : graded o d := ⟨_,tag_mem o hf h⟩
  exact ⟨y,Submodule.subset_span (show Atom o y from ⟨u,f,hf,h,⟨_,hw⟩,rfl⟩),rfl⟩

omit [Algebra Aq A] in
lemma finite_atoms (hc : IsFiniteTypeCartan C d) (t : Finset (graded o d)) :
    ∃ s : Set (graded o d), s.Finite ∧ (∀ x ∈ s, Atom o x) ∧
      (↑t : Set (graded o d)) ⊆ Submodule.span A s := by
  classical
  have h (x : graded o d) := Submodule.mem_span_finite_of_mem_span (enough_atoms o (A := A) hc x)
  choose f hf hx using h
  refine ⟨⋃ x ∈ t, (f x : Set (graded o d)), (Finset.finite_toSet t).biUnion
    (fun x _ => Finset.finite_toSet _), ?_, ?_⟩
  · intro x h'
    obtain ⟨y,_,hy⟩ := Set.mem_iUnion₂.mp h'
    exact hf y hy
  intro x hxt
  exact Submodule.span_mono (show (f x : Set (graded o d)) ⊆ _ from
    fun _ h => Set.mem_iUnion₂.mpr ⟨x,hxt,h⟩) (hx x)

lemma D_ends (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool)
    (hx : x ∈ graded o d) : Ends fun n => D d i l n x := by
  refine tag_induct o hc (P := fun x => Ends fun n => D d i l n x) ⟨0,fun _ _ => map_zero _⟩ ?_ ?_ hx
  · rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n,fun a ha => ?_⟩
    dsimp only at hm hn ⊢
    rw [map_add,hm a (by omega),hn a (by omega),add_zero]
  intro u f hf h v hw
  exact (divAct_ends hc hf hw i l).map fun n hn => by rw [D_tag,hn,map_zero]

lemma exp_D (hc : IsFiniteTypeCartan C d) (i : Root r) (l p : Bool)
    (hx : x ∈ graded o d) :
    expOp d i l p x = total fun n =>
      byWeight d i (fun k => amp (qi d i.2) i.1 l p (moved (!l) k n) n) (D d i l n x) := by
  rw [expOp,LinearMap.comp_apply]
  apply congrArg total
  funext n
  rw [LinearMap.pi_apply,LinearMap.comp_apply]
  refine tag_induct o hc (P := fun x => D d i l n (byWeight d i
    (fun k => amp (qi d i.2) i.1 l p k n) x) = byWeight d i
    (fun k => amp (qi d i.2) i.1 l p (moved (!l) k n) n) (D d i l n x))
    (by simp) (fun a b p q => by rw [map_add,map_add,map_add,map_add,p,q]) ?_ hx
  intro u f hf h v hw
  rw [byWeight_tag hc.2.2.1 _ _ hw,map_smul,D_tag,
    byWeight_tag hc.2.2.1 _ _ (divAct_weight hc hf hw i l n),rootVal_move hc]
  rw [show moved (!l) (moved l (rootVal v i) n) n = rootVal v i by cases l <;> simp [moved]]

omit [Algebra Aq A] in
lemma Good.exp_of_D (hc : IsFiniteTypeCartan C d) (h : Good (d := d) o A P) (i : Root r)
    (l p : Bool) (hx : x ∈ graded o d) (he : ∀ a, P (D d i l a x)) : P (expOp d i l p x) := by
  obtain ⟨N,hN⟩ := D_ends o hc i l hx
  dsimp only at hN
  rw [exp_D o hc i l p hx,trunc _ N (fun n hn => by rw [hN n hn,map_zero])]
  apply Good.sum o h
  exact fun n _ => h.diag i _ (fun _ => amp_mem _ _ _ _ _ _ _) (D_mem o hc _ _ _ hx) (he n)

include B in
lemma enlarge (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool) (hN : N.FG) :
    ∃ L : Submodule A (graded o d), L.FG ∧ Good (d := d) o A (holds o L) ∧ N ≤ L ∧
      ∀ x ∈ N, holds o L (expOp d i l true x.val) := by
  classical
  obtain ⟨t,rfl⟩ := hN
  let act (x : graded o d) (n : ℕ) : graded o d := ⟨_,D_mem o hc i l n x.property⟩
  choose m hm using fun x : graded o d => D_ends o hc i l x.property
  let s := t ∪ t.biUnion (fun x => (Finset.range (m x)).image (act x))
  obtain ⟨U,hU,ha,hs⟩ := finite_atoms o (A := A) hc s
  let L := Submodule.span A U
  have hg : Good (d := d) o A (holds o L) := good_span o B hc ha
  refine ⟨L,Submodule.fg_span hU,hg,Submodule.span_le.mpr (fun _ h => hs (Finset.mem_union_left _ h)),?_⟩
  intro x hx
  apply Good.exp_of_D o hc hg i l true x.property
  refine span_property o (P := fun x => ∀ n, holds o L (D d i l n x))
    (fun n => by rw [map_zero];exact holds_zero o _) ?_ (Control.div_inv o B hc hg i l) ?_ x hx
  · intro a b pa pb n;rw [map_add];exact holds_add o _ _ _ (pa n) (pb n)
  intro y hy n
  by_cases e : n < m y
  · exact (holds_iff o (x := act y n)).mpr (hs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y,hy,Finset.mem_image_of_mem (act y) (Finset.mem_range.mpr e)⟩)))
  dsimp only at hm
  rw [hm y n (by omega)]
  exact holds_zero o _


variable (hc : IsFiniteTypeCartan C d)
variable (h0 : Invar (d := d) o A (fun x => x ∈ topK r))

include B hc h0 in
lemma test_good (l : List (Root r)) :
    Good (d := d) o A (fun x => x ∈ testK l) := by
  induction l with
  | nil =>
    exact ⟨zero_mem _,fun _ _ => add_mem,fun c _ _ h => (topK r).smul_mem c h,
      (top_borel o hc).diag,h0⟩
  | cons i l h =>
    refine ⟨zero_mem _,fun _ _ => add_mem,fun c _ _ e => (testK (i::l)).smul_mem c e,
      (test_borel o hc (i::l)).diag,?_⟩
    intro a x hx
    exact (D_iff o hc i (a • x : graded o d).property).mpr
      (Control.div_inv o B hc h i false a x ((D_iff o hc i x.property).mp hx))

def subTest (K : Test r) (h : Invar (d := d) o A (fun x => x ∈ K)) :
    Submodule A (graded o d) where
  carrier := {x | x.val ∈ K}
  zero_mem' := K.zero_mem
  add_mem' := fun h k => K.add_mem h k
  smul_mem' := h

def restricted (hc : IsFiniteTypeCartan C d) (B : Control (d := d) o G)
    (h0 : Invar (d := d) o A (fun x => x ∈ topK r)) (l : List (Root r)) :=
  subTest o (testK l) (test_good o B hc h0 l).inv

def lo (hc : IsFiniteTypeCartan C d) (i : Root r) (k : ℤ) : graded o d →+ graded o d where
  toFun x := ⟨_,cut_mem o hc i k x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

def shifts (hc : IsFiniteTypeCartan C d) (i : Root r) (a : A) (j : ℤ) :=
  ∀ k x, lo o hc i k (a • x) = a • lo o hc i (k-j) x

include B in
lemma shifts_gen (hc : IsFiniteTypeCartan C d) (i : Root r) (j : Fin n) :
    shifts o hc i (G j) (-rootVal (B.v j) i) := by
  intro k x
  apply Subtype.ext
  change cut d i k (G j • x : graded o d).val = (G j • lo o hc i _ x : graded o d).val
  rw [B.act,B.act,cut,left_shift o hc (B.mem j) (B.bound j) (B.wt j) _ _ x.property]
  change leftZ _ _ _ _ = leftZ _ _ _ (cut d i _ x.val)
  unfold cut
  congr 3
  funext z;split_ifs <;> first | rfl | omega

def gradingR (hc : IsFiniteTypeCartan C d) (B : Control (d := d) o G) (i : Root r) :
    Cuts.Grading A (graded o d) where
  lo := lo o hc i
  cut j k x := Subtype.ext (cut_cut o hc i j k x.property)
  bounded x := by
    obtain ⟨m,hm⟩ := bounded_cut o hc i x.property
    exact ⟨m,Subtype.ext ((hm _).1 le_rfl),Subtype.ext ((hm _).2 le_rfl)⟩
  shift := by
    let Q (a : A) := ∀ P : A → Prop, (∀ a b, P a → P b → P (a+b)) →
      (∀ b e, shifts o hc i b e → P b) → P a
    have all (a : A) : Q a := by
      have e : a ∈ Algebra.adjoin Aq (Set.range G) := by rw [B.gen]; exact Algebra.mem_top
      induction e using Algebra.adjoin_induction with
      | mem a h =>
        obtain ⟨j,rfl⟩ := h
        exact fun P _ hp => hp _ _ (shifts_gen o B hc i j)
      | algebraMap c =>
        intro P _ hp
        apply hp _ 0
        intro k x
        apply Subtype.ext
        change cut d i k (algebraMap Aq A c • x : graded o d).val =
          (algebraMap Aq A c • lo o hc i (k-0) x : graded o d).val
        rw [Control.scalar o B,Control.scalar o B,sub_zero,map_smul];rfl
      | add a b _ _ p q => exact fun P ha hp => ha _ _ (p P ha hp) (q P ha hp)
      | mul a b _ _ p q =>
        intro P ha hp
        refine p (fun c => P (c*b)) (fun x y px py => by rw [add_mul];exact ha _ _ px py) ?_
        intro c j hj
        refine q (fun e => P (c*e)) (fun x y px py => by rw [mul_add];exact ha _ _ px py) ?_
        intro e k hk
        apply hp _ (j+k)
        intro t x
        rw [mul_smul,mul_smul,hj,hk,sub_add_eq_sub_sub]
    exact fun P ha hp a => all a P ha hp


def exEquiv (hc : IsFiniteTypeCartan C d) (i : Root r) : graded o d ≃+ graded o d where
  toFun x := ⟨_, exp_mem o hc i false false x.property⟩
  invFun x := ⟨_, exp_mem o hc i false true x.property⟩
  left_inv x := Subtype.ext (exp_inverse o hc i false false x.property)
  right_inv x := Subtype.ext (exp_inverse o hc i false true x.property)
  map_add' x y := Subtype.ext (map_add (expOp d i false false) x.val y.val)

def flEquiv (hc : IsFiniteTypeCartan C d) (i : Root r) : graded o d ≃+ graded o d where
  toFun x := ⟨_, flip_mem o hc i false x.property⟩
  invFun x := ⟨_, flip_mem o hc i true x.property⟩
  left_inv x := Subtype.ext (flip_inv o hc i false x.property)
  right_inv x := Subtype.ext (flip_inv o hc i true x.property)
  map_add' x y := Subtype.ext (map_add (flipOp d i false) x.val y.val)

def stepR (hc : IsFiniteTypeCartan C d) (B : Control (d := d) o G)
    (h0 : Invar (d := d) o A (fun x => x ∈ topK r)) (l : List (Root r)) (i : Root r) :
    Cuts.Step (restricted o hc B h0 l) (restricted o hc B h0 (i::l)) where
  D := gradingR o hc B i
  S := subTest o ((testK l).comap (expOp d i false false))
    (Control.exp_inv o B hc (test_good o B hc h0 l) i)
  T := exEquiv o hc i
  U := flEquiv o hc i
  graded k x hx := (test_borel o hc l).diag i (fun j => if -j < k then 1 else 0)
    (fun j => by split <;> simp) x.property hx
  common x := ⟨Iff.rfl, flip_test o hc (test_borel o hc l) i x.property⟩
  down k x := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact cut_both o hc i k x.property
  up k x := by
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact cut_flip o hc i k x.property
  kernel x h := by
    apply kernel_exp o hc (test_borel o hc l) i x.property
    intro k
    have hk := h (-k)
    change expOp d i false false (cut d i (-k+1) x.val - cut d i (-k) x.val) ∈ testK l at hk
    rwa [spot_sub o hc i (-k) x.property,neg_neg] at hk
  finite t := by
    obtain ⟨s,hs,ha,ht⟩ := finite_atoms o (A := A) hc t
    let N := Submodule.span A s
    obtain ⟨L,hl,_,el,pl⟩ := enlarge o B N hc i true (Submodule.fg_span hs)
    obtain ⟨M,hm,gm,_,pm⟩ := enlarge o B L hc i false hl
    refine ⟨N,M,hm,ht,?_,?_,?_,?_⟩
    · intro j x hx
      apply (holds_iff o).mp
      exact (good_span o B hc ha).diag i (fun k => if -k < j then 1 else 0)
        (fun k => by split <;> simp) x.property ((holds_iff o).mpr hx)
    · intro j x hx
      apply (holds_iff o).mp
      exact gm.diag i (fun k => if -k < j then 1 else 0)
        (fun k => by split <;> simp) x.property ((holds_iff o).mpr hx)
    · intro x hx
      exact (holds_iff o).mp (pm x (el hx))
    intro x hx
    let y : graded o d := ⟨_,exp_mem o hc i true true x.property⟩
    have hy : y ∈ L := (holds_iff o).mp (pl x hx)
    exact (holds_iff o).mp (pm y hy)

include B hc h0 in
lemma step_chain (l : List (Root r)) : Relation.ReflTransGen
    (fun P Q : Submodule A (graded o d) => Nonempty (Cuts.Step P Q))
    (restricted o hc B h0 []) (restricted o hc B h0 l) := by
  induction l with
  | nil => exact .refl
  | cons i l ih => exact .tail ih ⟨stepR o hc B h0 l i⟩

end Control
end IntegralCoordinates.Spectrum
namespace IntegralCoordinates.Spectrum
open Strings Gauss
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} {f g : Dual r}
variable {v w : Weight r} {u : Wt r} (o : OrderingKey C)

lemma reflect_power (hc : IsFiniteTypeCartan C d) (R : Strings C d (Dual r)) (i : Fin r)
    (P : Dual r → Prop) (Q : Dual r →ₗ[Kq] Z r)
    (hE : ∀ y, P y → P (R.E i y))
    (hQ : ∀ y, Q y = 0 → Q (R.E i y) = 0)
    (hF : ∀ y, Q y = 0 → Q (R.F i y) = 0)
    (hn : ∀ y, P y → ∃ k : ℕ, (R.F i ^ k) y = 0) {y : Dual r} {z : Wt r} (hy : P y)
    (hw : R.H z y) (n a : ℕ) (hle : z i + ↑n ≤ (a:ℤ)) (ha : Q ((R.F i ^ a) y) ≠ 0) :
    Q ((R.E i ^ n) y) ≠ 0 := by
  classical
  induction n generalizing a y z with
  | zero =>
    intro e
    have eq : Q y = 0 := e
    have h : ∀ k, Q ((R.F i ^ k) y) = 0 := by
      intro k; induction k with
      | zero => exact eq
      | succ k ih => rw [pow_succ',Module.End.mul_apply];exact hF _ ih
    exact ha (h a)
  | succ n ih =>
    have hfin : {k : ℕ | Q ((R.F i ^ k) y) ≠ 0}.Finite := by
      obtain ⟨m,hm⟩ := hn y hy
      refine (Finset.finite_toSet (Finset.range m)).subset ?_
      intro k hk
      apply Finset.mem_range.mpr
      exact lt_of_not_ge fun h => hk (by rw [Highest.kill_more hm h,map_zero])
    obtain ⟨b,hb,hmax⟩ := Set.exists_max_image _ id hfin ⟨a,ha⟩
    have hb' : Q ((R.F i ^ (b+1)) y) = 0 := by
      by_contra h'
      exact (Nat.not_succ_le_self b) (hmax _ h')
    have hab : a ≤ b := hmax a ha
    have hstep : Q ((R.F i ^ (b+1)) (R.E i y)) ≠ 0 := by
      intro he
      have e := congrArg Q (R.same_pow hc hw i b)
      rw [hQ _ hb',map_add,he,zero_add,map_smul] at e
      exact (smul_ne_zero (mul_ne_zero (int_nonzero hc.2.2.1 i b)
        (bracket_ne hc.2.2.1 i (j := z i - ↑b) (by omega))) hb) e.symm
    rw [pow_succ,Module.End.mul_apply]
    apply ih (hE y hy) (R.up hw i) (b+1) _ hstep
    rw [Pi.add_apply,show alpha C i i = 2 from hc.1 i]
    omega

def reflWt (C : Matrix (Fin r) (Fin r) ℤ) (i : Root r) : Weight r →+ Weight r where
  toFun w := w - rootVal w i • rt C i
  map_zero' := by simp [rootVal]
  map_add' a b := by simp only [rootVal,Pi.add_apply,add_smul];abel

def mirror (C : Matrix (Fin r) (Fin r) ℤ) : List (Root r) → Weight r →+ Weight r
  | [] => AddMonoidHom.id _
  | i::l => (mirror C l).comp (reflWt C i)

structure Live (d u : Wt r) (v : Weight r) (f : Dual r) : Prop where
  mem : f ∈ OA C d
  top : At o d u f
  wt : outerWt d v f
  ne : tag d u f ≠ 0

def stepF (i : Root r) (l : Bool) := if l then lowerAt i else raiseAt i
def stepZ (i : Root r) (l : Bool) := if l then dnZ i else upZ i

lemma step_tag (d u : Wt r) (i : Root r) (l : Bool) (n : ℕ) (g : Dual r) :
    tag d u ((stepF i l ^ n) g) = (stepZ i l ^ n) (tag d u g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih]
    cases l
    · exact (up_tag _ _ _ _).symm
    · exact (dn_tag _ _ _ _).symm

lemma step_nil (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool)
    (hf : f ∈ OA C d) (hw : outerWt d v f) : ∃ n : ℕ, (stepF i l ^ n) f = 0 := by
  obtain ⟨n,hn⟩ := divAct_ends hc hf hw i l
  specialize hn n le_rfl
  dsimp only at hn
  rw [divAct_dp, dp,LinearMap.smul_apply] at hn
  exact ⟨n,(smul_eq_zero.mp hn).resolve_left (inv_ne_zero (fact_nonzero hc.2.2.1 _ _))⟩


lemma stepAt (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool) (n : ℕ)
    (hf : f ∈ OA C d) (hw : outerWt d v f) :
    (stepF i l ^ n) f ∈ OA C d ∧
    outerWt d (rootMove C v i l n) ((stepF i l ^ n) f) ∧
    weights d ((stepF i l ^ n) f) ⊆ weights d f := by
  induction n with
  | zero => simpa [rootMove] using And.intro hf hw
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    cases l
    · refine ⟨raise_mem hc ih.1 i,?_,(tr_smaller d _ _ _).trans ih.2.2⟩
      simpa only [rootMove,stepF,Bool.false_eq_true,if_true,if_false,succ_nsmul,add_assoc] using raise_weight ih.1 ih.2.1 i
    · refine ⟨lower_mem hc ih.1 i,?_,(tr_smaller d _ _ _).trans ih.2.2⟩
      simpa only [rootMove,stepF,Bool.false_eq_true,if_true,if_false,succ_nsmul,sub_sub] using lower_weight ih.1 ih.2.1 i

lemma step_nonzero (hc : IsFiniteTypeCartan C d) (i : Root r) (l : Bool) (n : ℕ)
    (hf : f ∈ OA C d) (hw : outerWt d v f) (hne : tag d u f ≠ 0)
    (hz : (if l then -rootVal v i else rootVal v i) + ↑n ≤ 0) :
    tag d u ((stepF i l ^ n) f) ≠ 0 := by
  obtain ⟨R,hR,eE,eF⟩ := sAt hc i.1
  let S := if l then R.opposite else R
  let z := if l then -(v i.1) else v i.1
  have hs : S.H z f := by
    cases l
    · exact (hR _ _).mpr ⟨hf,hw i.1⟩
    · change R.H (- -v i.1) f
      rw [neg_neg]; exact (hR _ _).mpr ⟨hf,hw i.1⟩
  have hE : S.E i.2 = stepF i l := by
    cases l
    · change R.E i.2 = _; rw [eE]; rfl
    · change R.F i.2 = _; rw [eF]; rfl
  have hF : S.F i.2 = stepF i (!l) := by
    cases l
    · change R.F i.2 = _; rw [eF]; rfl
    · change R.E i.2 = _; rw [eE]; rfl
  let P (y : Dual r) := y ∈ OA C d ∧ ∃ v, outerWt d v y
  rw [← hE]
  have e (b : Bool) (y : Dual r) (hy : tag d u y = 0) : tag d u (stepF i b y) = 0 := by
    have ht := step_tag d u i b 1 y
    rw [pow_one,hy,map_zero] at ht
    exact ht
  refine reflect_power hc S i.2 P (tag d u) ?_ ?_ ?_ ?_ ⟨hf,v,hw⟩ hs n 0 ?_ hne
  · rintro y ⟨hy,w,hw'⟩
    have t := stepAt hc i l 1 hy hw'
    rw [pow_one] at t
    rw [hE];exact ⟨t.1,_,t.2.1⟩
  · rw [hE];exact e l
  · rw [hF];exact e (!l)
  · rintro y ⟨hy,w,hw'⟩
    rw [hF]; exact step_nil hc i (!l) hy hw'
  · cases l <;> simpa [z,rootVal] using hz

lemma reflected (hc : IsFiniteTypeCartan C d) (h : Live o d u v f) (i : Root r) :
    ∃ l n, Live o d u (reflWt C i v) ((stepF i l ^ (n:ℕ)) f) := by
  let b := decide (0 ≤ rootVal v i)
  let n := (rootVal v i).natAbs
  have eq : reflWt C i v = rootMove C v i b n := by
    change v - rootVal v i • rt C i = _
    by_cases e : 0 ≤ rootVal v i
    · have hn : rootVal v i = (n:ℤ) := by dsimp [n]; omega
      simp only [rootMove,b,decide_eq_true e,if_true,← Nat.cast_smul_eq_nsmul ℤ]
      rw [hn]
    have hn : rootVal v i = -(n:ℤ) := by dsimp [n]; omega
    simp only [rootMove,b,decide_eq_false e,Bool.false_eq_true,if_false,← Nat.cast_smul_eq_nsmul ℤ]
    rw [hn,neg_smul,sub_neg_eq_add]
  obtain ⟨ha,hb,he⟩ := stepAt hc i b n h.mem h.wt
  rw [eq]
  refine ⟨b,n,ha,fun w hw => h.top w (he hw),hb,step_nonzero hc _ _ _ h.mem h.wt h.ne ?_⟩
  unfold b n
  split <;> rename_i he <;> simp only [decide_eq_true_eq] at he <;> omega

lemma reflWt_sq (hc : IsFiniteTypeCartan C d) (i : Root r) (v : Weight r) :
    reflWt C i (reflWt C i v) = v := by
  have eq : rootVal (reflWt C i v) i = -rootVal v i := by
    simp [reflWt,rootVal,rt,alpha,hc.1]; ring
  change reflWt C i v - rootVal (reflWt C i v) i • rt C i = v
  rw [eq,neg_smul,sub_neg_eq_add]
  exact sub_add_cancel _ _

lemma mirror_append (C : Matrix (Fin r) (Fin r) ℤ) (l k : List (Root r)) (v : Weight r) :
    mirror C (l++k) v = mirror C k (mirror C l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact ih (reflWt C i v)

lemma mirror_inv (hc : IsFiniteTypeCartan C d) (l : List (Root r)) (v : Weight r) :
    mirror C l.reverse (mirror C l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons,mirror_append]
    change reflWt C i (mirror C l.reverse (mirror C l (reflWt C i v))) = v
    rw [ih,reflWt_sq hc]

lemma reflect_list (hc : IsFiniteTypeCartan C d) (h : Live o d u v f) (l : List (Root r)) :
    ∃ g, Live o d u (mirror C l v) g ∧ weights d g ⊆ weights d f := by
  induction l generalizing v f with
  | nil => exact ⟨f,h,Set.Subset.rfl⟩
  | cons i l ih =>
    obtain ⟨b,n,t⟩ := reflected o hc h i
    obtain ⟨g,hg,e⟩ := ih t
    exact ⟨g,hg,e.trans (stepAt hc i b n h.mem h.wt).2.2⟩


abbrev FullKey (r : ℕ) := Key r ×ₗ Key r
def rk : Weight r →+ FullKey r where
  toFun v := toLex (o.rank (v false),o.rank (v true))
  map_zero' := by simp
  map_add' v w := by simp; rfl

lemma rk_inj : Function.Injective (rk o) := by
  intro v w e
  funext b
  cases b
  · exact o.injective (congrArg (fun z : FullKey r => (ofLex z).1) e)
  · exact o.injective (congrArg (fun z : FullKey r => (ofLex z).2) e)

lemma rk_root (i : Root r) : 0 < rk o (rt C i) := by
  change toLex ((0:Key r),(0:Key r)) < toLex (_, _)
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases i with ⟨(_|_),i⟩
  · left;exact o.roots i
  · right;exact ⟨(map_zero _).symm,o.roots i⟩

lemma Live.weights (hc : IsFiniteTypeCartan C d) (h : Live o d u v f) (b : Bool) :
    v b ∈ Spectrum.weights d f := by
  apply side_weight hc.2.2.1 _ (h.wt b)
  intro e
  exact h.ne (by rw [e,map_zero])

lemma Live.bound (hc : IsFiniteTypeCartan C d) (h : Live o d u v f) :
    rk o v ≤ rk o (diagWt u) := by
  apply Prod.Lex.toLex_mono
  exact Prod.mk_le_mk.mpr ⟨h.top _ (Live.weights o hc h false),h.top _ (Live.weights o hc h true)⟩

def Reverses (l : List (Root r)) : Prop := ∀ i, rk o (mirror C l (rt C i)) ≤ 0

lemma choose_reverse (hc : IsFiniteTypeCartan C d) (h1 : ∃ f, Live o d 1 (diagWt 1) f) :
    ∃ l, Reverses o l := by
  obtain ⟨f,hf⟩ := h1
  let s := Set.range (fun l => mirror C l (diagWt 1))
  have ht := weights_finite hc.2.2.1 (oa_reg hf.mem)
  have fin : s.Finite := by
    apply (show {w : Weight r | ∀ b, w b ∈ weights d f}.Finite from Set.Finite.pi' fun _ => ht).subset
    rintro _ ⟨l,rfl⟩ b
    obtain ⟨g,hg,h⟩ := reflect_list o hc hf l
    exact h (Live.weights o hc hg b)
  obtain ⟨_,⟨l,rfl⟩,h⟩ := Set.exists_min_image s (rk o) fin (Set.range_nonempty _)
  refine ⟨l,fun i => ?_⟩
  have he : rk o (mirror C l (diagWt 1)) ≤ rk o (mirror C l (reflWt C i (diagWt 1))) :=
    h _ ⟨i::l,rfl⟩
  have e : reflWt C i (diagWt 1) = diagWt 1 - rt C i := by simp [reflWt,diagWt,rootVal]
  rw [e,map_sub,map_sub,le_sub_self_iff] at he
  exact he

lemma Live.up (hc : IsFiniteTypeCartan C d) (h : Live o d u v f) (i : Root r)
    (hne : tag d u (raiseAt i f) ≠ 0) : Live o d u (v+rt C i) (raiseAt i f) :=
  ⟨raise_mem hc h.mem i,fun w hw => h.top w (tr_smaller d _ _ _ hw),raise_weight h.mem h.wt i,hne⟩

lemma at_high (hc : IsFiniteTypeCartan C d) (h : Live o d u (diagWt u) f)
    (he : tag d u f ∈ topK r) : False := by
  have hz (i : Root r) : tag d u (raiseAt i f) = 0 := by
    by_contra h'
    have e := Live.bound o hc (Live.up o hc h i h')
    rw [map_add] at e
    exact (lt_add_of_pos_right _ (rk_root o i)).not_ge e
  have hchain (l : List (Root r)) (g : Dual r) (hg : tag d u g = 0) : tag d u (chain l g) = 0 := by
    induction l generalizing g with
    | nil => exact hg
    | cons j l ih =>
      rw [chain_cons]
      apply ih;rw [← up_tag,hg,map_zero]
  have h0 : unseen (center d u) f := by
    intro l
    cases l with
    | nil => simpa only [check_tag,if_true,chain_nil] using top_iff.mp he u
    | cons i l =>
      have e := congrArg (checkZ u) (hchain l _ (hz i))
      simpa only [check_tag,if_true,chain_nil,map_zero,chain_cons] using e
  have ht := test_words hc o h.mem h.top h.wt h0
  exact h.ne (by funext w;rw [tag_eq,ht,ite_self];rfl)

lemma mirror_kill (hc : IsFiniteTypeCartan C d) (l : List (Root r)) (h : Live o d u v f)
    (he : tag d u f ∈ testK l) (hv : mirror C l v = diagWt u) : False := by
  induction l generalizing v f with
  | nil =>
    change v = diagWt u at hv
    subst v; exact at_high o hc h he
  | cons i l ih =>
    obtain ⟨b,n,g⟩ := reflected o hc h i
    apply ih g _ hv
    rw [step_tag]
    cases b
    · exact (extend_iff i).mp he n
    have hh : ∀ a : ℕ, (dnZ i ^ a) (tag d u f) ∈ graded o d ∧
        (dnZ i ^ a) (tag d u f) ∈ testK l := by
      intro a
      induction a with
      | zero => exact ⟨tag_mem o h.mem h.top,extend_sub i he⟩
      | succ a ha =>
        rw [pow_succ',Module.End.mul_apply]
        exact ⟨dn_mem o hc i ha.1,(test_borel o hc l).down i ha.1 ha.2⟩
    exact (hh n).2


inductive Ray (C : Matrix (Fin r) (Fin r) ℤ) (d u : Wt r) (w : Weight r) (g : Dual r) :
    Weight r → Z r → Prop
  | start : Ray C d u w g w (tag d u g)
  | zero (v : Weight r) : Ray C d u w g v 0
  | add {v : Weight r} {x y : Z r} (hx : Ray C d u w g v x) (hy : Ray C d u w g v y) : Ray C d u w g v (x+y)
  | smul {v : Weight r} {x : Z r} (a : Kq) (hx : Ray C d u w g v x) : Ray C d u w g v (a • x)
  | raise {v : Weight r} {f : Dual r} (hf : f ∈ OA C d) (hv : outerWt d v f)
      (hx : Ray C d u w g v (tag d u f)) (i : Root r) :
      Ray C d u w g (v+rt C i) (tag d u (raiseAt i f))

variable {x : Z r}

lemma Ray.up (hc : IsFiniteTypeCartan C d) (hg : g ∈ OA C d) (hw : outerWt d w g)
    (h : Ray C d u w g v x) (i : Root r) : Ray C d u w g (v+rt C i) (upZ i x) := by
  induction h with
  | start => rw [up_tag]; exact .raise hg hw .start _
  | zero => rw [map_zero]; exact .zero _
  | add _ _ a b => rw [map_add];exact .add a b
  | smul c _ a => rw [map_smul];exact .smul c a
  | raise hf hv h j =>
    rw [up_tag]
    exact .raise (raise_mem hc hf j) (raise_weight hf hv j) (.raise hf hv h j) i

lemma Ray.dn (hc : IsFiniteTypeCartan C d) (hg : g ∈ OA C d) (hw : outerWt d w g)
    (hz : ∀ j, dnZ j (tag d u g) = 0)
    (h : Ray C d u w g v x) (i : Root r) : Ray C d u w g (v-rt C i) (dnZ i x) := by
  induction h with
  | start => rw [hz]; exact .zero _
  | zero => rw [map_zero]; exact .zero _
  | add _ _ a b => rw [map_add];exact .add a b
  | smul c _ a => rw [map_smul];exact .smul c a
  | @raise v f hf hv h j ih =>
    have h' := Ray.up hc hg hw ih j
    rw [show v-rt C i+rt C j = v+rt C j-rt C i by abel, dn_tag,up_tag,commute_outer hc hf hv,
      map_add,map_smul] at h'
    rw [dn_tag]
    by_cases e : j = i
    · subst j
      rw [add_sub_cancel_right,if_pos rfl] at h'
      rw [add_sub_cancel_right]
      have ht := Ray.add h' (Ray.smul (-(bracket (qi d i.2) (v i.1 i.2))) h)
      rwa [neg_smul,add_neg_cancel_right] at ht
    rw [if_neg e,zero_smul,add_zero] at h'
    exact h'

lemma Ray.bound {l : List (Root r)} (hl : Reverses o l)
    (h : Ray C d u w g v x) (hx : x ≠ 0) : rk o (mirror C l v) ≤ rk o (mirror C l w) := by
  induction h with
  | start => exact le_rfl
  | zero => contradiction
  | @add v x y _ _ a b =>
    by_cases e : x ≠ 0
    · exact a e
    · exact b (fun k => hx (by rw [not_ne_iff.mp e,k,add_zero]))
  | smul c _ ih => exact ih (fun h => hx (by rw [h,smul_zero]))
  | raise hf hv h j ih =>
    rw [map_add,map_add]
    refine (add_le_of_nonpos_right (hl j)).trans (ih ?_)
    intro e;exact hx (by rw [← up_tag,e,map_zero])

lemma Ray.travel (hc : IsFiniteTypeCartan C d) (hg : g ∈ OA C d) (hw : outerWt d w g)
    (hz : ∀ j, dnZ j (tag d u g) = 0) (h : Ray C d u w g v (tag d u f))
    (hf : Live o d u v f) (l : List (Root r)) :
    ∃ y, Live o d u (mirror C l v) y ∧ Ray C d u w g (mirror C l v) (tag d u y) := by
  induction l generalizing v f with
  | nil => exact ⟨f,hf,h⟩
  | cons i l ih =>
    obtain ⟨b,n,hn⟩ := reflected o hc hf i
    apply ih _ hn
    have hr (m : ℕ) : Ray C d u w g (rootMove C v i b m) (tag d u ((stepF i b ^ m) f)) := by
      induction m with
      | zero => simpa [rootMove] using h
      | succ m hm =>
        rw [pow_succ',Module.End.mul_apply]
        cases b
        · have h' := Ray.up hc hg hw hm i
          rw [up_tag] at h'
          simpa only [rootMove,stepF,Bool.false_eq_true,if_true,if_false,succ_nsmul,add_assoc] using h'
        · have h' := Ray.dn hc hg hw hz hm i
          rw [dn_tag] at h'
          simpa only [rootMove,stepF,Bool.false_eq_true,if_true,if_false,succ_nsmul,sub_sub] using h'
    have e : rootMove C v i b n = reflWt C i v := by
      have ht := (stepAt hc i b n hf.mem hf.wt).2.1
      have ne : (stepF i b ^ n) f ≠ 0 := fun e => hn.ne (by rw [e,map_zero])
      funext c j
      have eq : qi d j ^ rootMove C v i b n c j = qi d j ^ reflWt C i v c j :=
        smul_left_injective Kq ne ((ht c j).symm.trans (hn.wt c j))
      rw [qi,← zpow_mul,← zpow_mul] at eq
      exact mul_left_cancel₀ (hc.2.2.1 j).ne' (distinct eq)
    rw [← e]; exact hr n


lemma reach_high (hc : IsFiniteTypeCartan C d) (hg : Live o d u w g) :
    ∃ y, Live o d u (diagWt u) y ∧ Ray C d u w g (diagWt u) (tag d u y) := by
  have ex : ∃ l, center d u (chain l g) ≠ 0 := by
    by_contra! h
    have e := test_words hc o hg.mem hg.top hg.wt h
    exact hg.ne (by funext a;rw [tag_eq,e,ite_self];rfl)
  obtain ⟨l,hl⟩ := ex
  have e (l : List (Root r)) :
      ∃ v, chain l g ∈ OA C d ∧ At o d u (chain l g) ∧ outerWt d v (chain l g) ∧
        Ray C d u w g v (tag d u (chain l g)) := by
    suffices ∀ v f, f ∈ OA C d → At o d u f → outerWt d v f → Ray C d u w g v (tag d u f) →
        ∃ t, chain l f ∈ OA C d ∧ At o d u (chain l f) ∧ outerWt d t (chain l f) ∧
          Ray C d u w g t (tag d u (chain l f)) from this w g hg.mem hg.top hg.wt .start
    induction l with
    | nil => exact fun v f hf ht hv h => ⟨v,hf,ht,hv,h⟩
    | cons i l ih =>
      intro v f hf ht hv h
      exact ih _ _ (raise_mem hc hf i) (fun a ha => ht a (tr_smaller d _ _ _ ha))
        (raise_weight hf hv i) (.raise hf hv h i)
  obtain ⟨v,hf,ht,hv,h⟩ := e l
  have eq : v = diagWt u := funext (center_weight hc.2.2.1 hv hl)
  subst v
  refine ⟨_,⟨hf,ht,hv,?_⟩,h⟩
  intro he
  have he' := congrArg (checkZ u) he
  rw [check_tag,if_pos rfl,map_zero] at he'
  contradiction

lemma low_impossible (hc : IsFiniteTypeCartan C d) {l : List (Root r)} (hl : Reverses o l)
    (hg : Live o d u w g) (he : tag d u g ∈ testK l)
    (hz : ∀ j, dnZ j (tag d u g) = 0) : False := by
  obtain ⟨y,hy,ry⟩ := reach_high o hc hg
  obtain ⟨z,hz',rz⟩ := Ray.travel o hc hg.mem hg.wt hz ry hy l.reverse
  have lb := Ray.bound o hl rz hz'.ne
  rw [show mirror C l (mirror C l.reverse (diagWt u)) = diagWt u by
    simpa only [List.reverse_reverse] using mirror_inv hc l.reverse (diagWt u)] at lb
  obtain ⟨_,hb,_⟩ := reflect_list o hc hg l
  exact mirror_kill o hc l hg he (rk_inj o (le_antisymm (Live.bound o hc hb) lb))

lemma no_live (hc : IsFiniteTypeCartan C d) {l : List (Root r)} (hl : Reverses o l)
    (hf : Live o d u v f) (he : tag d u f ∈ testK l) : False := by
  let s := {w | ∃ g, Live o d u w g ∧ tag d u g ∈ testK l ∧ weights d g ⊆ weights d f}
  have ht := weights_finite hc.2.2.1 (oa_reg hf.mem)
  have fin : s.Finite := by
    apply (show {w : Weight r | ∀ b, w b ∈ weights d f}.Finite from Set.Finite.pi' fun _ => ht).subset
    rintro w ⟨g,hg,_,h⟩ b
    exact h (Live.weights o hc hg b)
  obtain ⟨w,⟨g,hg,h,hsub⟩,hm⟩ := Set.exists_min_image s (rk o) fin ⟨v,f,hf,he,Set.Subset.rfl⟩
  apply low_impossible o hc hl hg h
  intro j
  by_contra hn
  rw [dn_tag] at hn
  have hy : tag d u (lowerAt j g) ∈ testK l := by
    rw [← dn_tag];exact (test_borel o hc l).down j (tag_mem o hg.mem hg.top) h
  have hs : weights d (lowerAt j g) ⊆ weights d g := tr_smaller _ _ _ _
  have h' := hm (w-rt C j) ⟨lowerAt j g,⟨lower_mem hc hg.mem j,fun a ha => hg.top a (hs ha),
    lower_weight hg.mem hg.wt j,hn⟩,hy,hs.trans hsub⟩
  rw [map_sub] at h'
  exact (sub_lt_self _ (rk_root o j)).not_ge h'

def outerProj (d : Wt r) (v : Weight r) : List (Root r) → Module.End Kq (Z r)
  | [] => 1
  | i::l => (spot d i (rootVal v i)).comp (outerProj d v l)

def outerAll (d : Wt r) (v : Weight r) := outerProj d v Finset.univ.toList

lemma proj_tag (hd : ∀ i, 0 < d i) (hv : outerWt d v f) (w : Weight r) :
    outerAll d w (tag d u f) = if v = w then tag d u f else 0 := by
  classical
  have h (l : List (Root r)) : outerProj d w l (tag d u f) =
      if ∀ i ∈ l, rootVal v i = rootVal w i then tag d u f else 0 := by
    induction l with
    | nil => simp [outerProj]
    | cons i l ih =>
      rw [outerProj,LinearMap.comp_apply,ih]
      by_cases he : ∀ j ∈ l, rootVal v j = rootVal w j
      · rw [if_pos he,spot_tag hd _ _ hv]
        by_cases hi : rootVal v i = rootVal w i
        · have hall : ∀ j ∈ i::l, rootVal v j = rootVal w j :=
            List.forall_mem_cons.mpr ⟨hi,he⟩
          rw [if_pos hi,if_pos hall]
        have hno : ¬ (∀ j ∈ (i::l : List (Root r)), rootVal v j = rootVal w j) :=
          fun hall => hi (hall i (by simp))
        rw [if_neg hi,if_neg hno]
      rw [if_neg he,map_zero,if_neg (fun t => he (List.forall_mem_cons.mp t).2)]
  have eq : (∀ i ∈ (Finset.univ : Finset (Root r)).toList, rootVal v i = rootVal w i) ↔ v = w :=
    ⟨fun e => by funext b i; exact e (b,i) (by simp), by rintro rfl; simp⟩
  rw [outerAll,h];simp only [eq]

lemma proj_stable (hc : IsFiniteTypeCartan C d) {l : List (Root r)}
    (hx : x ∈ graded o d) (he : x ∈ testK l) (v : Weight r) : outerAll d v x ∈ testK l := by
  suffices ∀ s, outerProj d v s x ∈ graded o d ∧ outerProj d v s x ∈ testK l from
    (this _).2
  intro s
  induction s with
  | nil => exact ⟨hx,he⟩
  | cons i s ih =>
    have hp (j : ℤ) : (if j = rootVal v i then 1 else (0:Kq)) ∈ Aq := by split <;> simp
    exact ⟨byWeight_mem o hc i hp ih.1,(test_borel o hc l).diag i _ hp ih.1 ih.2⟩

lemma proj_zero (hc : IsFiniteTypeCartan C d) (hx : x ∈ graded o d)
    (hz : ∀ v, outerAll d v x = 0) : x = 0 := by
  classical
  let P (x : Z r) := ∃ s : Finset (Weight r), ∀ t : Finset (Weight r), s ⊆ t →
    x = ∑ v ∈ t, outerAll d v x
  have h : P x := by
    refine tag_induct o hc (P := P) ⟨∅,by simp⟩ ?_ ?_ hx
    · rintro a b ⟨s,p⟩ ⟨t,q⟩
      refine ⟨s∪t,fun z he => ?_⟩
      simp only [map_add,Finset.sum_add_distrib]
      exact congrArg₂ (·+·) (p z (Finset.union_subset_iff.mp he).1) (q z (Finset.union_subset_iff.mp he).2)
    intro u f hf h v hw
    refine ⟨{v},fun t ht => ?_⟩
    rw [Finset.sum_eq_single_of_mem v (ht (Finset.mem_singleton_self _)),proj_tag hc.2.2.1 hw,if_pos rfl]
    intro w _ e;rw [proj_tag hc.2.2.1 hw,if_neg (Ne.symm e)]
  obtain ⟨s,hs⟩ := h
  rw [hs s (Finset.Subset.refl _)]
  exact Finset.sum_eq_zero fun v _ => hz v

lemma proj_rep (hc : IsFiniteTypeCartan C d) (hf : f ∈ OA C d) (ht : At o d u f) (v : Weight r) :
    ∃ g, g ∈ OA C d ∧ At o d u g ∧ outerWt d v g ∧ outerAll d v (tag d u f) = tag d u g := by
  let P (f : Dual r) := ∃ g, g ∈ OA C d ∧ At o d u g ∧ outerWt d v g ∧
    outerAll d v (tag d u f) = tag d u g
  have h0 : outerWt d v 0 := fun b j => by rw [map_zero,smul_zero]
  refine outer_induct o hc hf ht (P := P) ⟨0,zero_mem _,at_zero o d u,h0,by simp⟩ ?_ ?_
  · rintro a b ⟨g,hg,pg,wg,eg⟩ ⟨y,hy,py,wy,ey⟩
    refine ⟨g+y,add_mem hg hy,at_add o pg py,?_,?_⟩
    · intro c j; rw [map_add,wg c j,wy c j,smul_add]
    · rw [map_add,map_add,eg,ey,map_add]
  intro g hg h w hw
  by_cases e : w = v
  · subst w; exact ⟨g,hg,h,hw,by rw [proj_tag hc.2.2.1 hw,if_pos rfl]⟩
  exact ⟨0,zero_mem _,at_zero o d u,h0,by rw [proj_tag hc.2.2.1 hw,if_neg e,map_zero]⟩

def oneBlock (u : Wt r) (x : Z r) : Z r := fun w => if w = u then x w else 0

lemma oneBlock_mem (l : List (Root r)) (h : x ∈ testK l) (u : Wt r) :
    oneBlock u x ∈ testK l := by
  induction l generalizing x with
  | nil =>
    apply top_iff.mpr
    intro w
    change oneBlock u x w 1 1 = 0
    rw [oneBlock]; split
    · exact top_iff.mp h w
    rfl
  | cons i l ih =>
    apply (extend_iff i).mpr
    intro n
    have e : (upZ i ^ n) (oneBlock u x) = oneBlock u ((upZ i ^ n) x) := by
      induction n with
      | zero => rfl
      | succ n hn =>
        rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,hn]
        funext w a b
        by_cases hw : w = u <;> simp [upZ,move,oneBlock,hw]
    rw [e]
    exact ih ((extend_iff i).mp h n)

theorem test_faithful (hc : IsFiniteTypeCartan C d) {l : List (Root r)} (hl : Reverses o l)
    (hx : x ∈ graded o d) (he : x ∈ testK l) : x = 0 := by
  funext u
  obtain ⟨f,_,h,eq⟩ := hx.2 u
  have e : oneBlock u x = tag d u f.val := by
    funext w;rw [oneBlock,tag_eq];split
    · subst w;exact eq.symm
    rfl
  have ht := oneBlock_mem l he u
  rw [e] at ht
  have hm := tag_mem o f.property h
  have hz : tag d u f.val = 0 := by
    apply proj_zero o hc hm
    intro v
    obtain ⟨g,hg,pg,wg,eg⟩ := proj_rep o hc f.property h v
    have he' := proj_stable o hc hm ht v
    rw [eg] at he' ⊢
    by_contra hn
    exact no_live o hc hl ⟨hg,pg,wg,hn⟩ he'
  have hh := congrFun hz u
  rw [tag_eq,if_pos rfl,eq] at hh
  exact hh
end IntegralCoordinates.Spectrum


namespace IntegralCoordinates.Spectrum
variable {r : ℕ} {C : Matrix (Fin r) (Fin r) ℤ} {d : Wt r} (o : OrderingKey C)
variable (hc : IsFiniteTypeCartan C d)

include hc in
lemma has_live_one : ∃ f, Live o d 1 (diagWt 1) f := by
  refine ⟨Highest.topDual hc 1,Highest.topDual_mem hc (fun i => by simp),
    Highest.topDual_at o hc _,?_,?_⟩
  · intro b j
    apply WithConv.ext
    ext x
    cases b
    · exact (Highest.topDual_K hc 1 j x).1
    · exact (Highest.topDual_K hc 1 j x).2
  intro e
  have h := congrArg (checkZ 1) e
  rw [check_tag,if_pos rfl,map_zero] at h
  exact one_ne_zero ((Highest.topDual_piece hc 1).symm.trans h)

variable {n : ℕ} {A : Subalgebra Aq (EndRing o d)} {G : Fin n → A}

lemma make_control (H : Family o (seeds hc) G) (gen : Algebra.adjoin Aq (Set.range G) = ⊤) :
    Nonempty (Control (d := d) o G) := by
  choose v hv using fun j => Desc.outer hc (H.desc j) (seeds_mem hc _) (seeds_wt hc _)
  refine ⟨⟨gen,scalar_subring o A,fun j => delta (H.root j),fun j => (H.elt j).val,
    v,fun j => (H.elt j).property,fun j => (H.acts j).1,hv,
    fun j => Handles.ofActs o (acts_subring o A _ _ _ (H.acts j)),?_⟩⟩
  intro j i l a
  refine Handles.orbit o (scalar_subring o A) ?_
    (orbit_div hc (seeds_mem hc _) (seeds_wt hc _) (seeds_raise hc _) (H.desc j) i l a)
  intro m g h hg
  obtain ⟨k,ek,_,eg⟩ := H.cover (H.root j) m g h hg
  have t := Handles.ofActs o (acts_subring o A _ _ _ (H.acts k))
  rw [ek,eg] at t
  exact ⟨_,t⟩

include hc in
theorem conclude : IsNoetherianRing (OA C d) ∧ IsNoetherianRing (OA C d)ᵐᵒᵖ := by
  obtain ⟨o⟩ := key_exists hc
  obtain ⟨n,A,G,gen,⟨H⟩⟩ := build_family o hc
  obtain ⟨B⟩ := make_control o hc H gen
  obtain ⟨l,hl⟩ := choose_reverse o hc (has_live_one o hc)
  let K := evKernel o hc.2.2.1 (scalar_subring o A) G gen (witnesses o hc H)
  have hk (x : graded o d) : x ∈ K ↔ x.val ∈ topK r := top_iff.symm
  have h0 : Invar (d := d) o A (fun x => x ∈ topK r) :=
    fun a x h => (hk _).mp (K.smul_mem a ((hk x).mpr h))
  have start : restricted o hc B h0 [] = K := by
    apply Submodule.ext
    intro x
    exact (hk x).symm
  have finish : restricted o hc B h0 l = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hz : x = 0 := Subtype.ext (test_faithful o hc hl x.property hx)
    rw [hz]
    exact Submodule.zero_mem _
  have h := step_chain o B hc h0 l
  rw [start,finish] at h
  exact finish_steps o hc H gen h

end IntegralCoordinates.Spectrum

theorem OMA.solution : type_of% @OMA.S_mo_306745.main := by
  intro r C d hc _
  exact IntegralCoordinates.Spectrum.conclude hc

