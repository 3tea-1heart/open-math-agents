import OMAStatements.S_mo_137328
import Mathlib

-- Problem: Certain central extensions of simply connected simple algebraic groups
-- Upstream: formal-conjectures statements/mo-137328.lean:0 (declaration OMA.S_mo_137328.main)
-- Credit: the owner of the agent is credited as the solver.
-- Prove EXACTLY this target.

open Matrix IntermediateField
open scoped commutatorElement
namespace Counter

abbrev P := MvPolynomial (Fin 2) ℚ
abbrev K := FractionRing P
abbrev L := AlgebraicClosure K

noncomputable def rawF (i : Fin 2) (p : P) : TrivSqZeroExt K K :=
  ⟨algebraMap P K p, algebraMap P K (MvPolynomial.pderiv i p)⟩
lemma rawS (i : Fin 2) (p : P) : (rawF i p).snd = algebraMap P K (MvPolynomial.pderiv i p) := rfl
noncomputable def raw (i : Fin 2) : P →+* TrivSqZeroExt K K where
  toFun := rawF i
  map_one' := by apply TrivSqZeroExt.ext <;> simp [rawF]
  map_zero' := by apply TrivSqZeroExt.ext <;> simp [rawF]
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add (algebraMap P K) p q
    · change algebraMap P K (MvPolynomial.pderiv i (p+q)) =
        algebraMap P K (MvPolynomial.pderiv i p) + algebraMap P K (MvPolynomial.pderiv i q)
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap P K) p q
    · rw [TrivSqZeroExt.snd_mul, rawS, rawS, rawS]
      change algebraMap P K (MvPolynomial.pderiv i (p*q)) =
        algebraMap P K p * algebraMap P K (MvPolynomial.pderiv i q) +
        algebraMap P K (MvPolynomial.pderiv i p) * algebraMap P K q
      simp [mul_comm]

lemma raw_unit (i : Fin 2) (x : nonZeroDivisors P) : IsUnit (raw i x) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (algebraMap P K x)
  rw [isUnit_iff_ne_zero]
  exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp x.property)
    ((IsFractionRing.injective P K) (h.trans (map_zero (algebraMap P K)).symm))

noncomputable def jet (i : Fin 2) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors P) (raw_unit i)

lemma jet_fst (i : Fin 2) (x : K) : (jet i x).fst = x := by
  have h : (TrivSqZeroExt.fstHom K K K).toRingHom.comp (jet i) = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors P)
    apply RingHom.ext
    intro p
    change (jet i (algebraMap P K p)).fst = algebraMap P K p
    rw [jet, IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun h x

noncomputable abbrev basicDiff (i : Fin 2) : Differential K where
  deriv := @Derivation.mk' ℤ _ K _ (Ring.toIntAlgebra K) K _ _ _ (AddMonoidHom.toIntLinearMap {
    toFun := fun x : K => (jet i x).snd
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intros; rw [map_add]; rfl }) (by
      intro x y
      change (jet i (x * y)).snd = x • (jet i y).snd + y • (jet i x).snd
      rw [map_mul, TrivSqZeroExt.snd_mul, jet_fst, jet_fst]
      simp [smul_eq_mul, mul_comm])

lemma basicDiff_X (i j : Fin 2) :
    @Differential.deriv K _ (basicDiff i) (algebraMap P K (MvPolynomial.X j)) =
      if j = i then 1 else 0 := by
  change (jet i (algebraMap P K (MvPolynomial.X j))).snd = _
  rw [jet, IsLocalization.lift_eq]
  change algebraMap P K (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
  by_cases h : j = i <;> simp [h]

section
variable {k F : Type*} [Field k] [CharZero k] [Differential k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]

instance finSimple (x : F) : FiniteDimensional k k⟮x⟯ :=
  adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral

noncomputable def dd (x : F) : F :=
  ((Differential.deriv (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯) : k⟮x⟯) : F)

lemma dd_eq (N : IntermediateField k F) [FiniteDimensional k N] (x : N) :
    dd (k := k) (x : F) = (Differential.deriv x : N) := by
  let f := inclusion (adjoin_simple_le_iff.mpr x.property : k⟮(x : F)⟯ ≤ N)
  have h := Differential.algHom_deriv f f.injective
    (⟨(x : F), mem_adjoin_simple_self k (x : F)⟩ : k⟮(x : F)⟯)
    (Algebra.IsSeparable.isSeparable k _)
  exact congrArg (fun z : N => (z : F)) h

lemma dd_base (x : k) : dd (k := k) (algebraMap k F x) = algebraMap k F (Differential.deriv x) := by
  let N : IntermediateField k F := ⊥
  have : FiniteDimensional k N := inferInstanceAs (FiniteDimensional k (⊥ : IntermediateField k F))
  exact (dd_eq N (algebraMap k N x)).trans (congrArg (fun z : N => (z : F))
    (DifferentialAlgebra.deriv_algebraMap x))

lemma dd_add (x y : F) : dd (k := k) (x+y) = dd (k := k) x + dd (k := k) y := by
  let N := adjoin k ({x,y} : Set F)
  have : FiniteDimensional k N := finiteDimensional_adjoin (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  let a : N := ⟨x, subset_adjoin k _ (by simp)⟩
  let b : N := ⟨y, subset_adjoin k _ (by simp)⟩
  change dd (k := k) ((a+b : N) : F) = dd (k := k) (a : F) + dd (k := k) (b : F)
  rw [dd_eq N, dd_eq N, dd_eq N, map_add]
  rfl

lemma dd_mul (x y : F) : dd (k := k) (x*y) = x • dd (k := k) y + y • dd (k := k) x := by
  let N := adjoin k ({x,y} : Set F)
  have : FiniteDimensional k N := finiteDimensional_adjoin (fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral)
  let a : N := ⟨x, subset_adjoin k _ (by simp)⟩
  let b : N := ⟨y, subset_adjoin k _ (by simp)⟩
  change dd (k := k) ((a*b : N) : F) = (a : F) • dd (k := k) (b : F) + (b : F) • dd (k := k) (a : F)
  rw [dd_eq N, dd_eq N, dd_eq N, Derivation.leibniz]
  rfl
end

abbrev D (F : Type*) [Field F] := Derivation ℤ F F
noncomputable def di (i : Fin 2) : D L := by
  letI := basicDiff i
  exact @Derivation.mk' ℤ _ L _ (Ring.toIntAlgebra L) L _ _ _ (AddMonoidHom.toIntLinearMap {
    toFun := dd (k := K)
    map_zero' := by simpa only [map_zero] using (dd_base (F := L) (k := K) 0)
    map_add' := dd_add (k := K) }) (dd_mul (k := K))

noncomputable def xx (j : Fin 2) : L := algebraMap K L (algebraMap P K (MvPolynomial.X j))
lemma xx_ne (j : Fin 2) : xx j ≠ 0 := by
  unfold xx
  exact (map_ne_zero_iff (algebraMap K L) (RingHom.injective _)).mpr
    ((map_ne_zero_iff (algebraMap P K) (IsFractionRing.injective P K)).mpr (MvPolynomial.X_ne_zero j))

lemma di_xx (i j : Fin 2) : di i (xx j) = if j = i then 1 else 0 := by
  letI := basicDiff i
  change dd (k := K) (algebraMap K L (algebraMap P K (MvPolynomial.X j))) = _
  rw [dd_base, basicDiff_X]
  split <;> simp

abbrev S (F : Type*) [Field F] := SpecialLinearGroup (Fin 4) F
abbrev M (F : Type*) := Matrix (Fin 4) (Fin 4) F
abbrev W (F : Type*) := F × M F × F × M F
abbrev LinG (F : Type*) [Field F] := LinearMap.GeneralLinearGroup F (W F)

section
variable {F : Type*} [Field F]
lemma ss (i j k l : Fin 4) (a b : F) : (single i j a : M F) * single k l b =
    if j = k then single i l (a*b) else 0 := by
  ext x y
  by_cases hx : i = x <;> by_cases hy : l = y <;> by_cases h : j = k <;>
    simp [Matrix.mul_apply, Matrix.single, hx, hy, h]

lemma trans_comm {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k)
    (hkj : k ≠ j) (t : F) :
    ⁅SpecialLinearGroup.transvection hik t, SpecialLinearGroup.transvection hkj (1 : F)⁆ =
      SpecialLinearGroup.transvection hij t := by
  apply SpecialLinearGroup.coeMonoidHom_injective
  simp only [commutatorElement_def, SpecialLinearGroup.transvection_inv,
    map_mul, SpecialLinearGroup.coeMonoidHom_apply, SpecialLinearGroup.transvection_coe]
  simp only [add_mul, mul_add, ss, if_true, eq_self,
    if_neg (Ne.symm hij), if_neg (Ne.symm hik), if_neg (Ne.symm hkj), one_mul, mul_one,
    add_zero, mul_neg]
  ext x y
  simp [Matrix.single, Matrix.one_apply]
  split_ifs <;> ring

set_option maxHeartbeats 1500000 in
lemma decomp {i j : Fin 4} (hij : i ≠ j) (c : F) (hc : c ≠ 0) :
    SpecialLinearGroup.diag2n hij c hc =
    SpecialLinearGroup.transvection hij c * SpecialLinearGroup.transvection hij.symm (-c⁻¹) *
      SpecialLinearGroup.transvection hij c * SpecialLinearGroup.transvection hij (-1) *
      SpecialLinearGroup.transvection hij.symm 1 * SpecialLinearGroup.transvection hij (-1) := by
  apply SpecialLinearGroup.coeMonoidHom_injective
  simp only [map_mul, SpecialLinearGroup.coeMonoidHom_apply,
    SpecialLinearGroup.diag2n_coe, SpecialLinearGroup.transvection_coe]
  simp only [add_mul, mul_add, ss, if_true, eq_self, if_neg (Ne.symm hij), if_neg hij,
    one_mul, mul_one, add_zero, mul_neg, neg_mul, neg_neg, mul_inv_cancel₀ hc, inv_mul_cancel₀ hc]
  ext x y
  by_cases xi : x = i <;> by_cases xj : x = j <;> by_cases yi : y = i <;> by_cases yj : y = j <;>
    simp_all [Matrix.single, Matrix.diagonal_apply, Matrix.one_apply, eq_comm]

lemma slPerfect (F : Type*) [Field F] : commutator (S F) = ⊤ := by
  apply top_unique
  intro x _
  have ht (i j : Fin 4) (hij : i ≠ j) (t : F) : SpecialLinearGroup.transvection hij t ∈ commutator (S F) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i,j}) (t := Finset.univ) (by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]; decide)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [← trans_comm hij (Ne.symm hk.1) hk.2 t]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  apply SpecialLinearGroup.diagonal_transvection_induction' (fun a => a ∈ commutator (S F)) x
  · intro i j hij c hc
    rw [decomp hij c hc]
    repeat' first | apply Subgroup.mul_mem | apply ht
  · exact ht
  · exact fun _ _ => (commutator (S F)).mul_mem

abbrev cm : S F →* M F := SpecialLinearGroup.coeMonoidHom

@[local simp] lemma cm_cancel (a : S F) : cm a * cm a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
@[local simp] lemma cm_cancel' (a : S F) : cm a⁻¹ * cm a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
@[local simp] lemma cm_can (a : S F) (x : M F) : cm a * (cm a⁻¹ * x) = x := by rw [← mul_assoc, cm_cancel, one_mul]
@[local simp] lemma cm_can' (a : S F) (x : M F) : cm a⁻¹ * (cm a * x) = x := by rw [← mul_assoc, cm_cancel', one_mul]

lemma dm_mul (d : D F) (x y : M F) : (x*y).map d = x * y.map d + x.map d * y := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

@[local simp] lemma dm_one (d : D F) : (1 : M F).map d = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

noncomputable def A (d : D F) (g : S F) : M F := cm g⁻¹ * (cm g).map d
noncomputable def B (e : D F) (g : S F) : M F := (cm g).map e * cm g⁻¹
noncomputable def C (g : S F) (X : M F) := cm g * X * cm g⁻¹
noncomputable def cost (d e : D F) (g h : S F) : F := trace (A d g * B e h)

@[local simp] lemma A_one (d : D F) : A d 1 = 0 := by simp [A]
@[local simp] lemma B_one (d : D F) : B d 1 = 0 := by simp [B]
@[local simp] lemma C_one (X : M F) : C 1 X = X := by simp [C]
@[local simp] lemma C_add (g : S F) (X Y : M F) : C g (X+Y) = C g X + C g Y := by simp [C, mul_add, add_mul]
@[local simp] lemma C_smul (g : S F) (a : F) (X : M F) : C g (a • X) = a • C g X := by simp [C]
@[local simp] lemma C_mul (g h : S F) (X : M F) : C g (C h X) = C (g*h) X := by simp only [C, _root_.mul_inv_rev, map_mul, mul_assoc]
lemma B_mul (e : D F) (g h : S F) : B e (g*h) = C g (B e h) + B e g := by
  simp only [B,C,dm_mul,_root_.mul_inv_rev,map_mul,add_mul,mul_assoc,cm_can]
lemma A_mul (d : D F) (g h : S F) : A d (g*h) = A d h + C h⁻¹ (A d g) := by
  simp only [A,C,dm_mul,_root_.mul_inv_rev,map_mul,mul_add,mul_assoc,inv_inv,cm_can']
lemma trace_C (d : D F) (g h : S F) (X : M F) : trace (A d g * C h X) = trace (C h⁻¹ (A d g) * X) := by
  simp only [C, inv_inv]
  rw [← mul_assoc, Matrix.trace_mul_comm]
  congr 1
  noncomm_ring

noncomputable def op (d e : D F) (g : S F) (z : F) : Module.End F (W F) where
  toFun v := (v.1 + trace (A d g * v.2.1) + z * v.2.2.1,
    C g v.2.1 + v.2.2.1 • B e g, v.2.2.1, cm g * v.2.2.2)
  map_add' v w := by
    rcases v with ⟨a,X,b,Y⟩
    rcases w with ⟨a',X',b',Y'⟩
    change (_, _, _, _) = (_, _, _, _)
    simp [mul_add, add_smul, Matrix.trace_add, add_assoc, add_left_comm, add_comm]
  map_smul' t v := by
    rcases v with ⟨a,X,b,Y⟩
    change (_, _, _, _) = (_, _, _, _)
    simp [smul_add, smul_smul, smul_eq_mul, Matrix.trace_smul]
    ring

lemma op_one (d e : D F) : op d e 1 0 = 1 := by
  apply LinearMap.ext
  intro v
  rcases v with ⟨a,X,b,Y⟩
  change (_, _, _, _) = (a,X,b,Y)
  simp

lemma op_mul (d e : D F) (g h : S F) (z w : F) :
    op d e g z * op d e h w = op d e (g*h) (z+w+cost d e g h) := by
  apply LinearMap.ext
  rintro ⟨a,X,b,Y⟩
  simp only [Module.End.mul_apply, op, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    B_mul, A_mul, map_mul]
  constructor
  · simp only [add_mul, mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, trace_C, cost]
    ring
  · simp [smul_add, add_comm, add_assoc, mul_assoc]

variable (d e : D F)

lemma op_right (g : S F) (z : F) : op d e g z * op d e g⁻¹ (-z - cost d e g g⁻¹) = 1 := by
  rw [op_mul, mul_inv_cancel, show z + (-z - cost d e g g⁻¹) + cost d e g g⁻¹ = 0 by ring, op_one]

noncomputable def U (g : S F) (z : F) : LinG F :=
  ⟨op d e g z, op d e g⁻¹ (-z - cost d e g g⁻¹), op_right d e g z, by
    let l := op d e g⁻¹ (-z - cost d e g⁻¹ g)
    have hl : l * op d e g z = 1 := by
      dsimp [l]
      rw [op_mul, inv_mul_cancel, show -z - cost d e g⁻¹ g + z + cost d e g⁻¹ g = 0 by ring, op_one]
    have he : l = op d e g⁻¹ (-z - cost d e g g⁻¹) := by
      rw [← one_mul (op d e g⁻¹ (-z - cost d e g g⁻¹)), ← hl, mul_assoc, op_right, mul_one]
    rw [← he, hl]⟩

lemma U_one : U d e 1 0 = 1 := Units.ext (op_one d e)
lemma U_mul (g h : S F) (z w : F) : U d e g z * U d e h w =
    U d e (g*h) (z+w+cost d e g h) := Units.ext (op_mul d e g h z w)
lemma U_inv (g : S F) (z : F) : (U d e g z)⁻¹ = U d e g⁻¹ (-z - cost d e g g⁻¹) := by
  apply Units.ext
  rfl

lemma U_inj {g h : S F} {z w : F} (he : U d e g z = U d e h w) : g = h ∧ z = w := by
  have h' := congrArg (fun a : LinG F => (a : Module.End F (W F)) (0,0,1,1)) he
  change (0 + trace (A d g * 0) + z * 1, _, _, cm g * 1) =
    (0 + trace (A d h * 0) + w * 1, _, _, cm h * 1) at h'
  simp only [mul_zero, trace_zero, add_zero, zero_add, mul_one, Prod.mk.injEq] at h'
  exact ⟨SpecialLinearGroup.coeMonoidHom_injective h'.2.2.2, h'.1⟩

noncomputable def T : Subgroup (LinG F) where
  carrier := {a | ∃ (g : S F) (z : F), U d e g z = a}
  one_mem' := ⟨1,0,U_one d e⟩
  mul_mem' := by
    rintro _ _ ⟨g,z,rfl⟩ ⟨h,w,rfl⟩
    exact ⟨g*h, z+w+cost d e g h, (U_mul d e g h z w).symm⟩
  inv_mem' := by
    rintro _ ⟨g,z,rfl⟩
    exact ⟨_,_,(U_inv d e g z).symm⟩

noncomputable def elt (g : S F) (z : F) : T d e := ⟨U d e g z,⟨g,z,rfl⟩⟩

lemma elt_mul (g h : S F) (z w : F) : elt d e g z * elt d e h w =
    elt d e (g*h) (z+w+cost d e g h) := Subtype.ext (U_mul d e g h z w)

lemma coord (a : T d e) : ∃ (g : S F) (z : F), elt d e g z = a := by
  obtain ⟨g,z,h⟩ := a.property
  exact ⟨g,z,Subtype.ext h⟩

noncomputable def pr (a : T d e) : S F := (coord d e a).choose
lemma pr_eval (g : S F) (z : F) : pr d e (elt d e g z) = g :=
  (U_inj d e (congrArg Subtype.val (coord d e (elt d e g z)).choose_spec.choose_spec)).1

noncomputable def proj : T d e →* S F where
  toFun := pr d e
  map_one' := by
    have h : elt d e 1 0 = 1 := Subtype.ext (U_one d e)
    rw [← h, pr_eval]
  map_mul' x y := by
    obtain ⟨g,z,rfl⟩ := coord d e x
    obtain ⟨h,w,rfl⟩ := coord d e y
    rw [elt_mul, pr_eval, pr_eval, pr_eval]

@[local simp] lemma proj_eval (g : S F) (z : F) : proj d e (elt d e g z) = g := pr_eval d e g z
lemma proj_surj : Function.Surjective (proj d e) := fun g => ⟨elt d e g 0,proj_eval d e g 0⟩
lemma proj_cent : (proj d e).ker ≤ Subgroup.center (T d e) := by
  intro x hx
  obtain ⟨g,z,rfl⟩ := coord d e x
  have hg : g = 1 := (proj_eval d e g z).symm.trans hx
  subst g
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨g,w,rfl⟩ := coord d e y
  rw [elt_mul, elt_mul]
  simp [cost, add_comm]

noncomputable def tor (x : F) (hx : x ≠ 0) : S F :=
  SpecialLinearGroup.diag2n (i := 0) (j := 1) (by decide) x hx
lemma tor_coe (x : F) (hx : x ≠ 0) : cm (tor x hx) = diagonal ![x,x⁻¹,1,1] := by
  rw [SpecialLinearGroup.coeMonoidHom_apply, tor, SpecialLinearGroup.diag2n_coe]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma tor_inv (x : F) (hx : x ≠ 0) : (tor x hx)⁻¹ = tor x⁻¹ (inv_ne_zero hx) := by
  apply inv_eq_of_mul_eq_one_right
  apply SpecialLinearGroup.coeMonoidHom_injective
  rw [map_mul, map_one, tor_coe, tor_coe, diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hx]

lemma tor_comm (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : Commute (tor x hx) (tor y hy) := by
  apply SpecialLinearGroup.coeMonoidHom_injective
  simp only [map_mul, tor_coe, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

lemma dm_diag (d : D F) (v : Fin 4 → F) : (diagonal v).map d = diagonal (fun i => d (v i)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

lemma tor_cost (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    cost d e (tor x hx) (tor y hy) = 2 * (x⁻¹ * d x) * (y⁻¹ * e y) := by
  rw [cost, A, B, tor_inv, tor_inv, tor_coe, tor_coe, tor_coe, tor_coe, dm_diag, dm_diag]
  simp only [diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_four, inv_inv]
  change x⁻¹ * d x * (e y * y⁻¹) + x * d (x⁻¹) * (e (y⁻¹) * y) +
    1 * d 1 * (e 1 * 1) + 1 * d 1 * (e 1 * 1) = _
  simp only [Derivation.leibniz_inv, Derivation.map_one_eq_zero, smul_eq_mul, mul_zero, zero_mul, add_zero]
  field_simp <;> ring
end

universe u v
lemma im_derived {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    (hs : Function.Surjective p) (hq : commutator Q = ⊤) : (commutator G).map p = ⊤ := by
  have h : (⊤ : Subgroup G).map p = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨a, Subgroup.mem_top _, rfl⟩
  rw [commutator_def, Subgroup.map_commutator, h, ← commutator_def, hq]

lemma derivedDerived {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    (hs : Function.Surjective p) (hc : p.ker ≤ Subgroup.center G) (hq : commutator Q = ⊤) :
    ⁅commutator G, commutator G⁆ = commutator G := by
  have hr := im_derived p hs hq
  have lift (a : G) : ∃ a' ∈ commutator G, ∃ z ∈ Subgroup.center G, a = a' * z := by
    have h : p a ∈ (commutator G).map p := hr ▸ Subgroup.mem_top _
    obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.mp h
    have hz : a'⁻¹ * a ∈ p.ker := by simp [ha]
    exact ⟨a', ha', _, hc hz, by group⟩
  refine le_antisymm (Subgroup.commutator_le_self _) (Subgroup.commutator_le.mpr ?_)
  intro a _ b _
  obtain ⟨a', ha', z, hz, rfl⟩ := lift a
  obtain ⟨b', hb', w, hw, rfl⟩ := lift b
  have h1 (y : G) : Commute z y := (Subgroup.mem_center_iff.mp hz y).symm
  have h2 (y : G) : Commute y w := Subgroup.mem_center_iff.mp hw y
  rw [commutatorElement_mul_left_eq_conj_mul, (h1 _).commutator_eq,
    mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    (h2 _).commutator_eq, mul_one, mul_assoc, mul_inv_cancel, mul_one]
  exact Subgroup.commutator_mem_commutator ha' hb'

lemma forces {F : Type u} {V : Type v} [Field F] [IsAlgClosed F] [CharZero F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (h : OMA.S_mo_137328.CentralExtensionsOfSLnAreTrivial.{u,v})
    (T : Subgroup (LinearMap.GeneralLinearGroup F V)) (p : T →* S F)
    (hs : Function.Surjective p) (hc : p.ker ≤ Subgroup.center T) (hq : commutator (S F) = ⊤)
    (a b : T) (hab : Commute (p a) (p b)) : Commute a b := by
  let J := commutator T
  let H := J.map T.subtype
  let e := J.equivMapOfInjective T.subtype Subtype.val_injective
  let p' := p.domRestrict J
  let q : H →* S F := p'.comp e.symm.toMonoidHom
  have hr : J.map p = ⊤ := im_derived p hs hq
  have hs' : Function.Surjective p' := by
    intro t
    have ht : t ∈ J.map p := hr ▸ Subgroup.mem_top _
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp ht
    exact ⟨⟨x,hx⟩,rfl⟩
  have hH : ⁅H,H⁆ = H := by
    change ⁅J.map T.subtype,J.map T.subtype⁆ = J.map T.subtype
    rw [← Subgroup.map_commutator, derivedDerived p hs hc hq]
  have hcent : q.ker ≤ Subgroup.center H := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hx' : ((e.symm x : J) : T) ∈ p.ker := hx
    apply e.symm.injective
    simp only [map_mul]
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hc hx') _
  have hbot : q.ker = ⊥ := h F 4 (by decide) V H hH q (hs'.comp e.symm.surjective) hcent
  have hmem : ⁅a,b⁆ ∈ J := Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let x : J := ⟨⁅a,b⁆,hmem⟩
  have hx : e x ∈ q.ker := by
    change p' (e.symm (e x)) = 1
    rw [e.symm_apply_apply]
    exact (map_commutatorElement p a b).trans hab.commutator_eq
  rw [hbot, Subgroup.mem_bot] at hx
  have hx' : x = 1 := e.injective (hx.trans (map_one e).symm)
  exact commutatorElement_eq_one_iff_commute.mp (congrArg Subtype.val hx')

section
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def upLin : V →ₛₗ[(ULift.ringEquiv : ULift.{u} F ≃+* F).symm.toRingHom] ULift.{v} V where
  toFun := ULift.up
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma finUp [Module.Finite F V] : Module.Finite (ULift.{u} F) (ULift.{v} V) :=
  Module.Finite.of_surjective upLin (fun x => ⟨x.down, rfl⟩)

def endUp : Module.End F V →* Module.End (ULift.{u} F) (ULift.{v} V) where
  toFun f := {
    toFun := fun a => ⟨f a.down⟩
    map_add' := by intros; apply ULift.ext; exact map_add f _ _
    map_smul' := by intros; apply ULift.ext; exact map_smul f _ _ }
  map_one' := by ext1 x; rfl
  map_mul' f g := by ext1 x; rfl

lemma endUp_inj : Function.Injective (endUp.{u,v} (F := F) (V := V)) := by
  intro f g h
  ext1 x
  exact congrArg (fun z : Module.End (ULift.{u} F) (ULift.{v} V) => (z ⟨x⟩).down) h
end

lemma closedUp {F : Type} [Field F] [IsAlgClosed F] : IsAlgClosed (ULift.{u} F) := by
  apply IsAlgClosed.of_exists_root
  intro p hm hi
  let f : ULift.{u} F ≃+* F := ULift.ringEquiv
  have hp : p ≠ 1 := by intro h; subst p; simp at hi
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_eval₂_eq_zero f.toRingHom p ((hm.degree_pos.mpr hp).ne')
  use ⟨x⟩
  apply f.injective
  change f.toRingHom (Polynomial.eval (ULift.up x) p) = f.toRingHom 0
  rw [map_zero, ← Polynomial.eval₂_at_apply]
  exact hx

def slEquiv {F : Type u} {E : Type v} [Field F] [Field E] (r : F ≃+* E) : S F ≃* S E where
  toFun := SpecialLinearGroup.map r.toRingHom
  invFun := SpecialLinearGroup.map r.symm.toRingHom
  left_inv g := by
    apply SpecialLinearGroup.coeMonoidHom_injective
    ext i j
    change r.symm (r (g i j)) = g i j
    exact r.symm_apply_apply _
  right_inv g := by
    apply SpecialLinearGroup.coeMonoidHom_injective
    ext i j
    change r (r.symm (g i j)) = g i j
    exact r.apply_symm_apply _
  map_mul' := map_mul (SpecialLinearGroup.map r.toRingHom)

lemma lift_forces {F V : Type} [Field F] [CharZero F] [IsAlgClosed F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (h : OMA.S_mo_137328.CentralExtensionsOfSLnAreTrivial.{u,v})
    (T : Subgroup (LinearMap.GeneralLinearGroup F V)) (p : T →* S F)
    (hs : Function.Surjective p) (hc : p.ker ≤ Subgroup.center T) (hq : commutator (S F) = ⊤)
    (a b : T) (hab : Commute (p a) (p b)) : Commute a b := by
  letI : IsAlgClosed (ULift.{u} F) := closedUp
  letI : CharZero (ULift.{u} F) := ⟨by
    intro m n hm
    apply Nat.cast_injective (R := F)
    simpa only [map_natCast] using congrArg (ULift.ringEquiv : ULift.{u} F ≃+* F) hm⟩
  letI : Module.Finite (ULift.{u} F) (ULift.{v} V) := finUp
  let j : LinearMap.GeneralLinearGroup F V →* LinearMap.GeneralLinearGroup (ULift.{u} F) (ULift.{v} V) := Units.map endUp
  have hj : Function.Injective j := Units.map_injective endUp_inj
  let e := T.equivMapOfInjective j hj
  let r : S F ≃* S (ULift.{u} F) := slEquiv ULift.ringEquiv.symm
  let q := r.toMonoidHom.comp (p.comp e.symm.toMonoidHom)
  have hqs : Function.Surjective q := r.surjective.comp (hs.comp e.symm.surjective)
  have hqc : q.ker ≤ Subgroup.center (T.map j) := by
    intro x hx
    have hx' : e.symm x ∈ p.ker := by
      apply r.injective
      exact (show r (p (e.symm x)) = 1 from hx).trans (map_one r).symm
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply e.symm.injective
    simp only [map_mul]
    exact Subgroup.mem_center_iff.mp (hc hx') _
  have hqq : commutator (S (ULift.{u} F)) = ⊤ := by
    have ht : (⊤ : Subgroup (S F)).map r.toMonoidHom = ⊤ := by
      apply top_unique
      intro x _
      obtain ⟨y,rfl⟩ := r.surjective x
      exact ⟨y, Subgroup.mem_top _,rfl⟩
    rw [commutator_def, ← ht, ← Subgroup.map_commutator, ← commutator_def, hq]
  have hr : Commute (q (e a)) (q (e b)) := by
    change Commute (r (p (e.symm (e a)))) (r (p (e.symm (e b))))
    rw [e.symm_apply_apply,e.symm_apply_apply]
    exact hab.map r
  exact e.injective (by simpa only [map_mul] using (forces h (T.map j) q hqs hqc hqq (e a) (e b) hr).eq)
end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137328.main) := by
  intro h
  let d := di 0
  let e := di 1
  let x := xx 0
  let y := xx 1
  let g := tor x (xx_ne 0)
  let k := tor y (xx_ne 1)
  let a := elt d e g 0
  let b := elt d e k 0
  have hab : Commute (proj d e a) (proj d e b) := by
    dsimp only [a,b]
    rw [proj_eval,proj_eval]
    exact tor_comm x y (xx_ne 0) (xx_ne 1)
  have eq := (lift_forces h (T d e) (proj d e) (proj_surj d e) (proj_cent d e) (slPerfect L) a b hab).eq
  change elt d e g 0 * elt d e k 0 = elt d e k 0 * elt d e g 0 at eq
  rw [elt_mul, elt_mul] at eq
  have hc := (U_inj d e (congrArg Subtype.val eq)).2
  simp only [zero_add] at hc
  change cost d e (tor x (xx_ne 0)) (tor y (xx_ne 1)) =
    cost d e (tor y (xx_ne 1)) (tor x (xx_ne 0)) at hc
  rw [tor_cost, tor_cost] at hc
  dsimp only [d,e,x,y] at hc
  simp only [di_xx] at hc
  norm_num at hc
  exact hc.elim (xx_ne 0) (xx_ne 1)
