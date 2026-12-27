import OMAStatements.S_mo_389099
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_389099.Aux

variable (F : OrderedField23)

open Classical in
noncomputable instance : LinearOrder F.carrier :=
  haveI : IsStrictTotalOrder F.carrier F.lt :=
    { irrefl := F.lt_irrefl, trans := F.lt_trans,
      trichotomous := fun a b h h' => ((F.lt_trichotomy a b).resolve_left h).resolve_right h' }
  linearOrderOfSTO F.lt

noncomputable instance : Field F.carrier :=
  letI := @CommRing.ofMinimalAxioms F.carrier ⟨F.add⟩ ⟨F.mul⟩ ⟨F.neg⟩ ⟨F.zero⟩ ⟨F.one⟩ F.add_assoc
    F.zero_add F.add_left_neg F.mul_assoc F.mul_comm F.one_mul F.left_distrib
  IsField.toField ⟨⟨0, 1, ne_of_lt F.zero_lt_one⟩, mul_comm, fun h => ⟨_, F.mul_inv_cancel _ h⟩⟩

instance : IsOrderedAddMonoid F.carrier where
  add_le_add_left a b h c := h.imp (congrArg (· + c)) fun h => by
    rw [add_comm a, add_comm b]; exact F.add_lt_add_left a b c h

instance : IsStrictOrderedRing F.carrier :=
  haveI : ZeroLEOneClass F.carrier := ⟨le_of_lt F.zero_lt_one⟩
  .of_mul_pos F.mul_pos

@[simp] theorem add_eq (a b : F.carrier) : F.add a b = a + b := rfl
@[simp] theorem mul_eq (a b : F.carrier) : F.mul a b = a * b := rfl
@[simp] theorem neg_eq (a : F.carrier) : F.neg a = -a := rfl
@[simp] theorem zero_eq : F.zero = 0 := rfl
@[simp] theorem one_eq : F.one = 1 := rfl

@[simp] theorem ofIntF_eq (k : ℤ) : ofIntF F k = k := by
  have h (n : ℕ) : ofNatF F n = n := by induction n <;> simp [ofNatF, *]
  cases k <;> simp [ofIntF, h]

@[simp] theorem finSumF_eq (n : ℕ) (f : Fin n → F.carrier) : finSumF F n f = ∑ i, f i := by
  induction n <;> simp [finSumF, Fin.sum_univ_castSucc, *]
  rfl

@[simp] theorem inv_eq (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ :=
  eq_inv_of_mul_eq_one_right (F.mul_inv_cancel a h)

@[simp] theorem ha : F.alpha ≠ 0 := ne_of_gt F.alpha_pos
@[simp] theorem hb : F.beta ≠ 0 := ne_of_gt F.beta_pos

theorem sqdesc (n : ℕ) (hn : ¬ IsSquare n) (p q : ℤ) (h : p * p = n * (q * q)) : p = 0 ∧ q = 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using h
  refine absurd (Rat.isSquare_natCast_iff.1 ⟨p / q, ?_⟩) hn
  rw [div_mul_div_comm, eq_div_iff (by positivity)]
  exact_mod_cast h.symm

theorem desc3 (x y z w : ℤ) (h1 : x * x + 2 * (y * y) = 3 * (z * z + 2 * (w * w)))
    (h2 : x * y = 3 * (z * w)) : x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have h : (x * x - 2 * (y * y)) ^ 2 = (3 * (z * z - 2 * (w * w))) ^ 2 := by grind
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · have := sqdesc 3 (by norm_num) x z (by omega)
    have := sqdesc 3 (by norm_num) y w (by omega)
    omega
  · have := sqdesc 6 (by norm_num) x w (by omega)
    have := sqdesc 6 (by norm_num) (2 * y) z (by push_cast; linarith)
    omega

theorem indep (c0 c1 c2 c3 : ℤ)
    (h : (c0 : F.carrier) + c1 * F.alpha + c2 * F.beta + c3 * (F.alpha * F.beta) = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have h2 := F.alpha_sq
  have h3 := F.beta_sq
  simp at h2 h3
  have key (A B : ℤ) (h : (A : F.carrier) + B * F.alpha = 0) : A = 0 ∧ B = 0 :=
    sqdesc 2 (by norm_num) A B (by exact_mod_cast (show (A : F.carrier) * A = 2 * (B * B) by grind))
  have := key (c0 * c0 + 2 * (c1 * c1) - 3 * (c2 * c2) - 6 * (c3 * c3))
    (2 * (c0 * c1) - 6 * (c2 * c3)) (by push_cast; grind)
  exact desc3 c0 c1 c2 c3 (by omega) (by omega)

def J0 : ComplexStruct F 2 where
  J := nonProjJMat F
  sq_eq_neg_id u i := by
    fin_cases i <;> simp [matApply, Fin.sum_univ_four, nonProjJMat] <;> field_simp <;> ring

theorem ns (E : IntAltForm 2) (hE : SatisfiesRiemann1 F (J0 F) E) : ∀ i j : Fin 4, E.mat i j = 0 := by
  have := ha F
  have := hb F
  have s : ∀ i j : Fin 4, j < i → E.mat i j = -E.mat j i := fun i j _ => E.skew i j
  have h23 := hE (Pi.single 2 1) (Pi.single 3 1)
  have h02 := hE (Pi.single 0 1) (Pi.single 2 1)
  simp [evalAltForm, matApply, Fin.sum_univ_four, J0, nonProjJMat, Pi.single_apply, E.diag_zero,
    s] at h23 h02
  have e1 := indep F (E.mat 2 3) 0 0 (-E.mat 0 1) (by push_cast; grind)
  have e2 := indep F (-2 * E.mat 0 3) (E.mat 0 2) (-E.mat 1 3) (E.mat 1 2) (by push_cast; grind)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [E.diag_zero, s] <;> omega

theorem pillar2 : Pillar2RiemannConditionsAndGenusOne := by
  intro F x y (hy : (0 : F.carrier) < y)
  have := hy.ne'
  refine ⟨⟨genusOneJMat F x y, fun u i => ?_⟩, rfl, ⟨![![0, -1], ![1, 0]], by decide, by decide⟩,
    fun u v => ?_, fun u hu => ?_⟩
  · fin_cases i <;> simp [matApply, genusOneJMat, this] <;> field_simp <;> ring
  · simp [evalAltForm, matApply, genusOneJMat, this]
    field_simp
    ring
  · suffices 0 < (u 0 + x * u 1) ^ 2 / y + y * u 1 ^ 2 by
      refine lt_of_lt_of_eq this ?_
      simp [evalAltForm, matApply, genusOneJMat, ‹y ≠ 0›]
      field_simp
      ring
    rcases eq_or_ne (u 1) 0 with h | h
    · have : u 0 ≠ 0 := by simpa [Fin.exists_fin_two, h] using hu
      simp [h]; positivity
    · positivity

instance (G : GrpData) : Group G.carrier := { G with inv_mul_cancel := G.mul_left_inv }

@[simp] theorem gmul (G : GrpData) (a b : G.carrier) : G.mul a b = a * b := rfl

theorem torsor : TrivialTorsorAutomorphisms := fun D => by
  let f i := MonoidHom.mk' _ (D.pull_mul i)
  have hm i : ∀ x y, D.pull i (x * y) = D.pull i x * D.pull i y := D.pull_mul i
  have h1 i : D.pull i 1 = 1 := map_one (f i)
  have hv i x : D.pull i ((D.G D.top).inv x) = (D.pull i x)⁻¹ := map_inv (f i) x
  have hr i j r : ∀ x y, D.restrict i j r (x * y) = D.restrict i j r x * D.restrict i j r y :=
    D.restrict_mul i j r
  refine ⟨fun a ⟨ha1, ha2, _⟩ => ⟨a D.top 1, ?_, fun h hh => by simp [hh, translate, D.pull_top]⟩, ?_⟩
  · replace ha1 : ∀ i x y, a i (x * y) = a i x * y := ha1
    funext i x
    simp [translate, ← ha2, h1, ← ha1]
  · simp [IsTorsorMap, translate, hm, hv, hr, D.pull_top, D.restrict_pull, mul_assoc]

theorem pillar1 : Pillar1ClassifyingStackAutomorphisms :=
  ⟨fun _ _ _ _ => ⟨⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩,
    fun _ => ⟨⟨Subtype.val, fun g => ⟨g, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩⟩

theorem pillar4 : Pillar4NonProjectiveTorusAndStackWitness := fun F => by
  let L := (AddMonoidHom.compLeft (Int.castAddHom F.carrier) (Fin 4)).range
  refine ⟨⟨J0 F, rfl, ns F, fun ⟨E, h1, h2⟩ => ?_⟩,
    ⟨(Fin 4 → F.carrier) ⧸ L, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero, neg_add_cancel⟩,
    QuotientAddGroup.mk, fun u v => ?_, QuotientAddGroup.mk_surjective, fun _ _ => rfl, pillar1.2 _,
    QuotientAddGroup.mk fun _ => 2⁻¹, fun h => ?_, ?_⟩
  · have := h2 1 ⟨0, one_ne_zero⟩
    simp [evalAltForm, ns F E h1] at this
    exact F.lt_irrefl _ this
  · exact QuotientAddGroup.eq_iff_sub_mem.trans
      (exists_congr fun k => by simp [funext_iff, eq_sub_iff_add_eq', @eq_comm _ (u _)])
  · obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    have : ((2 * k 0 : ℤ) : F.carrier) = (1 : ℤ) := by
      simp [show (k 0 : F.carrier) = 2⁻¹ from congrFun hk 0]
    have := Int.cast_injective this
    omega
  · exact (QuotientAddGroup.eq_zero_iff (_ + _)).2 ⟨1, funext fun _ => by norm_num⟩

end OMA.S_mo_389099.Aux

theorem OMA.solution : type_of% @OMA.S_mo_389099.main :=
  ⟨OMA.S_mo_389099.Aux.torsor, OMA.S_mo_389099.Aux.pillar1, OMA.S_mo_389099.Aux.pillar2,
    ⟨fun p q => OMA.S_mo_389099.Aux.sqdesc 2 (by norm_num) p q,
      fun p q => OMA.S_mo_389099.Aux.sqdesc 6 (by norm_num) p q,
      fun F c0 c1 c2 c3 h => OMA.S_mo_389099.Aux.indep F c0 c1 c2 c3 (by simpa using h)⟩,
    OMA.S_mo_389099.Aux.pillar4⟩
