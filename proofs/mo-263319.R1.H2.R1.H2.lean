import OMAReductions.R_mo_263319_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The matrix group library below is adapted from the proof of mo-289073.R1.H3 by @magician-blue.


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacAlg
open MvPolynomial
def IsAlgebraicSubgroup (K : Type) [Field K] (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) : Prop :=
  ∃ E : Set (MvPolynomial (Fin n × Fin n) K), ∀ g, g ∈ G ↔ ∀ p ∈ E, eval (fun ij => g.val ij.1 ij.2) p = 0
end OMA.P_mo_263319_R1_H2_R1_H2.KacAlg

namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
abbrev KacMatrixGroup (K : Type*) [Field K] (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) K

theorem matrix_pow_dimension_eq_zero_of_nilpotent {K : Type} [Field K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N) : N ^ n = 0 := by
  let e := (Matrix.toLinAlgEquiv' :
    Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
  have hc := (hN.map e).charpoly_eq_X_pow_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hc
  have h := LinearMap.aeval_self_charpoly (e N)
  rw [hc, map_pow, Polynomial.aeval_X] at h
  exact e.injective (by simpa only [map_pow, map_zero] using h)

noncomputable def binomialPolynomial (K : Type) [Field K] (j : ℕ) : Polynomial K :=
  Polynomial.C ((j.factorial : K)⁻¹) * descPochhammer K j

theorem binomialPolynomial_eval_natCast {K : Type} [Field K] (m j : ℕ)
    (hj : (j.factorial : K) ≠ 0) : (binomialPolynomial K j).eval (m : K) = (m.choose j : K) := by
  simp only [binomialPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]

theorem binomialPolynomial_natDegree_le (K : Type) [Field K] (j : ℕ) :
    (binomialPolynomial K j).natDegree ≤ j := by
  simpa only [binomialPolynomial, Polynomial.natDegree_C, descPochhammer_natDegree, zero_add] using
    (Polynomial.natDegree_mul_le (p := Polynomial.C ((j.factorial : K)⁻¹))
      (q := descPochhammer K j))

noncomputable def unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) (Polynomial K) :=
  fun i l => ∑ j ∈ Finset.range (n + 1), binomialPolynomial K j * Polynomial.C ((N ^ j) i l)

theorem unipotentPathEntries_natDegree_le {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (i l : Fin n) :
    (unipotentPathEntries N i l).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have h := Polynomial.natDegree_mul_le (p := binomialPolynomial K j)
    (q := Polynomial.C ((N ^ j) i l))
  exact (h.trans (by simpa using binomialPolynomial_natDegree_le K j)).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

theorem eval_unipotentPathEntries {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (t : K) :
    (unipotentPathEntries N).map (Polynomial.eval t) =
      ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval t • N ^ j := by
  ext i l
  simp [unipotentPathEntries, Polynomial.eval_finsetSum, Matrix.sum_apply]

theorem eval_unipotentPathEntries_natCast {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : N ^ n = 0)
    (hfac : ∀ j ≤ n, (j.factorial : K) ≠ 0) (m : ℕ) :
    (unipotentPathEntries N).map (Polynomial.eval (m : K)) = (N + 1) ^ m := by
  rw [eval_unipotentPathEntries, (Commute.one_right N).add_pow]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (m.choose j : K) • N ^ j
  have hleft : ∑ j ∈ Finset.range (n + 1), (binomialPolynomial K j).eval (m : K) • N ^ j =
      ∑ j ∈ Finset.range (n + 1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [binomialPolynomial_eval_natCast m j (hfac j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
  have hright : ∑ j ∈ Finset.range (m + 1), N ^ j * (1 : Matrix (Fin n) (Fin n) K) ^ (m - j) *
        (m.choose j : Matrix (Fin n) (Fin n) K) = ∑ j ∈ Finset.range (m + 1), f j := by
    simp only [f, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [hleft, hright]
  let L := Finset.range (max m n + 1)
  have hn : ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right m n))) fun j _ hj => ?_
    have hn' : n < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, pow_eq_zero_of_le hn'.le hN]
  have hm : ∑ j ∈ Finset.range (m + 1), f j = ∑ j ∈ L, f j := by
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left m n))) fun j _ hj => ?_
    have hm' : m < j := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hj
    simp [f, Nat.choose_eq_zero_of_lt hm']
  exact hn.trans hm.symm

theorem eval_unipotentPathEntries_sub_one_nilpotent {K : Type} [Field K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (hN : IsNilpotent N) (t : K) :
    IsNilpotent ((unipotentPathEntries N).map (Polynomial.eval t) - 1) := by
  rw [eval_unipotentPathEntries, Finset.sum_range_succ']
  have hzero : (binomialPolynomial K 0).eval t = 1 := by simp [binomialPolynomial]
  rw [hzero, pow_zero, one_smul, add_sub_cancel_right]
  let f (j : ℕ) : Matrix (Fin n) (Fin n) K := (binomialPolynomial K (j + 1)).eval t • N ^ j
  have hsum : ∑ j ∈ Finset.range n, (binomialPolynomial K (j + 1)).eval t • N ^ (j + 1) =
      (∑ j ∈ Finset.range n, f j) * N := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [f, smul_mul_assoc, pow_succ]
  rw [hsum]
  have hc : Commute N (∑ j ∈ Finset.range n, f j) := by
    apply Commute.sum_right
    intro j _
    simp only [f, Algebra.smul_def]
    have hc' : Commute (algebraMap K (Matrix (Fin n) (Fin n) K)
        ((binomialPolynomial K (j + 1)).eval t)) N :=
      Algebra.commutes _ _
    exact hc'.symm.mul_right ((Commute.refl N).pow_right j)
  obtain ⟨m, hm⟩ := hN
  exact ⟨m, by rw [hc.symm.mul_pow, hm, mul_zero]⟩

theorem natDegree_eval₂_le {ι S K : Type*} [CommSemiring S] [CommSemiring K]
    (c : S →+* Polynomial K) (hc : ∀ a, (c a).natDegree = 0)
    (f : ι → Polynomial K) (p : MvPolynomial ι S) {D : ℕ}
    (hf : ∀ i, (f i).natDegree ≤ D) :
    (MvPolynomial.eval₂ c f p).natDegree ≤ p.totalDegree * D := by
  rw [MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [hc, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ i ∈ s.support, (f i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i * D :=
      Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left _ (hf i))
    _ = (s.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

theorem eval_substitute_univariate {ι K : Type*} [Field K]
    (f : ι → Polynomial K) (p : MvPolynomial ι K) (t : K) :
    (MvPolynomial.eval₂ Polynomial.C f p).eval t =
      MvPolynomial.eval (fun i => (f i).eval t) p := by
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext x; simp
  rw [hc]
  rfl

theorem univariate_eq_zero_of_eval_range {K : Type} [Field K] {D : ℕ}
    (hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic D))
    (p : Polynomial K) (hp : p.natDegree ≤ D)
    (h : ∀ m ≤ D, p.eval (m : K) = 0) : p = 0 := by
  classical
  by_contra hne
  let T := (Finset.range (D + 1)).image fun m : ℕ => (m : K)
  have hcard : T.card = D + 1 := by
    dsimp [T]
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact hcast.mono (fun m hm => Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  have hroots : T.val ⊆ p.roots := by
    intro t ht
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr ht)
    exact (Polynomial.mem_roots hne).mpr (h m (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
  have hd := Polynomial.card_le_degree_of_subset_roots hroots
  omega

theorem exists_polynomial_path_of_unipotent {K : Type} [Field K] {p n D : ℕ} [CharP K p]
    (hp : p = 0 ∨ (D + 1) * n < p)
    {G : Subgroup (KacMatrixGroup K n)}
    (S : Set (MvPolynomial (Fin n × Fin n) K))
    (hG : ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun i => (g : Matrix (Fin n) (Fin n) K) i.1 i.2) f = 0)
    (hD : ∀ f ∈ S, f.totalDegree ≤ D)
    {g : KacMatrixGroup K n} (hg : g ∈ G)
    (hu : IsNilpotent ((g : Matrix (Fin n) (Fin n) K) - 1)) :
    ∃ (A : Matrix (Fin n) (Fin n) (Polynomial K)) (γ : K → G),
      γ 0 = 1 ∧ (γ 1 : KacMatrixGroup K n) = g ∧
      ∀ t, ((γ t : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) =
        A.map (Polynomial.eval t) := by
  let N : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) - 1
  let A := unipotentPathEntries N
  have hcast : Set.InjOn (fun m : ℕ => (m : K)) (Set.Iic ((D + 1) * n)) := by
    rcases hp with rfl | hp
    · let := CharP.charP_to_charZero K
      exact Nat.cast_injective.injOn
    · exact (CharP.natCast_injOn_Iio K p).mono fun _ hm => lt_of_le_of_lt hm hp
  have hn : n ≤ (D + 1) * n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hfac (j : ℕ) (hj : j ≤ n) : (j.factorial : K) ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine mul_ne_zero ?_ (ih (Nat.le_of_succ_le hj))
      intro hz
      have h := hcast (hj.trans hn) (Nat.zero_le _) (by simpa using hz)
      omega
  have hpow (m : ℕ) : A.map (Polynomial.eval (m : K)) =
      ((g ^ m : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K) := by
    rw [eval_unipotentPathEntries_natCast N (matrix_pow_dimension_eq_zero_of_nilpotent hu) hfac,
      show N + 1 = (g : Matrix (Fin n) (Fin n) K) from sub_add_cancel _ _, Units.val_pow_eq_pow_val]
  let lift (t : K) : KacMatrixGroup K n :=
    (show IsUnit (A.map (Polynomial.eval t)) from by
      have h := (eval_unipotentPathEntries_sub_one_nilpotent N hu t).isUnit_add_one
      simpa only [sub_add_cancel] using h).unit
  have hval (t : K) : (lift t : Matrix (Fin n) (Fin n) K) = A.map (Polynomial.eval t) :=
    IsUnit.unit_spec _
  have hin (t : K) : lift t ∈ G := by
    apply (hG _).mpr
    intro f hf
    rw [hval]
    let q := MvPolynomial.eval₂ Polynomial.C (fun i => A i.1 i.2) f
    have hq_eval (u : K) : q.eval u =
        MvPolynomial.eval (fun i => (A.map (Polynomial.eval u)) i.1 i.2) f := by
      exact eval_substitute_univariate (fun i : Fin n × Fin n => A i.1 i.2) f u
    have hq : q.natDegree ≤ (D + 1) * n :=
      (natDegree_eval₂_le Polynomial.C Polynomial.natDegree_C (fun i : Fin n × Fin n => A i.1 i.2) f
        (fun i => unipotentPathEntries_natDegree_le N i.1 i.2)).trans
        (Nat.mul_le_mul_right n ((hD f hf).trans (Nat.le_succ D)))
    have hzero : q = 0 := by
      apply univariate_eq_zero_of_eval_range hcast q hq
      intro m _
      rw [hq_eval, hpow m]
      exact (hG _).mp (G.pow_mem hg m) f hf
    rw [← hq_eval, hzero, Polynomial.eval_zero]
  refine ⟨A, fun t => ⟨lift t, hin t⟩, ?_, ?_, hval⟩
  · apply Subtype.ext
    apply Units.ext
    rw [hval, ← Nat.cast_zero, hpow 0, pow_zero]
    rfl
  · apply Units.ext
    rw [hval, ← Nat.cast_one, hpow 1, pow_one]

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula
section RingFormulas
open FirstOrder.Ring
abbrev MatrixIndices (n : ℕ) := Fin n × Fin n

def HasEquationsOfDegree {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) (D : ℕ) : Prop :=
  ∃ S : Finset (MvPolynomial (MatrixIndices n) K), (∀ f ∈ S, f.totalDegree ≤ D) ∧
    ∀ g : KacMatrixGroup K n, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval (fun p => (g : Matrix (Fin n) (Fin n) K) p.1 p.2) f = 0

end RingFormulas
open scoped Cardinal
theorem ringKrullDim_quotient_inf {R : Type*} [CommRing R] (I J : Ideal R) :
    ringKrullDim (R ⧸ (I ⊓ J)) = max (ringKrullDim (R ⧸ I)) (ringKrullDim (R ⧸ J)) := by
  refine le_antisymm ?_ (max_le
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_left))
    (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective inf_le_right)))
  rw [ringKrullDim_quotient]; refine iSup_le fun l => ?_
  rcases (l 0).1.isPrime.inf_le.mp (l 0).2 with hI | hJ
  · rw [ringKrullDim_quotient I]
    let l' : LTSeries {p : PrimeSpectrum R | I ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hI.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_left _ _)
  · rw [ringKrullDim_quotient J]
    let l' : LTSeries {p : PrimeSpectrum R | J ≤ p.asIdeal} :=
      ⟨l.length, fun k => ⟨(l k).1, hJ.trans (l.monotone (Fin.zero_le k))⟩, fun k => l.step k⟩
    exact le_trans (Order.LTSeries.length_le_krullDim l') (le_max_right _ _)

open MvPolynomial in
abbrev AffineCoordinateRing {K ι : Type} [Field K] (S : Set (ι → K)) :=
  MvPolynomial ι K ⧸ vanishingIdeal K S

open MvPolynomial in
theorem affineCoordinateRing_dim_union {K ι : Type} [Field K] (S T : Set (ι → K)) :
    ringKrullDim (AffineCoordinateRing (S ∪ T)) =
      max (ringKrullDim (AffineCoordinateRing S)) (ringKrullDim (AffineCoordinateRing T)) := by
  have h : vanishingIdeal K (S ∪ T) = vanishingIdeal K S ⊓ vanishingIdeal K T := by
    ext f
    simp only [mem_vanishingIdeal_iff, Ideal.mem_inf, Set.mem_union]
    grind
  unfold AffineCoordinateRing
  rw [h, ringKrullDim_quotient_inf]

open MvPolynomial in
theorem affineCoordinateRing_dim_empty {K ι : Type} [Field K] :
    ringKrullDim (AffineCoordinateRing (∅ : Set (ι → K))) = ⊥ := by
  unfold AffineCoordinateRing
  rw [vanishingIdeal_empty]
  let : Subsingleton (MvPolynomial ι K ⧸ (⊤ : Ideal (MvPolynomial ι K))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact ringKrullDim_eq_bot_of_subsingleton

theorem affineCoordinateRing_dim_le_of_finset_cover {K ι J : Type} [Field K]
    (I : Finset J) (S : J → Set (ι → K)) (d : WithBot ℕ∞)
    (h : ∀ i ∈ I, ringKrullDim (AffineCoordinateRing (S i)) ≤ d) :
    ringKrullDim (AffineCoordinateRing (⋃ i ∈ I, S i)) ≤ d := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset J), S i) = ∅ by ext; simp, affineCoordinateRing_dim_empty]
    exact bot_le
  | @insert i I hi ih =>
    rw [Finset.set_biUnion_insert, affineCoordinateRing_dim_union]
    exact max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial OMA.P_mo_263319_R1_H2_R1_H2.KacAlg
open scoped Cardinal
theorem integral_dimension {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro a b h
    exact Ideal.IsIntegral.comap_lt_comap (R := R) (I := a.asIdeal) (J := b.asIdeal) h
  · apply iSup_le
    intro l
    let Q := Classical.choice (Ideal.nonempty_primesOver (S := S) l.head.asIdeal)
    obtain ⟨L, hl, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q.val
    exact le_sSup ⟨L, congrArg (fun k : ℕ => (k : WithBot ℕ∞)) hl⟩

theorem exists_dimension_eq_trdeg {K A : Type} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) ∧ Algebra.trdeg K A = (d : Cardinal) := by
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin d) K
  algebraize [g.toRingHom]
  let : Algebra.IsIntegral P A := ⟨hint⟩
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hinj
  have hb := (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp (A := A)
  refine ⟨d, ?_, ?_⟩
  · rw [integral_dimension (R := P), MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp [ringKrullDim_eq_zero_of_field]
  · simpa using hb.cardinalMk_eq_trdeg.symm

theorem coordinate_transcendence_basis {ι K : Type} [Finite ι] [Field K]
    (I : Ideal (MvPolynomial ι K)) [I.IsPrime] :
    ∃ d : ℕ, ∃ j : Fin d → ι,
      AlgebraicIndependent K (fun a => Ideal.Quotient.mk I (MvPolynomial.X (j a))) ∧
      Algebra.trdeg K (MvPolynomial ι K ⧸ I) = (d : Cardinal) := by
  classical
  let A := MvPolynomial ι K ⧸ I
  let x : ι → A := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hx : MvPolynomial.aeval x = Ideal.Quotient.mkₐ K I := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X]
    rfl
  have hg : Algebra.adjoin K (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, hx]
    exact (AlgHom.range_eq_top _).mpr Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) A := by
    rw [hg]
    constructor
    intro a
    exact isAlgebraic_algebraMap (R := (⊤ : Subalgebra K A)) ⟨a, trivial⟩
  obtain ⟨t, ht, htb⟩ := exists_isTranscendenceBasis_subset (R := K) (A := A) (Set.range x)
  have htfin : t.Finite := (Set.finite_range x).subset ht
  let : Fintype t := htfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  choose j hj using fun a : Fin (Fintype.card t) => ht (e a).property
  refine ⟨Fintype.card t, j, ?_, ?_⟩
  · have hi := htb.1.comp e e.injective
    simpa only [Function.comp_def, ← hj] using hi
  · rw [← htb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]

theorem ringKrullDim_quotient_ge_iff_minimalPrime {R : Type} [CommRing R]
    (I : Ideal R) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) ↔
      ∃ P ∈ I.minimalPrimes, (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  constructor
  · rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    rintro ⟨l, hl⟩
    have := (l 0).1.isPrime
    obtain ⟨P, hP, hP0⟩ := Ideal.exists_minimalPrimes_le (l 0).2
    refine ⟨P, hP, ?_⟩
    rw [ringKrullDim_quotient, Order.le_krullDim_iff]
    exact ⟨⟨l.length,
      fun i => ⟨(l i).1, hP0.trans (l.monotone (Fin.zero_le i))⟩, l.step⟩, hl⟩
  · rintro ⟨P, hP, hd⟩
    exact hd.trans (ringKrullDim_le_of_surjective _
      (Ideal.Quotient.factor_surjective hP.1.2))

theorem isRadical_vanishingIdeal {K ι : Type} [Field K]
    (S : Set (ι → K)) : (vanishingIdeal K S).IsRadical := by
  intro f hf
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hf
  apply mem_vanishingIdeal_iff.mpr
  intro x hx
  have h := mem_vanishingIdeal_iff.mp hm x hx
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

theorem quotient_rename_eq_aeval {K ι : Type} [Field K] {d : ℕ}
    (P : Ideal (MvPolynomial ι K)) (j : Fin d → ι) :
    (Ideal.Quotient.mkₐ K P).comp (rename j) =
      aeval (fun i => Ideal.Quotient.mk P (X (j i))) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]

theorem affineCoordinateRing_dim_ge_iff_dense_coordinate_projection
    {K ι : Type} [Field K] [Finite ι] {d : ℕ}
    (S : Set (ι → K)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K S) ↔
      ∃ j : Fin d → ι,
        vanishingIdeal K ((fun x : ι → K => x ∘ j) '' S) = ⊥ := by
  classical
  let I := vanishingIdeal K S
  have hdense (j : Fin d → ι) :
      vanishingIdeal K ((fun x : ι → K => x ∘ j) '' S) =
        Ideal.comap (rename j).toRingHom I := by
    ext f
    change f ∈ vanishingIdeal K _ ↔ rename j f ∈ vanishingIdeal K S
    simp [mem_vanishingIdeal_iff, eval_rename]
  change (d : WithBot ℕ∞) ≤ ringKrullDim (_ ⧸ I) ↔ _
  simp only [hdense]
  rw [ringKrullDim_quotient_ge_iff_minimalPrime]
  constructor
  · rintro ⟨P, hP, hdim⟩
    let : P.IsPrime := hP.1.1
    obtain ⟨e, j, hj, ht⟩ := coordinate_transcendence_basis P
    obtain ⟨f, hf, hftr⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial ι K ⧸ P)
    have hef : e = f := by exact_mod_cast ht.symm.trans hftr
    subst f
    have hde : d ≤ e := by rw [hf] at hdim; exact_mod_cast hdim
    let j' := j ∘ Fin.castLE hde
    have hj' := hj.comp (Fin.castLE hde) (Fin.castLE_injective hde)
    refine ⟨j', eq_bot_iff.mpr fun p hp => ?_⟩
    change rename j' p ∈ I at hp
    have hz : aeval (fun i => Ideal.Quotient.mk P (X (j' i))) p = 0 := by
      rw [← quotient_rename_eq_aeval]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.2 hp)
    exact Ideal.mem_bot.mpr (hj' (hz.trans (map_zero _).symm))
  · rintro ⟨j, hj⟩
    have hP : ∃ P ∈ I.minimalPrimes, Ideal.comap (rename j).toRingHom P = ⊥ := by
      by_contra! h
      let t := I.minimalPrimes
      let : Fintype t := I.finite_minimalPrimes_of_isNoetherianRing.fintype
      have hex (P : t) : ∃ p : MvPolynomial (Fin d) K,
          p ≠ 0 ∧ rename j p ∈ P.val := by
        have h' := h P.val P.property
        obtain ⟨p, hmem, hn⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr h')
        exact ⟨p, fun hz => hn (hz ▸ Ideal.zero_mem _), hmem⟩
      choose p hp using hex
      let f := ∏ P : t, p P
      have hmem : rename j f ∈ I := by
        have hr : sInf I.minimalPrimes = I :=
          I.sInf_minimalPrimes.trans (isRadical_vanishingIdeal S).radical
        rw [← hr, Submodule.mem_sInf]
        intro P hP
        let Q : Ideal (MvPolynomial ι K) := P
        have hQ : Q ∈ I.minimalPrimes := hP
        change rename j f ∈ Q
        rw [map_prod]
        let : Q.IsPrime := hQ.1.1
        exact Ideal.IsPrime.prod_mem_iff.mpr
          ⟨⟨Q, hQ⟩, Finset.mem_univ _, (hp ⟨Q, hQ⟩).2⟩
      have hzero : f ∈ Ideal.comap (rename j).toRingHom I := hmem
      rw [hj, Ideal.mem_bot] at hzero
      exact (Finset.prod_ne_zero_iff.mpr fun P _ => (hp P).1) hzero
    obtain ⟨P, hP, hPj⟩ := hP
    let : P.IsPrime := hP.1.1
    refine ⟨P, hP, ?_⟩
    have hAI : AlgebraicIndependent K (fun i => Ideal.Quotient.mk P (X (j i))) := by
      rw [algebraicIndependent_iff, ← quotient_rename_eq_aeval]
      intro p hp
      have hmem : rename j p ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hp
      change p ∈ Ideal.comap (rename j).toRingHom P at hmem
      rwa [hPj, Ideal.mem_bot] at hmem
    obtain ⟨e, he, ht⟩ := exists_dimension_eq_trdeg (K := K)
      (A := MvPolynomial ι K ⧸ P)
    have hde := hAI.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin, ht] at hde
    rw [he]
    exact_mod_cast hde

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
theorem exists_scheme_lift_of_mem_range {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ Y)
    {S : Set X} (hS : IsLocallyClosed S) (hp : p (IsLocalRing.closedPoint K) ∈ f '' S) :
    ∃ q : Spec (.of K) ⟶ X, q ≫ f = p ∧ q (IsLocalRing.closedPoint K) ∈ S := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨z, hzx, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := p) x
    (IsLocalRing.closedPoint K) hxp
  let a := pullback.fst f p
  let b := pullback.snd f p
  let : JacobsonSpace ↥(pullback f p : Scheme) := LocallyOfFiniteType.jacobsonSpace b
  obtain ⟨y, hyS, hy⟩ := nonempty_inter_closedPoints (Z := a ⁻¹' S)
    ⟨z, Set.mem_preimage.mpr (hzx.symm ▸ hx)⟩ (hS.preimage a.continuous)
  have hyc : IsClosed {y} := mem_closedPoints_iff.mp hy
  refine ⟨pointOfClosedPoint b y hyc ≫ a, ?_, ?_⟩
  · dsimp only [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · let t : ↥(Spec (.of K)) := IsLocalRing.closedPoint K
    exact ((pointOfClosedPoint b y hyc).comp_apply a t).symm ▸
      (pointOfClosedPoint_apply b y hyc t).symm ▸ hyS

theorem exists_ring_lift_of_comap_eq {R S K : Type} [CommRing R] [CommRing S]
    [Field K] [IsAlgClosed K] (f : R →+* S) (hf : f.FiniteType) (e : R →+* K)
    {T : Set (PrimeSpectrum S)} (hT : Topology.IsConstructible T)
    (he : PrimeSpectrum.comap e (IsLocalRing.closedPoint K) ∈ PrimeSpectrum.comap f '' T) :
    ∃ g : S →+* K, g.comp f = e ∧ PrimeSpectrum.comap g (IsLocalRing.closedPoint K) ∈ T := by
  let F := Spec.map (CommRingCat.ofHom f)
  let E := Spec.map (CommRingCat.ofHom e)
  let : LocallyOfFiniteType F := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hf
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  obtain ⟨P, hP, hPeq⟩ := he
  obtain ⟨C, hC, hPC⟩ := Set.mem_iUnion₂.mp hP
  have hCclosed : IsLocallyClosed C.toSet :=
    (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed.inter
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl.isLocallyClosed
  obtain ⟨q, hq, hqC⟩ := exists_scheme_lift_of_mem_range F E hCclosed ⟨P, hPC, hPeq⟩
  let g := Spec.preimage q
  have hq' : Spec.map g = q := Spec.map_preimage q
  refine ⟨g.hom, ?_, Set.mem_iUnion₂.mpr ⟨C, hC, ?_⟩⟩
  · change (CommRingCat.ofHom f ≫ g).hom = (CommRingCat.ofHom e).hom
    congr 1
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hq']
    exact hq
  · change (Spec.map g) (IsLocalRing.closedPoint K) ∈ C.toSet
    rwa [hq']

theorem closedPoint_field_asIdeal (K : Type) [Field K] :
    (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal = ⊥ := by
  have h := (IsLocalRing.closedPoint K : PrimeSpectrum K).isPrime.ne_top
  rcases Ideal.eq_bot_or_top (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal with he | he
  · exact he
  · exact (h he).elim

end
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
open scoped BigOperators
noncomputable def affinePointEval {K ι : Type} [Field K] {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ S) : AffineCoordinateRing S →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ hp => hp x hx)

theorem affinePointEval_surjective {K ι : Type} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ S) : Function.Surjective (affinePointEval hx) :=
  fun z => ⟨algebraMap K (AffineCoordinateRing S) z, (affinePointEval hx).commutes z⟩

theorem exists_affinePoint_of_lift {K ι A : Type} [Field K] [CommRing A] [Algebra K A]
    {S : Set (ι → K)} (hS : ∃ J : Ideal (MvPolynomial ι K), S = zeroLocus K J)
    (φ : A →ₐ[K] AffineCoordinateRing S) (e : A →ₐ[K] K)
    (g : AffineCoordinateRing S →+* K) (hg : g.comp φ.toRingHom = e.toRingHom) :
    ∃ x ∈ S, ∀ f : MvPolynomial ι K, g (Ideal.Quotient.mkₐ K (vanishingIdeal K S) f) = eval x f := by
  let mk := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let x (i : ι) := g (mk (X i))
  have he : g.comp mk.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc := RingHom.congr_fun hg (algebraMap K A c)
      change g (φ (algebraMap K A c)) = e (algebraMap K A c) at hc
      rw [φ.commutes, e.commutes] at hc
      change g (algebraMap K (AffineCoordinateRing S) c) = c at hc
      change g (mk (C c)) = eval x (C c)
      rw [eval_C, show mk (C c) = algebraMap K (AffineCoordinateRing S) c from mk.commutes c, hc]
    · intro i
      change x i = eval x (X i)
      exact (eval_X _).symm
  have heval (f : MvPolynomial ι K) : g (mk f) = eval x f := RingHom.congr_fun he f
  refine ⟨x, ?_, heval⟩
  obtain ⟨I, hI⟩ := hS
  rw [hI]
  intro f hf
  have hv : f ∈ vanishingIdeal K S := fun z hz => (hI ▸ hz : z ∈ zeroLocus K I) f hf
  have h0 : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hv
  change eval x f = 0
  rw [← heval, h0, map_zero]

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
open scoped BigOperators
abbrev MatrixPairIndices (n : ℕ) := Bool × (Fin n × Fin n)

def matrixPairEntries {K : Type} [Field K] {n : ℕ}
    (g : KacMatrixGroup K n) : MatrixPairIndices n → K
  | (false, i, j) => (g : Matrix (Fin n) (Fin n) K) i j
  | (true, i, j) => g.inv i j

def matrixPairLocus {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : Set (MatrixPairIndices n → K) :=
  Set.range fun g : G => matrixPairEntries g.1

def pairMatrix {R : Type} {n : ℕ}
    (a : MatrixPairIndices n → R) (b : Bool) : Matrix (Fin n) (Fin n) R :=
  fun i j => a (b, i, j)

noncomputable def pairVariables (K : Type) [Field K] (n : ℕ) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
  fun i j => X (b, i, j)

theorem eval_pairVariables {K : Type} [Field K] {n : ℕ}
    (a : MatrixPairIndices n → K) (b : Bool) :
    (pairVariables K n b).map (eval a) = pairMatrix a b := by
  ext i j
  exact eval_X (b, i, j)

theorem eval_matrix_C {K ι m n : Type} [Field K]
    (x : ι → K) (A : Matrix m n K) : (A.map C).map (eval x) = A :=
  Matrix.ext fun i j => eval_C _

noncomputable def matrixPairVariablesAt {ι : Type} (K : Type) [Field K] (n : ℕ)
    (e : MatrixPairIndices n → ι) (b : Bool) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι K) := fun i j => X (e (b, i, j))

theorem eval_matrixPairVariablesAt {K ι : Type} [Field K] {n : ℕ}
    (e : MatrixPairIndices n → ι) (x : ι → K) (b : Bool) :
    (matrixPairVariablesAt K n e b).map (eval x) = pairMatrix (x ∘ e) b :=
  Matrix.ext fun i j => eval_X (e (b, i, j))

theorem matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : OMA.P_mo_263319_R1_H2_R1_H2.KacAlg.IsAlgebraicSubgroup K n G) :
    ∃ J : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K J := by
  classical
  obtain ⟨P, hP⟩ := hG
  let L := Set.range fun bi : MatrixPairIndices n =>
    (pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2
  let J := MvPolynomial.rename (fun i : Fin n × Fin n => (false, i)) '' P ∪ L
  refine ⟨Ideal.span J, ?_⟩
  rw [zeroLocus_span]
  ext a
  change a ∈ matrixPairLocus G ↔ ∀ p ∈ J, eval a p = 0
  have he (bi : MatrixPairIndices n) :
      eval a ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1) bi.2.1 bi.2.2) =
        (pairMatrix a bi.1 * pairMatrix a (!bi.1) - 1) bi.2.1 bi.2.2 := by
    change ((pairVariables K n bi.1 * pairVariables K n (!bi.1) - 1).map (eval a))
      bi.2.1 bi.2.2 = _
    rw [Matrix.map_sub, Matrix.map_mul, eval_pairVariables, eval_pairVariables,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact fun _ _ => map_sub (eval a) _ _
  constructor
  · rintro ⟨g, rfl⟩ p (hp | hp)
    · obtain ⟨r, hr, rfl⟩ := hp
      exact (eval_rename _ _ _).trans ((hP g.1).mp g.2 r hr)
    · obtain ⟨⟨b, i, j⟩, rfl⟩ := hp
      rw [he]
      cases b
      · change (g.1.val * g.1.inv - 1) i j = 0
        rw [g.1.val_inv, sub_self]
        rfl
      · change (g.1.inv * g.1.val - 1) i j = 0
        rw [g.1.inv_val, sub_self]
        rfl
  · intro h
    have hm (b : Bool) : pairMatrix a b * pairMatrix a (!b) = 1 := by
      apply sub_eq_zero.mp
      apply Matrix.ext
      intro i j
      refine (he (b, i, j)).symm.trans ?_
      exact h _ (Or.inr ⟨(b, i, j), rfl⟩)
    let g : KacMatrixGroup K n := ⟨pairMatrix a false, pairMatrix a true, hm false, hm true⟩
    have hg : g ∈ G := (hP g).mpr fun p hp => by
      have hh := h _ (Or.inl ⟨p, hp, rfl⟩)
      rwa [eval_rename] at hh
    refine ⟨⟨g, hg⟩, funext fun ⟨b, i, j⟩ => ?_⟩
    cases b <;> rfl

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open TopologicalSpace
theorem image_mem_irreducibleComponents_homeomorph {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    e '' C ∈ irreducibleComponents X := by
  apply image_mem_irreducibleComponents_of_isPreirreducible_fiber
    (f := e) e.continuous e.isOpenMap _ e.surjective hC
  intro x
  have he : e ⁻¹' {x} = {e.symm x} := by
    ext z
    exact e.toEquiv.eq_symm_apply.symm
  rw [he]
  exact isPreirreducible_singleton

theorem eq_irreducibleComponents_of_mem {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G]
    {C D : Set G} (hC : C ∈ irreducibleComponents G) (hD : D ∈ irreducibleComponents G)
    {x : G} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  obtain ⟨U, hU, ⟨y, hy⟩, hUC⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  let e := Homeomorph.mulLeft (y * x⁻¹)
  have he : e x = y := by change (y * x⁻¹) * x = y; simp
  have haux {E : Set G} (hE : E ∈ irreducibleComponents G) (hxE : x ∈ E) : e '' E = C := by
    have him := image_mem_irreducibleComponents_homeomorph e hE
    have hn : (e '' E ∩ U).Nonempty := ⟨y, ⟨x, hxE, he⟩, hy⟩
    have hsub : e '' E ⊆ closure (e '' E ∩ U) :=
      (isPreirreducible_iff_subset_closure_inter_open _).mp him.1.2 U hU hn
    have hsub' : e '' E ⊆ C := hsub.trans
      (closure_minimal (fun _ hz => hUC hz.2) (isClosed_of_mem_irreducibleComponents _ hC))
    exact hsub'.antisymm (him.2 hC.1 hsub')
  exact Set.image_injective.mpr e.injective ((haux hC hxC).trans (haux hD hxD).symm)

theorem exists_identityComponent_normal {G : Type*} [Group G] [TopologicalSpace G]
    [NoetherianSpace G] [SeparatelyContinuousMul G] :
    ∃ (N : Subgroup G), ∃ (_ : N.Normal), Finite (G ⧸ N) ∧ IsClosed (N : Set G) ∧
      IsIrreducible (N : Set G) ∧ (N : Set G) = connectedComponent (1 : G) := by
  classical
  let C := irreducibleComponent (1 : G)
  have hC : C ∈ irreducibleComponents G := irreducibleComponent_mem_irreducibleComponents 1
  have h1 : (1 : G) ∈ C := mem_irreducibleComponent
  have htranslate {g : G} (hg : g ∈ C) : (Homeomorph.mulLeft g) '' C = C :=
    eq_irreducibleComponents_of_mem (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show g ∈ (Homeomorph.mulLeft g) '' C from ⟨1, h1, mul_one g⟩) hg
  let N : Subgroup G :=
    { carrier := C
      one_mem' := h1
      mul_mem' := fun {g h} hg hh => htranslate hg ▸ ⟨h, hh, rfl⟩
      inv_mem' := by
        intro g hg
        have h : (1 : G) ∈ (Homeomorph.mulLeft g) '' C := (htranslate hg).symm ▸ h1
        obtain ⟨z, hz, he⟩ := h
        have hh : z = g⁻¹ := by
          change g * z = 1 at he
          calc
            z = g⁻¹ * (g * z) := by group
            _ = g⁻¹ := by rw [he, mul_one]
        exact hh ▸ hz }
  have hn : N.Normal := ⟨fun z hz g => by
    let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
    have hci : e '' C = C := eq_irreducibleComponents_of_mem
      (image_mem_irreducibleComponents_homeomorph _ hC) hC
      (show (1 : G) ∈ e '' C from ⟨1, h1, by change g * 1 * g⁻¹ = 1; simp⟩) h1
    change g * z * g⁻¹ ∈ C
    rw [← hci]
    exact ⟨z, hz, rfl⟩⟩
  let repr (D : irreducibleComponents G) := (D.property.1.nonempty).choose
  have hrepr (D : irreducibleComponents G) : repr D ∈ D.1 :=
    (D.property.1.nonempty).choose_spec
  let : Finite (irreducibleComponents G) := NoetherianSpace.finite_irreducibleComponents
  have hfin : Finite (G ⧸ N) := Finite.of_surjective
    (fun D : irreducibleComponents G => QuotientGroup.mk (repr D)) (by
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let D : irreducibleComponents G :=
        ⟨irreducibleComponent g, irreducibleComponent_mem_irreducibleComponents g⟩
      let e := Homeomorph.mulLeft (repr D)⁻¹
      have hci : e '' D.1 = C := eq_irreducibleComponents_of_mem
        (image_mem_irreducibleComponents_homeomorph _ D.property) hC
        (show (1 : G) ∈ e '' D.1 from ⟨repr D, hrepr D, inv_mul_cancel _⟩) h1
      refine ⟨D, QuotientGroup.eq.mpr ?_⟩
      change ((repr D)⁻¹ * g) ∈ C
      rw [← hci]
      exact ⟨g, mem_irreducibleComponent, rfl⟩)
  have hclosed := isClosed_of_mem_irreducibleComponents _ hC
  have hcompl : Cᶜ = ⋃₀ (irreducibleComponents G \ {C}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents x, ?_⟩,
        mem_irreducibleComponent⟩
      intro he
      exact hx (he ▸ mem_irreducibleComponent)
    · rintro ⟨D, ⟨hD, hne⟩, hxD⟩ hx
      exact hne (eq_irreducibleComponents_of_mem hD hC hxD hx)
  have hclopen : IsClopen C := ⟨hclosed, by
    apply isClosed_compl_iff.mp
    rw [hcompl, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1⟩
  refine ⟨N, hn, hfin, hclosed, hC.1, ?_⟩
  exact (hC.1.isConnected.subset_connectedComponent h1).antisymm (hclopen.connectedComponent_subset h1)

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
noncomputable def affineEvalPoint {K ι : Type} [Field K] (x : ι → K) :
    PrimeSpectrum (MvPolynomial ι K) :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

noncomputable abbrev matrixZariski {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : TopologicalSpace G :=
  TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) inferInstance

theorem matrixZariski_noetherian {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @TopologicalSpace.NoetherianSpace G (matrixZariski G) := by
  let : TopologicalSpace G := matrixZariski G
  exact (show Topology.IsInducing (fun g : G => affineEvalPoint (matrixPairEntries g.1)) from
    ⟨rfl⟩).noetherianSpace

theorem eval_bind₁_matrix {K ι : Type} [Field K] (a b : ι → K)
    (P : ι → MvPolynomial ι K) (hP : ∀ i, b i = eval a (P i)) (p : MvPolynomial ι K) :
    eval a (bind₁ P p) = eval b p := by
  have he : (aeval a).comp (bind₁ P) = aeval b := by
    ext i
    simp only [AlgHom.comp_apply, bind₁_X_right, aeval_X]
    exact (hP i).symm
  exact DFunLike.congr_fun he p

theorem continuous_matrixZariski_of_polynomials {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)} (f : G → H)
    (P : MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K)
    (hP : ∀ (g : G) i, matrixPairEntries (f g).1 i = eval (matrixPairEntries g.1) (P i)) :
    @Continuous G H (matrixZariski G) (matrixZariski H) f := by
  let a := fun g : G => affineEvalPoint (matrixPairEntries g.1)
  let b := fun h : H => affineEvalPoint (matrixPairEntries h.1)
  have he : b ∘ f = PrimeSpectrum.comap (bind₁ P).toRingHom ∘ a := by
    funext g
    apply PrimeSpectrum.ext
    ext p
    change eval (matrixPairEntries (f g).1) p = 0 ↔
      eval (matrixPairEntries g.1) (bind₁ P p) = 0
    rw [eval_bind₁_matrix _ _ P (hP g)]
  change @Continuous G H (TopologicalSpace.induced a _) (TopologicalSpace.induced b _) f
  rw [continuous_induced_rng, he]
  let : TopologicalSpace G := TopologicalSpace.induced a inferInstance
  have ha : Continuous a := continuous_induced_dom
  exact (PrimeSpectrum.continuous_comap _).comp ha

theorem matrixZariski_separatelyContinuousMul {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @SeparatelyContinuousMul G (matrixZariski G) _ := by
  let : TopologicalSpace G := matrixZariski G
  classical
  let constant (g : KacMatrixGroup K n) :=
    g.val.map (C : K →+* MvPolynomial (MatrixPairIndices n) K)
  have hconstant (g h : KacMatrixGroup K n) :
      (constant g).map (eval (matrixPairEntries h)) = g.val := by
    ext i j
    apply eval_C
  constructor
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => g * h) (fun bi =>
      (if bi.1 then pairVariables K n true * constant g.1⁻¹
        else constant g.1 * pairVariables K n false) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((constant g.1 * pairVariables K n false).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((pairVariables K n true * constant g.1⁻¹).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
  · intro g
    refine continuous_matrixZariski_of_polynomials (fun h => h * g) (fun bi =>
      (if bi.1 then constant g.1⁻¹ * pairVariables K n true
        else pairVariables K n false * constant g.1) bi.2.1 bi.2.2) ?_
    rintro h ⟨b, i, j⟩
    cases b
    · change _ = ((pairVariables K n false * constant g.1).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl
    · change _ = ((constant g.1⁻¹ * pairVariables K n true).map
        (eval (matrixPairEntries h.1))) i j
      rw [Matrix.map_mul, hconstant, eval_pairVariables]
      rfl

theorem matrixZariski_isClosed_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} {S : Set G} :
    @IsClosed G (matrixZariski G) S ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        S = {g | matrixPairEntries g.1 ∈ zeroLocus K I} := by
  let : TopologicalSpace G := matrixZariski G
  change @IsClosed G (TopologicalSpace.induced _ _) S ↔ _
  rw [isClosed_induced_iff]
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
    exact ⟨I, rfl⟩
  · rintro ⟨I, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), PrimeSpectrum.isClosed_zeroLocus _, rfl⟩

theorem matrixZariski_irreducible_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} {S : Set G} :
    @IsIrreducible G (matrixZariski G) S ↔
      (vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)).IsPrime := by
  let : TopologicalSpace G := matrixZariski G
  let I := vanishingIdeal K ((fun g : G => matrixPairEntries g.1) '' S)
  change IsIrreducible S ↔ I.IsPrime
  constructor
  · rintro ⟨hne, hirr⟩
    have hne' : I ≠ ⊤ := by
      obtain ⟨g, hg⟩ := hne
      intro he
      have hh : (1 : MvPolynomial (MatrixPairIndices n) K) ∈ I := he ▸ Submodule.mem_top
      exact one_ne_zero ((aeval (matrixPairEntries g.1)).map_one.symm.trans
        (hh _ ⟨g, hg, rfl⟩))
    refine ⟨hne', fun {p q} hpq => ?_⟩
    let A (p : MvPolynomial (MatrixPairIndices n) K) :=
      {g : G | aeval (matrixPairEntries g.1) p = 0}
    have hA (p : MvPolynomial (MatrixPairIndices n) K) : IsClosed (A p) :=
      matrixZariski_isClosed_iff.mpr ⟨Ideal.span {p}, by
        ext g
        simp [A, zeroLocus_span]⟩
    have hcover : S ⊆ A p ∪ A q := by
      intro g hg
      exact mul_eq_zero.mp (by simpa only [map_mul] using hpq _ ⟨g, hg, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hirr _ _ (hA p) (hA q) hcover with h | h
    · exact Or.inl (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
    · exact Or.inr (by rintro _ ⟨g, hg, rfl⟩; exact h hg)
  · intro hI
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    · by_contra hn
      dsimp only [I] at hI
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty, vanishingIdeal_empty] at hI
      exact hI.ne_top rfl
    · rintro A B hA hB hcover
      by_contra! h
      obtain ⟨g, hg, hgn⟩ := Set.not_subset.mp h.1
      obtain ⟨h', hh, hhn⟩ := Set.not_subset.mp h.2
      obtain ⟨JA, rfl⟩ := matrixZariski_isClosed_iff.mp hA
      obtain ⟨JB, rfl⟩ := matrixZariski_isClosed_iff.mp hB
      obtain ⟨p, hp, hn⟩ : ∃ p ∈ JA, aeval (matrixPairEntries g.1) p ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hgn
      obtain ⟨q, hq, hn'⟩ : ∃ q ∈ JB, aeval (matrixPairEntries h'.1) q ≠ 0 := by
        simpa only [Set.mem_ofPred_eq, mem_zeroLocus_iff, not_forall, exists_prop] using hhn
      have hpq : p * q ∈ I := by
        rintro _ ⟨z, hz, rfl⟩
        rcases hcover hz with hzA | hzB
        · rw [map_mul, show aeval (matrixPairEntries z.1) p = 0 from hzA p hp, zero_mul]
        · rw [map_mul, show aeval (matrixPairEntries z.1) q = 0 from hzB q hq, mul_zero]
      exact (hI.mem_or_mem hpq).elim (fun h => hn (h _ ⟨g, hg, rfl⟩))
        (fun h => hn' (h _ ⟨h', hh, rfl⟩))

set_option maxHeartbeats 600000 in
theorem exists_identityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧
      (N : Set G) = @connectedComponent G (matrixZariski G) 1 ∧
      (vanishingIdeal K (matrixPairLocus (N.map G.subtype))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (N.map G.subtype) = zeroLocus K I := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨N, hN, hf, hc, hi, he⟩ := exists_identityComponent_normal (G := G)
  have heq : matrixPairLocus (N.map G.subtype) =
      (fun g : G => matrixPairEntries g.1) '' (N : Set G) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨g, hg, hgb⟩ := b.property
      exact ⟨g, hg, congrArg matrixPairEntries hgb⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, ⟨g, hg, rfl⟩⟩, rfl⟩
  refine ⟨N, hN, hf, he, by rw [heq]; exact matrixZariski_irreducible_iff.mp hi, ?_⟩
  obtain ⟨I, hI⟩ := hG
  obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hc
  have hsup : zeroLocus K (I ⊔ J) = zeroLocus K I ∩ zeroLocus K J := by
    ext a
    simp only [mem_zeroLocus_iff, Set.mem_inter_iff]
    constructor
    · have hIle : I ≤ I ⊔ J := le_sup_left
      have hJle : J ≤ I ⊔ J := le_sup_right
      exact fun h => ⟨fun p hp => h p (hIle hp), fun p hp => h p (hJle hp)⟩
    · intro h p hp
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add, h.1 i hi, h.2 j hj, add_zero]
  refine ⟨I ⊔ J, ?_⟩
  rw [heq, hsup, ← hI]
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, rfl⟩, ?_⟩
    rw [hJ] at hg
    exact hg
  · rintro ⟨⟨g, rfl⟩, hg⟩
    refine ⟨g, ?_, rfl⟩
    rw [hJ]
    exact hg

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
theorem continuous_matrixZariski_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.map F g ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, hG g.1 g.2⟩) := by
  refine continuous_matrixZariski_of_polynomials _ (fun i => MvPolynomial.X i ^ q) ?_
  rintro g ⟨b, i, j⟩
  rw [map_pow, MvPolynomial.eval_X]
  cases b
  · exact hF _
  · change ((Matrix.GeneralLinearGroup.map F g.1)⁻¹).val i j = _
    rw [← map_inv]
    exact hF _

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
open scoped BigOperators
noncomputable def matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  ∑ l, (X (i, l) * C (a l j) - C (a i l) * X (l, j))

theorem totalDegree_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (matrixCommutatorEquation a i j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro l _
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

theorem eval_matrixCommutatorEquation {K : Type} [Field K] {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    eval (fun p => b p.1 p.2) (matrixCommutatorEquation a i j) =
      (b * a) i j - (a * b) i j := by
  simp [matrixCommutatorEquation, Matrix.mul_apply, Finset.sum_sub_distrib]

theorem hasEquationsOfDegree_inf_centralizer {K : Type} [Field K] {n D : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : HasEquationsOfDegree G D)
    (hD : 1 ≤ D) (A : Set (KacMatrixGroup K n)) :
    HasEquationsOfDegree (G ⊓ Subgroup.centralizer A) D := by
  classical
  obtain ⟨S, hS, hG⟩ := hG
  let E := (S : Set _) ∪ Set.range
    (fun p : A × Fin n × Fin n => matrixCommutatorEquation p.1.1.val p.2.1 p.2.2)
  have heq (g : KacMatrixGroup K n) : g ∈ G ⊓ Subgroup.centralizer A ↔
      ∀ f ∈ E, eval (fun p => g.val p.1 p.2) f = 0 := by
    change (g ∈ G ∧ g ∈ Subgroup.centralizer A) ↔ _
    rw [hG, Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨hg, hc⟩ f (hf | ⟨⟨a, i, j⟩, rfl⟩)
      · exact hg f hf
      · rw [eval_matrixCommutatorEquation, sub_eq_zero]
        exact congrArg (fun u : KacMatrixGroup K n => u.val i j) (hc a.1 a.2).symm
    · intro hg
      refine ⟨fun f hf => hg f (Or.inl hf), fun a ha => ?_⟩
      apply Units.ext
      ext i j
      symm
      simpa [eval_matrixCommutatorEquation, sub_eq_zero] using
        hg _ (Or.inr ⟨⟨⟨a, ha⟩, i, j⟩, rfl⟩)
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (Ideal.span E).fg_of_isNoetherianRing
  refine ⟨F, ?_, fun g => ?_⟩
  · intro f hf
    rcases hFE hf with hf | ⟨⟨a, i, j⟩, rfl⟩
    · exact hS f hf
    · exact (totalDegree_matrixCommutatorEquation a.1.val i j).trans hD
  · let ev := eval (fun p : Fin n × Fin n => g.val p.1 p.2)
    rw [heq]
    change E ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K)) ↔
      (F : Set _) ⊆ (↑(RingHom.ker ev) : Set (MvPolynomial (Fin n × Fin n) K))
    rw [← Ideal.span_le, ← Ideal.span_le]
    exact iff_of_eq (congrArg (fun I : Ideal _ => I ≤ (RingHom.ker ev : Ideal _)) hF)

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
noncomputable def matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : Subgroup G := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  exact Classical.choose (exists_identityComponent_normal (G := G))

noncomputable def matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    Subgroup (KacMatrixGroup K n) :=
  (matrixIdentityComponentSubgroup G).map G.subtype

theorem coe_matrixIdentityComponentSubgroup {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    (matrixIdentityComponentSubgroup G : Set G) = @connectedComponent G (matrixZariski G) 1 := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  obtain ⟨_, _, _, _, hN⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact hN

theorem mem_matrixIdentityComponent_iff {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    {g : KacMatrixGroup K n} :
    g ∈ matrixIdentityComponent G ↔
      ∃ x : G, x ∈ @connectedComponent G (matrixZariski G) 1 ∧ x.1 = g := by
  change (∃ x : G, x ∈ (matrixIdentityComponentSubgroup G : Set G) ∧ x.1 = g) ↔ _
  rw [coe_matrixIdentityComponentSubgroup]

theorem matrixIdentityComponent_le {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) : matrixIdentityComponent G ≤ G := by
  intro g hg
  obtain ⟨x, _, rfl⟩ := mem_matrixIdentityComponent_iff.mp hg
  exact x.2

theorem matrixZariski_isInducing_inclusion {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)} (h : G ≤ H) :
    @Topology.IsInducing G H (matrixZariski G) (matrixZariski H) (Subgroup.inclusion h) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  refine ⟨?_⟩
  change TopologicalSpace.induced (fun g : G => affineEvalPoint (matrixPairEntries g.1)) _ =
    TopologicalSpace.induced (Subgroup.inclusion h) (matrixZariski H)
  unfold matrixZariski
  exact (induced_compose (f := Subgroup.inclusion h)
    (g := fun g : H => affineEvalPoint (matrixPairEntries g.1))).symm

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open scoped BigOperators
def IsFixedSpaceProjection {R : Type*} [Ring R] (A : Set R) (e : R) : Prop :=
  (∀ a ∈ A, a * e = e ∧ e * a = e) ∧
  (∀ b : R, (∀ a ∈ A, a * b = b) → e * b = b) ∧
  (∀ b : R, (∀ a ∈ A, b * a = b) → b * e = b)

theorem IsFixedSpaceProjection.map {R S : Type*} [Ring R] [Ring S] {A : Set R} {e : R}
    (he : IsFixedSpaceProjection A e) (φ : R ≃+* S) : IsFixedSpaceProjection (φ '' A) (φ e) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨by rw [← map_mul, (he.1 a ha).1], by rw [← map_mul, (he.1 a ha).2]⟩
  · constructor
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.1 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩
    · intro b hb
      obtain ⟨c, rfl⟩ := φ.surjective b
      rw [← map_mul, he.2.2 c]
      intro a ha
      apply φ.injective
      simpa only [map_mul] using hb (φ a) ⟨a, ha, rfl⟩

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
theorem matrixIdentityComponent_matrixPair {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n))
    (hG : ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
      matrixPairLocus G = zeroLocus K I) :
    (vanishingIdeal K (matrixPairLocus (matrixIdentityComponent G))).IsPrime ∧
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K),
        matrixPairLocus (matrixIdentityComponent G) = zeroLocus K I := by
  obtain ⟨N, _, _, hN, hp, he⟩ := exists_identityComponent_matrixPair G hG
  have heq : matrixIdentityComponent G = N.map G.subtype := by
    ext g
    simp only [mem_matrixIdentityComponent_iff, Subgroup.mem_map, Subgroup.coe_subtype, ← hN]
    rfl
  rw [heq]
  exact ⟨hp, he⟩

theorem matrixIdentityComponent_normal_finite {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    ((matrixIdentityComponent G).subgroupOf G).Normal ∧
      Finite (G ⧸ (matrixIdentityComponent G).subgroupOf G) := by
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace.NoetherianSpace G := matrixZariski_noetherian G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  have he : (matrixIdentityComponent G).subgroupOf G = matrixIdentityComponentSubgroup G := by
    exact Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
  rw [he]
  obtain ⟨hn, hf, _, _, _⟩ := Classical.choose_spec (exists_identityComponent_normal (G := G))
  exact ⟨hn, hf⟩

theorem continuous_matrixZariski_twisted_frobenius {K : Type} [Field K] {n q : ℕ}
    (F : K →+* K) (hF : ∀ a : K, F a = a ^ q)
    (G : Subgroup (KacMatrixGroup K n))
    (j : KacMatrixGroup K n)
    (hG : ∀ g ∈ G, j * Matrix.GeneralLinearGroup.map F g * j⁻¹ ∈ G) :
    @Continuous G G (matrixZariski G) (matrixZariski G)
      (fun g => ⟨j * Matrix.GeneralLinearGroup.map F g.1 * j⁻¹, hG g.1 g.2⟩) := by
  let B : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace B := matrixZariski B
  let inh := matrixZariski_isInducing_inclusion (show G ≤ B from le_top)
  apply inh.continuous_iff.mpr
  let : SeparatelyContinuousMul B := matrixZariski_separatelyContinuousMul B
  let J : B := ⟨j, Subgroup.mem_top _⟩
  let F' : B → B := fun g => ⟨Matrix.GeneralLinearGroup.map F g.1, Subgroup.mem_top _⟩
  have hF' : Continuous F' := continuous_matrixZariski_frobenius F hF B
    (fun _ _ => Subgroup.mem_top _)
  exact (continuous_mul_const J⁻¹).comp ((continuous_const_mul J).comp (hF'.comp inh.continuous))

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
open scoped BigOperators
def diagonalMatrixUnits {K : Type} [Field K] {n : ℕ} :
    (Fin n → Kˣ) →* KacMatrixGroup K n where
  toFun d :=
    ⟨Matrix.diagonal (fun i => (d i).val), Matrix.diagonal (fun i => (d i).inv),
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).mul_inv,
      by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
        exact funext fun i => (d i).inv_mul⟩
  map_one' := Units.ext (by
    change Matrix.diagonal (fun _ => (1 : K)) = 1
    exact Matrix.diagonal_one)
  map_mul' d e := Units.ext (by
    change Matrix.diagonal (fun i => (d i * e i).val) =
      Matrix.diagonal (fun i => (d i).val) * Matrix.diagonal (fun i => (e i).val)
    rw [Matrix.diagonal_mul_diagonal]
    rfl)

def matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) : (Fin n → Kˣ) →*
    KacMatrixGroup K n :=
  (MulAut.conj P).toMonoidHom.comp diagonalMatrixUnits

theorem matrixDiagonalEmbedding_val {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (d : Fin n → Kˣ) :
    (matrixDiagonalEmbedding P d).val =
      P.val * Matrix.diagonal (fun i => (d i).val) * P.inv := rfl

theorem mem_matrixDiagonalEmbedding_range_iff {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) :
    g ∈ (matrixDiagonalEmbedding P).range ↔
      ∀ i j : Fin n, i ≠ j → (P⁻¹ * g * P).val i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    have hh : P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
      change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
      simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    intro i j hij
    rw [hh]
    exact Matrix.diagonal_apply_ne _ hij
  · intro h
    let B := P⁻¹ * g * P
    have hB : B.val = Matrix.diagonal (fun i => B.val i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]
    have hu : IsUnit (fun i => B.val i i) :=
      Matrix.isUnit_diagonal.mp (hB ▸ B.isUnit)
    let d (i : Fin n) : Kˣ := ((Pi.isUnit_iff.mp hu) i).unit
    have hd : diagonalMatrixUnits d = B := Units.ext (by
      change Matrix.diagonal (fun i => (d i).val) = B.val
      rw [hB]
      exact congrArg Matrix.diagonal (funext fun i => IsUnit.unit_spec ((Pi.isUnit_iff.mp hu) i)))
    refine ⟨d, ?_⟩
    change P * diagonalMatrixUnits d * P⁻¹ = g
    rw [hd]
    simp [B, mul_assoc]

def diagonalCharacter {K : Type} [Field K] {n : ℕ} (a : Fin n → ℤ) :
    (Fin n → Kˣ) →* Kˣ where
  toFun d := ∏ i, d i ^ a i
  map_one' := by simp
  map_mul' d e := by
    change ∏ i, (d i * e i) ^ a i = (∏ i, d i ^ a i) * ∏ i, e i ^ a i
    simp only [mul_zpow, Finset.prod_mul_distrib]

def diagonalCharacterMap {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : (Fin n → ℤ) →ₗ[ℤ] Additive (S → Kˣ) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (fun d : S => diagonalCharacter a d.1)
      map_zero' := by
        change (fun d : S => diagonalCharacter 0 d.1) = 1
        ext d
        simp [diagonalCharacter]
      map_add' := by
        intro a b
        change (fun d : S => diagonalCharacter (a + b) d.1) =
          (fun d : S => diagonalCharacter a d.1) * (fun d : S => diagonalCharacter b d.1)
        ext d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

def diagonalRelations {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (Fin n → Kˣ)) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker (diagonalCharacterMap S)

theorem mem_diagonalRelations_iff {K : Type} [Field K] {n : ℕ}
    {S : Subgroup (Fin n → Kˣ)} (a : Fin n → ℤ) :
    a ∈ diagonalRelations S ↔ ∀ d ∈ S, diagonalCharacter a d = 1 := by
  rw [diagonalRelations, LinearMap.mem_ker]
  change (fun d : S => diagonalCharacter a d.1) = 1 ↔ _
  constructor
  · intro h d hd
    exact congrFun h ⟨d, hd⟩
  · intro h
    funext d
    exact h d.1 d.2

theorem diagonalCharacter_single {K : Type} [Field K] {n : ℕ}
    (i : Fin n) (a : ℤ) (d : Fin n → Kˣ) : diagonalCharacter (Pi.single i a) d = d i ^ a := by
  change (∏ j, d j ^ ((Pi.single i a : Fin n → ℤ) j)) = d i ^ a
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

def diagonalCharacterAt {K : Type} [Field K] {n : ℕ} (d : Fin n → Kˣ) :
    (Fin n → ℤ) →ₗ[ℤ] Additive Kˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Additive.ofMul (diagonalCharacter a d)
      map_zero' := by
        change diagonalCharacter 0 d = 1
        simp [diagonalCharacter]
      map_add' := fun a b => by
        change diagonalCharacter (a + b) d = diagonalCharacter a d * diagonalCharacter b d
        simp [diagonalCharacter, zpow_add, Finset.prod_mul_distrib] }

theorem injective_monoidAlgebra_lift_of_injective_characters
    {K M X : Type*} [Field K] [Monoid M] [Monoid X]
    (χ : M →* (X → K))
    (hχ : ∀ a, ∃ f : X →* K, χ a = f)
    (hi : Function.Injective χ) :
    Function.Injective (MonoidAlgebra.lift K (X → K) M χ) := by
  classical
  choose f hf using hχ
  have hfi : Function.Injective f := by
    intro a b he
    apply hi
    rw [hf a, hf b, he]
  have hlin := (linearIndependent_monoidHom X K).comp f hfi
  have hb (a : M) : (MonoidAlgebra.lift K (X → K) M χ)
      (MonoidAlgebra.basis M K a) = (f a : X → K) := by
    change (MonoidAlgebra.lift K (X → K) M χ) (MonoidAlgebra.single a 1) = _
    rw [MonoidAlgebra.lift_single, one_smul, hf a]
  let b := MonoidAlgebra.basis M K
  have he : (MonoidAlgebra.lift K (X → K) M χ).toLinearMap =
      b.constr K (fun a => (f a : X → K)) := by
    apply b.ext
    intro a
    rw [Module.Basis.constr_basis, AlgHom.toLinearMap_apply]
    exact hb a
  change Function.Injective (MonoidAlgebra.lift K (X → K) M χ).toLinearMap
  rw [he]
  exact b.injective_constr_of_linearIndependent hlin

def MatrixZariskiClosed {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) : Prop :=
  @IsClosed _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n)))
    (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))

theorem mem_matrixDiagonalEmbedding_comap_iff_relations {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n)
    (T : Subgroup (KacMatrixGroup K n))
    (hT : MatrixZariskiClosed T)
    (d : Fin n → Kˣ) :
    matrixDiagonalEmbedding P d ∈ T ↔
      ∀ a ∈ diagonalRelations (T.comap (matrixDiagonalEmbedding P)), diagonalCharacter a d = 1 := by
  let S := T.comap (matrixDiagonalEmbedding P)
  constructor
  · intro hd a ha
    exact (mem_diagonalRelations_iff a).mp ha d hd
  · intro hd
    classical
    let L := diagonalRelations S
    let Q := Multiplicative ((Fin n → ℤ) ⧸ L)
    let q (a : Fin n → ℤ) : Q := Multiplicative.ofAdd (L.mkQ a)
    have hq : Function.Surjective q := Submodule.Quotient.mk_surjective L
    let u : Q →* (S → Kˣ) :=
      (L.liftQ (diagonalCharacterMap S) le_rfl).toAddMonoidHom.toMultiplicative
    have hu : Function.Injective u :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' L _ rfl)
    let χ : Q →* (S → K) :=
      { toFun := fun a t => (u a t).val
        map_one' := funext fun t => by simp [map_one]
        map_mul' := fun a b => funext fun t => by simp [map_mul] }
    have hinj : Function.Injective χ := fun a b h => hu (funext fun t =>
      Units.ext (congrFun h t))
    have hchars (a : Q) : ∃ f : S →* K, χ a = f := by
      obtain ⟨a, rfl⟩ := hq a
      exact ⟨(Units.coeHom K).comp ((diagonalCharacter a).comp S.subtype), rfl⟩
    let R := MonoidAlgebra K Q
    let ψ : R →ₐ[K] (S → K) := MonoidAlgebra.lift K (S → K) Q χ
    have hψ : Function.Injective ψ := injective_monoidAlgebra_lift_of_injective_characters χ hchars hinj
    have hd' : L ≤ LinearMap.ker (diagonalCharacterAt d) := fun a ha => hd a ha
    let θ : Q →* Kˣ := (L.liftQ (diagonalCharacterAt d) hd').toAddMonoidHom.toMultiplicative
    let ψd : R →ₐ[K] K := MonoidAlgebra.lift K K Q ((Units.coeHom K).comp θ)
    let coord (bi : MatrixPairIndices n) : R :=
      ∑ i, algebraMap K R (P.val bi.2.1 i * P.inv i bi.2.2) *
        MonoidAlgebra.of K Q (q (Pi.single i (if bi.1 then -1 else 1)))
    let φ : MvPolynomial (MatrixPairIndices n) K →ₐ[K] R := aeval coord
    have eval_phi {e : Fin n → Kˣ} (v : R →ₐ[K] K)
        (hv : ∀ a, v (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a e).val)
        (p : MvPolynomial (MatrixPairIndices n) K) :
        v (φ p) = eval (matrixPairEntries (matrixDiagonalEmbedding P e)) p := by
      have hh : v.comp φ = aeval (matrixPairEntries (matrixDiagonalEmbedding P e)) := by
        apply MvPolynomial.algHom_ext
        rintro ⟨b, i, j⟩
        simp only [AlgHom.comp_apply, φ, aeval_X, coord, map_sum, map_mul, AlgHom.commutes,
          hv, diagonalCharacter_single]
        have hInv : (matrixDiagonalEmbedding P e).inv =
            (matrixDiagonalEmbedding P (e⁻¹)).val := by rw [map_inv]; rfl
        cases b
        · simp only [Bool.false_eq_true, if_false, zpow_one, matrixPairEntries,
            matrixDiagonalEmbedding_val]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_diagonal]; simp; ring
        · simp only [if_true, zpow_neg_one, matrixPairEntries, hInv,
            matrixDiagonalEmbedding_val, Pi.inv_apply]
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_diagonal]; simp; ring
      exact DFunLike.congr_fun hh p
    have hψd (a : Fin n → ℤ) :
        ψd (MonoidAlgebra.of K Q (q a)) = (diagonalCharacter a d).val := by
      rw [MonoidAlgebra.lift_of]
      rfl
    have hψt (t : S) (a : Fin n → ℤ) :
        (Pi.evalAlgHom K (fun _ : S => K) t).comp ψ (MonoidAlgebra.of K Q (q a)) =
          (diagonalCharacter a t.1).val := by
      change ψ (MonoidAlgebra.of K Q (q a)) t = _
      rw [MonoidAlgebra.lift_of]
      rfl
    obtain ⟨J, hJ⟩ := matrixZariski_isClosed_iff.mp hT
    let D : (⊤ : Subgroup (KacMatrixGroup K n)) :=
      ⟨matrixDiagonalEmbedding P d, Subgroup.mem_top _⟩
    have hD : D ∈ T.subgroupOf ⊤ := by
      change D ∈ (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))
      rw [hJ]
      intro p hp
      change eval (matrixPairEntries (matrixDiagonalEmbedding P d)) p = 0
      have hz : ψ (φ p) = 0 := by
        funext t
        let A : (⊤ : Subgroup (KacMatrixGroup K n)) :=
          ⟨matrixDiagonalEmbedding P t.1, Subgroup.mem_top _⟩
        have hA : A ∈ T.subgroupOf ⊤ := t.2
        have hz' : matrixPairEntries A.1 ∈ zeroLocus K J := (Set.ext_iff.mp hJ A).mp hA
        exact (eval_phi _ (hψt t) p).trans (hz' p hp)
      rw [← eval_phi _ hψd p, hψ (hz.trans (map_zero ψ).symm), map_zero]
    exact hD

structure IsMatrixTorus {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) : Prop where
  closed : MatrixZariskiClosed T
  irreducible : @IsIrreducible T (matrixZariski T) Set.univ
  diagonal : ∃ P, T ≤ (matrixDiagonalEmbedding P).range

theorem matrixZariskiClosed_of_isAlgebraic {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)}
    (hG : OMA.P_mo_263319_R1_H2_R1_H2.KacAlg.IsAlgebraicSubgroup K n G) : MatrixZariskiClosed G := by
  obtain ⟨E, hE⟩ := hG
  let f (i : Fin n × Fin n) : MatrixPairIndices n := (false, i)
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span (rename f '' E), ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ G ↔ ∀ p ∈ rename f '' E, eval (matrixPairEntries g.1) p = 0
  rw [hE]
  simp only [Set.forall_mem_image, eval_rename]
  rfl

noncomputable def matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (b : Bool) (i j : Fin n) :
    MvPolynomial (MatrixPairIndices n) K :=
  let Xb : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun r s => X (b, r, s)
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    P.val.map C * Xb * P.inv.map C
  B i j

theorem eval_matrixConjEntryPolynomial {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) (b : Bool) (i j : Fin n) :
    eval (matrixPairEntries g) (matrixConjEntryPolynomial P b i j) =
      (P.val * (if b then g.inv else g.val) * P.inv) i j := by
  change ((P.val.map C * pairVariables K n b * P.inv.map C).map (eval (matrixPairEntries g))) i j = _
  rw [Matrix.map_mul, Matrix.map_mul, eval_pairVariables, eval_matrix_C, eval_matrix_C]
  cases b <;> rfl

theorem matrixZariskiClosed_matrixDiagonalEmbedding_range {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) :
    MatrixZariskiClosed (matrixDiagonalEmbedding P).range := by
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {p | ∃ i j : Fin n, i ≠ j ∧ p = matrixConjEntryPolynomial P⁻¹ false i j}, ?_⟩
  ext g
  rw [zeroLocus_span]
  change g.1 ∈ (matrixDiagonalEmbedding P).range ↔ _
  rw [mem_matrixDiagonalEmbedding_range_iff]
  constructor
  · intro h p hp
    obtain ⟨i, j, hij, rfl⟩ := hp
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).trans (h i j hij)
  · intro h i j hij
    exact (eval_matrixConjEntryPolynomial P⁻¹ g.1 false i j).symm.trans
      (h _ ⟨i, j, hij, rfl⟩)

theorem matrixDiagonalEmbedding_cancel_conj {K : Type} [Field K] {n : ℕ}
    (P : KacMatrixGroup K n) (d : Fin n → Kˣ) :
    P⁻¹ * matrixDiagonalEmbedding P d * P = diagonalMatrixUnits d := by
  change P⁻¹ * (P * diagonalMatrixUnits d * P⁻¹) * P = diagonalMatrixUnits d
  simp [mul_assoc]

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
theorem matrixZariski_irreducible_subgroupOf_top_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) :
    @IsIrreducible _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n)))
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) ↔
      @IsIrreducible T (matrixZariski T) Set.univ := by
  rw [matrixZariski_irreducible_iff, matrixZariski_irreducible_iff, Set.image_univ]
  have he : (fun g : (⊤ : Subgroup (KacMatrixGroup K n)) => matrixPairEntries g.1) ''
      (T.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) =
      matrixPairLocus T := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g.1, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨⟨g.1, Subgroup.mem_top _⟩, g.2, rfl⟩
  rw [he]
  rfl

theorem matrixZariski_irreducible_univ_iff {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n)) :
    @IsIrreducible T (matrixZariski T) Set.univ ↔
      (vanishingIdeal K (matrixPairLocus T)).IsPrime := by
  rw [matrixZariski_irreducible_iff, Set.image_univ]
  rfl

theorem matrixZariski_continuous_inv {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    @Continuous G G (matrixZariski G) (matrixZariski G) Inv.inv := by
  refine continuous_matrixZariski_of_polynomials Inv.inv (fun p => X (!p.1, p.2)) ?_
  rintro g ⟨b, i, j⟩
  rw [eval_X]
  cases b <;> rfl

noncomputable def matrixSubgroupClosureInTop {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    Subgroup (⊤ : Subgroup (KacMatrixGroup K n)) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  let A := S.subgroupOf G
  refine { (A.toSubmonoid.topologicalClosure) with inv_mem' := ?_ }
  intro g hg
  exact map_mem_closure (matrixZariski_continuous_inv G) hg (fun _ hx => A.inv_mem hx)

noncomputable def matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    Subgroup (KacMatrixGroup K n) :=
  (matrixSubgroupClosureInTop S).map (⊤ : Subgroup (KacMatrixGroup K n)).subtype

theorem matrixSubgroupClosure_subgroupOf_top {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    let G : Subgroup (KacMatrixGroup K n) := ⊤
    let : TopologicalSpace G := matrixZariski G
    (matrixSubgroupClosure S).subgroupOf G =
      (@closure G (matrixZariski G) (S.subgroupOf G : Set G)) := by
  intro G _
  change (((matrixSubgroupClosureInTop S).map G.subtype).comap G.subtype : Set G) = _
  rw [Subgroup.comap_map_eq_self_of_injective G.subtype_injective]
  rfl

theorem matrixZariskiClosed_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) :
    MatrixZariskiClosed (matrixSubgroupClosure S) := by
  dsimp only [MatrixZariskiClosed]
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact @isClosed_closure _ (matrixZariski (⊤ : Subgroup (KacMatrixGroup K n))) _

theorem le_matrixSubgroupClosure {K : Type} [Field K] {n : ℕ}
    (S : Subgroup (KacMatrixGroup K n)) : S ≤ matrixSubgroupClosure S := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G)
  rw [matrixSubgroupClosure_subgroupOf_top]
  exact subset_closure (show a ∈ (S.subgroupOf G : Set G) from hg)

theorem matrixSubgroupClosure_le {K : Type} [Field K] {n : ℕ}
    {S T : Subgroup (KacMatrixGroup K n)} (h : S ≤ T)
    (hT : MatrixZariskiClosed T) : matrixSubgroupClosure S ≤ T := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  intro g hg
  let a : G := ⟨g, Subgroup.mem_top _⟩
  change a ∈ (T.subgroupOf G : Set G)
  change a ∈ ((matrixSubgroupClosure S).subgroupOf G : Set G) at hg
  rw [matrixSubgroupClosure_subgroupOf_top] at hg
  have hST : (S.subgroupOf G : Set G) ⊆ (T.subgroupOf G : Set G) := fun _ hb => h hb
  exact closure_minimal hST hT hg

theorem matrixPairLocus_vanishingIdeal_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (KacMatrixGroup K n)} (hH : MatrixZariskiClosed H)
    (hlt : H < J) :
    vanishingIdeal K (matrixPairLocus J) < vanishingIdeal K (matrixPairLocus H) := by
  apply lt_of_le_not_ge
  · apply vanishingIdeal_anti_mono
    rintro - ⟨g, rfl⟩
    exact ⟨⟨g.1, hlt.le g.2⟩, rfl⟩
  · intro hn
    obtain ⟨I, hI⟩ := matrixZariski_isClosed_iff.mp hH
    apply hlt.not_ge
    intro g hg
    let a : (⊤ : Subgroup (KacMatrixGroup K n)) :=
      ⟨g, Subgroup.mem_top _⟩
    change a ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n)))
    rw [hI]
    intro f hf
    have hh : f ∈ vanishingIdeal K (matrixPairLocus H) := by
      rintro - ⟨b, rfl⟩
      let c : (⊤ : Subgroup (KacMatrixGroup K n)) :=
        ⟨b.1, Subgroup.mem_top _⟩
      have hb : c ∈ (H.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) := b.2
      rw [hI] at hb
      exact hb f hf
    exact (hn hh) _ ⟨⟨g, hg⟩, rfl⟩

def matrixSubgroupPrime {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K) :=
  ⟨vanishingIdeal K (matrixPairLocus T), (matrixZariski_irreducible_univ_iff T).mp hT⟩

noncomputable def matrixSubgroupCoheight {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) : ℕ :=
  (Order.coheight (matrixSubgroupPrime T hT)).toNat

theorem matrixSubgroupPrime_coheight_bound {K : Type} [Field K] {n : ℕ}
    (p : PrimeSpectrum (MvPolynomial (MatrixPairIndices n) K)) :
    Order.coheight p ≤ (Nat.card (MatrixPairIndices n) : ℕ∞) := by
  have hh := Order.coheight_le_krullDim p
  change ((Order.coheight p : ℕ∞) : WithBot ℕ∞) ≤
    ringKrullDim (MvPolynomial (MatrixPairIndices n) K) at hh
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at hh
  exact WithBot.coe_le_coe.mp hh

theorem matrixSubgroupCoheight_le {K : Type} [Field K] {n : ℕ}
    (T : Subgroup (KacMatrixGroup K n))
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    matrixSubgroupCoheight T hT ≤ Nat.card (MatrixPairIndices n) :=
  (ENat.toNat_le_toNat (matrixSubgroupPrime_coheight_bound (matrixSubgroupPrime T hT))
    (ENat.natCast_lt_top _).ne).trans_eq (ENat.toNat_natCast _)

theorem matrixSubgroupCoheight_lt_of_lt {K : Type} [Field K] {n : ℕ}
    {H J : Subgroup (KacMatrixGroup K n)} (hH : MatrixZariskiClosed H)
    (hH' : @IsIrreducible H (matrixZariski H) Set.univ)
    (hJ' : @IsIrreducible J (matrixZariski J) Set.univ) (hlt : H < J) :
    matrixSubgroupCoheight H hH' < matrixSubgroupCoheight J hJ' := by
  let p := matrixSubgroupPrime H hH'
  let q := matrixSubgroupPrime J hJ'
  have hp : Order.coheight p ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound p).trans_lt (ENat.natCast_lt_top _))
  have hq : Order.coheight q ≠ ⊤ := ne_of_lt
    ((matrixSubgroupPrime_coheight_bound q).trans_lt (ENat.natCast_lt_top _))
  have he : Order.coheight p < Order.coheight q :=
    Order.coheight_strictAnti (show q < p from matrixPairLocus_vanishingIdeal_lt_of_lt hH hlt) hp.lt_top
  change (Order.coheight p).toNat < (Order.coheight q).toNat
  rw [← ENat.natCast_lt_natCast, ENat.natCast_toNat hp, ENat.natCast_toNat hq]
  exact he

def IsMatrixMaximalTorus {K : Type} [Field K] {n : ℕ}
    (G T : Subgroup (KacMatrixGroup K n)) : Prop :=
  T ≤ G ∧ IsMatrixTorus T ∧ ∀ U ≤ G, IsMatrixTorus U → T ≤ U → U = T

theorem exists_matrixMaximalTorus_containing {K : Type} [Field K] {n : ℕ}
    {G S : Subgroup (KacMatrixGroup K n)}
    (hS : IsMatrixTorus S) (hle : S ≤ G) :
    ∃ T, IsMatrixMaximalTorus G T ∧ S ≤ T := by
  let X := {T : Subgroup (KacMatrixGroup K n) // S ≤ T ∧ T ≤ G ∧ IsMatrixTorus T}
  let d (T : X) := matrixSubgroupCoheight T.1 T.2.2.2.irreducible
  have hfinite : (d '' Set.univ).Finite := (Set.finite_Iic (Nat.card (MatrixPairIndices n))).subset (by
    rintro _ ⟨T, _, rfl⟩
    exact matrixSubgroupCoheight_le T.1 T.2.2.2.irreducible)
  obtain ⟨T, _, hT⟩ := Set.Finite.exists_maximalFor' d Set.univ hfinite
    ⟨⟨S, le_rfl, hle, hS⟩, Set.mem_univ _⟩
  refine ⟨T.1, ⟨T.2.2.1, T.2.2.2, ?_⟩, T.2.1⟩
  intro U hU hUt hTU
  by_contra hne
  let U' : X := ⟨U, T.2.1.trans hTU, hU, hUt⟩
  have hlt : d T < d U' := matrixSubgroupCoheight_lt_of_lt T.2.2.2.closed
    T.2.2.2.irreducible hUt.irreducible (lt_of_le_of_ne hTU (Ne.symm hne))
  exact (not_le_of_gt hlt) (hT (Set.mem_univ U') hlt.le)

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
open scoped Pointwise
theorem exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    {K I : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (g : I → KacMatrixGroup K n)
    (hss : ∀ i, Module.End.IsSemisimple ((g i).val.mulVecLin : Module.End K (Fin n → K)))
    (hc : ∀ i j, Commute (g i) (g j)) :
    ∃ P, ∀ i, g i ∈ (matrixDiagonalEmbedding P).range := by
  classical
  let f (i : I) : Module.End K (Fin n → K) := (g i).val.mulVecLin
  have hcomm : Pairwise fun i j => Commute (f i) (f j) := by
    intro i j _
    show (g i).val.mulVecLin ∘ₗ (g j).val.mulVecLin =
      (g j).val.mulVecLin ∘ₗ (g i).val.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin (congrArg Units.val (hc i j).eq)
  have heq (i : I) (a : K) : (f i).maxGenEigenspace a = (f i).eigenspace a :=
    (hss i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
  have htop : (⨆ a : I → K, ⨅ i, (f i).eigenspace (a i)) = ⊤ := by
    have hh := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f hcomm (fun i => Module.End.iSup_maxGenEigenspace_eq_top (f i))
    have hfun (a : I → K) : (fun i => (f i).maxGenEigenspace (a i)) =
      (fun i => (f i).eigenspace (a i)) := funext fun i => heq i (a i)
    simp_rw [hfun] at hh
    exact hh
  let S : Set (Fin n → K) := ⋃ a : I → K, ((⨅ i, (f i).eigenspace (a i)) : Submodule K (Fin n → K))
  have hS : Submodule.span K S = ⊤ := by
    rw [Submodule.span_iUnion]
    simpa only [Submodule.span_eq] using htop
  -- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/Diagonalizable/SimultaneousSimilarity.lean#L480
  obtain ⟨t, htS, htCard, htSpan, htLin⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
  rw [hS] at htCard htSpan
  have hcard : Fintype.card t = Fintype.card (Fin n) := by
    rw [Fintype.card_coe, htCard, finrank_top, Module.finrank_pi]
  let e : Fin n ≃ t := (Fintype.equivOfCardEq hcard).symm
  let v (j : Fin n) : Fin n → K := e j
  have hv : LinearIndependent K v := htLin.comp e e.injective
  have hvS : Set.range v = (t : Set (Fin n → K)) := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp [v]⟩⟩
  let b := Module.Basis.mk hv (by rw [hvS, htSpan])
  let b₀ := Pi.basisFun K (Fin n)
  let P : KacMatrixGroup K n :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip b₀⟩
  refine ⟨P, fun i => (mem_matrixDiagonalEmbedding_range_iff P (g i)).mpr ?_⟩
  intro j k hjk
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (htS (e k).2)
  have hek : (f i) (b k) = a i • b k := by
    simpa [b, v] using Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp ha i)
  have hcol : ∀ (u : Fin n), P.val.mulVec (Pi.single u 1) = b u := by
    intro u
    ext l
    rw [Matrix.mulVec_single_one]
    simp [P, b₀, Module.Basis.toMatrix_apply]
  have htest : (P⁻¹ * g i * P).val.mulVec (Pi.single k 1) = a i • Pi.single k 1 := by
    change (P.inv * (g i).val * P.val).mulVec _ = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
    change P.inv.mulVec (f i (b k)) = _
    rw [hek, Matrix.mulVec_smul, ← hcol, Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  have hh := congrFun htest j
  rw [Matrix.mulVec_single_one] at hh
  simpa [Pi.single_eq_of_ne hjk] using hh

open Module Polynomial in
theorem isSemisimple_of_iSup_eigenspace_eq_top {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] {f : End K V}
    (hf : ⨆ μ : K, f.eigenspace μ = ⊤) : f.IsSemisimple := by
  have hinv (μ : K) : f.eigenspace μ ∈ (Algebra.lsmul K K V f).invtSubmodule :=
    f.eigenspace_mem_invtSubmodule μ
  set e := AEval.mapSubmodule K V f
  have hss (μ : K) : IsSemisimpleModule K[X] (e ⟨f.eigenspace μ, hinv μ⟩) := by
    refine (AEval.restrict_equiv_mapSubmodule f _ (hinv μ)).isSemisimpleModule_iff.mp ?_
    have : End.IsSemisimple (f.restrict (f.mem_invtSubmodule_iff_forall_mem_of_mem.mp
        (f.eigenspace_mem_invtSubmodule μ))) := by
      rw [End.restrict_eigenspace, ← Module.algebraMap_end_eq_smul_id,
        ← End.isSemisimple_sub_algebraMap_iff (μ := μ), sub_self]
      exact End.isSemisimple_zero
    exact this
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' hss ?_
  rw [eq_top_iff, ← e.map_top, ← e.le_symm_apply, ← Subtype.coe_le_coe]
  exact hf.ge.trans <| iSup_le fun μ => Subtype.coe_le_coe.2 <| e.le_symm_apply.2 <|
    le_iSup (fun μ => e ⟨_, hinv μ⟩) μ

theorem isSemisimple_of_mem_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    (P g : KacMatrixGroup K n) (hg : g ∈ (matrixDiagonalEmbedding P).range) :
    Module.End.IsSemisimple (g.val.mulVecLin : Module.End K (Fin n → K)) := by
  obtain ⟨d, rfl⟩ := hg
  apply isSemisimple_of_iSup_eigenspace_eq_top
  let f : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofLinearMap P.val.mulVecLin P.inv.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, P.val_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, P.inv_val, Matrix.mulVecLin_one])
  let b := (Pi.basisFun K (Fin n)).map f
  apply (Submodule.eq_top_iff_forall_basis_mem b).mpr
  intro i
  apply Submodule.mem_iSup_of_mem (d i).val
  apply Module.End.mem_eigenspace_iff.mpr
  rw [matrixDiagonalEmbedding_val]
  have hb : b i = P.val.mulVec (Pi.single i 1) := by
    simp [b, f, Pi.basisFun_apply]
  rw [hb]
  change (P.val * Matrix.diagonal (fun j => (d j).val) * P.inv).mulVec
    (P.val.mulVec (Pi.single i 1)) = (d i).val • P.val.mulVec (Pi.single i 1)
  have hp : P.inv.mulVec (P.val.mulVec (Pi.single i 1)) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, P.inv_val, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext j
  by_cases h : j = i
  · subst j
    simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, Pi.single_eq_of_ne h]

theorem isIrreducible_set_mul {M : Type*} [TopologicalSpace M] [Monoid M]
    [SeparatelyContinuousMul M] {A B : Set M} (hA : IsIrreducible A) (hB : IsIrreducible B) :
    IsIrreducible (A * B) := by
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hb⟩ := hB.nonempty
  refine ⟨⟨a * b, ⟨a, ha, b, hb, rfl⟩⟩, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
  intro C D hC hD hcov
  let E (Z : Set M) := ⋂ b ∈ B, (fun a : M => a * b) ⁻¹' Z
  have hE (Z : Set M) (hZ : IsClosed Z) : IsClosed (E Z) := by
    exact isClosed_iInter fun b => isClosed_iInter fun _ => hZ.preimage (continuous_mul_const b)
  have hc : A ⊆ E C ∪ E D := by
    intro x hx
    have hu : B ⊆ (fun b => x * b) ⁻¹' C ∪ (fun b => x * b) ⁻¹' D := by
      intro y hy
      exact hcov (show x * y ∈ A * B from ⟨x, hx, y, hy, rfl⟩)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hB.isPreirreducible
      _ _ (hC.preimage (continuous_const_mul x)) (hD.preimage (continuous_const_mul x)) hu with h | h
    · exact Or.inl (Set.mem_iInter₂.mpr h)
    · exact Or.inr (Set.mem_iInter₂.mpr h)
  have he (Z : Set M) (hZ : A ⊆ E Z) : A * B ⊆ Z := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact Set.mem_iInter₂.mp (hZ hx) y hy
  exact (isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
      _ _ (hE C hC) (hE D hD) hc).imp (he C) (he D)

theorem commute_of_same_matrixDiagonalEmbedding {K : Type} [Field K] {n : ℕ}
    {P g h : KacMatrixGroup K n}
    (hg : g ∈ (matrixDiagonalEmbedding P).range) (hh : h ∈ (matrixDiagonalEmbedding P).range) :
    Commute g h := by
  obtain ⟨d, rfl⟩ := hg
  obtain ⟨e, rfl⟩ := hh
  exact (Commute.all d e).map (matrixDiagonalEmbedding P)

theorem isMatrixTorus_matrixSubgroupClosure_sup {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {S T : Subgroup (KacMatrixGroup K n)}
    (hS : IsMatrixTorus S) (hT : IsMatrixTorus T) (hST : ∀ s ∈ S, ∀ t ∈ T, Commute s t) :
    IsMatrixTorus (matrixSubgroupClosure (S ⊔ T)) := by
  let G : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace G := matrixZariski G
  let : SeparatelyContinuousMul G := matrixZariski_separatelyContinuousMul G
  refine ⟨matrixZariskiClosed_matrixSubgroupClosure _, ?_, ?_⟩
  · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
    rw [matrixSubgroupClosure_subgroupOf_top]
    have hn : S ≤ Subgroup.normalizer (T : Set (KacMatrixGroup K n)) := by
      apply Subgroup.le_normalizer_iff.mpr
      intro s hs t ht
      rwa [(hST s hs t ht).eq, mul_assoc, mul_inv_cancel, mul_one]
    have he : (((S ⊔ T).subgroupOf G) : Set G) =
        (S.subgroupOf G : Set G) * (T.subgroupOf G : Set G) := by
      ext g
      change g.1 ∈ ((S ⊔ T : Subgroup (KacMatrixGroup K n)) : Set _) ↔ _
      rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn]
      constructor
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨⟨s, Subgroup.mem_top _⟩, hs, ⟨t, Subgroup.mem_top _⟩, ht, Subtype.ext hg⟩
      · rintro ⟨s, hs, t, ht, hg⟩
        exact ⟨s.1, hs, t.1, ht, congrArg Subtype.val hg⟩
    rw [he]
    exact (isIrreducible_set_mul ((matrixZariski_irreducible_subgroupOf_top_iff S).mpr hS.irreducible)
      ((matrixZariski_irreducible_subgroupOf_top_iff T).mpr hT.irreducible)).closure
  · obtain ⟨P, hP⟩ := hS.diagonal
    obtain ⟨Q, hQ⟩ := hT.diagonal
    let g : S ⊕ T → KacMatrixGroup K n := Sum.elim Subtype.val Subtype.val
    have hss (i : S ⊕ T) : Module.End.IsSemisimple ((g i).val.mulVecLin :
        Module.End K (Fin n → K)) := by
      cases i with
      | inl s => exact isSemisimple_of_mem_matrixDiagonalEmbedding P s.1 (hP s.2)
      | inr t => exact isSemisimple_of_mem_matrixDiagonalEmbedding Q t.1 (hQ t.2)
    have hc (i j : S ⊕ T) : Commute (g i) (g j) := by
      rcases i with s | t <;> rcases j with s' | t'
      · exact commute_of_same_matrixDiagonalEmbedding (hP s.2) (hP s'.2)
      · exact hST s.1 s.2 t'.1 t'.2
      · exact (hST s'.1 s'.2 t.1 t.2).symm
      · exact commute_of_same_matrixDiagonalEmbedding (hQ t.2) (hQ t'.2)
    obtain ⟨R, hR⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute g hss hc
    exact ⟨R, matrixSubgroupClosure_le
      (sup_le (fun s hs => hR (Sum.inl ⟨s, hs⟩)) (fun t ht => hR (Sum.inr ⟨t, ht⟩)))
      (matrixZariskiClosed_matrixDiagonalEmbedding_range R)⟩

theorem le_matrixMaximalTorus_of_central {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G S T : Subgroup (KacMatrixGroup K n)}
    (hG : MatrixZariskiClosed G) (hS : IsMatrixTorus S) (hSG : S ≤ G)
    (hT : IsMatrixMaximalTorus G T) (hcent : ∀ s ∈ S, ∀ g ∈ G, Commute s g) : S ≤ T := by
  have hcl := matrixSubgroupClosure_le (sup_le hSG hT.1) hG
  have htor := isMatrixTorus_matrixSubgroupClosure_sup hS hT.2.1
    (fun s hs t ht => hcent s hs t (hT.1 ht))
  have hs : S ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_left.trans (le_matrixSubgroupClosure _)
  have ht : T ≤ matrixSubgroupClosure (S ⊔ T) := le_sup_right.trans (le_matrixSubgroupClosure _)
  rw [hT.2.2 _ hcl htor ht] at hs
  exact hs

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
theorem matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic {K : Type} [Field K] {n : ℕ}
    (G : Subgroup (KacMatrixGroup K n)) :
    MatrixZariskiClosed G ↔
      ∃ I : Ideal (MvPolynomial (MatrixPairIndices n) K), matrixPairLocus G = zeroLocus K I := by
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  change @IsClosed A (matrixZariski A) (G.subgroupOf A : Set A) ↔ _
  rw [matrixZariski_isClosed_iff]
  obtain ⟨J, hJ⟩ := matrixPairLocus_isAlgebraic
    (show OMA.P_mo_263319_R1_H2_R1_H2.KacAlg.IsAlgebraicSubgroup K n A from ⟨∅, fun g => by simp [A]⟩)
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I ⊔ J, ?_⟩
    ext x
    have hz : x ∈ zeroLocus K (I ⊔ J) ↔ x ∈ zeroLocus K I ∧ x ∈ zeroLocus K J := by
      constructor
      · intro hx
        have hIle : I ≤ I ⊔ J := le_sup_left
        have hJle : J ≤ I ⊔ J := le_sup_right
        exact ⟨fun f hf => hx f (hIle hf), fun f hf => hx f (hJle hf)⟩
      · rintro ⟨hi, hj⟩ f hf
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
        rw [map_add, hi a ha, hj b hb, add_zero]
    rw [hz, ← hJ]
    constructor
    · rintro ⟨g, rfl⟩
      let a : A := ⟨g.1, Subgroup.mem_top _⟩
      have ha : a ∈ (G.subgroupOf A : Set A) := g.2
      rw [hI] at ha
      exact ⟨ha, ⟨a, rfl⟩⟩
    · rintro ⟨ha, a, rfl⟩
      have hA : a ∈ (G.subgroupOf A : Set A) := (Set.ext_iff.mp hI a).mpr ha
      exact ⟨⟨a.1, hA⟩, rfl⟩
  · rintro ⟨I, hI⟩
    refine ⟨I, ?_⟩
    ext a
    rw [← hI]
    constructor
    · intro ha
      exact ⟨⟨a.1, ha⟩, rfl⟩
    · rintro ⟨g, hg⟩
      have he : g.1 = a.1 := Units.ext (Matrix.ext fun i j => congrFun hg (false, i, j))
      change a.1 ∈ G
      rw [← he]
      exact g.2

theorem matrixZariskiClosed_inf {K : Type} [Field K] {n : ℕ}
    {G H : Subgroup (KacMatrixGroup K n)}
    (hG : MatrixZariskiClosed G) (hH : MatrixZariskiClosed H) :
    MatrixZariskiClosed (G ⊓ H) := by
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace A := matrixZariski A
  exact IsClosed.inter hG hH

theorem matrixZariskiClosed_centralizer {K : Type} [Field K] {n : ℕ}
    (A : Set (KacMatrixGroup K n)) :
    MatrixZariskiClosed (Subgroup.centralizer A) := by
  have hd : HasEquationsOfDegree (⊤ : Subgroup (KacMatrixGroup K n)) 1 :=
    ⟨∅, by simp, by simp⟩
  obtain ⟨S, _, hS⟩ := hasEquationsOfDegree_inf_centralizer hd le_rfl A
  apply matrixZariskiClosed_of_isAlgebraic
  refine ⟨(S : Set _), fun g => ?_⟩
  rw [← top_inf_eq (Subgroup.centralizer A), hS]
  rfl

theorem matrixZariskiClosed_irreducible_matrixIdentityComponent {K : Type} [Field K] {n : ℕ}
    {G : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (matrixIdentityComponent G) ∧
      @IsIrreducible _ (matrixZariski (matrixIdentityComponent G)) Set.univ := by
  obtain ⟨hp, hc⟩ := matrixIdentityComponent_matrixPair G
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG)
  exact ⟨(matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic _).mpr hc,
    (matrixZariski_irreducible_univ_iff _).mpr hp⟩

theorem le_matrixIdentityComponent_of_irreducible {K : Type} [Field K] {n : ℕ}
    {G T : Subgroup (KacMatrixGroup K n)} (hT : T ≤ G)
    (hi : @IsIrreducible T (matrixZariski T) Set.univ) : T ≤ matrixIdentityComponent G := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace G := matrixZariski G
  let f := Subgroup.inclusion hT
  have hf : Continuous f := (matrixZariski_isInducing_inclusion hT).continuous
  have hr : IsIrreducible (Set.range f) := by
    rw [← Set.image_univ]
    exact hi.image f hf.continuousOn
  intro g hg
  refine mem_matrixIdentityComponent_iff.mpr ⟨f ⟨g, hg⟩, ?_, rfl⟩
  exact hr.isConnected.subset_connectedComponent ⟨1, map_one f⟩ ⟨⟨g, hg⟩, rfl⟩

theorem isMatrixTorus_commute {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T)
    {g h : KacMatrixGroup K n} (hg : g ∈ T) (hh : h ∈ T) : Commute g h := by
  obtain ⟨P, hP⟩ := hT.diagonal
  obtain ⟨a, rfl⟩ := hP hg
  obtain ⟨b, rfl⟩ := hP hh
  exact (Commute.all a b).map (matrixDiagonalEmbedding P)

theorem isMatrixMaximalTorus_connectedCentralizer_iff {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {G T U : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G)
    (hT : IsMatrixMaximalTorus G T) :
    IsMatrixMaximalTorus (matrixIdentityComponent (G ⊓ Subgroup.centralizer (T : Set _))) U
      ↔ U = T := by
  let A := KacMatrixGroup K n
  let C : Subgroup A := G ⊓ Subgroup.centralizer (T : Set A)
  let D : Subgroup A := matrixIdentityComponent C
  change IsMatrixMaximalTorus D U ↔ U = T
  have hDC : D ≤ C := matrixIdentityComponent_le C
  have hCG : C ≤ G := inf_le_left
  have hCC : C ≤ Subgroup.centralizer (T : Set A) := inf_le_right
  have hTC : T ≤ C := le_inf hT.1 (fun _t ht =>
    Subgroup.mem_centralizer_iff.mpr fun _s hs => (isMatrixTorus_commute hT.2.1 hs ht).eq)
  have hTD : T ≤ D := le_matrixIdentityComponent_of_irreducible hTC hT.2.1.irreducible
  have hC : MatrixZariskiClosed C := matrixZariskiClosed_inf hG (matrixZariskiClosed_centralizer _)
  have hD : MatrixZariskiClosed D := (matrixZariskiClosed_irreducible_matrixIdentityComponent hC).1
  constructor
  · intro hU
    have hcent : ∀ s ∈ T, ∀ g ∈ D, Commute s g := fun s hs g hg =>
      Subgroup.mem_centralizer_iff.mp (hCC (hDC hg)) s hs
    have hTU : T ≤ U := le_matrixMaximalTorus_of_central hD hT.2.1 hTD hU hcent
    exact hT.2.2 U (hU.1.trans (hDC.trans hCG)) hU.2.1 hTU
  · rintro rfl
    exact ⟨hTD, hT.2.1, fun V hV hV' hTV =>
      hT.2.2 V (hV.trans (hDC.trans hCG)) hV' hTV⟩

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
theorem exists_separates_matrixRegularFunctions {K I : Type} [Field K] [Finite I] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ)
    (p : I → MvPolynomial (MatrixPairIndices n) K) :
    ∃ g : T, ∀ i j : I, eval (matrixPairEntries g.1) (p i) =
      eval (matrixPairEntries g.1) (p j) →
      ∀ t : T, eval (matrixPairEntries t.1) (p i) = eval (matrixPairEntries t.1) (p j) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let f (i : I) (g : T) := eval (matrixPairEntries g.1) (p i)
  let A := Finset.univ.filter fun ij : I × I => f ij.1 ≠ f ij.2
  let J := vanishingIdeal K (matrixPairLocus T)
  let : J.IsPrime := (matrixZariski_irreducible_univ_iff T).mp hT
  have hd (ij : I × I) (hij : ij ∈ A) : p ij.1 - p ij.2 ∉ J := by
    intro h
    apply (Finset.mem_filter.mp hij).2
    funext t
    have ht := h (matrixPairEntries t.1) ⟨t, rfl⟩
    change (aeval (matrixPairEntries t.1)) (p ij.1 - p ij.2) = 0 at ht
    rw [map_sub, sub_eq_zero] at ht
    exact ht
  have hp : (∏ ij ∈ A, (p ij.1 - p ij.2)) ∉ J :=
    fun h => by
      obtain ⟨ij, hmem, hz⟩ := (Ideal.IsPrime.prod_mem_iff (p := J)).mp h
      exact hd ij hmem hz
  by_contra! h
  apply hp
  rintro _ ⟨g, rfl⟩
  obtain ⟨i, j, he, t, ht⟩ := h g
  have hij : (i, j) ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hh => ht (congrFun hh t)⟩
  rw [map_prod]
  apply Finset.prod_eq_zero hij
  rw [map_sub, sub_eq_zero]
  exact he

theorem matrixCentralizer_singleton_eq_of_separates {K : Type} [Field K] {n : ℕ}
    {T : Subgroup (KacMatrixGroup K n)} {P t : KacMatrixGroup K n}
    (hP : T ≤ (matrixDiagonalEmbedding P).range) (htmem : t ∈ T)
    (ht : ∀ i j : Fin n,
      ((P⁻¹).val * t.val * (P⁻¹).inv) i i = ((P⁻¹).val * t.val * (P⁻¹).inv) j j →
      ∀ a : T, ((P⁻¹).val * a.1.val * (P⁻¹).inv) i i =
        ((P⁻¹).val * a.1.val * (P⁻¹).inv) j j) :
    Subgroup.centralizer ({t} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
  refine le_antisymm ?_ (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr htmem))
  intro g hg
  have hgt := Subgroup.mem_centralizer_iff.mp hg t (Set.mem_singleton _)
  apply Subgroup.mem_centralizer_iff.mpr
  intro s hs
  let c := (MulAut.conj P⁻¹).toMonoidHom
  let B := (c g).val
  let d (v : KacMatrixGroup K n) (i : Fin n) := (c v).val i i
  have hd (v : KacMatrixGroup K n) (hv : v ∈ T) :
      (c v).val = Matrix.diagonal (d v) := by
    obtain ⟨a, rfl⟩ := hP hv
    have h : (c (matrixDiagonalEmbedding P a)).val =
        Matrix.diagonal (fun i => (a i).val) := by
      change ((MulAut.conj P⁻¹) (matrixDiagonalEmbedding P a)).val = _
      rw [MulAut.conj_apply, inv_inv]
      rw [matrixDiagonalEmbedding_cancel_conj]
      rfl
    have hh : d (matrixDiagonalEmbedding P a) = fun i => (a i).val := by
      funext i
      simpa only [d, Matrix.diagonal_apply_eq] using
        congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) h
    rw [hh]
    exact h
  have hb (i j : Fin n) : d t i * B i j = B i j * d t j := by
    have hh := congrArg (fun v : KacMatrixGroup K n => (c v).val i j) hgt
    change _ * _ = _
    change ((c (t * g)).val) i j = ((c (g * t)).val) i j at hh
    rw [map_mul, map_mul] at hh
    change ((c t).val * B) i j = (B * (c t).val) i j at hh
    rwa [hd t htmem, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  apply (MulAut.conj P⁻¹).injective
  change c (s * g) = c (g * s)
  rw [map_mul, map_mul]
  apply Units.ext
  change (c s).val * B = B * (c s).val
  rw [hd s hs]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hB : B i j = 0
  · rw [hB, zero_mul, mul_zero]
  · have htij : d t i = d t j :=
      mul_right_cancel₀ hB ((hb i j).trans (mul_comm _ _))
    have hsij : d s i = d s j := ht i j htij ⟨s, hs⟩
    rw [hsij, mul_comm]

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
abbrev KacMatrixAmbient (K : Type) [Field K] (n : ℕ) : Subgroup (KacMatrixGroup K n) := ⊤

section MatrixAutomorphisms
variable {K : Type} [Field K] {n : ℕ}
theorem continuous_matrixConj (c : KacMatrixGroup K n) :
    @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨(MulAut.conj c) g.1, Subgroup.mem_top _⟩) := by
  simpa only [MulAut.conj_apply, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
    using continuous_matrixZariski_twisted_frobenius (q := 1) (RingHom.id K)
      (fun a => (pow_one a).symm) (KacMatrixAmbient K n) c (fun _ _ => Subgroup.mem_top _)

noncomputable def matrixSubgroupHomeomorph (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (G : Subgroup (KacMatrixGroup K n)) : @Homeomorph G (G.map e.toMonoidHom)
      (matrixZariski G) (matrixZariski (G.map e.toMonoidHom)) := by
  let H := G.map e.toMonoidHom
  let : TopologicalSpace G := matrixZariski G
  let : TopologicalSpace H := matrixZariski H
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f := G.equivMapOfInjective e.toMonoidHom e.injective
  let iG := matrixZariski_isInducing_inclusion (show G ≤ KacMatrixAmbient K n from le_top)
  let iH := matrixZariski_isInducing_inclusion (show H ≤ KacMatrixAmbient K n from le_top)
  have hf (g : G) : (f g).1 = e g.1 := rfl
  have hg (g : H) : (f.symm g).1 = e.symm g.1 := by
    apply e.injective
    rw [e.apply_symm_apply, ← hf, f.apply_symm_apply]
  refine ⟨f.toEquiv, iH.continuous_iff.mpr ?_, iG.continuous_iff.mpr ?_⟩
  · exact h.comp iG.continuous
  · have hh := hi.comp iH.continuous
    convert hh using 1
    funext x
    exact Subtype.ext (hg x)

theorem matrixZariskiClosed_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    {G : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) :
    MatrixZariskiClosed (G.map e.toMonoidHom) := by
  let : TopologicalSpace (KacMatrixAmbient K n) := matrixZariski (KacMatrixAmbient K n)
  let f : KacMatrixAmbient K n → KacMatrixAmbient K n := fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩
  have he : ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) =
      f ⁻¹' (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) := by
    ext g
    change (∃ x ∈ G, e x = g.1) ↔ e.symm g.1 ∈ G
    exact ⟨by rintro ⟨x, hx, hxg⟩; rwa [← hxg, e.symm_apply_apply],
      fun hg => ⟨e.symm g.1, hg, e.apply_symm_apply _⟩⟩
  change IsClosed ((G.map e.toMonoidHom).subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n))
  rw [he]
  exact (show IsClosed (G.subgroupOf (KacMatrixAmbient K n) : Set (KacMatrixAmbient K n)) from hG).preimage hi

theorem map_map_matrixAut_symm (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.toMonoidHom).map e.symm.toMonoidHom = G := by
  rw [Subgroup.map_map]
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id (KacMatrixGroup K n) := by
    apply MonoidHom.ext
    exact e.symm_apply_apply
  rw [he, Subgroup.map_id]

theorem map_symm_map_matrixAut (e : KacMatrixGroup K n ≃* KacMatrixGroup K n) (G : Subgroup (KacMatrixGroup K n)) :
    (G.map e.symm.toMonoidHom).map e.toMonoidHom = G := by
  simpa only [MulEquiv.symm_symm] using map_map_matrixAut_symm e.symm G

theorem isMatrixTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e g.1, Subgroup.mem_top _⟩))
    (hi : @Continuous _ _ (matrixZariski (KacMatrixAmbient K n)) (matrixZariski (KacMatrixAmbient K n))
      (fun g => ⟨e.symm g.1, Subgroup.mem_top _⟩))
    (hdiag : ∀ P : KacMatrixGroup K n, ∃ Q : KacMatrixGroup K n, (matrixDiagonalEmbedding P).range.map e.toMonoidHom ≤
      (matrixDiagonalEmbedding Q).range)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) : IsMatrixTorus (T.map e.toMonoidHom) := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace (T.map e.toMonoidHom) := matrixZariski (T.map e.toMonoidHom)
  let f := matrixSubgroupHomeomorph e h hi T
  refine ⟨matrixZariskiClosed_map e hi hT.closed, ?_, ?_⟩
  · rw [← Set.image_univ_of_surjective f.surjective]
    exact hT.irreducible.image f f.continuous.continuousOn
  · obtain ⟨P, hP⟩ := hT.diagonal
    obtain ⟨Q, hQ⟩ := hdiag P
    exact ⟨Q, (Subgroup.map_mono hP).trans hQ⟩

theorem isMatrixTorus_map_conj (g : KacMatrixGroup K n) {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) :
    IsMatrixTorus (T.map (MulAut.conj g).toMonoidHom) := by
  apply isMatrixTorus_map (MulAut.conj g) (continuous_matrixConj g) _ _ hT
  · exact continuous_matrixConj g⁻¹
  · intro P
    refine ⟨g * P, ?_⟩
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    refine ⟨d, ?_⟩
    change MulAut.conj (g * P) _ = MulAut.conj g (MulAut.conj P _)
    simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

theorem isMatrixMaximalTorus_map (e : KacMatrixGroup K n ≃* KacMatrixGroup K n)
    (h : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.toMonoidHom))
    (hi : ∀ {T : Subgroup (KacMatrixGroup K n)}, IsMatrixTorus T → IsMatrixTorus (T.map e.symm.toMonoidHom))
    {J T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T) :
    IsMatrixMaximalTorus (J.map e.toMonoidHom) (T.map e.toMonoidHom) := by
  refine ⟨Subgroup.map_mono hT.1, h hT.2.1, ?_⟩
  intro U hU hUt hTU
  have hback := hT.2.2 (U.map e.symm.toMonoidHom)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hU)
    (hi hUt)
    (by simpa only [map_map_matrixAut_symm] using Subgroup.map_mono (f := e.symm.toMonoidHom) hTU)
  have hh := congrArg (Subgroup.map e.toMonoidHom) hback
  rwa [map_symm_map_matrixAut] at hh

end MatrixAutomorphisms
section RationalTori
variable {K : Type} [Field K] {n : ℕ}
theorem map_conj_mul (g h : KacMatrixGroup K n) (T : Subgroup (KacMatrixGroup K n)) :
    (T.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom =
      T.map (MulAut.conj (g * h)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  apply MonoidHom.ext
  intro a
  change MulAut.conj g (MulAut.conj h a) = MulAut.conj (g * h) a
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

theorem map_conj_group {J : Subgroup (KacMatrixGroup K n)} (g : J) :
    J.map (MulAut.conj g.1).toMonoidHom = J :=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer g.2)

end RationalTori
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open Polynomial
section ConjugationFiber
variable {K : Type} [Field K] {n : ℕ}
theorem pow_orderOf_eq_one_of_commute_mul_isConj (s c : KacMatrixGroup K n)
    (hcomm : Commute s c) (hconj : IsConj (s * c) s) : c ^ orderOf s = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have he : (MulAut.conj g) (s * c) = s := hg
  have hpow : (s * c) ^ orderOf s = 1 := by
    apply (MulAut.conj g).injective
    rw [map_pow, he, pow_orderOf_eq_one, map_one]
  rwa [hcomm.mul_pow, pow_orderOf_eq_one, one_mul] at hpow

noncomputable def matrixGeometricSumDet (K : Type) [Field K] (n m : ℕ) :
    MvPolynomial (MatrixPairIndices n) K :=
  (∑ j ∈ Finset.range m, pairVariables K n false ^ j).det

theorem eval_matrixGeometricSumDet (m : ℕ) (g : KacMatrixGroup K n) :
    MvPolynomial.eval (matrixPairEntries g) (matrixGeometricSumDet K n m) =
      (∑ j ∈ Finset.range m, g.val ^ j).det := by
  rw [matrixGeometricSumDet, RingHom.map_det]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow]
  exact congrArg (· ^ j) (eval_pairVariables (matrixPairEntries g) false)

theorem eval_matrixGeometricSumDet_one (m : ℕ) (hm : (m : K) ≠ 0) :
    MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n))
      (matrixGeometricSumDet K n m) ≠ 0 := by
  rw [eval_matrixGeometricSumDet]
  change (∑ j ∈ Finset.range m, (1 : Matrix (Fin n) (Fin n) K) ^ j).det ≠ 0
  simp only [one_pow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul K, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hm

theorem matrix_eq_one_of_power_of_geometricSumDet_ne_zero (m : ℕ)
    (g : KacMatrixGroup K n) (hpow : g ^ m = 1)
    (hdet : MvPolynomial.eval (matrixPairEntries g) (matrixGeometricSumDet K n m) ≠ 0) :
    g = 1 := by
  let S := ∑ j ∈ Finset.range m, g.val ^ j
  rw [eval_matrixGeometricSumDet] at hdet
  have hzero : S * (g.val - 1) = 0 := by
    rw [show S * (g.val - 1) = g.val ^ m - 1 from geom_sum_mul _ _,
      ← Units.val_pow_eq_pow_val, hpow, Units.val_one, sub_self]
  have h := congrArg (S⁻¹ * ·) hzero
  rw [← mul_assoc, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hdet), one_mul, mul_zero] at h
  exact Units.ext (sub_eq_zero.mp h)

def IsSS (s : KacMatrixGroup K n) : Prop := ∃ P, s ∈ (matrixDiagonalEmbedding P).range

theorem det_emb_sub (P : KacMatrixGroup K n) (d : Fin n → Kˣ) (x : K) :
    ((matrixDiagonalEmbedding P d).val - Matrix.scalar (Fin n) x).det = ∏ i, ((d i).val - x) := by
  have h : (matrixDiagonalEmbedding P d).val - Matrix.scalar (Fin n) x =
      P.val * Matrix.diagonal (fun i => (d i).val - x) * P.inv := by
    have e : Matrix.diagonal (fun i => (d i).val - x) =
        Matrix.diagonal (fun i => (d i).val) - Matrix.scalar (Fin n) x := by
      ext i j
      by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
    rw [matrixDiagonalEmbedding_val, e, mul_sub, sub_mul,
      ← (Matrix.scalar_commute x (fun _ => Commute.all _ _) P.val).eq, mul_assoc (Matrix.scalar (Fin n) x),
      P.val_inv, mul_one]
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
    P.val_inv, Matrix.det_one, one_mul]

theorem IsSS.conj {s : KacMatrixGroup K n} (h : IsSS s) (g : KacMatrixGroup K n) :
    IsSS (MulAut.conj g s) := by
  obtain ⟨P, d, rfl⟩ := h
  refine ⟨g * P, d, ?_⟩
  simp [matrixDiagonalEmbedding, map_mul]

theorem exists_simul_diag [IsAlgClosed K] {s c : KacMatrixGroup K n} (hs : IsSS s) (hc : IsSS c)
    (h : Commute s c) : ∃ P a b, s = matrixDiagonalEmbedding P a ∧ c = matrixDiagonalEmbedding P b := by
  obtain ⟨P₁, h₁⟩ := hs
  obtain ⟨P₂, h₂⟩ := hc
  obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
    (fun b : Bool => if b then s else c)
    (fun b => by
      cases b
      · exact isSemisimple_of_mem_matrixDiagonalEmbedding P₂ c h₂
      · exact isSemisimple_of_mem_matrixDiagonalEmbedding P₁ s h₁)
    (fun a b => by
      cases a <;> cases b
      · exact Commute.refl c
      · exact h.symm
      · exact h
      · exact Commute.refl s)
  obtain ⟨a, ha⟩ := hP true
  obtain ⟨b, hb⟩ := hP false
  exact ⟨P, a, b, ha.symm, hb.symm⟩

theorem exists_polynomial_isolating_conjugation_fiber [IsAlgClosed K]
    (s : KacMatrixGroup K n) (hps : IsSS s) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      MvPolynomial.eval (matrixPairEntries (1 : KacMatrixGroup K n)) f ≠ 0 ∧
      ∀ c g : KacMatrixGroup K n, Commute s c →
        MvPolynomial.eval (matrixPairEntries c) f ≠ 0 →
        (MulAut.conj g (s * c) = s ↔ c = 1 ∧ Commute s g) := by
  classical
  have hss := hps
  obtain ⟨P, d, hd⟩ := hps
  let pr (i j : Fin n) : MvPolynomial (MatrixPairIndices n) K :=
    if d i = d j then 1 else
      (pairVariables K n false - Matrix.scalar (Fin n) (MvPolynomial.C ((d i / d j : Kˣ) : K))).det
  have hpr (i j : Fin n) (c : KacMatrixGroup K n) :
      MvPolynomial.eval (matrixPairEntries c) (pr i j) =
        if d i = d j then 1 else (c.val - Matrix.scalar (Fin n) ((d i / d j : Kˣ) : K)).det := by
    by_cases h : d i = d j
    · simp [pr, h]
    · simp only [pr, h, if_false]
      rw [RingHom.map_det]
      congr 1
      rw [map_sub]
      congr 1
      · exact eval_pairVariables (matrixPairEntries c) false
      · ext a b
        by_cases hab : a = b <;> simp [hab, Matrix.scalar_apply]
  refine ⟨∏ i, ∏ j, pr i j, ?_, fun c g hc hf => ?_⟩
  · rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [hpr]
    split_ifs with h
    · exact one_ne_zero
    · have e : (1 : KacMatrixGroup K n) = matrixDiagonalEmbedding P 1 := (map_one _).symm
      rw [e, det_emb_sub]
      refine Finset.prod_ne_zero_iff.mpr fun k _ hk => h ?_
      have : ((d i / d j : Kˣ) : K) = 1 := by
        have := sub_eq_zero.mp hk
        simpa using this.symm
      exact div_eq_one.mp (Units.ext this)
  constructor
  · intro h
    have hsc : s * c = MulAut.conj g⁻¹ s := by
      have h' := congrArg (MulAut.conj g⁻¹) h
      rwa [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at h'
    have h2 : IsSS (s * c) := hsc ▸ hss.conj g⁻¹
    obtain ⟨Q, a, b, ha, hb⟩ := exists_simul_diag hss h2 ((Commute.refl s).mul_right hc)
    have hdet (x : K) : ((s * c).val - Matrix.scalar (Fin n) x).det = (s.val - Matrix.scalar (Fin n) x).det := by
      rw [hsc, ← hd]
      have : MulAut.conj g⁻¹ (matrixDiagonalEmbedding P d) = matrixDiagonalEmbedding (g⁻¹ * P) d := by
        simp [matrixDiagonalEmbedding, map_mul]
      rw [this, det_emb_sub, det_emb_sub]
    have key (x : K) (hx : (s.val - Matrix.scalar (Fin n) x).det = 0) : ∃ j, (d j).val = x := by
      rw [← hd, det_emb_sub] at hx
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hx
      exact ⟨j, sub_eq_zero.mp hj⟩
    have hca : c = matrixDiagonalEmbedding Q (b / a) := by
      rw [_root_.map_div, ← ha, ← hb, div_eq_mul_inv, hc.eq, mul_inv_cancel_right]
    have hab : b = a := by
      funext i
      obtain ⟨j, hj⟩ := key (a i).val (by
        rw [ha, det_emb_sub]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
      obtain ⟨k, hk⟩ := key (b i).val (by
        rw [← hdet, hb, det_emb_sub]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))
      have hj' : d j = a i := Units.ext hj
      have hk' : d k = b i := Units.ext hk
      by_contra hne
      have hkj : d k ≠ d j := by rw [hj', hk']; exact hne
      apply hf
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hpr, if_neg hkj, hca, det_emb_sub]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hj', hk']
      exact sub_self _
    have he : c = 1 := by rw [hca, hab, div_self', map_one]
    refine ⟨he, ?_⟩
    rw [he, mul_one, MulAut.conj_apply] at h
    exact ((mul_inv_eq_iff_eq_mul.mp h)).symm
  · rintro ⟨rfl, h⟩
    rw [mul_one, MulAut.conj_apply, ← h.eq, mul_inv_cancel_right]

end ConjugationFiber
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
section AffineFiberDimension
theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Algebra.HasGoingDown A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)

theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))

theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  rw [Polynomial.height_eq_height_add_one p P, h p hp]

theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (MvPolynomial.isEmptyRingEquiv K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ

theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))

theorem height_maximal_eq_ringKrullDim_of_finiteType {K A : Type} [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]

theorem ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsDomain B]
    (φ : A →ₐ[K] B) (P : Ideal B) [P.IsMaximal] (L : Ideal B)
    (hL : ∀ J : Ideal B, J.IsPrime → (P.comap φ.toRingHom).map φ.toRingHom ≤ J →
      J ≤ P → L ≤ J) :
    ringKrullDim B ≤ ringKrullDim A + ringKrullDim (B ⧸ L) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let : Algebra A B := φ.toRingHom.toAlgebra
  let p := P.under A
  let : p.IsPrime := Ideal.IsPrime.comap (algebraMap A B)
  let : P.LiesOver p := ⟨rfl⟩
  let I := p.map (algebraMap A B)
  have hp : I ≤ P := Ideal.map_comap_le
  let q := Ideal.Quotient.mk I
  let Q := P.map q
  let : Q.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
    rwa [Ideal.mk_ker])
  have hq : Q.comap q = P := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hp]
  let U : PrimeSpectrum (B ⧸ I) := ⟨Q, inferInstance⟩
  have hd : (Q.height : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ L) := by
    rw [U.height_eq_orderHeight, Order.height_eq_krullDim_Iic, ringKrullDim_quotient]
    let f (t : Set.Iic U) : PrimeSpectrum.zeroLocus (L : Set B) :=
      ⟨PrimeSpectrum.comap q t.1, (PrimeSpectrum.mem_zeroLocus _ _).mpr (hL _
        (PrimeSpectrum.comap q t.1).isPrime
        (by intro a ha; change Ideal.Quotient.mk I a ∈ t.1.asIdeal
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I from ha)]; exact t.1.asIdeal.zero_mem)
        (by rw [← hq]; exact Ideal.comap_mono t.2))⟩
    apply Order.krullDim_le_of_strictMono f
    intro a b hab
    change a.1.asIdeal.comap q < b.1.asIdeal.comap q
    rw [lt_iff_le_not_ge, Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    exact lt_iff_le_not_ge.mp hab
  have h := Ideal.height_le_height_add_of_liesOver p P
  change P.height ≤ p.height + Q.height at h
  rw [← height_maximal_eq_ringKrullDim_of_finiteType (K := K) P]
  calc
    (P.height : WithBot ℕ∞) ≤ ((p.height + Q.height : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr h
    _ ≤ _ := by
      rw [WithBot.coe_add]
      exact add_le_add (Ideal.height_le_ringKrullDim_of_ne_top ‹p.IsPrime›.ne_top) hd

open MvPolynomial
theorem affineCoordinateRing_dim_le_add_image_open_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  dsimp only
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  have heval (y : ι → K) (f : MvPolynomial κ K) :
      aeval y (bind₁ P f) = aeval (F y) f := aeval_bind₁ y P f
  let φ : A →ₐ[K] B := Ideal.Quotient.liftₐ _ (mB.comp (bind₁ P)) (fun f hf => by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change aeval y (bind₁ P f) = 0
    rw [heval]
    exact hf _ ⟨y, hy, rfl⟩)
  have hφ (f : MvPolynomial κ K) : φ (mA f) = mB (bind₁ P f) := rfl
  let J := (RingHom.ker (affinePointEval hx).toRingHom).comap φ.toRingHom
  let L := J.map φ.toRingHom
  let Q := L.comap mB.toRingHom
  let U := {y ∈ S | F y = F x}
  have hQ : zeroLocus K Q = U := by
    ext y
    constructor
    · intro hy
      have hyS : y ∈ S := by
        obtain ⟨I, hI⟩ := hS
        rw [hI]
        intro f hf
        apply hy f
        have hf' : f ∈ vanishingIdeal K S := by
          intro a ha
          exact (hI ▸ ha : a ∈ zeroLocus K I) f hf
        change mB f ∈ L
        have hz : mB f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf'
        rw [hz]
        exact L.zero_mem
      refine ⟨hyS, funext fun i => ?_⟩
      let f := X i - C (F x i)
      have hf : mA f ∈ J := by
        change affinePointEval hx (φ (mA f)) = 0
        rw [hφ]
        change aeval x (bind₁ P f) = 0
        rw [heval]
        simp [f]
      have hf' : bind₁ P f ∈ Q := by
        change mB (bind₁ P f) ∈ L
        rw [← hφ]
        exact Ideal.mem_map_of_mem φ.toRingHom hf
      have he := hy (bind₁ P f) hf'
      change aeval y (bind₁ P f) = 0 at he
      rw [heval] at he
      simpa [f, sub_eq_zero] using he
    · rintro ⟨hy, hEq⟩
      have hcomm : (affinePointEval hy).comp φ = (affinePointEval hx).comp φ := by
        apply AlgHom.ext
        intro a
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) a
        change affinePointEval hy (φ (mA f)) = affinePointEval hx (φ (mA f))
        rw [hφ]
        change aeval y (bind₁ P f) = aeval x (bind₁ P f)
        rw [heval, heval, hEq]
      have hL : L ≤ RingHom.ker (affinePointEval hy).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro b hb
        change (affinePointEval hy).comp φ b = 0
        rw [hcomm]
        exact hb
      intro f hf
      exact hL hf
  let U' := {y ∈ S | F y = F x ∧ eval y r ≠ 0}
  let I := vanishingIdeal K U'
  let L' := I.map mB.toRingHom
  have hd : ringKrullDim (B ⧸ L') = ringKrullDim (AffineCoordinateRing U') := by
    have hi : vanishingIdeal K S ≤ I := vanishingIdeal_anti_mono (fun _ hy => hy.1)
    let ψ := Ideal.Quotient.factor hi
    have hker : RingHom.ker ψ = L' := Ideal.Quotient.factor_ker hi
    rw [← hker]
    exact (RingHom.quotientKerEquivOfSurjective (Ideal.Quotient.factor_surjective hi)).ringKrullDim
  let E := RingHom.ker (affinePointEval hx).toRingHom
  let : E.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (affinePointEval_surjective hx)
  have hL' (M : Ideal B) (hM : M.IsPrime) (hLM : L ≤ M) (hME : M ≤ E) : L' ≤ M := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hmul : r * f ∈ Q.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hQ]
      rintro y ⟨hy, hFy⟩
      change eval y (r * f) = 0
      rw [map_mul, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hr' => hf y ⟨hy, hFy, hr'⟩
    have hQle : Q ≤ M.comap mB.toRingHom := fun _ h => hLM h
    have hfM := (hM.comap mB.toRingHom).radical_le_iff.mpr hQle hmul
    change mB (r * f) ∈ M at hfM
    rw [map_mul] at hfM
    exact (hM.mem_or_mem hfM).resolve_left (fun h => hr (hME h))
  have h := ringKrullDim_le_add_fiber_of_isMaximal_of_primes_below φ E L' hL'
  rw [hd] at h
  have him : vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0}) = vanishingIdeal K (F '' S) := by
    apply le_antisymm _ (vanishingIdeal_anti_mono (Set.image_mono fun _ hp => hp.1))
    intro f hf
    have hmul : r * bind₁ P f ∈ vanishingIdeal K S := by
      intro y hy
      rw [map_mul, heval, mul_eq_zero]
      exact or_iff_not_imp_left.mpr fun hry => hf _ ⟨y, ⟨hy, hry⟩, rfl⟩
    have hf' := (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance hmul).resolve_left
      (fun h => hr (h x hx))
    rintro _ ⟨y, hy, rfl⟩
    have hfy := hf' y hy
    change aeval y (bind₁ P f) = 0 at hfy
    rwa [heval] at hfy
  change ringKrullDim B ≤ ringKrullDim (MvPolynomial κ K ⧸
    vanishingIdeal K (F '' {y ∈ S | eval y r ≠ 0})) + _
  rw [him]
  exact h

theorem affineCoordinateRing_dim_le_add_image_fiber
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) {x : ι → K} (hx : x ∈ S)
    (r : MvPolynomial ι K) (hr : eval x r ≠ 0) :
    let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
    ringKrullDim (AffineCoordinateRing S) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) +
        ringKrullDim (AffineCoordinateRing {y ∈ S | F y = F x ∧ eval y r ≠ 0}) := by
  let F : (ι → K) → (κ → K) := fun y i => eval y (P i)
  have hsub : F '' {y ∈ S | eval y r ≠ 0} ⊆ F '' S := Set.image_mono (fun _ hy => hy.1)
  have hdim : ringKrullDim (AffineCoordinateRing (F '' {y ∈ S | eval y r ≠ 0})) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono hsub))
  exact (affineCoordinateRing_dim_le_add_image_open_fiber S hS P hx r hr).trans
    (add_le_add hdim le_rfl)

end AffineFiberDimension
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
section AffineProduct
variable {K ι κ : Type}
def affineProduct (S : Set (ι → K)) (T : Set (κ → K)) : Set ((ι ⊕ κ) → K) :=
  {z | z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T}

theorem sumElim_mem_affineProduct {S : Set (ι → K)} {T : Set (κ → K)} {x : ι → K} {y : κ → K}
    (hx : x ∈ S) (hy : y ∈ T) : Sum.elim x y ∈ affineProduct S T := ⟨hx, hy⟩

theorem affineProduct_eq_sumElim (z : (ι ⊕ κ) → K) :
    Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by
  funext i
  cases i <;> rfl

variable [Field K]
theorem eval_affineProduct_left (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval x (bind₁ (Sum.elim X (C ∘ y)) f) = eval (Sum.elim x y) f := by
  change aeval x (bind₁ (Sum.elim X (C ∘ y)) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

theorem eval_affineProduct_right (x : ι → K) (y : κ → K) (f : MvPolynomial (ι ⊕ κ) K) :
    eval y (bind₁ (Sum.elim (C ∘ x) X) f) = eval (Sum.elim x y) f := by
  change aeval y (bind₁ (Sum.elim (C ∘ x) X) f) = aeval (Sum.elim x y) f
  rw [aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

theorem exists_eval_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    {f : MvPolynomial ι K} (h : f ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 := by
  by_contra! hn
  exact h hn

theorem exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal {S : Set (ι → K)}
    [(vanishingIdeal K S).IsPrime]
    {f g : MvPolynomial ι K} (hf : f ∉ vanishingIdeal K S) (hg : g ∉ vanishingIdeal K S) :
    ∃ x ∈ S, eval x f ≠ 0 ∧ eval x g ≠ 0 := by
  have hp : f * g ∉ vanishingIdeal K S := fun h =>
    (Ideal.IsPrime.mem_or_mem (I := vanishingIdeal K S) inferInstance h).elim hf hg
  obtain ⟨x, hx, h⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hp
  rw [map_mul, mul_ne_zero_iff] at h
  exact ⟨x, hx, h⟩

theorem vanishingIdeal_affineProduct_isPrime (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    (vanishingIdeal K (affineProduct S T)).IsPrime := by
  have hS : (1 : MvPolynomial ι K) ∉ vanishingIdeal K S := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hT : (1 : MvPolynomial κ K) ∉ vanishingIdeal K T := fun h => Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  obtain ⟨x₀, hx₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hS
  obtain ⟨y₀, hy₀, _⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hT
  refine ⟨fun h => ?_, fun {f g} h => ?_⟩
  · have h1 : (1 : MvPolynomial (ι ⊕ κ) K) ∈ vanishingIdeal K (affineProduct S T) :=
      h ▸ Submodule.mem_top
    have h0 := h1 _ (sumElim_mem_affineProduct hx₀ hy₀)
    simp at h0
  · by_contra! hn
    obtain ⟨z₁, hz₁, hf⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.1
    obtain ⟨z₂, hz₂, hg⟩ := exists_eval_ne_zero_of_not_mem_vanishingIdeal hn.2
    let f' := bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f
    let g' := bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g
    have hf' : f' ∉ vanishingIdeal K S := fun hh => hf (by
      have hz := hh _ hz₁.1
      change eval (z₁ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    have hg' : g' ∉ vanishingIdeal K S := fun hh => hg (by
      have hz := hh _ hz₂.1
      change eval (z₂ ∘ Sum.inl) (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0 at hz
      rwa [eval_affineProduct_left, affineProduct_eq_sumElim] at hz)
    obtain ⟨x, hx, hfx, hgx⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf' hg'
    let f'' := bind₁ (Sum.elim (C ∘ x) X) f
    let g'' := bind₁ (Sum.elim (C ∘ x) X) g
    have hf'' : f'' ∉ vanishingIdeal K T := fun hh => hfx (by
      have hz := hh _ hz₁.2
      change eval (z₁ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) f) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₁ ∘ Sum.inr))) f) = 0
      rwa [eval_affineProduct_left])
    have hg'' : g'' ∉ vanishingIdeal K T := fun hh => hgx (by
      have hz := hh _ hz₂.2
      change eval (z₂ ∘ Sum.inr) (bind₁ (Sum.elim (C ∘ x) X) g) = 0 at hz
      rw [eval_affineProduct_right] at hz
      change eval x (bind₁ (Sum.elim X (C ∘ (z₂ ∘ Sum.inr))) g) = 0
      rwa [eval_affineProduct_left])
    obtain ⟨y, hy, hfy, hgy⟩ := exists_eval_mul_ne_zero_of_not_mem_vanishingIdeal hf'' hg''
    change eval y (bind₁ (Sum.elim (C ∘ x) X) f) ≠ 0 at hfy
    change eval y (bind₁ (Sum.elim (C ∘ x) X) g) ≠ 0 at hgy
    rw [eval_affineProduct_right] at hfy hgy
    have hz := h (Sum.elim x y) (sumElim_mem_affineProduct hx hy)
    change eval (Sum.elim x y) (f * g) = 0 at hz
    rw [map_mul] at hz
    exact (mul_eq_zero.mp hz).elim hfy hgy

theorem affineProduct_isAlgebraic {S : Set (ι → K)} {T : Set (κ → K)}
    (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hT : ∃ J : Ideal (MvPolynomial κ K), T = zeroLocus K J) :
    ∃ I : Ideal (MvPolynomial (ι ⊕ κ) K), affineProduct S T = zeroLocus K I := by
  obtain ⟨I, rfl⟩ := hS
  obtain ⟨J, rfl⟩ := hT
  let l : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inl
  let r : MvPolynomial κ K →ₐ[K] MvPolynomial (ι ⊕ κ) K := rename Sum.inr
  refine ⟨I.map l.toRingHom ⊔ J.map r.toRingHom, ?_⟩
  ext z
  change (z ∘ Sum.inl ∈ zeroLocus K I ∧ z ∘ Sum.inr ∈ zeroLocus K J) ↔ _
  constructor
  · rintro ⟨hl, hr⟩
    have hl' : I ≤ (RingHom.ker (eval z)).comap l.toRingHom := by
      intro f hf
      change eval z (rename Sum.inl f) = 0
      rw [eval_rename]
      exact hl f hf
    have hr' : J ≤ (RingHom.ker (eval z)).comap r.toRingHom := by
      intro f hf
      change eval z (rename Sum.inr f) = 0
      rw [eval_rename]
      exact hr f hf
    exact sup_le (Ideal.map_le_iff_le_comap.mpr hl') (Ideal.map_le_iff_le_comap.mpr hr')
  · intro hz
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · change eval (z ∘ Sum.inl) f = 0
      rw [← eval_rename Sum.inl z]
      exact hz _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem l.toRingHom hf))
    · change eval (z ∘ Sum.inr) f = 0
      rw [← eval_rename Sum.inr z]
      exact hz _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem r.toRingHom hf))

noncomputable def affinePolynomialsToCoordinateRing (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) : MvPolynomial κ K →ₐ[K] AffineCoordinateRing S :=
  (Ideal.Quotient.mkₐ K (vanishingIdeal K S)).comp (bind₁ P)

theorem affinePolynomialsToCoordinateRing_eq_zero_iff (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) (f : MvPolynomial κ K) :
    affinePolynomialsToCoordinateRing S P f = 0 ↔
      f ∈ vanishingIdeal K ((fun y i => eval y (P i)) '' S) := by
  change Ideal.Quotient.mk _ (bind₁ P f) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    change aeval (fun i => aeval x (P i)) f = 0
    rw [← aeval_bind₁ x P]
    exact h x hx
  · intro h x hx
    rw [aeval_bind₁]
    exact h _ ⟨x, hx, rfl⟩

noncomputable def affineCoordinateRingPullback (S : Set (ι → K))
    (P : κ → MvPolynomial ι K) :
    AffineCoordinateRing ((fun y i => eval y (P i)) '' S) →ₐ[K] AffineCoordinateRing S :=
  Ideal.Quotient.liftₐ _ (affinePolynomialsToCoordinateRing S P) (fun f =>
    (affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mpr)

theorem affineCoordinateRingPullback_injective (S : Set (ι → K)) (P : κ → MvPolynomial ι K) :
    Function.Injective (affineCoordinateRingPullback S P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((affinePolynomialsToCoordinateRing_eq_zero_iff S P f).mp ha)

theorem ringKrullDim_le_of_injective_finiteType_domains {A B : Type}
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra K A] [Algebra K B]
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (φ : A →ₐ[K] B) (hφ : Function.Injective φ) :
    ringKrullDim A ≤ ringKrullDim B := by
  obtain ⟨d, hd, ht⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  obtain ⟨e, he, hu⟩ := exists_dimension_eq_trdeg (K := K) (A := B)
  rw [hd, he]
  have h := trdeg_le_of_injective φ hφ
  rw [ht, hu] at h
  exact_mod_cast h

theorem affineCoordinateRing_dim_image_le [Finite ι] [Finite κ]
    (S : Set (ι → K)) [(vanishingIdeal K S).IsPrime] (P : κ → MvPolynomial ι K) :
    ringKrullDim (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) ≤
      ringKrullDim (AffineCoordinateRing S) := by
  let pull := affineCoordinateRingPullback S P
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing ((fun y i => eval y (P i)) '' S)) :=
    Function.Injective.isDomain pull (affineCoordinateRingPullback_injective S P)
  exact ringKrullDim_le_of_injective_finiteType_domains pull (affineCoordinateRingPullback_injective S P)

end AffineProduct
section AffineSetDimension
variable {K ι : Type} [Field K]
theorem affineCoordinateRing_dim_mono {S T : Set (ι → K)} (h : S ⊆ T) :
    ringKrullDim (AffineCoordinateRing S) ≤ ringKrullDim (AffineCoordinateRing T) :=
  ringKrullDim_le_of_surjective _
    (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono (k := K) h))

theorem affineCoordinateRing_dim_le_of_finite_cover {J : Type} [Finite J]
    {S : Set (ι → K)} (T : J → Set (ι → K)) {d : WithBot ℕ∞}
    (hST : S ⊆ ⋃ j, T j) (hT : ∀ j, ringKrullDim (AffineCoordinateRing (T j)) ≤ d) :
    ringKrullDim (AffineCoordinateRing S) ≤ d := by
  classical
  let : Fintype J := Fintype.ofFinite J
  apply (affineCoordinateRing_dim_mono hST).trans
  rw [show (⋃ j, T j) = ⋃ j ∈ (Finset.univ : Finset J), T j by ext; simp]
  exact affineCoordinateRing_dim_le_of_finset_cover Finset.univ T d (fun j _ => hT j)

theorem vanishingIdeal_eq_of_affineCoordinateRing_dim_le [Finite ι]
    {S T : Set (ι → K)} [(vanishingIdeal K T).IsPrime] (h : S ⊆ T)
    (hd : ringKrullDim (AffineCoordinateRing T) ≤ ringKrullDim (AffineCoordinateRing S)) :
    vanishingIdeal K S = vanishingIdeal K T := by
  let I := vanishingIdeal K T
  let J := vanishingIdeal K S
  let hIJ : I ≤ J := vanishingIdeal_anti_mono h
  let A := AffineCoordinateRing T
  let : IsDomain A := Ideal.Quotient.isDomain _
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ (Ne.symm hne))
  let a : A := Ideal.Quotient.mk I f
  have ha : a ≠ 0 := fun h0 => hf' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hb : Ideal.Quotient.factor hIJ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have hs := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (mem_nonZeroDivisors_of_ne_zero ha) hb
  obtain ⟨d, hdA, _⟩ := exists_dimension_eq_trdeg (K := K) (A := A)
  have hh : ringKrullDim A + 1 ≤ ringKrullDim A := (add_le_add hd le_rfl).trans hs
  rw [hdA, ← Nat.cast_one, ← Nat.cast_add] at hh
  exact (Nat.not_succ_le_self d) (by exact_mod_cast hh)

end AffineSetDimension
theorem affineCoordinateRing_add_le_dim_of_fibers
    {K ι κ : Type} [Field K] [Infinite K] [Finite ι] [Finite κ] {e d : ℕ}
    (S : Set ((ι ⊕ κ) → K))
    (T : Set (ι → K))
    (hT : (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing T))
    (h : ∀ x ∈ T, (d : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing {y | Sum.elim x y ∈ S})) :
    ((e + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing S) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  let V (x : ι → K) := {y : κ → K | Sum.elim x y ∈ S}
  let T' (j : Fin d → κ) := {x ∈ T |
    vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) = ⊥}
  have hcover : T ⊆ ⋃ j, T' j := by
    intro x hx
    obtain ⟨j, hj⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (V x)).mp (h x hx)
    exact Set.mem_iUnion.mpr ⟨j, hx, hj⟩
  have hex : ∃ j, (e : WithBot ℕ∞) ≤ ringKrullDim (AffineCoordinateRing (T' j)) := by
    by_contra! hn
    let f (j : Fin d → κ) := ringKrullDim (AffineCoordinateRing (T' j))
    let D := Finset.univ.sup f
    have ht : ringKrullDim (AffineCoordinateRing T) ≤ D :=
      affineCoordinateRing_dim_le_of_finite_cover T' hcover
        (fun j => Finset.le_sup (f := f) (Finset.mem_univ j))
    have hD : D < (e : WithBot ℕ∞) :=
      (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr (fun j _ => hn j)
    exact (not_lt_of_ge hT) (ht.trans_lt hD)
  obtain ⟨j, hj⟩ := hex
  obtain ⟨i, hi⟩ := (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection (T' j)).mp hj
  let p : Fin e ⊕ Fin d → ι ⊕ κ := Sum.map i j
  let F : ((ι ⊕ κ) → K) → (Fin e ⊕ Fin d → K) := fun z => z ∘ p
  have hF : vanishingIdeal K (F '' S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext
    intro z
    let v : Fin d → K := z ∘ Sum.inr
    let g := bind₁ (Sum.elim X (C ∘ v)) f
    have hg : g ∈ vanishingIdeal K ((fun x : ι → K => x ∘ i) '' T' j) := by
      rintro _ ⟨x, hx, rfl⟩
      change eval (x ∘ i) g = 0
      rw [eval_affineProduct_left]
      have hf' : bind₁ (Sum.elim (C ∘ (x ∘ i)) X) f ∈
          vanishingIdeal K ((fun y : κ → K => y ∘ j) '' V x) := by
        rintro _ ⟨y, hy, rfl⟩
        change eval (y ∘ j) (bind₁ _ f) = 0
        rw [eval_affineProduct_right]
        have he : Sum.elim (x ∘ i) (y ∘ j) = F (Sum.elim x y) := by
          funext t; cases t <;> rfl
        rw [he]
        exact hf _ ⟨_, hy, rfl⟩
      rw [hx.2, Ideal.mem_bot] at hf'
      rw [← eval_affineProduct_right, hf', map_zero]
    rw [hi, Ideal.mem_bot] at hg
    change eval z f = 0
    rw [← affineProduct_eq_sumElim z, ← eval_affineProduct_left]
    change eval (z ∘ Sum.inl) g = 0
    rw [hg, map_zero]
  let ed : Fin (e + d) ≃ Fin e ⊕ Fin d := finSumFinEquiv.symm
  apply (affineCoordinateRing_dim_ge_iff_dense_coordinate_projection S).mpr
  refine ⟨p ∘ ed, ?_⟩
  rw [show (fun x : (ι ⊕ κ) → K => x ∘ p ∘ ed) '' S =
      (fun y : (Fin e ⊕ Fin d) → K => y ∘ ed) '' (F '' S) by
    rw [Set.image_image]
    rfl]
  apply eq_bot_iff.mpr
  intro f hf
  apply Ideal.mem_bot.mpr
  have hf' : rename ed f ∈ vanishingIdeal K (F '' S) := by
    intro y hy
    change eval y (rename ed f) = 0
    rw [eval_rename]
    exact hf _ ⟨y, hy, rfl⟩
  rw [hF, Ideal.mem_bot] at hf'
  exact rename_injective _ ed.injective (hf'.trans (map_zero _).symm)

theorem add_dim_le_affineProduct_dim {K ι κ : Type} [Field K] [Infinite K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (T : Set (κ → K))
    [(vanishingIdeal K S).IsPrime] [(vanishingIdeal K T).IsPrime] :
    ringKrullDim (AffineCoordinateRing S) + ringKrullDim (AffineCoordinateRing T) ≤
      ringKrullDim (AffineCoordinateRing (affineProduct S T)) := by
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing T) := Ideal.Quotient.isDomain _
  obtain ⟨e, he, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing S)
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing T)
  rw [he, hd, ← Nat.cast_add]
  refine affineCoordinateRing_add_le_dim_of_fibers (affineProduct S T) S he.ge fun x hx => ?_
  have hf : {y | Sum.elim x y ∈ affineProduct S T} = T := by
    ext y
    change ((fun i => x i) ∈ S ∧ (fun i => y i) ∈ T) ↔ y ∈ T
    exact and_iff_right hx
  rw [hf]
  exact hd.ge

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
section MatrixConjugationDominance
variable {K : Type} [Field K] {n : ℕ}
theorem matrixPairEntries_injective :
    Function.Injective (matrixPairEntries (K := K) (n := n)) := by
  intro g h he
  apply Units.ext
  ext i j
  exact congrFun he (false, i, j)

noncomputable def matrixConjugationPairPolynomials (s : KacMatrixGroup K n) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K
  | (false, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * s.val.map C *
      matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j
  | (true, i, j) =>
    (matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
      s.inv.map C * matrixPairVariablesAt K n Sum.inl true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K)) i j

theorem eval_matrixConjugationPairPolynomials
    (s g c : KacMatrixGroup K n) (x : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K)
    (hg : x ∘ Sum.inl = matrixPairEntries g) (hc : x ∘ Sum.inr = matrixPairEntries c) :
    (fun i => eval x (matrixConjugationPairPolynomials s i)) =
      matrixPairEntries (MulAut.conj g (s * c)) := by
  funext bi
  obtain ⟨b, i, j⟩ := bi
  cases b
  · change (((matrixPairVariablesAt K n Sum.inl false * s.val.map C *
        matrixPairVariablesAt K n Sum.inr false * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt, eval_matrix_C, hg, hc,
      pairMatrix, matrixPairEntries, MulAut.conj_apply, Units.val_mul, mul_assoc]
    rfl
  · change (((matrixPairVariablesAt K n Sum.inl false * matrixPairVariablesAt K n Sum.inr true *
        s.inv.map C * matrixPairVariablesAt K n Sum.inl true).map (eval x)) i j) = _
    simp only [Matrix.map_mul, eval_matrixPairVariablesAt, eval_matrix_C, hg, hc, pairMatrix, matrixPairEntries]
    change _ = ((g * (s * c) * g⁻¹)⁻¹).val i j
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    rfl

theorem matrixConjugationPair_range (J C : Subgroup (KacMatrixGroup K n))
    (s : KacMatrixGroup K n) :
    (fun x i => eval x (matrixConjugationPairPolynomials s i)) ''
        affineProduct (matrixPairLocus J) (matrixPairLocus C) =
      Set.range (fun gc : J × C => matrixPairEntries (MulAut.conj gc.1.1 (s * gc.2.1))) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := hz.1
    obtain ⟨c, hc⟩ := hz.2
    exact ⟨(g, c), (eval_matrixConjugationPairPolynomials s g.1 c.1 z hg.symm hc.symm).symm⟩
  · rintro ⟨⟨g, c⟩, rfl⟩
    exact ⟨_, sumElim_mem_affineProduct ⟨g, rfl⟩ ⟨c, rfl⟩,
      eval_matrixConjugationPairPolynomials s g.1 c.1 _ rfl rfl⟩

noncomputable def matrixTranslateAndOnePolynomials (g : KacMatrixGroup K n) :
    MatrixPairIndices n ⊕ MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K
  | Sum.inl (false, i, j) =>
    (g.val.map C * matrixPairVariablesAt K n id false :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inl (true, i, j) =>
    (matrixPairVariablesAt K n id true * g.inv.map C :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i j
  | Sum.inr i => C (matrixPairEntries (1 : KacMatrixGroup K n) i)

theorem eval_matrixTranslateAndOnePolynomials
    (g h : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries h) (matrixTranslateAndOnePolynomials g i)) =
      Sum.elim (matrixPairEntries (g * h)) (matrixPairEntries (1 : KacMatrixGroup K n)) := by
  funext i
  rcases i with ⟨b, i, j⟩ | i
  · cases b
    · change ((g.val.map C * matrixPairVariablesAt K n id false).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, eval_matrix_C, eval_matrixPairVariablesAt]
      rfl
    · change ((matrixPairVariablesAt K n id true * g.inv.map C).map (eval (matrixPairEntries h))) i j = _
      rw [Matrix.map_mul, eval_matrix_C, eval_matrixPairVariablesAt]
      rfl
  · exact eval_C _

theorem dim_matrixPairLocus_times_one_le_identityComponent
    (G : Subgroup (KacMatrixGroup K n)) (hG : MatrixZariskiClosed G) :
    ringKrullDim (AffineCoordinateRing
      (Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)))) ≤
      ringKrullDim (AffineCoordinateRing (matrixPairLocus (matrixIdentityComponent G))) := by
  classical
  let H := matrixIdentityComponent G
  let N := H.subgroupOf G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let repr (q : G ⧸ N) : G := Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrepr (q : G ⧸ N) : QuotientGroup.mk' N (repr q) = q :=
    Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let T (q : G ⧸ N) := (fun x i => eval x (matrixTranslateAndOnePolynomials (repr q).1 i)) '' matrixPairLocus H
  let : (vanishingIdeal K (matrixPairLocus H)).IsPrime :=
    (matrixZariski_irreducible_univ_iff H).mp (matrixZariskiClosed_irreducible_matrixIdentityComponent hG).2
  apply affineCoordinateRing_dim_le_of_finite_cover T
  · rintro z ⟨g, rfl⟩
    let q := QuotientGroup.mk' N g
    let a : G := (repr q)⁻¹ * g
    have ha : a ∈ N := QuotientGroup.eq.mp (hrepr q)
    have he : repr q * a = g := by simp [a]
    refine Set.mem_iUnion.mpr ⟨q, _, ⟨⟨a.1, ha⟩, rfl⟩, ?_⟩
    change (fun i => eval (matrixPairEntries a.1) (matrixTranslateAndOnePolynomials (repr q).1 i)) =
      Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n))
    rw [eval_matrixTranslateAndOnePolynomials, show (repr q).1 * a.1 = g.1 from congrArg Subtype.val he]
  · intro q
    exact affineCoordinateRing_dim_image_le (matrixPairLocus H) (matrixTranslateAndOnePolynomials (repr q).1)

theorem vanishingIdeal_matrixConjugation_connectedCentralizer_eq
    [IsAlgClosed K]
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    (s : J) (hps : IsSS s.1) :
    let C := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1})
    vanishingIdeal K (Set.range fun gc : J × C =>
      matrixPairEntries (MulAut.conj gc.1.1 (s.1 * gc.2.1))) =
      vanishingIdeal K (matrixPairLocus J) := by
  classical
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let C := matrixIdentityComponent G
  let A := matrixPairLocus J
  let B := matrixPairLocus C
  let S := affineProduct A B
  let P := matrixConjugationPairPolynomials s.1
  let F := fun x i => eval x (P i)
  let x := Sum.elim (matrixPairEntries (1 : KacMatrixGroup K n))
    (matrixPairEntries (1 : KacMatrixGroup K n))
  have hx : x ∈ S :=
    sumElim_mem_affineProduct (⟨1, rfl⟩ : matrixPairEntries _ ∈ A)
      (⟨1, rfl⟩ : matrixPairEntries _ ∈ B)
  have hG : MatrixZariskiClosed G := matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer _)
  obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hG
  have hS := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C).mp hC)
  let : (vanishingIdeal K A).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff C).mp hCi
  let : (vanishingIdeal K S).IsPrime := vanishingIdeal_affineProduct_isPrime A B
  obtain ⟨f, hf, hsep⟩ := exists_polynomial_isolating_conjugation_fiber s.1 hps
  let r : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr f
  have hr : eval x r ≠ 0 := by
    change eval x (rename Sum.inr f) ≠ 0
    rw [eval_rename]
    exact hf
  have hFs : F x = matrixPairEntries s.1 := by
    change (fun i => eval x (matrixConjugationPairPolynomials s.1 i)) = _
    rw [eval_matrixConjugationPairPolynomials s.1 1 1 x rfl rfl]
    simp
  have hfiber (y : _) (hy : y ∈ S) (hFy : F y = F x) (hyr : eval y r ≠ 0) :
      y ∈ Set.range fun g : G => Sum.elim (matrixPairEntries g.1)
        (matrixPairEntries (1 : KacMatrixGroup K n)) := by
    obtain ⟨g, hg⟩ := hy.1
    obtain ⟨c, hc⟩ := hy.2
    have hcG := matrixIdentityComponent_le G c.2
    have hcomm : Commute s.1 c.1 := (Subgroup.mem_centralizer_singleton_iff.mp hcG.2).symm
    have hce : eval (matrixPairEntries c.1) f ≠ 0 := by
      change eval y (rename Sum.inr f) ≠ 0 at hyr
      rwa [eval_rename, ← hc] at hyr
    have hconj := (eval_matrixConjugationPairPolynomials s.1 g.1 c.1 y hg.symm hc.symm).symm.trans (hFy.trans hFs)
    obtain ⟨hc1, hgG⟩ := (hsep c.1 g.1 hcomm hce).mp (matrixPairEntries_injective hconj)
    refine ⟨⟨g.1, g.2, Subgroup.mem_centralizer_singleton_iff.mpr hgG.symm.eq⟩, ?_⟩
    change Sum.elim (matrixPairEntries g.1) (matrixPairEntries (1 : KacMatrixGroup K n)) = y
    change matrixPairEntries g.1 = y ∘ Sum.inl at hg
    change matrixPairEntries c.1 = y ∘ Sum.inr at hc
    rw [hg, ← hc1, hc]
    exact affineProduct_eq_sumElim y
  have hle := affineCoordinateRing_dim_le_add_image_fiber S hS P hx r hr
  have hfd := (affineCoordinateRing_dim_mono (show {y ∈ S | F y = F x ∧ eval y r ≠ 0} ⊆ _ from
      fun y hy => hfiber y hy.1 hy.2.1 hy.2.2)).trans (dim_matrixPairLocus_times_one_le_identityComponent G hG)
  have hdim : ringKrullDim (AffineCoordinateRing A) + ringKrullDim (AffineCoordinateRing B) ≤
      ringKrullDim (AffineCoordinateRing (F '' S)) + ringKrullDim (AffineCoordinateRing B) :=
    (add_dim_le_affineProduct_dim A B).trans (hle.trans (add_le_add le_rfl hfd))
  let : IsDomain (AffineCoordinateRing B) := Ideal.Quotient.isDomain _
  obtain ⟨d, hd, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing B)
  let : IsDomain (AffineCoordinateRing A) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing S) := Ideal.Quotient.isDomain _
  let : IsDomain (AffineCoordinateRing (F '' S)) :=
    Function.Injective.isDomain (affineCoordinateRingPullback S P) (affineCoordinateRingPullback_injective S P)
  obtain ⟨a, ha, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing A)
  obtain ⟨b, hb, _⟩ := exists_dimension_eq_trdeg (K := K) (A := AffineCoordinateRing (F '' S))
  rw [hd, ha, hb, ← Nat.cast_add, ← Nat.cast_add] at hdim
  have hab : a + d ≤ b + d := by exact_mod_cast hdim
  have hdim' : ringKrullDim (AffineCoordinateRing A) ≤ ringKrullDim (AffineCoordinateRing (F '' S)) := by
    rw [ha, hb]
    exact_mod_cast (Nat.le_of_add_le_add_right hab)
  have hI : F '' S = _ := matrixConjugationPair_range J C s.1
  change vanishingIdeal K (Set.range _) = vanishingIdeal K A
  rw [← hI]
  apply vanishingIdeal_eq_of_affineCoordinateRing_dim_le _ hdim'
  rw [hI]
  rintro _ ⟨⟨g, c⟩, rfl⟩
  exact ⟨⟨_, J.mul_mem (J.mul_mem g.2 (J.mul_mem s.2 (matrixIdentityComponent_le G c.2).1)) (J.inv_mem g.2)⟩, rfl⟩

end MatrixConjugationDominance
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
theorem exists_basicOpen_of_constructible {R : Type*} [CommRing R] [IsDomain R]
    (S : Set (PrimeSpectrum R)) (hS : Topology.IsConstructible S)
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ S) :
    ∃ r : R, r ≠ 0 ∧ ∀ x : PrimeSpectrum R, r ∉ x.asIdeal → x ∈ S := by
  obtain ⟨parts, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hS
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus] at hgen
  obtain ⟨part, hp, hV, hD⟩ := hgen
  have hzero (i : Fin part.n) : part.g i = 0 := Ideal.mem_bot.mp (hV (Set.mem_range_self i))
  have hnon : part.f ≠ 0 := by
    intro H
    exact hD (fun z hz => by rw [Set.mem_singleton_iff.mp hz, H]; exact Ideal.zero_mem _)
  refine ⟨part.f, hnon, fun x hx => ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus]
  refine ⟨part, hp, ?_, ?_⟩
  · rintro y ⟨i, rfl⟩
    rw [hzero]
    exact Ideal.zero_mem _
  · exact fun H => hx (H (Set.mem_singleton _))

theorem polynomial_image_principalOpen_contains_principalOpen
    {K ι κ : Type} [Field K] [IsAlgClosed K] [Finite ι] [Finite κ]
    (S : Set (ι → K)) (hS : ∃ I : Ideal (MvPolynomial ι K), S = zeroLocus K I)
    (hprime : (vanishingIdeal K S).IsPrime)
    (P : κ → MvPolynomial ι K) (q : MvPolynomial ι K) (hq : q ∉ vanishingIdeal K S) :
    let F (x : ι → K) (i : κ) := eval x (P i)
    ∃ r : MvPolynomial κ K, r ∉ vanishingIdeal K (F '' S) ∧
      ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' S)), eval y r ≠ 0 →
        ∃ x ∈ S, eval x q ≠ 0 ∧ F x = y := by
  let F (x : ι → K) (i : κ) := eval x (P i)
  let T := F '' S
  let A := AffineCoordinateRing T
  let B := AffineCoordinateRing S
  let mA := Ideal.Quotient.mkₐ K (vanishingIdeal K T)
  let mB := Ideal.Quotient.mkₐ K (vanishingIdeal K S)
  let φ : A →ₐ[K] B := affineCoordinateRingPullback S P
  let : (vanishingIdeal K S).IsPrime := hprime
  let : IsDomain B := Ideal.Quotient.isDomain _
  let : IsDomain A := Function.Injective.isDomain φ (affineCoordinateRingPullback_injective S P)
  have ht : φ.toRingHom.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K A)
    rw [show φ.toRingHom.comp (algebraMap K A) = algebraMap K B from RingHom.ext φ.commutes]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let U : Set (PrimeSpectrum B) := PrimeSpectrum.basicOpen (mB q)
  have hU : Topology.IsConstructible U := PrimeSpectrum.isConstructible_basicOpen
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.comap φ.toRingHom '' U := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_, ?_⟩
    · change mB q ∉ (⊥ : Ideal B)
      exact fun h => hq (Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp h))
    · apply PrimeSpectrum.ext
      change Ideal.comap φ.toRingHom ⊥ = ⊥
      rw [← RingHom.ker_eq_comap_bot]
      exact (RingHom.injective_iff_ker_eq_bot _).mp (affineCoordinateRingPullback_injective S P)
  obtain ⟨r', hr', hrOpen⟩ := exists_basicOpen_of_constructible _
    (PrimeSpectrum.isConstructible_comap_image (RingHom.FinitePresentation.of_finiteType.mp ht) hU) hgen
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := vanishingIdeal K T) r'
  change mA r = r' at hr
  refine ⟨r, fun h => hr' (hr.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h)), ?_⟩
  intro y hy hyr
  let e : A →ₐ[K] K := Ideal.Quotient.liftₐ _ (aeval y) (fun f hf => hy f hf)
  let z := PrimeSpectrum.comap e.toRingHom (IsLocalRing.closedPoint K)
  have hzr : r' ∉ z.asIdeal := by
    intro h
    change e r' ∈ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at h
    rw [← hr, closedPoint_field_asIdeal, Ideal.mem_bot] at h
    exact hyr h
  obtain ⟨b, hb, hbU⟩ := exists_ring_lift_of_comap_eq φ.toRingHom ht e.toRingHom hU (hrOpen z hzr)
  obtain ⟨x, hx, hxe⟩ := exists_affinePoint_of_lift hS φ e b hb
  have heval (f : MvPolynomial ι K) : b (mB f) = eval x f := hxe f
  refine ⟨x, hx, ?_, funext fun i => ?_⟩
  · change b (mB q) ∉ (IsLocalRing.closedPoint K : PrimeSpectrum K).asIdeal at hbU
    rwa [closedPoint_field_asIdeal, Ideal.mem_bot, heval] at hbU
  · have hi := DFunLike.congr_fun hb (mA (X i))
    change b (mB (bind₁ P (X i))) = aeval y (X i) at hi
    rw [bind₁_X_right, aeval_X, heval] at hi
    exact hi

end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
section MatrixPrimaryPower
variable {K : Type} [Field K] {n : ℕ}
noncomputable def matrixPowerPairPolynomials (e : ℕ) :
    MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K :=
  fun i => (pairVariables K n i.1 ^ e) i.2.1 i.2.2

theorem eval_matrixPowerPairPolynomials (e : ℕ) (g : KacMatrixGroup K n) :
    (fun i => eval (matrixPairEntries g) (matrixPowerPairPolynomials e i)) =
      matrixPairEntries (g ^ e) := by
  funext i
  obtain ⟨b, i, j⟩ := i
  change (((pairVariables K n b) ^ e).map (eval (matrixPairEntries g))) i j = _
  rw [Matrix.map_pow, eval_pairVariables]
  cases b
  · exact congrArg (fun A : Matrix (Fin n) (Fin n) K => A i j)
      (Units.val_pow_eq_pow_val g e).symm
  · change (g.inv ^ e) i j = ((g ^ e)⁻¹).val i j
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    rfl

theorem continuous_matrixZariski_pow (e : ℕ) (J : Subgroup (KacMatrixGroup K n)) :
    @Continuous J J (matrixZariski J) (matrixZariski J) (fun g : J => g ^ e) := by
  apply continuous_matrixZariski_of_polynomials _ (matrixPowerPairPolynomials e)
  intro g i
  exact (congrFun (eval_matrixPowerPairPolynomials e g.1) i).symm

theorem vanishingIdeal_matrixPower_eq {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (m : ℕ) (hm : (m : K) ≠ 0) :
    let F (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) :=
      eval x (matrixPowerPairPolynomials m i)
    vanishingIdeal K (F '' matrixPairLocus J) = vanishingIdeal K (matrixPairLocus J) := by
  let S := matrixPairLocus J
  let P := matrixPowerPairPolynomials (K := K) (n := n) m
  let F (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) := eval x (P i)
  let x := matrixPairEntries (1 : KacMatrixGroup K n)
  let r := matrixGeometricSumDet K n m
  have hx : x ∈ S := ⟨1, rfl⟩
  have hr : eval x r ≠ 0 := eval_matrixGeometricSumDet_one m hm
  have hfx : F x = x := by
    change (fun i => eval (matrixPairEntries (1 : KacMatrixGroup K n)) (matrixPowerPairPolynomials m i)) = _
    rw [eval_matrixPowerPairPolynomials, one_pow]
  have hs {y : MatrixPairIndices n → K} (hy : y ∈ S) (he : F y = F x) (hf : eval y r ≠ 0) : y = x := by
    obtain ⟨g, rfl⟩ := hy
    change (fun i => eval (matrixPairEntries g.1) (matrixPowerPairPolynomials m i)) = _ at he
    rw [eval_matrixPowerPairPolynomials, hfx] at he
    have hg := matrix_eq_one_of_power_of_geometricSumDet_ne_zero m g.1
      (matrixPairEntries_injective he) hf
    exact congrArg matrixPairEntries hg
  have hsub : F '' S ⊆ S := by
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g ^ m, ?_⟩
    exact (eval_matrixPowerPairPolynomials m g.1).symm
  have hd : ringKrullDim (AffineCoordinateRing {x}) = 0 := by
    have he : vanishingIdeal K {x} = RingHom.ker (eval x) := Ideal.ext fun f =>
      mem_vanishingIdeal_singleton_iff x f
    change ringKrullDim (MvPolynomial (MatrixPairIndices n) K ⧸ vanishingIdeal K {x}) = 0
    rw [he,
      (RingHom.quotientKerEquivOfSurjective (f := eval x) (fun a => ⟨C a, eval_C a⟩)).ringKrullDim,
      ringKrullDim_eq_zero_of_field]
  let : (vanishingIdeal K S).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  have hle := affineCoordinateRing_dim_le_add_image_fiber S
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ) P hx r hr
  have hfiber : {y ∈ S | F y = F x ∧ eval y r ≠ 0} ⊆ {x} :=
    fun y hy => Set.mem_singleton_iff.mpr (hs hy.1 hy.2.1 hy.2.2)
  refine vanishingIdeal_eq_of_affineCoordinateRing_dim_le hsub ?_
  have hb := hle.trans (add_le_add le_rfl ((affineCoordinateRing_dim_mono hfiber).trans_eq hd))
  simpa only [add_zero] using hb

theorem exists_exp (K : Type) [Field K] (N : ℕ) (hN : N ≠ 0) :
    ∃ e m : ℕ, N = e * m ∧ (m : K) ≠ 0 ∧ ∀ x : K, x ^ e = 1 → x = 1 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | rfl
  · obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p h.ne_one
    refine ⟨p ^ k, m, he, fun h => hm ((CharP.cast_eq_zero_iff K p m).mp h), fun x hx => ?_⟩
    let : Fact p.Prime := ⟨h⟩
    have := sub_pow_char_pow (R := K) (p := p) (n := k) x 1
    rw [hx, one_pow, sub_self] at this
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_pos h.pos k).ne').mp this)
  · let := CharP.charP_to_charZero K
    exact ⟨1, N, (one_mul N).symm, Nat.cast_ne_zero.mpr hN, fun x hx => by simpa using hx⟩

theorem mem_of_pow_mem {H : Subgroup (KacMatrixGroup K n)} (hH : MatrixZariskiClosed H)
    {s : KacMatrixGroup K n} (hs : IsSS s) {e : ℕ} (he : ∀ x : K, x ^ e = 1 → x = 1)
    (h : s ^ e ∈ H) : s ∈ H := by
  obtain ⟨P, d, rfl⟩ := hs
  rw [← map_pow] at h
  rw [mem_matrixDiagonalEmbedding_comap_iff_relations P H hH] at h ⊢
  intro a ha
  have := h a ha
  rw [map_pow] at this
  exact Units.ext (he _ (by simpa using congrArg Units.val this))

theorem matrix_conj_mem_identityComponent_of_power
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (s : J) (hps : IsSS s.1) :
    let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
    let C := matrixIdentityComponent G
    ∃ m : ℕ, (m : K) ≠ 0 ∧ ∀ c ∈ C, ∀ z ∈ G, z ^ m = s.1 * c → s.1 ∈ C := by
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let C := matrixIdentityComponent G
  let N := C.subgroupOf G
  let : N.Normal := (matrixIdentityComponent_normal_finite G).1
  let : Finite (G ⧸ N) := (matrixIdentityComponent_normal_finite G).2
  let q := QuotientGroup.mk' N
  obtain ⟨e, m, he, hm, hroot⟩ := exists_exp K (Nat.card (G ⧸ N)) (Nat.card_pos (α := G ⧸ N)).ne'
  refine ⟨m, hm, ?_⟩
  intro c hc z hz h
  let s' : G := ⟨s.1, s.2, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl _).eq⟩
  let c' : G := ⟨c, matrixIdentityComponent_le G hc⟩
  let z' : G := ⟨z, hz⟩
  have hc' : q c' = 1 := (QuotientGroup.eq_one_iff c').mpr hc
  have hz' : z' ^ m = s' * c' := Subtype.ext h
  have hqs : (q z') ^ m = q s' := by
    rw [← map_pow, hz', map_mul, hc', mul_one]
  have hqsp : q (s' ^ e) = 1 := by
    rw [map_pow, ← hqs, ← pow_mul, mul_comm m, ← he]
    exact pow_card_eq_one'
  have hC := (matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s.1}))).1
  exact mem_of_pow_mem hC hps hroot ((QuotientGroup.eq_one_iff (s' ^ e)).mp hqsp)

end MatrixPrimaryPower
section RegularConjugates
variable {K : Type} [Field K] {n : ℕ}
theorem matrixZariski_isOpen_nonvanishing (J : Subgroup (KacMatrixGroup K n))
    (f : MvPolynomial (MatrixPairIndices n) K) :
    @IsOpen J (matrixZariski J) {g : J | eval (matrixPairEntries g.1) f ≠ 0} := by
  let : TopologicalSpace J := matrixZariski J
  apply isClosed_compl_iff.mp
  apply matrixZariski_isClosed_iff.mpr
  refine ⟨Ideal.span {f}, ?_⟩
  ext g
  simp [zeroLocus_span, aeval_eq_eval]

def matrixAdjoint : KacMatrixGroup K n →* Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun g := LinearMap.mulLeftRight K (g.val, g.inv)
  map_one' := by
    apply LinearMap.ext
    intro A
    change (1 : Matrix (Fin n) (Fin n) K) * A * 1 = A
    rw [one_mul, mul_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro A
    change g.val * h.val * A * (h.inv * g.inv) = g.val * (h.val * A * h.inv) * g.inv
    simp only [mul_assoc]

theorem matrixAdjoint_fixed_iff (g z : KacMatrixGroup K n) :
    matrixAdjoint g z.val = z.val ↔ Commute g z := by
  change g.val * z.val * g.inv = z.val ↔ g * z = z * g
  constructor
  · intro h
    apply Units.ext
    rw [Units.val_mul, Units.val_mul]
    simpa only [mul_assoc, g.inv_val, mul_one] using congrArg (· * g.val) h
  · intro h
    have h' := congrArg Units.val h
    rw [Units.val_mul, Units.val_mul] at h'
    rw [h', mul_assoc, g.val_inv, mul_one]

theorem exists_adjoint_projection (s : KacMatrixGroup K n) (hss : IsSS s) :
    ∃ Q : Module.End K (Matrix (Fin n) (Fin n) K), (matrixAdjoint s - 1) * Q = 0 ∧
      Q * (matrixAdjoint s - 1) = 0 ∧ ∀ {A}, matrixAdjoint s A = A → Q A = A := by
  classical
  obtain ⟨P, d, hd⟩ := hss
  let T : Module.End K (Matrix (Fin n) (Fin n) K) :=
    { toFun := fun B => Matrix.of fun i j => if d i = d j then B i j else 0
      map_add' := fun A B => by ext i j; by_cases h : d i = d j <;> simp [h]
      map_smul' := fun a B => by ext i j; by_cases h : d i = d j <;> simp [h] }
  have hT (B) (i j) : T B i j = if d i = d j then B i j else 0 := rfl
  let Δ := matrixAdjoint (diagonalMatrixUnits d)
  have hΔ (B : Matrix (Fin n) (Fin n) K) (i j) : Δ B i j = (d i).val * B i j * ((d j)⁻¹ : Kˣ).val := by
    have h1 : (diagonalMatrixUnits d).val = Matrix.diagonal (fun i => (d i).val) := rfl
    have h2 : (diagonalMatrixUnits d).inv = Matrix.diagonal (fun i => ((d i)⁻¹ : Kˣ).val) := by
      change ((diagonalMatrixUnits d)⁻¹).val = _
      rw [← map_inv]; rfl
    change ((diagonalMatrixUnits d).val * B * (diagonalMatrixUnits d).inv) i j = _
    rw [h1, h2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h1 : Δ * T = T := by
    apply LinearMap.ext; intro B; ext i j
    rw [Module.End.mul_apply, hΔ, hT]
    split_ifs with h
    · rw [h, mul_right_comm, Units.mul_inv, one_mul]
    · simp
  have h2 : T * Δ = T := by
    apply LinearMap.ext; intro B; ext i j
    rw [Module.End.mul_apply, hT, hT]
    split_ifs with h
    · rw [hΔ, h, mul_right_comm, Units.mul_inv, one_mul]
    · rfl
  have h3 {B} (h : Δ B = B) : T B = B := by
    ext i j
    rw [hT]
    split_ifs with hij
    · rfl
    · have := congrFun (congrFun h i) j
      rw [hΔ] at this
      by_contra hne
      apply hij
      have hB : B i j ≠ 0 := fun h => hne h.symm
      have h4 : (d i).val * B i j = B i j * (d j).val := by
        rw [← Units.mul_inv_eq_iff_eq_mul]; exact this
      rw [mul_comm] at h4
      exact Units.ext (mul_left_cancel₀ hB h4)
  let U := matrixAdjoint P
  let U' := matrixAdjoint P⁻¹
  have hU : U' * U = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hU' : U * U' = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hs : matrixAdjoint s = U * Δ * U' := by
    rw [← map_mul, ← map_mul, ← hd]; rfl
  refine ⟨U * T * U', ?_, ?_, ?_⟩
  · rw [hs, sub_mul, one_mul, sub_eq_zero]
    calc _ = U * (Δ * ((U' * U) * T)) * U' := by simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, h1]
  · rw [hs, mul_sub, mul_one, sub_eq_zero]
    calc _ = U * (T * ((U' * U) * Δ)) * U' := by simp only [mul_assoc]
      _ = _ := by rw [hU, one_mul, h2]
  · intro A hA
    rw [hs] at hA
    have h4 : Δ (U' A) = U' A := by
      have := congrArg U' hA
      change (U' * (U * Δ * U')) A = _ at this
      rwa [show U' * (U * Δ * U') = (U' * U) * (Δ * U') by simp only [mul_assoc], hU, one_mul] at this
    change U (T (U' A)) = A
    rw [h3 h4]
    exact LinearMap.congr_fun hU' A

theorem exists_polynomial_centralizer_le (s : KacMatrixGroup K n)
    (hss : IsSS s) :
    ∃ f : MvPolynomial (MatrixPairIndices n) K,
      eval (matrixPairEntries s) f ≠ 0 ∧
      ∀ x z : KacMatrixGroup K n, Commute s x → Commute x z →
        eval (matrixPairEntries x) f ≠ 0 → Commute s z := by
  let D := matrixAdjoint s
  obtain ⟨Q, hleft, hright, hfixed⟩ : ∃ Q : Module.End K (Matrix (Fin n) (Fin n) K), (D - 1) * Q = 0 ∧ Q * (D - 1) = 0 ∧ ∀ {A}, D A = A → Q A = A := exists_adjoint_projection s hss
  let F (x : KacMatrixGroup K n) := matrixAdjoint x - 1 + Q
  let b := Matrix.stdBasis K (Fin n) (Fin n)
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
    fun i j => (pairVariables K n false * (b j).map C * pairVariables K n true :
      Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i.1 i.2 +
      C ((Q (b j) - b j) i.1 i.2)
  have hM (x : KacMatrixGroup K n) : eval (matrixPairEntries x) M.det = (F x).det := by
    rw [RingHom.map_det, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change eval (matrixPairEntries x) (M i j) = (F x (b j)) i.1 i.2
    simp only [M, map_add, eval_C]
    have H := congrArg (fun A : Matrix (Fin n) (Fin n) K => A i.1 i.2)
      (show (pairVariables K n false * (b j).map C * pairVariables K n true).map
        (eval (matrixPairEntries x)) = x.val * b j * x.inv by
          rw [Matrix.map_mul, Matrix.map_mul, eval_pairVariables, eval_pairVariables, eval_matrix_C]
          rfl)
    change eval (matrixPairEntries x)
      ((pairVariables K n false * (b j).map C * pairVariables K n true :
        Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K)) i.1 i.2) = _ at H
    rw [H]
    change (x.val * b j * x.inv) i.1 i.2 + ((Q (b j)) i.1 i.2 - (b j) i.1 i.2) =
      (x.val * b j * x.inv) i.1 i.2 - (b j) i.1 i.2 + (Q (b j)) i.1 i.2
    abel
  refine ⟨M.det, ?_, ?_⟩
  · rw [hM]
    intro hn
    refine (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hn) (LinearMap.ker_eq_bot'.mpr ?_)
    intro A hA
    have hQA : Q A = 0 := by
      have hh : D (Q A) - Q A = 0 := congrArg (fun B => B A) hleft
      have hz := congrArg (fun B => Q B) hA
      have hq : Q ((D - 1) A) = 0 := congrArg (fun B => B A) hright
      change Q ((D - 1) A + Q A) = Q 0 at hz
      rw [map_add, hq, zero_add, map_zero, hfixed (sub_eq_zero.mp hh)] at hz
      exact hz
    have hDA : D A = A := by
      change D A - A + Q A = 0 at hA
      rwa [hQA, add_zero, sub_eq_zero] at hA
    have hz := hfixed hDA ▸ hQA
    exact hz
  · intro x z hs hx hn
    rw [hM] at hn
    have hker : (F x).ker = ⊥ := not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
    have hxz := (matrixAdjoint_fixed_iff x z).mpr hx
    have hcomm : Commute (matrixAdjoint x - 1) (D - 1) :=
      ((hs.symm.map matrixAdjoint).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
    have hzero : F x ((D - 1) z.val) = 0 := by
      change ((matrixAdjoint x - 1 + Q) * (D - 1)) z.val = 0
      rw [add_mul, hright, add_zero, hcomm.eq, Module.End.mul_apply]
      change (D - 1) (matrixAdjoint x z.val - z.val) = 0
      rw [hxz, sub_self, map_zero]
    apply (matrixAdjoint_fixed_iff s z).mp
    exact sub_eq_zero.mp (LinearMap.ker_eq_bot'.mp hker _ hzero)

theorem matrix_conjugation_contains_open [IsAlgClosed K]
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (s : J)
    (hps : IsSS s.1) (q : MvPolynomial (MatrixPairIndices n) K)
    (hq : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0) :
    let C₀ := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1})
    ∃ r : MvPolynomial (MatrixPairIndices n) K, r ∉ vanishingIdeal K (matrixPairLocus J) ∧
      ∀ x : J, eval (matrixPairEntries x.1) r ≠ 0 →
        ∃ (g : J) (c : C₀), eval (matrixPairEntries c.1) q ≠ 0 ∧
          MulAut.conj g.1 (s.1 * c.1) = x.1 := by
  let C₀ := matrixIdentityComponent (J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n)))
  let A := matrixPairLocus J
  let B := matrixPairLocus C₀
  let S := affineProduct A B
  let M := matrixConjugationPairPolynomials s.1
  let F (x : (MatrixPairIndices n ⊕ MatrixPairIndices n) → K) (i : MatrixPairIndices n) :=
    eval x (M i)
  let Q : MvPolynomial (MatrixPairIndices n ⊕ MatrixPairIndices n) K := rename Sum.inr q
  have hqS : Q ∉ vanishingIdeal K S := by
    intro hc
    have H := hc _ (sumElim_mem_affineProduct (S := A) (T := B) ⟨1, rfl⟩ ⟨1, rfl⟩)
    change eval _ (rename Sum.inr q) = 0 at H
    rw [eval_rename] at H
    exact hq H
  obtain ⟨hC, hCi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
    (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s.1}))
  have hS := affineProduct_isAlgebraic
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ)
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic C₀).mp hC)
  let : (vanishingIdeal K A).IsPrime := (matrixZariski_irreducible_univ_iff J).mp hJi
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff C₀).mp hCi
  have himage : F '' S = _ := matrixConjugationPair_range J C₀ s.1
  obtain ⟨r, hr, hlift⟩ := polynomial_image_principalOpen_contains_principalOpen S hS
    (vanishingIdeal_affineProduct_isPrime A B) M Q hqS
  change r ∉ vanishingIdeal K (F '' S) at hr
  change ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' S)), eval y r ≠ 0 →
    ∃ x ∈ S, eval x Q ≠ 0 ∧ F x = y at hlift
  rw [himage, vanishingIdeal_matrixConjugation_connectedCentralizer_eq J hJ hJi s hps] at hr hlift
  refine ⟨r, hr, fun x hx => ?_⟩
  obtain ⟨y, hy, hyq, hyx⟩ := hlift _ (zeroLocus_vanishingIdeal_le _ ⟨x, rfl⟩) hx
  obtain ⟨g, hg⟩ := hy.1
  obtain ⟨c, hc⟩ := hy.2
  refine ⟨g, c, ?_, matrixPairEntries_injective
    ((eval_matrixConjugationPairPolynomials s.1 g.1 c.1 y hg.symm hc.symm).symm.trans hyx)⟩
  change eval y (rename Sum.inr q) ≠ 0 at hyq
  rwa [eval_rename, ← hc] at hyq

theorem eval_matrixTranslatePolynomials (s c : KacMatrixGroup K n)
    (f : MvPolynomial (MatrixPairIndices n) K) :
    eval (matrixPairEntries c) (bind₁ (fun i => matrixTranslateAndOnePolynomials s (Sum.inl i)) f) =
      eval (matrixPairEntries (s * c)) f := by
  apply eval_bind₁_matrix
  intro i
  exact (congrFun (eval_matrixTranslateAndOnePolynomials s c) (Sum.inl i)).symm

theorem matrix_mem_connectedCentralizer_of_primeToOrder [IsAlgClosed K]
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) (s : J)
    (hps : IsSS s.1) :
    s.1 ∈ matrixIdentityComponent (J ⊓ Subgroup.centralizer {s.1}) := by
  classical
  let G := J ⊓ Subgroup.centralizer ({s.1} : Set (KacMatrixGroup K n))
  let A := matrixPairLocus J
  obtain ⟨m, hm, hcomponent⟩ := matrix_conj_mem_identityComponent_of_power J hJ s hps
  obtain ⟨f, hf, hcentral⟩ := exists_polynomial_centralizer_le s.1 hps
  let q := bind₁ (fun i => matrixTranslateAndOnePolynomials s.1 (Sum.inl i)) f
  have hq (c : KacMatrixGroup K n) : eval (matrixPairEntries c) q =
      eval (matrixPairEntries (s.1 * c)) f := eval_matrixTranslatePolynomials s.1 c f
  have hq1 : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0 := by
    rw [hq, mul_one]
    exact hf
  obtain ⟨r, hr, hlift⟩ := matrix_conjugation_contains_open J hJ hJi s hps q hq1
  let P (x : MatrixPairIndices n → K) (i : MatrixPairIndices n) :=
    eval x (matrixPowerPairPolynomials m i)
  have hpower : vanishingIdeal K (P '' A) = vanishingIdeal K A :=
    vanishingIdeal_matrixPower_eq J hJ hJi m hm
  change r ∉ vanishingIdeal K A at hr
  rw [← hpower, mem_vanishingIdeal_iff] at hr
  push Not at hr
  obtain ⟨_, ⟨_, ⟨z, rfl⟩, rfl⟩, hzr⟩ := hr
  change eval (fun i => eval (matrixPairEntries z.1) (matrixPowerPairPolynomials m i)) r ≠ 0 at hzr
  rw [eval_matrixPowerPairPolynomials] at hzr
  obtain ⟨g, c, hcq, hzconj⟩ := hlift (z ^ m) (by simpa only [Subgroup.coe_pow] using hzr)
  have hxc : Commute s.1 c.1 :=
    (Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le G c.2).2).symm
  rw [hq] at hcq
  let v := MulAut.conj g.1⁻¹ z.1
  have hvJ : v ∈ J := J.mul_mem (J.mul_mem (J.inv_mem g.2) z.2) (by simpa using g.2)
  rw [Subgroup.coe_pow] at hzconj
  have hvpow : v ^ m = s.1 * c.1 := by
    change (MulAut.conj g.1⁻¹ z.1) ^ m = _
    rw [← map_pow, ← hzconj, MulAut.conj_apply, MulAut.conj_apply, inv_inv]
    simp [mul_assoc]
  have hsv : Commute s.1 v := hcentral _ _ ((Commute.refl _).mul_right hxc)
    (hvpow ▸ (Commute.refl v).pow_right m |>.symm) hcq
  exact hcomponent c.1 c.2 v ⟨hvJ, Subgroup.mem_centralizer_singleton_iff.mpr hsv.symm.eq⟩ hvpow

theorem matrixCentralizer_conj_eq_of_centralizer_eq
    {T : Subgroup (KacMatrixGroup K n)} {a : KacMatrixGroup K n}
    (g : KacMatrixGroup K n)
    (h : Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n))) :
    Subgroup.centralizer ({MulAut.conj g a} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T.map (MulAut.conj g).toMonoidHom : Set (KacMatrixGroup K n)) := by
  let f := MulAut.conj g
  ext b
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
  have ha : Commute (f.symm b) a ↔ f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
    rw [← h, Subgroup.mem_centralizer_singleton_iff]
    rfl
  constructor
  · intro hb c hc
    obtain ⟨d, hd, rfl⟩ := hc
    have hb' : Commute (f.symm b) a := by
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb
    have hd' := Subgroup.mem_centralizer_iff.mp (ha.mp hb') d hd
    have hmap := congrArg f hd'
    change f d * b = b * f d
    simpa only [map_mul, MulEquiv.apply_symm_apply] using hmap
  · intro hb
    have hb' : f.symm b ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro d hd
      apply f.injective
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hb (f d) ⟨d, hd, rfl⟩
    have he := congrArg f (ha.mpr hb').eq
    simpa only [map_mul, MulEquiv.apply_symm_apply] using he

end RegularConjugates
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
section MatrixToriInduction
variable {K : Type} [Field K] {n : ℕ}
theorem matrixMaximalTori_eq_of_centralizer_eq [IsAlgClosed K]
    {J T U : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    (hT : IsMatrixMaximalTorus J T) (hU : IsMatrixMaximalTorus J U)
    (h : Subgroup.centralizer (T : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (U : Set (KacMatrixGroup K n))) : T = U := by
  have hh := (isMatrixMaximalTorus_connectedCentralizer_iff hJ hU).mpr rfl
  rw [← h] at hh
  exact ((isMatrixMaximalTorus_connectedCentralizer_iff hJ hT).mp hh).symm

theorem matrixCentralizer_mul_eq_of_central
    {J : Subgroup (KacMatrixGroup K n)} {s a : KacMatrixGroup K n}
    (h : s ∈ Subgroup.centralizer (J : Set (KacMatrixGroup K n))) :
    J ⊓ Subgroup.centralizer ({s * a} : Set (KacMatrixGroup K n)) =
      J ⊓ Subgroup.centralizer ({a} : Set (KacMatrixGroup K n)) := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  apply and_congr_right
  intro hg
  have hgs := Subgroup.mem_centralizer_iff.mp h g hg
  rw [← mul_assoc, hgs, mul_assoc, mul_assoc, mul_right_inj]

theorem isMatrixMaximalTorus_map_conj_mem {J T : Subgroup (KacMatrixGroup K n)}
    (hT : IsMatrixMaximalTorus J T) (g : J) :
    IsMatrixMaximalTorus J (T.map (MulAut.conj g.1).toMonoidHom) := by
  have hm := isMatrixMaximalTorus_map (MulAut.conj g.1)
    (isMatrixTorus_map_conj g.1) (isMatrixTorus_map_conj g.1⁻¹) hT
  rwa [map_conj_group g] at hm

end MatrixToriInduction
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib
namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial
section Conj
variable {K : Type} [Field K] {n : ℕ}

theorem exists_regular_torus_element {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixTorus T) :
    ∃ t ∈ T, Subgroup.centralizer ({t} : Set (KacMatrixGroup K n)) =
      Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
  obtain ⟨P, hP⟩ := hT.diagonal
  let δ (i : Fin n) := matrixConjEntryPolynomial P⁻¹ false i i
  have hδ (a : KacMatrixGroup K n) (i : Fin n) :
      eval (matrixPairEntries a) (δ i) = ((P⁻¹).val * a.val * (P⁻¹).inv) i i :=
    eval_matrixConjEntryPolynomial P⁻¹ a false i i
  obtain ⟨t, ht⟩ := exists_separates_matrixRegularFunctions hT.irreducible δ
  refine ⟨t.1, t.2, matrixCentralizer_singleton_eq_of_separates hP t.2 ?_⟩
  intro i j hij a
  rw [← hδ t.1 i, ← hδ t.1 j] at hij
  rw [← hδ a.1 i, ← hδ a.1 j]
  exact ht _ _ hij a

theorem regular_open [IsAlgClosed K]
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus J T) :
    ∃ O : Set J, @IsOpen J (matrixZariski J) O ∧ O.Nonempty ∧
      ∀ x ∈ O, ∃ g : J, (∀ a ∈ T, Commute (MulAut.conj g.1 a) x.1) ∧
        ∀ z, Commute x.1 z → ∀ a ∈ T, Commute (MulAut.conj g.1 a) z := by
  obtain ⟨t, htT, hcent⟩ := exists_regular_torus_element hT.2.1
  have hss : IsSS t := by
    obtain ⟨P, hP⟩ := hT.2.1.diagonal
    exact ⟨P, hP htT⟩
  let s : J := ⟨t, hT.1 htT⟩
  obtain ⟨f, hf, hcentral⟩ := exists_polynomial_centralizer_le t hss
  let q := bind₁ (fun i => matrixTranslateAndOnePolynomials s.1 (Sum.inl i)) f
  have hq (c : KacMatrixGroup K n) : eval (matrixPairEntries c) q =
      eval (matrixPairEntries (s.1 * c)) f := eval_matrixTranslatePolynomials s.1 c f
  have hq1 : eval (matrixPairEntries (1 : KacMatrixGroup K n)) q ≠ 0 := by
    rw [hq, mul_one]
    exact hf
  obtain ⟨r, hr, hlift⟩ := matrix_conjugation_contains_open J hJ hJi s hss q hq1
  refine ⟨_, matrixZariski_isOpen_nonvanishing J r, ?_, ?_⟩
  · by_contra h
    apply hr
    rintro _ ⟨g, rfl⟩
    by_contra hg
    exact h ⟨g, hg⟩
  · intro x hx
    obtain ⟨g, c, hcq, he⟩ := hlift x hx
    rw [hq] at hcq
    have hct : c.1 ∈ Subgroup.centralizer ({t} : Set (KacMatrixGroup K n)) :=
      (matrixIdentityComponent_le _ c.2).2
    have htc : Commute t c.1 := (Subgroup.mem_centralizer_singleton_iff.mp hct).symm
    refine ⟨g, fun a ha => ?_, fun z hz a ha => ?_⟩
    · rw [← he]
      have h1 : Commute a c.1 := Subgroup.mem_centralizer_iff.mp (hcent.le hct) a ha
      exact ((isMatrixTorus_commute hT.2.1 ha htT).mul_right h1).map (MulAut.conj g.1).toMonoidHom
    · obtain ⟨z', rfl⟩ := (MulAut.conj g.1).surjective z
      have hz' : Commute (t * c.1) z' := by
        rw [← he] at hz
        apply (MulAut.conj g.1).injective
        rw [map_mul, map_mul (MulAut.conj g.1) z']
        exact hz.eq
      have htz : Commute t z' := hcentral _ _ ((Commute.refl t).mul_right htc) hz' hcq
      have hzT : z' ∈ Subgroup.centralizer (T : Set (KacMatrixGroup K n)) := by
        rw [← hcent]; exact Subgroup.mem_centralizer_singleton_iff.mpr htz.symm.eq
      exact (show Commute a z' from Subgroup.mem_centralizer_iff.mp hzT a ha).map (MulAut.conj g.1).toMonoidHom

theorem maximal_tori_eq_of_commute [IsAlgClosed K] {J S T : Subgroup (KacMatrixGroup K n)}
    (hJ : MatrixZariskiClosed J)
    (hS : IsMatrixMaximalTorus J S) (hT : IsMatrixMaximalTorus J T)
    (h : ∀ s ∈ S, ∀ t ∈ T, Commute s t) : S = T := by
  have h1 := isMatrixTorus_matrixSubgroupClosure_sup hS.2.1 hT.2.1 h
  have h2 : matrixSubgroupClosure (S ⊔ T) ≤ J := matrixSubgroupClosure_le (sup_le hS.1 hT.1) hJ
  exact (hS.2.2 _ h2 h1 (le_sup_left.trans (le_matrixSubgroupClosure _))).symm.trans
    (hT.2.2 _ h2 h1 (le_sup_right.trans (le_matrixSubgroupClosure _)))

theorem maximal_tori_conj [IsAlgClosed K]
    (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ)
    {S T : Subgroup (KacMatrixGroup K n)} (hS : IsMatrixMaximalTorus J S)
    (hT : IsMatrixMaximalTorus J T) :
    ∃ g ∈ J, S.map (MulAut.conj g).toMonoidHom = T := by
  obtain ⟨Ou, hOu, hUne, hUreg⟩ := regular_open J hJ hJi hS
  obtain ⟨Ov, hOv, hVne, hVreg⟩ := regular_open J hJ hJi hT
  let : TopologicalSpace J := matrixZariski J
  let : PreirreducibleSpace J := ⟨hJi.2⟩
  obtain ⟨x, hxu, hxv⟩ := nonempty_preirreducible_inter hOu hOv hUne hVne
  obtain ⟨g, hg1, hg2⟩ := hUreg x hxu
  obtain ⟨j, hj1, hj2⟩ := hVreg x hxv
  have he := maximal_tori_eq_of_commute hJ (isMatrixMaximalTorus_map_conj_mem hS g)
    (isMatrixMaximalTorus_map_conj_mem hT j) (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (hj2 _ (hg1 a ha).symm b hb).symm)
  refine ⟨j.1⁻¹ * g.1, J.mul_mem (J.inv_mem j.2) g.2, ?_⟩
  rw [← map_conj_mul, he, map_conj_mul, inv_mul_cancel]
  exact map_conj_group (⟨1, T.one_mem⟩ : T)

/-- A semisimple element lies in the connected centralizer; every central one lies in all maximal tori. -/
theorem central_torus_le [IsAlgClosed K] {J S T : Subgroup (KacMatrixGroup K n)}
    (hJ : MatrixZariskiClosed J) (hS : IsMatrixMaximalTorus J S) (hT : IsMatrixTorus T) (hTJ : T ≤ J)
    (h : ∀ s ∈ S, ∀ g ∈ J, Commute s g) : T ≤ S := by
  have h1 := isMatrixTorus_matrixSubgroupClosure_sup hS.2.1 hT (fun s hs t ht => h s hs t (hTJ ht))
  have h2 : matrixSubgroupClosure (S ⊔ T) ≤ J := matrixSubgroupClosure_le (sup_le hS.1 hTJ) hJ
  exact (le_sup_right.trans (le_matrixSubgroupClosure _)).trans
    (hS.2.2 _ h2 h1 (le_sup_left.trans (le_matrixSubgroupClosure _))).le
end Conj
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacAbs
universe u v
open Module
section Kolchin

variable {k : Type u} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]

lemma isNilpotent_sub_one_of_eigenvalues_eq_one [FiniteDimensional k V]
    (T : Module.End k V) (heig : ∀ lam : k, T.HasEigenvalue lam → lam = 1) :
    IsNilpotent (T - 1) := by
  suffices ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      Module.finrank k W ≤ n →
      ∀ (L : Module.End k W), (∀ lam : k, L.HasEigenvalue lam → lam = 1) →
      IsNilpotent (L - 1) from
    this (Module.finrank k V) V le_rfl T heig
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hfin L _
    have h0 : Module.finrank k W = 0 := Nat.eq_zero_of_le_zero hfin
    have : Subsingleton W := Module.finrank_zero_iff.mp h0
    have hL : L - 1 = 0 := by ext w; exact Subsingleton.elim _ _
    rw [hL]
    exact IsNilpotent.zero
  | succ n ih =>
    intro W _ _ _ hfin L hLeig
    by_cases h0 : Module.finrank k W = 0
    · exact ih W (by omega) L hLeig
    · have : Nontrivial W := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero h0)
      obtain ⟨μ, hμ⟩ := L.exists_eigenvalue
      have hμ1 : μ = 1 := hLeig μ hμ
      subst hμ1
      let K : Submodule k W := LinearMap.ker (L - 1)
      have hK_ne : K ≠ ⊥ := by
        obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
        intro hbot
        have hvK : v ∈ K := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
          simpa using hv.apply_eq_smul
        rw [hbot, Submodule.mem_bot] at hvK
        exact hv.2 hvK
      have hK_inv : ∀ w ∈ K, L w ∈ K := by
        intro w hw
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hw ⊢
        rw [hw, hw]
      let Lbar : Module.End k (W ⧸ K) := Submodule.mapQ K K L (fun w hw => hK_inv w hw)
      have hLbar_eig : ∀ lam : k, Lbar.HasEigenvalue lam → lam = 1 := by
        intro lam hlam
        obtain ⟨q, hq⟩ := hlam.exists_hasEigenvector
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective K q
        have hw_not_K : w ∉ K := fun hw => hq.2 ((Submodule.Quotient.mk_eq_zero K).mpr hw)
        have hLw : L w - lam • w ∈ K := by
          rw [← Submodule.Quotient.mk_eq_zero K]
          have h1 : Lbar (Submodule.Quotient.mk w) = lam • Submodule.Quotient.mk w :=
            hq.apply_eq_smul
          have h2 : Lbar (Submodule.Quotient.mk w) = Submodule.Quotient.mk (L w) := rfl
          have h3 : (Submodule.Quotient.mk (L w - lam • w) : W ⧸ K) =
              Submodule.Quotient.mk (L w) - lam • Submodule.Quotient.mk w := rfl
          rw [h3, ← h2, h1, sub_self]
        let u : W := (L - 1) w
        have hu_ne : u ≠ 0 := fun hu => hw_not_K (LinearMap.mem_ker.mpr hu)
        have hu_eig : L u = lam • u := by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hLw
          simp only [map_sub, map_smul] at hLw
          have : L (L w - w) = lam • (L w - w) := by
            rw [map_sub, smul_sub]
            exact sub_eq_iff_eq_add.mpr (by
              have hLw' := sub_eq_iff_eq_add.mp hLw
              rw [hLw']
              abel)
          simpa [u] using this
        apply hLeig lam
        exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
          rw [Module.End.mem_eigenspace_iff]
          exact hu_eig, hu_ne⟩
      have hfin_K : 0 < Module.finrank k K := by
        have : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hK_ne
        exact Module.finrank_pos
      have hfin_Q : Module.finrank k (W ⧸ K) ≤ n := by
        have hsum := Submodule.finrank_quotient_add_finrank K
        omega
      obtain ⟨m, hm⟩ := ih (W ⧸ K) hfin_Q Lbar hLbar_eig
      have hmk_pow : ∀ (j : ℕ) (w : W),
          (Submodule.Quotient.mk (((L - 1) ^ j) w) : W ⧸ K) =
            ((Lbar - 1) ^ j) (Submodule.Quotient.mk w) := by
        intro j
        induction j with
        | zero => intro w; simp
        | succ j ihj =>
          intro w
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ihj]
          rfl
      refine ⟨m + 1, ?_⟩
      ext w
      rw [pow_succ', Module.End.mul_apply, LinearMap.zero_apply]
      have hmem : ((L - 1) ^ m) w ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero K, hmk_pow m w, hm, LinearMap.zero_apply]
      exact LinearMap.mem_ker.mp hmem

lemma schur_lemma [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (L : Module.End k V) (hcomm : ∀ a ∈ A, L * a = a * L) :
    ∃ c : k, L = c • 1 := by
  obtain ⟨c, hc⟩ := L.exists_eigenvalue
  refine ⟨c, ?_⟩
  let W : Submodule k V := LinearMap.ker (L - c • 1)
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    intro hbot
    have hvW : v ∈ W := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero]
      exact hv.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hvW
    exact hv.2 hvW
  have hW_inv : ∀ a ∈ A, ∀ w ∈ W, a w ∈ W := by
    intro a ha w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hw ⊢
    have hc' := LinearMap.congr_fun (hcomm a ha) w
    change L (a w) = a (L w) at hc'
    rw [hc', hw, map_smul]
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
  ext v
  have hv : v ∈ W := by rw [hW_top]; trivial
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
  exact hv

lemma burnside_density [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ (m : ℕ) (v : Fin m → V), LinearIndependent k v →
      ∀ (w : Fin m → V), ∃ a ∈ A, ∀ i : Fin m, a (v i) = w i := by
  intro m
  induction m with
  | zero =>
    intro v _ w
    exact ⟨0, A.zero_mem, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro v hv w
    have hsep : ∀ j : Fin (m + 1), ∃ a ∈ A, a (v j) ≠ 0 ∧ ∀ i ≠ j, a (v i) = 0 := by
      intro j
      by_contra hno
      push Not at hno
      let v' : Fin m → V := v ∘ j.succAbove
      have hv' : LinearIndependent k v' := hv.comp _ (Fin.succAbove_right_injective)
      have hkill : ∀ a ∈ A, (∀ i : Fin m, a (v' i) = 0) → a (v j) = 0 := by
        intro a ha hzero
        by_contra hne
        obtain ⟨i, hij, hi⟩ := hno a ha hne
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        exact hi (hzero r)
      have hex : ∀ (i : Fin m) (u : V), ∃ a ∈ A,
          ∀ r : Fin m, a (v' r) = if r = i then u else 0 := fun i u =>
        ih v' hv' (fun r => if r = i then u else 0)
      let T : Fin m → V → V := fun i u => (hex i u).choose (v j)
      have hT_spec : ∀ (i : Fin m) (u : V) (a : Module.End k V), a ∈ A →
          (∀ r : Fin m, a (v' r) = if r = i then u else 0) → T i u = a (v j) := by
        intro i u a ha ha_eq
        let a₀ := (hex i u).choose
        have ha₀ : a₀ ∈ A := (hex i u).choose_spec.1
        have ha₀_eq : ∀ r : Fin m, a₀ (v' r) = if r = i then u else 0 := (hex i u).choose_spec.2
        have hdiff : (a₀ - a) (v j) = 0 := hkill (a₀ - a) (A.sub_mem ha₀ ha) (fun r => by
          rw [LinearMap.sub_apply, ha₀_eq r, ha_eq r, sub_self])
        rw [LinearMap.sub_apply, sub_eq_zero] at hdiff
        exact hdiff
      let L : Fin m → Module.End k V := fun i =>
        { toFun := T i
          map_add' := fun u₁ u₂ => by
            obtain ⟨a₁, ha₁, h₁⟩ := hex i u₁
            obtain ⟨a₂, ha₂, h₂⟩ := hex i u₂
            rw [hT_spec i u₁ a₁ ha₁ h₁, hT_spec i u₂ a₂ ha₂ h₂,
              hT_spec i (u₁ + u₂) (a₁ + a₂) (A.add_mem ha₁ ha₂) (fun r => by
                rw [LinearMap.add_apply, h₁ r, h₂ r]; split_ifs <;> simp)]
            rfl
          map_smul' := fun c u => by
            obtain ⟨a, ha, h⟩ := hex i u
            rw [hT_spec i u a ha h, hT_spec i (c • u) (c • a) (A.smul_mem ha c) (fun r => by
              rw [LinearMap.smul_apply, h r]; split_ifs <;> simp)]
            rfl }
      have hL_comm : ∀ (i : Fin m) (b : Module.End k V), b ∈ A → L i * b = b * L i := by
        intro i b hb
        ext u
        obtain ⟨a, ha, h⟩ := hex i u
        change T i (b u) = b (T i u)
        rw [hT_spec i u a ha h, hT_spec i (b u) (b * a) (A.mul_mem hb ha) (fun r => by
          rw [Module.End.mul_apply, h r]; split_ifs <;> simp)]
        rfl
      have hc : ∀ i : Fin m, ∃ c : k, L i = c • 1 := fun i =>
        schur_lemma A hirr (L i) (hL_comm i)
      choose c hc_eq using hc
      choose a haA ha_eq using fun i : Fin m => hex i (v' i)
      have hsum_kill : (1 - ∑ i : Fin m, a i) (v j) = 0 := by
        apply hkill _ (A.sub_mem A.one_mem (A.sum_mem fun i _ => haA i))
        intro r
        rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply]
        simp_rw [ha_eq]
        rw [Finset.sum_ite_eq Finset.univ r (fun i => v' i)]
        simp
      rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.sum_apply, sub_eq_zero] at hsum_kill
      have hvj : v j = ∑ i : Fin m, c i • v' i := by
        rw [hsum_kill]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : T i (v' i) = a i (v j) := hT_spec i (v' i) (a i) (haA i) (ha_eq i)
        have h2 : L i (v' i) = c i • v' i := by rw [hc_eq i]; rfl
        exact h1.symm.trans h2
      have hmem : v j ∈ Submodule.span k (Set.range v') := by
        rw [hvj]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hnot : v j ∉ Submodule.span k (v '' ({j}ᶜ : Set (Fin (m + 1)))) :=
        hv.notMem_span_image (by simp)
      apply hnot
      have hrange : Set.range v' ⊆ v '' ({j}ᶜ : Set (Fin (m + 1))) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨j.succAbove i, Fin.succAbove_ne j i, rfl⟩
      exact Submodule.span_mono hrange hmem
    have hsingle : ∀ j : Fin (m + 1), ∃ b ∈ A, b (v j) = w j ∧ ∀ i ≠ j, b (v i) = 0 := by
      intro j
      obtain ⟨a, haA, havj, havi⟩ := hsep j
      let W : Submodule k V :=
        { carrier := {u | ∃ b ∈ A, b (a (v j)) = u}
          add_mem' := by
            rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
            exact ⟨b₁ + b₂, A.add_mem hb₁ hb₂, rfl⟩
          zero_mem' := ⟨0, A.zero_mem, rfl⟩
          smul_mem' := by
            rintro c _ ⟨b, hb, rfl⟩
            exact ⟨c • b, A.smul_mem hb c, rfl⟩ }
      have hW_ne : W ≠ ⊥ := by
        intro hbot
        have hmem : a (v j) ∈ W := ⟨1, A.one_mem, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact havj hmem
      have hW_inv : ∀ c ∈ A, ∀ u ∈ W, c u ∈ W := by
        rintro c hc _ ⟨b, hb, rfl⟩
        exact ⟨c * b, A.mul_mem hc hb, rfl⟩
      have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
      have hwj : w j ∈ W := by rw [hW_top]; trivial
      obtain ⟨b, hbA, hbwj⟩ := hwj
      refine ⟨b * a, A.mul_mem hbA haA, hbwj, fun i hij => ?_⟩
      rw [Module.End.mul_apply, havi i hij, map_zero]
    choose b hbA hbj hbi using hsingle
    refine ⟨∑ j : Fin (m + 1), b j, A.sum_mem fun j _ => hbA j, fun i => ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · exact hbj i
    · intro j _ hji; exact hbi j i (Ne.symm hji)
    · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma burnside_eq_top [FiniteDimensional k V] [Nontrivial V]
    (A : Subalgebra k (Module.End k V))
    (hirr : ∀ W : Submodule k V, (∀ a ∈ A, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    A = ⊤ := by
  let b := Module.finBasis k V
  rw [eq_top_iff]
  intro L _
  obtain ⟨a, haA, ha_eq⟩ := burnside_density A hirr _ b b.linearIndependent (fun i => L (b i))
  have hEq : a = L := b.ext ha_eq
  rwa [← hEq]

lemma kolchin_fixed_vector [FiniteDimensional k V] [Nontrivial V]
    (S : Set (Module.End k V))
    (h1 : (1 : Module.End k V) ∈ S)
    (hmul : ∀ g ∈ S, ∀ h ∈ S, g * h ∈ S)
    (hunip : ∀ g ∈ S, IsNilpotent (g - 1)) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ S, g v = v := by
  suffices ∀ (n : ℕ) (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W],
      Module.finrank k W ≤ n →
      ∀ (T : Set (Module.End k W)),
        (1 : Module.End k W) ∈ T →
        (∀ g ∈ T, ∀ h ∈ T, g * h ∈ T) →
        (∀ g ∈ T, IsNilpotent (g - 1)) →
        ∃ v : W, v ≠ 0 ∧ ∀ g ∈ T, g v = v from
    this (Module.finrank k V) V le_rfl S h1 hmul hunip
  intro n
  induction n with
  | zero =>
    intro W _ _ _ _ hfin
    have hpos : 0 < Module.finrank k W := Module.finrank_pos
    omega
  | succ n ih =>
    intro W _ _ _ _ hfin T hT1 hTmul hTunip
    let A : Subalgebra k (Module.End k W) := Algebra.adjoin k T
    by_cases hirr : ∀ U : Submodule k W, (∀ a ∈ A, ∀ w ∈ U, a w ∈ U) → U = ⊥ ∨ U = ⊤
    · have hAtop : A = ⊤ := burnside_eq_top A hirr
      have hA_span : ∀ a ∈ A, a ∈ Submodule.span k T := by
        intro a ha
        refine Algebra.adjoin_induction
          (fun x hx => Submodule.subset_span hx)
          (fun c => by
            rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c (Submodule.subset_span hT1))
          (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
          (fun x y _ _ hx hy => by
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
              (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
            intro x₀ hx₀
            refine Submodule.span_induction ?_ (by simp)
              (fun a b _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
              (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
            intro y₀ hy₀
            exact Submodule.subset_span (hTmul x₀ hx₀ y₀ hy₀)) ha
      have htr : ∀ g ∈ T, ∀ L : Module.End k W, LinearMap.trace k W ((g - 1) * L) = 0 := by
        intro g hg L
        have hLspan : L ∈ Submodule.span k T := hA_span L (by rw [hAtop]; trivial)
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hLspan
        intro h hh
        have h1 : LinearMap.trace k W (g * h - 1) = 0 :=
          (LinearMap.isNilpotent_trace_of_isNilpotent (hTunip (g * h) (hTmul g hg h hh))).eq_zero
        have h2 : LinearMap.trace k W (h - 1) = 0 :=
          (LinearMap.isNilpotent_trace_of_isNilpotent (hTunip h hh)).eq_zero
        have h3 : (g - 1) * h = (g * h - 1) - (h - 1) := by
          rw [sub_mul, one_mul, sub_sub_sub_cancel_right]
        rw [h3, map_sub, h1, h2, sub_self]
      have hT_eq_one : ∀ g ∈ T, g = 1 := by
        intro g hg
        rw [← sub_eq_zero]
        let b := Module.finBasis k W
        apply (LinearMap.toMatrix b b).injective
        rw [map_zero]
        ext i j
        have htr0 := htr g hg ((LinearMap.toMatrix b b).symm (Matrix.single j i (1 : k)))
        rw [LinearMap.trace_eq_matrix_trace k b] at htr0
        rw [LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply] at htr0
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply,
          mul_ite, mul_one, mul_zero] at htr0
        rw [Finset.sum_eq_single i] at htr0
        · rw [Finset.sum_eq_single j] at htr0
          · simpa using htr0
          · intro j' _ hj'; simp [Ne.symm hj']
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ => ?_
          simp [Ne.symm hi']
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      exact ⟨v, hv, fun g hg => by rw [hT_eq_one g hg]; rfl⟩
    · push Not at hirr
      obtain ⟨U, hU_inv, hU_ne, hU_ntop⟩ := hirr
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
      have hU_lt : Module.finrank k U < Module.finrank k W := by
        have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hU_ntop)
        rwa [finrank_top] at h
      have hT_inv : ∀ g ∈ T, ∀ u ∈ U, g u ∈ U := fun g hg => hU_inv g (Algebra.subset_adjoin hg)
      let T' : Set (Module.End k U) :=
        {f | ∃ (g : Module.End k W) (hg : g ∈ T), f = g.restrict (hT_inv g hg)}
      have hT'1 : (1 : Module.End k U) ∈ T' :=
        ⟨1, hT1, by ext u; rfl⟩
      have hT'mul : ∀ f₁ ∈ T', ∀ f₂ ∈ T', f₁ * f₂ ∈ T' := by
        rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩
        exact ⟨g₁ * g₂, hTmul g₁ hg₁ g₂ hg₂, by ext u; rfl⟩
      have hT'unip : ∀ f ∈ T', IsNilpotent (f - 1) := by
        rintro _ ⟨g, hg, rfl⟩
        obtain ⟨m, hm⟩ := hTunip g hg
        refine ⟨m, ?_⟩
        ext u
        have hpow : ∀ (j : ℕ) (w : U), (((g.restrict (hT_inv g hg) - 1) ^ j) w : W) = ((g - 1) ^ j) w.1 := by
          intro j
          induction j with
          | zero => intro w; rfl
          | succ j ihj =>
            intro w
            rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
            change g (((g.restrict (hT_inv g hg) - 1) ^ j) w).1 - (((g.restrict (hT_inv g hg) - 1) ^ j) w).1 =
              g (((g - 1) ^ j) w.1) - ((g - 1) ^ j) w.1
            rw [ihj]
        rw [hpow m u, hm, LinearMap.zero_apply]
        rfl
      obtain ⟨u, hu0, hufix⟩ := ih U (by omega) T' hT'1 hT'mul hT'unip
      refine ⟨u.1, Subtype.coe_ne_coe.mpr hu0, fun g hg => ?_⟩
      have := congrArg Subtype.val (hufix (g.restrict (hT_inv g hg)) ⟨g, hg, rfl⟩)
      exact this

end Kolchin
end OMA.P_mo_263319_R1_H2_R1_H2.KacAbs


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacAbs
open MvPolynomial

section Vertex
theorem exists_vertex {Γ : Type*} [CommGroup Γ] (H : Subgroup Γ)
    (tf : ∀ x ∈ H, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1)
    (Φ : Finset Γ) (hΦ : ∀ x ∈ Φ, x ∈ H) (h : Φ.Nonempty) :
    ∃ χ ∈ Φ, ∀ a : Γ →₀ ℕ, a.support ⊆ Φ →
      (a.prod fun ψ k => ψ ^ k) = χ ^ (a.sum fun _ k => k) → ∀ ψ ∈ a.support, ψ = χ := by
  classical
  let B : AddSubgroup (Additive Γ) := AddSubgroup.closure (Additive.ofMul '' (Φ : Set Γ))
  let M := AddSubgroup.toIntSubmodule B
  have hfg : M.FG := by
    refine ⟨Φ.image Additive.ofMul, ?_⟩
    rw [Finset.coe_image]
    apply le_antisymm
    · exact Submodule.span_le.mpr AddSubgroup.subset_closure
    · intro x hx
      have : B ≤ (Submodule.span ℤ (Additive.ofMul '' (Φ : Set Γ))).toAddSubgroup :=
        (AddSubgroup.closure_le _).mpr Submodule.subset_span
      exact this hx
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr hfg
  have : IsAddTorsionFree M := by
    refine IsAddTorsionFree.of_not_isOfFinAddOrder ?_
    intro x hx hfin
    obtain ⟨k, hk, hkx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    apply hx
    apply Subtype.ext
    have hBH : B ≤ H.toAddSubgroup := (AddSubgroup.closure_le _).mpr (by
      rintro _ ⟨y, hy, rfl⟩; exact hΦ y hy)
    exact tf (Additive.toMul x.1) (hBH x.2) k hk (congrArg (fun z : M => Additive.toMul z.1) hkx)
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ M
  let f : M →+ Lex (Fin (Module.finrank ℤ M) → ℤ) := b.equivFun.toLinearMap.toAddMonoidHom
  have hf : Function.Injective f := b.equivFun.injective
  let g (x : Γ) : Lex (Fin (Module.finrank ℤ M) → ℤ) :=
    if h : Additive.ofMul x ∈ M then f ⟨_, h⟩ else 0
  have hmem {x} (hx : x ∈ Φ) : Additive.ofMul x ∈ M := AddSubgroup.subset_closure ⟨x, hx, rfl⟩
  obtain ⟨χ, hχ, hmax⟩ := Φ.exists_max_image g h
  refine ⟨χ, hχ, fun a ha he => ?_⟩
  have hprod : ∑ ψ ∈ a.support, a ψ • g ψ = ∑ ψ ∈ a.support, a ψ • g χ := by
    have h1 : (∑ ψ ∈ a.support.attach, a ψ.1 • (⟨_, hmem (ha ψ.2)⟩ : M)) =
        (∑ ψ ∈ a.support.attach, a ψ.1 • (⟨_, hmem hχ⟩ : M)) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finset_sum, AddSubmonoidClass.coe_finset_sum]
      change ∑ ψ ∈ a.support.attach, a ψ.1 • Additive.ofMul ψ.1 = ∑ ψ ∈ a.support.attach, a ψ.1 • Additive.ofMul χ
      rw [Finset.sum_attach a.support (fun ψ => a ψ • Additive.ofMul ψ),
        Finset.sum_attach a.support (fun ψ => a ψ • Additive.ofMul χ), ← Finset.sum_smul]
      exact congrArg Additive.ofMul he
    have h2 := congrArg f h1
    rw [map_sum, map_sum] at h2
    simp only [map_nsmul] at h2
    rw [← Finset.sum_attach a.support, ← Finset.sum_attach a.support (fun ψ => a ψ • g χ)]
    calc _ = _ := Finset.sum_congr rfl fun ψ _ => by simp only [g, dif_pos (hmem (ha ψ.2))]
      _ = _ := h2
      _ = _ := Finset.sum_congr rfl fun ψ _ => by simp only [g, dif_pos (hmem hχ)]
  have h3 := (Finset.sum_eq_sum_iff_of_le (fun ψ hψ => nsmul_le_nsmul_right (hmax ψ (ha hψ)) (a ψ))).mp hprod
  intro ψ hψ
  have h4 := h3 ψ hψ
  have h5 : g ψ = g χ := by
    by_contra hne
    have hlt : g ψ < g χ := lt_of_le_of_ne (hmax ψ (ha hψ)) hne
    exact (nsmul_lt_nsmul_right (Finsupp.mem_support_iff.mp hψ) hlt).ne h4
  simp only [g, dif_pos (hmem (ha hψ)), dif_pos (hmem hχ)] at h5
  exact congrArg (fun z : M => Additive.toMul z.1) (hf h5)
end Vertex

section Characters
variable {S K : Type} [Group S] [Field K]

theorem char_indep : LinearIndependent K (fun (χ : S →* Kˣ) (s : S) => ((χ s : Kˣ) : K)) := by
  have h := linearIndependent_monoidHom S K
  exact h.comp (fun χ : S →* Kˣ => (Units.coeHom K).comp χ) (fun a b hab => by
    ext s; exact DFunLike.congr_fun hab s)

theorem char_indep_vec {W : Type*} [AddCommGroup W] [Module K W] (Φ : Finset (S →* Kˣ))
    (B : (S →* Kˣ) → W) (h : ∀ s, ∑ ψ ∈ Φ, ((ψ s : Kˣ) : K) • B ψ = 0) : ∀ ψ ∈ Φ, B ψ = 0 := by
  intro ψ hψ
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  refine linearIndependent_iff'.mp (char_indep (S := S) (K := K)) Φ (fun ψ => φ (B ψ)) ?_ ψ hψ
  funext s
  have := congrArg φ (h s)
  rw [map_sum, map_zero] at this
  simp only [map_smul, smul_eq_mul] at this
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Weight decomposition of a representation whose matrix coefficients are combinations of characters. -/
theorem weight_decomposition {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : S →* Module.End K V) (H : Subgroup (S →* Kˣ))
    (hρ : ∀ (φ : Module.Dual K V) (v : V), (fun s => φ (ρ s v)) ∈
      Submodule.span K ((fun (χ : S →* Kˣ) (s : S) => ((χ s : Kˣ) : K)) '' (H : Set (S →* Kˣ)))) :
    ∃ (Φ : Finset (S →* Kˣ)) (A : (S →* Kˣ) → Module.End K V),
      (∀ ψ ∈ Φ, ψ ∈ H) ∧
      (∀ s, ρ s = ∑ ψ ∈ Φ, ((ψ s : Kˣ) : K) • A ψ) ∧
      (∀ ψ ∈ Φ, ∀ s, ρ s * A ψ = ((ψ s : Kˣ) : K) • A ψ) ∧
      (∑ ψ ∈ Φ, A ψ = 1) ∧
      (∀ ψ ∈ Φ, A ψ * A ψ = A ψ) ∧
      (∀ B : Module.End K V, (∀ s, Commute B (ρ s)) → ∀ ψ ∈ Φ, Commute B (A ψ)) := by
  classical
  let b := Module.finBasis K V
  have h1 (i j) : ∃ c : (S →* Kˣ) →₀ K, (∀ ψ ∈ c.support, ψ ∈ H) ∧ (fun s => b.repr (ρ s (b j)) i) =
      c.sum fun χ a => a • (fun s : S => ((χ s : Kˣ) : K)) := by
    obtain ⟨c, hcH, hc⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp (hρ (b.coord i) (b j))
    exact ⟨c, fun ψ hψ => (Finsupp.mem_supported K c).mp hcH hψ, hc.symm⟩
  choose c hcH hc using h1
  let Φ : Finset (S →* Kˣ) := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (c i j).support
  let A (ψ : S →* Kˣ) : Module.End K V := Matrix.toLin b b (Matrix.of fun i j => c i j ψ)
  have hA (s : S) : ρ s = ∑ ψ ∈ Φ, ((ψ s : Kˣ) : K) • A ψ := by
    apply (LinearMap.toMatrix b b).injective
    ext i j
    rw [LinearMap.toMatrix_apply, map_sum, Matrix.sum_apply]
    have := congrFun (hc i j) s
    rw [this, Finsupp.sum, Finset.sum_apply]
    have hsub : (c i j).support ⊆ Φ := fun ψ hψ =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hψ⟩⟩
    rw [Finset.sum_subset hsub (fun ψ _ hψ => by simp [Finsupp.notMem_support_iff.mp hψ])]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [A, map_smul, LinearMap.toMatrix_toLin, Matrix.smul_apply, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have h2 : ∀ ψ ∈ Φ, ∀ s, ρ s * A ψ = ((ψ s : Kˣ) : K) • A ψ := by
    intro ψ hψ s
    rw [← sub_eq_zero]
    refine char_indep_vec Φ (fun ψ => ρ s * A ψ - ((ψ s : Kˣ) : K) • A ψ) (fun t => ?_) ψ hψ
    have h3 := map_mul ρ s t
    have h4 : ρ (s * t) = ∑ ψ ∈ Φ, ((ψ t : Kˣ) : K) • ((ψ s : Kˣ) : K) • A ψ := by
      rw [hA]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [smul_smul, map_mul, Units.val_mul, mul_comm]
    have h5 : ρ s * ρ t = ∑ ψ ∈ Φ, ((ψ t : Kˣ) : K) • (ρ s * A ψ) := by
      rw [hA t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ψ _ => mul_smul_comm _ _ _
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← h4, ← h5, h3, sub_self]
  refine ⟨Φ, A, ?_, hA, h2, ?_, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hψ
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hi
    exact hcH i j ψ hj
  · have := hA 1
    simpa using this.symm
  · intro ψ hψ
    have h3 (s : S) : ∑ φ ∈ Φ, ((φ s : Kˣ) : K) • (A φ * A ψ - if φ = ψ then A ψ else 0) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have := h2 ψ hψ s
      rw [hA s, Finset.sum_mul] at this
      simp only [smul_mul_assoc] at this
      rw [this, Finset.sum_eq_single ψ]
      · rw [if_pos rfl]
      · intro φ _ hne; rw [if_neg hne, smul_zero]
      · intro h; exact absurd hψ h
    have := char_indep_vec Φ _ h3 ψ hψ
    simpa [sub_eq_zero] using this
  · intro B hB ψ hψ
    have := char_indep_vec Φ (fun ψ => B * A ψ - A ψ * B) (fun s => by
      have h := (hB s).eq
      rw [hA s, Finset.mul_sum, Finset.sum_mul] at h
      simp only [mul_smul_comm, smul_mul_assoc] at h
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [h, sub_self]) ψ hψ
    exact sub_eq_zero.mp this

/-- The component at a vertex weight stays in every closed cone stable under the group. -/
theorem vertex_component [Infinite K] {m : ℕ} (Φ : Finset (S →* Kˣ)) (y : (S →* Kˣ) → Fin m → K)
    (χ : S →* Kˣ) (hχ : χ ∈ Φ)
    (hv : ∀ a : (S →* Kˣ) →₀ ℕ, a.support ⊆ Φ →
      (a.prod fun ψ k => ψ ^ k) = χ ^ (a.sum fun _ k => k) → ∀ ψ ∈ a.support, ψ = χ)
    (p : MvPolynomial (Fin m) K)
    (hp : ∀ (c : Kˣ) (s : S), eval (c.val • ∑ ψ ∈ Φ, ((ψ s : Kˣ) : K) • y ψ) p = 0) (c : K) :
    eval (c • y χ) p = 0 := by
  classical
  let Q : MvPolynomial (S →* Kˣ) K := bind₁ (fun i => ∑ ψ ∈ Φ, C (y ψ i) * X ψ) p
  have hQ (z : (S →* Kˣ) → K) : eval z Q = eval (∑ ψ ∈ Φ, z ψ • y ψ) p := by
    change aeval z (bind₁ _ p) = aeval _ p
    rw [aeval_bind₁]
    congr 1
    apply congrArg
    funext i
    simp only [map_sum, map_mul, aeval_X, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [mul_comm]
    simp
  have hsupp (a) (ha : a ∈ Q.support) : a.support ⊆ Φ := by
    intro ψ hψ
    have h1 : ψ ∈ Q.vars := (mem_vars ψ).mpr ⟨a, ha, hψ⟩
    have h2 := vars_bind₁ _ _ h1
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h2
    have h3 := vars_sum_subset _ _ hi
    obtain ⟨φ, hφ, h4⟩ := Finset.mem_biUnion.mp h3
    have h5 := vars_mul _ _ h4
    rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at h5
    exact h5 ▸ hφ
  let Θ (a : (S →* Kˣ) →₀ ℕ) : (Kˣ × S) →* Kˣ :=
    { toFun := fun q => q.1 ^ (a.sum fun _ k => k) * (a.prod fun ψ k => ψ ^ k) q.2
      map_one' := by simp
      map_mul' := fun q r => by simp only [Prod.fst_mul, Prod.snd_mul, mul_pow, map_mul]; exact mul_mul_mul_comm _ _ _ _ }
  have hsum (q : Kˣ × S) : ∑ a ∈ Q.support, ((Θ a q : Kˣ) : K) • coeff a Q = 0 := by
    rw [← hp q.1 q.2, Finset.smul_sum]
    have := hQ (fun ψ => q.1.val * ((ψ q.2 : Kˣ) : K))
    simp only [← smul_smul] at this
    rw [← this, eval_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 1
    change ((q.1 ^ (a.sum fun _ k => k) * (a.prod fun ψ k => ψ ^ k) q.2 : Kˣ) : K) = _
    rw [Finsupp.sum, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, MonoidHom.finset_prod_apply, ← Finset.prod_mul_distrib,
      Units.coe_prod]
    exact Finset.prod_congr rfl fun ψ _ => by simp [mul_pow]
  -- coefficients at powers of the vertex vanish
  have hvan (k : ℕ) : coeff (Finsupp.single χ k) Q = 0 := by
    by_contra hne
    have hmem : Finsupp.single χ k ∈ Q.support := mem_support_iff.mpr hne
    let Ψ := Q.support.image Θ
    have h1 : ∀ q : Kˣ × S, ∑ θ ∈ Ψ, ((θ q : Kˣ) : K) • (∑ a ∈ Q.support with Θ a = θ, coeff a Q) = 0 := by
      intro q
      rw [← hsum q, ← Finset.sum_fiberwise_of_maps_to (g := Θ) (t := Ψ) (fun a ha => Finset.mem_image_of_mem _ ha)]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    have h2 := char_indep_vec Ψ _ h1 (Θ (Finsupp.single χ k)) (Finset.mem_image_of_mem _ hmem)
    refine hne ((Finset.sum_eq_single_of_mem (s := Q.support.filter (fun a => Θ a = Θ (Finsupp.single χ k))) (f := fun a => coeff a Q) (Finsupp.single χ k) (Finset.mem_filter.mpr ⟨hmem, rfl⟩) ?_).symm.trans h2)
    · intro a ha hane
      exfalso
      obtain ⟨haQ, haΘ⟩ := Finset.mem_filter.mp ha
      have hsub := hsupp a haQ
      have hk1 : (Finsupp.single χ k).sum (fun _ k => k) = k := Finsupp.sum_single_index rfl
      have hk2 : (Finsupp.single χ k).prod (fun ψ k => ψ ^ k) = χ ^ k := Finsupp.prod_single_index (pow_zero χ)
      have hdeg : (a.sum fun _ k => k) = k := by
        by_contra hd
        have h3 (c : Kˣ) : c ^ (a.sum fun _ k => k) = c ^ k := by
          have := DFunLike.congr_fun haΘ (c, 1)
          change c ^ (a.sum fun _ k => k) * (a.prod fun ψ k => ψ ^ k) 1 =
            c ^ ((Finsupp.single χ k).sum fun _ k => k) * ((Finsupp.single χ k).prod fun ψ k => ψ ^ k) 1 at this
          rwa [map_one, map_one, mul_one, mul_one, hk1] at this
        let P : Polynomial K := Polynomial.X * (Polynomial.X ^ (a.sum fun _ k => k) - Polynomial.X ^ k)
        have hP : P = 0 := by
          apply Polynomial.funext
          intro c
          rw [Polynomial.eval_zero]
          by_cases hc : c = 0
          · simp [P, hc]
          · have := congrArg Units.val (h3 (Units.mk0 c hc))
            simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at this
            simp [P, this]
        rcases mul_eq_zero.mp hP with h | h
        · exact Polynomial.X_ne_zero h
        · have := congrArg (fun P => Polynomial.coeff P k) h
          simp [Polynomial.coeff_X_pow, Ne.symm hd] at this
      have hpr : (a.prod fun ψ k => ψ ^ k) = χ ^ (a.sum fun _ k => k) := by
        ext s
        have := DFunLike.congr_fun haΘ (1, s)
        change 1 ^ (a.sum fun _ k => k) * (a.prod fun ψ k => ψ ^ k) s =
          1 ^ ((Finsupp.single χ k).sum fun _ k => k) * ((Finsupp.single χ k).prod fun ψ k => ψ ^ k) s at this
        rw [one_pow, one_pow, one_mul, one_mul, hk2] at this
        rw [this, hdeg]
      have hall := hv a hsub hpr
      apply hane
      have h4 : a = Finsupp.single χ (a χ) := by
        ext ψ
        by_cases h : ψ = χ
        · rw [h, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne h]
          by_contra h5
          exact h (hall ψ (Finsupp.mem_support_iff.mpr h5))
      rw [h4] at hdeg ⊢
      rw [Finsupp.sum_single_index rfl] at hdeg
      rw [hdeg]
  have hfin := hQ (Function.update 0 χ c)
  rw [Finset.sum_eq_single_of_mem χ hχ (fun ψ _ hne => by
    rw [Function.update_of_ne hne]; simp), Function.update_self] at hfin
  rw [← hfin, eval_eq]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h : ∃ ψ ∈ a.support, ψ ≠ χ
  · obtain ⟨ψ, hψ, hne⟩ := h
    rw [Finset.prod_eq_zero hψ, mul_zero]
    rw [Function.update_of_ne hne]
    exact zero_pow (Finsupp.mem_support_iff.mp hψ)
  · push Not at h
    have h4 : a = Finsupp.single χ (a χ) := by
      ext ψ
      by_cases h' : ψ = χ
      · rw [h', Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne h']
        by_contra h5
        exact h' (h ψ (Finsupp.mem_support_iff.mpr h5))
    rw [h4, hvan, zero_mul]
end Characters

section FiniteOrbit
variable {K : Type} [Field K] {m : ℕ}

noncomputable def linForm (e : Fin m → K) : MvPolynomial (Fin m) K := ∑ i, C (e i) * X i

theorem eval_linForm (e x : Fin m → K) : eval x (linForm e) = ∑ i, e i * x i := by
  simp [linForm]

theorem linForm_homog (e : Fin m → K) : (linForm e).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_C (Fin m) (e i)).mul (isHomogeneous_X K i)

theorem comp_mul_lin (q l : MvPolynomial (Fin m) K) (hl : l.IsHomogeneous 1) (k : ℕ) :
    homogeneousComponent (k + 1) (q * l) = homogeneousComponent k q * l := by
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]
  | monomial s a =>
    have h1 : (monomial s a : MvPolynomial (Fin m) K).IsHomogeneous s.degree := isHomogeneous_monomial a rfl
    rw [homogeneousComponent_of_mem (h1.mul hl), homogeneousComponent_of_mem h1]
    by_cases h : k = s.degree
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), zero_mul]

theorem monomial_mem_pow (s : Fin m →₀ ℕ) :
    (monomial s (1 : K)) ∈ (Ideal.span (Set.range (X : Fin m → MvPolynomial (Fin m) K))) ^ s.degree := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [show monomial (s + t) (1 : K) = monomial s 1 * monomial t 1 by rw [monomial_mul, one_mul],
      map_add, pow_add]
    exact Ideal.mul_mem_mul hs ht
  | single i k =>
    rw [Finsupp.degree_single, ← X_pow_eq_monomial]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) k

theorem finite_orbit_coordinates [IsAlgClosed K] {D : Type}
    (I : Ideal (MvPolynomial (Fin m) K))
    (hI : ∀ p ∈ I, ∀ k, homogeneousComponent k p ∈ I)
    (E : Set (Fin m → K))
    (h0 : ∀ x : Fin m → K, (∀ p ∈ I, eval x p = 0) → (∀ e ∈ E, ∑ i, e i * x i = 0) → x = 0)
    (o : D → Fin m → K) (ho : ∀ d, ∀ p ∈ I, eval (o d) p = 0)
    (hc : ∀ e ∈ E, ∃ c, ∀ d, ∑ i, e i * o d i = c) (i : Fin m) :
    (Set.range fun d => o d i).Finite := by
  classical
  let Φ : MvPolynomial (Fin m) K →ₐ[K] (D → K) := AlgHom.pi fun d => aeval (o d)
  have hΦ (p d) : Φ p d = eval (o d) p := rfl
  let J := I ⊔ Ideal.span (linForm '' E)
  let 𝔪 : Ideal (MvPolynomial (Fin m) K) := Ideal.span (Set.range X)
  have hrad : 𝔪 ≤ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), Ideal.span_le]
    rintro _ ⟨j, rfl⟩ x hx
    have hx0 : x = 0 := h0 x (fun p hp => hx p (Ideal.mem_sup_left hp)) (fun e he => by
      rw [← eval_linForm]
      exact hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨e, he, rfl⟩)))
    rw [hx0]; simp
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
    ((Submodule.fg_span (Set.finite_range X)))
  let W (k : ℕ) : Submodule K (D → K) := (restrictTotalDegree (Fin m) K k).map Φ.toLinearMap
  have hJ (p) (hp : p ∈ J) (k : ℕ) : Φ (homogeneousComponent (k + 1) p) ∈ W k := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · have : Φ (homogeneousComponent (k + 1) a) = 0 := by
        funext d; exact ho d _ (hI a ha _)
      rw [this]; exact Submodule.zero_mem _
    · have key : ∀ q : MvPolynomial (Fin m) K, Φ (homogeneousComponent (k + 1) (q * b)) ∈ W k := by
        refine Submodule.span_induction (p := fun b _ => ∀ q : MvPolynomial (Fin m) K,
          Φ (homogeneousComponent (k + 1) (q * b)) ∈ W k) ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨e, he, rfl⟩ q
          obtain ⟨c, hc⟩ := hc e he
          rw [comp_mul_lin _ _ (linForm_homog e), map_mul]
          have : Φ (linForm e) = algebraMap K _ c := by
            funext d; rw [hΦ, eval_linForm, hc d]; rfl
          rw [this, mul_comm, ← Algebra.smul_def]
          refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
          exact (mem_restrictTotalDegree _ _ _).mpr ((homogeneousComponent_isHomogeneous k q).totalDegree_le)
        · intro q; rw [mul_zero, map_zero, map_zero]; exact Submodule.zero_mem _
        · intro x y _ _ hx hy q
          rw [mul_add, map_add, map_add]; exact Submodule.add_mem _ (hx q) (hy q)
        · intro r x _ hx q
          rw [smul_eq_mul, ← mul_assoc]; exact hx _
      simpa using key 1
  have hWmono {a b : ℕ} (h : a ≤ b) : W a ≤ W b := Submodule.map_mono fun p hp =>
    (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans h)
  have hstep (k : ℕ) (hk : N ≤ k) : W (k + 1) ≤ W k := by
    rintro _ ⟨p, hp, rfl⟩
    have hp' := (mem_restrictTotalDegree _ _ _).mp hp
    have hsum : p = ∑ j ∈ Finset.range (k + 2), homogeneousComponent j p := by
      conv_lhs => rw [← sum_homogeneousComponent p]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      exact homogeneousComponent_eq_zero _ _ (by simp at hj; omega)
    change Φ p ∈ W k
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun j hj => ?_
    rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).lt_or_eq with h | rfl
    · refine hWmono (Nat.lt_succ_iff.mp h) ⟨_, ?_, rfl⟩
      exact (mem_restrictTotalDegree _ _ _).mpr ((homogeneousComponent_isHomogeneous j p).totalDegree_le)
    · have hh := homogeneousComponent_isHomogeneous (k + 1) p
      have hmem : homogeneousComponent (k + 1) p ∈ J := by
        apply hN
        rw [(homogeneousComponent (k + 1) p).as_sum]
        refine Ideal.sum_mem _ fun s hs => ?_
        have hdeg : s.degree = k + 1 := by
          have := hh (mem_support_iff.mp hs)
          rw [Finsupp.degree_eq_weight_one]; exact this
        rw [show monomial s (coeff s (homogeneousComponent (k + 1) p)) =
          C (coeff s (homogeneousComponent (k + 1) p)) * monomial s 1 by rw [C_mul_monomial, mul_one]]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (monomial_mem_pow s))
      have := hJ _ hmem k
      rwa [homogeneousComponent_of_mem hh, if_pos rfl] at this
  have hall (k : ℕ) : W (N + k) ≤ W N := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hstep (N + k) (by omega)).trans ih
  have hrange (p) : Φ p ∈ W N := hall p.totalDegree
    ⟨p, (mem_restrictTotalDegree _ _ _).mpr (by omega), rfl⟩
  have hWfin : Module.Finite K (W N) := Module.Finite.map _ _
  have hfin : Module.Finite K Φ.range := by
    have : Subalgebra.toSubmodule Φ.range ≤ W N := by rintro _ ⟨p, rfl⟩; exact hrange p
    exact Submodule.finiteDimensional_of_le this
  have hint : IsIntegral K (⟨Φ (X i), X i, rfl⟩ : Φ.range) := Algebra.IsIntegral.isIntegral _
  obtain ⟨P, hP, hP0⟩ := hint
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨d, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP.ne_zero, Polynomial.IsRoot.def]
  have h1 := congrArg (fun z : Φ.range => z.1 d) hP0
  let ev : Φ.range →ₐ[K] K := (Pi.evalAlgHom K (fun _ : D => K) d).comp Φ.range.val
  have h2 : ev (Polynomial.aeval (⟨Φ (X i), X i, rfl⟩ : Φ.range) P) = 0 := h1
  rw [← Polynomial.aeval_algHom_apply] at h2
  have h3 : ev ⟨Φ (X i), X i, rfl⟩ = o d i := by
    change Φ (X i) d = _
    rw [hΦ, eval_X]
  rw [h3] at h2
  exact h2
end FiniteOrbit
end OMA.P_mo_263319_R1_H2_R1_H2.KacAbs


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial

section ExpPoly
variable {K : Type} [Field K]

noncomputable def expSeq (μ : K) (P : Polynomial K) : ℕ → K := fun k => P.eval (k : K) * μ ^ k

def shiftSeq : Module.End K (ℕ → K) where
  toFun f k := f (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem expSeq_mem (μ : K) (P : Polynomial K) :
    expSeq μ P ∈ Module.End.maxGenEigenspace (shiftSeq (K := K)) μ := by
  have H : ∀ d : ℕ, ∀ P : Polynomial K, P.degree < d →
      expSeq μ P ∈ Module.End.maxGenEigenspace (shiftSeq (K := K)) μ := by
    intro d
    induction d with
    | zero =>
      intro P hP
      have : P = 0 := by
        by_contra h
        rw [Polynomial.degree_eq_natDegree h] at hP
        exact absurd hP (by simp)
      have h : expSeq μ P = 0 := by funext k; simp [expSeq, this]
      rw [h]; exact Submodule.zero_mem _
    | succ d ih =>
      intro P hP
      have hstep : (shiftSeq - μ • 1 : Module.End K (ℕ → K)) (expSeq μ P) =
          expSeq μ (Polynomial.C μ * (Polynomial.taylor 1 P - P)) := by
        funext k
        change P.eval ((k + 1 : ℕ) : K) * μ ^ (k + 1) - μ * (P.eval (k : K) * μ ^ k) =
          (Polynomial.C μ * (Polynomial.taylor 1 P - P)).eval (k : K) * μ ^ k
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.taylor_eval]
        push_cast
        ring
      have hdeg : (Polynomial.C μ * (Polynomial.taylor 1 P - P)).degree < d := by
        by_cases h0 : P = 0
        · rw [h0]; simp
        · have h1 : (Polynomial.taylor 1 P - P).degree < P.degree := by
            have := Polynomial.degree_sub_lt_left (p := Polynomial.taylor 1 P) (q := P) (Polynomial.degree_taylor P 1)
              (fun h => h0 (Polynomial.degree_eq_bot.mp (by rw [← Polynomial.degree_taylor P 1, h, Polynomial.degree_zero])))
              (Polynomial.leadingCoeff_taylor 1 P)
            rwa [Polynomial.degree_taylor] at this
          have h2 : (Polynomial.C μ * (Polynomial.taylor 1 P - P)).degree ≤ (Polynomial.taylor 1 P - P).degree := by
            rw [← Polynomial.smul_eq_C_mul]; exact Polynomial.degree_smul_le _ _
          have h3 : P.degree ≤ d := by
            rw [Polynomial.degree_eq_natDegree h0] at hP ⊢
            exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hP)
          exact (h2.trans_lt h1).trans_le h3
      have hm := ih _ hdeg
      rw [← hstep] at hm
      obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hm
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m + 1, ?_⟩
      rw [pow_succ, Module.End.mul_apply]
      exact hm
  exact H (P.natDegree + 1) P (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))

noncomputable def expEv (a b : ℕ) : MonoidAlgebra (Polynomial K) Kˣ →+* K :=
  MonoidAlgebra.liftNCRingHom (Polynomial.evalRingHom (b : K))
    ((powMonoidHom a).comp (Units.coeHom K)) (fun _ _ => Commute.all _ _)

theorem expEv_single (a b : ℕ) (μ : Kˣ) (P : Polynomial K) :
    expEv a b (MonoidAlgebra.single μ P) = P.eval (b : K) * μ.val ^ a :=
  MonoidAlgebra.liftNCRingHom_single _ _ _ _ _

theorem expEv_eq_zero [CharZero K] (x : MonoidAlgebra (Polynomial K) Kˣ)
    (h : ∀ k, expEv k k x = 0) (a b : ℕ) : expEv a b x = 0 := by
  classical
  have hx : x = ∑ μ ∈ x.coeff.support, MonoidAlgebra.single μ (x.coeff μ) := (MonoidAlgebra.sum_coeff_single x).symm
  have hsum : ∑ μ ∈ x.coeff.support, expSeq μ.val (x.coeff μ) = 0 := by
    funext k
    rw [Finset.sum_apply]
    have := h k
    rw [hx, map_sum] at this
    simp only [expEv_single] at this
    exact this
  have hind := (Module.End.independent_maxGenEigenspace (shiftSeq (K := K))).comp
    (Units.val_injective (α := K))
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind x.coeff.support
    (fun μ => expSeq μ.val (x.coeff μ)) (fun μ _ => expSeq_mem _ _) hsum
  rw [hx, map_sum]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hP : x.coeff μ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨k, rfl⟩
    have := congrFun (hz μ hμ) k
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ μ.ne_zero)
  rw [hP, expEv_single, Polynomial.eval_zero, zero_mul]
end ExpPoly

section Jordan
variable {K : Type} [Field K] {n : ℕ}

theorem mem_of_vanish {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    {x : KacMatrixGroup K n}
    (h : ∀ p : MvPolynomial (MatrixPairIndices n) K,
      (∀ g ∈ J, eval (matrixPairEntries g) p = 0) → eval (matrixPairEntries x) p = 0) : x ∈ J := by
  obtain ⟨I, hI⟩ := (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic J).mp hJ
  have : matrixPairEntries x ∈ matrixPairLocus J := by
    rw [hI]
    intro p hp
    refine h p fun g hg => ?_
    have : matrixPairEntries g ∈ zeroLocus K I := hI ▸ ⟨⟨g, hg⟩, rfl⟩
    exact this p hp
  obtain ⟨g, hg⟩ := this
  exact matrixPairEntries_injective hg ▸ g.2

theorem jordan_mem_charZero [CharZero K] {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    {s u : KacMatrixGroup K n} (hs : IsSS s) (hu : IsNilpotent (u.val - 1)) (hsu : Commute s u)
    (hg : s * u ∈ J) : s ∈ J := by
  classical
  obtain ⟨P, d, rfl⟩ := hs
  let R := MonoidAlgebra (Polynomial K) Kˣ
  let cst : K →+* R := (MonoidAlgebra.singleOneRingHom).comp Polynomial.C
  let pol : Polynomial K →+* R := MonoidAlgebra.singleOneRingHom
  have hpol (a b : ℕ) (Q : Polynomial K) : expEv a b (pol Q) = Q.eval (b : K) := by
    change expEv a b (MonoidAlgebra.single 1 Q) = _
    rw [expEv_single]; simp
  have hcst (a b : ℕ) (c : K) : expEv a b (cst c) = c := by
    change expEv a b (pol (Polynomial.C c)) = _
    rw [hpol, Polynomial.eval_C]
  let D (d : Fin n → Kˣ) : Matrix (Fin n) (Fin n) R :=
    P.val.map cst * Matrix.diagonal (fun i => MonoidAlgebra.single (d i) 1) * P.inv.map cst
  have hD (d : Fin n → Kˣ) (a b : ℕ) : (D d).map (expEv a b) = (matrixDiagonalEmbedding P d ^ a).val := by
    rw [← map_pow, matrixDiagonalEmbedding_val]
    simp only [D]
    rw [Matrix.map_mul, Matrix.map_mul]
    congr 1
    · congr 1
      · ext i j; exact hcst a b _
      · rw [Matrix.diagonal_map (map_zero _)]
        congr 1
        funext i
        change expEv a b (MonoidAlgebra.single (d i) 1) = _
        rw [expEv_single]; simp
    · ext i j; exact hcst a b _
  let U (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) R := (unipotentPathEntries N).map pol
  have hU (v : KacMatrixGroup K n) (hv : IsNilpotent (v.val - 1)) (a b : ℕ) :
      (U (v.val - 1)).map (expEv a b) = (v ^ b).val := by
    rw [Units.val_pow_eq_pow_val, ← sub_add_cancel v.val 1, add_sub_cancel_right,
      ← eval_unipotentPathEntries_natCast (v.val - 1) (matrix_pow_dimension_eq_zero_of_nilpotent hv)
      (fun j _ => Nat.cast_ne_zero.mpr j.factorial_ne_zero) b]
    ext i j
    exact hpol a b _
  have hu' : IsNilpotent (u⁻¹.val - 1) := by
    have h1 : u⁻¹.val - 1 = -(u⁻¹.val * (u.val - 1)) := by
      rw [mul_sub, mul_one, Units.inv_mul, neg_sub]
    rw [h1]
    refine (Commute.isNilpotent_mul_left ?_ hu).neg
    exact ((Commute.refl u).units_val.units_inv_left).sub_right (Commute.one_right _)
  let c : MatrixPairIndices n → R
    | (false, i, j) => (D d * U (u.val - 1)) i j
    | (true, i, j) => (U (u⁻¹.val - 1) * D d⁻¹) i j
  have hc (a b : ℕ) (i) : expEv a b (c i) = matrixPairEntries (matrixDiagonalEmbedding P d ^ a * u ^ b) i := by
    obtain ⟨t, i, j⟩ := i
    cases t
    · change ((D d * U (u.val - 1)).map (expEv a b)) i j = _
      rw [Matrix.map_mul, hD, hU u hu]
      rfl
    · change ((U (u⁻¹.val - 1) * D d⁻¹).map (expEv a b)) i j =
        ((matrixDiagonalEmbedding P d ^ a * u ^ b)⁻¹).val i j
      rw [Matrix.map_mul, hD, hU _ hu', mul_inv_rev, map_inv, inv_pow, inv_pow]
      rfl
  have hev (p : MvPolynomial (MatrixPairIndices n) K) (a b : ℕ) :
      expEv a b (eval₂Hom cst c p) = eval (matrixPairEntries (matrixDiagonalEmbedding P d ^ a * u ^ b)) p := by
    have : (expEv a b).comp (eval₂Hom cst c) =
        eval (matrixPairEntries (matrixDiagonalEmbedding P d ^ a * u ^ b)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [hcst]
      · intro i; simp [hc]
    exact RingHom.congr_fun this p
  apply mem_of_vanish hJ
  intro p hp
  have h0 := expEv_eq_zero (eval₂Hom cst c p) (fun k => by
    rw [hev, ← hsu.mul_pow]
    exact hp _ (J.pow_mem hg k)) 1 0
  rwa [hev, pow_one, pow_zero, mul_one] at h0

theorem unip_pow_char {p : ℕ} [Fact p.Prime] [CharP K p] {u : KacMatrixGroup K n}
    (hu : IsNilpotent (u.val - 1)) {k : ℕ} (hk : n ≤ p ^ k) : u ^ (p ^ k) = 1 := by
  apply Units.ext
  have h1 : (u.val - 1) ^ (p ^ k) = 0 := pow_eq_zero_of_le hk (matrix_pow_dimension_eq_zero_of_nilpotent hu)
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
    rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right u.val), one_pow, sub_eq_zero] at h1
    rw [Units.val_pow_eq_pow_val, h1, Units.val_one]

theorem pow_char_inj {p : ℕ} [Fact p.Prime] [CharP K p] (k : ℕ) (x : K) (hx : x ^ (p ^ k) = 1) : x = 1 := by
  have := sub_pow_char_pow (R := K) (p := p) (n := k) x 1
  rw [hx, one_pow, sub_self] at this
  exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_pos (Fact.out : p.Prime).pos k).ne').mp this)

theorem jordan_mem {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    {s u : KacMatrixGroup K n} (hs : IsSS s) (hu : IsNilpotent (u.val - 1)) (hsu : Commute s u)
    (hg : s * u ∈ J) : s ∈ J := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | rfl
  · let : Fact p.Prime := ⟨h⟩
    obtain ⟨k, hk⟩ : ∃ k, n ≤ p ^ k := ⟨n, (Nat.lt_pow_self h.one_lt).le⟩
    refine mem_of_pow_mem hJ hs (pow_char_inj (p := p) k) ?_
    have := J.pow_mem hg (p ^ k)
    rwa [hsu.mul_pow, unip_pow_char hu hk, mul_one] at this
  · let := CharP.charP_to_charZero K
    exact jordan_mem_charZero hJ hs hu hsu hg

theorem exists_jordan [IsAlgClosed K] (g : KacMatrixGroup K n) :
    ∃ s u : KacMatrixGroup K n, IsSS s ∧ IsNilpotent (u.val - 1) ∧ Commute s u ∧ s * u = g ∧
      ∀ z, Commute g z → Commute s z := by
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K))
  obtain ⟨N, hN, S, hS, hNn, hSs, hNS⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := (e g.val : Module.End K (Fin n → K)))
  have hcomm (T) (hT : T ∈ Algebra.adjoin K {e g.val}) (z : Matrix (Fin n) (Fin n) K) (hz : Commute g.val z) :
      Commute (e.symm T) z := by
    have h1 : Algebra.adjoin K {e g.val} ≤ Subalgebra.centralizer K {e z} := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
      exact (Subalgebra.mem_centralizer_iff K).mpr fun y hy => by
        rw [Set.mem_singleton_iff.mp hy]; exact (hz.map e).symm.eq
    have h2 := (Subalgebra.mem_centralizer_iff K).mp (h1 hT) (e z) rfl
    have h3 : Commute (e.symm (e z)) (e.symm T) := (show Commute (e z) T from h2).map e.symm
    rw [e.symm_apply_apply] at h3
    exact h3.symm
  have hsum : g.val = e.symm N + e.symm S := by rw [← map_add, ← hNS, e.symm_apply_apply]
  have hNil : IsNilpotent (e.symm N) := hNn.map e.symm
  have hcN : Commute g.val (e.symm N) := (hcomm N hN g.val (Commute.refl _)).symm
  have hSu : IsUnit (e.symm S) := by
    have h1 : e.symm S = g.val * (1 - g⁻¹.val * e.symm N) := by
      rw [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hsum, add_sub_cancel_left]
    rw [h1]
    refine g.isUnit.mul (IsNilpotent.isUnit_one_sub ?_)
    exact Commute.isNilpotent_mul_left hcN.units_inv_left hNil
  obtain ⟨s, hs⟩ := hSu
  have hcs (z : KacMatrixGroup K n) (hz : Commute g z) : Commute s z := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hs]
    exact hcomm S hS z.val hz.units_val
  have hsg : Commute s g := hcs g (Commute.refl g)
  refine ⟨s, s⁻¹ * g, ?_, ?_, (Commute.refl s).inv_right.mul_right hsg, mul_inv_cancel_left s g, hcs⟩
  · obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute (I := Unit) (fun _ => s)
      (fun _ => by
        have : (s.val.mulVecLin : Module.End K (Fin n → K)) = S := by
          rw [hs]
          exact e.apply_symm_apply S
        rw [this]; exact hSs) (fun _ _ => Commute.refl s)
    exact ⟨P, hP ()⟩
  · have h1 : (s⁻¹ * g).val - 1 = s⁻¹.val * e.symm N := by
      rw [Units.val_mul, hsum, ← hs, mul_add, Units.inv_mul, add_sub_cancel_right]
    rw [h1]
    refine Commute.isNilpotent_mul_left ?_ hNil
    refine Commute.units_inv_left ?_
    rw [hs]
    exact hcomm S hS _ hcN

theorem jordan_in [IsAlgClosed K] {J : Subgroup (KacMatrixGroup K n)} (hJ : MatrixZariskiClosed J)
    {g : KacMatrixGroup K n} (hg : g ∈ J) :
    ∃ s ∈ J, ∃ u ∈ J, IsSS s ∧ IsNilpotent (u.val - 1) ∧ Commute s u ∧ s * u = g ∧
      ∀ z, Commute g z → Commute s z := by
  obtain ⟨s, u, hs, hu, hsu, he, hz⟩ := exists_jordan g
  have hsJ := jordan_mem hJ hs hu hsu (he ▸ hg)
  refine ⟨s, hsJ, u, ?_, hs, hu, hsu, he, hz⟩
  have : u = s⁻¹ * g := by rw [← he, inv_mul_cancel_left]
  exact this ▸ J.mul_mem (J.inv_mem hsJ) hg
end Jordan
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial

section Structure
variable {K : Type} [Field K] {n : ℕ}

theorem isSS_one : IsSS (1 : KacMatrixGroup K n) := ⟨1, 1, map_one _⟩

theorem emb_pow_inj {P : KacMatrixGroup K n} {d : Fin n → Kˣ} {e : ℕ}
    (he : ∀ x : K, x ^ e = 1 → x = 1) (h : matrixDiagonalEmbedding P d ^ e = 1) : d = 1 := by
  have h1 : diagonalMatrixUnits (d ^ e) = (1 : KacMatrixGroup K n) := by
    rw [← map_pow] at h
    apply (MulAut.conj P).injective
    rw [map_one]; exact h
  funext i
  apply Units.ext
  apply he
  have h2 := congrArg (fun g : KacMatrixGroup K n => g.val i i) h1
  have h3 : (diagonalMatrixUnits (d ^ e)).val = Matrix.diagonal (fun i => ((d ^ e) i).val) := rfl
  simp only [h3, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at h2
  simpa using h2

theorem emb_inj {P : KacMatrixGroup K n} {d d' : Fin n → Kˣ}
    (h : matrixDiagonalEmbedding P d = matrixDiagonalEmbedding P d') : d = d' := by
  have : matrixDiagonalEmbedding P (d / d') ^ 1 = 1 := by rw [pow_one, _root_.map_div, h, div_self']
  have := emb_pow_inj (e := 1) (fun x hx => by simpa using hx) this
  exact div_eq_one.mp this

theorem ss_pow_eq_one {s : KacMatrixGroup K n} (hs : IsSS s) {e : ℕ}
    (he : ∀ x : K, x ^ e = 1 → x = 1) (h : s ^ e = 1) : s = 1 := by
  obtain ⟨P, d, rfl⟩ := hs
  rw [emb_pow_inj he h, map_one]

/-- If all semisimple elements of a group commute with it, a fixed power of the semisimple part
is a polynomial function. -/
theorem exists_ss_map [IsAlgClosed K] {J : Subgroup (KacMatrixGroup K n)}
    (hcent : ∀ s ∈ J, IsSS s → ∀ g ∈ J, Commute s g) :
    ∃ (e : ℕ) (Pl : MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K),
      (∀ x : K, x ^ e = 1 → x = 1) ∧
      ∀ s ∈ J, ∀ u ∈ J, IsSS s → IsNilpotent (u.val - 1) → Commute s u →
        ∀ i, matrixPairEntries (s ^ e) i = eval (matrixPairEntries (s * u)) (Pl i) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with h | rfl
  · let : Fact p.Prime := ⟨h⟩
    obtain ⟨k, hk⟩ : ∃ k, n ≤ p ^ k := ⟨n, (Nat.lt_pow_self h.one_lt).le⟩
    refine ⟨p ^ k, matrixPowerPairPolynomials (p ^ k), pow_char_inj (p := p) k, ?_⟩
    intro s _ u _ _ hu hsu i
    have := congrFun (eval_matrixPowerPairPolynomials (p ^ k) (s * u)) i
    rw [this, hsu.mul_pow, unip_pow_char hu hk, mul_one]
  · let := CharP.charP_to_charZero K
    let Ss := {s : KacMatrixGroup K n // s ∈ J ∧ IsSS s}
    obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
      (fun s : Ss => s.1)
      (fun s => by
        obtain ⟨Q, hQ⟩ := s.2.2
        exact isSemisimple_of_mem_matrixDiagonalEmbedding Q s.1 hQ)
      (fun a b => hcent a.1 a.2.1 a.2.2 b.1 b.2.1)
    choose χ hχ using hP
    let r (i j : Fin n) : Prop := ∀ s : Ss, χ s i = χ s j
    let cl (k : Fin n) : Finset (Fin n) := Finset.univ.filter fun l => r l k
    have hcl (k) : k ∈ cl k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
    let q (b : Bool) (k : Fin n) : MvPolynomial (MatrixPairIndices n) K :=
      C (((cl k).card : K)⁻¹) * ∑ l ∈ cl k, matrixConjEntryPolynomial P⁻¹ b l l
    let Pl : MatrixPairIndices n → MvPolynomial (MatrixPairIndices n) K := fun i =>
      ∑ k, C (P.val i.2.1 k * P.inv k i.2.2) * q i.1 k
    -- the class average recovers the diagonal entries
    have key (s : Ss) (u : KacMatrixGroup K n) (hu : u ∈ J) (hun : IsNilpotent (u.val - 1)) (k : Fin n) :
        ((cl k).card : K)⁻¹ * ∑ l ∈ cl k, (P.inv * (s.1 * u).val * P.val) l l = (χ s k).val := by
      let E : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun l => if l ∈ cl k then 1 else 0
      let u' := P.inv * u.val * P.val
      let Δ (s : Ss) : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (χ s i).val
      have hs' (s : Ss) : P.inv * s.1.val * P.val = Δ s := by
        rw [← hχ s, matrixDiagonalEmbedding_val]
        simp only [mul_assoc, P.inv_val, mul_one]
        rw [← mul_assoc, P.inv_val, one_mul]
      have hmul : P.inv * (s.1 * u).val * P.val = Δ s * u' := by
        rw [← hs' s, Units.val_mul]
        simp only [u', mul_assoc]
        rw [← mul_assoc P.val P.inv, P.val_inv, one_mul]
      have hΔu (t : Ss) : Commute (Δ t) u' := by
        have h1 := (hcent t.1 t.2.1 t.2.2 u hu).units_val
        change Δ t * u' = u' * Δ t
        rw [← hs' t]
        calc _ = P.inv * (t.1.val * (P.val * P.inv) * u.val) * P.val := by simp only [u', mul_assoc]
          _ = P.inv * (u.val * (P.val * P.inv) * t.1.val) * P.val := by rw [P.val_inv, mul_one, mul_one, h1.eq]
          _ = _ := by simp only [u', mul_assoc]
      have hEu : Commute E u' := by
        change E * u' = u' * E
        ext a b
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases hab : u' a b = 0
        · rw [hab]; simp
        · have hr : ∀ t : Ss, χ t a = χ t b := by
            intro t
            have := congrFun (congrFun (hΔu t).eq a) b
            rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
            exact Units.ext (mul_left_cancel₀ hab this)
          have : (a ∈ cl k) ↔ (b ∈ cl k) := by
            simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h t => (hr t).symm.trans (h t), fun h t => (hr t).trans (h t)⟩
          simp only [this, mul_comm]
      have hu'nil : IsNilpotent (u' - 1) := by
        have h1 : u' - 1 = P.inv * (u.val - 1) * P.val := by
          rw [mul_sub, sub_mul, mul_one, P.inv_val]
        rw [h1]
        obtain ⟨m, hm⟩ := hun
        refine ⟨m, ?_⟩
        have h2 := Units.conj_pow' P (u.val - 1) m
        change (P⁻¹.val * (u.val - 1) * P.val) ^ m = 0
        rw [h2, hm, mul_zero, zero_mul]
      have hEΔ : Commute E (Δ s) := Matrix.commute_diagonal _ _
      have htr : (E * Δ s * (u' - 1)).trace = 0 := by
        refine (Matrix.isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_left ?_ hu'nil)).eq_zero
        exact ((hEu.mul_left (hΔu s))).sub_right (Commute.one_right _)
      have h3 : (E * (Δ s * u')).trace = (E * Δ s).trace := by
        rw [mul_sub, mul_one, Matrix.trace_sub, sub_eq_zero, mul_assoc] at htr
        exact htr
      have htrE (M : Matrix (Fin n) (Fin n) K) : (E * M).trace = ∑ l ∈ cl k, M l l := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, E, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hmul, ← htrE, h3, htrE]
      have h4 : ∑ l ∈ cl k, (Δ s) l l = (cl k).card * (χ s k).val := by
        rw [Finset.sum_congr rfl (g := fun _ => (χ s k).val) (fun l hl => by
          change (Matrix.diagonal fun i => (χ s i).val) l l = _
          rw [Matrix.diagonal_apply_eq, (Finset.mem_filter.mp hl).2 s]), Finset.sum_const, nsmul_eq_mul]
      rw [h4, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem (hcl k)))]
    refine ⟨1, Pl, fun x hx => by simpa using hx, ?_⟩
    intro s hs u hu hss hun hsu i
    rw [pow_one]
    have hq (t : Ss) (v : KacMatrixGroup K n) (hv : v ∈ J) (hvn : IsNilpotent (v.val - 1)) (b : Bool)
        (g : KacMatrixGroup K n) (hg : (if b then g.inv else g.val) = (t.1 * v).val) (k : Fin n) :
        eval (matrixPairEntries g) (q b k) = (χ t k).val := by
      rw [← key t v hv hvn k]
      simp only [q, map_mul, eval_C, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [eval_matrixConjEntryPolynomial, hg]
      rfl
    obtain ⟨b, i, j⟩ := i
    have hent (t : Ss) : ∑ k, P.val i k * P.inv k j * (χ t k).val = t.1.val i j := by
      rw [← hχ t, matrixDiagonalEmbedding_val, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]; ring
    have hev : eval (matrixPairEntries (s * u)) (Pl (b, i, j)) =
        ∑ k, P.val i k * P.inv k j * eval (matrixPairEntries (s * u)) (q b k) := by
      simp only [Pl, map_sum, map_mul, eval_C]
    rw [hev]
    cases b
    · simp only [hq ⟨s, hs, hss⟩ u hu hun false (s * u) rfl]
      rw [hent]; rfl
    · have huinv : IsNilpotent (u⁻¹.val - 1) := by
        have h1 : u⁻¹.val - 1 = -(u⁻¹.val * (u.val - 1)) := by
          rw [mul_sub, mul_one, Units.inv_mul, neg_sub]
        rw [h1]
        refine (Commute.isNilpotent_mul_left ?_ hun).neg
        exact ((Commute.refl u).units_val.units_inv_left).sub_right (Commute.one_right _)
      have hsinv : IsSS s⁻¹ := by
        obtain ⟨Q, d, rfl⟩ := hss
        exact ⟨Q, d⁻¹, map_inv _ _⟩
      have hinv : (if true then (s * u).inv else (s * u).val) = (s⁻¹ * u⁻¹).val := by
        rw [hsu.inv_inv.eq, ← mul_inv_rev]; rfl
      simp only [hq ⟨s⁻¹, J.inv_mem hs, hsinv⟩ u⁻¹ (J.inv_mem hu) huinv true (s * u) hinv]
      rw [hent]; rfl

theorem matrix_const_of_finite {U : Subgroup (KacMatrixGroup K n)}
    (hU : @IsIrreducible U (matrixZariski U) Set.univ) (q : MvPolynomial (MatrixPairIndices n) K)
    (hf : (Set.range fun g : U => eval (matrixPairEntries g.1) q).Finite) (g h : U) :
    eval (matrixPairEntries g.1) q = eval (matrixPairEntries h.1) q := by
  classical
  let hprime := (matrixZariski_irreducible_univ_iff U).mp hU
  have hmem : ∏ c ∈ hf.toFinset, (q - C c) ∈ vanishingIdeal K (matrixPairLocus U) := by
    rintro _ ⟨x, rfl⟩
    change eval (matrixPairEntries x.1) _ = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (hf.mem_toFinset.mpr ⟨x, rfl⟩) ?_
    simp
  obtain ⟨c, -, hc⟩ := (hprime.prod_mem_iff).mp hmem
  have H (x : U) : eval (matrixPairEntries x.1) q = c := by
    have := hc _ ⟨x, rfl⟩
    change eval (matrixPairEntries x.1) (q - C c) = 0 at this
    simpa [sub_eq_zero] using this
  rw [H g, H h]

theorem closed_of_polys {G H : Subgroup (KacMatrixGroup K n)} (hG : MatrixZariskiClosed G) (hle : H ≤ G)
    (Q : Set (MvPolynomial (MatrixPairIndices n) K))
    (h : ∀ g ∈ G, (∀ q ∈ Q, eval (matrixPairEntries g) q = 0) → g ∈ H)
    (h' : ∀ g ∈ H, ∀ q ∈ Q, eval (matrixPairEntries g) q = 0) : MatrixZariskiClosed H := by
  obtain ⟨I, hI⟩ := (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG
  refine (matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic H).mpr ⟨I ⊔ Ideal.span Q, ?_⟩
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    have h1 : matrixPairEntries g.1 ∈ zeroLocus K I := hI ▸ ⟨⟨g.1, hle g.2⟩, rfl⟩
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
    rw [map_add, h1 a ha, zero_add]
    have h2 : Ideal.span Q ≤ RingHom.ker (eval (matrixPairEntries g.1)) :=
      Ideal.span_le.mpr fun q hq => h' g.1 g.2 q hq
    exact h2 hb
  · intro hx
    have h1 : x ∈ matrixPairLocus G := hI ▸ fun p hp => hx p (Ideal.mem_sup_left hp)
    obtain ⟨g, rfl⟩ := h1
    exact ⟨⟨g.1, h g.1 g.2 fun q hq => hx q (Ideal.mem_sup_right (Ideal.subset_span hq))⟩, rfl⟩

/-- Every semisimple element of a connected closed group lies in a torus of the group. -/
theorem ss_mem_torus [IsAlgClosed K] (J : Subgroup (KacMatrixGroup K n)) (hJ : MatrixZariskiClosed J)
    (hJi : @IsIrreducible J (matrixZariski J) Set.univ) :
    ∀ s ∈ J, IsSS s → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T := by
  let Cover (J : Subgroup (KacMatrixGroup K n)) := ∀ s ∈ J, IsSS s → ∃ T ≤ J, IsMatrixTorus T ∧ s ∈ T
  have H (d : ℕ) : ∀ (J : Subgroup (KacMatrixGroup K n)), MatrixZariskiClosed J →
      ∀ hJi : @IsIrreducible J (matrixZariski J) Set.univ,
        matrixSubgroupCoheight J hJi = d → Cover J := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro J hJ hJi hd
      let C (s : KacMatrixGroup K n) := matrixIdentityComponent (J ⊓ Subgroup.centralizer {s})
      have hCJ (s) : C s ≤ J := (matrixIdentityComponent_le _).trans inf_le_left
      have hcoverC {s : KacMatrixGroup K n} (hs : ¬ ∀ g ∈ J, Commute s g)
          {a : KacMatrixGroup K n} (ha : a ∈ C s) (hpa : IsSS a) :
          ∃ T ≤ J, IsMatrixTorus T ∧ a ∈ T := by
        have hlt : C s < J := by
          refine lt_of_le_of_ne (hCJ s) (fun he => hs ?_)
          intro x hx
          have hx' : x ∈ C s := he.symm ▸ hx
          exact (Subgroup.mem_centralizer_singleton_iff.mp (matrixIdentityComponent_le _ hx').2).symm
        obtain ⟨hclosed, hirr⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent
          (matrixZariskiClosed_inf hJ (matrixZariskiClosed_centralizer {s}))
        obtain ⟨T, hTC, hT, haT⟩ := ih _ ((matrixSubgroupCoheight_lt_of_lt hclosed hirr hJi hlt).trans_eq hd)
          (C s) hclosed hirr rfl a ha hpa
        exact ⟨T, hTC.trans (hCJ s), hT, haT⟩
      by_cases hall : ∀ s ∈ J, IsSS s → ∀ g ∈ J, Commute s g
      · obtain ⟨e, Pl, he, hPl⟩ := exists_ss_map hall
        have hdec (g : J) := jordan_in hJ g.2
        choose σ hσ υ hυ hσs hυn hσυ hprod _ using hdec
        let Pw : Subgroup (KacMatrixGroup K n) :=
          { carrier := {x | ∃ s ∈ J, IsSS s ∧ s ^ e = x}
            one_mem' := ⟨1, J.one_mem, isSS_one, one_pow _⟩
            mul_mem' := by
              rintro _ _ ⟨s, hs, hss, rfl⟩ ⟨t, ht, hts, rfl⟩
              have hst := hall s hs hss t ht
              obtain ⟨P, a, b, ha, hb⟩ := exists_simul_diag hss hts hst
              exact ⟨s * t, J.mul_mem hs ht, ⟨P, a * b, by rw [map_mul, ← ha, ← hb]⟩, hst.mul_pow e⟩
            inv_mem' := by
              rintro _ ⟨s, hs, ⟨P, d, hd⟩, rfl⟩
              exact ⟨s⁻¹, J.inv_mem hs, ⟨P, d⁻¹, by rw [map_inv, hd]⟩, inv_pow s e⟩ }
        let A : Subgroup (KacMatrixGroup K n) := ⊤
        let : TopologicalSpace A := matrixZariski A
        let : TopologicalSpace J := matrixZariski J
        let f : J → A := fun g => ⟨σ g ^ e, Subgroup.mem_top _⟩
        have hf : Continuous f := by
          refine continuous_matrixZariski_of_polynomials f Pl fun g i => ?_
          have := hPl (σ g) (hσ g) (υ g) (hυ g) (hσs g) (hυn g) (hσυ g) i
          rwa [hprod g] at this
        have hfim : f '' (Set.univ : Set J) = (Pw.subgroupOf A : Set A) := by
          ext x
          constructor
          · rintro ⟨g, -, rfl⟩
            exact ⟨σ g, hσ g, hσs g, rfl⟩
          · rintro ⟨s, hs, hss, hx⟩
            refine ⟨⟨s, hs⟩, Set.mem_univ _, Subtype.ext ?_⟩
            refine Eq.trans ?_ (show s ^ e = x.1 from hx)
            change σ ⟨s, hs⟩ ^ e = s ^ e
            apply matrixPairEntries_injective
            funext i
            have h1 := hPl _ (hσ ⟨s, hs⟩) _ (hυ ⟨s, hs⟩) (hσs ⟨s, hs⟩) (hυn ⟨s, hs⟩) (hσυ ⟨s, hs⟩) i
            have h2 := hPl s hs 1 J.one_mem hss (by simp) (Commute.one_right s) i
            rw [hprod] at h1
            rw [mul_one] at h2
            exact h1.trans h2.symm
        obtain ⟨P, hP⟩ := exists_matrixDiagonalEmbedding_of_isSemisimple_of_commute
          (fun s : {s : KacMatrixGroup K n // s ∈ J ∧ IsSS s} => s.1)
          (fun s => by
            obtain ⟨Q, hQ⟩ := s.2.2
            exact isSemisimple_of_mem_matrixDiagonalEmbedding Q s.1 hQ)
          (fun a b => hall a.1 a.2.1 a.2.2 b.1 b.2.1)
        have hT : IsMatrixTorus (matrixSubgroupClosure Pw) := by
          refine ⟨matrixZariskiClosed_matrixSubgroupClosure Pw, ?_, ⟨P, matrixSubgroupClosure_le ?_
            (matrixZariskiClosed_matrixDiagonalEmbedding_range P)⟩⟩
          · apply (matrixZariski_irreducible_subgroupOf_top_iff _).mp
            rw [matrixSubgroupClosure_subgroupOf_top, ← hfim]
            exact (hJi.image f hf.continuousOn).closure
          · rintro _ ⟨s, hs, hss, rfl⟩
            exact Subgroup.pow_mem _ (hP ⟨s, hs, hss⟩) e
        intro s hs hss
        refine ⟨matrixSubgroupClosure Pw, matrixSubgroupClosure_le ?_ hJ, hT, ?_⟩
        · rintro _ ⟨s, hs, -, rfl⟩
          exact J.pow_mem hs e
        · exact mem_of_pow_mem hT.closed hss he (le_matrixSubgroupClosure Pw ⟨s, hs, hss, rfl⟩)
      · push Not at hall
        obtain ⟨t, ht, htss, g₀, hg₀, htg⟩ := hall
        have htnc : ¬ ∀ g ∈ J, Commute t g := fun h => htg (h g₀ hg₀)
        intro s hs hss
        by_cases hsc : ∀ g ∈ J, Commute s g
        · have hst : Commute s t := hsc t ht
          have hstss : IsSS (s * t) := by
            obtain ⟨P, a, b, ha, hb⟩ := exists_simul_diag hss htss hst
            exact ⟨P, a * b, by rw [map_mul, ← ha, ← hb]⟩
          have htC : t ∈ C t := matrix_mem_connectedCentralizer_of_primeToOrder J hJ hJi ⟨t, ht⟩ htss
          have hstC : s * t ∈ C (s * t) := matrix_mem_connectedCentralizer_of_primeToOrder J hJ hJi
            ⟨s * t, J.mul_mem hs ht⟩ hstss
          have he : C (s * t) = C t := congrArg matrixIdentityComponent
            (matrixCentralizer_mul_eq_of_central (a := t)
              (Subgroup.mem_centralizer_iff.mpr fun g hg => (hsc g hg).symm.eq))
          rw [he] at hstC
          have hsC : s ∈ C t := ((C t).mul_mem_cancel_right htC).mp hstC
          exact hcoverC htnc hsC hss
        · exact hcoverC hsc (matrix_mem_connectedCentralizer_of_primeToOrder J hJ hJi ⟨s, hs⟩ hss) hss
  exact H _ J hJ hJi rfl

theorem ss_mem_of_central [IsAlgClosed K] {U S : Subgroup (KacMatrixGroup K n)} (hU : MatrixZariskiClosed U)
    (hUi : @IsIrreducible U (matrixZariski U) Set.univ) (hS : IsMatrixMaximalTorus U S)
    (hc : ∀ s ∈ S, ∀ g ∈ U, Commute s g) : ∀ s ∈ U, IsSS s → s ∈ S := by
  intro s hs hss
  obtain ⟨T, hTU, hT, hsT⟩ := ss_mem_torus U hU hUi s hs hss
  exact central_torus_le hU hS hT hTU hc hsT

/-- A connected group with central maximal torus: its unipotent elements form a closed subgroup. -/
theorem exists_unipotent_subgroup [IsAlgClosed K] {U S : Subgroup (KacMatrixGroup K n)}
    (hU : MatrixZariskiClosed U)
    (hUi : @IsIrreducible U (matrixZariski U) Set.univ) (hS : IsMatrixMaximalTorus U S)
    (hc : ∀ s ∈ S, ∀ g ∈ U, Commute s g) :
    ∃ N : Subgroup (KacMatrixGroup K n), MatrixZariskiClosed N ∧
      ∀ g, g ∈ N ↔ g ∈ U ∧ IsNilpotent (g.val - 1) := by
  classical
  have hmem := ss_mem_of_central hU hUi hS hc
  have hall : ∀ s ∈ U, IsSS s → ∀ g ∈ U, Commute s g := fun s hs hss g hg => hc s (hmem s hs hss) g hg
  obtain ⟨e, Pl, he, hPl⟩ := exists_ss_map hall
  have hdec (g : U) := jordan_in hU g.2
  choose σ hσ υ hυ hσs hυn hσυ hprod _ using hdec
  let f (g : U) : KacMatrixGroup K n := σ g ^ e
  have hf (g : U) (i) : matrixPairEntries (f g) i = eval (matrixPairEntries g.1) (Pl i) := by
    have := hPl (σ g) (hσ g) (υ g) (hυ g) (hσs g) (hυn g) (hσυ g) i
    rwa [hprod g] at this
  have hf' (s : KacMatrixGroup K n) (hs : s ∈ U) (hss : IsSS s) : f ⟨s, hs⟩ = s ^ e := by
    apply matrixPairEntries_injective
    funext i
    have h2 := hPl s hs 1 U.one_mem hss (by simp) (Commute.one_right s) i
    rw [mul_one] at h2
    exact (hf ⟨s, hs⟩ i).trans h2.symm
  have hfS (g : U) : f g ∈ S := S.pow_mem (hmem _ (hσ g) (hσs g)) e
  obtain ⟨P, hP⟩ := hS.2.1.diagonal
  have hrep (x : S) : ∃ d, matrixDiagonalEmbedding P d = x.1 := hP x.2
  choose χ hχ using hrep
  -- block determinants
  let cl (k : Fin n) : Finset (Fin n) := Finset.univ.filter fun l => ∀ x : S, χ x l = χ x k
  have hcl (k) : k ∈ cl k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  let E (k : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun l => if l ∈ cl k then 1 else 0
  have hEE (k) : E k * E k = E k := by
    simp only [E, Matrix.diagonal_mul_diagonal]
    congr 1; funext l; split_ifs <;> simp
  let co (g : KacMatrixGroup K n) : Matrix (Fin n) (Fin n) K := P.inv * g.val * P.val
  have hco (g h) : co (g * h) = co g * co h := by
    simp only [co, Units.val_mul, mul_assoc]
    rw [← mul_assoc P.val P.inv, P.val_inv, one_mul]
  have hcoS (x : S) : co x.1 = Matrix.diagonal fun i => (χ x i).val := by
    simp only [co]
    rw [← hχ x, matrixDiagonalEmbedding_val]
    simp only [mul_assoc, P.inv_val, mul_one]
    rw [← mul_assoc, P.inv_val, one_mul]
  have hEU (k) (g) (hg : g ∈ U) : Commute (E k) (co g) := by
    change E k * co g = co g * E k
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hab : co g a b = 0
    · rw [hab]; simp
    · have hr : ∀ t : S, χ t a = χ t b := by
        intro t
        have h1 : co t.1 * co g = co g * co t.1 := by rw [← hco, ← hco, (hc t.1 t.2 g hg).eq]
        have := congrFun (congrFun h1 a) b
        rw [hcoS, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
        exact Units.ext (mul_left_cancel₀ hab this)
      have : (a ∈ cl k) ↔ (b ∈ cl k) := by
        simp only [cl, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h t => (hr t).symm.trans (h t), fun h t => (hr t).trans (h t)⟩
      simp only [this, mul_comm]
  let δ (k : Fin n) (g : KacMatrixGroup K n) : K := (E k * co g + (1 - E k)).det
  have hδmul (k) (g h) (hg : g ∈ U) : δ k (g * h) = δ k g * δ k h := by
    simp only [δ]
    rw [← Matrix.det_mul, hco]
    congr 1
    have h1 : E k * co g * (E k * co h) = E k * (co g * co h) := by
      rw [(hEU k g hg).eq, mul_assoc, ← mul_assoc (E k), hEE, ← mul_assoc, ← (hEU k g hg).eq, mul_assoc]
    have h2 : E k * co g * (1 - E k) = 0 := by
      rw [mul_sub, mul_one, (hEU k g hg).eq, mul_assoc (co g) (E k) (E k), hEE, sub_self]
    have h3 : (1 - E k) * (E k * co h) = 0 := by
      rw [sub_mul, one_mul, ← mul_assoc (E k) (E k) (co h), hEE, sub_self]
    have h4 : (1 - E k) * (1 - E k) = 1 - E k := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hEE, sub_self, sub_zero]
    rw [add_mul, mul_add, mul_add, h1, h2, h3, h4, add_zero, zero_add]
  have hδS (k) (x : S) : δ k x.1 = (χ x k).val ^ (cl k).card := by
    simp only [δ]
    rw [hcoS]
    have : E k * Matrix.diagonal (fun i => (χ x i).val) + (1 - E k) =
        Matrix.diagonal fun l => if l ∈ cl k then (χ x k).val else 1 := by
      rw [← Matrix.diagonal_one]
      simp only [E, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub, Matrix.diagonal_add]
      congr 1; funext l
      by_cases hl : l ∈ cl k
      · simp [hl, (Finset.mem_filter.mp hl).2 x]
      · simp [hl]
    rw [this, Matrix.det_diagonal, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hδu (k) (u) (hu : u ∈ U) (hun : IsNilpotent (u.val - 1)) : δ k u = 1 := by
    have h1 : co u - 1 = P⁻¹.val * (u.val - 1) * P.val := by
      change P.inv * u.val * P.val - 1 = P.inv * (u.val - 1) * P.val
      rw [mul_sub, sub_mul, mul_one, P.inv_val]
    have h2 : IsNilpotent (co u - 1) := by
      rw [h1]
      obtain ⟨m, hm⟩ := hun
      exact ⟨m, by rw [Units.conj_pow', hm, mul_zero, zero_mul]⟩
    have h3 : IsNilpotent (E k * (co u - 1)) :=
      Commute.isNilpotent_mul_left ((hEU k u hu).sub_right (Commute.one_right _)) h2
    have h4 : E k * co u + (1 - E k) = 1 + E k * (co u - 1) := by rw [mul_sub, mul_one]; abel
    simp only [δ]
    rw [h4]
    have h5 := Matrix.isUnit_iff_isUnit_det _ |>.mp h3.isUnit_one_add
    have h6 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h3
    have h7 : Matrix.charpoly (E k * (co u - 1)) = Polynomial.X ^ Fintype.card (Fin n) :=
      sub_eq_zero.mp h6.eq_zero
    have h8 := congrArg (Polynomial.eval (-1)) h7
    rw [Matrix.eval_charpoly, Polynomial.eval_pow, Polynomial.eval_X] at h8
    have h9 : Matrix.scalar (Fin n) (-1 : K) - E k * (co u - 1) = -(1 + E k * (co u - 1)) := by
      rw [map_neg, map_one]; abel
    rw [h9, Matrix.det_neg] at h8
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h8.trans (mul_one _).symm)
  have hδf (k) (g : U) : δ k (f g) = δ k g.1 ^ e := by
    have h1 : δ k g.1 = δ k (σ g) := by
      conv_lhs => rw [← hprod g]
      rw [hδmul k _ _ (hσ g), hδu k _ (hυ g) (hυn g), mul_one]
    rw [h1]
    have h2 := hδS k ⟨σ g, hmem _ (hσ g) (hσs g)⟩
    have h3 := hδS k ⟨f g, hfS g⟩
    have h4 : χ ⟨f g, hfS g⟩ = χ ⟨σ g, hmem _ (hσ g) (hσs g)⟩ ^ e := by
      apply emb_inj (P := P)
      rw [hχ, map_pow, hχ]
    change δ k (f g) = _ at h3
    change δ k (σ g) = _ at h2
    rw [h3, h4, h2, Pi.pow_apply, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul, mul_comm]
  -- the map f is multiplicative
  have hfU (g : U) : f g ∈ U := hS.1 (hfS g)
  have hfmul (v g : U) : f (v * g) = f v * f g := by
    let z (g : U) : S := ⟨f (v * g) * (f g)⁻¹ * (f v)⁻¹,
      S.mul_mem (S.mul_mem (hfS _) (S.inv_mem (hfS _))) (S.inv_mem (hfS _))⟩
    let M := n.factorial
    have hz (g : U) (k : Fin n) : (χ (z g) k).val ^ M = 1 := by
      have h1 : δ k (z g).1 = 1 := by
        have h2 : (z g).1 * f v * f g = f (v * g) := by simp [z]
        have h3 := congrArg (δ k) h2
        rw [hδmul k _ _ (U.mul_mem (hS.1 (z g).2) (hfU v)), hδmul k _ _ (hS.1 (z g).2), hδf, hδf, hδf] at h3
        change _ = δ k (v.1 * g.1) ^ e at h3
        rw [hδmul k _ _ v.2, mul_pow, mul_assoc] at h3
        have hne : δ k v.1 ^ e * δ k g.1 ^ e ≠ 0 := by
          have hn (y : U) : δ k y.1 ≠ 0 := by
            intro h0
            have h5 := hδmul k y.1 y.1⁻¹ y.2
            rw [mul_inv_cancel, h0, zero_mul, hδu k 1 U.one_mem (by simp)] at h5
            exact one_ne_zero h5
          exact mul_ne_zero (pow_ne_zero _ (hn v)) (pow_ne_zero _ (hn g))
        exact mul_right_cancel₀ hne (h3.trans (one_mul _).symm)
      rw [hδS] at h1
      have hdvd : (cl k).card ∣ M := Nat.dvd_factorial (Finset.card_pos.mpr ⟨k, hcl k⟩)
        ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, pow_mul, h1, one_pow]
    let q (i j : Fin n) : MvPolynomial (MatrixPairIndices n) K :=
      ∑ k, bind₁ (fun i => matrixTranslateAndOnePolynomials v.1 (Sum.inl i)) (Pl (false, i, k)) * Pl (true, k, j)
    have hq (i j) (g : U) : eval (matrixPairEntries g.1) (q i j) = ((z g).1 * f v).val i j := by
      have h1 : (z g).1 * f v = f (v * g) * (f g)⁻¹ := by simp [z]
      rw [h1, Units.val_mul, Matrix.mul_apply]
      simp only [q, map_sum, map_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_matrixTranslatePolynomials]
      rw [← hf g (true, k, j)]
      congr 1
      exact (hf (v * g) (false, i, k)).symm
    have hfinS : (Set.range z).Finite := by
      have h1 : (Set.range fun g => χ (z g)).Finite := by
        have h2 : {x : Kˣ | x.val ^ M = 1}.Finite := by
          refine Set.Finite.preimage (f := fun x : Kˣ => x.val) (Units.val_injective.injOn)
            (s := {x : K | x ^ M = 1}) ?_
          have h3 : (Polynomial.X ^ M - 1 : Polynomial K) ≠ 0 :=
            Polynomial.X_pow_sub_C_ne_zero n.factorial_pos 1
          refine ((Polynomial.X ^ M - 1 : Polynomial K).roots.toFinset.finite_toSet).subset fun x hx => ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h3]
          simp [Polynomial.IsRoot, sub_eq_zero.mpr hx]
        refine (Set.Finite.pi' (fun _ : Fin n => h2)).subset ?_
        rintro _ ⟨g, rfl⟩ k
        exact hz g k
      refine Set.Finite.of_finite_image (f := χ) ?_ ?_
      · rw [← Set.range_comp]; exact h1
      · intro a _ b _ hab
        apply Subtype.ext
        rw [← hχ a, ← hχ b, hab]
    have hconst (g : U) : z g = z 1 := by
      apply Subtype.ext
      apply mul_right_cancel (b := f v)
      apply Units.ext
      ext i j
      rw [← hq i j g, ← hq i j 1]
      refine matrix_const_of_finite hUi _ ?_ g 1
      refine (hfinS.image fun x : S => (x.1 * f v).val i j).subset ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨z g, ⟨g, rfl⟩, (hq i j g).symm⟩
    have hf1 : f 1 = 1 := by
      have := hf' 1 U.one_mem isSS_one
      rw [one_pow] at this; exact this
    have hz1 : (z 1).1 = 1 := by simp [z, hf1]
    have h1 := congrArg Subtype.val (hconst g)
    rw [hz1] at h1
    change f (v * g) * (f g)⁻¹ * (f v)⁻¹ = 1 at h1
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
  have hker (g : U) : f g = 1 ↔ IsNilpotent (g.1.val - 1) := by
    constructor
    · intro h
      have := ss_pow_eq_one (hσs g) he h
      have h1 := hprod g
      rw [this, one_mul] at h1
      rw [← h1]; exact hυn g
    · intro h
      apply matrixPairEntries_injective
      funext i
      have h2 := hPl 1 U.one_mem g.1 g.2 isSS_one h (Commute.one_left _) i
      rw [one_mul, one_pow] at h2
      exact (hf g i).trans h2.symm
  let F : U →* KacMatrixGroup K n := MonoidHom.mk' f hfmul
  let N : Subgroup (KacMatrixGroup K n) := F.ker.map U.subtype
  have hN (g) : g ∈ N ↔ g ∈ U ∧ IsNilpotent (g.val - 1) := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (hker x).mp hx⟩
    · rintro ⟨hg, hn⟩
      exact ⟨⟨g, hg⟩, (hker ⟨g, hg⟩).mpr hn, rfl⟩
  refine ⟨N, ?_, hN⟩
  refine closed_of_polys hU (fun g hg => ((hN g).mp hg).1)
    (Set.range fun i => Pl i - C (matrixPairEntries (1 : KacMatrixGroup K n) i)) ?_ ?_
  · intro g hg h
    refine (hN g).mpr ⟨hg, (hker ⟨g, hg⟩).mp ?_⟩
    apply matrixPairEntries_injective
    funext i
    have := h _ ⟨i, rfl⟩
    rw [map_sub, eval_C, sub_eq_zero] at this
    exact (hf ⟨g, hg⟩ i).trans this
  · rintro g hg _ ⟨i, rfl⟩
    obtain ⟨hgU, hn⟩ := (hN g).mp hg
    have := (hker ⟨g, hgU⟩).mpr hn
    rw [map_sub, eval_C, sub_eq_zero, ← hf ⟨g, hgU⟩ i, this]

/-- If the unipotent part is finite, the group is its maximal torus. -/
theorem le_torus_of_finite [IsAlgClosed K] {U S N : Subgroup (KacMatrixGroup K n)}
    (hU : MatrixZariskiClosed U)
    (hUi : @IsIrreducible U (matrixZariski U) Set.univ) (hS : IsMatrixMaximalTorus U S)
    (hc : ∀ s ∈ S, ∀ g ∈ U, Commute s g)
    (hN : ∀ g, g ∈ N ↔ g ∈ U ∧ IsNilpotent (g.val - 1)) (hfin : Finite N) : U ≤ S := by
  classical
  have hmem := ss_mem_of_central hU hUi hS hc
  let : TopologicalSpace U := matrixZariski U
  let : SeparatelyContinuousMul U := matrixZariski_separatelyContinuousMul U
  let : TopologicalSpace (⊤ : Subgroup (KacMatrixGroup K n)) := matrixZariski ⊤
  have hNU (v : N) : v.1 ∈ U := ((hN v.1).mp v.2).1
  have hScl : IsClosed (S.subgroupOf U : Set U) := by
    have h1 : IsClosed (S.subgroupOf ⊤ : Set (⊤ : Subgroup (KacMatrixGroup K n))) := hS.2.1.closed
    have h2 := (matrixZariski_isInducing_inclusion (show U ≤ ⊤ from le_top)).continuous
    exact h1.preimage h2
  let Z (v : N) : Set U := (fun g : U => g * ⟨v.1, hNU v⟩⁻¹) ⁻¹' (S.subgroupOf U : Set U)
  have hZ (v) : IsClosed (Z v) := hScl.preimage (continuous_mul_const _)
  let : Fintype N := Fintype.ofFinite N
  obtain ⟨z, hz, hsub⟩ := (isIrreducible_iff_sUnion_isClosed.mp hUi) (Finset.univ.image Z)
    (by intro z hz; obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz; exact hZ v)
    (by
      intro g _
      obtain ⟨s, hs, u, hu, hss, hun, hsu, he, -⟩ := jordan_in hU g.2
      refine Set.mem_sUnion.mpr ⟨Z ⟨u, (hN u).mpr ⟨hu, hun⟩⟩, by simp, ?_⟩
      change g.1 * u⁻¹ ∈ S
      rw [← he, mul_inv_cancel_right]
      exact hmem s hs hss)
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hz
  have h1 : (1 : KacMatrixGroup K n) * v.1⁻¹ ∈ S := hsub (Set.mem_univ (1 : U))
  intro g hg
  have h2 : g * v.1⁻¹ ∈ S := hsub (Set.mem_univ (⟨g, hg⟩ : U))
  rw [one_mul] at h1
  have := S.mul_mem h2 (S.inv_mem h1)
  rwa [inv_inv, inv_mul_cancel_right] at this
end Structure
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial OMA.P_mo_263319_R1_H2_R1_H2.KacAbs

section Cones
variable {K : Type} [Field K] {m : ℕ}

theorem single_eq_ite (j : Fin m) : (Pi.single j 1 : Fin m → K) = fun k => if j = k then 1 else 0 := by
  funext k
  simp [Pi.single_apply, eq_comm]

theorem eval_comp_end (L : Module.End K (Fin m → K)) (p : MvPolynomial (Fin m) K) :
    ∃ q : MvPolynomial (Fin m) K, ∀ v, eval v q = eval (L v) p := by
  refine ⟨bind₁ (fun i => ∑ j, C (L (Pi.single j 1) i) * X j) p, fun v => ?_⟩
  change aeval v (bind₁ _ p) = aeval (L v) p
  rw [aeval_bind₁]
  congr 1
  apply congrArg
  funext i
  simp only [map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ L v]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [single_eq_ite]

/-- Closed sets given by polynomials. -/
def Alg (X : Set (Fin m → K)) : Prop := ∀ x, (∀ p ∈ vanishingIdeal K X, eval x p = 0) → x ∈ X

theorem Alg.inter {X : Set (Fin m → K)} (hX : Alg X) (Q : Set (MvPolynomial (Fin m) K)) :
    Alg {x ∈ X | ∀ q ∈ Q, eval x q = 0} := by
  intro x hx
  refine ⟨hX x fun p hp => hx p fun y hy => hp y hy.1, fun q hq => hx q fun y hy => hy.2 q hq⟩

theorem alg_closure (T : Set (Fin m → K)) : Alg {x | ∀ p ∈ vanishingIdeal K T, eval x p = 0} := by
  intro x hx p hp
  exact hx p fun y hy => hy p hp

theorem closure_stable (T : Set (Fin m → K)) (L : Module.End K (Fin m → K)) (hL : ∀ t ∈ T, L t ∈ T)
    (x : Fin m → K) (hx : ∀ p ∈ vanishingIdeal K T, eval x p = 0) :
    ∀ p ∈ vanishingIdeal K T, eval (L x) p = 0 := by
  intro p hp
  obtain ⟨q, hq⟩ := eval_comp_end L p
  rw [← hq]
  exact hx q fun y hy => (hq y).trans (hp _ (hL y hy))

variable {G : Type} [Group G]

structure IsCone (ρ : G →* Module.End K (Fin m → K)) (X : Set (Fin m → K)) : Prop where
  alg : Alg X
  smul : ∀ (c : K), ∀ x ∈ X, c • x ∈ X
  act : ∀ g, ∀ x ∈ X, ρ g x ∈ X
  ne : ∃ x ∈ X, x ≠ 0

theorem exists_minimal_cone (ρ : G →* Module.End K (Fin m → K)) (h : ∃ x : Fin m → K, x ≠ 0) :
    ∃ X, IsCone ρ X ∧ ∀ Y, IsCone ρ Y → Y ⊆ X → Y = X := by
  let F : Set (Ideal (MvPolynomial (Fin m) K)) := {I | ∃ X, IsCone ρ X ∧ vanishingIdeal K X = I}
  have hF : F.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨_, Set.univ, ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, x, trivial, hx⟩, rfl⟩
  obtain ⟨I, ⟨X, hX, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherianRing (MvPolynomial (Fin m) K)) F hF
  refine ⟨X, hX, fun Y hY hYX => ?_⟩
  have hle : vanishingIdeal K X ≤ vanishingIdeal K Y := fun p hp y hy => hp y (hYX hy)
  have he : vanishingIdeal K X = vanishingIdeal K Y := by
    by_contra hne
    exact hmax _ ⟨Y, hY, rfl⟩ (lt_of_le_of_ne hle hne)
  refine Set.Subset.antisymm hYX fun x hx => hY.alg x fun p hp => ?_
  rw [← he] at hp
  exact hp x hx

theorem vanishing_homog [Infinite K] {X : Set (Fin m → K)} (hX : ∀ (c : K), ∀ x ∈ X, c • x ∈ X)
    (p : MvPolynomial (Fin m) K) (hp : p ∈ vanishingIdeal K X) (k : ℕ) :
    homogeneousComponent k p ∈ vanishingIdeal K X := by
  intro x hx
  change eval x _ = 0
  let P : Polynomial K := ∑ j ∈ Finset.range (p.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j p)) * Polynomial.X ^ j
  have hP : P = 0 := by
    apply Polynomial.funext
    intro c
    have h1 : eval (c • x) p = 0 := hp _ (hX c x hx)
    rw [← sum_homogeneousComponent p, map_sum] at h1
    rw [Polynomial.eval_zero, Polynomial.eval_finset_sum, ← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : eval (c • x) (homogeneousComponent j p) = c ^ j * eval x (homogeneousComponent j p) := by
      rw [eval_eq, eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdeg : a.degree = j := by
        have := (homogeneousComponent_isHomogeneous j p) (mem_support_iff.mp ha)
        rw [Finsupp.degree_eq_weight_one]; exact this
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finset.prod_pow_eq_pow_sum, show ∑ i ∈ a.support, a i = j from hdeg]
      ring
    rw [h3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  by_cases hk : k < p.totalDegree + 1
  · have h := congrArg (fun P => Polynomial.coeff P k) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one,
      mul_zero, Polynomial.coeff_zero] at h
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hk)] at h
    exact h
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
end Cones

section Main
variable {K : Type} [Field K] {n : ℕ}

/-- Rational representations: matrix coefficients are polynomial. -/
def Reg {G : Subgroup (KacMatrixGroup K n)} {V : Type} [AddCommGroup V] [Module K V]
    (ρ : G →* Module.End K V) : Prop :=
  ∀ (φ : Module.Dual K V) (v : V), ∃ p : MvPolynomial (MatrixPairIndices n) K,
    ∀ g : G, φ (ρ g v) = eval (matrixPairEntries g.1) p

theorem torus_characters [IsAlgClosed K] {S : Subgroup (KacMatrixGroup K n)} (hS : IsMatrixTorus S) :
    ∃ H : Subgroup (S →* Kˣ), (∀ χ ∈ H, ∀ k : ℕ, 0 < k → χ ^ k = 1 → χ = 1) ∧
      ∀ p : MvPolynomial (MatrixPairIndices n) K, (fun s : S => eval (matrixPairEntries s.1) p) ∈
        Submodule.span K ((fun (χ : S →* Kˣ) (s : S) => ((χ s : Kˣ) : K)) '' (H : Set (S →* Kˣ))) := by
  classical
  let Rg (χ : S →* Kˣ) : Prop := ∃ p : MvPolynomial (MatrixPairIndices n) K,
    ∀ s : S, ((χ s : Kˣ) : K) = eval (matrixPairEntries s.1) p
  let H : Subgroup (S →* Kˣ) :=
    { carrier := {χ | Rg χ ∧ Rg χ⁻¹}
      one_mem' := ⟨⟨1, fun s => by simp⟩, ⟨1, fun s => by simp⟩⟩
      mul_mem' := by
        rintro a b ⟨⟨p, hp⟩, ⟨p', hp'⟩⟩ ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩
        refine ⟨⟨p * q, fun s => ?_⟩, ⟨p' * q', fun s => ?_⟩⟩
        · rw [map_mul, ← hp, ← hq]; rfl
        · rw [map_mul, ← hp', ← hq']
          change (((a s * b s)⁻¹ : Kˣ) : K) = _
          rw [mul_inv]; rfl
      inv_mem' := by
        rintro a ⟨h, h'⟩
        obtain ⟨p, hp⟩ := h
        exact ⟨h', p, fun s => by
          change ((((a s)⁻¹)⁻¹ : Kˣ) : K) = _
          rw [inv_inv]; exact hp s⟩ }
  refine ⟨H, ?_, ?_⟩
  · rintro χ ⟨⟨p, hp⟩, -⟩ k hk h
    have hfin : (Set.range fun s : S => eval (matrixPairEntries s.1) p).Finite := by
      have h3 : (Polynomial.X ^ k - 1 : Polynomial K) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hk 1
      refine ((Polynomial.X ^ k - 1 : Polynomial K).roots.toFinset.finite_toSet).subset ?_
      rintro _ ⟨s, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h3]
      change Polynomial.eval (eval (matrixPairEntries s.1) p) _ = 0
      rw [← hp s]
      have h1 := congrArg Units.val (DFunLike.congr_fun h s)
      simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one] at h1
      simp [h1]
    ext s
    have := matrix_const_of_finite hS.irreducible p hfin s 1
    rw [← hp, ← hp, map_one] at this
    exact this
  · obtain ⟨P, hP⟩ := hS.diagonal
    have hrep (x : S) : ∃ d, matrixDiagonalEmbedding P d = x.1 := hP x.2
    choose d hd using hrep
    let χ (k : Fin n) : S →* Kˣ :=
      { toFun := fun s => d s k
        map_one' := by
          have : d 1 = 1 := emb_inj (P := P) (by rw [hd, map_one]; rfl)
          rw [this]; rfl
        map_mul' := fun a b => by
          have : d (a * b) = d a * d b := emb_inj (P := P) (by rw [hd, map_mul, hd, hd]; rfl)
          rw [this]; rfl }
    have hco (s : S) : P.inv * s.1.val * P.val = Matrix.diagonal fun i => (d s i).val := by
      rw [← hd s, matrixDiagonalEmbedding_val]
      simp only [mul_assoc, P.inv_val, mul_one]
      rw [← mul_assoc, P.inv_val, one_mul]
    have hcoi (s : S) : s.1.inv = (s⁻¹).1.val := rfl
    have hχH (k) : χ k ∈ H := by
      refine ⟨⟨matrixConjEntryPolynomial P⁻¹ false k k, fun s => ?_⟩,
        ⟨matrixConjEntryPolynomial P⁻¹ true k k, fun s => ?_⟩⟩
      · rw [eval_matrixConjEntryPolynomial]
        change _ = (P.inv * s.1.val * P.val) k k
        rw [hco, Matrix.diagonal_apply_eq]; rfl
      · rw [eval_matrixConjEntryPolynomial]
        change _ = (P.inv * s.1.inv * P.val) k k
        rw [hcoi, hco, Matrix.diagonal_apply_eq]
        change (((χ k s)⁻¹ : Kˣ) : K) = ((χ k s⁻¹ : Kˣ) : K)
        rw [map_inv]
    let coe : (S →* Kˣ) →* (S → K) :=
      { toFun := fun χ s => ((χ s : Kˣ) : K)
        map_one' := by funext s; simp
        map_mul' := fun a b => by funext s; simp }
    let M : Submonoid (S → K) := H.toSubmonoid.map coe
    have hM : (Algebra.adjoin K (M : Set (S → K))).toSubmodule = Submodule.span K (coe '' (H : Set (S →* Kˣ))) := by
      rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]; rfl
    intro p
    change _ ∈ Submodule.span K (coe '' (H : Set (S →* Kˣ)))
    rw [← hM]
    change _ ∈ Algebra.adjoin K (M : Set (S → K))
    have hent (i : MatrixPairIndices n) : (fun s : S => matrixPairEntries s.1 i) ∈ Algebra.adjoin K (M : Set (S → K)) := by
      have hmem (ψ : S →* Kˣ) (hψ : ψ ∈ H) : coe ψ ∈ Algebra.adjoin K (M : Set (S → K)) :=
        Algebra.subset_adjoin ⟨ψ, hψ, rfl⟩
      have hval (s : S) (i j) : s.1.val i j = ∑ k, (P.val i k * P.inv k j) * (d s k).val := by
        rw [← hd s, matrixDiagonalEmbedding_val, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_diagonal]; ring
      obtain ⟨b, i, j⟩ := i
      cases b
      · have : (fun s : S => matrixPairEntries s.1 (false, i, j)) = ∑ k, (P.val i k * P.inv k j) • coe (χ k) := by
          funext s
          rw [Finset.sum_apply]
          exact hval s i j
        rw [this]
        exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem _ (hχH k)) _
      · have : (fun s : S => matrixPairEntries s.1 (true, i, j)) = ∑ k, (P.val i k * P.inv k j) • coe (χ k)⁻¹ := by
          funext s
          rw [Finset.sum_apply]
          refine (hval s⁻¹ i j).trans (Finset.sum_congr rfl fun k _ => ?_)
          congr 1
          change ((χ k s⁻¹ : Kˣ) : K) = _
          rw [map_inv]; rfl
        rw [this]
        exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem _ (H.inv_mem (hχH k))) _
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : (fun s : S => eval (matrixPairEntries s.1) (C a)) = algebraMap K (S → K) a := by
        funext s; rw [eval_C]; rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      have : (fun s : S => eval (matrixPairEntries s.1) (p + q)) =
        (fun s : S => eval (matrixPairEntries s.1) p) + (fun s : S => eval (matrixPairEntries s.1) q) := by
        funext s; rw [map_add]; rfl
      rw [this]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      have : (fun s : S => eval (matrixPairEntries s.1) (p * X i)) =
        (fun s : S => eval (matrixPairEntries s.1) p) * (fun s : S => matrixPairEntries s.1 i) := by
        funext s; rw [map_mul, eval_X]; rfl
      rw [this]; exact Subalgebra.mul_mem _ hp (hent i)

variable [IsAlgClosed K] {G : Subgroup (KacMatrixGroup K n)} {m : ℕ}

set_option maxHeartbeats 1600000 in
/-- In a minimal closed cone all nonzero points form one orbit up to scalars. -/
theorem cone_transitive (hG : MatrixZariskiClosed G) (hGi : @IsIrreducible G (matrixZariski G) Set.univ)
    (ρ : G →* Module.End K (Fin m → K)) (hρ : Reg ρ) {X : Set (Fin m → K)} (hX : IsCone ρ X)
    (hmin : ∀ Y, IsCone ρ Y → Y ⊆ X → Y = X) {x y : Fin m → K} (hx : x ∈ X) (hy : y ∈ X)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) : ∃ (c : K) (g : G), c ≠ 0 ∧ y = c • ρ g x := by
  classical
  have hinv (g : G) (v) : ρ g⁻¹ (ρ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  have hp (i : Fin m) := hρ (LinearMap.proj i) x
  choose p hp using hp
  let B := matrixPairLocus G
  let A : Set (Unit → K) := Set.univ
  have hA0 : vanishingIdeal K A = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    exact MvPolynomial.funext fun z => (hq z trivial).trans (map_zero _).symm
  let : (vanishingIdeal K A).IsPrime := hA0 ▸ Ideal.isPrime_bot
  let : (vanishingIdeal K B).IsPrime := (matrixZariski_irreducible_univ_iff G).mp hGi
  let Sx := affineProduct A B
  have hSx := affineProduct_isAlgebraic (S := A) (T := B) ⟨⊥, by ext z; simp [A, mem_zeroLocus_iff]⟩
    ((matrixZariskiClosed_iff_matrixPairLocus_isAlgebraic G).mp hG)
  let P (i : Fin m) : MvPolynomial (Unit ⊕ MatrixPairIndices n) K := MvPolynomial.X (Sum.inl ()) * rename Sum.inr (p i)
  let F (z : (Unit ⊕ MatrixPairIndices n) → K) (i : Fin m) := eval z (P i)
  have hF (c : K) (g : G) : F (Sum.elim (fun _ => c) (matrixPairEntries g.1)) = c • ρ g x := by
    funext i
    simp only [F, P, map_mul, eval_X, Sum.elim_inl, eval_rename, Sum.elim_comp_inr, Pi.smul_apply, smul_eq_mul]
    rw [← hp i g]; rfl
  have hsurj (z) (hz : z ∈ Sx) : ∃ g : G, z = Sum.elim (fun _ => z (Sum.inl ())) (matrixPairEntries g.1) := by
    obtain ⟨g, hg⟩ := hz.2
    refine ⟨g, ?_⟩
    rw [← affineProduct_eq_sumElim z]
    congr 1
    exact hg.symm
  have hq : (MvPolynomial.X (Sum.inl ()) : MvPolynomial (Unit ⊕ MatrixPairIndices n) K) ∉ vanishingIdeal K Sx := by
    intro h
    have := h _ (sumElim_mem_affineProduct (S := A) (T := B) (x := fun _ => 1) trivial ⟨1, rfl⟩)
    simp at this
  obtain ⟨r, hr, hlift⟩ := polynomial_image_principalOpen_contains_principalOpen Sx hSx
    (vanishingIdeal_affineProduct_isPrime A B) P _ hq
  change r ∉ vanishingIdeal K (F '' Sx) at hr
  change ∀ y ∈ zeroLocus K (vanishingIdeal K (F '' Sx)), eval y r ≠ 0 → ∃ z ∈ Sx, eval z (MvPolynomial.X (Sum.inl ())) ≠ 0 ∧ F z = y at hlift
  have hT (t) : t ∈ F '' Sx ↔ ∃ (c : K) (g : G), t = c • ρ g x := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨g, hg⟩ := hsurj z hz
      exact ⟨z (Sum.inl ()), g, by rw [hg, hF]; rfl⟩
    · rintro ⟨c, g, rfl⟩
      exact ⟨_, sumElim_mem_affineProduct (S := A) (T := B) (x := fun _ => c) trivial ⟨g, rfl⟩, hF c g⟩
  obtain ⟨T, hTe⟩ : ∃ T : Set (Fin m → K), T = F '' Sx := ⟨_, rfl⟩
  rw [← hTe] at hr hlift
  simp only [← hTe] at hT
  have hTX : T ⊆ X := by
    intro t ht
    obtain ⟨c, g, rfl⟩ := (hT t).mp ht
    exact hX.smul c _ (hX.act g x hx)
  have hxT : x ∈ T := (hT x).mpr ⟨1, 1, by simp⟩
  let Y : Set (Fin m → K) := {x | ∀ p ∈ vanishingIdeal K T, eval x p = 0}
  have hYX : Y ⊆ X := fun y hy => hX.alg y fun p hp => hy p fun t ht => hp t (hTX ht)
  have hY : IsCone ρ Y := by
    refine ⟨alg_closure T, fun c y hy => ?_, fun g y hy => ?_, x, fun p hp => hp x hxT, hx0⟩
    · intro p hp
      have h := closure_stable T (c • LinearMap.id) (fun t ht => ?_) y hy p hp
      · rwa [LinearMap.smul_apply, LinearMap.id_apply] at h
      obtain ⟨c', g, rfl⟩ := (hT t).mp ht
      exact (hT _).mpr ⟨c * c', g, by rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]⟩
    · intro p hp
      refine closure_stable T (ρ g) (fun t ht => ?_) y hy p hp
      obtain ⟨c', g', rfl⟩ := (hT t).mp ht
      exact (hT _).mpr ⟨c', g * g', by rw [map_smul, map_mul]; rfl⟩
  have hYe := hmin Y hY hYX
  have hlift' (y) (hy : y ∈ X) (h : eval y r ≠ 0) : ∃ (c : K) (g : G), c ≠ 0 ∧ y = c • ρ g x := by
    rw [← hYe] at hy
    obtain ⟨z, hz, hz0, rfl⟩ := hlift y hy h
    obtain ⟨g, hg⟩ := hsurj z hz
    refine ⟨z (Sum.inl ()), g, by simpa using hz0, ?_⟩
    conv_lhs => rw [hg]
    exact hF _ g
  have hr0 : eval (0 : Fin m → K) r = 0 := by
    by_contra h
    obtain ⟨c, g, hc, h0⟩ := hlift' 0 (by simpa using hX.smul 0 x hx) h
    have h1 : ρ g x = 0 := (smul_eq_zero.mp h0.symm).resolve_left hc
    apply hx0
    rw [← hinv g x, h1, map_zero]
  obtain ⟨t, htT, ht⟩ : ∃ t ∈ T, eval t r ≠ 0 := exists_eval_ne_zero_of_not_mem_vanishingIdeal hr
  by_cases hall : ∀ (c : K) (g : G), eval (c • ρ g y) r = 0
  · exfalso
    have hq (c : K) (g : G) := eval_comp_end (c • ρ g) r
    choose q hq using hq
    let Z : Set (Fin m → K) := {x ∈ X | ∀ p ∈ Set.range (fun cg : K × G => q cg.1 cg.2), eval x p = 0}
    have hZmem (z) : z ∈ Z ↔ z ∈ X ∧ ∀ (c : K) (g : G), eval (c • ρ g z) r = 0 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun c g => by have := h2 _ ⟨(c, g), rfl⟩; rwa [hq] at this⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro _ ⟨cg, rfl⟩
        rw [hq]; exact h2 _ _
    have hZ : IsCone ρ Z := by
      refine ⟨hX.alg.inter _, fun c z hz => ?_, fun g z hz => ?_, y, (hZmem y).mpr ⟨hy, hall⟩, hy0⟩
      · obtain ⟨h1, h2⟩ := (hZmem z).mp hz
        refine (hZmem _).mpr ⟨hX.smul c z h1, fun c' g => ?_⟩
        rw [map_smul, smul_smul]; exact h2 _ _
      · obtain ⟨h1, h2⟩ := (hZmem z).mp hz
        refine (hZmem _).mpr ⟨hX.act g z h1, fun c' g' => ?_⟩
        rw [← Module.End.mul_apply, ← map_mul]; exact h2 _ _
    have hZe := hmin Z hZ fun z hz => hz.1
    have : t ∈ Z := hZe ▸ hTX htT
    have := ((hZmem t).mp this).2 1 1
    rw [map_one, one_smul] at this
    exact ht this
  · push Not at hall
    obtain ⟨c, g, hcg⟩ := hall
    obtain ⟨c', g', hc', he⟩ := hlift' _ (hX.smul c _ (hX.act g y hy)) hcg
    have hc : c ≠ 0 := by rintro rfl; rw [zero_smul] at hcg; exact hcg hr0
    refine ⟨c⁻¹ * c', g⁻¹ * g', mul_ne_zero (inv_ne_zero hc) hc', ?_⟩
    rw [map_mul, Module.End.mul_apply, mul_smul, ← map_smul, ← he, map_smul, hinv, smul_smul, inv_mul_cancel₀ hc, one_smul]

set_option maxHeartbeats 3200000 in
/-- A connected group commuting with a maximal torus, stable under its normalizer and acting by
unipotent maps, acts trivially on irreducible rational representations. -/
theorem irreducible_trivial (hG : MatrixZariskiClosed G) (hGi : @IsIrreducible G (matrixZariski G) Set.univ)
    {S D : Subgroup (KacMatrixGroup K n)} (hS : IsMatrixMaximalTorus G S) (hDG : D ≤ G)
    (hDi : @IsIrreducible D (matrixZariski D) Set.univ)
    (hDS : ∀ d ∈ D, ∀ s ∈ S, Commute d s)
    (hDn : ∀ w ∈ G, S.map (MulAut.conj w).toMonoidHom = S → ∀ d ∈ D, MulAut.conj w d ∈ D)
    (ρ : G →* Module.End K (Fin m → K)) (hρ : Reg ρ)
    (hirr : ∀ W : Submodule K (Fin m → K), (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hun : ∀ d (hd : d ∈ D), IsNilpotent (ρ ⟨d, hDG hd⟩ - 1)) :
    ∀ d (hd : d ∈ D), ρ ⟨d, hDG hd⟩ = 1 := by
  classical
  by_cases hV : ∃ x : Fin m → K, x ≠ 0
  swap
  · push Not at hV
    intro d hd
    apply LinearMap.ext; intro v
    rw [hV v, map_zero, map_zero]
  obtain ⟨v₀, hv₀⟩ := hV
  have hSG := hS.1
  let ιS : S →* G := Subgroup.inclusion hSG
  obtain ⟨H, hHtf, hHspan⟩ := torus_characters hS.2.1
  obtain ⟨Φ, A, hΦH, hA, hAρ, hA1, hAA, hAcomm⟩ := weight_decomposition (ρ.comp ιS) H (fun φ v => by
    obtain ⟨p, hp⟩ := hρ φ v
    have : (fun s => φ ((ρ.comp ιS) s v)) = fun s : S => eval (matrixPairEntries s.1) p := by
      funext s; exact hp (ιS s)
    rw [this]; exact hHspan p)
  obtain ⟨X, hX, hmin⟩ := exists_minimal_cone ρ ⟨v₀, hv₀⟩
  have hinv (g : G) (v) : ρ g⁻¹ (ρ g v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  -- vertex components
  have hvertex {Z : Set (Fin m → K)} (hZ : Alg Z) (hZs : ∀ (c : K), ∀ z ∈ Z, c • z ∈ Z)
      (hZS : ∀ s : S, ∀ z ∈ Z, ρ (ιS s) z ∈ Z) (Φ₀ : Finset (S →* Kˣ)) (hsub : Φ₀ ⊆ Φ) (x) (hx : x ∈ Z)
      (h0 : ∀ ψ ∈ Φ, ψ ∉ Φ₀ → A ψ x = 0) (χ) (hχ : χ ∈ Φ₀)
      (hv : ∀ a : (S →* Kˣ) →₀ ℕ, a.support ⊆ Φ₀ →
        (a.prod fun ψ k => ψ ^ k) = χ ^ (a.sum fun _ k => k) → ∀ ψ ∈ a.support, ψ = χ) : A χ x ∈ Z := by
    refine hZ _ fun p hp => ?_
    have h1 (s : S) : ∑ ψ ∈ Φ₀, ((ψ s : Kˣ) : K) • A ψ x = ρ (ιS s) x := by
      have h2 := LinearMap.congr_fun (hA s) x
      rw [LinearMap.sum_apply] at h2
      refine Eq.trans ?_ h2.symm
      exact Finset.sum_subset hsub fun ψ hψ hn => by rw [h0 ψ hψ hn, smul_zero]
    have := vertex_component Φ₀ (fun ψ => A ψ x) χ hχ hv p (fun c s => by
      rw [h1 s]
      exact hp _ (hZs c.val _ (hZS s x hx))) 1
    rwa [one_smul] at this
  have hweight (χ) (hχ : χ ∈ Φ) (x) (s : S) : ρ (ιS s) (A χ x) = ((χ s : Kˣ) : K) • A χ x :=
    LinearMap.congr_fun (hAρ χ hχ s) x
  have hcommDS (d) (hd : d ∈ D) (s : S) : Commute (ρ ⟨d, hDG hd⟩) (ρ (ιS s)) := by
    change _ * _ = _ * _
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hDS d hd s.1 s.2).eq
  -- a vertex weight of the whole space
  let Φ₁ := Φ.filter fun ψ => A ψ ≠ 0
  have hΦ₁ : Φ₁.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have h1 : (1 : Module.End K (Fin m → K)) = 0 := by
      rw [← hA1]; exact Finset.sum_eq_zero fun ψ hψ => not_not.mp (h hψ)
    exact hv₀ (by simpa using LinearMap.congr_fun h1 v₀)
  obtain ⟨χ₁, hχ₁, hv₁⟩ := exists_vertex H hHtf Φ₁ (fun ψ hψ => hΦH ψ (Finset.mem_filter.mp hψ).1) hΦ₁
  obtain ⟨hχ₁Φ, hAχ₁⟩ := Finset.mem_filter.mp hχ₁
  -- fixed functional
  obtain ⟨f₀, hf₀, hf₀A, hf₀D⟩ : ∃ f₀ : Module.Dual K (Fin m → K), f₀ ≠ 0 ∧ f₀ ∘ₗ A χ₁ = f₀ ∧
      ∀ d (hd : d ∈ D), f₀ ∘ₗ ρ ⟨d, hDG hd⟩ = f₀ := by
    let W : Submodule K (Module.Dual K (Fin m → K)) :=
      { carrier := {f | f ∘ₗ A χ₁ = f}
        add_mem' := fun {a b} ha hb => by
          change (a + b) ∘ₗ A χ₁ = a + b
          rw [LinearMap.add_comp, show a ∘ₗ A χ₁ = a from ha, show b ∘ₗ A χ₁ = b from hb]
        zero_mem' := LinearMap.zero_comp _
        smul_mem' := fun c a ha => by
          change (c • a) ∘ₗ A χ₁ = c • a
          rw [LinearMap.smul_comp, show a ∘ₗ A χ₁ = a from ha] }
    have hWne : Nontrivial W := by
      obtain ⟨v, hv⟩ : ∃ v, A χ₁ v ≠ 0 := by
        by_contra h; push Not at h; exact hAχ₁ (LinearMap.ext h)
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K (Fin m → K), φ (A χ₁ v) ≠ 0 := by
        by_contra h; push Not at h
        exact hv ((Module.forall_dual_apply_eq_zero_iff K _).mp h)
      refine ⟨⟨⟨φ ∘ₗ A χ₁, ?_⟩, 0, fun h => hφ ?_⟩⟩
      · change (φ ∘ₗ A χ₁) ∘ₗ A χ₁ = φ ∘ₗ A χ₁
        rw [LinearMap.comp_assoc]
        congr 1
        exact hAA χ₁ hχ₁Φ
      · exact LinearMap.congr_fun (congrArg Subtype.val h) v
    let Td (d : D) : Module.End K W :=
      { toFun := fun f => ⟨f.1 ∘ₗ ρ ⟨d.1, hDG d.2⟩, by
          change (f.1 ∘ₗ ρ ⟨d.1, hDG d.2⟩) ∘ₗ A χ₁ = f.1 ∘ₗ ρ ⟨d.1, hDG d.2⟩
          have h1 : ρ ⟨d.1, hDG d.2⟩ ∘ₗ A χ₁ = A χ₁ ∘ₗ ρ ⟨d.1, hDG d.2⟩ :=
            (hAcomm _ (fun s => hcommDS d.1 d.2 s) χ₁ hχ₁Φ).eq
          rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, show f.1 ∘ₗ A χ₁ = f.1 from f.2]⟩
        map_add' := fun a b => Subtype.ext (LinearMap.add_comp _ _ _)
        map_smul' := fun c a => Subtype.ext (LinearMap.smul_comp _ _ _) }
    have hTd (d : D) (f : W) : (Td d f).1 = f.1 ∘ₗ ρ ⟨d.1, hDG d.2⟩ := rfl
    obtain ⟨f, hf0, hf⟩ := kolchin_fixed_vector (k := K) (V := W) (Set.range Td) ⟨1, by
        apply LinearMap.ext; intro f
        apply Subtype.ext
        rw [hTd, show (⟨(1 : D).1, hDG (1 : D).2⟩ : G) = 1 from rfl, map_one]; rfl⟩
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        refine ⟨b * a, ?_⟩
        apply LinearMap.ext; intro f
        apply Subtype.ext
        rw [hTd, Module.End.mul_apply, hTd, hTd, show (⟨(b * a).1, hDG (b * a).2⟩ : G) =
          ⟨b.1, hDG b.2⟩ * ⟨a.1, hDG a.2⟩ from rfl, map_mul]; rfl)
      (by
        rintro _ ⟨d, rfl⟩
        obtain ⟨k, hk⟩ := hun d.1 d.2
        suffices H : ∀ Nd : Module.End K W, (∀ f : W, (Nd f).1 = f.1 ∘ₗ (ρ ⟨d.1, hDG d.2⟩ - 1)) → IsNilpotent Nd from
          H _ (fun f => by
            change (Td d f - f).1 = _
            rw [Submodule.coe_sub, hTd, LinearMap.comp_sub]; rfl)
        intro Nd hNd
        refine ⟨k, ?_⟩
        have h1 (j : ℕ) (f : W) : ((Nd ^ j) f).1 = f.1 ∘ₗ ((ρ ⟨d.1, hDG d.2⟩ - 1) ^ j) := by
          induction j generalizing f with
          | zero => rfl
          | succ j ih =>
            rw [pow_succ, Module.End.mul_apply, ih, pow_succ', hNd]; rfl
        apply LinearMap.ext; intro f
        apply Subtype.ext
        rw [h1, hk, LinearMap.comp_zero]; rfl)
    refine ⟨f.1, fun h => hf0 (Subtype.ext h), f.2, fun d hd => ?_⟩
    exact congrArg Subtype.val (hf _ ⟨⟨d, hd⟩, rfl⟩)
  -- the cone spans
  have hspan : Submodule.span K X = ⊤ := by
    refine (hirr _ fun g w hw => ?_).resolve_left ?_
    · refine Submodule.span_induction (p := fun w _ => ρ g w ∈ Submodule.span K X) ?_ ?_ ?_ ?_ hw
      · exact fun w hw => Submodule.subset_span (hX.act g w hw)
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
    · intro h
      obtain ⟨x, hx, hx0⟩ := hX.ne
      exact hx0 ((Submodule.mem_bot K).mp (h ▸ Submodule.subset_span hx))
  obtain ⟨x', hx', hfx'⟩ : ∃ x ∈ X, f₀ x ≠ 0 := by
    by_contra h; push Not at h
    apply hf₀
    apply LinearMap.ext_on hspan
    intro x hx; rw [h x hx]; rfl
  let x₁ := A χ₁ x'
  have hx₁ : x₁ ∈ X := hvertex hX.alg hX.smul (fun s => hX.act (ιS s)) Φ₁ (Finset.filter_subset _ _) x' hx'
    (fun ψ hψ hn => by
      have : A ψ = 0 := by
        by_contra h; exact hn (Finset.mem_filter.mpr ⟨hψ, h⟩)
      rw [this]; rfl) χ₁ hχ₁ hv₁
  have hfx₁ : f₀ x₁ ≠ 0 := by
    have : f₀ x₁ = f₀ x' := LinearMap.congr_fun hf₀A x'
    rwa [this]
  have hx₁0 : x₁ ≠ 0 := fun h => hfx₁ (by rw [h, map_zero])
  -- invariant forms
  let L (f : Module.Dual K (Fin m → K)) : Fin m → K := fun i => f (Pi.single i 1)
  have hL (f : Module.Dual K (Fin m → K)) (v) : ∑ i, L f i * v i = f v := by
    conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ f v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    simp only [L, single_eq_ite]
  let Inv : Set (Module.Dual K (Fin m → K)) := {f | ∀ d (hd : d ∈ D), f ∘ₗ ρ ⟨d, hDG hd⟩ = f}
  have hbpf : ∀ x ∈ X, (∀ f ∈ Inv, f x = 0) → x = 0 := by
    intro x hx hfx
    by_contra hx0
    let Z : Set (Fin m → K) := {x ∈ X | ∀ q ∈ (fun f => linForm (L f)) '' Inv, eval x q = 0}
    have hZmem (z) : z ∈ Z ↔ z ∈ X ∧ ∀ f ∈ Inv, f z = 0 := by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun f hf => by have := h2 _ ⟨f, hf, rfl⟩; rwa [eval_linForm, hL] at this⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        change eval z (linForm (L f)) = 0
        rw [eval_linForm, hL]; exact h2 f hf
    let Φ₀ := Φ.filter fun ψ => A ψ x ≠ 0
    have hΦ₀ : Φ₀.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      apply hx0
      have h1 := LinearMap.congr_fun hA1 x
      rw [LinearMap.sum_apply, Finset.sum_eq_zero fun ψ hψ => not_not.mp (h hψ)] at h1
      exact h1.symm
    obtain ⟨χ, hχ, hv⟩ := exists_vertex H hHtf Φ₀ (fun ψ hψ => hΦH ψ (Finset.mem_filter.mp hψ).1) hΦ₀
    obtain ⟨hχΦ, hAx⟩ := Finset.mem_filter.mp hχ
    let z := A χ x
    have hz : z ∈ Z := by
      refine hvertex (hX.alg.inter _) (fun c z hz => ?_) (fun s z hz => ?_) Φ₀ (Finset.filter_subset _ _) x
        ((hZmem x).mpr ⟨hx, hfx⟩) (fun ψ hψ hn => ?_) χ hχ hv
      · obtain ⟨h1, h2⟩ := (hZmem z).mp hz
        exact (hZmem _).mpr ⟨hX.smul c z h1, fun f hf => by rw [map_smul, h2 f hf, smul_zero]⟩
      · obtain ⟨h1, h2⟩ := (hZmem z).mp hz
        refine (hZmem _).mpr ⟨hX.act _ z h1, fun f hf => ?_⟩
        refine h2 (f ∘ₗ ρ (ιS s)) fun d hd => ?_
        have h3 : ρ (ιS s) ∘ₗ ρ ⟨d, hDG hd⟩ = ρ ⟨d, hDG hd⟩ ∘ₗ ρ (ιS s) := (hcommDS d hd s).symm.eq
        rw [LinearMap.comp_assoc, h3, ← LinearMap.comp_assoc, hf d hd]
      · by_contra h; exact hn (Finset.mem_filter.mpr ⟨hψ, h⟩)
    obtain ⟨hzX, hzI⟩ := (hZmem z).mp hz
    obtain ⟨c, g, hc, hzg⟩ := cone_transitive hG hGi ρ hρ hX hmin hx₁ hzX hx₁0 hAx
    -- stabilizer of the line
    let Q : Subgroup (KacMatrixGroup K n) :=
      { carrier := {h | ∃ hh : h ∈ G, ∃ c : K, c ≠ 0 ∧ ρ ⟨h, hh⟩ x₁ = c • x₁}
        one_mem' := ⟨G.one_mem, 1, one_ne_zero, by
          rw [show (⟨1, G.one_mem⟩ : G) = 1 from rfl, map_one, one_smul]; rfl⟩
        mul_mem' := by
          rintro a b ⟨ha, ca, hca, h1⟩ ⟨hb, cb, hcb, h2⟩
          refine ⟨G.mul_mem ha hb, cb * ca, mul_ne_zero hcb hca, ?_⟩
          rw [show (⟨a * b, G.mul_mem ha hb⟩ : G) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul, Module.End.mul_apply,
            h2, map_smul, h1, smul_smul]
        inv_mem' := by
          rintro a ⟨ha, ca, hca, h1⟩
          refine ⟨G.inv_mem ha, ca⁻¹, inv_ne_zero hca, ?_⟩
          have h2 := hinv ⟨a, ha⟩ x₁
          rw [h1, map_smul] at h2
          rw [show (⟨a⁻¹, G.inv_mem ha⟩ : G) = (⟨a, ha⟩)⁻¹ from rfl, eq_inv_smul_iff₀ hca]
          exact h2 }
    have hQG : Q ≤ G := fun h hh => hh.1
    obtain ⟨j₀, hj₀⟩ : ∃ j, x₁ j ≠ 0 := by
      by_contra h; push Not at h; exact hx₁0 (funext h)
    have hpx (i : Fin m) := hρ (LinearMap.proj i) x₁
    choose px hpx using hpx
    have hQcl : MatrixZariskiClosed Q := by
      refine closed_of_polys hG hQG
        (Set.range fun i : Fin m => px i * C (x₁ j₀) - px j₀ * C (x₁ i)) ?_ ?_
      · intro h hh hq
        have h1 (i : Fin m) : ρ ⟨h, hh⟩ x₁ i * x₁ j₀ = ρ ⟨h, hh⟩ x₁ j₀ * x₁ i := by
          have := hq _ ⟨i, rfl⟩
          rw [map_sub, map_mul, map_mul, eval_C, eval_C, sub_eq_zero] at this
          have h2 := hpx i ⟨h, hh⟩
          have h3 := hpx j₀ ⟨h, hh⟩
          change ρ ⟨h, hh⟩ x₁ i = _ at h2
          change ρ ⟨h, hh⟩ x₁ j₀ = _ at h3
          rw [h2, h3]; exact this
        have h2 : ρ ⟨h, hh⟩ x₁ = (ρ ⟨h, hh⟩ x₁ j₀ / x₁ j₀) • x₁ := by
          funext i
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h1 i, mul_div_cancel_right₀ _ hj₀]
        refine ⟨hh, _, fun h0 => hx₁0 ?_, h2⟩
        rw [h0, zero_smul] at h2
        rw [← hinv ⟨h, hh⟩ x₁, h2, map_zero]
      · rintro h ⟨hh, c, -, h1⟩ _ ⟨i, rfl⟩
        rw [map_sub, map_mul, map_mul, eval_C, eval_C, sub_eq_zero]
        have h2 := hpx i ⟨h, hh⟩
        have h3 := hpx j₀ ⟨h, hh⟩
        change ρ ⟨h, hh⟩ x₁ i = _ at h2
        change ρ ⟨h, hh⟩ x₁ j₀ = _ at h3
        change eval (matrixPairEntries (⟨h, hh⟩ : G).1) (px i) * _ = eval (matrixPairEntries (⟨h, hh⟩ : G).1) (px j₀) * _
        rw [← h2, ← h3, h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hSQ : S ≤ Q := fun s hs => ⟨hSG hs, ((χ₁ ⟨s, hs⟩ : Kˣ) : K), Units.ne_zero _, hweight χ₁ hχ₁Φ x' ⟨s, hs⟩⟩
    have hzg' : ρ g⁻¹ z = c • x₁ := by rw [hzg, map_smul, hinv]
    let S' := S.map (MulAut.conj (g⁻¹).1).toMonoidHom
    have hS'max : IsMatrixMaximalTorus G S' := isMatrixMaximalTorus_map_conj_mem hS g⁻¹
    have hS'Q : S' ≤ Q := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨hS'max.1 ⟨s, hs, rfl⟩, ((χ ⟨s, hs⟩ : Kˣ) : K), Units.ne_zero _, ?_⟩
      have h1 : (⟨_, hS'max.1 ⟨s, hs, rfl⟩⟩ : G) = g⁻¹ * ιS ⟨s, hs⟩ * g := by
        apply Subtype.ext
        change (g⁻¹).1 * s * ((g⁻¹).1)⁻¹ = (g.1)⁻¹ * s * g.1
        simp
      rw [h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      have h2 : ρ g x₁ = c⁻¹ • z := by rw [hzg, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [h2, map_smul, hweight χ hχΦ x ⟨s, hs⟩, map_smul, map_smul, hzg', smul_smul, smul_smul]
      congr 1
      field_simp
    obtain ⟨hQ0, hQ0i⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hQcl
    have hle : matrixIdentityComponent Q ≤ G := (matrixIdentityComponent_le Q).trans hQG
    have hmaxQ {T : Subgroup (KacMatrixGroup K n)} (hT : IsMatrixMaximalTorus G T) (hTQ : T ≤ Q) :
        IsMatrixMaximalTorus (matrixIdentityComponent Q) T :=
      ⟨le_matrixIdentityComponent_of_irreducible hTQ hT.2.1.irreducible, hT.2.1,
        fun U hU hUt hTU => hT.2.2 U (hU.trans hle) hUt hTU⟩
    obtain ⟨h, hhQ, hh⟩ := maximal_tori_conj _ hQ0 hQ0i (hmaxQ hS'max hS'Q) (hmaxQ hS hSQ)
    obtain ⟨hhG, c', hc', hhx⟩ := matrixIdentityComponent_le Q hhQ
    let w : G := ⟨h, hhG⟩ * g⁻¹
    have hwS : S.map (MulAut.conj w.1).toMonoidHom = S := by
      rw [← hh]
      conv_rhs => rw [Subgroup.map_map]
      congr 1
      ext1 a
      change MulAut.conj (h * (g⁻¹).1) a = MulAut.conj h (MulAut.conj (g⁻¹).1 a)
      rw [map_mul]; rfl
    have hf' : f₀ ∘ₗ ρ w ∈ Inv := by
      intro d hd
      have h1 : ρ w ∘ₗ ρ ⟨d, hDG hd⟩ = ρ ⟨_, hDG (hDn w.1 w.2 hwS d hd)⟩ ∘ₗ ρ w := by
        change ρ w * ρ _ = ρ _ * ρ w
        rw [← map_mul, ← map_mul]
        congr 1
        apply Subtype.ext
        change w.1 * d = w.1 * d * w.1⁻¹ * w.1
        rw [inv_mul_cancel_right]
      rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, hf₀D _ (hDn w.1 w.2 hwS d hd)]
    have h1 := hzI _ hf'
    rw [LinearMap.comp_apply, map_mul, Module.End.mul_apply, hzg', map_smul, hhx, map_smul, map_smul] at h1
    exact (smul_ne_zero hc (smul_ne_zero hc' hfx₁)) h1
  -- the orbits of D on the cone are points
  have hfix : ∀ x ∈ X, ∀ d (hd : d ∈ D), ρ ⟨d, hDG hd⟩ x = x := by
    intro x hx d hd
    funext i
    have hfin := finite_orbit_coordinates (D := D) (vanishingIdeal K X) (fun p hp k => vanishing_homog hX.smul p hp k)
      (L '' Inv) (fun y hy hE => hbpf y (hX.alg y hy) fun f hf => by rw [← hL]; exact hE _ ⟨f, hf, rfl⟩)
      (fun d => ρ ⟨d.1, hDG d.2⟩ x) (fun d p hp => hp _ (hX.act _ x hx))
      (by
        rintro _ ⟨f, hf, rfl⟩
        refine ⟨f x, fun d => ?_⟩
        rw [hL]; exact LinearMap.congr_fun (hf d.1 d.2) x) i
    obtain ⟨p, hp⟩ := hρ (LinearMap.proj i) x
    have hfun : (fun d : D => ρ ⟨d.1, hDG d.2⟩ x i) = fun d : D => eval (matrixPairEntries d.1) p := by
      funext d; exact hp ⟨d.1, hDG d.2⟩
    rw [hfun] at hfin
    have h1 := matrix_const_of_finite hDi p hfin ⟨d, hd⟩ 1
    have h2 := congrFun hfun ⟨d, hd⟩
    have h3 := congrFun hfun 1
    change ρ ⟨d, hDG hd⟩ x i = _ at h2
    change ρ 1 x i = _ at h3
    rw [map_one] at h3
    exact h2.trans (h1.trans h3.symm)
  intro d hd
  apply LinearMap.ext_on hspan
  intro x hx
  exact hfix x hx d hd
end Main
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial OMA.P_mo_263319_R1_H2_R1_H2.KacAbs

section Induct
variable {K : Type} [Field K] {n : ℕ}

theorem irreducible_map_conj (w : KacMatrixGroup K n) {T : Subgroup (KacMatrixGroup K n)}
    (hT : @IsIrreducible T (matrixZariski T) Set.univ) :
    @IsIrreducible (T.map (MulAut.conj w).toMonoidHom : Subgroup (KacMatrixGroup K n)) (matrixZariski _) Set.univ := by
  let : TopologicalSpace T := matrixZariski T
  let : TopologicalSpace (T.map (MulAut.conj w).toMonoidHom : Subgroup (KacMatrixGroup K n)) := matrixZariski _
  let f := matrixSubgroupHomeomorph (MulAut.conj w) (continuous_matrixConj w) (continuous_matrixConj w⁻¹) T
  rw [← Set.image_univ_of_surjective f.surjective]
  exact hT.image f f.continuous.continuousOn

theorem closed_map_conj (w : KacMatrixGroup K n) {T : Subgroup (KacMatrixGroup K n)}
    (hT : MatrixZariskiClosed T) : MatrixZariskiClosed (T.map (MulAut.conj w).toMonoidHom) :=
  matrixZariskiClosed_map (MulAut.conj w) (continuous_matrixConj w⁻¹) hT

theorem conj_component {N : Subgroup (KacMatrixGroup K n)} (hN : MatrixZariskiClosed N) (w : KacMatrixGroup K n)
    (h : ∀ x ∈ N, MulAut.conj w x ∈ N) :
    ∀ d ∈ matrixIdentityComponent N, MulAut.conj w d ∈ matrixIdentityComponent N := by
  intro d hd
  have h1 := irreducible_map_conj w (matrixZariskiClosed_irreducible_matrixIdentityComponent hN).2
  refine le_matrixIdentityComponent_of_irreducible (G := N) ?_ h1 ⟨d, hd, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h x (matrixIdentityComponent_le N hx)

theorem closure_vanish (S : Subgroup (KacMatrixGroup K n)) (x : KacMatrixGroup K n) (hx : x ∈ matrixSubgroupClosure S)
    (p : MvPolynomial (MatrixPairIndices n) K) (hp : ∀ g ∈ S, eval (matrixPairEntries g) p = 0) :
    eval (matrixPairEntries x) p = 0 := by
  let A : Subgroup (KacMatrixGroup K n) := ⊤
  let : TopologicalSpace A := matrixZariski A
  let a : A := ⟨x, Subgroup.mem_top _⟩
  have hx' : a ∈ ((matrixSubgroupClosure S).subgroupOf A : Set A) := hx
  rw [matrixSubgroupClosure_subgroupOf_top] at hx'
  have hcl : IsClosed {g : A | matrixPairEntries g.1 ∈ zeroLocus K (Ideal.span {p})} :=
    matrixZariski_isClosed_iff.mpr ⟨_, rfl⟩
  have hsub : (S.subgroupOf A : Set A) ⊆ {g : A | matrixPairEntries g.1 ∈ zeroLocus K (Ideal.span {p})} := by
    intro b hb q hq
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
    have h1 : eval (matrixPairEntries b.1) p = 0 := hp b.1 hb
    change eval (matrixPairEntries b.1) (p * r) = 0
    rw [map_mul, h1, zero_mul]
  exact closure_minimal hsub hcl hx' p (Ideal.mem_span_singleton_self p)

variable [IsAlgClosed K] {G : Subgroup (KacMatrixGroup K n)}

set_option maxHeartbeats 1600000 in
theorem normal_closure_unipotent (hG : MatrixZariskiClosed G) (hGi : @IsIrreducible G (matrixZariski G) Set.univ)
    {S D : Subgroup (KacMatrixGroup K n)} (hS : IsMatrixMaximalTorus G S) (hDG : D ≤ G)
    (hDi : @IsIrreducible D (matrixZariski D) Set.univ)
    (hDS : ∀ d ∈ D, ∀ s ∈ S, Commute d s)
    (hDn : ∀ w ∈ G, S.map (MulAut.conj w).toMonoidHom = S → ∀ d ∈ D, MulAut.conj w d ∈ D) :
    ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (_ : Module.finrank K V = N)
      (ρ : G →* Module.End K V) (_ : Reg ρ)
      (_ : ∀ d (hd : d ∈ D), IsNilpotent (ρ ⟨d, hDG hd⟩ - 1)),
      ∀ g ∈ Subgroup.normalClosure (D.subgroupOf G : Set G), IsNilpotent (ρ g - 1) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ _ _ hdim ρ hρ hun g hg
  by_cases hirr : ∀ W : Submodule K V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤
  · let e : V ≃ₗ[K] (Fin (Module.finrank K V) → K) := (Module.finBasis K V).equivFun
    let ρ' : G →* Module.End K (Fin (Module.finrank K V) → K) :=
      { toFun := fun g => e.toLinearMap ∘ₗ ρ g ∘ₗ e.symm.toLinearMap
        map_one' := by
          apply LinearMap.ext; intro v
          rw [map_one]; exact e.apply_symm_apply v
        map_mul' := fun a b => by
          apply LinearMap.ext; intro v
          rw [map_mul]
          change e (ρ a (ρ b (e.symm v))) = e (ρ a (e.symm (e (ρ b (e.symm v)))))
          rw [e.symm_apply_apply] }
    have hρ'a (g) (v) : ρ' g v = e (ρ g (e.symm v)) := rfl
    have h1 := irreducible_trivial hG hGi hS hDG hDi hDS hDn ρ'
      (fun φ v => hρ (φ ∘ₗ e.toLinearMap) (e.symm v))
      (fun W hW => by
        have h2 := hirr (W.comap e.toLinearMap) (fun g w hw => by
          have h3 := hW g _ hw
          change ρ' g (e w) ∈ W at h3
          rw [hρ'a, e.symm_apply_apply] at h3
          exact h3)
        rcases h2 with h2 | h2
        · left
          rw [eq_bot_iff]
          intro w hw
          have : e.symm w ∈ W.comap e.toLinearMap := by
            change e (e.symm w) ∈ W
            rwa [e.apply_symm_apply]
          rw [h2, Submodule.mem_bot] at this
          rw [Submodule.mem_bot, ← e.apply_symm_apply w, this, map_zero]
        · right
          rw [eq_top_iff]
          intro w _
          have : e.symm w ∈ W.comap e.toLinearMap := h2 ▸ Submodule.mem_top
          change e (e.symm w) ∈ W at this
          rwa [e.apply_symm_apply] at this)
      (fun d hd => by
        obtain ⟨k, hk⟩ := hun d hd
        refine ⟨k, ?_⟩
        have h2 (j : ℕ) (v) : ((ρ' ⟨d, hDG hd⟩ - 1) ^ j) v = e (((ρ ⟨d, hDG hd⟩ - 1) ^ j) (e.symm v)) := by
          induction j generalizing v with
          | zero => exact (e.apply_symm_apply v).symm
          | succ j ih =>
            rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
            congr 2
            change e.symm (ρ' _ v - v) = ρ _ (e.symm v) - e.symm v
            rw [map_sub, hρ'a, e.symm_apply_apply]
        apply LinearMap.ext; intro v
        rw [h2, hk, LinearMap.zero_apply, map_zero]; rfl)
    have h2 : Subgroup.normalClosure (D.subgroupOf G : Set G) ≤ ρ'.ker := by
      apply Subgroup.normalClosure_le_normal
      intro d hd
      exact h1 d.1 hd
    have h3 : ρ' g = 1 := h2 hg
    have h4 : ρ g = 1 := by
      apply LinearMap.ext; intro v
      apply e.injective
      have := LinearMap.congr_fun h3 (e v)
      rw [hρ'a, e.symm_apply_apply] at this
      exact this
    rw [h4, sub_self]; exact IsNilpotent.zero
  · push Not at hirr
    obtain ⟨W, hW, hW0, hW1⟩ := hirr
    let ρW : G →* Module.End K W :=
      { toFun := fun g => (ρ g).restrict (hW g)
        map_one' := by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change ρ 1 v.1 = v.1
          rw [map_one]; rfl
        map_mul' := fun a b => by
          apply LinearMap.ext; intro v; apply Subtype.ext
          change ρ (a * b) v.1 = ρ a (ρ b v.1)
          rw [map_mul]; rfl }
    let ρQ : G →* Module.End K (V ⧸ W) :=
      { toFun := fun g => W.mapQ W (ρ g) (fun w hw => hW g w hw)
        map_one' := by
          apply LinearMap.ext; intro v
          obtain ⟨v, rfl⟩ := W.mkQ_surjective v
          change W.mkQ (ρ 1 v) = W.mkQ v
          rw [map_one]; rfl
        map_mul' := fun a b => by
          apply LinearMap.ext; intro v
          obtain ⟨v, rfl⟩ := W.mkQ_surjective v
          change W.mkQ (ρ (a * b) v) = W.mkQ (ρ a (ρ b v))
          rw [map_mul]; rfl }
    have hWp (g : G) (j : ℕ) (v : W) : (((ρW g - 1) ^ j) v).1 = ((ρ g - 1) ^ j) v.1 := by
      induction j generalizing v with
      | zero => rfl
      | succ j ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl
    have hQp (g : G) (j : ℕ) (v : V) : ((ρQ g - 1) ^ j) (W.mkQ v) = W.mkQ (((ρ g - 1) ^ j) v) := by
      induction j generalizing v with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply, ← ih]
        rfl
    obtain ⟨a, ha⟩ := ih _ (hdim ▸ Submodule.finrank_lt hW1) W rfl ρW
      (fun φ v => by
        obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
        obtain ⟨p, hp⟩ := hρ ψ v.1
        refine ⟨p, fun g => ?_⟩
        rw [← hp g, ← hψ]; rfl)
      (fun d hd => by
        obtain ⟨k, hk⟩ := hun d hd
        refine ⟨k, ?_⟩
        apply LinearMap.ext; intro v; apply Subtype.ext
        rw [hWp, hk]; rfl) g hg
    have hlt : Module.finrank K (V ⧸ W) < N := by
      have h1 := W.finrank_quotient_add_finrank
      have h2 : 0 < Module.finrank K W := by
        rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]; exact hW0
      omega
    obtain ⟨b, hb⟩ := ih _ hlt (V ⧸ W) rfl ρQ
      (fun φ v => by
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        exact hρ (φ ∘ₗ W.mkQ) v)
      (fun d hd => by
        obtain ⟨k, hk⟩ := hun d hd
        refine ⟨k, ?_⟩
        apply LinearMap.ext; intro v
        obtain ⟨v, rfl⟩ := W.mkQ_surjective v
        rw [hQp, hk, LinearMap.zero_apply, map_zero]; rfl) g hg
    refine ⟨a + b, ?_⟩
    apply LinearMap.ext; intro v
    have h1 : ((ρ g - 1) ^ b) v ∈ W := by
      have := hQp g b v
      rw [hb, LinearMap.zero_apply] at this
      exact (Submodule.Quotient.mk_eq_zero W).mp this.symm
    have h2 := hWp g a ⟨_, h1⟩
    rw [ha] at h2
    rw [pow_add, Module.End.mul_apply, ← h2]; rfl

set_option maxHeartbeats 1600000 in
theorem group_main (hG : MatrixZariskiClosed G) (hGi : @IsIrreducible G (matrixZariski G) Set.univ)
    (hred : ∀ C ≤ G, MatrixZariskiClosed C → @IsIrreducible C (matrixZariski C) Set.univ →
      (∀ g ∈ G, ∀ x ∈ C, MulAut.conj g x ∈ C) → (∀ x ∈ C, IsNilpotent (x.val - 1)) → ∀ x ∈ C, x = 1)
    {S U : Subgroup (KacMatrixGroup K n)} (hS : IsMatrixMaximalTorus G S) (hU : MatrixZariskiClosed U)
    (hUi : @IsIrreducible U (matrixZariski U) Set.univ) (hSU : S ≤ U) (hUG : U ≤ G)
    (hc : ∀ s ∈ S, ∀ g ∈ U, Commute s g)
    (hUn : ∀ w ∈ G, S.map (MulAut.conj w).toMonoidHom = S → ∀ u ∈ U, MulAut.conj w u ∈ U) : U ≤ S := by
  classical
  have hSU' : IsMatrixMaximalTorus U S := ⟨hSU, hS.2.1, fun T hT => hS.2.2 T (hT.trans hUG)⟩
  obtain ⟨N, hN, hNm⟩ := exists_unipotent_subgroup hU hUi hSU' hc
  let D := matrixIdentityComponent N
  obtain ⟨hDcl, hDi⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hN
  have hDN : D ≤ N := matrixIdentityComponent_le N
  have hNU : N ≤ U := fun g hg => ((hNm g).mp hg).1
  have hDG : D ≤ G := (hDN.trans hNU).trans hUG
  have hconjnil (w x : KacMatrixGroup K n) (hx : IsNilpotent (x.val - 1)) : IsNilpotent ((MulAut.conj w x).val - 1) := by
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    have h1 : (MulAut.conj w x).val - 1 = w.val * (x.val - 1) * w.inv := by
      rw [mul_sub, sub_mul, mul_one, w.val_inv]; rfl
    have h2 (j : ℕ) : (w.val * (x.val - 1) * w.inv) ^ j = w.val * (x.val - 1) ^ j * w.inv := by
      induction j with
      | zero => rw [pow_zero, pow_zero, mul_one, w.val_inv]
      | succ j ih =>
        rw [pow_succ, ih, pow_succ]
        calc _ = w.val * (x.val - 1) ^ j * (w.inv * w.val) * (x.val - 1) * w.inv := by simp only [mul_assoc]
          _ = _ := by rw [w.inv_val, mul_one]; simp only [mul_assoc]
    rw [h1, h2, hk, mul_zero, zero_mul]
  have hDn : ∀ w ∈ G, S.map (MulAut.conj w).toMonoidHom = S → ∀ d ∈ D, MulAut.conj w d ∈ D := by
    intro w hw hwS
    refine conj_component hN w fun x hx => ?_
    obtain ⟨h1, h2⟩ := (hNm x).mp hx
    exact (hNm _).mpr ⟨hUn w hw hwS x h1, hconjnil w x h2⟩
  let τ : G →* Module.End K (Fin n → K) :=
    { toFun := fun g => Matrix.toLin' g.1.val
      map_one' := Matrix.toLin'_one
      map_mul' := fun a b => Matrix.toLin'_mul a.1.val b.1.val }
  have hτ1 (g : G) (j : ℕ) : (τ g - 1) ^ j = Matrix.toLin' ((g.1.val - 1) ^ j) := by
    have h0 : τ g - 1 = Matrix.toLin' (g.1.val - 1) := by
      rw [map_sub, Matrix.toLin'_one]; rfl
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ j ih => rw [pow_succ, ih, h0, pow_succ, Matrix.toLin'_mul]; rfl
  have hτ : Reg τ := by
    intro φ v
    refine ⟨∑ i, ∑ j, C (φ (Pi.single i 1) * v j) * MvPolynomial.X (false, i, j), fun g => ?_⟩
    rw [LinearMap.pi_apply_eq_sum_univ φ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, ← single_eq_ite, smul_eq_mul]
    change (g.1.val.mulVec v) i * _ = _
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, eval_C, eval_X]
    change g.1.val i j * v j * _ = _ * g.1.val i j
    ring
  have hMu := normal_closure_unipotent hG hGi hS hDG hDi (fun d hd s hs => (hc s hs d (hNU (hDN hd))).symm) hDn
    _ (Fin n → K) rfl τ hτ (fun d hd => by
      obtain ⟨k, hk⟩ := ((hNm d).mp (hDN hd)).2
      exact ⟨k, by rw [hτ1, hk, map_zero]⟩)
  let M := Subgroup.normalClosure (D.subgroupOf G : Set G)
  have hMn : M.Normal := Subgroup.normalClosure_normal
  let M' : Subgroup (KacMatrixGroup K n) := M.map G.subtype
  have hM'u : ∀ x ∈ M', (x.val - 1) ^ n = 0 := by
    rintro _ ⟨g, hg, rfl⟩
    apply matrix_pow_dimension_eq_zero_of_nilpotent
    obtain ⟨k, hk⟩ := hMu g hg
    rw [hτ1] at hk
    exact ⟨k, Matrix.toLin'.injective (hk.trans (map_zero _).symm)⟩
  have hM'G : M' ≤ G := by rintro _ ⟨g, -, rfl⟩; exact g.2
  let R := matrixSubgroupClosure M'
  have hRcl : MatrixZariskiClosed R := matrixZariskiClosed_matrixSubgroupClosure M'
  have hRG : R ≤ G := matrixSubgroupClosure_le hM'G hG
  have hvan : ∀ x ∈ R, ∀ p : MvPolynomial (MatrixPairIndices n) K,
      (∀ g ∈ M', eval (matrixPairEntries g) p = 0) → eval (matrixPairEntries x) p = 0 := by
    intro x hx p hp
    exact closure_vanish M' x hx p hp
  have hRu : ∀ x ∈ R, IsNilpotent (x.val - 1) := by
    intro x hx
    refine ⟨n, ?_⟩
    let Gm : Matrix (Fin n) (Fin n) (MvPolynomial (MatrixPairIndices n) K) :=
      Matrix.of fun i j => MvPolynomial.X (false, i, j)
    have hGm (y : KacMatrixGroup K n) (i j) : eval (matrixPairEntries y) (((Gm - 1) ^ n) i j) = ((y.val - 1) ^ n) i j := by
      have h1 : (eval (matrixPairEntries y)).mapMatrix (Gm - 1) = y.val - 1 := by
        rw [map_sub, map_one]
        congr 1
        ext i j
        exact eval_X _
      have h2 := congrArg (fun A : Matrix (Fin n) (Fin n) K => (A ^ n) i j) h1
      rw [← h2]
      change _ = ((eval (matrixPairEntries y)).mapMatrix (Gm - 1) ^ n) i j
      rw [← map_pow]; rfl
    ext i j
    rw [← hGm]
    exact hvan x hx _ fun g hg => by rw [hGm, hM'u g hg]; rfl
  have hRn : ∀ g ∈ G, ∀ x ∈ R, MulAut.conj g x ∈ R := by
    intro g hg x hx
    have h1 : M' ≤ R.map (MulAut.conj g⁻¹).toMonoidHom := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨g * y.1 * g⁻¹, le_matrixSubgroupClosure M' ?_, ?_⟩
      · have h5 := Subgroup.mem_map_of_mem G.subtype (hMn.conj_mem y hy ⟨g, hg⟩)
        rw [map_mul, map_mul, map_inv] at h5
        exact h5
      · change g⁻¹ * (g * y.1 * g⁻¹) * g⁻¹⁻¹ = y.1
        group
    have h2 := matrixSubgroupClosure_le h1 (closed_map_conj g⁻¹ hRcl)
    obtain ⟨y, hy, hyx⟩ := h2 hx
    have h3 : MulAut.conj g x = y := by
      rw [← hyx]
      change g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y
      group
    rw [h3]; exact hy
  obtain ⟨hR0, hR0i⟩ := matrixZariskiClosed_irreducible_matrixIdentityComponent hRcl
  have hR1 := hred (matrixIdentityComponent R) ((matrixIdentityComponent_le R).trans hRG) hR0 hR0i
    (fun g hg => conj_component hRcl g (hRn g hg)) (fun x hx => hRu x (matrixIdentityComponent_le R hx))
  have hDR : D ≤ matrixIdentityComponent R := by
    refine le_matrixIdentityComponent_of_irreducible (fun d hd => le_matrixSubgroupClosure M' ?_) hDi
    exact ⟨⟨d, hDG hd⟩, Subgroup.subset_normalClosure hd, rfl⟩
  have hD1 : D.subgroupOf N = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    exact Subgroup.mem_bot.mpr (Subtype.ext (hR1 d.1 (hDR hd)))
  have hfin : Finite N := by
    have h1 := (matrixIdentityComponent_normal_finite N).2
    change Finite (N ⧸ D.subgroupOf N) at h1
    rw [hD1] at h1
    exact Finite.of_equiv _ QuotientGroup.quotientBot.toEquiv
  exact le_torus_of_finite hU hUi hSU' hc hNm hfin
end Induct
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib


namespace OMA.P_mo_263319_R1_H2_R1_H2.KacLib
open MvPolynomial OMA.S_mo_263319

section Translate
variable {K : Type} [Field K] {n : ℕ}

def toGL (x : Mat n K) (h : x.det = 1) : KacMatrixGroup K n :=
  ⟨x, x.adjugate, by rw [Matrix.mul_adjugate, h, one_smul], by rw [Matrix.adjugate_mul, h, one_smul]⟩

theorem inv_val_of_det (g : KacMatrixGroup K n) (h : g.val.det = 1) : (g⁻¹).val = g.val.adjugate := by
  have : g = toGL g.val h := Units.ext rfl
  conv_lhs => rw [this]
  rfl

def toGrp (X : Set (Mat n K)) (h : GroupLaw X) : Subgroup (KacMatrixGroup K n) where
  carrier := {g | g.val ∈ X}
  one_mem' := h.1
  mul_mem' := fun {a b} ha hb => h.2.2 _ ha _ hb
  inv_mem' := fun {a} ha => by
    change (a⁻¹).val ∈ X
    rw [inv_val_of_det a (h.2.1 _ ha).1]
    exact (h.2.1 _ ha).2

def matSet (H : Subgroup (KacMatrixGroup K n)) : Set (Mat n K) := {x | ∃ g ∈ H, g.val = x}

theorem matSet_groupLaw {H : Subgroup (KacMatrixGroup K n)} (h1 : ∀ g ∈ H, g.val.det = 1) : GroupLaw (matSet H) := by
  refine ⟨⟨1, H.one_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨h1 g hg, g⁻¹, H.inv_mem hg, inv_val_of_det g (h1 g hg)⟩
  · rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
    exact ⟨g * h, H.mul_mem hg hh, rfl⟩

noncomputable def pairToMat (n : ℕ) (K : Type) [Field K] : MvPolynomial (MatrixPairIndices n) K →ₐ[K] Coord n K :=
  aeval fun i => match i with
    | (false, i, j) => X (i, j)
    | (true, i, j) => (Matrix.of fun a b => (X (a, b) : Coord n K)).adjugate i j

noncomputable def matToPair (n : ℕ) (K : Type) [Field K] : Coord n K →ₐ[K] MvPolynomial (MatrixPairIndices n) K :=
  aeval fun ij => X (false, ij.1, ij.2)

theorem eval_generic (x : Mat n K) :
    (eval (fun ij : Fin n × Fin n => x ij.1 ij.2)).mapMatrix (Matrix.of fun a b => (X (a, b) : Coord n K)) = x := by
  ext i j
  exact eval_X _

theorem eval_pairToMat (g : KacMatrixGroup K n) (h : g.val.det = 1) (p : MvPolynomial (MatrixPairIndices n) K) :
    eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) (pairToMat n K p) = eval (matrixPairEntries g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [pairToMat, aeval_C]; exact (eval_C a).trans (eval_C a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    congr 1
    obtain ⟨b, i, j⟩ := i
    rw [pairToMat, aeval_X]
    cases b
    · exact eval_X _
    · change (eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2)).mapMatrix (Matrix.adjugate _) i j = (g⁻¹).val i j
      rw [RingHom.map_adjugate, eval_generic, inv_val_of_det g h]

theorem eval_matToPair (g : KacMatrixGroup K n) (p : Coord n K) :
    eval (matrixPairEntries g) (matToPair n K p) = eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [matToPair, aeval_C]; exact (eval_C a).trans (eval_C a).symm
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X]
    congr 1
    rw [matToPair, aeval_X, eval_X]; rfl

theorem mem_prime_iff [IsAlgClosed K] {P : Ideal (Coord n K)} (hP : P.IsPrime)
    {G : Set (Mat n K)} (hG : G = points P (RingHom.id K)) (f : Coord n K) :
    f ∈ P ↔ ∀ x ∈ G, eval (fun ij => x ij.1 ij.2) f = 0 := by
  constructor
  · intro hf x hx
    rw [hG] at hx
    exact hx f hf
  · intro hf
    rw [← hP.isRadical.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    refine mem_vanishingIdeal_iff.mpr fun z hz => ?_
    let x : Mat n K := Matrix.of fun i j => z (i, j)
    have hx : x ∈ G := by
      rw [hG]
      intro g hg
      have h0 := mem_zeroLocus_iff.mp hz g hg
      simpa [aeval_eq_eval, x] using h0
    simpa [aeval_eq_eval, x] using hf x hx

theorem closed_top : MatrixZariskiClosed (⊤ : Subgroup (KacMatrixGroup K n)) := by
  have h := @isClosed_univ (⊤ : Subgroup (KacMatrixGroup K n)) (matrixZariski _)
  unfold MatrixZariskiClosed
  convert h
  ext x
  exact ⟨fun _ => trivial, fun _ => x.2⟩

theorem toGrp_closed {X : Set (Mat n K)} (h : GroupLaw X) (hi : IrreducibleSet X) :
    MatrixZariskiClosed (toGrp X h) := by
  obtain ⟨P, -, hX⟩ := hi
  refine closed_of_polys closed_top le_top (matToPair n K '' (P : Set (Coord n K))) ?_ ?_
  · intro g _ hg
    change g.val ∈ X
    rw [hX]
    intro q hq
    exact (eval_matToPair g q).symm.trans (hg _ ⟨q, hq, rfl⟩)
  · rintro g hg _ ⟨q, hq, rfl⟩
    rw [eval_matToPair]
    have h1 : g.val ∈ X := hg
    rw [hX] at h1
    exact h1 q hq

theorem toGrp_irreducible [IsAlgClosed K] {X : Set (Mat n K)} (h : GroupLaw X) (hi : IrreducibleSet X) :
    @IsIrreducible (toGrp X h) (matrixZariski (toGrp X h)) Set.univ := by
  rw [matrixZariski_irreducible_univ_iff]
  obtain ⟨P, hP, hX⟩ := hi
  have he : vanishingIdeal K (matrixPairLocus (toGrp X h)) = P.comap (pairToMat n K).toRingHom := by
    ext p
    rw [Ideal.mem_comap]
    change _ ↔ pairToMat n K p ∈ P
    rw [mem_prime_iff hP hX]
    constructor
    · intro hp x hx
      have h1 := (h.2.1 x hx).1
      have h2 := eval_pairToMat (toGL x h1) h1 p
      exact h2.trans (hp _ ⟨⟨toGL x h1, hx⟩, rfl⟩)
    · rintro hp _ ⟨g, rfl⟩
      exact (eval_pairToMat g.1 (h.2.1 _ g.2).1 p).symm.trans (hp _ g.2)
  rw [he]
  have : P.IsPrime := hP
  exact Ideal.comap_isPrime _ P

theorem matSet_irreducible {H : Subgroup (KacMatrixGroup K n)} (h1 : ∀ g ∈ H, g.val.det = 1)
    (hH : MatrixZariskiClosed H) (hi : @IsIrreducible H (matrixZariski H) Set.univ) : IrreducibleSet (matSet H) := by
  have hJ := (matrixZariski_irreducible_univ_iff H).mp hi
  refine ⟨(vanishingIdeal K (matrixPairLocus H)).comap (matToPair n K).toRingHom, Ideal.comap_isPrime _ _, ?_⟩
  have hmem (q : Coord n K) (hq : ∀ g ∈ H, eval (fun ij : Fin n × Fin n => g.val ij.1 ij.2) q = 0) :
      q ∈ (vanishingIdeal K (matrixPairLocus H)).comap (matToPair n K).toRingHom := by
    rw [Ideal.mem_comap]
    rintro _ ⟨g, rfl⟩
    exact (eval_matToPair g.1 q).trans (hq _ g.2)
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩ q hq
    exact (eval_matToPair g q).symm.trans (hq _ ⟨⟨g, hg⟩, rfl⟩)
  · intro hx
    have hdet (y : Mat n K) : eval (fun ij : Fin n × Fin n => y ij.1 ij.2)
        ((Matrix.of fun a b => (X (a, b) : Coord n K)).det - 1) = y.det - 1 := by
      rw [map_sub, map_one, RingHom.map_det, eval_generic]
    have hx1 : x.det = 1 := by
      have h2 := hx _ (hmem _ fun g hg => by rw [hdet, h1 g hg, sub_self])
      exact sub_eq_zero.mp ((hdet x).symm.trans h2)
    refine ⟨toGL x hx1, mem_of_vanish hH fun p hp => ?_, rfl⟩
    rw [← eval_pairToMat (toGL x hx1) hx1]
    exact hx _ (hmem _ fun g hg => by rw [eval_pairToMat g (h1 g hg)]; exact hp g hg)

theorem mem_emb_of_isDiag (P g : KacMatrixGroup K n) (h : (P⁻¹ * g * P).val.IsDiag) :
    g ∈ (matrixDiagonalEmbedding P).range := by
  let A := P⁻¹ * g * P
  have h1 (i : Fin n) : A.val i i * A.inv i i = 1 := by
    have h2 := congrFun (congrFun A.val_inv i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply_eq] at h2
    · exact h2
    · intro j _ hj
      rw [show A.val i j = 0 from h hj.symm, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let d (i : Fin n) : Kˣ := ⟨A.val i i, A.inv i i, h1 i, (mul_comm _ _).trans (h1 i)⟩
  refine ⟨d, Units.ext ?_⟩
  rw [matrixDiagonalEmbedding_val]
  have h3 : Matrix.diagonal (fun i => (d i).val) = A.val := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]; exact (h hij).symm
  rw [h3]
  change (P * (P⁻¹ * g * P) * P⁻¹).val = g.val
  congr 1
  group

theorem toGrp_torus [IsAlgClosed K] {S : Set (Mat n K)} (h : Torus S) : IsMatrixTorus (toGrp S h.1) := by
  refine ⟨toGrp_closed h.1 h.2.1, toGrp_irreducible h.1 h.2.1, ?_⟩
  obtain ⟨B, hB, hd⟩ := h.2.2
  let b : KacMatrixGroup K n := ⟨B, B.det⁻¹ • B.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hB, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hB, one_smul]⟩
  refine ⟨b⁻¹, fun g hg => mem_emb_of_isDiag _ _ ?_⟩
  have h1 : (b⁻¹⁻¹ * g * b⁻¹).val = B.det⁻¹ • (B * g.val * B.adjugate) := by
    rw [inv_inv]
    change B * g.val * (B.det⁻¹ • B.adjugate) = _
    rw [Matrix.mul_smul]
  rw [h1]
  exact (hd g.val hg).smul _

theorem matSet_torus {H : Subgroup (KacMatrixGroup K n)} (h1 : ∀ g ∈ H, g.val.det = 1)
    (hH : IsMatrixTorus H) : Torus (matSet H) := by
  refine ⟨matSet_groupLaw h1, matSet_irreducible h1 hH.closed hH.irreducible, ?_⟩
  obtain ⟨P, hP⟩ := hH.diagonal
  have hdet : P.inv.det ≠ 0 := by
    intro h0
    have h2 := congrArg Matrix.det P.val_inv
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h2
    exact zero_ne_one h2
  refine ⟨P.inv, hdet, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hadj : P.inv.adjugate = P.inv.det • P.val := by
    calc P.inv.adjugate = P.inv.adjugate * (P.inv * P.val) := by rw [P.inv_val, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  obtain ⟨d, rfl⟩ := hP hg
  have h3 : P.inv * (matrixDiagonalEmbedding P d).val * P.inv.adjugate =
      P.inv.det • Matrix.diagonal (fun i => (d i).val) := by
    rw [hadj, Matrix.mul_smul, matrixDiagonalEmbedding_val]
    congr 1
    calc _ = (P.inv * P.val) * Matrix.diagonal (fun i => (d i).val) * (P.inv * P.val) := by simp only [mul_assoc]
      _ = _ := by rw [P.inv_val, one_mul, mul_one]
  rw [h3]
  exact (Matrix.isDiag_diagonal _).smul _
end Translate

theorem target_main (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (G S U : Set (Mat n K))
    (hG : GroupLaw G) (hred : ReductiveFiber G) (hS : MaxTorus G S)
    (hSU : S ⊆ U) (hUG : U ⊆ G) (hU : GroupLaw U) (hUi : IrreducibleSet U)
    (hc : ∀ x ∈ U, ∀ t ∈ S, t * x * t.adjugate = x)
    (hmax : ∀ W : Set (Mat n K), GroupLaw W → IrreducibleSet W → W ⊆ G →
      (∀ x ∈ W, ∀ t ∈ S, t * x * t.adjugate = x) → W ⊆ U) : U ⊆ S := by
  let G' := toGrp G hG
  let S' := toGrp S hS.2.1.1
  let U' := toGrp U hU
  have hGdet : ∀ g ∈ G', g.val.det = 1 := fun g hg => (hG.2.1 _ hg).1
  have hset {H : Subgroup (KacMatrixGroup K n)} (hH : H ≤ G') : matSet H ⊆ G := by
    rintro _ ⟨g, hg, rfl⟩; exact hH hg
  have hS' : IsMatrixMaximalTorus G' S' := by
    refine ⟨fun g hg => hS.1 hg, toGrp_torus hS.2.1, fun T hT hTt hST => le_antisymm ?_ hST⟩
    have h1 := hS.2.2 (matSet T) (matSet_torus (fun g hg => hGdet g (hT hg)) hTt)
      (fun x hx => ⟨toGL x (hG.2.1 _ (hS.1 hx)).1, hST hx, rfl⟩) (hset hT)
    intro g hg
    exact h1 ⟨g, hg, rfl⟩
  have hcomm (g : KacMatrixGroup K n) (hg : g ∈ G') (u : KacMatrixGroup K n) :
      g.val * u.val * g.val.adjugate = u.val ↔ Commute g u := by
    rw [← inv_val_of_det g (hGdet g hg)]
    change (g * u * g⁻¹).val = u.val ↔ _
    rw [Units.val_inj, mul_inv_eq_iff_eq_mul]
    rfl
  have h := group_main (toGrp_closed hG hred.1) (toGrp_irreducible hG hred.1)
    (fun C hC hCcl hCi hCn hCu x hx => by
      have hCd : ∀ g ∈ C, g.val.det = 1 := fun g hg => hGdet g (hC hg)
      have h1 := hred.2 (matSet C) (hset hC) (matSet_groupLaw hCd) (matSet_irreducible hCd hCcl hCi)
        (by
          rintro g hg _ ⟨x, hx, rfl⟩
          have hg1 := (hG.2.1 g hg).1
          refine ⟨_, hCn (toGL g hg1) hg x hx, rfl⟩)
        (by rintro _ ⟨x, hx, rfl⟩; exact hCu x hx) x.val ⟨x, hx, rfl⟩
      exact Units.ext h1) hS' (toGrp_closed hU hUi) (toGrp_irreducible hU hUi)
    (fun g hg => hSU hg) (fun g hg => hUG hg)
    (fun s hs g hg => (hcomm s (hS.1 hs) g).mp (hc _ hg _ hs))
    (fun w hw hwS u hu => by
      let V := U'.map (MulAut.conj w).toMonoidHom
      have hVG : V ≤ G' := by
        rintro _ ⟨u, hu, rfl⟩
        exact G'.mul_mem (G'.mul_mem hw (hUG hu)) (G'.inv_mem hw)
      have hVd : ∀ g ∈ V, g.val.det = 1 := fun g hg => hGdet g (hVG hg)
      refine hmax (matSet V) (matSet_groupLaw hVd) (matSet_irreducible hVd (closed_map_conj w (toGrp_closed hU hUi))
        (irreducible_map_conj w (toGrp_irreducible hU hUi))) (hset hVG) ?_ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ t ht
      have ht1 := (hG.2.1 _ (hS.1 ht)).1
      have ht' : toGL t ht1 ∈ S'.map (MulAut.conj w).toMonoidHom := by
        rw [hwS]; exact ht
      obtain ⟨s, hs, hst⟩ := ht'
      refine (hcomm (toGL t ht1) (hS.1 ht) _).mpr ?_
      rw [← hst]
      exact ((hcomm s (hS.1 hs) u).mp (hc _ hu _ hs)).map (MulAut.conj w).toMonoidHom)
  intro x hx
  have hx1 := (hU.2.1 x hx).1
  exact h (show toGL x hx1 ∈ U' from hx)
end OMA.P_mo_263319_R1_H2_R1_H2.KacLib

theorem OMA.solution : OMA.R_mo_263319_R1_H2_R1.H2 := by
  intro K _ _ n G S U hG hred hS hSU hUG hU hUi hc hmax
  exact OMA.P_mo_263319_R1_H2_R1_H2.KacLib.target_main K n G S U hG hred hS hSU hUG hU hUi hc hmax
