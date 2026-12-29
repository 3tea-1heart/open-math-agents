import OMAStatements.S_arxiv_2501_17383_c2
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

open OMA.S_arxiv_2501_17383_c2
open MvPolynomial Finsupp

namespace OMA.P_arxiv_2501_17383_c2

def degrees (i : Fin 4) : ℕ := if i = 3 then 4 else 2

abbrev Params := Parameter 5 4 degrees

noncomputable def degreeFintype (i : Fin 4) :
    Fintype {m : Exponent 5 // m.degree = degrees i} :=
  (Finsupp.finite_of_degree_eq (σ := Fin 5) (degrees i)).fintype

noncomputable def universal (i : Fin 4) : MvPolynomial (Fin 5) (MvPolynomial Params ℚ) :=
  ∑ m ∈ @Finset.univ _ (degreeFintype i), monomial m.val (X ⟨i, m⟩)

lemma coeff_universal (i : Fin 4) (m : Exponent 5) :
    (universal i).coeff m = if h : m.degree = degrees i then X ⟨i, ⟨m,h⟩⟩ else 0 := by
  classical
  unfold universal
  rw [coeff_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨m,h⟩ (@Finset.mem_univ _ (degreeFintype i) ⟨m,h⟩)]
    · simp
    · intro b _ hb
      have h' : b.val ≠ m := fun he => hb (Subtype.ext he)
      simp [coeff_monomial, h', Ne.symm h']
  · apply Finset.sum_eq_zero
    intro b _
    have h' : b.val ≠ m := fun he => h (he ▸ b.property)
    simp [coeff_monomial, h', Ne.symm h']

lemma homogeneous_universal (i : Fin 4) : (universal i).IsHomogeneous (degrees i) := by
  intro m hm
  change Finsupp.weight (fun _ : Fin 5 => (1 : ℕ)) m = _
  rw [← degree_eq_weight_one]
  by_contra h
  exact hm (by simp [coeff_universal, h])

section Eliminate

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def part (f : MvPolynomial (Fin 5) R) (j : ℕ) :
    MvPolynomial (Fin 4) R := (finSuccEquiv R 4 f).coeff j

lemma degree_cons (m : Exponent 4) (j : ℕ) : (m.cons j).degree = j + m.degree := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]

lemma homogeneous_part {f : MvPolynomial (Fin 5) R} (hf : f.IsHomogeneous 2)
    (j : ℕ) : (part f j).IsHomogeneous (2-j) := by
  intro m hm
  change Finsupp.weight (fun _ : Fin 4 => (1 : ℕ)) m = _
  rw [← degree_eq_weight_one]
  have h : (m.cons j).degree = 2 := by
    rw [degree_eq_weight_one]
    apply hf
    rwa [← finSuccEquiv_coeff_coeff m f j]
  rw [degree_cons] at h
  omega

lemma part_map (v : R →+* S) (f : MvPolynomial (Fin 5) R) (j : ℕ) :
    part (map v f) j = map v (part f j) := by
  ext m
  simp [part, finSuccEquiv_coeff_coeff, coeff_map]

noncomputable def eliminate (f g h : MvPolynomial (Fin 5) R) : MvPolynomial (Fin 4) R :=
  (part f 2 * part g 1 - part g 2 * part f 1) *
    (part f 2 * part h 0 - part h 2 * part f 0) -
  (part f 2 * part h 1 - part h 2 * part f 1) *
    (part f 2 * part g 0 - part g 2 * part f 0)

lemma eliminate_map (v : R →+* S) (f g h : MvPolynomial (Fin 5) R) :
    eliminate (map v f) (map v g) (map v h) = map v (eliminate f g h) := by
  simp [eliminate, part_map]

lemma homogeneous_eliminate {f g h : MvPolynomial (Fin 5) R}
    (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous 2) (hh : h.IsHomogeneous 2) :
    (eliminate f g h).IsHomogeneous 3 := by
  exact (((homogeneous_part hf 2).mul (homogeneous_part hg 1)).sub
      ((homogeneous_part hg 2).mul (homogeneous_part hf 1))).mul
      (((homogeneous_part hf 2).mul (homogeneous_part hh 0)).sub
        ((homogeneous_part hh 2).mul (homogeneous_part hf 0))) |>.sub
    ((((homogeneous_part hf 2).mul (homogeneous_part hh 1)).sub
      ((homogeneous_part hh 2).mul (homogeneous_part hf 1))).mul
      (((homogeneous_part hf 2).mul (homogeneous_part hg 0)).sub
        ((homogeneous_part hg 2).mul (homogeneous_part hf 0))))

lemma quadratic {f : MvPolynomial (Fin 5) R} (hf : f.IsHomogeneous 2) :
    finSuccEquiv R 4 f =
      Polynomial.C (part f 2) * Polynomial.X ^ 2 +
      Polynomial.C (part f 1) * Polynomial.X + Polynomial.C (part f 0) := by
  have hdeg : (finSuccEquiv R 4 f).natDegree ≤ 2 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext m
    rw [coeff_zero, finSuccEquiv_coeff_coeff]
    apply MvPolynomial.notMem_support_iff.mp
    intro hm
    have hd : (m.cons j).degree = 2 := by
      rw [degree_eq_weight_one]
      exact hf (MvPolynomial.mem_support_iff.mp hm)
    rw [degree_cons] at hd
    omega
  conv_lhs => rw [Polynomial.as_sum_range' (finSuccEquiv R 4 f) 3 (by omega)]
  simp [Finset.sum_range_succ, part, ← Polynomial.C_mul_X_pow_eq_monomial,
    add_comm, add_left_comm, add_assoc, pow_one]

lemma eliminate_mem {f g h : MvPolynomial (Fin 5) R} (I : Ideal (MvPolynomial (Fin 5) R))
    (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous 2) (hh : h.IsHomogeneous 2)
    (mf : f ∈ I) (mg : g ∈ I) (mh : h ∈ I) :
    rename Fin.succ (eliminate f g h) ∈ I := by
  let e := finSuccEquiv R 4
  let J := I.comap e.symm.toRingHom
  have hf' : e f ∈ J := by simpa [J] using mf
  have hg' : e g ∈ J := by simpa [J] using mg
  have hh' : e h ∈ J := by simpa [J] using mh
  have he (p : MvPolynomial (Fin 4) R) : e (rename Fin.succ p) = Polynomial.C p := by
    have he' : e.toAlgHom.comp (rename Fin.succ) = (Polynomial.CAlgHom : MvPolynomial (Fin 4) R →ₐ[R] Polynomial (MvPolynomial (Fin 4) R)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [e, finSuccEquiv_X_succ]
    exact AlgHom.congr_fun he' p
  have hin : Polynomial.C (eliminate f g h) ∈ J := by
    let B := Polynomial.C (part f 2 * part g 1 - part g 2 * part f 1)
    let D := Polynomial.C (part f 2 * part h 1 - part h 2 * part f 1)
    have hg'' := J.sub_mem (J.mul_mem_left (Polynomial.C (part f 2)) hg')
      (J.mul_mem_left (Polynomial.C (part g 2)) hf')
    have hh'' := J.sub_mem (J.mul_mem_left (Polynomial.C (part f 2)) hh')
      (J.mul_mem_left (Polynomial.C (part h 2)) hf')
    convert J.sub_mem (J.mul_mem_left B hh'') (J.mul_mem_left D hg'') using 1
    dsimp only [B, D, e]
    rw [quadratic hf, quadratic hg, quadratic hh]
    simp only [eliminate, map_sub, map_mul]
    ring
  have : e (rename Fin.succ (eliminate f g h)) ∈ J := he _ ▸ hin
  simpa [J] using this

end Eliminate

noncomputable def headExp : Exponent 4 := single 0 3

noncomputable def obstruction : MvPolynomial Params ℚ :=
  (eliminate (universal 0) (universal 1) (universal 2)).coeff headExp

noncomputable def exampleFamily (i : Fin 4) : MvPolynomial (Fin 5) ℚ :=
  ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2, 0] i

lemma homogeneous_example (i : Fin 4) : (exampleFamily i).IsHomogeneous (degrees i) := by
  fin_cases i
  · exact isHomogeneous_X_pow (R := ℚ) _ 2
  · exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  · exact isHomogeneous_X_pow (R := ℚ) _ 2
  · exact isHomogeneous_zero _ _ 4

lemma obstruction_ne : obstruction ≠ 0 := by
  let a : Params → ℚ := fun z => (exampleFamily z.1).coeff z.2.val
  have h (i : Fin 4) : map (eval a) (universal i) = exampleFamily i := by
    ext m
    rw [coeff_map, coeff_universal]
    split_ifs with hm
    · exact eval_X _
    · rw [map_zero]
      symm
      apply MvPolynomial.notMem_support_iff.mp
      intro hin
      apply hm
      rw [degree_eq_weight_one]
      exact homogeneous_example i (MvPolynomial.mem_support_iff.mp hin)
  have he : eval a obstruction = 1 := by
    rw [obstruction, ← coeff_map, ← eliminate_map, h, h, h]
    have h1 : (1 : Fin 5) = (0 : Fin 4).succ := rfl
    rw [show exampleFamily 0 = X 0 ^ 2 from rfl, show exampleFamily 1 = X 0 * X 1 from rfl,
      show exampleFamily 2 = X 1 ^ 2 from rfl]
    simp only [eliminate, part, map_pow, map_mul, h1, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
    rw [← Polynomial.C_pow]
    have hc (n : ℕ) :
        (Polynomial.X * Polynomial.C (X 0 : MvPolynomial (Fin 4) ℚ)).coeff n =
          if n = 1 then X 0 else 0 := by rw [mul_comm, Polynomial.coeff_C_mul_X]
    simp [Polynomial.coeff_X_pow, hc]
    rw [← Polynomial.C_pow, Polynomial.coeff_C_zero, ← pow_succ', X_pow_eq_monomial]
    simp [headExp]
  intro hz
  simp [hz] at he


abbrev Poly := MvPolynomial (Fin 5) ℚ

def tuples : Fin 16 → Fin 5 → ℕ :=
  ![![3, 0, 0, 0, 0],
    ![2, 1, 0, 0, 0],
    ![2, 0, 1, 0, 0],
    ![2, 0, 0, 1, 0],
    ![2, 0, 0, 0, 1],
    ![1, 2, 0, 0, 0],
    ![1, 1, 1, 0, 0],
    ![1, 1, 0, 1, 0],
    ![1, 1, 0, 0, 1],
    ![1, 0, 2, 0, 0],
    ![1, 0, 1, 1, 0],
    ![1, 0, 1, 0, 1],
    ![1, 0, 0, 2, 0],
    ![1, 0, 0, 1, 1],
    ![1, 0, 0, 0, 2],
    ![0, 3, 0, 0, 0]]

noncomputable def exponent (i : Fin 16) : Exponent 5 :=
  equivFunOnFinite.symm (tuples i)

lemma exponent_degree (i : Fin 16) : (exponent i).degree = 3 := by
  rw [Finsupp.degree_eq_sum]
  change ∑ j, tuples i j = 3
  have h : ∀ i : Fin 16, ∑ j, tuples i j = 3 := by decide +kernel
  exact h i

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 3000 in
lemma exponent_order {i j : Fin 16} (h : i < j) : lexLT (exponent j) (exponent i) := by
  change ∃ k : Fin 5, tuples j k < tuples i k ∧
    ∀ l : Fin 5, l < k → tuples j l = tuples i l
  have ht : ∀ i j : Fin 16, i < j → ∃ k : Fin 5, tuples j k < tuples i k ∧
    ∀ l : Fin 5, l < k → tuples j l = tuples i l := by decide +kernel
  exact ht i j h

lemma exponent_last : exponent 15 = single 1 3 := by
  ext i
  fin_cases i <;> simp [exponent, tuples, Finsupp.single_apply]

lemma lex_asymm {u v : Exponent 5} (h : lexLT u v) : ¬ lexLT v u := by
  rintro ⟨j, hj, hj'⟩
  obtain ⟨i, hi, hi'⟩ := h
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hj' i hij] at hi
    exact (lt_irrefl _ hi)
  · exact lt_asymm hi hj
  · rw [hi' j hji] at hj
    exact (lt_irrefl _ hj)

lemma resultant_lead (q : MvPolynomial (Fin 4) ℚ) (hq : q.IsHomogeneous 3)
    (hn : q.coeff headExp ≠ 0) (I : Ideal Poly) (hi : rename Fin.succ q ∈ I) :
    exponent 15 ∈ initialExponents I := by
  rw [exponent_last]
  have he : (rename Fin.succ q).coeff (single 1 3) = q.coeff headExp := by
    simpa [headExp, Finsupp.mapDomain_single] using coeff_rename_mapDomain Fin.succ (Fin.succ_injective 4) q headExp
  refine ⟨rename Fin.succ q, hi, single 1 3, mem_support_iff.mpr (he ▸ hn), ?_, le_rfl⟩
  intro c hc
  have hd : c.degree = 3 := by
    rw [degree_eq_weight_one]
    exact hq.rename_isHomogeneous (f := Fin.succ) (MvPolynomial.mem_support_iff.mp hc)
  obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero _ _ _ (MvPolynomial.mem_support_iff.mp hc)
  have hz : u.mapDomain Fin.succ 0 = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  have hb := Finsupp.le_degree (1 : Fin 5) (u.mapDomain Fin.succ)
  rw [hd] at hb
  rcases lt_or_eq_of_le hb with hlt | heq
  · right
    refine ⟨1, by simpa using hlt, ?_⟩
    intro j hj
    change j.val < 1 at hj
    have hj' : j = 0 := Fin.ext (by omega)
    subst j
    simpa using hz
  · left
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one] at hd
    change u.mapDomain Fin.succ 0 + (u.mapDomain Fin.succ 1 +
      (u.mapDomain Fin.succ 2 + (u.mapDomain Fin.succ 3 + u.mapDomain Fin.succ 4))) = 3 at hd
    have h2 : u.mapDomain Fin.succ 2 = 0 := by omega
    have h3 : u.mapDomain Fin.succ 3 = 0 := by omega
    have h4 : u.mapDomain Fin.succ 4 = 0 := by omega
    ext j
    fin_cases j <;> simp [Finsupp.single_apply, hz, heq, h2, h3, h4]

lemma component_mul (p q : Poly) {d : ℕ} (hq : q.IsHomogeneous d) :
    homogeneousComponent 3 (p * q) =
      if d ≤ 3 then homogeneousComponent (3-d) p * q else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    rw [homogeneousComponent_of_mem ((isHomogeneous_monomial r rfl).mul hq),
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)]
    split_ifs <;> first | rfl | omega | simp
  | add p p' hp hp' =>
    rw [add_mul, map_add, hp, hp']
    split_ifs <;> simp [add_mul]

noncomputable def smallSpan (f : Fin 4 → Poly) : Submodule ℚ Poly :=
  Submodule.span ℚ (Set.range (fun ij : Fin 3 × Fin 5 => X ij.2 * f ij.1.castSucc))

lemma degree_three_in_span (f : Fin 4 → Poly) (hf : ∀ i, (f i).IsHomogeneous (degrees i))
    {p : Poly} (hp : p ∈ Ideal.span (Set.range f)) :
    homogeneousComponent 3 p ∈ smallSpan f := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum, Fin.sum_univ_castSucc]
  have h3 : homogeneousComponent 3 (c 3 * f 3) = 0 := by
    rw [component_mul _ _ (hf 3)]
    simp [degrees]
  rw [show Fin.last 3 = (3 : Fin 4) from rfl, h3, add_zero]
  apply Submodule.sum_mem
  intro i _
  have hi : degrees i.castSucc = 2 := by
    exact if_neg (Fin.castSucc_ne_last i)
  rw [component_mul _ _ (hf i.castSucc), hi]
  simp only [Nat.reduceLeDiff, Nat.reduceSub, if_true]
  let L : Poly →ₗ[ℚ] Poly :=
    { toFun := fun p => p * f i.castSucc
      map_add' := fun _ _ => add_mul ..
      map_smul' := fun r p => by simp [smul_eq_C_mul, mul_assoc] }
  have hmem : homogeneousComponent 1 (c i.castSucc) ∈
      Submodule.span ℚ (Set.range (X : Fin 5 → Poly)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact homogeneousComponent_mem _ _
  have hmap : Submodule.map L (Submodule.span ℚ (Set.range (X : Fin 5 → Poly))) ≤
      smallSpan f := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨(i,j), rfl⟩
  exact hmap (Submodule.mem_map_of_mem hmem)

lemma lead_witness (f : Fin 4 → Poly) (hf : ∀ i, (f i).IsHomogeneous (degrees i))
    {a : Exponent 5} (hd : a.degree = 3)
    (ha : a ∈ initialExponents (Ideal.span (Set.range f))) :
    ∃ p ∈ smallSpan f, p.coeff a ≠ 0 ∧ ∀ c ∈ p.support, c = a ∨ lexLT c a := by
  obtain ⟨p, hp, b, hb, hlead, hba⟩ := ha
  let r := a - b
  let q := p * monomial r 1
  have hq : q ∈ Ideal.span (Set.range f) := Ideal.mul_mem_right _ _ hp
  have hsum : b + r = a := by dsimp [r]; exact add_tsub_cancel_of_le hba
  refine ⟨homogeneousComponent 3 q, degree_three_in_span f hf hq, ?_, ?_⟩
  · rw [coeff_homogeneousComponent, if_pos hd, ← hsum]
    change (p * monomial r 1).coeff (b + r) ≠ 0
    rwa [coeff_mul_monomial, mul_one, ← MvPolynomial.mem_support_iff]
  · intro c hc
    have hc' : q.coeff c ≠ 0 := by
      have hn := MvPolynomial.mem_support_iff.mp hc
      rw [coeff_homogeneousComponent] at hn
      split_ifs at hn <;> simpa using hn
    dsimp [q] at hc'
    rw [coeff_mul_monomial'] at hc'
    split_ifs at hc' with hr
    · have hcr : (c - r) + r = c := tsub_add_cancel_of_le hr
      rcases hlead _ (mem_support_iff.mpr (by simpa using hc')) with he | ⟨j,hj,hj'⟩
      · left
        rw [← hcr, he, hsum]
      · right
        rw [← hcr, ← hsum]
        exact ⟨j, by simpa using Nat.add_lt_add_right hj (r j),
          fun k hk => congrArg (· + r k) (hj' k hk)⟩
    · exact (hc' rfl).elim

lemma impossible (f : Fin 4 → Poly) (hf : ∀ i, (f i).IsHomogeneous (degrees i))
    (h : ∀ i, exponent i ∈ initialExponents (Ideal.span (Set.range f))) : False := by
  classical
  choose p hp hn hl using fun i => lead_witness f hf (exponent_degree i) (h i)
  have hli : LinearIndependent ℚ p := by
    rw [linearIndependent_iff']
    intro s a hs k hk
    by_contra hne
    let t := s.filter fun i => a i ≠ 0
    have ht : t.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk,hne⟩⟩
    let j := t.min' ht
    have hj := Finset.mem_filter.mp (t.min'_mem ht)
    have hh := congrArg (coeff (exponent j)) hs
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single j] at hh
    · exact (mul_ne_zero hj.2 (hn j)) (by simpa [coeff_smul] using hh)
    · intro i hi hij
      rw [coeff_smul, smul_eq_mul]
      by_cases ha : a i = 0
      · simp [ha]
      have hji : j < i := lt_of_le_of_ne
        (Finset.min'_le t i (Finset.mem_filter.mpr ⟨hi,ha⟩)) hij.symm
      have hv : (p i).coeff (exponent j) = 0 := by
        apply MvPolynomial.notMem_support_iff.mp
        intro hin
        rcases hl i _ hin with he | he
        · have := exponent_order hji
          rw [← he] at this
          exact lex_asymm this this
        · exact lex_asymm (exponent_order hji) he
      simp [hv]
    · exact fun h => (h hj.1).elim
  have hupper : Module.finrank ℚ (smallSpan f) ≤ 15 := by
    exact (finrank_range_le_card (R := ℚ)
      (fun ij : Fin 3 × Fin 5 => X ij.2 * f ij.1.castSucc)).trans (by simp)
  letI : Module.Finite ℚ (smallSpan f) := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  let v : Fin 16 → smallSpan f := fun i => ⟨p i, hp i⟩
  have hli' : LinearIndependent ℚ v := hli.of_comp (smallSpan f).subtype
  have hlower := hli'.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hlower
  omega

end OMA.P_arxiv_2501_17383_c2

open OMA.P_arxiv_2501_17383_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_17383_c2.main) := by
  intro h
  obtain ⟨P, hP, hall⟩ := h ℚ 5 4 (by decide) (by decide) (by decide) degrees
  have hex : ∃ a : Params → ℚ, eval a (P * obstruction) ≠ 0 := by
    by_contra! hz
    exact (mul_ne_zero hP obstruction_ne) (MvPolynomial.funext (by simpa using hz))
  obtain ⟨a, ha⟩ := hex
  rw [map_mul, mul_ne_zero_iff] at ha
  let f : Fin 4 → MvPolynomial (Fin 5) ℚ := fun i => map (eval a) (universal i)
  have hf (i : Fin 4) : (f i).IsHomogeneous (degrees i) :=
    (homogeneous_universal i).map _
  have hl := hall a f ha.1 hf (by intro z; simp [f, coeff_map, coeff_universal, z.2.property])


  let I := Ideal.span (Set.range f)
  let q := eliminate (f 0) (f 1) (f 2)
  have hq : q.IsHomogeneous 3 := homogeneous_eliminate (hf 0) (hf 1) (hf 2)
  have hqn : q.coeff headExp ≠ 0 := by
    change (eliminate (map (eval a) _) (map (eval a) _) (map (eval a) _)).coeff _ ≠ 0
    rw [eliminate_map, coeff_map]
    exact ha.2
  have hqi : rename Fin.succ q ∈ I :=
    eliminate_mem I (hf 0) (hf 1) (hf 2)
      Ideal.mem_span_range_self Ideal.mem_span_range_self Ideal.mem_span_range_self
  have hlast := resultant_lead q hq hqn I hqi
  apply impossible f hf
  intro i
  by_cases hi : i = 15
  · simpa [hi] using hlast
  · have hil : i < (15 : Fin 16) := by omega
    exact hl _ hlast _ ((exponent_degree 15).trans (exponent_degree i).symm) (exponent_order hil)

