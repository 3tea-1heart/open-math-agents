import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
# Weighted zero-flux determinant comparison for protected triangular cores

Credit: @nlhoahiep (problem), the merged reduction authors, @SirMacke's
public alternate source for identifying the prior Lieb–Loss result and
two elementary Hermitian connection lemmas, @yhay81 for the previously
merged four-cell analytic framework, @damred (this proof).
The genuine merged catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee
supplies explicitly credited triangular-grid and finite Coulson helpers.

The physical dual graph consists of protected elementary triangular cores
and their attached connected sectors. The exact finite F₂ triangle fill
of every original cycle furnishes the spanning-tree decomposition.
A weighted determinant induction allows arbitrary previous safe positive
diagonal loads and ordered nonnegative physical edge amplitudes, keeping
each recursive full core and all its actual terminal stars unloaded.
A genuinely positive-semidefinite outside Schur matrix is realized by
the selected sector's own two physical spokes and diagonal mass. All
three recursive sector replacements, rotations, and final phase alignment
are justified without requiring the recursive sectors to be catacondensed.
Coulson's finite spectral comparison gives Hückel-energy domination.

This registers the complete arbitrary edge-disjoint family proved by the weighted determinant induction above.
-/

/- Exact accepted private module BenzenoidOneInteriorSchurV1 b2a281347dca364a8a13cb8b9d76601bcdfb7f3b -/
section

namespace Astra2.BenzenoidOneInterior

open scoped Matrix ComplexOrder

/-- Exact general block determinant with the actual nonsingular inverse. -/
theorem det_sector_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (A : Matrix n n ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C A).det = D.det * (A - C*D⁻¹*B).det := by
  letI : Invertible D := hD.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

/-- The actual lower-right inverse block of a unit-diagonal bipartite block matrix. -/
theorem inverse_opposite_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : IsUnit (1-C*B : Matrix n n ℂ)) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ))⁻¹)
        (Sum.inr i) (Sum.inr j) = ((1-C*B : Matrix n n ℂ)⁻¹) i j := by
  letI : Invertible (1 : Matrix m m ℂ) := invertibleOne
  letI : Invertible (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) :=
    (show IsUnit (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) by simpa using h).invertible
  letI := Matrix.fromBlocks₁₁Invertible (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ)
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp [Matrix.invOf_eq_nonsing_inv]

/-- The Schur complement of I+i t times the physical bipartite adjacency. -/
lemma bipartite_schur_eq_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (t : ℝ) :
    (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) =
    1+t^2 • (Cᴴ*C) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (Complex.I*(t:ℂ))*(Complex.I*(t:ℂ)) = -((t^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2*(t:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [h,neg_smul,sub_neg_eq_add]
  rfl

theorem actual_internal_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℂ) (t : ℝ) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) ((Complex.I*(t:ℂ)) • C)
        ((Complex.I*(t:ℂ)) • Cᴴ) (1 : Matrix n n ℂ))⁻¹)
      (Sum.inr i) (Sum.inr j) =
    ((1+t^2 • (Cᴴ*C) : Matrix n n ℂ)⁻¹) i j := by
  have hS := bipartite_schur_eq_gram C t
  have hp : (t^2 • (Cᴴ*C)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t)
  have he : (1+t^2 • (Cᴴ*C) : Matrix n n ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hp
  have hu : IsUnit (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) := hS ▸ he.isUnit
  rw [inverse_opposite_block _ _ hu, hS]


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorContractionV1 9a6ce2d6e3a59a06dc5ab811dbb831eb786fed0a -/
section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

lemma scalar_contraction_bound (a c b : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hbc : b^2 ≤ a*c) (hcomp : b^2 ≤ (1-a)*(1-c)) :
    b ≤ 1/2 ∧ b^2 ≤ a ∧ b^2 ≤ c := by
  have hs : b^2 ≤ (1/2:ℝ)^2 := by
    by_cases h : a+c ≤ 1
    · have h' := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+a+c)
      nlinarith only [hbc,h',sq_nonneg (a-c)]
    · have hsum : (1-a)+(1-c) ≤ 1 := by linarith
      have h' := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ 1+(1-a)+(1-c))
      nlinarith only [hcomp,h',sq_nonneg ((1-a)-(1-c))]
  have hh : b ≤ 1/2 := by
    by_contra hn
    have hpos : 0 < (b-1/2)*(b+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs,hpos]
  exact ⟨hh,hbc.trans (by simpa using mul_le_mul_of_nonneg_left hc1 ha),
    hbc.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hc)⟩

lemma psd_two_offdiag_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ‖A 0 1‖^2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).2
  change (A 0 0).im = 0 at h0
  change (A 1 1).im = 0 at h1
  have hd : 0 ≤ A.det.re := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im,h0,h1,mul_zero,sub_zero] at hd
  have hn : ‖A 0 1‖^2 = (A 0 1).re^2 + (A 0 1).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hd,hn]

/-- Every positive contraction on two coordinates has effective off-diagonal
    modulus at most one half, and the two diagonal Cauchy bounds. -/
theorem psd_contraction_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    ‖A 0 1‖ ≤ 1/2 ∧ ‖A 0 1‖^2 ≤ (A 0 0).re ∧
      ‖A 0 1‖^2 ≤ (A 1 1).re := by
  have ha : 0 ≤ (A 0 0).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).1
  have hc : 0 ≤ (A 1 1).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).1
  have ha' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 0 0)).1
  have hc' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 1 1)).1
  have ha1 : (A 0 0).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using ha'
  have hc1 : (A 1 1).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using hc'
  have hcomp := psd_two_offdiag_bound (1-A) hB
  have hcomp' : ‖A 0 1‖^2 ≤ (1-(A 0 0).re)*(1-(A 1 1).re) := by
    simpa [Matrix.sub_apply,Matrix.one_apply] using hcomp
  exact scalar_contraction_bound _ _ _ ha hc (norm_nonneg _) ha1 hc1
    (psd_two_offdiag_bound A hA) hcomp'


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorGramContractionV3 72ff63c45625fdb82badb11b685a646c166f8b7f -/
section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

/-- The opposite-colour block of the internal inverse, expressed as a Gram
    resolvent, is positive and bounded above by the identity. -/
theorem gram_inverse_contraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef ∧
    (1-(1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef := by
  let X : Matrix n n ℂ := x • (Cᴴ*C)
  let G : Matrix n n ℂ := 1+X
  have hX : X.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul hx
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGG := Matrix.mul_nonsing_inv G hdet
  have hG'G := Matrix.nonsing_inv_mul G hdet
  have hX2 : (X*X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hQ : (X+X*X).PosSemidef := hX.add hX2
  have hc := hQ.conjTranspose_mul_mul_same G⁻¹
  rw [hGi.isHermitian.eq] at hc
  have hform : X+X*X=G*G-G := by
    unfold G
    noncomm_ring
  have he : G⁻¹*(X+X*X)*G⁻¹=1-G⁻¹ := by
    rw [hform,mul_sub,sub_mul,←mul_assoc G⁻¹ G G,hG'G,one_mul,hGG,one_mul]
  rw [he] at hc
  exact ⟨hGi,hc⟩

theorem general_contraction_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (u v : n) (huv : u≠v) :
    ‖P u v‖ ≤ 1/2 ∧ ‖P u v‖^2 ≤ (P u u).re ∧
      ‖P u v‖^2 ≤ (P v v).re := by
  let e : Fin 2 → n := ![u,v]
  have hP' : (P.submatrix e e).PosSemidef := hP.submatrix e
  have hQ' : (1-P.submatrix e e).PosSemidef := by
    have hh := hQ.submatrix e
    convert hh using 1
    ext i j
    simp only [Matrix.sub_apply,Matrix.submatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,e,huv,huv.symm]
  simpa [Matrix.submatrix_apply,e] using
    psd_contraction_two (P.submatrix e e) hP' hQ'


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorBipartiteV3 d39b92e8d8a4bd2cc86636e93c8a59896abe466c -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma reindex_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (e : n ≃ m) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹=A⁻¹.submatrix e e := by
  let B := A.submatrix e e
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit B.det := by
    unfold B
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  have he : B*(A⁻¹.submatrix e e)=1 := by
    unfold B
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hdet,Matrix.submatrix_one_equiv e]
  calc
    B⁻¹=B⁻¹*1 := by simp
    _=B⁻¹*(B*(A⁻¹.submatrix e e)) := by rw [he]
    _=A⁻¹.submatrix e e := Matrix.nonsing_inv_mul_cancel_left _ _ hdet'

def splitColor {ι : Type*} (color : ι → Bool) (s : Bool) :=
  Equiv.sumCompl (fun i=>color i≠s)

noncomputable def bipartiteBlock {ι : Type*} (color : ι → Bool) (s : Bool)
    (A : Matrix ι ι ℂ) :
    Matrix {i // color i≠s} {i // ¬color i≠s} ℂ := fun i j=>A i.val j.val

theorem bipartite_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).submatrix
      (splitColor color s) (splitColor color s) =
      Matrix.fromBlocks (1 : Matrix {i // color i≠s} {i // color i≠s} ℂ)
        ((Complex.I*(t:ℂ)) • bipartiteBlock color s A)
        ((Complex.I*(t:ℂ)) • (bipartiteBlock color s A)ᴴ)
        (1 : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ) := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have hc : color i.val=color j.val := by
      have hi := i.property
      have hj := j.property
      cases h₁ : color i.val <;> cases h₂ : color j.val <;> cases s <;> simp_all
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]
  · have hn : i.val≠j.val := by intro e; exact i.property (e.symm ▸ not_not.mp j.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,hn]
  · have hn : i.val≠j.val := by intro e; exact j.property (e ▸ not_not.mp i.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,Matrix.conjTranspose_apply,hn]
    exact Or.inl (hA.apply i.val j.val).symm
  · have hc : color i.val=color j.val :=
      (not_not.mp i.property).trans (not_not.mp j.property).symm
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]

theorem bipartite_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    0 < (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let C := bipartiteBlock color s A
  have hh : D.det=(1+t^2 • (Cᴴ*C) : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ).det := by
    rw [←Matrix.det_submatrix_equiv_self (splitColor color s) D]
    change (D.submatrix (splitColor color s) (splitColor color s)).det=_
    rw [show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
    rw [det_sector_schur _ _ _ _ isUnit_one,Matrix.det_one,one_mul,inv_one,Matrix.mul_one,bipartite_schur_eq_gram]
  rw [show (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det=D.det from rfl,hh]
  exact (Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t))).det_pos

theorem bipartite_same_color_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (u v : {i // ¬color i≠s}) :
    ((1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ)⁻¹) u.val v.val =
    ((1+t^2 • ((bipartiteBlock color s A)ᴴ*bipartiteBlock color s A) :
      Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ)⁻¹) u v := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (bipartite_det_positive A color s hA hz t)))
  have he : D⁻¹ u.val v.val =
      (D.submatrix (splitColor color s) (splitColor color s))⁻¹ (Sum.inr u) (Sum.inr v) := by
    rw [reindex_inverse D _ hD]
    rfl
  change D⁻¹ u.val v.val=_
  rw [he,show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
  exact actual_internal_inverse_block _ _ _ _


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidWeightedBipartiteNormalizeV2 4fd074bc57a966cc497f5fb607037715bdb2942b -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Positive diagonal weights introduced by eliminating an attached physical
component can be normalized by a real diagonal congruence. -/
noncomputable def fluxScale {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i=>(r i:ℂ))

noncomputable def fluxNormalize {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ) :
    Matrix ι ι ℂ := fun i j=>((r i:ℂ)⁻¹)*A i j*((r j:ℂ)⁻¹)

noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A

lemma fluxNormalize_hermitian {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (hA : A.IsHermitian) : (fluxNormalize A r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,fluxNormalize,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.star_def,hA.apply i j]
  ring

lemma fluxNormalize_same_color {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (color : ι → Bool) (hz : ∀ i j,color i=color j→A i j=0) :
    ∀ i j,color i=color j→fluxNormalize A r i j=0 := by
  intro i j h
  simp [fluxNormalize,hz i j h]

lemma fluxScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i≠0) :
    fluxScale r*fluxScale (fun i=>(r i)⁻¹)=1 ∧
    fluxScale (fun i=>(r i)⁻¹)*fluxScale r=1 := by
  constructor <;> ext i j <;> by_cases he : i=j <;> simp [fluxScale,Matrix.diagonal_mul,Matrix.one_apply, he,hr i,hr j]

theorem weightedShift_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,r i≠0) (t : ℝ) :
    weightedShift A r t=fluxScale r*(1+(Complex.I*(t:ℂ)) • fluxNormalize A r)*fluxScale r := by
  ext i j
  simp only [weightedShift,fluxScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,fluxNormalize,Matrix.one_apply,Matrix.diagonal_apply]
  have hi : (r i:ℂ)≠0 := by exact_mod_cast hr i
  have hj : (r j:ℂ)≠0 := by exact_mod_cast hr j
  have hi' : (r i:ℂ)*(r i:ℂ)⁻¹=1 := mul_inv_cancel₀ hi
  have hj' : (r j:ℂ)*(r j:ℂ)⁻¹=1 := mul_inv_cancel₀ hj
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl]
    push_cast
    calc
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i := rfl
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i*((r i:ℂ)*(r i:ℂ)⁻¹)^2 := by rw [hi']; ring
      _ = _ := by ring
  · simp only [if_neg h,zero_add]
    calc
      _ = Complex.I*(t:ℂ)*A i j*((r i:ℂ)*(r i:ℂ)⁻¹)*((r j:ℂ)*(r j:ℂ)⁻¹) := by rw [hi',hj'];ring
      _ = _ := by ring

theorem weightedShift_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    0<(weightedShift A r t).det := by
  have hp := bipartite_det_positive (fluxNormalize A r) color s
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t
  have hL : 0<(fluxScale r).det := by
    unfold fluxScale
    rw [Matrix.det_diagonal,←Complex.ofReal_prod]
    exact_mod_cast Finset.prod_pos (fun i _=>hr i)
  rw [weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t,Matrix.det_mul,Matrix.det_mul]
  exact mul_pos (mul_pos hL hp) hL

theorem weightedShift_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    (weightedShift A r t)⁻¹=fluxScale (fun i=>(r i)⁻¹)*
      (1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹*fluxScale (fun i=>(r i)⁻¹) := by
  let L := fluxScale r
  let J := fluxScale (fun i=>(r i)⁻¹)
  let N := (1+(Complex.I*(t:ℂ)) • fluxNormalize A r : Matrix ι ι ℂ)
  have hn : IsUnit N.det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (bipartite_det_positive (fluxNormalize A r) color s (fluxNormalize_hermitian A r hA)
      (fluxNormalize_same_color A r color hz) t))
  have hd : IsUnit (weightedShift A r t).det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (weightedShift_det_positive A r hr color s hA hz t))
  have hm : weightedShift A r t=L*N*L :=
    weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t
  have hlj : L*J=1 := (fluxScale_cancel r (fun i=>ne_of_gt (hr i))).1
  have hnn : N*N⁻¹=1 := Matrix.mul_nonsing_inv N hn
  have hright : weightedShift A r t*(J*N⁻¹*J)=1 := by
    rw [hm]
    calc
      _=L*(N*(L*J)*N⁻¹)*J := by noncomm_ring
      _=1 := by rw [hlj,mul_one,hnn,mul_one,hlj]
  calc
    _=(weightedShift A r t)⁻¹*1 := by simp
    _=(weightedShift A r t)⁻¹*(weightedShift A r t*(J*N⁻¹*J)) := by rw [hright]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidFiveToolsNarrowV2 d30e7f164c68087fe8ec714413999a0b65ec6b89 -/
section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]




end Astra2.BenzenoidFive

end


/- Exact accepted private module BenzenoidOneInteriorCoreV2 714d627505d2209aec600ace77cc12a74f4cebb2 -/
section

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorScalarGlueV1 93ab2dc87f067d61823b6f5544e89113b3aafc1f -/
section

namespace Astra2.BenzenoidOneInterior

/-- Schur sector data: the internal determinant, effective terminal diagonal
    increments, and rotated modulus of the terminal coupling. -/
structure SectorData where
  D : ℝ
  α : ℝ
  β : ℝ
  b : ℝ

def SectorData.Valid (x : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0 ≤ s.α ∧ 0 ≤ s.β ∧ 0 ≤ s.b ∧
  2*s.b ≤ x ∧ s.b^2 ≤ x*s.α ∧ s.b^2 ≤ x*s.β ∧ s.b^2 ≤ s.α*s.β

def SectorData.InvariantsLE (s t : SectorData) : Prop :=
  s.D ≤ t.D ∧ s.D*s.α ≤ t.D*t.α ∧ s.D*s.β ≤ t.D*t.β ∧
  s.D*(s.α*s.β-s.b^2) ≤ t.D*(t.α*t.β-t.b^2) ∧ s.D*s.b ≤ t.D*t.b

noncomputable def gluedScore (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ) : ℝ :=
  s.D*t.D*u.D *
    coreDet x (1+x+s.α+u.β) (1+x+s.β+t.α) (1+x+t.β+u.α)
      s.b t.b u.b φ ψ χ

theorem gluedScore_align (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ)
    (hx : 0 ≤ x) (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x) :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s t u 0 0 0 := by
  obtain ⟨hDs,has,hbs,hss,hhalf,_,_,_⟩ := hs
  obtain ⟨hDt,hat,hbt,hst,_,_,htc,_⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,_,huc,_,_⟩ := hu
  have hc : x+2*t.b*u.b ≤ x*((1+x+t.β+u.α)-x) := by
    nlinarith only [htc,huc,sq_nonneg (t.b-u.b)]
  have he := core_align_quantitative x (1+x+s.α+u.β) (1+x+s.β+t.α)
    (1+x+t.β+u.α) s.b t.b u.b φ ψ χ hx hss hst hsu
      (by linarith) (by linarith) (by linarith) hhalf hc
  have ha := rgap_nonneg φ
  have hb := rgap_nonneg ψ
  have hχ := rgap_nonneg χ
  have hnon : 0 ≤ 2*(x*s.b*rgap φ+
    x*t.b*((1+x+s.α+u.β)-x)*rgap ψ+
    x*u.b*((1+x+s.β+t.α)-x)*rgap χ) := by
    have h₁ : 0≤(1+x+s.α+u.β)-x := by linarith
    have h₂ : 0≤(1+x+s.β+t.α)-x := by linarith
    positivity
  have hdet := sub_nonneg.mp (hnon.trans he)
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

noncomputable def outsideDet (x a b c d r s : ℝ) : ℝ :=
  (Matrix.det (!![1+x+a,x,x-r; x,1+x+b,x-s; x-r,x-s,1+x+c+d] :
    Matrix (Fin 3) (Fin 3) ℝ))

/-- The actual outside Schur determinant is strictly positive even with one
    entire sector's terminal correction omitted. This is a polynomial proof,
    using the two remaining sector positive-compression inequalities. -/
lemma outsideDet_pos (x a b c d r s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : r^2≤a*d) (hS : s^2≤b*c) :
    0 < outsideDet x a b c d r s := by
  have hform : outsideDet x a b c d r s =
    (1+a)*(1+b)+(1+a)*c+(1+b)*d+(1+a)*(b*c-s^2)+(1+b)*(a*d-r^2) +
      x*(a*b+a*c+(a*d-r^2)+2*a*s+2*a+(b*c-s^2)+b*d+2*b*r+2*b+
        2*c+2*d+2*r*s+2*r+2*s+3) := by
    simp [outsideDet,Matrix.det_fin_three]
    ring
  rw [hform]
  have hR' := sub_nonneg.mpr hR
  have hS' := sub_nonneg.mpr hS
  positivity

lemma aligned_core_is_det (x d₁ d₂ d₃ b₁ b₂ b₃ : ℝ) :
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 =
      Matrix.det (!![d₁,x-b₁,x-b₃; x-b₁,d₂,x-b₂; x-b₃,x-b₂,d₃] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [coreDet,Matrix.det_fin_three]
  ring

lemma two_by_two_coefficient (x d e q : ℝ) (hx : 0 ≤ x)
    (hd : x ≤ d) (he : x ≤ e) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ d*e-q^2 := by
  have h₁ : 0 ≤ (d-x)*e := mul_nonneg (sub_nonneg.mpr hd) (hx.trans he)
  have h₂ : 0 ≤ x*(e-x) := mul_nonneg hx (sub_nonneg.mpr he)
  have h₃ : 0 ≤ (x-q)*(x+q) := mul_nonneg (sub_nonneg.mpr hqq) (add_nonneg hx hq)
  nlinarith only [h₁,h₂,h₃]

/-- After effective alignment the five physically meaningful invariant
    comparisons suffice for replacing one actual sector. -/
theorem gluedScore_replace_first (x : ℝ) (s s' t u : SectorData)
    (hx : 0 ≤ x) (ht : t.Valid x) (hu : u.Valid x) (hle : s.InvariantsLE s') :
    gluedScore x s t u 0 0 0 ≤ gluedScore x s' t u 0 0 0 := by
  obtain ⟨hDt,hat,hbt,hst,hht,_,_,hct⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,hhu,_,_,hcu⟩ := hu
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  let da := 1+x+u.β
  let db := 1+x+t.α
  let dc := 1+x+t.β+u.α
  let p := x-u.b
  let q := x-t.b
  let K := outsideDet x u.β t.α t.β u.α u.b t.b
  have hk : 0 ≤ K := (outsideDet_pos x u.β t.α t.β u.α u.b t.b hx hbu hat hbt hau hsu hst
    (by simpa [mul_comm] using hcu) hct).le
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ x := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ x := by dsimp [q]; linarith
  have hda : x ≤ da := by dsimp [da]; linarith
  have hdb : x ≤ db := by dsimp [db]; linarith
  have hdc : x ≤ dc := by dsimp [dc]; linarith
  let A := db*dc-q^2
  let B := da*dc-p^2
  let C := 2*(x*dc-p*q)
  have hA0 : 0 ≤ A := two_by_two_coefficient _ _ _ _ hx hdb hdc hq0 hq1
  have hB0 : 0 ≤ B := two_by_two_coefficient _ _ _ _ hx hda hdc hp0 hp1
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num)
    (core_glue_nonnegative_coefficient _ _ _ _ hx hdc hp0 hp1 hq0 hq1)
  have hc0 : 0 ≤ dc := hx.trans hdc
  have he (v : SectorData) : gluedScore x v t u 0 0 0 =
      (t.D*u.D)*(K*v.D+A*(v.D*v.α)+B*(v.D*v.β)+
        dc*(v.D*(v.α*v.β-v.b^2))+C*(v.D*v.b)) := by
    unfold gluedScore
    rw [aligned_core_is_det]
    have hdet := core_glue_det x da db dc p q v.α v.β v.b
    unfold da db dc p q at hdet
    rw [show 1+x+v.α+u.β=1+x+u.β+v.α by ring] 
    rw [show 1+x+v.β+t.α=1+x+t.α+v.β by ring]
    rw [hdet]
    unfold K A B C da db dc p q outsideDet
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDt.le hDu.le)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hk) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hc0))
    (mul_le_mul_of_nonneg_left hC hC0)

lemma gluedScore_rotate (x : ℝ) (s t u : SectorData) :
    gluedScore x s t u 0 0 0=gluedScore x t u s 0 0 0 := by
  simp [gluedScore,coreDet]
  ring

theorem three_sector_invariant_comparison (x : ℝ) (s s' t t' u u' : SectorData)
    (φ ψ χ : ℝ) (hx : 0 ≤ x)
    (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x)
    (hs' : s'.Valid x) (ht' : t'.Valid x) (hu' : u'.Valid x)
    (hss : s.InvariantsLE s') (htt : t.InvariantsLE t') (huu : u.InvariantsLE u') :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s' t' u' 0 0 0 := by
  calc
    _ ≤ gluedScore x s t u 0 0 0 := gluedScore_align x s t u φ ψ χ hx hs ht hu
    _ ≤ gluedScore x s' t u 0 0 0 := gluedScore_replace_first x s s' t u hx ht hu hss
    _ = gluedScore x t u s' 0 0 0 := gluedScore_rotate x s' t u
    _ ≤ gluedScore x t' u s' 0 0 0 := gluedScore_replace_first x t t' u s' hx hu hs' htt
    _ = gluedScore x u s' t' 0 0 0 := gluedScore_rotate x t' u s'
    _ ≤ gluedScore x u' s' t' 0 0 0 := gluedScore_replace_first x u u' s' t' hx hs' ht' huu
    _ = _ := gluedScore_rotate x u' s' t'


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorCouplingV1 32d32d5c2e73048edf10f56f4a466bb2eb31b06f -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

noncomputable def terminalCouplingB {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix ι (Fin 2) ℂ :=
  fun i j=>if i=e j then Complex.I*(t:ℂ)*z j else 0

noncomputable def terminalCouplingC {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix (Fin 2) ι ℂ :=
  fun i j=>if j=e i then Complex.I*(t:ℂ)*star (z i) else 0

noncomputable def effectiveSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(terminalCouplingC e z t*D⁻¹*terminalCouplingB e z t)

lemma terminalCoupling_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (P : Matrix ι ι ℂ) (t : ℝ)
    (i j : Fin 2) :
    (terminalCouplingC e z t*P*terminalCouplingB e z t) i j =
      -((t^2:ℝ):ℂ)*star (z i)*P (e i) (e j)*z j := by
  classical
  have he (k : ι) : (terminalCouplingC e z t*P) i k =
      Complex.I*(t:ℂ)*star (z i)*P (e i) k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [terminalCouplingC]
    · intro a _ hne; simp [terminalCouplingC,hne]
    · simp
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [he]
    simp only [terminalCouplingB,if_pos rfl]
    push_cast
    calc
      _=Complex.I^2*(t:ℂ)^2*star (z i)*P (e i) (e j)*z j := by ring
      _=_ := by rw [Complex.I_sq]; ring
  · intro a _ hne; simp [terminalCouplingB,hne]
  · simp

lemma effectiveSector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) (i j : Fin 2) :
    effectiveSector e z D t i j =
      ((t^2:ℝ):ℂ)*star (z i)*D⁻¹ (e i) (e j)*z j := by
  rw [effectiveSector,Matrix.neg_apply,terminalCoupling_product]
  ring

noncomputable def gramSector (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j=>(x:ℂ)*star (z i)*P i j*z j

lemma gramSector_posSemidef (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (x : ℝ) (hx : 0 ≤ x) (hP : P.PosSemidef) :
    (gramSector P z x).PosSemidef := by
  let U := Matrix.diagonal z
  have h := (hP.conjTranspose_mul_mul_same U).smul hx
  convert h using 1
  ext i j
  simp [gramSector,U,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

lemma gramSector_diag (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hz : ∀ i,‖z i‖=1) (i : Fin 2) : gramSector P z x i i=(x:ℂ)*P i i := by
  have h : star (z i)*z i=1 := by
    apply Complex.ext
    · simp [Complex.star_def,Complex.mul_re,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    · simp [Complex.star_def,Complex.mul_im]; ring
  unfold gramSector
  calc
    _=(x:ℂ)*P i i*(star (z i)*z i) := by ring
    _=_ := by rw [h,mul_one]

lemma gramSector_norm (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i,‖z i‖=1) (i j : Fin 2) :
    ‖gramSector P z x i j‖=x*‖P i j‖ := by
  simp [gramSector,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hz]

noncomputable def dataOf (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : SectorData :=
  ⟨d,(S 0 0).re,(S 1 1).re,‖S 0 1‖⟩

theorem gramSector_dataValid (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 < d) (hz : ∀ i,‖z i‖=1)
    (hP : P.PosSemidef) (hQ : (1-P).PosSemidef) :
    (dataOf d (gramSector P z x)).Valid x := by
  have h := psd_contraction_two P hP hQ
  have hS := gramSector_posSemidef P z x hx hP
  have hS0 : 0 ≤ (gramSector P z x 0 0).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 0 0)).1
  have hS1 : 0 ≤ (gramSector P z x 1 1).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 1 1)).1
  change 0<d ∧ _ 
  refine ⟨hd,hS0,hS1,norm_nonneg _,?_,?_,?_,psd_two_offdiag_bound _ hS⟩
  · change 2*‖gramSector P z x 0 1‖≤x
    rw [gramSector_norm P z x hx hz]
    have hn := mul_le_mul_of_nonneg_left h.1 hx
    linarith
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 0 0).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg x)]
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 1 1).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg x)]


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidWeightedSectorContractionV2 d78b6251e2f1f2375c9668eac8820f673dcc754e -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- A real coordinate contraction preserves the positive-contraction
interval; this handles added diagonal load from another region. -/
theorem diagonal_scale_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (r : ι → ℝ) (hr : ∀ i,1≤r i) :
    (fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef ∧
    (1-fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef := by
  let J := fluxScale (fun i=>(r i)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have h1 := hP.conjTranspose_mul_mul_same J
  rw [hj] at h1
  have h2 := hQ.conjTranspose_mul_mul_same J
  rw [hj] at h2
  have h3 : (1-J*J).PosSemidef := by
    have H : 1-J*J=Matrix.diagonal (fun i=>((1-(r i)⁻¹^2:ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,pow_two]
      · simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,h]
    rw [H]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp : 0≤(r i)⁻¹ := inv_nonneg.mpr (by linarith [hr i])
    have hle : (r i)⁻¹≤1 := (inv_le_one₀ (by linarith [hr i])).mpr (hr i)
    change (0:ℂ)≤((1-(r i)⁻¹^2:ℝ):ℂ)
    exact_mod_cast (show 0≤1-(r i)⁻¹^2 by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hle),hle])
  refine ⟨h1,?_⟩
  have he : 1-J*P*J=(1-J*J)+J*(1-P)*J := by noncomm_ring
  rw [he]
  exact h3.add h2

theorem weighted_same_color_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef ∧
    (1-(weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  have hQ : (1-G.submatrix e e).PosSemidef := by
    have h := hG.2.submatrix e
    convert h using 1
    ext j k
    simp [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,G]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      fluxScale (fun j=>(r (e j).val)⁻¹)*(G.submatrix e e)*fluxScale (fun j=>(r (e j).val)⁻¹) := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  exact diagonal_scale_contraction _ hP hQ _ (fun j=>hr (e j).val)

/-- The weighted internal sector still obeys exactly the same two-terminal
validity cone used in the full one-interior and adjacent-two proofs. -/
theorem weighted_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e)
    (z : Fin 2 → ℂ) (hz' : ∀ j,‖z j‖=1) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef ∧
    (dataOf (weightedShift A r t).det.re
      (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t)).Valid (t^2) := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_contraction A r hr color s hA hz t e he
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hD := weightedShift_det_positive A r (fun i=>by linarith [hr i]) color s hA hz t
  rw [heq]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) (RCLike.pos_iff.mp hD).1 hz' hP.1 hP.2⟩

end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorFillBaseV1 f9e220680671264b5a1709e98c365283410029f7 -/
section

/-!
Public merged catacondensed H2 helper prefix, exact adapted namespace. Blob da5a685f45c503ac9cbaecb17279c101bb1cbfee; original credits retained. Direct standalone catacondensed H2 proof. Mathematical prior result: E. H. Lieb and M. Loss, Fluxes, Laplacians and Kasteleyn's theorem (1993), Theorem 5.1. Credit original problem @nlhoahiep; merged reduction authors; @SirMacke's pinned public alternate source for identifying the prior result and the two elementary Hermitian connection lemmas. The independent proof below uses exact F₂ triangular-grid filling and integration, induced tree counting, the Leibniz determinant bound, and an elementary derivative-based finite Coulson comparison. No dependence on any unmerged reduction.
-/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section

open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]

lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]

theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]

lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity


open Finset
open scoped BigOperators
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
open FluxParity
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  obtain ⟨B,hB⟩ := (H.image Prod.snd).bddBelow
  obtain ⟨A,hA⟩ := (H.image Prod.fst).bddAbove
  refine ⟨B,A,?_,?_⟩
  · intro a b hb h
    exact (not_le_of_gt hb) (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd h)))
  · intro a b ha h
    exact (not_le_of_gt ha) (hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst h)))


end FluxHex
end
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorFillCutV1 534705c33c16f0187cdf777feabc0532e197c4a5 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorDualCycleV1 cfbe9865e1d3f4983ebf80001fab319dcc4e0254 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel

theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorDualTreeV1 51849b080a9d09522296aa92d79da302d6e2c1fa -/
section

namespace Astra2.BenzenoidOneInterior.Geometry

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- If every cycle contains one fixed edge and that edge is not a bridge,
    deleting it gives a tree. -/
theorem mandatory_edge_tree {V : Type*} (G : SimpleGraph V) (x y : V)
    (hconn : G.Connected) (hnb : ¬ G.IsBridge s(x,y))
    (hcy : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.toSubgraph.Adj x y) :
    (G.deleteEdges {s(x,y)}).IsTree := by
  refine ⟨hconn.connected_delete_edge_of_not_isBridge hnb, ?_⟩
  intro u p hp
  have hle : G.deleteEdges {s(x,y)} ≤ G := SimpleGraph.deleteEdges_le _
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h => h)).mpr hp
  have h := hcy u (p.mapLe hle) hp'
  have ha := (SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp h
  have hd := p.toSubgraph.adj_sub ha
  exact (SimpleGraph.deleteEdges_adj.mp hd).2 (Set.mem_singleton _)

namespace FluxHex

/-- The diagonal endpoints of the unique complete triangular face are
    connected via its third cell even after their shared edge is deleted. -/
theorem unique_triangle_delete_diag_tree (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s) ⊆ H)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a,b,s))
    (x y : ↑(H : Set Cell)) (hx : x.val=(a+1,b)) (hy : y.val=(a,b+1)) :
    ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).IsTree := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let c : Cell := if s then (a,b) else (a+1,b+1)
  have hc : c ∈ H := by apply htri; cases s <;> simp [c,cellsOf]
  let z : ↑(H : Set Cell) := ⟨c,hc⟩
  have hz : z.val=c := rfl
  have hxz : G.Adj x z := by
    change cellGraph.Adj x.val z.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzy : G.Adj z y := by
    change cellGraph.Adj z.val y.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hxy : x≠y := by
    intro e
    have := congrArg Subtype.val e
    rw [hx,hy] at this
    simp [Prod.mk.injEq] at this
  have hnb : ¬ G.IsBridge s(x,y) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    have h₁ : (G.deleteEdges {s(x,y)}).Adj x z := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hzy.ne h.2) (fun h => hxy h.1)
    have h₂ : (G.deleteEdges {s(x,y)}).Adj z y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hzy,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxz.ne h.1.symm) (fun h => hxy h.2.symm)
    exact h₁.reachable.trans h₂.reachable
  apply mandatory_edge_tree G x y hB.2.1 hnb
  intro u p hp
  have he := every_dual_cycle_contains_unique_diagonal H hB a b s huniq p hp
  rw [←hx,←hy,SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at he
  obtain ⟨u',v',hh,hu,hv⟩ := he
  have eu : u'=x := Subtype.ext hu
  have ev : v'=y := Subtype.ext hv
  rwa [eu,ev] at hh


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorLeafV5 c81f7e9a09c345d28b02f7d3617dff0e39e3a69e -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite unicyclic graph with a distinguished triangle
    has a leaf outside that triangle unless the triangle is the entire graph. -/
theorem triangle_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V)
    (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hproper : ∃ w : V, w ∉ ({x,y,z} : Finset V)) :
    ∃ w : V, w ∉ ({x,y,z} : Finset V) ∧ G.degree w=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2 ≤ G.degree u := by
    have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa using ha
      · simpa using hb
    have h := Finset.card_le_card hsub
    simpa [hab,G.card_neighborFinset_eq_degree] using h
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3 ≤ G.degree u := by
    have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa using ha
      · simpa using hb
      · simpa using hc
    have h := Finset.card_le_card hsub
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using h
  by_contra hn
  push_neg at hn
  have hle (u : V) : 2 ≤ G.degree u := by
    by_cases h : u∈({x,y,z}:Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact two hxy hzx.symm hyz.ne
      · exact two hyz hxy.symm hzx.ne
      · exact two hzx hyz.symm hxy.ne
    · have hp := hconn.preconnected.degree_pos_of_nontrivial u
      have hh := hn u h
      omega
  have htotal : (∑ u : V, (2:ℕ)) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [Nat.mul_comm]
  have hdeg (u : V) : G.degree u=2 :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hle v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈({x,y,z}:Finset V)) :
      v∈({x,y,z}:Finset V) := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [e])
    have hvy : v≠y := fun e => hv (by simp [e])
    have hvz : v≠z := fun e => hv (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · have h := three hxy hzx.symm h hyz.ne hvy.symm hvz.symm
      rw [hdeg] at h; omega
    · have h := three hyz hxy.symm h hzx.ne hvz.symm hvx.symm
      rw [hdeg] at h; omega
    · have h := three hzx hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at h; omega
  obtain ⟨w,hw⟩ := hproper
  let f : V → Prop := fun u => u∈({x,y,z}:Finset V)
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x w
  have hfw : f w := he ▸ (show f x by simp [f])
  exact hw hfw

namespace FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem triple_subset_iff (H : Finset Cell) (v : Vertex) :
    cellsOf v ⊆ H ↔ v∈verts H ∧ (cellsOf v∩H).card=3 := by
  constructor
  · intro hs
    have he : cellsOf v∩H=cellsOf v := Finset.inter_eq_left.mpr hs
    have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
    obtain ⟨c,hc⟩ := hnon
    exact ⟨(vert_iff H v).mpr ⟨c,hs hc,hc⟩,by rw [he,cells_card]⟩
  · rintro ⟨hv,hc⟩
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hc,cells_card]

theorem unique_triple_subset (H : Finset Cell)
    (h : ((verts H).filter fun v => (cellsOf v∩H).card=3).card=1) :
    ∃ v : Vertex, cellsOf v⊆H ∧ ∀ w : Vertex, cellsOf w⊆H → w=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  have hvm : v∈(verts H).filter (fun w => (cellsOf w∩H).card=3) := by rw [hv];simp
  refine ⟨v,(triple_subset_iff _ _).mpr (Finset.mem_filter.mp hvm),?_⟩
  intro w hw
  have hm : w ∈ (verts H).filter (fun w => (cellsOf w∩H).card=3) := by
    rw [Finset.mem_filter]
    exact (triple_subset_iff H w).mp hw
  rw [hv,Finset.mem_singleton] at hm
  exact hm


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorPhysicalLeafV5 3591910dfa89c187d32a1c8159b42641db74442f -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Every larger physical benzenoid with one complete triangle has a genuine
    dual leaf not in that triangle. -/
theorem one_interior_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (hproper : ∃ w∈H, w∉cellsOf (a,b,s)) :
    ∃ u : ↑(H : Set Cell), u.val∉cellsOf (a,b,s) ∧
      (cellGraph.induce (H : Set Cell)).degree u=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let x : ↑(H : Set Cell) := ⟨(a+1,b),htri (by cases s <;> simp [cellsOf])⟩
  let y : ↑(H : Set Cell) := ⟨(a,b+1),htri (by cases s <;> simp [cellsOf])⟩
  let c : Cell := if s then (a,b) else (a+1,b+1)
  let z : ↑(H : Set Cell) := ⟨c,htri (by cases s <;> simp [c,cellsOf])⟩
  have hx : x.val=(a+1,b) := rfl
  have hy : y.val=(a,b+1) := rfl
  have hz : z.val=c := rfl
  have hxy : G.Adj x y := by
    change cellGraph.Adj x.val y.val
    rw [hx,hy]
    apply (grid_neighbors ..).mpr
    right; right; right; right; right
    congr <;> omega
  have hyz : G.Adj y z := by
    change cellGraph.Adj y.val z.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzx : G.Adj z x := by
    change cellGraph.Adj z.val x.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have tree := unique_triangle_delete_diag_tree H hB a b s htri huniq x y hx hy
  have hmem : s(x,y) ∈ G.edgeFinset := by
    simpa using hxy
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have hcd : (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = Nat.card ↑(H : Set Cell) := by
    simpa only [Nat.card_coe_set_eq] using hcard
  rw [SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hxy)] at hcd
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell) := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    exact hcd
  have hcore (v : ↑(H : Set Cell)) :
      v∈({x,y,z}:Finset ↑(H : Set Cell)) ↔ v.val∈cellsOf (a,b,s) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,hx,hy,hz]
    cases s <;> simp [c,cellsOf] <;> tauto
  obtain ⟨w,hw,hwo⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  have hnoncore : w'∉({x,y,z}:Finset ↑(H : Set Cell)) :=
    fun h => hwo ((hcore w').mp h)
  obtain ⟨u,hu,hd⟩ := triangle_outside_leaf G hB.2.1 hgcard x y z hxy hyz hzx
    ⟨w',hnoncore⟩
  exact ⟨u,fun h => hu ((hcore u).mpr h),hd⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorEraseLeafV3 643a25b3f8e3c3cf7ba37ca175e07a90520d80de -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Deleting a genuine leaf cell preserves both adjacently connected region
    and connected empty-cell complement. This is general, not a finite test. -/
theorem benzenoid_erase_dual_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u : ↑(H : Set Cell)) (hdeg : (cellGraph.induce (H : Set Cell)).degree u=1) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  change G.degree u=1 at hdeg
  obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let T := H.erase u.val
  have hwT : w.val∈T := by
    refine Finset.mem_erase.mpr ⟨?_,w.property⟩
    intro e
    exact hw.ne (Subtype.ext e.symm)
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : G.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hB.2.1.induce_compl_singleton_of_degree_eq_one hdeg).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
        let l' : ↑(H:Set Cell) := ⟨l,hL⟩
        have hR' : G.Adj u r' := hr
        have hL' : G.Adj u l' := hl
        have e : r=l := congrArg Subtype.val ((hunique r' hR').trans (hunique l' hL').symm)
        unfold r l at e
        have := (Prod.mk.inj e).1
        omega
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (T:Set Cell)ᶜ = (H:Set Cell)ᶜ ∪ {u.val} := by
    ext d
    change d∉H.erase u.val ↔ d∉H ∨ d=u.val
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u.val}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (T:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  exact ⟨⟨w.val,hwT⟩,hConnT,hC⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorGraftOrderV3 5adf698572de2f6cdff058dc5dda9c35d93c775a -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)

/-- The arbitrary-size physical one-interior-vertex geometry is a genuine
    triangle core followed by successive single-edge grafts. -/
theorem one_interior_graft_order (H : Finset Cell) (a b : ℤ) (s : Bool)
    (hB : IsBenzenoid H)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    GraftedCells (cellsOf (a,b,s)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=cellsOf (a,b,s)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉cellsOf (a,b,s) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn htri)
      obtain ⟨u,hu,hdeg⟩ := one_interior_physical_leaf H hB a b s htri huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have htriS : cellsOf (a,b,s)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hu (e ▸ hw),htri hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=(a,b,s) :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS htriS huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv,hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hv.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

/-- The actual registered predicate with exactly one triple vertex produces
    a concrete triangular core/graft history. -/
theorem one_interior_graft_of_card (H : Finset Cell) (hB : IsBenzenoid H)
    (h : ((verts H).filter fun w => (cellsOf w∩H).card=3).card=1) :
    ∃ a b : ℤ, ∃ s : Bool, GraftedCells (cellsOf (a,b,s)) H := by
  obtain ⟨⟨a,b,s⟩,htri,huniq⟩ := unique_triple_subset H h
  exact ⟨a,b,s,one_interior_graft_order H a b s hB htri huniq⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorSectorPartitionV2 f43775bddddfc5a02eac1922a3fd4d74da17b301 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma core_subset_of_grafted {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft (core : Fin 3 → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartition core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorSectorVerticesV1 29fd4d985635ac094b4c1e53b40418f7224b7ef2 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorActualPartitionV1 8ae96867a58a11edb71e6275821eb7a4ecadcbbd -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

lemma coreCells_image (a b : ℤ) (s : Bool) :
    Finset.univ.image (coreCells a b s)=cellsOf (a,b,s) := by
  classical
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> cases s <;> simp [coreCells,cellsOf]
  · intro hc
    cases s
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

lemma coreCells_injective (a b : ℤ) (s : Bool) : Function.Injective (coreCells a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,Prod.mk.injEq] <;> omega

lemma coreCells_adj (a b : ℤ) (s : Bool) (i j : Fin 3) (hne : i≠j) :
    cellGraph.Adj (coreCells a b s i) (coreCells a b s j) := by
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega

theorem actual_one_interior_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    Nonempty (SectorPartition (coreCells a b s) H) := by
  have g := one_interior_graft_order H a b s hB htri huniq
  rw [←coreCells_image] at g
  exact sector_partition_of_graft _ (coreCells_injective a b s) H g

/-- No genuine sector contains a triple vertex: the unique original triple
    requires all three distinct core cells, in different sectors. -/
theorem actual_sector_no_triple (H : Finset Cell) (a b : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ∀ v∈verts (p.part i), (cellsOf v∩p.part i).card≤2 := by
  intro v hv
  by_contra hn
  have hcard : (cellsOf v∩p.part i).card=3 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left :
      cellsOf v∩p.part i⊆cellsOf v)
    rw [cells_card] at hc
    omega
  have he : cellsOf v∩p.part i=cellsOf v := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hcard,cells_card]
  have hsub : cellsOf v⊆p.part i := Finset.inter_eq_left.mp he
  have hv0 := huniq v (fun c hc => (p.cover c).mpr ⟨i,hsub hc⟩)
  obtain ⟨j,hji⟩ := exists_ne i
  have hcore : coreCells a b s j∈cellsOf v := by
    rw [hv0,←coreCells_image]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have hj : coreCells a b s j∈p.part j :=
    core_subset_of_grafted (p.graft j) (by simp)
  exact Finset.disjoint_left.mp (p.disj i j hji.symm) (hsub hcore) hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorTerminalsV1 352b15ef41f819230cf579c8f33f97a6efc61e9d -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Terminal k lies on exactly the two core hexagons other than k. -/
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

/-- The noncentral neighbor of terminal k in the i-th core cell.
    Diagonal entries are immaterial and never used. -/
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [terminal,Prod.mk.injEq] <;> omega

lemma terminal_color (a b : ℤ) (s : Bool) (k : Fin 3) : (terminal a b s k).2.2 = !s := by
  fin_cases k <;> cases s <;> rfl

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  fin_cases k <;> cases s <;> simp [terminal,Prod.mk.injEq]

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  ext u
  rcases u with ⟨x,y,t⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> cases s <;> cases t <;>
    simp_all [coreCells,terminal,corners,Prod.mk.injEq] <;> omega

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  fin_cases i <;> fin_cases k <;> cases s <;>
    simp [coreCells,terminal,corners,Prod.mk.injEq] <;> omega

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  fin_cases i <;> cases s <;> simp [coreCells,corners,Prod.mk.injEq] <;> omega

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  rcases v with ⟨x,y,t⟩
  fin_cases i <;> cases s <;> cases t <;>
    simp [edge_singleton_lace_iff,lace_up,lace_down,coreCells,terminal,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  rcases v with ⟨x,y,t⟩
  fin_cases i <;> fin_cases k <;> cases s <;> cases t <;>
    simp_all [edge_singleton_lace_iff,lace_up,lace_down,coreCells,terminal,terminalNext,cellsOf,
      Prod.mk.injEq] <;> omega

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  fin_cases i <;> fin_cases k <;> cases s <;> simp_all [terminalNext,Prod.mk.injEq]

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> cases s <;> simp [terminalNext,terminal,Prod.mk.injEq]

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> cases s <;>
    simp_all [terminalNext,Prod.mk.injEq] <;> omega


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorSectorIncidenceV1 98f48842e252cd38a5cec93a62552c787fc23d73 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorPeelBranchV2 45859203b64d5de6ce9936955eae4adabf4af1a8 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma grafted_core_subset {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_branch (r : Cell) (A E : Finset Cell)
    (hg : GraftedCells {r} A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c≠r → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (insert r E) := by
  classical
  induction hg with
  | base => simpa [Finset.singleton_union] using hB
  | add S c hg hc hneighbor ih =>
    have hroot : r∈S := grafted_core_subset hg (by simp)
    have hcr : c≠r := by
      intro e
      exact hc (by simpa [e] using hroot)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c≠r → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorEraseTipV1 286c1e58807fec5ea18ecc8f86df90977e1b29e3 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma erase_if_conn_and_outside (H : Finset Cell) (hB : IsBenzenoid H)
    (u : Cell) (hConn : (cellGraph.induce (H.erase u : Set Cell)).Connected)
    (houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u c) :
    IsBenzenoid (H.erase u) := by
  classical
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (H.erase u : Set Cell)ᶜ = (H : Set Cell)ᶜ ∪ {u} := by
    ext d
    change d∉H.erase u ↔ d∉H ∨ d=u
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (H.erase u:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  obtain ⟨v⟩ := hConn.nonempty
  exact ⟨⟨v.val,v.property⟩,hConn,hC⟩

/-- A triangle tip with exactly the two other triangle vertices as its cell
    neighbors can be removed, retaining the registered physical benzenoid. -/
theorem benzenoid_erase_triangle_tip (H : Finset Cell) (hB : IsBenzenoid H)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj]
    (u v w : ↑(H : Set Cell))
    (huv : (cellGraph.induce (H : Set Cell)).Adj u v)
    (hvw : (cellGraph.induce (H : Set Cell)).Adj v w)
    (hwu : (cellGraph.induce (H : Set Cell)).Adj w u)
    (honly : ∀ j, (cellGraph.induce (H : Set Cell)).Adj u j → j=v ∨ j=w) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let K := G.deleteEdges {s(u,v)}
  have hle : K≤G := SimpleGraph.deleteEdges_le _
  have huwK : K.Adj u w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hwu.symm,?_⟩
    simp [Sym2.eq_iff,huv.ne,hvw.ne.symm]
  have hwvK : K.Adj w v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hvw.symm,?_⟩
    simp [Sym2.eq_iff,hwu.ne,hvw.ne.symm]
  have hnbr : ¬ G.IsBridge s(u,v) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact huwK.reachable.trans hwvK.reachable
  have hK : K.Connected := hB.2.1.connected_delete_edge_of_not_isBridge hnbr
  have hdK : K.degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w,huwK,?_⟩
    intro j hj
    rcases honly j (hle hj) with e|e
    · exfalso
      subst j
      exact (SimpleGraph.deleteEdges_adj.mp hj).2 (Set.mem_singleton _)
    · exact e
  let T := H.erase u.val
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : K.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>hle h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hK.induce_compl_singleton_of_degree_eq_one hdK).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  let p : Cell := (u.val.1,u.val.2+1)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have hp : cellGraph.Adj u.val p := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1,u.val.2+1)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrl : r≠l := by simp [r,l,Prod.mk.injEq]; omega
  have hrp : r≠p := by simp [r,p,Prod.mk.injEq]
  have hlp : l≠p := by simp [l,p,Prod.mk.injEq]
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · by_cases hP : p∈H
        · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
          let l' : ↑(H:Set Cell) := ⟨l,hL⟩
          let p' : ↑(H:Set Cell) := ⟨p,hP⟩
          have hrl' : r'≠l' := fun e => hrl (congrArg Subtype.val e)
          have hrp' : r'≠p' := fun e => hrp (congrArg Subtype.val e)
          have hlp' : l'≠p' := fun e => hlp (congrArg Subtype.val e)
          have eR := honly r' hr
          have eL := honly l' hl
          have eP := honly p' hp
          grind
        · exact ⟨p,hP,hp⟩
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  exact erase_if_conn_and_outside H hB u.val hConnT houtside


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorSectorBenzenoidV3 568328b8fb203760ce620bced7b4641807547909 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : GraftedCells {s} B) (gC : GraftedCells {t} C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := peel_graft_branch s B (A∪C) gB bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := peel_graft_branch t C (insert s A) gC cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem partition_sectors_benzenoid (core : Fin 3 → Cell) (H : Finset Cell)
    (p : SectorPartition core H) (hB : IsBenzenoid H)
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    core_subset_of_grafted (p.graft i) (by simp)
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (p.graft 1) (p.graft 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (p.graft 2) (p.graft 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (p.graft 0) (p.graft 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorCataAcycV1 5dc2ca262ad8c500f8becff8623f5fd21218f91f -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity FluxCycle
theorem no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have AU (a b : ℤ) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,true))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have AD (a b : ℤ) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,false))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

theorem dual_acyclic (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) :
    (cellGraph.induce (H : Set Cell)).IsAcyclic := by
  classical
  intro u c hc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have allzero := no_even_flags H hB hcata h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorCataTreeCardV1 939be21afb64e84016d9fae639c2e1fec02f7639 -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
lemma cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v) (hd : d∈cellsOf v)
    (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


lemma corners_card (c : Cell) : (corners c).card=6 := by
  rcases c with ⟨a,b⟩
  unfold corners
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton]
  <;> decide


lemma corner_inter_right (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b) = {(a,b,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_up (a b : ℤ) :
    corners (a,b) ∩ corners (a,b+1) = {(a,b,true),(a-1,b,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_diag (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b-1) = {(a,b-1,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma overlap_card (c d : Cell) (h : cellGraph.Adj c d) :
    (corners c ∩ corners d).card=2 := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  have H := (grid_neighbors a b i j).mp h
  have right (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b)).card=2 := by
    rw [corner_inter_right,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have up (a b : ℤ) : (corners (a,b) ∩ corners (a,b+1)).card=2 := by
    rw [corner_inter_up,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have diag (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b-1)).card=2 := by
    rw [corner_inter_diag,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  rcases H with h|h|h|h|h|h <;> rw [h]
  · exact right a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using right (a-1) b
  · exact up a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using up a (b-1)
  · exact diag a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel,add_sub_cancel_right] using diag (a-1) (b+1)


end FluxHex

end

section
namespace FluxHex
theorem verts_card_tree_core
    (cellsAdj : ∀ {v : Vertex} {c d : Cell}, c∈cellsOf v → d∈cellsOf v → c≠d → cellGraph.Adj c d)
    (cornersCard : ∀ c : Cell, (corners c).card=6)
    (overlapCard : ∀ c d : Cell, cellGraph.Adj c d → (corners c ∩ corners d).card=2)
    (S : Finset Cell) :
    (cellGraph.induce (S : Set Cell)).IsTree → (verts S).card=4*S.card+2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hT
    have hnon : S.Nonempty := by
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u.val,u.property⟩
    by_cases h1 : S.card=1
    · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
      simp [verts,cornersCard]
    have htwo : 1<S.card := by have := Finset.card_pos.mpr hnon; omega
    let G := cellGraph.induce (S:Set Cell)
    haveI : Nontrivial ↑(S:Set Cell) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using htwo)
    obtain ⟨u,hu⟩ := hT.exists_vert_degree_one_of_nontrivial
    change (G.neighborFinset u).card=1 at hu
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hu
    have huw : G.Adj u w := by
      rw [←SimpleGraph.mem_neighborFinset,hw]
      simp
    let T := S.erase u.val
    have hwT : w.val∈T := by
      refine Finset.mem_erase.mpr ⟨?_,w.property⟩
      intro e
      exact huw.ne (Subtype.ext e.symm)
    have hTsub : (T : Set Cell)⊆(S:Set Cell) := by
      intro x hx
      exact Finset.mem_of_mem_erase hx
    let f : G.induce ({u}ᶜ : Set ↑(S:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
      ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
    have hsurj : Function.Surjective f := by
      intro x
      let y : ↑(S:Set Cell) := ⟨x.val,hTsub x.property⟩
      have hy : y∈({u}ᶜ:Set ↑(S:Set Cell)) := by
        intro e
        exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
      refine ⟨⟨y,hy⟩,?_⟩
      exact Subtype.ext rfl
    have hu' : G.degree u=1 := by exact hu
    have connT : (cellGraph.induce (T:Set Cell)).Connected :=
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu').map f hsurj
    have acT : (cellGraph.induce (T:Set Cell)).IsAcyclic :=
      hT.isAcyclic.embedding (cellGraph.induceHomOfLE hTsub)
    have hcard := ih T (Finset.erase_ssubset u.property) ⟨connT,acT⟩
    have eq1 : corners u.val ∩ verts T = corners u.val ∩ corners w.val := by
      ext v
      simp only [Finset.mem_inter,vert_iff]
      constructor
      · rintro ⟨hvu,⟨x,hx,hvx⟩⟩
        have hn : x≠u.val := (Finset.mem_erase.mp hx).1
        have adj := cellsAdj ((corner_iff _ _).mp hvu) hvx hn.symm
        let x' : ↑(S:Set Cell) := ⟨x,hTsub hx⟩
        have ha : G.Adj u x' := adj
        have hm : x'∈G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ha
        rw [hw,Finset.mem_singleton] at hm
        have he : x=w.val := congrArg Subtype.val hm
        exact ⟨hvu,(corner_iff _ _).mpr (he ▸ hvx)⟩
      · rintro ⟨hvu,hvw⟩
        exact ⟨hvu,⟨w.val,hwT,(corner_iff _ _).mp hvw⟩⟩
    have eUnion : verts S=corners u.val ∪ verts T := by
      unfold verts
      rw [← Finset.biUnion_insert,Finset.insert_erase u.property]
    have e := Finset.card_union_add_card_inter (corners u.val) (verts T)
    have ee : (corners u.val ∩ corners w.val).card=2 := overlapCard u.val w.val huw
    rw [←eUnion,eq1,cornersCard,ee,hcard] at e
    have ht : T.card+1=S.card := by
      rw [Finset.card_erase_of_mem u.property]
      omega
    omega



end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorCataPrimalPotentialV1 1932fd60abfe88e30e1ec00d72e08e87a49ddb28 -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.
lemma isEdge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

def primalGraph (H : Finset Cell) : SimpleGraph Vertex := SimpleGraph.fromRel (IsEdge H)

lemma primal_adj (H : Finset Cell) (u v : Vertex) :
    (primalGraph H).Adj u v ↔ IsEdge H u v := by
  constructor
  · intro h
    rcases h.2 with e|e
    · exact e
    · exact isEdge_symm e
  · intro h
    exact ⟨h.1,Or.inl h⟩

lemma primal_lace (H : Finset Cell) {u v : Vertex} (h : (primalGraph H).Adj u v) :
    lace u v := ⟨((primal_adj H u v).mp h).1,((primal_adj H u v).mp h).2.1⟩

noncomputable def ph {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b-1,false)
noncomputable def pv {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a-1,b,false)
noncomputable def pd {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b,false)

lemma ph_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : ph p a b≠0) : (a,b)∈H ∨ (a+1,b)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_horizontal] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pv_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pv p a b≠0) : (a,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_vertical] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pd_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pd p a b≠0) : (a+1,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_diag] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]

lemma up_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a b+pv p a b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b-1,false),(a-1,b,false),(a,b,false)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,true) y) : y∈N := by
    rcases (lace_up a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,true) N hN
  change (∑ y ∈ ({(a,b-1,false),(a-1,b,false),(a,b,false)} : Finset Vertex), flag p (a,b,true) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simpa only [add_assoc] using e

lemma down_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a (b+1)+pv p (a+1) b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b+1,true),(a+1,b,true),(a,b,true)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,false) y) : y∈N := by
    rcases (lace_down a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,false) N hN
  change (∑ y ∈ ({(a,b+1,true),(a+1,b,true),(a,b,true)} : Finset Vertex), flag p (a,b,false) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simp only [add_sub_cancel_right]
  rw [flag_symm p (a,b+1,true) (a,b,false),flag_symm p (a+1,b,true) (a,b,false),
    flag_symm p (a,b,true) (a,b,false)]
  simpa only [add_assoc] using e

theorem primal_potential {H : Finset Cell} (hB : IsBenzenoid H)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    ∃ P : ℤ→ℤ→ FluxParity.F₂,
      (∀ a b, (a,b)∉H → P a b=0) ∧
      (∀ a b, P (a+1) b+P a b=ph p a b) ∧
      (∀ a b, P a (b+1)+P a b=pv p a b) ∧
      (∀ a b, P (a+1) b+P a (b+1)=pd p a b) := by
  obtain ⟨L,hL⟩ := (H.image Prod.fst).bddBelow
  have lo (a b:ℤ) (ha:a<L) : (a,b)∉H := by
    intro hm
    exact (not_le_of_gt ha) (hL (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hm)))
  have hz : ∀ a<L-1, ∀ b, ph p a b=0 := by
    intro a ha b
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo (a+1) b (by omega) h
  have vz : ∀ a≤L-1, ∀ b, pv p a b=0 := by
    intro a ha b
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo a (b+1) (by omega) h
  obtain ⟨P,far,eH,eV,eD⟩ := triangle_potential (L-1) (ph p) (pv p) (pd p) hz vz
    (up_flag_even p hp) (down_flag_even p hp)
  have hcH (a b : ℤ) (h1:(a,b)∉H) (h2:(a+1,b)∉H) : P (a+1) b=P a b := by
    apply eq_of_sum_zero
    rw [eH]
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcV (a b : ℤ) (h1:(a,b)∉H) (h2:(a,b+1)∉H) : P a (b+1)=P a b := by
    apply eq_of_sum_zero
    rw [eV]
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcD (a b : ℤ) (h1:(a+1,b)∉H) (h2:(a,b+1)∉H) : P (a+1) b=P a (b+1) := by
    apply eq_of_sum_zero
    rw [eD]
    by_contra hn
    rcases pd_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell))
      (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      P c.1.1 c.1.2=P e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change P a b=P i j
    rcases (grid_neighbors a b i j).mp ha with e|e|e|e|e|e
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcH a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcH (a-1) b he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcV a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcV a (b-1) he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using (hcD a (b-1) he (by simpa only [sub_add_cancel] using hc)).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcD (a-1) b (by simpa only [sub_add_cancel] using hc) he
  refine ⟨P,?_,eH,eV,eD⟩
  intro a b hc
  have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => P c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(L-1,0),lo _ _ (by omega)⟩
  exact e.trans (far (L-1) le_rfl 0)

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorCataSupportV1 c5000069d344497df12dcee98378ddaedd49ccd4 -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxParity FluxCycle
noncomputable def selected (H:Finset Cell) (P : ℤ→ℤ→FluxParity.F₂) : Finset Cell := by
  classical
  exact H.filter (fun c=>P c.1 c.2≠0)

lemma selected_iff (H : Finset Cell) (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0) (c:Cell) :
    c∈selected H P ↔ P c.1 c.2≠0 := by
  classical
  unfold selected
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hm : c∈H := by
      by_contra hn
      exact h (Pzero c.1 c.2 (by simpa using hn))
    exact Finset.mem_filter.mpr ⟨hm,h⟩

lemma flag0_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (w x : Vertex) (hn : w∉p.support) : flag p w x=0 := by
  by_contra h
  exact hn (p.mem_support_of_adj_toSubgraph ((flag_nonzero p w x).mp h))

lemma uniform_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (P : ℤ→ℤ→FluxParity.F₂)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (w : Vertex) (hn : w∉p.support) (c d : Cell)
    (hc : c∈cellsOf w) (hd : d∈cellsOf w) : P c.1 c.2=P d.1 d.2 := by
  rcases w with ⟨a,b,t⟩
  cases t
  · have h1 : P (a+1) (b+1)=P a (b+1) := by
      apply eq_of_sum_zero
      rw [eH,ph,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    have h2 : P (a+1) (b+1)=P (a+1) b := by
      apply eq_of_sum_zero
      rw [eV,pv,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [←h1,←h2]
  · have h1 : P (a+1) b=P a b := by
      apply eq_of_sum_zero
      rw [eH,ph]
      exact flag0_outside p _ _ hn
    have h2 : P a (b+1)=P a b := by
      apply eq_of_sum_zero
      rw [eV,pv]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [h1,h2]


lemma up_common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (a b : ℤ) (y : Vertex) (hadj : p.toSubgraph.Adj (a,b,true) y) :
    ∃ c ∈ cellsOf (a,b,true) ∩ cellsOf y, c∈selected H P := by
  have nz := (flag_nonzero p _ _).mpr hadj
  rcases (laceU a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
  · have hn : P (a+1) b+P a (b+1)≠0 := by rw [eD,pd]; exact nz
    rw [inter_diag]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P (a+1) b+P a b≠0 := by rw [eH,ph]; exact nz
    rw [inter_horizontal]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P a (b+1)+P a b≠0 := by rw [eV,pv]; exact nz
    rw [inter_vertical]
    by_cases h : P a (b+1)=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr h⟩

lemma common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (laceD : ∀ a b (w : Vertex), lace (a,b,false) w ↔
      w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (x y : Vertex) (hadj : p.toSubgraph.Adj x y) :
    ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P := by
  rcases x with ⟨a,b,t⟩
  cases t
  · rcases (laceD a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a b _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a (b+1) _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD (a+1) b _ hadj.symm
  · exact up_common_selected p laceU P Pzero eH eV eD a b y hadj

theorem selected_support_core {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (P : ℤ→ℤ→ZMod 2) (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (uniform : ∀ (w:Vertex), w∉p.support → ∀ c d : Cell,
      c∈cellsOf w → d∈cellsOf w → P c.1 c.2=P d.1 d.2)
    (common : ∀ x y : Vertex, p.toSubgraph.Adj x y →
      ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P)
    (w : Vertex) : w∈verts (selected H P) ↔ w∈p.support := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,hcv⟩ := (vert_iff _ w).mp h
    have hnz := (selected_iff H P Pzero c).mp hc
    apply no_triple H hcata w
    intro d hd
    by_contra hd0
    exact hnz ((uniform w hn c d hcv hd).trans
      (Pzero d.1 d.2 (by simpa using hd0)))
  · intro h
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two h
    have he : 0<(p.toSubgraph.neighborSet w).ncard := by rw [hn]; decide
    obtain ⟨y,hy⟩ := (Set.ncard_pos (p.finite_neighborSet_toSubgraph (w:=w))).mp he
    obtain ⟨c,hc,hs⟩ := common w y hy
    exact (vert_iff _ w).mpr ⟨c,hs,(Finset.mem_inter.mp hc).1⟩

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorCataPermV1 bd2bfda0bc621f3f51a8e95bf73c69d75cf7a2ca -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxConnected
theorem connected_colors {V C : Type*} (G : SimpleGraph C) {J : SimpleGraph V} {u : V}
    (p : J.Walk u u) (S : Set C) (incident : V→C→Prop)
    (hsup : ∀ w∈p.support, ∃ c∈S, incident w c)
    (hcover : ∀ c∈S, ∃ w∈p.support, incident w c)
    (hpair : ∀ w c d, incident w c → incident w d → c≠d → G.Adj c d)
    (hcommon : ∀ x y, p.toSubgraph.Adj x y → ∃ c∈S, incident x c ∧ incident y c) :
    (G.induce S).Connected := by
  classical
  let K := G.induce S
  have existsPick (w : p.toSubgraph.verts) : ∃ c∈S,incident w.val c :=
    hsup w.val (p.mem_verts_toSubgraph.mp w.property)
  let pick (w : p.toSubgraph.verts) : S :=
    ⟨Classical.choose (existsPick w),(Classical.choose_spec (existsPick w)).1⟩
  have pick_mem (w : p.toSubgraph.verts) : incident w.val (pick w).val :=
    (Classical.choose_spec (existsPick w)).2
  have reach_at (w : p.toSubgraph.verts) (c : S)
      (hc:incident w.val c.val) : K.Reachable (pick w) c := by
    by_cases h : pick w=c
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact hpair w.val (pick w).val c.val (pick_mem w) hc (fun e=>h (Subtype.ext e))
  have picked_edge (x y : p.toSubgraph.verts) (e : p.toSubgraph.coe.Adj x y) :
      K.Reachable (pick x) (pick y) := by
    obtain ⟨c,hs,hcx,hcy⟩ := hcommon x.val y.val e
    let c' : S := ⟨c,hs⟩
    exact (reach_at x c' hcx).trans (reach_at y c' hcy).symm
  have reach_pick (x y : p.toSubgraph.verts) : K.Reachable (pick x) (pick y) := by
    obtain ⟨q⟩ := p.toSubgraph_connected x y
    induction q with
    | nil => rfl
    | cons h q ih => exact (picked_edge _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  constructor
  · intro c d
    obtain ⟨x,hx,hxc⟩ := hcover c.val c.property
    obtain ⟨y,hy,hyd⟩ := hcover d.val d.property
    let x' : p.toSubgraph.verts := ⟨x,p.mem_verts_toSubgraph.mpr hx⟩
    let y' : p.toSubgraph.verts := ⟨y,p.mem_verts_toSubgraph.mpr hy⟩
    exact (reach_at x' c hxc).symm.trans ((reach_pick x' y').trans (reach_at y' d hyd))
  · exact ⟨pick ⟨u,p.start_mem_verts_toSubgraph⟩⟩
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle

theorem cycleType_mod_of_graph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcyc : ∀ (u : α) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (σ : Perm α) (hσ : ∀ i, σ i≠i→G.Adj (σ i) i) :
    ∀ n∈σ.cycleType, n%4=2 := by
  classical
  intro n hn
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType hn
  by_cases h2 : n=2
  · simp [h2]
  have h3 : 2<n := by omega
  obtain ⟨c,τ,heq,hd,hc,hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have hcOn : c.IsCycleOn (c.support:Set α) := by
    have e : (c.support:Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  haveI : NeZero n := ⟨by omega⟩
  let f (i : Fin n) : α := (c^i.val) x
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have hh := (hcOn.pow_apply_eq_pow_apply hx).mp e
    rw [hcard, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hh
    exact hh
  have hmov (i : Fin n) : c (f i)≠ f i :=
    Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr hx)
  have hsame (i : Fin n) : σ (f i)=c (f i) := by
    rw [heq,Equiv.Perm.mul_apply, (hd (f i)).resolve_left (hmov i)]
  have hone : (1:Fin n).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
  have step (i : Fin n) : f (i+1)=c (f i) := by
    unfold f
    rw [←Equiv.Perm.mul_apply, ←pow_succ']
    apply (hcOn.pow_apply_eq_pow_apply hx).mpr
    rw [hcard, Nat.ModEq, Fin.val_add, hone, Nat.mod_mod]
  have edge_step (i : Fin n) : G.Adj (f (i+1)) (f i) := by
    rw [step, ←hsame]
    exact hσ (f i) (by rw [hsame]; exact hmov i)
  let g : cycleGraph n →g G :=
    ⟨f, fun {a b} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have e : a-b=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : a=b+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact edge_step b
      · have e : b-a=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : b=a+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact (edge_step a).symm⟩
  have contains : cycleGraph n ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff h3).mp contains
  simpa only [hlen] using hcyc y p hp

lemma cycle_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) : p.support.toFinset.card=p.length := by
  have E : p.support.toFinset=p.dropLast.support.toFinset := by
    rw [←p.support_dropLast_concat hp.not_nil]
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>h.elim id (fun e=>e ▸ p.dropLast.start_mem_support),Or.inl⟩
  have hn : p.dropLast.support.Nodup := by
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  rw [E,List.toFinset_card_of_nodup hn,SimpleGraph.Walk.length_support,p.length_dropLast_add_one hp.not_nil]

end FluxPermCycle

end


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorCataCycleV1 d79b548dadf7fc894426ea9255a073ce67dd6fef -/
section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
theorem primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    p.length%4=2 := by
  obtain ⟨P,hzero,eH,eV,eD⟩ := primal_potential hB p hp
  classical
  let S := selected H P
  have hsub : S⊆H := fun x hx => (Finset.mem_filter.mp hx).1
  have hverts : ∀ w : Vertex, w∈verts S ↔ w∈p.support :=
    selected_support_core p hp hcata P hzero (uniform_outside p P eH eV)
      (common_selected p lace_up lace_down P hzero eH eV eD)
  have hconn : (cellGraph.induce (S : Set Cell)).Connected :=
    FluxConnected.connected_colors cellGraph p (S : Set Cell)
      (fun w c => c ∈ cellsOf w)
      (fun w hw => (vert_iff S w).mp ((hverts w).mpr hw))
      (fun c hc => by
        let w : Vertex := (c.1,c.2,true)
        have he : c ∈ cellsOf w := by simp [w,cellsOf]
        exact ⟨w,(hverts w).mp ((vert_iff S w).mpr ⟨c,hc,he⟩),he⟩)
      (fun _ _ _ h1 h2 hn => cells_adj h1 h2 hn)
      (fun x y h => by
        obtain ⟨c,hc,hs⟩ := common_selected p lace_up lace_down P hzero eH eV eD x y h
        exact ⟨c,hs,(Finset.mem_inter.mp hc).1,(Finset.mem_inter.mp hc).2⟩)
  have hsub' : (S : Set Cell) ⊆ (H : Set Cell) := hsub
  have hacyc : (cellGraph.induce (S:Set Cell)).IsAcyclic :=
    (dual_acyclic H hB hcata).embedding (cellGraph.induceHomOfLE hsub')
  have hc := verts_card_tree_core cells_adj corners_card overlap_card S ⟨hconn,hacyc⟩
  have e : verts S=p.support.toFinset := by
    classical
    ext w
    simpa only [List.mem_toFinset] using hverts w
  rw [e, FluxPermCycle.cycle_support_card p hp] at hc
  omega

theorem finite_primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (u : verts H) (p : ((primalGraph H).induce (verts H:Set Vertex)).Walk u u)
    (hp : p.IsCycle) : p.length%4=2 := by
  classical
  let φ : (primalGraph H).induce (verts H:Set Vertex) →g primalGraph H :=
    ⟨Subtype.val, fun {_ _} h=>h⟩
  let q := p.map φ
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hp
  simpa only [q,SimpleGraph.Walk.length_map] using primal_cycle_mod H hB hcata q hq

theorem actual_cycleType_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v ∩ H).card≤2)
    (σ : Equiv.Perm (verts H))
    (hσ : ∀ i, σ i≠i → IsEdge H (σ i).val i.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  classical
  let G := (primalGraph H).induce (verts H:Set Vertex)
  exact FluxPermCycle.cycleType_mod_of_graph G (finite_primal_cycle_mod H hB hcata) σ
    (fun i hi => (primal_adj H (σ i).val i.val).mpr (hσ i hi))

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorArtificialCycleV3 de0e9af872ffcca59d02239c37b2a6022cc94570 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph

/-- A directed nonphysical arc between two distinct terminal vertices may be
    replaced by the two actual spokes through a new central vertex. Therefore
    its augmented cycle has length 2 mod 4, and the original cycle length is
    1 mod 4, without assuming that all other cycles are simple face boundaries. -/
theorem one_artificial_cycle_mod {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (c : Perm α) (hc : c.IsCycle) (hca : c a=b)
    (hedge : ∀ i, c i≠i → i≠a → G.Adj (f (c i)) (f i)) :
    c.support.card % 4=1 := by
  classical
  let n := c.support.card
  have ha : a∈c.support := Equiv.Perm.mem_support.mpr (by rw [hca]; exact hab.symm)
  have hcOn : c.IsCycleOn (c.support : Set α) := by
    have e : (c.support : Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  have hn : 2≤n := by
    change 2≤c.support.card
    apply Finset.one_lt_card.mpr
    exact ⟨a,ha,b,by rw [←hca]; exact Equiv.Perm.apply_mem_support.mpr ha,hab⟩
  haveI : NeZero (n+1) := ⟨by omega⟩
  let e (i : Fin (n+1)) : ℕ := if i.val=0 then 0 else i.val-1
  let F (i : Fin (n+1)) : β := if i.val=1 then o else f ((c^(e i)) a)
  have he (i : Fin (n+1)) : e i<n := by
    unfold e
    split <;> omega
  have hinj : Function.Injective F := by
    intro i j h
    apply Fin.ext
    by_cases hi : i.val=1
    · by_cases hj : j.val=1
      · omega
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h.symm))
    · by_cases hj : j.val=1
      · exact False.elim (ho _ (by simpa [F,hi,hj] using h))
      · have hh : (c^(e i)) a=(c^(e j)) a := f.injective (by simpa [F,hi,hj] using h)
        have hmod := (hcOn.pow_apply_eq_pow_apply ha).mp hh
        change e i % n = e j % n at hmod
        rw [Nat.mod_eq_of_lt (he i),Nat.mod_eq_of_lt (he j)] at hmod
        unfold e at hmod
        split at hmod <;> split at hmod <;> omega
  have h0 : F (0 : Fin (n+1)) = f a := by
    simp [F,e]
  have h1 : F (1 : Fin (n+1)) = o := by
    simp [F,Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hone : (1:Fin (n+1)).val=1 := by simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<n+1 by omega)]
  have hp0 (r : ℕ) (hr : 0<r) (hrn : r<n) : (c^r) a≠a := by
    intro h
    have hh := (hcOn.pow_apply_eq_pow_apply ha).mp (show (c^r) a=(c^0) a by simpa using h)
    change r % n=0 % n at hh
    rw [Nat.mod_eq_of_lt hrn,Nat.zero_mod] at hh
    omega
  have hcycle : (c^n) a=a := by
    have hh : n % n = 0 % n := by simp
    have hh' : (c^n) a=(c^0) a := (hcOn.pow_apply_eq_pow_apply ha).mpr hh
    simpa using hh'
  have edge_step (i : Fin (n+1)) : G.Adj (F (i+1)) (F i) := by
    by_cases hi0 : i.val=0
    · have h : i=0 := Fin.ext hi0
      subst i
      simpa only [zero_add,h0,h1] using hoa
    by_cases hi1 : i.val=1
    · have hh : i=1 := Fin.ext (hi1.trans hone.symm)
      have hi2 : (i+1).val=2 := by
        rw [Fin.val_add,hi1,hone,Nat.mod_eq_of_lt (show 2<n+1 by omega)]
      have hF2 : F (i+1)=f b := by
        unfold F e
        rw [hi2]
        norm_num
        exact hca
      rw [hF2,hh,h1]
      exact hob
    have hprev : 0 < i.val-1 ∧ i.val-1 < n := by omega
    let x := (c^(i.val-1)) a
    have hmove : c x≠x := Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr ha)
    have hxa : x≠a := hp0 _ hprev.1 hprev.2
    have hFi : F i=f x := by
      unfold F e x
      rw [if_neg hi1,if_neg hi0]
    have hsucc : F (i+1)=f (c x) := by
      by_cases hil : i.val=n
      · have he' : (i+1).val=0 := by rw [Fin.val_add,hil,hone,Nat.mod_self]
        have e0 : i+1=0 := Fin.ext he'
        rw [e0,h0]
        congr 1
        rw [show c x=(c^n) a by
          unfold x
          rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=n by omega],hcycle]
      · have he' : (i+1).val=i.val+1 := by
          rw [Fin.val_add,hone,Nat.mod_eq_of_lt (by omega)]
        simp only [F,he',show i.val+1≠1 by omega,if_false,e,show i.val+1≠0 by omega,
          Nat.add_sub_cancel]
        congr 1
        unfold x
        rw [←Perm.mul_apply,←pow_succ',show i.val-1+1=i.val by omega]
    rw [hsucc,hFi]
    exact hedge x hmove hxa
  let g : cycleGraph (n+1) →g G :=
    ⟨F,fun {i j} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have h' : i-j=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact edge_step j
      · have h' : j-i=(1:Fin (n+1)) := Fin.ext (h.trans hone.symm)
        have e' : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h'
        rw [e']
        exact (edge_step i).symm⟩
  have hcont : cycleGraph (n+1) ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff (show 2<n+1 by omega)).mp hcont
  have hp' := hcyc y p hp
  rw [hlen] at hp'
  change n%4=1
  omega

theorem one_artificial_cycleType {α β : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph β) (hcyc : ∀ (u : β) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (f : α ↪ β) (o : β) (ho : ∀ x, f x≠o)
    (a b : α) (hab : a≠b) (hoa : G.Adj o (f a)) (hob : G.Adj (f b) o)
    (σ : Perm α) (hσ : σ a=b)
    (hedge : ∀ i, σ i≠i → i≠a → G.Adj (f (σ i)) (f i)) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ l∈rest,l%4=2 := by
  classical
  let c := σ.cycleOf a
  have ha : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [hσ]; exact hab.symm)
  have hc : c∈σ.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr ha
  have hcc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hsame := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
  have hca : c a=b := by rw [show c a=σ a from Equiv.Perm.cycleOf_apply_self _ _,hσ]
  have Lpar := one_artificial_cycle_mod G hcyc f o ho a b hab hoa hob c hcc hca
    (fun i hi hia => by rw [hsame i (Equiv.Perm.mem_support.mpr hi)]; exact hedge i (by rwa [←hsame i (Equiv.Perm.mem_support.mpr hi)]) hia)
  let τ := σ*c⁻¹
  have hd : Equiv.Perm.Disjoint τ c := Equiv.Perm.disjoint_mul_inv_of_mem_cycleFactorsFinset hc
  have hs : σ=τ*c := by simp [τ]
  refine ⟨c.support.card,τ.cycleType,?_,Lpar,?_⟩
  · rw [hs,hd.cycleType_mul,hcc.cycleType]
    rw [add_comm,Multiset.singleton_add]
  · let J := G.comap f
    have hJ (u : α) (p : J.Walk u u) (hp : p.IsCycle) : p.length%4=2 := by
      let g : J →g G := ⟨f,fun {_ _} h=>h⟩
      have h := hcyc (f u) (p.map g) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hp)
      simpa only [SimpleGraph.Walk.length_map] using h
    apply cycleType_mod_of_graph J hJ τ
    intro i hi
    have hci : c i=i := (hd i).resolve_left hi
    have hia : i≠a := by intro e; subst i; rw [hca] at hci; exact hab hci.symm
    have hi' : σ i=τ i := by rw [hs,Perm.mul_apply,hci]
    change G.Adj (f (τ i)) (f i)
    rw [←hi']
    exact hedge i (by rwa [hi']) hia


end Astra2.BenzenoidOneInterior.Geometry.FluxPermCycle

end


/- Exact accepted private module BenzenoidOneInteriorSectorParityV1 453644773ed84406a93059ef3e58c1b78f1af0d6 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := by
  exact primal_cycle_mod (p.part i)
    (partition_sectors_benzenoid _ H p hB (coreCells_adj a b s) i)
    (actual_sector_no_triple H a b s huniq p i) q hq

/-- All principal induced subgraphs of a physical sector inherit ordinary
    permutation cycle parity. -/
theorem sector_principal_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (U : Finset Vertex) (σ : Perm U)
    (hσ : ∀ x, σ x≠x → IsEdge (p.part i) (σ x).val x.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.induce (U : Set Vertex)
  have hc (u : U) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    let f : J →g G := ⟨Subtype.val,fun {_ _} h=>h⟩
    have hh := sector_all_cycle_parity hB huniq p i (q.map f)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=f) Subtype.val_injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx => (primal_adj (p.part i) (σ x).val x.val).mpr (hσ x hx))

/-- The selected cofactor permutations of the true physical center-deleted
    sector have one length 1 mod 4 cycle and ordinary other cycles. -/
theorem sector_special_cycleType {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l)
    (σ : Perm (sectorWithoutCenter p i))
    (hσ : σ (terminalInSector p i k hik)=terminalInSector p i l hil)
    (hedge : ∀ x, σ x≠x → x≠terminalInSector p i k hik →
      IsEdge (p.part i) (σ x).val x.val) :
    ∃ L rest, σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  let f : sectorWithoutCenter p i ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let u := terminalInSector p i k hik
  let v := terminalInSector p i l hil
  have huv : u≠v := fun h => hkl (terminal_injective a b s (congrArg Subtype.val h))
  have ho : ∀ x, f x≠(a,b,s) := fun x => (Finset.mem_erase.mp x.property).1
  have hua : G.Adj (a,b,s) (f u) := (primal_adj _ _ _).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨k,hik,rfl⟩)
  have hva : G.Adj (f v) (a,b,s) := ((primal_adj (p.part i) (a,b,s) (f v)).mpr
    ((actual_sector_center_neigh p i _).mpr ⟨l,hil,rfl⟩)).symm
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq => sector_all_cycle_parity hB huniq p i q hq)
    f (a,b,s) ho u v huv hua hva σ hσ
    (fun x hx hxu => (primal_adj _ _ _).mpr (hedge x hx hxu))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorVertexEquivV3 851d9422456a7daea17be2de3745ffa3e051bf33 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorWeightedDetV2 ef4ad2117db6621478c3e7260f86bde59b51c54c -/
section
/- Adapted signed permutation cycle identities from merged public catacondensed
proof da5a685f45c503ac9cbaecb17279c101bb1cbfee. This generalized determinant bound
allows arbitrary nonnegative real amplitudes and zero diagonal entries. -/
open Matrix Complex Finset
open Equiv
open scoped BigOperators
namespace Astra2.BenzenoidOneInterior.WeightedDet
lemma phase_power (n : ℕ) (hn : n % 4 = 2) :
    (Complex.I : ℂ)^n = -1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  simp [Complex.I_pow_four, Complex.I_sq]

lemma even_sign_power (n : ℕ) (hn : n % 4 = 2) :
    (-1 : ℂ)^n = 1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  norm_num

lemma sign_times_I (s : Multiset ℕ) (hs : ∀ n ∈ s, n%4=2) :
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have hrest := ih (fun m hm => hs m (by simp [hm]))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=n+1+(s.sum+s.card) by omega,
      pow_add (-1:ℂ) (n+1) (s.sum+s.card),pow_succ (-1:ℂ) n,
      even_sign_power n hn,one_mul,pow_add Complex.I n s.sum,phase_power n hn]
    rw [show (-1:ℂ)*(-1)^(s.sum+s.card)*(-1*Complex.I^s.sum)=
      (-1)^(s.sum+s.card)*Complex.I^s.sum by ring,hrest]

lemma perm_sign_I {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (hs : ∀ n ∈ σ.cycleType, n%4=2) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) * Complex.I ^ σ.support.card = 1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  exact sign_times_I _ hs


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0

noncomputable def signedTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Perm ι) :=
  (((Equiv.Perm.sign σ : ℤ):ℂ)) * ∏ i, M (σ i) i

theorem weighted_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp z).det‖ ≤
      ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ := by
  classical
  let M := weightedPhaseMatrix R amp z
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ :=
    if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · exact Finset.prod_nonneg fun i _ => ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖ = ‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_prod, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=i
    · simp [M,N,weightedPhaseMatrix,h]
    by_cases hr : R (σ i) i
    · simp [M,N,weightedPhaseMatrix,h,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,weightedPhaseMatrix,h,hr]
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  rw [show (weightedPhaseMatrix R amp z)=M by rfl,
      show (weightedPhaseMatrix R amp (fun _ _=>1))=N by rfl]
  rw [Matrix.det_apply', Matrix.det_apply']
  change ‖∑ σ, signedTerm M σ‖ ≤ ‖∑ σ, signedTerm N σ‖
  calc
    _ ≤ ∑ σ, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ, w σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hnorm,hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      simp_rw [hzero]
      rw [← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm

end Astra2.BenzenoidOneInterior.WeightedDet

end


/- Exact accepted private module BenzenoidOneInteriorPhysicalPhaseV2 46064f488b3bccd56facc68c363e0fd194fe191c -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

lemma physical_edge_opposite {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u.2.2≠v.2.2 := by
  rcases u with ⟨a,b,t⟩
  have hl : lace (a,b,t) v := ⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp

lemma next_color (a b : ℤ) (s : Bool) (i : Fin 3) (j : Fin 2) :
    (terminalNext a b s i (sectorEnds i j)).2.2=s := by
  fin_cases i <;> fin_cases j <;> cases s <;> rfl

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    (physicalAdj H θ f).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

lemma physicalAdj_same_color {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : physicalAdj H θ f i j=0 := by
  classical
  exact if_neg (fun h=>physical_edge_opposite h hc)

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

lemma physicalShift_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    physicalShift H θ f t = WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
      (fun i j=>if i=j then 1 else t) (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]

noncomputable def zeroSpokePhase (θ : Vertex → Vertex → ℝ) (o : Vertex) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-θ u o+θ v o

lemma zeroSpokePhase_antisymm (θ : Vertex → Vertex → ℝ) (o : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : ∀ u v,zeroSpokePhase θ o v u = -zeroSpokePhase θ o u v := by
  intro u v
  unfold zeroSpokePhase
  rw [hθ u v]
  ring

lemma zeroSpokePhase_spoke (θ : Vertex → Vertex → ℝ) (o v : Vertex)
    (hθ : ∀ u v,θ v u = -θ u v) : zeroSpokePhase θ o o v=0 := by
  have h0 : θ o o=0 := by linarith only [hθ o o]
  unfold zeroSpokePhase
  rw [hθ o v,h0]
  ring

lemma phaseZ_gauge (θ : Vertex → Vertex → ℝ) (o u v : Vertex) :
    phaseZ (zeroSpokePhase θ o) u v=
      (phaseZ θ u o)⁻¹ * phaseZ θ u v * phaseZ θ v o := by
  unfold phaseZ zeroSpokePhase
  push_cast
  rw [show Complex.I*((θ u v : ℂ)-(θ u o : ℂ)+(θ v o : ℂ)) =
    -(Complex.I*(θ u o : ℂ)) + Complex.I*(θ u v : ℂ) + Complex.I*(θ v o : ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

theorem physicalShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (physicalShift H (zeroSpokePhase θ o) f t).det=(physicalShift H θ f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : physicalShift H (zeroSpokePhase θ o) f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*physicalShift H θ f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : i=j
    · subst j
      simp [physicalShift,physicalAdj,IsEdge,Matrix.one_apply,Matrix.add_apply,
        Matrix.smul_apply,hd]
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,
          Matrix.smul_apply,h,hr,phaseZ_gauge,d]
        ring
      · simp [physicalShift,physicalAdj,Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(physicalShift H θ f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(physicalShift H θ f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorActualSectorDataV3 8574ff3d9e537d37325d09e86ab4c2960a88de88 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def sectorInternalAdj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def sectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def sectorZ {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (nextInInterior p i j).val (terminal a b s (sectorEnds i j))

noncomputable def sectorB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (sectorInterior p i) ℂ :=
  terminalCouplingC (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (sectorD p i θ t) t

lemma sectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    sectorS p i θ t= -sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t := by
  simp [sectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

lemma sectorInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (sectorInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma sectorInternalAdj_same {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u v : sectorInterior p i) (h : u.val.2.2=v.val.2.2) : sectorInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem sectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (sectorD p i θ t).det :=
  bipartite_det_positive (sectorInternalAdj p i θ) (fun u=>u.val.2.2) s
    (sectorInternalAdj_hermitian p i θ hθ) (sectorInternalAdj_same p i θ) t

noncomputable def nextSameColor {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    {u : sectorInterior p i // ¬u.val.2.2≠s} :=
  ⟨nextInInterior p i j,not_not.mpr (next_color a b s i j)⟩

lemma nextSameColor_inj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextSameColor p i) :=
  fun _ _ h=>nextInInterior_injective p i (congrArg Subtype.val h)

noncomputable def sectorP {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (nextSameColor p i) (nextSameColor p i)

theorem sectorP_contraction {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (sectorP p i θ t).PosSemidef ∧ (1-sectorP p i θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := nextSameColor p i
  have he : Function.Injective e := nextSameColor_inj p i
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-sectorP p i θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,sectorP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem sectorS_is_gram {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    sectorS p i θ t=gramSector (sectorP p i θ t) (sectorZ p i θ) (t^2) := by
  ext j k
  unfold sectorS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (sectorInternalAdj p i θ)
    (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj_hermitian p i θ hθ)
    (sectorInternalAdj_same p i θ) t (nextSameColor p i j) (nextSameColor p i k)
  change (sectorD p i θ t)⁻¹ (nextInInterior p i j) (nextInInterior p i k) = _ at h
  rw [h]
  rfl

theorem sectorS_psd_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (sectorS p i θ t).PosSemidef ∧
      (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).Valid (t^2) := by
  have hP := sectorP_contraction p i θ t
  have hD : 0 < (sectorD p i θ t).det.re :=
    (RCLike.pos_iff.mp (sectorD_pos p i θ hθ t)).1
  have hz : ∀ j,‖sectorZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [sectorS_is_gram p i θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorPhysicalIncidenceV2 01c289bb03ef5eb6c923c8de6dafa129da0ebac7 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorLocalMatrixV4 f7cc21a75e099387730427c1f0379b43f9f91556 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def localPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ↪ Vertex :=
  ⟨fun j=>(localSectorVertex p i j).val,
    fun _ _ h=>(localSectorVertex_bijective p i).1 (Subtype.ext h)⟩

lemma localPhysicalEmbedding_inl {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    localPhysicalEmbedding p i (.inl u)=u.val := rfl

lemma localPhysicalEmbedding_inr {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    localPhysicalEmbedding p i (.inr j)=terminal a b s (sectorEnds i j) := rfl

lemma sector_terminal_edge_local {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  rw [actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

lemma sector_B_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (terminal a b s (sectorEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) ↔
      u=nextInInterior p i j :=
    ⟨fun h=>(sector_terminal_edge_local p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((sector_terminal_edge_local p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorB,terminalCouplingB,sectorZ]
  · simp [sectorB,terminalCouplingB,h]

lemma sector_C_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (terminal a b s (sectorEnds i j)) u.val else 0) := by
  classical
  rw [sector_terminal_edge_local p i j u]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorC,terminalCouplingC,sectorZ,phaseZ_star θ hθ]
  · simp [sectorC,terminalCouplingC,h]

noncomputable def localAmp {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (t : ℝ) (u v : ι ⊕ κ) : ℝ :=
  if u=v then (match u with | .inl _=>1 | .inr _=>0) else t

lemma localAmp_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (t : ℝ)
    (ht : 0≤t) (u v : ι ⊕ κ) : 0≤localAmp t u v := by
  unfold localAmp
  split
  · cases u <;> norm_num
  · exact ht

theorem local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [sectorD,localAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorInterfaceDetV3 6aa6820d300c97814d558239125209a4d178373a -/
section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators

lemma special_phase_power (L : ℕ) (hL : L%4=1) :
    (Complex.I : ℂ)^(L-1)=1 := by
  rw [show L-1=4*(L/4) by omega,pow_mul,Complex.I_pow_four,one_pow]

lemma special_sign_power (L : ℕ) (hL : L%4=1) :
    (-1:ℂ)^(L+1)=1 := by
  rw [show L+1=4*(L/4)+2 by omega,pow_add,pow_mul]
  norm_num

/-- All ordinary permutation cycles have length 2 mod 4, while the artificial
    edge closes one terminal path into a cycle of length 1 mod 4. Only that one
    artificial edge contributes no factor I. -/
lemma perm_sign_I_special {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (L : ℕ) (rest : Multiset ℕ)
    (ht : σ.cycleType = L ::ₘ rest) (hL : L%4=1)
    (hrest : ∀ n∈rest,n%4=2) :
    ((Equiv.Perm.sign σ : ℤ):ℂ)*Complex.I^(σ.support.card-1)=1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType,ht]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  simp only [Multiset.sum_cons,Multiset.card_cons]
  rw [show L+rest.sum+(rest.card+1)=L+1+(rest.sum+rest.card) by omega,
    show L+rest.sum-1=(L-1)+rest.sum by omega,pow_add (-1:ℂ) (L+1) (rest.sum+rest.card),
    pow_add Complex.I (L-1) rest.sum,special_phase_power L hL,special_sign_power L hL,one_mul,one_mul]
  exact sign_times_I rest hrest

noncomputable def addArc {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ)
    (a b : ι) : Matrix ι ι ℂ :=
  fun i j => if i=b ∧ j=a then 1 else M i j

/-- The selected permutation sum is exactly the coefficient of a directed
    artificial entry at (b,a), when that original entry is zero. -/
theorem det_arc_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (a b : ι) (hzero : M b a=0) :
    (addArc M a b).det-M.det =
      ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b), signedTerm (addArc M a b) σ := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',←Finset.sum_sub_distrib,Finset.sum_filter]
  change ∑ σ : Perm ι, (signedTerm (addArc M a b) σ-signedTerm M σ) =
    ∑ σ : Perm ι, if σ a=b then signedTerm (addArc M a b) σ else 0
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ a=b
  · have hp : (∏ i, M (σ i) i)=0 := Finset.prod_eq_zero (Finset.mem_univ a) (by rw [h,hzero])
    have hh : signedTerm M σ=0 := by rw [signedTerm,hp,mul_zero]
    rw [if_pos h,hh,sub_zero]
  · have he : signedTerm (addArc M a b) σ=signedTerm M σ := by
      unfold signedTerm
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hn : ¬ (σ i=b ∧ i=a) := by
        rintro ⟨h₁,rfl⟩; exact h h₁
      simp only [addArc,if_neg hn]
    rw [if_neg h,he,sub_self]

theorem weighted_interface_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp z) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ := by
  classical
  let M := addArc (weightedPhaseMatrix R amp z) a b
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖=‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_prod,Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=b ∧ i=a
    · obtain ⟨hb,rfl⟩ := h
      simp [M,N,addArc,hb]
    by_cases he : σ i=i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he]
    by_cases hr : R (σ i) i
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,addArc,h,weightedPhaseMatrix,he,hr]
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change ‖∑ σ ∈ S, signedTerm M σ‖ ≤ ‖∑ σ ∈ S, signedTerm N σ‖
  calc
    _ ≤ ∑ σ ∈ S, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ ∈ S, w σ := by
      apply Finset.sum_congr rfl
      intro σ hs
      rw [hnorm,hzero σ hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      have he : ∑ σ ∈ S, signedTerm N σ = ∑ σ ∈ S, (w σ:ℂ) :=
        Finset.sum_congr rfl hzero
      rw [he,← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm


end Astra2.BenzenoidOneInterior.WeightedDet

end


/- Exact accepted private module BenzenoidOneInteriorInterfaceSignV1 ae6e37d3a4d10cbbfba0d118bdeaad513e6cd404 -/
section

namespace Astra2.BenzenoidOneInterior.WeightedDet

open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

/-- At zero phase every contributing artificial-arc permutation term has
    positive sign. The entire actual coefficient is nonnegative real. -/
theorem weighted_interface_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    0 ≤ ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · apply Finset.prod_nonneg
      intro i _
      split
      · norm_num
      · exact ha _ _
    · norm_num
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  change 0 ≤ ∑ σ ∈ S, signedTerm N σ
  have he : ∑ σ ∈ S, signedTerm N σ = (∑ σ ∈ S,w σ : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun σ hσ=>hzero σ hσ
  rw [he]
  exact_mod_cast Finset.sum_nonneg (fun σ _=>hw σ)


end Astra2.BenzenoidOneInterior.WeightedDet

end


/- Exact accepted private module BenzenoidOneInteriorPhysicalDetBoundsV1 21e3c5d333155aec44e290f61bb2f40babb3b41c -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity hB huniq p i (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding hB huniq p i f σ hσ)

theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq=>sector_all_cycle_parity hB huniq p i q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))

theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]

theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding hB huniq p i f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorSectorInvariantsV1 8245fad2d0dfde1d8541d4ac2e789b1b7b0fef13 -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix

/-- The diagonal cofactor invariant is exactly the determinant with its one
    terminal retained but its diagonal set to zero. -/
theorem one_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (k : Fin 2) :
    (Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1 => k))
      (C.submatrix (fun _ : Fin 1 => k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      D.det * (-C*D⁻¹*B) k k := by
  rw [det_sector_schur _ _ _ _ hD,Matrix.det_fin_one]
  congr 1
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.neg_apply,Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The determinant with both terminal diagonals zero is the two-terminal
    Schur minor, multiplied by the physical internal determinant. -/
theorem two_terminal_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      D.det * (-C*D⁻¹*B).det := by
  rw [det_sector_schur _ _ _ _ hD,zero_sub,Matrix.neg_mul,Matrix.neg_mul]

/-- A directed unit arc from terminal zero to one modifies precisely entry
    (1,0) of the terminal block, not any physical edge or diagonal. -/
lemma directed_arc_block {ι : Type*} [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) :
    WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1) =
      Matrix.fromBlocks D B C (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · simp [WeightedDet.addArc]
  · fin_cases i <;> fin_cases j <;> simp [WeightedDet.addArc]

/-- Exact modulus of the interface coefficient, via a genuine directed
    determinant perturbation (not a two-terminal path count surrogate). -/
theorem interface_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ =
      ‖D.det‖*‖(-C*D⁻¹*B) 0 1‖ := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h,norm_mul,norm_neg]


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorInvariantComparisonV1 f67d9822b9ddecd236e8472e22f2ae3169812fa5 -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma complex_norm_eq_re_of_nonneg (z : ℂ) (hz : 0 ≤ z) : ‖z‖=z.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hz)
  simpa using h

lemma real_of_complex_nonneg (z : ℂ) (hz : 0 ≤ z) : z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · exact (RCLike.nonneg_iff.mp hz).2.trans (by simp)

lemma psd_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    S.det.re=(S 0 0).re*(S 1 1).re-‖S 0 1‖^2 := by
  have h0 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 1 1)).2
  change (S 0 0).im=0 at h0
  change (S 1 1).im=0 at h1
  rw [Matrix.det_fin_two,←hS.isHermitian.apply 1 0]
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    h0,h1,mul_zero,sub_zero]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

/-- Each of the four ordinary physical determinant norms and the genuine
    directed arc coefficient norm is exactly its scalar sector invariant.
    Thus their separate bounds give the five comparisons used by gluing. -/
theorem invariant_comparison_from_norms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' : Matrix ι ι ℂ) (B B' : Matrix ι (Fin 2) ℂ) (C C' : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) (hD' : IsUnit D') (hpos : 0≤D.det) (hpos' : 0≤D'.det)
    (hS : (-C*D⁻¹*B).PosSemidef) (hS' : (-C'*D'⁻¹*B').PosSemidef)
    (h0 : ‖D.det‖≤‖D'.det‖)
    (h1 : ∀ k : Fin 2,
      ‖(Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
        (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' (B'.submatrix id (fun _ : Fin 1=>k))
        (C'.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det‖)
    (h2 : ‖(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖)
    (h3 : ‖(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
        (Matrix.fromBlocks D' B' C' (0 : Matrix (Fin 2) (Fin 2) ℂ)).det‖) :
    (dataOf D.det.re (-C*D⁻¹*B)).InvariantsLE (dataOf D'.det.re (-C'*D'⁻¹*B')) := by
  rw [complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h0
  have h1' (k : Fin 2) := h1 k
  have hone (k : Fin 2) : D.det.re*((-C*D⁻¹*B) k k).re ≤
      D'.det.re*((-C'*D'⁻¹*B') k k).re := by
    have hh := h1' k
    rw [one_terminal_det _ _ _ hD,one_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ (hS.diag_nonneg (i:=k)),
      complex_norm_eq_re_of_nonneg _ (hS'.diag_nonneg (i:=k))] at hh
    exact hh
  have htwo : D.det.re*(((-C*D⁻¹*B) 0 0).re*((-C*D⁻¹*B) 1 1).re-‖(-C*D⁻¹*B) 0 1‖^2) ≤
      D'.det.re*(((-C'*D'⁻¹*B') 0 0).re*((-C'*D'⁻¹*B') 1 1).re-‖(-C'*D'⁻¹*B') 0 1‖^2) := by
    rw [two_terminal_det _ _ _ hD,two_terminal_det _ _ _ hD',norm_mul,norm_mul,
      complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos',
      complex_norm_eq_re_of_nonneg _ hS.det_nonneg,
      complex_norm_eq_re_of_nonneg _ hS'.det_nonneg,psd_two_det_re _ hS,psd_two_det_re _ hS'] at h2
    exact h2
  rw [interface_det_norm _ _ _ hD,interface_det_norm _ _ _ hD',
    complex_norm_eq_re_of_nonneg _ hpos,complex_norm_eq_re_of_nonneg _ hpos'] at h3
  exact ⟨h0,hone 0,hone 1,htwo,h3⟩


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorSignedInterfaceV1 1821e8f918963ac5acd05e94d19c4e9a5a6a5eda -/
section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

theorem interface_det_signed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : IsUnit D) :
    (WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
        (Sum.inr 0) (Sum.inr 1)).det -
      (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      -(D.det * (-C*D⁻¹*B) 0 1) := by
  rw [directed_arc_block,det_sector_schur _ _ _ _ hD,two_terminal_det D B C hD]
  let S := -C*D⁻¹*B
  have he : (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)-C*D⁻¹*B =
      (!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S := by
    simp [S,sub_eq_add_neg,Matrix.neg_mul]
  rw [he,show -C*D⁻¹*B=S from rfl,←mul_sub,Matrix.det_fin_two,Matrix.det_fin_two]
  have h : ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 0 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 1 -
      ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 0 1 *
        ((!![0,0;1,0] : Matrix (Fin 2) (Fin 2) ℂ)+S) 1 0 -
      (S 0 0*S 1 1-S 0 1*S 1 0) = -S 0 1 := by
    simp [Matrix.add_apply]
    ring
  rw [h]
  ring



end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorPhysicalInvariantV4 1297d45baa1b15f239777bcb46372a575e336eae -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def oneTerminalEmbedding {ι : Type*} (k : Fin 2) : (ι ⊕ Fin 1) ↪ (ι ⊕ Fin 2) where
  toFun := fun u=>match u with | .inl v=>.inl v | .inr _=>.inr k
  inj' := by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · have he : u=v := Sum.inl.inj (show (Sum.inl u : ι ⊕ Fin 2)=Sum.inl v from h)
      subst v; rfl
    · contradiction
    · contradiction
    · have he : u=v := Subsingleton.elim _ _
      subst v; rfl

lemma fromBlocks_one_terminal_submatrix {ι : Type*}
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (k : Fin 2) :
    Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
      (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
      (oneTerminalEmbedding k) (oneTerminalEmbedding k) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;> rfl

lemma weightedPhase_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) :
    (WeightedDet.weightedPhaseMatrix R amp z).submatrix e e =
    WeightedDet.weightedPhaseMatrix (fun u v=>R (e u) (e v)) (fun u v=>amp (e u) (e v))
      (fun u v=>z (e u) (e v)) := by
  classical
  ext u v
  simp [WeightedDet.weightedPhaseMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

theorem sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).InvariantsLE
    (dataOf (sectorD p i (fun _ _=>0) t).det.re (sectorS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := sectorD p i θ t
  let D' := sectorD p i θ₀ t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hdpos' : 0<D'.det := sectorD_pos p i θ₀ hθ₀ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ hθ t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(sectorD p i θ₀ t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  change (dataOf D.det.re (sectorS p i θ t)).InvariantsLE
    (dataOf D'.det.re (sectorS p i θ₀ t))
  rw [sectorS_eq,sectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (sectorD p i θ t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (localAmp_nonneg t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ

theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (t : ℝ) (ht : 0≤t) :
    sectorS p i (fun _ _=>0) t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := sectorD p i θ t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := sectorS p i θ t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedPhysicalPhaseV2 7edb5e7af09ce1800608a0e56a4db6eac6c92e60 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- Physical matrix with arbitrary internal edge amplitudes and positive
diagonal loads, as produced by Schur elimination of another region. -/
noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(physicalAdj_hermitian H θ hθ f).apply i j]
  ring

lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,physicalAdj_same_color H θ f i j hc]

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

lemma loadedShift_as_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]

theorem loadedShift_gauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (zeroSpokePhase θ o) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (zeroSpokePhase θ o) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,phaseZ_gauge,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorBlockDiagonalV2 d715a07060a024abe3ec8269582dfcc987ffded8 -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorGlobalBlocksV4 f806606cc57444d5e227fd2e416fb02fe4e7410c -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorComplexV1 a90e699c26ec8bfbd0a4812a600eaa93781d7e79 -/
section

namespace Astra2.BenzenoidOneInterior

/-- An explicitly phased complex effective off-diagonal. -/
noncomputable def coreQ (x b φ : ℝ) : ℂ :=
  ⟨x-b*Real.cos φ, -(b*Real.sin φ)⟩

lemma coreQ_sq (x b φ : ℝ) :
    (coreQ x b φ).re^2 + (coreQ x b φ).im^2 =
    x^2+b^2-2*x*b*Real.cos φ := by
  calc
    _ = x^2-2*x*b*Real.cos φ + b^2 * (Real.sin φ^2+Real.cos φ^2) := by
      simp only [coreQ]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

lemma coreQ_triple (x b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (coreQ x b₁ φ₁ * coreQ x b₂ φ₂ * coreQ x b₃ φ₃).re =
    x^3 - x^2*(b₁*Real.cos φ₁+b₂*Real.cos φ₂+b₃*Real.cos φ₃) +
    x*(b₁*b₂*Real.cos (φ₁+φ₂)+b₂*b₃*Real.cos (φ₂+φ₃)+
      b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)) := by
  simp only [coreQ, Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add]
  ring

lemma hermitian_three_det_re (d₁ d₂ d₃ : ℝ) (z₁ z₂ z₃ : ℂ) :
    (Matrix.det
      (!![(d₁ : ℂ),z₁,star z₃; star z₁,(d₂ : ℂ),z₂;
          z₃,star z₂,(d₃ : ℂ)] : Matrix (Fin 3) (Fin 3) ℂ)).re =
    d₁*d₂*d₃ - d₃*(z₁.re^2+z₁.im^2) -
    d₁*(z₂.re^2+z₂.im^2) - d₂*(z₃.re^2+z₃.im^2) +
      2*(z₁*z₂*z₃).re := by
  simp [Matrix.det_fin_three, Complex.star_def, Complex.mul_re, Complex.mul_im]
  ring

noncomputable def coreMat (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  !![(d₁ : ℂ),coreQ x b₁ φ₁,star (coreQ x b₃ φ₃);
     star (coreQ x b₁ φ₁),(d₂ : ℂ),coreQ x b₂ φ₂;
     coreQ x b₃ φ₃,star (coreQ x b₂ φ₂),(d₃ : ℂ)]

lemma coreMat_det_re (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) :
    (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re =
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  unfold coreMat coreDet
  rw [hermitian_three_det_re, coreQ_sq, coreQ_sq, coreQ_sq, coreQ_triple]

theorem actual_three_sector_alignment
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁+x*b₂*(d₁-x)*rgap φ₂+x*b₃*(d₂-x)*rgap φ₃) ≤
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0)).re -
      (Matrix.det (coreMat x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃)).re := by
  rw [coreMat_det_re,coreMat_det_re]
  exact core_align_quantitative x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃
    hx hb₁ hb₂ hb₃ hd₁ hd₂ hd₃ hhalf hcomp


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorComplexGlueV3 73d76e8e96cf7355d00fd0a8f2d875c6248a218e -/
section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- The two terminal positions of sector i are i+1,i+2 modulo three. -/
def terminalBlockLift (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l => if k=i+1 then (if l=i+1 then S 0 0 else if l=i+2 then S 0 1 else 0)
     else if k=i+2 then (if l=i+1 then S 1 0 else if l=i+2 then S 1 1 else 0)
     else 0

noncomputable def gluedCore (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun k l=>(if k=l then 1 else 0)+(x:ℂ)+∑ i : Fin 3,terminalBlockLift i (S i) k l

lemma coreQ_arg (x : ℝ) (z : ℂ) : coreQ x ‖z‖ (-z).arg=(x:ℂ)+z := by
  have hr := Complex.norm_mul_cos_arg (-z)
  have hi := Complex.norm_mul_sin_arg (-z)
  rw [norm_neg,Complex.neg_re] at hr
  rw [norm_neg,Complex.neg_im] at hi
  apply Complex.ext
  · simp [coreQ,hr]
  · simp [coreQ,hi]

lemma coreQ_nonpos (x : ℝ) (z : ℂ) (hz : z≤0) :
    coreQ x ‖z‖ 0=(x:ℂ)+z := by
  have hn : 0≤-z := neg_nonneg.mpr hz
  have he := complex_norm_eq_re_of_nonneg (-z) hn
  rw [norm_neg,Complex.neg_re] at he
  have hi : z.im=0 := by
    have hh := (RCLike.nonneg_iff.mp hn).2
    simpa using hh
  apply Complex.ext <;> simp [coreQ,he,hi]

lemma gluedCore_eq_explicit (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x S =
      !![1+(x:ℂ)+S 2 0 0+S 1 1 1, (x:ℂ)+S 2 0 1, (x:ℂ)+S 1 1 0;
        (x:ℂ)+S 2 1 0,1+(x:ℂ)+S 2 1 1+S 0 0 0,(x:ℂ)+S 0 0 1;
        (x:ℂ)+S 1 0 1,(x:ℂ)+S 0 1 0,1+(x:ℂ)+S 0 1 1+S 1 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gluedCore,terminalBlockLift,Fin.sum_univ_three,Matrix.sum_apply,Matrix.add_apply] <;> ring

lemma gluedCore_phased (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖
        (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_arg,hdiag,hs] <;> ring

lemma gluedCore_aligned (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,(S i).PosSemidef) (hsign : ∀ i,S i 0 1≤0) :
    gluedCore x S =
      coreMat x (1+x+(S 2 0 0).re+(S 1 1 1).re)
        (1+x+(S 2 1 1).re+(S 0 0 0).re) (1+x+(S 0 1 1).re+(S 1 0 0).re)
        ‖S 2 0 1‖ ‖S 0 0 1‖ ‖S 1 0 1‖ 0 0 0 := by
  rw [gluedCore_eq_explicit]
  have hdiag (i : Fin 3) (j : Fin 2) : ((S i j j).re:ℂ)=S i j j :=
    (real_of_complex_nonneg _ ((hS i).diag_nonneg (i:=j))).symm
  have hs (i : Fin 3) : S i 1 0=star (S i 0 1) := ((hS i).isHermitian.apply 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMat,coreQ_nonpos,hsign,hdiag,hs] <;> ring

theorem glued_core_comparison (x : ℝ) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hx : 0≤x)
    (hS : ∀ i,(S i).PosSemidef) (hS' : ∀ i,(S' i).PosSemidef)
    (hs : ∀ i,(dataOf (d i) (S i)).Valid x) (hs' : ∀ i,(dataOf (d' i) (S' i)).Valid x)
    (hsign : ∀ i,S' i 0 1≤0)
    (hle : ∀ i,(dataOf (d i) (S i)).InvariantsLE (dataOf (d' i) (S' i))) :
    (∏ i,d i)*(gluedCore x S).det.re≤(∏ i,d' i)*(gluedCore x S').det.re := by
  rw [gluedCore_phased x S hS,gluedCore_aligned x S' hS' hsign,
    coreMat_det_re,coreMat_det_re]
  simp only [Fin.prod_univ_three]
  have he := three_sector_invariant_comparison x
    (dataOf (d 2) (S 2)) (dataOf (d' 2) (S' 2))
    (dataOf (d 0) (S 0)) (dataOf (d' 0) (S' 0))
    (dataOf (d 1) (S 1)) (dataOf (d' 1) (S' 1))
    (-S 2 0 1).arg (-S 0 0 1).arg (-S 1 0 1).arg hx
    (hs 2) (hs 0) (hs 1) (hs' 2) (hs' 0) (hs' 1) (hle 2) (hle 0) (hle 1)
  unfold gluedScore dataOf at he
  convert he using 1 <;> ring


end Astra2.BenzenoidOneInterior

end


/- Exact accepted private module BenzenoidOneInteriorGlobalSchurV3 30dbc6b1d59ae643034f1e50af1b41b9c487d898 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

/-- Every physical benzenoid with exactly one triply incident lattice vertex
    satisfies the shifted determinant comparison for all nonnegative shifts. -/
theorem actual_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(physicalShift H φ (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H φ Subtype.val) (fun u : verts H=>u.val.2.2) s
      (physicalAdj_hermitian H φ hφ Subtype.val) (physicalAdj_same_color H φ Subtype.val) t
  rw [←physicalShift_gauge_det H θ (a,b,s) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    full_physical_det_factorization p ψ hψ hψg t,
    full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(sectorD p i φ t).det = ((∏ i : Fin 3,(sectorD p i φ t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (sectorD_pos p i φ hφ t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).1
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  · intro i; exact (sectorS_psd_valid p i ψ hψ t).2
  · intro i; exact (sectorS_psd_valid p i θ₀ hθ₀ t).2
  · intro i; exact sector_zero_sign hB huniq p i t ht
  · intro i; exact sector_invariants_compare hB huniq p i ψ hψ t ht


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidOneInteriorCoulsonV1 f48208957242a43ed1a7a32fab668e40611a41b0 -/
section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorSpectrumV1 e11fc25588b1d6c919b251a832e4b7a24a3200ea -/
section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidOneInteriorEnergyV2 2cdc815fc99c48297532e548dad190f4b878d2e3 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

lemma scaled_eq_physicalShift (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    FluxSpectrum.scaled (hamiltonian H θ) t = physicalShift H θ (Subtype.val : verts H→Vertex) (t⁻¹) := by
  rw [hamiltonian_eq_physicalAdj]
  simp [FluxSpectrum.scaled,physicalShift,div_eq_mul_inv]

/-- Every unweighted physical benzenoid with exactly one triple lattice vertex,
    with arbitrary finite size and arbitrary antisymmetric phases, has its
    maximum Hückel energy at zero flux. -/
theorem one_interior_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨p⟩ := actual_one_interior_partition H hB a b s htri huniq
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj]
    exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
    exact actual_one_interior_det_compare hB huniq p θ hθ _ (inv_nonneg.mpr ht.le)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedLayoutGeometryV1 61bb5a6542c0a52c0317646d0a78b05b3fc8e48b -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Root membership, cover and cross-interface constraints are sufficient
for the physical Schur assembly. A designated sector may itself have a
complete interior triangle, so an ordinary singleton-graft assumption
is neither imposed nor asserted. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  root_mem : ∀ i,core i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,cellGraph.Adj u v→u=core i∧v=core j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
/- Adapted actual geometry: BenzenoidOneInteriorSectorVerticesV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  p.root_mem i

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorIncidenceV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorParityV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorVertexEquivV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorPhysicalIncidenceV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidSharedLayoutMatrixV2 3525a25c7f1205d29f83a931782f80c1ab4d3afe -/
section

/- Adapted actual physical matrix proof: BenzenoidOneInteriorActualSectorDataV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def sectorInternalAdj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalAdj (p.part i) θ Subtype.val

noncomputable def sectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  physicalShift (p.part i) θ Subtype.val t

noncomputable def sectorZ {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (j : Fin 2) : ℂ :=
  phaseZ θ (nextInInterior p i j).val (terminal a b s (sectorEnds i j))

noncomputable def sectorB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (Fin 2) ℂ :=
  terminalCouplingB (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (sectorInterior p i) ℂ :=
  terminalCouplingC (nextInInterior p i) (sectorZ p i θ) t

noncomputable def sectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (sectorD p i θ t) t

lemma sectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    sectorS p i θ t= -sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t := by
  simp [sectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

lemma sectorInternalAdj_hermitian {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) : (sectorInternalAdj p i θ).IsHermitian :=
  physicalAdj_hermitian _ _ hθ _

lemma sectorInternalAdj_same {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u v : sectorInterior p i) (h : u.val.2.2=v.val.2.2) : sectorInternalAdj p i θ u v=0 :=
  physicalAdj_same_color _ _ _ _ _ h

theorem sectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) : 0 < (sectorD p i θ t).det :=
  bipartite_det_positive (sectorInternalAdj p i θ) (fun u=>u.val.2.2) s
    (sectorInternalAdj_hermitian p i θ hθ) (sectorInternalAdj_same p i θ) t

noncomputable def nextSameColor {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    {u : sectorInterior p i // ¬u.val.2.2≠s} :=
  ⟨nextInInterior p i j,not_not.mpr (next_color a b s i j)⟩

lemma nextSameColor_inj {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextSameColor p i) :=
  fun _ _ h=>nextInInterior_injective p i (congrArg Subtype.val h)

noncomputable def sectorP {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  ((1+t^2 • (Eᴴ*E))⁻¹).submatrix (nextSameColor p i) (nextSameColor p i)

theorem sectorP_contraction {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    (sectorP p i θ t).PosSemidef ∧ (1-sectorP p i θ t).PosSemidef := by
  classical
  let E := bipartiteBlock (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj p i θ)
  have hc := gram_inverse_contraction E (t^2) (sq_nonneg t)
  let e := nextSameColor p i
  have he : Function.Injective e := nextSameColor_inj p i
  refine ⟨hc.1.submatrix e,?_⟩
  have hh := hc.2.submatrix e
  have hform : ((1-(1+t^2 • (Eᴴ*E))⁻¹).submatrix e e) =
      (1-sectorP p i θ t) := by
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,sectorP]
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : e j=e k ↔ j=k := he.eq_iff
    simp only [h]
    rfl
  rwa [hform] at hh

theorem sectorS_is_gram {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    sectorS p i θ t=gramSector (sectorP p i θ t) (sectorZ p i θ) (t^2) := by
  ext j k
  unfold sectorS
  rw [effectiveSector_apply]
  have h := bipartite_same_color_inverse (sectorInternalAdj p i θ)
    (fun u : sectorInterior p i=>u.val.2.2) s (sectorInternalAdj_hermitian p i θ hθ)
    (sectorInternalAdj_same p i θ) t (nextSameColor p i j) (nextSameColor p i k)
  change (sectorD p i θ t)⁻¹ (nextInInterior p i j) (nextInInterior p i k) = _ at h
  rw [h]
  rfl

theorem sectorS_psd_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    (sectorS p i θ t).PosSemidef ∧
      (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).Valid (t^2) := by
  have hP := sectorP_contraction p i θ t
  have hD : 0 < (sectorD p i θ t).det.re :=
    (RCLike.pos_iff.mp (sectorD_pos p i θ hθ t)).1
  have hz : ∀ j,‖sectorZ p i θ j‖=1 := fun j=>phaseZ_norm θ _ _
  rw [sectorS_is_gram p i θ hθ t]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) hD hz hP.1 hP.2⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorLocalMatrixV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def localPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ↪ Vertex :=
  ⟨fun j=>(localSectorVertex p i j).val,
    fun _ _ h=>(localSectorVertex_bijective p i).1 (Subtype.ext h)⟩

lemma localPhysicalEmbedding_inl {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    localPhysicalEmbedding p i (.inl u)=u.val := rfl

lemma localPhysicalEmbedding_inr {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    localPhysicalEmbedding p i (.inr j)=terminal a b s (sectorEnds i j) := rfl

lemma sector_terminal_edge_local {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  rw [actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

lemma sector_B_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (terminal a b s (sectorEnds i j)) else 0) := by
  classical
  have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i j)) ↔
      u=nextInInterior p i j :=
    ⟨fun h=>(sector_terminal_edge_local p i j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((sector_terminal_edge_local p i j u).mpr h)⟩
  rw [he]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorB,terminalCouplingB,sectorZ]
  · simp [sectorB,terminalCouplingB,h]

lemma sector_C_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (j : Fin 2) (t : ℝ) :
    sectorC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (terminal a b s (sectorEnds i j)) u.val else 0) := by
  classical
  rw [sector_terminal_edge_local p i j u]
  by_cases h : u=nextInInterior p i j
  · subst u; simp [sectorC,terminalCouplingC,sectorZ,phaseZ_star θ hθ]
  · simp [sectorC,terminalCouplingC,h]

noncomputable def localAmp {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (t : ℝ) (u v : ι ⊕ κ) : ℝ :=
  if u=v then (match u with | .inl _=>1 | .inr _=>0) else t

lemma localAmp_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (t : ℝ)
    (ht : 0≤t) (u v : ι ⊕ κ) : 0≤localAmp t u v := by
  unfold localAmp
  split
  · cases u <;> norm_num
  · exact ht

theorem local_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (localAmp t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [sectorD,localAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (physicalShift_weighted (p.part i) θ (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,localAmp,localPhysicalEmbedding_inr,hno,h]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorGlobalBlocksV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def globalPhysicalEmbedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ↪ Vertex :=
  ⟨fun u=>(globalSectorVertex p u).val,fun _ _ h=>(globalSectorVertex_bijective p).1 (Subtype.ext h)⟩

lemma globalPhysicalEmbedding_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : sectorInterior p i) :
    globalPhysicalEmbedding p (.inl ⟨i,u⟩)=u.val := rfl

lemma globalPhysicalEmbedding_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (k : Fin 3) :
    globalPhysicalEmbedding p (.inr (.inl k))=terminal a b s k := rfl

lemma globalPhysicalEmbedding_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (u : Unit) :
    globalPhysicalEmbedding p (.inr (.inr u))=(a,b,s) := rfl

noncomputable def globalShift {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (ThreeSectorIndex p) (ThreeSectorIndex p) ℂ :=
  physicalShift H θ (globalPhysicalEmbedding p) t

noncomputable def globalB {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 3,sectorInterior p i) (Fin 3 ⊕ Unit) ℂ := fun u v=>
      globalShift p θ t (.inl u) (.inr v)

noncomputable def globalC {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 3 ⊕ Unit) (Σ i : Fin 3,sectorInterior p i) ℂ := fun u v=>
      globalShift p θ t (.inr u) (.inl v)

noncomputable def centralBlock (t : ℝ) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℂ)
    (fun _ _=>Complex.I*(t:ℂ)) (fun _ _=>Complex.I*(t:ℂ)) (1 : Matrix Unit Unit ℂ)

theorem globalShift_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    globalShift p θ t = Matrix.fromBlocks
      (Matrix.blockDiagonal' (fun i=>sectorD p i θ t))
      (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq]
      unfold globalShift sectorD physicalShift
      simp only [Matrix.add_apply,Matrix.smul_apply,physicalAdj,globalPhysicalEmbedding_internal,internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne (fun k : Fin 3=>sectorD p k θ t) u v h]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,he,hh]
  · rfl
  · rfl
  · rcases u with u|u <;> rcases v with v|v
    · have hno : ¬IsEdge H (terminal a b s u) (terminal a b s v) := by
        intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,centralBlock,hno,Matrix.one_apply]
      change (if u=v then (1:ℂ) else 0)=(1:Matrix (Fin 3) (Fin 3) ℂ) u v
      rw [Matrix.one_apply]
    · have he : IsEdge H (terminal a b s u) (a,b,s) :=
        physical_edge_symm ((actual_center_neighbors p _).mpr ⟨u,rfl⟩)
      have hz : θ (terminal a b s u) (a,b,s)=0 := by rw [hθ,hg,neg_zero]
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hz]
      rfl
    · have he : IsEdge H (a,b,s) (terminal a b s v) :=
        (actual_center_neighbors p _).mpr ⟨v,rfl⟩
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_terminal,globalPhysicalEmbedding_center,
        centralBlock,he,phaseZ,hg]
      rfl
    · cases u; cases v
      simp [globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_center,centralBlock,IsEdge]
      change (1:ℂ)=(1:Matrix Unit Unit ℂ) () ()
      simp

noncomputable def extendB {ι : Type*} (i : Fin 3) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 3 ⊕ Unit) ℂ := fun u v=>match v with
    | .inl k=>if k=i+1 then B u 0 else if k=i+2 then B u 1 else 0
    | .inr _=>0

noncomputable def extendC {ι : Type*} (i : Fin 3) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 3 ⊕ Unit) ι ℂ := fun u v=>match u with
    | .inl k=>if k=i+1 then C 0 v else if k=i+2 then C 1 v else 0
    | .inr _=>0

lemma globalB_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i k))=sectorB p i θ t u k := by
  classical
  rw [sector_B_entry]
  simp [globalB,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,
    globalPhysicalEmbedding_terminal,internal_edge_iff_sector p i u]

lemma globalC_terminal_entry {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : sectorInterior p i) (k : Fin 2) (t : ℝ) :
    globalC p θ t (.inl (sectorEnds i k)) ⟨i,u⟩=sectorC p i θ t k u := by
  classical
  rw [sector_C_entry _ _ _ hθ]
  have h : IsEdge H (terminal a b s (sectorEnds i k)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((internal_edge_iff_sector p i u _).mpr (physical_edge_symm he))⟩
  simp [globalC,globalShift,physicalShift,physicalAdj,globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,h]

theorem globalB_rowBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (globalB p θ t) i=extendB i (sectorB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno : ¬IsEdge H u.val (terminal a b s i) :=
        fun h=>sector_internal_missing_terminal_noedge p i u (physical_edge_symm h)
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalB p θ t ⟨i,u⟩ (.inl (sectorEnds i j))=_
      rw [globalB_terminal_entry]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendB,sectorEnds,hneq]
  · have hno : ¬IsEdge H u.val (a,b,s) := fun h=>sector_internal_not_center_edge p i u (physical_edge_symm h)
    simp [rowBlock,extendB,globalB,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]

theorem globalC_colBlock {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (globalC p θ t) i=extendC i (sectorC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h : k=i
    · subst k
      have hno := sector_internal_missing_terminal_noedge p i u
      have h0 := sectorEnds_ne i 0
      have h1 := sectorEnds_ne i 1
      change i≠i+1 at h0
      change i≠i+2 at h1
      simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
        globalPhysicalEmbedding_internal,globalPhysicalEmbedding_terminal,hno,h0,h1]
    · obtain ⟨j,hj⟩ := sectorEnds_cover i k (Ne.symm h)
      subst k
      change globalC p θ t (.inl (sectorEnds i j)) ⟨i,u⟩=_
      rw [globalC_terminal_entry _ _ _ hθ]
      have hneq : i+2≠i+1 := by fin_cases i <;> decide
      fin_cases j <;> simp [extendC,sectorEnds,hneq]
  · have hno := sector_internal_not_center_edge p i u
    simp [colBlock,extendC,globalC,globalShift,physicalShift,physicalAdj,
      globalPhysicalEmbedding_internal,globalPhysicalEmbedding_center,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual physical matrix proof: BenzenoidOneInteriorGlobalSchurV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

def liftSector4 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (terminalBlockLift i S) (0 : Matrix (Fin 3) Unit ℂ)
    (0 : Matrix Unit (Fin 3) ℂ) (0 : Matrix Unit Unit ℂ)

theorem extend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 3)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    extendC i C*P*extendB i B=liftSector4 i (C*P*B) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;>
      simp [extendC,extendB,liftSector4,terminalBlockLift,Matrix.mul_apply]
  · simp [extendB,Matrix.mul_apply,liftSector4]
  · simp [extendC,Matrix.mul_apply,liftSector4]
  · simp [extendC,extendB,Matrix.mul_apply,liftSector4]

lemma liftSector4_neg (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    liftSector4 i (-S) = -liftSector4 i S := by
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · fin_cases i <;> fin_cases u <;> fin_cases v <;> simp [liftSector4,terminalBlockLift,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]
  · simp [liftSector4,Matrix.neg_apply]

theorem globalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>sectorD p i θ t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (sectorS p i θ t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,sectorS_eq]
  congr 1
  simp [Matrix.neg_mul]

noncomputable def sectorTerminalSum (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ := fun u v=>(if u=v then 1 else 0)+∑ i : Fin 3,terminalBlockLift i (S i) u v

lemma centralBlock_add_lifts (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) =
    Matrix.fromBlocks (sectorTerminalSum S)
      (Matrix.of (fun (_ : Fin 3) (_ : Unit)=>Complex.I*(t:ℂ)))
      (Matrix.of (fun (_ : Unit) (_ : Fin 3)=>Complex.I*(t:ℂ))) (1 : Matrix Unit Unit ℂ) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [centralBlock,liftSector4,Matrix.add_apply,Matrix.sum_apply]
  · change (1:Matrix (Fin 3) (Fin 3) ℂ) u v+∑ i : Fin 3,terminalBlockLift i (S i) u v =
      (sectorTerminalSum S) u v
    simp [sectorTerminalSum,Matrix.one_apply]
  all_goals rfl

lemma centralBlock_det_eliminate (t : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    (centralBlock t+((∑ i : Fin 3,liftSector4 i (S i)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ)).det=(gluedCore (t^2) S).det := by
  rw [centralBlock_add_lifts]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext u v
  simp [sectorTerminalSum,gluedCore,Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Genuine full physical determinant, indexed by all original vertices,
    decomposed into the three internal determinants and the three-terminal
    Hermitian Schur core. -/
theorem full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (hg : ∀ v,θ (a,b,s) v=0) (t : ℝ) :
    (physicalShift H θ (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(sectorD p i θ t).det)*(gluedCore (t^2) (fun i=>sectorS p i θ t)).det := by
  classical
  have hg' : (physicalShift H θ (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=globalShift p θ t := by
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,physicalShift,physicalAdj,globalShift,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    globalShift_fromBlocks p θ hθ hg t]
  have hD (i : Fin 3) : IsUnit (sectorD p i θ t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,globalSchur_sum p θ hθ t,sub_neg_eq_add,centralBlock_det_eliminate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase


end


/- Exact accepted private module BenzenoidSharedWeightedSectorV1 e154a6278d662fd6eee2ad90fb66284ba440f423 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedSectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  loadedShift (p.part i) θ w r Subtype.val t

noncomputable def loadedSectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (loadedSectorD p i θ w r t) t

lemma loadedSectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedSectorS p i θ w r t= -sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t := by
  simp [loadedSectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

theorem loadedSectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    0<(loadedSectorD p i θ w r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t

theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidWeightedPhysicalSectorV2 0d599696d1bb2af55ae393e49056f58ef144c0bb -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def loadedSectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  loadedShift (p.part i) θ w r Subtype.val t

noncomputable def loadedSectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (loadedSectorD p i θ w r t) t

lemma loadedSectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedSectorS p i θ w r t= -sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t := by
  simp [loadedSectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]

theorem loadedSectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    0<(loadedSectorD p i θ w r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t

theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  weighted_sector_valid (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)

noncomputable def loadedLocalAmp {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ)
    (u v : sectorInterior p i ⊕ Fin 2) : ℝ :=
  if u=v then (match u with | .inl z=>(r z.val)^2 | .inr _=>0)
  else t*w (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)

lemma loadedLocalAmp_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,0≤w u v) (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t)
    (u v : sectorInterior p i ⊕ Fin 2) : 0≤loadedLocalAmp p i w r t u v := by
  unfold loadedLocalAmp
  split
  · cases u <;> positivity
  · exact mul_nonneg ht (hw _ _)

theorem loaded_sector_matrix_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (t : ℝ) :
    Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t)
      (0 : Matrix (Fin 2) (Fin 2) ℂ) =
    WeightedDet.weightedPhaseMatrix (fun u v=>IsEdge (p.part i) (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v))
      (loadedLocalAmp p i w r t) (fun u v=>phaseZ θ (localPhysicalEmbedding p i u) (localPhysicalEmbedding p i v)) := by
  classical
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · simpa [loadedSectorD,loadedLocalAmp,WeightedDet.weightedPhaseMatrix,localPhysicalEmbedding_inl] using
      congrFun (congrFun (loadedShift_as_weighted (p.part i) θ w r
        (Subtype.val : sectorInterior p i → Vertex) t) u) v
  · rw [Matrix.fromBlocks_apply₁₂,sector_B_entry]
    have he : IsEdge (p.part i) u.val (terminal a b s (sectorEnds i v)) ↔ u=nextInInterior p i v :=
      ⟨fun h=>(sector_terminal_edge_local p i v u).mp (physical_edge_symm h),
        fun h=>physical_edge_symm ((sector_terminal_edge_local p i v u).mpr h)⟩
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inl_ne_inr,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,he,loadedLocalAmp]
    by_cases h : u=nextInInterior p i v
    · subst u; simp [hterm]
    · simp [h]
  · rw [Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    rw [WeightedDet.weightedPhaseMatrix]
    simp only [Sum.inr_ne_inl,if_false,localPhysicalEmbedding_inl,localPhysicalEmbedding_inr,
      sector_terminal_edge_local,loadedLocalAmp]
    by_cases h : v=nextInInterior p i u
    · subst v; simp [hw _ _,hterm]
    · simp [h]
  · have hno : ¬ IsEdge (p.part i) (terminal a b s (sectorEnds i u)) (terminal a b s (sectorEnds i v)) := by
      intro h; exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,loadedLocalAmp,localPhysicalEmbedding_inr,hno,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedGlobalBlocksV2 62318853646a11303a31555a29a5040435ca163e -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]

theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]

theorem loadedGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    loadedShift H θ w r (globalPhysicalEmbedding p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))
        (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  have hcore (k : Fin 3 ⊕ Unit) : unloadedAt w r (globalPhysicalEmbedding p (.inr k)) := by
    rcases k with k|k
    · exact htm k
    · exact hc
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedSectorD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,he,hh]
  · rw [loaded_unloaded_col H θ w r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    have he := congrFun (congrFun (globalShift_fromBlocks p θ hθ hg t) (.inr u)) (.inr v)
    exact he

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedWeightedGlobalBlocksV1 5e6d198f14abc41c8b409e4de9e98c47f761b4c8 -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem loadedGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    loadedShift H θ w r (globalPhysicalEmbedding p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))
        (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  have hcore (k : Fin 3 ⊕ Unit) : unloadedAt w r (globalPhysicalEmbedding p (.inr k)) := by
    rcases k with k|k
    · exact htm k
    · exact hc
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedSectorD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,he,hh]
  · rw [loaded_unloaded_col H θ w r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    have he := congrFun (congrFun (globalShift_fromBlocks p θ hθ hg t) (.inr u)) (.inr v)
    exact he

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidSharedWeightedGlobalSchurV1 72dc7d5cb09983354492b397d10cdb2dc69a7a46 -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (loadedSectorS p i θ w r t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,loadedSectorS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem loaded_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(loadedSectorD p i θ w r t).det)*(gluedCore (t^2) (fun i=>loadedSectorS p i θ w r t)).det := by
  classical
  have hg' : (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=loadedShift H θ w r (globalPhysicalEmbedding p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    loadedGlobal_fromBlocks p θ hθ hg w r hc htm t]
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,loadedGlobalSchur_sum p θ hθ w hw r hr t,sub_neg_eq_add,centralBlock_det_eliminate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidSharedCellOppositeV3 9c4ed23250c3335252c3f273c2495282a7961a74 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- Two distinct complete cell triangles using same-colour corners of
one common hexagon automatically contain a third complete triangle.
This excludes same-colour shared-cell configurations for exactly two
interior vertices, without a size restriction. -/
theorem shared_same_colour_forces_third (H : Finset Cell) (c : Cell) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : c∈cellsOf u) (hcv : c∈cellsOf v)
    (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  obtain ⟨a,b⟩ := c
  have U := (corner_iff (a,b) u).mpr hcu
  have V := (corner_iff (a,b) v).mpr hcv
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at U V
  rcases U with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases V with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (hne rfl)
  · refine ⟨(a-1,b,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · refine ⟨(a,b-1,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · refine ⟨(a-1,b,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · exact False.elim (hne rfl)
  · refine ⟨(a-1,b-1,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · refine ⟨(a,b-1,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · refine ⟨(a-1,b-1,false),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · exact False.elim (hne rfl)
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · exact False.elim (hne rfl)
  · refine ⟨(a-1,b,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · refine ⟨(a,b-1,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · refine ⟨(a-1,b,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · exact False.elim (hne rfl)
  · refine ⟨(a,b,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · simp at hcol
  · simp at hcol
  · simp at hcol
  · refine ⟨(a,b-1,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · refine ⟨(a,b,true),?_,?_,?_⟩
    · simp only [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,sub_add_cancel] at hu hv ⊢
      tauto
    · simp
    · simp
  · exact False.elim (hne rfl)

def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))

/-- The nonadjacent, non-disjoint two-triple case has precisely opposite
corners of the common cell, not a second same-colour configuration. -/
theorem two_shared_nonadjacent_opposite (H : Finset Cell) (a b : ℤ) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  have hcol : u.2.2≠v.2.2 := by
    intro h
    obtain ⟨w,hw,hwu,hwv⟩ := shared_same_colour_forces_third H (a,b) u v hu hv hcu hcv hne h
    exact (huniq w hw).elim hwu hwv
  have U := (corner_iff (a,b) u).mpr hcu
  have V := (corner_iff (a,b) v).mpr hcv
  simp only [corners,Finset.mem_insert,Finset.mem_singleton] at U V
  rcases U with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases V with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp_all [oppositeOnCell,lace_up,lace_down,Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidFigureEightTreeV1 f2c22fab47cc04813b1a596bbe9e15d5e724739d -/
section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- Two complete triangles meeting in one common vertex, no extra
adjacencies among their four tips. -/
def figureEightAdj (i j : Fin 5) : Prop :=
  i≠j ∧ (i=0∨j=0∨(i=1∧j=2)∨(i=2∧j=1)∨(i=3∧j=4)∨(i=4∧j=3))

/-- If every cycle lies in a genuine figure-eight core, delete its two
tip-tip edges. The remaining graph is a genuine spanning tree. -/
theorem figure_eight_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ a b,p.toSubgraph.Adj a b → (∃ i,a=r i) ∧ (∃ j,b=r j)) :
    ((G.deleteEdges {s(r 1,r 2)}).deleteEdges {s(r 3,r 4)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have spoke1 (i : Fin 5) (hi : i≠0) : G1.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 0 i).mpr ⟨hi.symm,Or.inl rfl⟩,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have spoke2 (i : Fin 5) (hi : i≠0) : G2.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨spoke1 i hi,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hnb1 : ¬G.IsBridge s(r 1,r 2) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke1 1 (by decide)).symm.reachable.trans (spoke1 2 (by decide)).reachable
  have hc1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hnb2 : ¬G1.IsBridge s(r 3,r 4) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke2 3 (by decide)).symm.reachable.trans (spoke2 4 (by decide)).reachable
  refine ⟨hc1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have no12 : ¬G2.Adj (r 1) (r 2) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).2 (Set.mem_singleton _)
  have no34 : ¬G2.Adj (r 3) (r 4) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hstar (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠r 0) : b=r 0 := by
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ :=
      hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
    have h := p.toSubgraph.adj_sub hab
    obtain ⟨_,H⟩ := (hcore i j).mp (hle h)
    rcases H with h0|h0|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (ha (congrArg r h0))
    · exact congrArg r h0
    · exact False.elim (no12 h)
    · exact False.elim (no12 h.symm)
    · exact False.elim (no34 h)
    · exact False.elim (no34 h.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V,a≠r 0 ∧ a∈p.support := by
    by_cases h : u=r 0
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hsub : p.toSubgraph.neighborSet a⊆({r 0}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (hstar a b hb ha)
  have hc := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidSharedFigureEightGeometryV1 217528c1c4fe90cae6dc561721275f9bbc7b251b -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph

/-- Canonical orientation of the two opposite complete corners of
one physical shared cell. The common cell is root 0. -/
def sharedCore (a b : ℤ) (k : Fin 3) : Fin 5 → Cell :=
  if k=0 then ![(a,b),(a+1,b),(a,b+1),(a-1,b),(a,b-1)]
  else if k=1 then ![(a,b),(a-1,b),(a-1,b+1),(a+1,b-1),(a+1,b)]
  else ![(a,b),(a,b-1),(a+1,b-1),(a-1,b+1),(a,b+1)]

def sharedLeft (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a,b,true),(a-1,b,true),(a,b-1,true)] k
def sharedRight (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a-1,b-1,false),(a,b-1,false),(a-1,b,false)] k

lemma sharedCore_injective (a b : ℤ) (k : Fin 3) : Function.Injective (sharedCore a b k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [sharedCore,Prod.mk.injEq] <;> omega

lemma sharedCore_left (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedLeft a b k)={sharedCore a b k 0,sharedCore a b k 1,sharedCore a b k 2} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedLeft,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_right (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedRight a b k)={sharedCore a b k 0,sharedCore a b k 3,sharedCore a b k 4} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedRight,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_image (a b : ℤ) (k : Fin 3) :
    Finset.univ.image (sharedCore a b k)=cellsOf (sharedLeft a b k)∪cellsOf (sharedRight a b k) := by
  rw [sharedCore_left,sharedCore_right]
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro ((rfl|rfl|rfl)|(rfl|rfl|rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

lemma sharedCore_adj (a b : ℤ) (k : Fin 3) (i j : Fin 5) :
    cellGraph.Adj (sharedCore a b k i) (sharedCore a b k j) ↔ figureEightAdj i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [sharedCore,figureEightAdj,grid_neighbors,Prod.mk.injEq] <;> omega

theorem oppositeOnCell_canonical {a b : ℤ} {u v : Vertex} (h : oppositeOnCell a b u v) :
    ∃ k : Fin 3,(u=sharedLeft a b k∧v=sharedRight a b k)∨
      (v=sharedLeft a b k∧u=sharedRight a b k) := by
  rcases h with h|h|h|h|h|h
  · exact ⟨0,Or.inl h⟩
  · exact ⟨1,Or.inl h⟩
  · exact ⟨2,Or.inl h⟩
  · exact ⟨0,Or.inr h⟩
  · exact ⟨1,Or.inr h⟩
  · exact ⟨2,Or.inr h⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidClusterPartitionV1 807a60c685fe73ef3216e0ec5288bb89ab8d5c54 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition a physical cell set by three designated disjoint base clusters
    in a single-edge graft history. Cross-cluster adjacencies remain original root edges. -/
structure ClusterPartition (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells (base i) (part i)
  root_mem : ∀ i,core i∈part i
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem cluster_partition_of_graft (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell)
    (C H : Finset Cell)
    (hroot : ∀ i,core i∈base i)
    (hcover : ∀ c,c∈C↔∃ i,c∈base i)
    (hdisj : ∀ i j,i≠j→Disjoint (base i) (base j))
    (hcross : ∀ i j,i≠j→∀ u∈base i,∀ v∈base j,
      cellGraph.Adj u v→u=core i∧v=core j)
    (h : GraftedCells C H) : Nonempty (ClusterPartition base core H) := by
  classical
  induction h with
  | base => exact ⟨⟨base,fun _=>GraftedCells.base,hroot,hcover,hdisj,hcross⟩⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro j
      exact (inNew j _).mpr (Or.inl (p.root_mem j))
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedClusterBaseV2 816fcf80101e90ca87dd34726d12bdf18f469a27 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

def leftA (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).1
def leftB (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).2.1

def sharedIndex (k : Fin 3) : Fin 3 := ![2,0,1] k

def sharedBase (a b : ℤ) (k : Fin 3) (i : Fin 3) : Finset Cell :=
  if i=sharedIndex k then cellsOf (sharedRight a b k)
  else {coreCells (leftA a b k) (leftB a b k) true i}

lemma sharedLeft_coords (a b : ℤ) (k : Fin 3) :
    sharedLeft a b k=(leftA a b k,leftB a b k,true) := by
  fin_cases k <;> rfl

lemma sharedIndex_root (a b : ℤ) (k : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true (sharedIndex k)=(a,b) := by
  fin_cases k <;> simp [leftA,leftB,sharedLeft,sharedIndex,coreCells]

lemma sharedBase_root (a b : ℤ) (k i : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true i∈sharedBase a b k i := by
  fin_cases k <;> fin_cases i <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf]

lemma sharedBase_cover (a b : ℤ) (k : Fin 3) (c : Cell) :
    c∈Finset.univ.image (sharedCore a b k)↔∃ i : Fin 3,c∈sharedBase a b k i := by
  rw [sharedCore_image]
  obtain ⟨x,y⟩ := c
  fin_cases k <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma sharedBase_disj (a b : ℤ) (k i j : Fin 3) (hij : i≠j) :
    Disjoint (sharedBase a b k i) (sharedBase a b k j) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  obtain ⟨x,y⟩ := c
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Prod.mk.injEq] <;> omega

lemma sharedBase_cross (a b : ℤ) (k i j : Fin 3) (hij : i≠j)
    (u : Cell) (hu : u∈sharedBase a b k i) (v : Cell) (hv : v∈sharedBase a b k j)
    (he : cellGraph.Adj u v) :
    u=coreCells (leftA a b k) (leftB a b k) true i ∧
    v=coreCells (leftA a b k) (leftB a b k) true j := by
  obtain ⟨x,y⟩ := u
  obtain ⟨z,w⟩ := v
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidTwoAdjacentCrossInverseV1 7530525c45b554798fe828149b5dc4f046cc5fd5 -/
section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Resolvent of a skew-Hermitian shift has both row and column Gram
 matrices equal to its Hermitian real part.  This is the exact estimate
 needed for opposite-colour terminal neighbors; they need not be distinct. -/
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]

lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩

end Astra2.BenzenoidTwoAdjacent

end


/- Exact accepted private module BenzenoidDisjointNarrowHelpersV1 815afef9012bd1451dd192216ac7cd331616ed86 -/
section

/- Only the actual generic phase, cross correction, and gauge lemmas
needed for separated bodies. No four-sector Fourier/routing machinery. -/
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidTwoAdjacent

lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]

lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H

lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Opposite-colour effective two-terminal Schur correction has real
nonnegative diagonal and skew-Hermitian off-diagonal; its determinant is
the plus-sign principal invariant. -/
theorem cross_two_det_formula (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    real_of_complex_nonneg _ (hdiag 0),real_of_complex_nonneg _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl

end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Exact opposite-colour effective sector. Every cross modulus has the
two required diagonal contraction bounds; the off-diagonal entries are
skew-Hermitian rather than a positive contraction. -/
theorem effective_cross_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : 0<D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ))
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ)
    (hz : ∀ i,‖z i‖=1)
    (hRdiag : ∀ i, star (D⁻¹ (e i) (e i))=D⁻¹ (e i) (e i))
    (hRcross : star (D⁻¹ (e 1) (e 0))= -D⁻¹ (e 0) (e 1)) :
    (∀ i,0≤effectiveSector e z D t i i) ∧
    star (effectiveSector e z D t 1 0) = -effectiveSector e z D t 0 1 := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt hD)
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hDiag (i : Fin 2) : 0≤R i i := by
    have H := cross_inverse_entry_bounds D hD' hreal (e i) (e i)
    have Hr : 0≤(R i i).re := (sq_nonneg _).trans H.1
    have Hi := congrArg Complex.im (hRdiag i)
    change (star (R i i)).im=(R i i).im at Hi
    simp only [Complex.star_def,Complex.conj_im] at Hi
    exact RCLike.nonneg_iff.mpr ⟨Hr,by change (R i i).im=0; linarith only [Hi]⟩
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hz]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hRcross
    rw [H]
    ring
  rw [hS]
  exact ⟨hSdiag,hSkew⟩

end Astra2.BenzenoidTwoAdjacent

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


end


/- Exact accepted private module BenzenoidPortLoadMatrixV6 68ec21187e96d76496d3cce5471e77177e286998 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def portLoadR (a b : Vertex) (α β : ℝ) (u : Vertex) : ℝ := by
  classical
  exact if u=a then Real.sqrt (1+α) else if u=b then Real.sqrt (1+β) else 1

noncomputable def portWeight (a b : Vertex) (w : ℝ) (u v : Vertex) : ℝ := by
  classical
  exact if (u=a ∧ v=b) ∨ (u=b ∧ v=a) then w else 1

noncomputable def portPhase (a b : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (u v : Vertex) : ℝ := by
  classical
  exact if u=a ∧ v=b then φ else if u=b ∧ v=a then -φ else θ u v

noncomputable def physicalPortLift {H : Finset Cell} (a b : verts H)
    (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (verts H) (verts H) ℂ := by
  classical
  exact fun u v=>if u=a then (if v=a then S 0 0 else if v=b then S 0 1 else 0)
     else if u=b then (if v=a then S 1 0 else if v=b then S 1 1 else 0) else 0

lemma portLoadR_ge_one (a b : Vertex) (α β : ℝ) (ha : 0≤α) (hb : 0≤β) (u : Vertex) :
    1≤portLoadR a b α β u := by
  classical
  unfold portLoadR
  split_ifs
  · have H := Real.sq_sqrt (show 0≤1+α by positivity)
    have h := Real.sqrt_nonneg (1+α)
    nlinarith
  · have H := Real.sq_sqrt (show 0≤1+β by positivity)
    have h := Real.sqrt_nonneg (1+β)
    nlinarith
  · exact le_rfl

lemma portWeight_symm (a b : Vertex) (w : ℝ) (u v : Vertex) :
    portWeight a b w v u=portWeight a b w u v := by
  classical
  by_cases h : (u=a ∧ v=b) ∨ (u=b ∧ v=a)
  · have h' : (v=a ∧ u=b) ∨ (v=b ∧ u=a) := by tauto
    simp [portWeight,h,h']
  · have h' : ¬((v=a ∧ u=b) ∨ (v=b ∧ u=a)) := by tauto
    simp [portWeight,h,h']

lemma portWeight_nonneg (a b : Vertex) (w : ℝ) (hw : 0≤w) (u v : Vertex) :
    0≤portWeight a b w u v := by
  classical
  unfold portWeight
  split
  · exact hw
  · norm_num

lemma portWeight_mono (a b : Vertex) (w w' : ℝ) (hw : w≤w') (u v : Vertex) :
    portWeight a b w u v≤portWeight a b w' u v := by
  classical
  unfold portWeight
  split_ifs
  · exact hw
  · exact le_rfl

lemma portPhase_antisymm (a b : Vertex) (hne : a≠b) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (u v : Vertex) :
    portPhase a b φ θ v u= -portPhase a b φ θ u v := by
  classical
  by_cases hu : u=a
  · subst u
    by_cases hv : v=b
    · subst v; simp [portPhase,hne,hne.symm]
    · simp [portPhase,hne,hv,hθ a v]
  · by_cases hv : u=b
    · subst u
      by_cases h : v=a
      · subst v; simp [portPhase,hne,hne.symm]
      · simp [portPhase,hne.symm,h,hθ b v]
    · simp [portPhase,hu,hv,hθ u v]

/-- Exact absorption of a same-edge two-port Schur correction as one
loaded original physical matrix. All loads are real diagonal or
skew-Hermitian opposite-colour edge corrections. -/
theorem physical_shift_port_absorb {H : Finset Cell} (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (a b : verts H)
    (he : IsEdge H a.val b.val) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (t w φ : ℝ)
    (hf : Complex.I*(t:ℂ)*phaseZ θ a.val b.val+S 0 1 =
      Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=>φ) a.val b.val) :
    physicalShift H θ (Subtype.val : verts H→Vertex) t+physicalPortLift a b S =
      loadedShift H (portPhase a.val b.val φ θ) (portWeight a.val b.val w)
        (portLoadR a.val b.val (S 0 0).re (S 1 1).re)
        (Subtype.val : verts H→Vertex) t := by
  classical
  have hn : a.val≠b.val := he.1
  have hne : a≠b := fun h=>hn (congrArg Subtype.val h)
  have he' := physical_edge_symm he
  have hα : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hβ : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have hrev : Complex.I*(t:ℂ)*phaseZ θ b.val a.val+S 1 0 =
      Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=> -φ) b.val a.val := by
    have hs : S 1 0 = -star (S 0 1) := by
      calc
        _=star (star (S 1 0)) := by simp
        _=_ := by rw [hskew,star_neg]
    have hp : star (phaseZ (fun _ _=>φ) a.val b.val)=phaseZ (fun _ _=> -φ) b.val a.val := by
      rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj]
      congr 1
      simp [Complex.conj_I]
    have HH := congrArg (fun z : ℂ=> -star z) hf
    simp only [star_add,star_mul] at HH
    rw [phaseZ_star θ hθ,hp] at HH
    rw [hs]
    simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal] at HH ⊢
    linear_combination HH
  ext u v
  rw [Matrix.add_apply,physicalShift_weighted,loadedShift_as_weighted]
  by_cases hu : u=a
  · subst u
    by_cases hv : v=a
    · subst v
      simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,Real.sq_sqrt (by positivity : 0≤1+(S 0 0).re)]
      exact h00
    · by_cases h : v=b
      · subst v
        simpa [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,he,hn,hn.symm,hne,hne.symm,
          phaseZ] using hf
      · have hv' : v.val≠a.val := fun H=>hv (Subtype.ext H)
        have h' : v.val≠b.val := fun H=>h (Subtype.ext H)
        by_cases H : IsEdge H a.val v.val <;>
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,hv,h,Ne.symm hv,hv',h',hn,H]
  · by_cases hv : u=b
    · subst u
      by_cases h : v=a
      · subst v
        simpa [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,he',hn,hn.symm,hne,hne.symm,
          phaseZ] using hrev
      · by_cases h' : v=b
        · subst v
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,hn.symm,hne.symm,
            Real.sq_sqrt (by positivity : 0≤1+(S 1 1).re)]
          exact h11
        · have hv' : v.val≠a.val := fun H=>h (Subtype.ext H)
          have k : v.val≠b.val := fun H=>h' (Subtype.ext H)
          by_cases H : IsEdge H b.val v.val <;>
            simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,h,h',Ne.symm h',hv',k,
              hn.symm,hne.symm,H]
    · have ha' : u.val≠a.val := fun H=>hu (Subtype.ext H)
      have hb' : u.val≠b.val := fun H=>hv (Subtype.ext H)
      by_cases h : u=v
      · subst v
        simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portLoadR,hu,hv,ha',hb']
      · by_cases H : IsEdge H u.val v.val <;>
          simp [WeightedDet.weightedPhaseMatrix,physicalPortLift,portWeight,portPhase,phaseZ,hu,hv,ha',hb',h,H]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedPhysicalInvariantsV3 4840076e982f052d2f55d5e5bb3dcb4d5203ede4 -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
theorem loaded_sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf (loadedSectorD p i (fun _ _=>0) w r t).det.re (loadedSectorS p i (fun _ _=>0) w r t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := loadedSectorD p i θ w r t
  let D' := loadedSectorD p i θ₀ w r t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
  have hdpos' : 0<D'.det := loadedSectorD_pos p i θ₀ hθ₀ w hw r hr t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ hθ w hw r hr t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(loadedSectorD p i θ₀ w r t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  change (dataOf D.det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf D'.det.re (loadedSectorS p i θ₀ w r t))
  rw [loadedSectorS_eq,loadedSectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(loadedSectorD p i θ w r t).det‖≤‖(loadedSectorD p i θ₀ w r t).det‖
    unfold loadedSectorD
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split; positivity; exact mul_nonneg ht (hwn _ _)) θ
  · intro k
    change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w r t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>loadedLocalAmp_nonneg p i w hwn r t ht _ _) θ
  · change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound hB huniq p i (localPhysicalEmbedding p i) _
      (loadedLocalAmp_nonneg p i w hwn r t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ₀ w r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w hw hterm r t]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (loadedLocalAmp_nonneg p i w hwn r t ht) θ

theorem loaded_sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    loadedSectorS p i (fun _ _=>0) w r t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := loadedSectorD p i θ w r t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg hB huniq p i (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (loadedLocalAmp_nonneg p i w hwn r t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : loadedSectorS p i θ w r t= -C*D⁻¹*B := loadedSectorS_eq p i θ w r t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := loadedSectorS p i θ w r t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedGlobalSchurV2 9895689035dea6a526e0289b9bc9db7345c5d5ce -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (loadedSectorS p i θ w r t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,loadedSectorS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem loaded_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(loadedSectorD p i θ w r t).det)*(gluedCore (t^2) (fun i=>loadedSectorS p i θ w r t)).det := by
  classical
  have hg' : (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=loadedShift H θ w r (globalPhysicalEmbedding p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    loadedGlobal_fromBlocks p θ hθ hg w r hc htm t]
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),
    det_dependent_block_diagonal,loadedGlobalSchur_sum p θ hθ w hw r hr t,sub_neg_eq_add,centralBlock_det_eliminate]

theorem actual_loaded_one_interior_det_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w r (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hpos (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      0<(loadedShift H φ w r (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ w Subtype.val) _
      (fun u=>by dsimp; linarith [hr u.val]) (fun u : verts H=>u.val.2.2) s
      (loadedAdj_hermitian H φ hφ w hw Subtype.val) (loadedAdj_same_color H φ w Subtype.val) t
  rw [←loadedShift_gauge_det H θ w r (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ w r Subtype.val t).det‖≤‖(loadedShift H θ₀ w r Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    loaded_full_physical_det_factorization p ψ hψ hψg w hw r hr hc htm t,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g w hw r hr hc htm t]
  have hprod (φ : Vertex → Vertex → ℝ) (hφ : ∀ u v,φ v u = -φ u v) :
      ∏ i : Fin 3,(loadedSectorD p i φ w r t).det = ((∏ i : Fin 3,(loadedSectorD p i φ w r t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (loadedSectorD_pos p i φ hφ w hw r hr t).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (loadedSector_valid p i ψ hψ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i ψ hψ w hw r hr t).2
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).2
  · intro i; exact loaded_sector_zero_sign hB huniq p i w hw hwn (fun j=>(htm (sectorEnds i j)).2 _ |>.2) r hr t ht
  · intro i; exact loaded_sector_invariants_compare hB huniq p i ψ hψ w hw hwn (fun j=>(htm (sectorEnds i j)).2 _ |>.2) r hr t ht

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedSectorMonotoneV2 d12a8629fb4d8807502f2ed35cdf4d5ac3017148 -/
section
namespace Astra2.BenzenoidOneInterior.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

lemma zero_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) (σ : Perm ι) :
    signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ =
      ((by classical exact if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ

/-- The actual zero-phase determinant of a 2-mod-4 cycle sector is
nondecreasing in every nonnegative amplitude, including its diagonal. -/
theorem weighted_zero_det_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    (weightedPhaseMatrix R amp (fun _ _=>1)).det ≤
      (weightedPhaseMatrix R amp' (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply']
  change ∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ ≤
    ∑ σ,signedTerm (weightedPhaseMatrix R amp' (fun _ _=>1)) σ
  simp_rw [zero_term_weight R _ hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_le_sum (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_le_prod (fun i _=>ha _ _) (fun i _=>hle _ _)
    · exact le_rfl))

lemma zero_arc_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (a b : ι) (hne : a≠b)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) (σ : Perm ι) (hs : σ a=b) :
    signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ =
      ((by classical exact if ∀ i, σ i≠i→i≠a→R (σ i) i then
        ∏ i,if i=a then 1 else amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else amp (σ i) i else 0
  have hzero (σ : Perm ι) (hs : σ∈S) : signedTerm N σ=(w σ:ℂ) := by
    have sab : σ a=b := (Finset.mem_filter.mp hs).2
    by_cases H : ∀ i, σ i≠i→i≠a→R (σ i) i
    · obtain ⟨L,rest,ht,hL,hrest⟩ := hcyc σ sab H
      have ha_mem : a∈σ.support := Equiv.Perm.mem_support.mpr (by rw [sab]; exact hne.symm)
      let f : ι → ℂ := fun i => if i=a ∨ σ i=i then 1 else Complex.I
      let g : ι → ℝ := fun i => if i=a then 1 else amp (σ i) i
      have hI : (∏ i, f i)=Complex.I^(σ.support.card-1) := by
        calc
          _ = ∏ i ∈ σ.support.erase a, f i := by
            symm
            apply Finset.prod_subset (Finset.subset_univ _)
            intro i _ hi
            by_cases hia : i=a
            · simp [f,hia]
            by_cases hf : σ i=i
            · simp [f,hf]
            · exact False.elim (hi (Finset.mem_erase.mpr ⟨hia,Equiv.Perm.mem_support.mpr hf⟩))
          _ = _ := by
            rw [← Finset.card_erase_of_mem ha_mem,← Finset.prod_const]
            apply Finset.prod_congr rfl
            intro i hi
            have h := Finset.mem_erase.mp hi
            simp [f,h.1,Equiv.Perm.mem_support.mp h.2]
      have hprod : (∏ i, N (σ i) i)=Complex.I^(σ.support.card-1)*∏ i,(g i:ℂ) := by
        calc
          _ = ∏ i : ι, f i*(g i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i _
            by_cases hia : i=a
            · subst i; simp [N,addArc,sab,f,g]
            by_cases he : σ i=i
            · simp [N,addArc,weightedPhaseMatrix,hia,he,f,g]
            · simp [N,addArc,weightedPhaseMatrix,hia,he,H i he hia,f,g]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I_special σ L rest ht hL hrest,one_mul]
      rw [show w σ = ∏ i, g i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hia,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→i≠a→R (σ i) i := fun e => hr (e i hi hia)
      have e : N (σ i) i=0 := by simp [N,addArc,weightedPhaseMatrix,hi,hia,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)

theorem weighted_zero_arc_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (a b : ι) (hne : a≠b) (ha : ∀ i j,0≤amp i j)
    (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ ≤
    ∑ σ ∈ (Finset.univ.filter fun σ : Perm ι => σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ := by
  classical
  let S : Finset (Perm ι) := Finset.univ.filter fun σ => σ a=b
  let w (f : ι → ι → ℝ) (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→i≠a→R (σ i) i then
      ∏ i, if i=a then 1 else f (σ i) i else 0
  have hw (f : ι → ι → ℝ) : ∑ σ∈S,signedTerm (addArc (weightedPhaseMatrix R f (fun _ _=>1)) a b) σ =
      ((∑ σ∈S,w f σ : ℝ):ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro σ hs
    exact zero_arc_term_weight R f a b hne hcyc σ (Finset.mem_filter.mp hs).2
  change _ ≤ _
  rw [hw amp,hw amp']
  exact_mod_cast (Finset.sum_le_sum (fun σ (_ : σ∈S)=> by
    dsimp only [w]
    split_ifs with h
    · apply Finset.prod_le_prod
      · intro i _; split <;> simp [ha]
      · intro i _; split <;> simp [hle]
    · exact le_rfl))

end Astra2.BenzenoidOneInterior.WeightedDet

end


/- Exact accepted private module BenzenoidWeightedSectorNormOrderV1 cb4a611520af554a3c3c8d713fe5983553fef13a -/
section

namespace Astra2.BenzenoidOneInterior.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder

lemma weighted_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    0≤(weightedPhaseMatrix R amp (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply']
  change 0≤∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ
  simp_rw [zero_term_weight R amp hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_nonneg (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_nonneg (fun i _=>ha _ _)
    · exact le_rfl))

theorem weighted_zero_norm_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ ≤
      ‖(weightedPhaseMatrix R amp' (fun _ _=>1)).det‖ := by
  have ha' (i j : ι) := (ha i j).trans (hle i j)
  rw [complex_norm_eq_re_of_nonneg _ (weighted_zero_nonneg R amp ha hcyc),
    complex_norm_eq_re_of_nonneg _ (weighted_zero_nonneg R amp' ha' hcyc)]
  exact (RCLike.le_iff_re_im.mp (weighted_zero_det_monotone R amp amp' ha hle hcyc)).1

theorem weighted_zero_arc_norm_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (a b : ι) (hne : a≠b) (ha : ∀ i j,0≤amp i j)
    (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, σ a=b → (∀ i, σ i≠i → i≠a → R (σ i) i) →
      ∃ (L : ℕ) (rest : Multiset ℕ), σ.cycleType = L ::ₘ rest ∧ L%4=1 ∧
        ∀ n∈rest,n%4=2) :
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp (fun _ _=>1)) a b) σ‖ ≤
    ‖∑ σ ∈ (Finset.univ.filter fun σ : Perm ι=>σ a=b),
      signedTerm (addArc (weightedPhaseMatrix R amp' (fun _ _=>1)) a b) σ‖ := by
  have ha' (i j : ι) := (ha i j).trans (hle i j)
  rw [complex_norm_eq_re_of_nonneg _ (weighted_interface_zero_nonneg R amp a b hne ha hcyc),
    complex_norm_eq_re_of_nonneg _ (weighted_interface_zero_nonneg R amp' a b hne ha' hcyc)]
  exact (RCLike.le_iff_re_im.mp (weighted_zero_arc_monotone R amp amp' a b hne ha hle hcyc)).1

end Astra2.BenzenoidOneInterior.WeightedDet

end


/- Exact accepted private module BenzenoidWeightedPhysicalMonotoneV2 6996b2fb4e3cb48a7df1d91f3d31796311ac8209 -/
section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma loadedLocalAmp_order {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w w' : Vertex → Vertex → ℝ) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (t : ℝ) (ht : 0≤t) (u v : sectorInterior p i ⊕ Fin 2) :
    loadedLocalAmp p i w r t u v ≤ loadedLocalAmp p i w' r t u v := by
  unfold loadedLocalAmp
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hle _ _) ht

theorem loaded_sector_invariants_monotone {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v) (hwn : ∀ u v,0≤w u v)
    (hterm : ∀ j,w (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (w' : Vertex → Vertex → ℝ) (hw' : ∀ u v,w' v u=w' u v)
    (hle : ∀ u v,w u v≤w' u v)
    (hterm' : ∀ j,w' (nextInInterior p i j).val (terminal a b s (sectorEnds i j))=1)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) (ht : 0≤t) :
    (dataOf (loadedSectorD p i (fun _ _=>0) w r t).det.re (loadedSectorS p i (fun _ _=>0) w r t)).InvariantsLE
    (dataOf (loadedSectorD p i (fun _ _=>0) w' r t).det.re (loadedSectorS p i (fun _ _=>0) w' r t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  let θ := θ₀
  have hθ : ∀ u v,θ v u= -θ u v := by simp [θ,θ₀]
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := loadedSectorD p i θ w r t
  let D' := loadedSectorD p i θ₀ w' r t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := loadedSectorD_pos p i θ hθ w hw r hr t
  have hdpos' : 0<D'.det := loadedSectorD_pos p i θ₀ hθ₀ w' hw' r hr t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ hθ w hw r hr t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(loadedSectorD p i θ₀ w' r t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←loadedSectorS_eq]
    exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).1
  change (dataOf D.det.re (loadedSectorS p i θ w r t)).InvariantsLE
    (dataOf D'.det.re (loadedSectorS p i θ₀ w' r t))
  rw [loadedSectorS_eq,loadedSectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(loadedSectorD p i θ w r t).det‖≤‖(loadedSectorD p i θ₀ w' r t).det‖
    unfold loadedSectorD
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (fun u v=>by split; positivity; exact mul_nonneg ht (hwn _ _))
      (fun u v=>by split; exact le_rfl; exact mul_le_mul_of_nonneg_left (hle _ _) ht)
      (sector_cycleType_any_embedding hB huniq p i ⟨Subtype.val,Subtype.val_injective⟩)
  · intro k
    change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (fun u v=>loadedLocalAmp_nonneg p i w hwn r t ht _ _)
      (fun u v=>loadedLocalAmp_order p i w w' hle r t ht _ _)
      (sector_cycleType_any_embedding hB huniq p i ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)))
  · change ‖(Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t]
    simp only [θ,θ₀,phaseZ_zero]
    exact WeightedDet.weighted_zero_norm_monotone _ _ _
      (loadedLocalAmp_nonneg p i w hwn r t ht) (loadedLocalAmp_order p i w w' hle r t ht)
      (sector_cycleType_any_embedding hB huniq p i (localPhysicalEmbedding p i))
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ w r t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (loadedSectorD p i θ₀ w' r t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [loaded_sector_matrix_eq p i θ hθ w hw hterm r t,loaded_sector_matrix_eq p i θ₀ hθ₀ w' hw' hterm' r t]
    simp only [θ,θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    rw [WeightedDet.det_arc_difference,WeightedDet.det_arc_difference]
    · exact WeightedDet.weighted_zero_arc_norm_monotone _ _ _ _ _ (by simp)
        (loadedLocalAmp_nonneg p i w hwn r t ht) (loadedLocalAmp_order p i w w' hle r t ht)
        (sector_artificial_cycleType_any_embedding hB huniq p i (localPhysicalEmbedding p i) ho
          (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1))
    · simp [WeightedDet.weightedPhaseMatrix,hno]
    · simp [WeightedDet.weightedPhaseMatrix,hno]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedFullMonotoneV2 7afaf17ababe5c0eaaaa455fda33ecaf2cb81455 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

/-- At zero phase every loaded one-interior body is monotone in arbitrary
internal edge amplitudes, keeping the central spokes and all core ports
unloaded. The increase occurs in its actual physical matrix. -/
theorem loaded_one_interior_det_monotone {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (w w' : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (hw' : ∀ u v,w' v u=w' u v)
    (hwn : ∀ u v,0≤w u v) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (hc' : unloadedAt w' r (a,b,s)) (htm' : ∀ k,unloadedAt w' r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H (fun _ _=>0) w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w' r (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hg : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hwn' (u v : Vertex) := (hwn u v).trans (hle u v)
  have hp (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u=f u v) :
      0<(loadedShift H θ₀ f r (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H θ₀ f Subtype.val) _
      (fun u=>by dsimp; linarith [hr u.val]) (fun u : verts H=>u.val.2.2) s
      (loadedAdj_hermitian H θ₀ hθ₀ f hf Subtype.val) (loadedAdj_same_color H θ₀ f Subtype.val) t
  change ‖(loadedShift H θ₀ w r Subtype.val t).det‖≤‖(loadedShift H θ₀ w' r Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hp w hw).le,complex_norm_eq_re_of_nonneg _ (hp w' hw').le,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hg w hw r hr hc htm t,
    loaded_full_physical_det_factorization p θ₀ hθ₀ hg w' hw' r hr hc' htm' t]
  have hprod (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u=f u v) :
      ∏ i : Fin 3,(loadedSectorD p i θ₀ f r t).det = ((∏ i : Fin 3,(loadedSectorD p i θ₀ f r t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (loadedSectorD_pos p i θ₀ hθ₀ f hf r hr t).le
  rw [hprod w hw,hprod w' hw']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_comparison (t^2) _ _ _ _ (sq_nonneg t)
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).1
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w hw r hr t).2
  · intro i; exact (loadedSector_valid p i θ₀ hθ₀ w' hw' r hr t).2
  · intro i; exact loaded_sector_zero_sign hB huniq p i w' hw' hwn'
      (fun j=>(htm' (sectorEnds i j)).2 _ |>.2) r hr t ht
  · intro i; exact loaded_sector_invariants_monotone hB huniq p i w hw hwn
      (fun j=>(htm (sectorEnds i j)).2 _ |>.2) w' hw' hle
      (fun j=>(htm' (sectorEnds i j)).2 _ |>.2) r hr t ht

/-- An arbitrary magnetic phase with the smaller actual internal edge
weights is dominated by zero phase with the larger edge weights, while
the diagonal loads and unchanged core terminal couplings are fixed. -/
theorem loaded_one_interior_phase_and_amplitude {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (w w' : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (hw' : ∀ u v,w' v u=w' u v)
    (hwn : ∀ u v,0≤w u v) (hle : ∀ u v,w u v≤w' u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (hc' : unloadedAt w' r (a,b,s)) (htm' : ∀ k,unloadedAt w' r (terminal a b s k))
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖ ≤
      ‖(loadedShift H (fun _ _=>0) w' r (Subtype.val : verts H→Vertex) t).det‖ :=
  (actual_loaded_one_interior_det_compare hB huniq p θ hθ w hw hwn r hr hc htm t ht).trans
    (loaded_one_interior_det_monotone hB huniq p w w' hw hw' hwn hle r hr hc htm hc' htm' t ht)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidDisjointNarrowPortLemmasV1 2c230348b051a50535f1f4d0e461f907b630d41b -/
section


namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidTwoAdjacent (cross_phase_exists phase)

lemma port_unloaded (a b : Vertex) (α β w : ℝ) (u : Vertex) (ha : u≠a) (hb : u≠b) :
    unloadedAt (portWeight a b w) (portLoadR a b α β) u := by
  refine ⟨by simp [portLoadR,ha,hb],?_⟩
  intro v
  constructor <;> simp [portWeight,ha,hb]

noncomputable def alignedPort (S : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![S 0 0,Complex.I*(‖S 0 1‖:ℂ);Complex.I*(‖S 0 1‖:ℂ),S 1 1]

lemma alignedPort_diag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    alignedPort S i i=S i i := by fin_cases i <;> rfl

lemma alignedPort_skew (S : Matrix (Fin 2) (Fin 2) ℂ) :
    star (alignedPort S 1 0)= -alignedPort S 0 1 := by
  simp [alignedPort,Complex.conj_I]

/-- Whole original one-interior body after an arbitrary opposite-colour
two-terminal Schur load at an internal edge not touching the core. The
body and its shared boundary edge can be zeroed and aligned to the
outside correction without relying on false individual maximization
of the exterior rooted directed cofactor. -/
theorem one_interior_loaded_boundary_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (hB : IsBenzenoid H) (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s))
    (p : SectorPartition (coreCells a b s) H)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (u v : verts H) (he : IsEdge H u.val v.val)
    (hu : u.val≠(a,b,s)) (hv : v.val≠(a,b,s))
    (hut : ∀ k,u.val≠terminal a b s k) (hvt : ∀ k,v.val≠terminal a b s k)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0≤S i i)
    (hskew : star (S 1 0)= -S 0 1) (t : ℝ) (ht : 0<t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t+physicalPortLift u v S).det‖ ≤
      ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t+
        physicalPortLift u v (alignedPort S)).det‖ := by
  classical
  let Q := Complex.I*(t:ℂ)*phaseZ θ u.val v.val+S 0 1
  let w := ‖Q‖/t
  let w' := 1+‖S 0 1‖/t
  let r := portLoadR u.val v.val (S 0 0).re (S 1 1).re
  have hw : 0≤w := div_nonneg (norm_nonneg _) ht.le
  have hQ : ‖Q‖≤t+‖S 0 1‖ := by
    calc
      _≤‖Complex.I*(t:ℂ)*phaseZ θ u.val v.val‖+‖S 0 1‖ := norm_add_le _ _
      _=_ := by simp [Complex.norm_real,Real.norm_of_nonneg ht.le,phaseZ_norm]
  have hwle : w≤w' := by
    apply (div_le_iff₀ ht).2
    have H : w'*t=t+‖S 0 1‖ := by
      unfold w'
      field_simp [ne_of_gt ht]
    linarith only [hQ,H]
  obtain ⟨φ,hφ⟩ := cross_phase_exists (-Q)
  have heff : Q=Complex.I*((t*w:ℝ):ℂ)*phaseZ (fun _ _=>φ) u.val v.val := by
    have H : t*w=‖Q‖ := by unfold w; field_simp [ne_of_gt ht]
    rw [H]
    simp only [norm_neg] at hφ
    have hph : phaseZ (fun _ _=>φ) u.val v.val=phase φ := by
      unfold phaseZ phase
      rw [mul_comm]
    rw [hph]
    linear_combination -hφ
  let θ' := portPhase u.val v.val φ θ
  let W := portWeight u.val v.val w
  let W' := portWeight u.val v.val w'
  have hu' : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hv' : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have hθ' := portPhase_antisymm u.val v.val he.1 φ θ hθ
  have hr : ∀ k,1≤r k := portLoadR_ge_one _ _ _ _ hu' hv'
  have hleft := physical_shift_port_absorb θ hθ u v he S hdiag hskew t w φ heff
  have hright : physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t+
      physicalPortLift u v (alignedPort S)=loadedShift H (fun _ _=>0) W' r Subtype.val t := by
    have heff' : Complex.I*(t:ℂ)*phaseZ (fun _ _=>0) u.val v.val+alignedPort S 0 1 =
        Complex.I*((t*w':ℝ):ℂ)*phaseZ (fun _ _=>0) u.val v.val := by
      simp only [phaseZ_zero,mul_one]
      change Complex.I*(t:ℂ)+Complex.I*(‖S 0 1‖:ℂ)=Complex.I*((t*w':ℝ):ℂ)
      have h : t*w'=t+‖S 0 1‖ := by unfold w'; field_simp [ne_of_gt ht]
      rw [h,Complex.ofReal_add]
      ring
    have H := physical_shift_port_absorb (fun _ _=>0) (by simp) u v he (alignedPort S)
      (fun i=>by rw [alignedPort_diag];exact hdiag i) (alignedPort_skew S) t w' 0 heff'
    have hphase : portPhase u.val v.val 0 (fun _ _=>0)=(fun _ _=>0) := by
      funext i j; simp [portPhase]
    rw [hphase,alignedPort_diag,alignedPort_diag] at H
    exact H
  rw [hleft,hright]
  exact loaded_one_interior_phase_and_amplitude hB huniq p θ' hθ' W W'
    (portWeight_symm _ _ _) (portWeight_symm _ _ _) (portWeight_nonneg _ _ _ hw)
    (portWeight_mono _ _ _ _ hwle) r hr
    (port_unloaded _ _ _ _ _ _ (Ne.symm hu) (Ne.symm hv))
    (fun k=>port_unloaded _ _ _ _ _ _ (Ne.symm (hut k)) (Ne.symm (hvt k)))
    (port_unloaded _ _ _ _ _ _ (Ne.symm hu) (Ne.symm hv))
    (fun k=>port_unloaded _ _ _ _ _ _ (Ne.symm (hut k)) (Ne.symm (hvt k))) t ht.le

end Astra2.BenzenoidOneInterior.Geometry.FluxHex


namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def edgePortMatrix (t φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ)*phase φ;Complex.I*(t:ℂ)*phase (-φ),1]

lemma edgePort_diag (t φ : ℝ) (i : Fin 2) : edgePortMatrix t φ i i=1 := by
  fin_cases i <;> rfl

lemma edgePort_skew (t φ : ℝ) :
    star (edgePortMatrix t φ 1 0)= -edgePortMatrix t φ 0 1 := by
  change star (Complex.I*(t:ℂ)*phase (-φ))= -(Complex.I*(t:ℂ)*phase φ)
  simp only [star_mul,phase_star,neg_neg,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
  ring

lemma edge_plus_sector_det (t φ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    (edgePortMatrix t φ+S).det =
      (((1+(S 0 0).re)*(1+(S 1 1).re)+‖Complex.I*(t:ℂ)*phase φ+S 0 1‖^2:ℝ):ℂ) := by
  have hd (i : Fin 2) : 0≤(edgePortMatrix t φ+S) i i := by
    rw [Matrix.add_apply,edgePort_diag]
    exact add_nonneg zero_le_one (hS i)
  have he : star ((edgePortMatrix t φ+S) 1 0)= -((edgePortMatrix t φ+S) 0 1) := by
    simp only [Matrix.add_apply,star_add,edgePort_skew,hskew,neg_add_rev]
    ring
  rw [cross_two_det_formula _ hd he]
  simp only [Matrix.add_apply,edgePort_diag,Complex.add_re,Complex.one_re]
  rfl

/-- If the complete matrix determinant is maximized when just its original
edge phase is zero, the Schur correction of the rest of the graph is
necessarily aligned with that edge. This bypasses separate (and false)
maximization of the rooted directed modulus. -/
theorem edge_phase_max_forces_positive_imaginary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    (hD : 0<D.det)
    (hS : ∀ i,0≤(-C*D⁻¹*B) i i)
    (hskew : star ((-C*D⁻¹*B) 1 0)= -(-C*D⁻¹*B) 0 1)
    (t : ℝ) (ht : 0<t)
    (hmax : ∀ φ : ℝ,
      ‖(Matrix.fromBlocks D B C (edgePortMatrix t φ)).det‖ ≤
      ‖(Matrix.fromBlocks D B C (edgePortMatrix t 0)).det‖) :
    (-C*D⁻¹*B) 0 1=Complex.I*(‖(-C*D⁻¹*B) 0 1‖:ℂ) := by
  let S := -C*D⁻¹*B
  let z := S 0 1
  let A := (1+(S 0 0).re)*(1+(S 1 1).re)
  have h0 : 0≤(S 0 0).re := (RCLike.nonneg_iff.mp (hS 0)).1
  have h1 : 0≤(S 1 1).re := (RCLike.nonneg_iff.mp (hS 1)).1
  have hA : 0≤A := by
    unfold A
    exact mul_nonneg (by linarith only [h0]) (by linarith only [h1])
  have hd : IsUnit D := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hD))
  have hfac (φ : ℝ) : (Matrix.fromBlocks D B C (edgePortMatrix t φ)).det =
      D.det*((A+‖Complex.I*(t:ℂ)*phase φ+z‖^2:ℝ):ℂ) := by
    rw [det_sector_schur _ _ _ _ hd,sub_eq_add_neg]
    rw [show -(C*D⁻¹*B)=S by simp [S,Matrix.neg_mul]]
    rw [edge_plus_sector_det _ _ S hS hskew]
  have hd' : 0<‖D.det‖ := norm_pos_iff.mpr (ne_of_gt hD)
  obtain ⟨ψ,hψ⟩ := cross_phase_exists (-z)
  have hz : z=Complex.I*(‖z‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  have H := hmax ψ
  rw [hfac,hfac,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg hA (sq_nonneg _)),
    Complex.norm_real,Real.norm_of_nonneg (add_nonneg hA (sq_nonneg _))] at H
  have H' := le_of_mul_le_mul_left H hd'
  have hnphase : ‖phase ψ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hn : ‖Complex.I*(t:ℂ)*phase ψ+z‖=t+‖z‖ := by
    calc
      _=‖Complex.I*(t:ℂ)*phase ψ+Complex.I*(‖z‖:ℂ)*phase ψ‖ :=
        congrArg norm (congrArg (fun q : ℂ=>Complex.I*(t:ℂ)*phase ψ+q) hz)
      _=‖Complex.I*((t+‖z‖:ℝ):ℂ)*phase ψ‖ := by congr 1; push_cast;ring
      _=_ := by
        simp only [norm_mul,Complex.norm_I,one_mul,hnphase,mul_one]
        rw [Complex.norm_real,Real.norm_of_nonneg (add_nonneg ht.le (norm_nonneg z))]
  rw [hn,phase_zero,mul_one] at H'
  have hzsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hzsum : ‖Complex.I*(t:ℂ)+z‖^2=z.re^2+(t+z.im)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    ring
  rw [hzsum] at H'
  have him : ‖z‖≤z.im := by
    by_contra hn
    have Hpos := mul_pos ht (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [H',hzsq,Hpos]
  have him' : z.im≤‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have he : z.im=‖z‖ := le_antisymm him' him
  have hre : z.re=0 := by
    rw [he] at hzsq
    have H : z.re*z.re=0 := by nlinarith only [hzsq]
    exact (mul_eq_zero.mp H).elim id id
  change z=Complex.I*(‖z‖:ℂ)
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hre,he]

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidSameColorPortPhaseV4 68f27f7c3b9a997b8756fc568323a9011713143f -/
section

namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- If the complete determinant with two same-colour terminals and an
eliminated two-spoke center is maximal at zero relative phase, its
background cross correction must be nonpositive real. The scalar square
condition is precisely the phase-dependent term of that determinant. -/
theorem same_color_phase_min_forces_negative_real (z : ℂ) (x : ℝ) (hx : 0<x)
    (hmin : ∀ φ : ℝ, ‖z+(x:ℂ)*phase 0‖^2 ≤ ‖z+(x:ℂ)*phase φ‖^2) :
    z=-(‖z‖:ℂ) := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists z
  have hnphase : ‖phase ψ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖z+(x:ℂ)*phase ψ‖^2=(x-‖z‖)^2 := by
    calc
      _=‖-(‖z‖:ℂ)*phase ψ+(x:ℂ)*phase ψ‖^2 :=
        congrArg (fun w : ℂ=>‖w+(x:ℂ)*phase ψ‖^2) hψ
      _=‖((x-‖z‖:ℝ):ℂ)*phase ψ‖^2 := by congr 1;congr 1;push_cast;ring
      _= _ := by rw [norm_mul,hnphase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hzsum : ‖z+(x:ℂ)‖^2=(z.re+x)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im]
    ring
  have hzsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have H := hmin ψ
  rw [phase_zero,mul_one,hzsum,hnorm] at H
  have hre : z.re≤ -‖z‖ := by
    by_contra hn
    have Hpos := mul_pos hx (show 0<z.re+‖z‖ by linarith only [lt_of_not_ge hn])
    nlinarith only [H,hzsq,Hpos]
  have hre' : -‖z‖≤z.re := by
    have h := Complex.abs_re_le_norm z
    exact (abs_le.mp h).1
  have he : z.re= -‖z‖ := le_antisymm hre hre'
  have him : z.im=0 := by
    rw [he] at hzsq
    have H : z.im*z.im=0 := by nlinarith only [hzsq]
    exact (mul_eq_zero.mp H).elim id id
  apply Complex.ext <;> simp [he,him]

/-- Every PSD same-colour two-port correction is a diagonal nonnegative
load plus a rank-one load from an auxiliary two-spoke center.
This exact scalar parametrization is used with the *existing* center of
a physical component, not with a surrogate graph. -/
theorem two_port_psd_spoke_representation (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hherm : star (S 1 0)=S 0 1)
    (hbound : ‖S 0 1‖^2≤(S 0 0).re*(S 1 1).re) :
    ∃ a b d φ : ℝ,0≤a ∧ 0≤b ∧ 0≤d ∧
      S 0 0=((a^2:ℝ):ℂ) ∧ S 1 1=((b^2+d:ℝ):ℂ) ∧
      S 0 1=((a*b:ℝ):ℂ)*phase φ ∧ S 1 0=star (((a*b:ℝ):ℂ)*phase φ) := by
  let α := (S 0 0).re
  let β := (S 1 1).re
  have ha : 0≤α := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hb : 0≤β := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 : S 0 0=(α:ℂ) := real_of_complex_nonneg _ (hdiag 0)
  have h11 : S 1 1=(β:ℂ) := real_of_complex_nonneg _ (hdiag 1)
  have h10 : S 1 0=star (S 0 1) := by rw [←hherm,star_star]
  by_cases hα : α=0
  · have H : ‖S 0 1‖^2≤0 := by simpa [α,β,hα] using hbound
    have hn : ‖S 0 1‖=0 := by nlinarith only [H,norm_nonneg (S 0 1)]
    have hz := norm_eq_zero.mp hn
    refine ⟨0,0,β,0,le_rfl,le_rfl,hb,?_,?_,?_,?_⟩
    · rw [h00,hα];norm_num
    · rw [h11];norm_num
    · rw [hz];norm_num
    · rw [h10,hz];norm_num
  let a := Real.sqrt α
  have hapos : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hα))
  have hasq : a^2=α := Real.sq_sqrt ha
  let b := ‖S 0 1‖/a
  have hbn : 0≤b := div_nonneg (norm_nonneg _) hapos.le
  have hab : a*b=‖S 0 1‖ := by unfold b;field_simp [ne_of_gt hapos]
  have hbsq : b^2≤β := by
    unfold b
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hapos 2)).2
    rw [hasq,mul_comm]
    exact hbound
  obtain ⟨φ,hφ⟩ := same_phase_exists (-(S 0 1))
  have he : S 0 1=(‖S 0 1‖:ℂ)*phase φ := by
    simp only [norm_neg] at hφ
    linear_combination -hφ
  refine ⟨a,b,β-b^2,φ,hapos.le,hbn,sub_nonneg.mpr hbsq,?_,?_,?_,?_⟩
  · rw [h00,hasq]
  · rw [h11,show b^2+(β-b^2)=β by ring]
  · rw [hab];exact he
  · rw [hab,←he,h10]

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidSharedAlgebraBaseV3 9ecd56f5c4840465c0bef315fac5297ca5f79663 -/
section

/- Actual component BenzenoidSharedAwayOtherCoreV2 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

def rightA (a b : ℤ) (k : Fin 3) : ℤ := (sharedRight a b k).1
def rightB (a b : ℤ) (k : Fin 3) : ℤ := (sharedRight a b k).2.1

lemma sharedRight_coords (a b : ℤ) (k : Fin 3) :
    sharedRight a b k=(rightA a b k,rightB a b k,false) := by
  fin_cases k <;> rfl

/-- The modified degree-two center of the outer star lies away from
the other complete triangular core and all of its three terminals. -/
theorem shared_left_center_away (a b : ℤ) (k : Fin 3) :
    sharedLeft a b k≠sharedRight a b k ∧
    ∀ j,sharedLeft a b k≠terminal (rightA a b k) (rightB a b k) false j := by
  constructor
  · fin_cases k <;> simp [sharedLeft,sharedRight]
  · intro j
    fin_cases k <;> fin_cases j <;>
      simp [sharedLeft,sharedRight,rightA,rightB,terminal,Prod.mk.injEq] <;> omega

/-- All the three left terminal vertices, in particular the two
modified ports on the shared cell, lie outside the right core spokes. -/
theorem shared_left_terminal_away (a b : ℤ) (k i : Fin 3) :
    terminal (leftA a b k) (leftB a b k) true i≠sharedRight a b k ∧
    ∀ j,terminal (leftA a b k) (leftB a b k) true i≠
      terminal (rightA a b k) (rightB a b k) false j := by
  constructor
  · fin_cases k <;> fin_cases i <;>
      simp [leftA,leftB,sharedLeft,sharedRight,terminal,Prod.mk.injEq] <;> omega
  · intro j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [leftA,leftB,rightA,rightB,sharedLeft,sharedRight,terminal,Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Actual component BenzenoidSharedSectorBodyEquivV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Each actual sector, reinstating its left center, is precisely its
internal vertices, the two distinct terminal vertices, and the center.
This is the whole physical cell body, not an auxiliary graph. -/
noncomputable def sectorBodyVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) → verts (p.part i)
  | .inl u=>⟨(localSectorVertex p i u).val,
      (Finset.mem_erase.mp (localSectorVertex p i u).property).2⟩
  | .inr _=>⟨(a,b,s),actual_center_in_sector p i⟩

lemma sectorBodyVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (sectorBodyVertex p i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have he := congrArg (fun z : verts (p.part i)=>z.val) h
      exact congrArg Sum.inl ((localSectorVertex_bijective p i).1 (Subtype.ext he))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i j).property).1
        (congrArg Subtype.val h))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i k).property).1
        ((congrArg Subtype.val h).symm))
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨.inr (),Subtype.ext h.symm⟩
    · obtain ⟨j,hj⟩ := (localSectorVertex_bijective p i).2
          ⟨v.val,Finset.mem_erase.mpr ⟨h,v.property⟩⟩
      have he := congrArg (fun z : sectorWithoutCenter p i=>z.val) hj
      exact ⟨.inl j,Subtype.ext he⟩

noncomputable def sectorBodyEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (sectorBodyVertex_bijective p i)

lemma sectorBodyEquiv_internal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (z : sectorInterior p i) :
    (sectorBodyEquiv p i (.inl (.inl z))).val=z.val := rfl
lemma sectorBodyEquiv_terminal {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    (sectorBodyEquiv p i (.inl (.inr j))).val=terminal a b s (sectorEnds i j) := rfl
lemma sectorBodyEquiv_center {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : Unit) :
    (sectorBodyEquiv p i (.inr u)).val=(a,b,s) := rfl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedSpokeLoadV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

/-- Modify only the two genuine spokes of one degree-two vertex in a
physical one-interior body. The body center and its own terminals are
elsewhere, so their weights and load remain unit. -/
noncomputable def centerSpokeWeight (c u v : Vertex) (a b t : ℝ) (x y : Vertex) : ℝ :=
  portWeight c u (a/t) x y*portWeight c v (b/t) x y

noncomputable def centerSpokePhase (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ) :
    Vertex → Vertex → ℝ :=
  portPhase c v φ (portPhase c u 0 θ)

lemma centerSpokeWeight_symm (c u v : Vertex) (a b t : ℝ) (x y : Vertex) :
    centerSpokeWeight c u v a b t y x=centerSpokeWeight c u v a b t x y := by
  unfold centerSpokeWeight
  rw [portWeight_symm c u (a/t) x y,portWeight_symm c v (b/t) x y]

lemma centerSpokeWeight_nonneg (c u v : Vertex) (a b t : ℝ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0<t) (x y : Vertex) :
    0≤centerSpokeWeight c u v a b t x y :=
  mul_nonneg (portWeight_nonneg _ _ _ (div_nonneg ha ht.le) _ _)
    (portWeight_nonneg _ _ _ (div_nonneg hb ht.le) _ _)

lemma centerSpokePhase_antisymm (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hcu : c≠u) (hcv : c≠v) (hθ : ∀ x y,θ y x= -θ x y) :
    ∀ x y,centerSpokePhase c u v φ θ y x= -centerSpokePhase c u v φ θ x y :=
  portPhase_antisymm c v hcv φ _ (portPhase_antisymm c u hcu 0 θ hθ)

lemma centerSpoke_unloaded (c u v : Vertex) (a b t d : ℝ) (z : Vertex)
    (hz : z≠c) (hu : z≠u) (hv : z≠v) :
    unloadedAt (centerSpokeWeight c u v a b t) (portLoadR u v 0 d) z := by
  refine ⟨by simp [portLoadR,hu,hv],?_⟩
  intro w
  constructor <;> simp [centerSpokeWeight,portWeight,hz,hu,hv]

lemma centerSpoke_weight_away (c u v : Vertex) (a b t : ℝ) (x y : Vertex)
    (hx : x≠c) (hy : y≠c) : centerSpokeWeight c u v a b t x y=1 := by
  simp [centerSpokeWeight,portWeight,hx,hy]

lemma centerSpoke_phase_away (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (x y : Vertex) (hx : x≠c) (hy : y≠c) : centerSpokePhase c u v φ θ x y=θ x y := by
  simp [centerSpokePhase,portPhase,hx,hy]

lemma centerSpoke_weight_u (c u v : Vertex) (a b t : ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokeWeight c u v a b t c u=a/t := by
  simp [centerSpokeWeight,portWeight,hc,hv,huv]

lemma centerSpoke_weight_v (c u v : Vertex) (a b t : ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokeWeight c u v a b t c v=b/t := by
  simp [centerSpokeWeight,portWeight,hc,hv,huv.symm]

lemma centerSpoke_phase_u (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hc : c≠u) (hv : c≠v) (huv : u≠v) : centerSpokePhase c u v φ θ c u=0 := by
  simp [centerSpokePhase,portPhase,hc,hv,huv]

lemma centerSpoke_phase_v (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    : centerSpokePhase c u v φ θ c v=φ := by
  simp [centerSpokePhase,portPhase]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Actual component BenzenoidTwoSpokeBlockV2 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Two physical same-colour terminals with a shared opposite-colour
degree-two center. Sign conventions are those of I+i t A, with
phase measured from the center to terminal 1. -/
noncomputable def spokeCol (a b φ : ℝ) : Matrix (Fin 2) Unit ℂ :=
  fun i _=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase (-φ)

noncomputable def spokeRow (a b φ : ℝ) : Matrix Unit (Fin 2) ℂ :=
  fun _ i=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase φ

noncomputable def spokePortD (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1:ℂ),(1+d:ℂ)]

noncomputable def spokeCorrection (a b d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a^2:ℝ):ℂ),((a*b:ℝ):ℂ)*phase φ;
    star (((a*b:ℝ):ℂ)*phase φ),((b^2+d:ℝ):ℂ)]

lemma spokePortD_sub_product (a b d φ : ℝ) :
    spokePortD d-spokeCol a b φ*spokeRow a b φ=1+spokeCorrection a b d φ := by
  have hp : phase (-φ)*phase φ=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spokePortD,spokeCol,spokeRow,spokeCorrection,Matrix.diagonal_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,phase_star,star_mul,
      Complex.star_def,Complex.conj_ofReal,←Complex.star_def]
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    calc
      _=1+(d:ℂ)-Complex.I^2*(b:ℂ)^2*(phase (-φ)*phase φ) := by ring
      _=_ := by rw [hp,Complex.I_sq];ring

/-- Exact elimination of the genuine center and arbitrary finite
interior. No change of the original terminal-to-interior couplings. -/
theorem two_spoke_body_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    [Invertible D] (a b d φ : ℝ) :
    (Matrix.fromBlocks (Matrix.fromBlocks D B C (spokePortD d))
      (Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ))
      (Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ))
      (1:Matrix Unit Unit ℂ)).det =
      D.det*(1+(-C*D⁻¹*B)+spokeCorrection a b d φ).det := by
  rw [Matrix.det_fromBlocks_one₂₂]
  have he :
      Matrix.fromBlocks D B C (spokePortD d)-
        Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ)*
        Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ)=
      Matrix.fromBlocks D B C (spokePortD d-spokeCol a b φ*spokeRow a b φ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,
        Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,mul_zero,sub_zero]
  rw [he,spokePortD_sub_product,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  congr 1
  apply congrArg Matrix.det
  simp only [Matrix.neg_mul,sub_eq_add_neg]
  abel

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSameColorStarDetV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- Two original center spokes, after eliminating their center of
diagonal one, give this Hermitian rank-one load on two same-colour
terminals, in addition to the two unit terminal diagonals. -/
noncomputable def sameColorStar (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1+x:ℝ):ℂ),(x:ℂ)*phase φ;(x:ℂ)*phase (-φ),((1+x:ℝ):ℂ)]

lemma sameColorStar_diag (x φ : ℝ) (i : Fin 2) : sameColorStar x φ i i=((1+x:ℝ):ℂ) := by
  fin_cases i <;> rfl

lemma sameColorStar_herm (x φ : ℝ) : star (sameColorStar x φ 1 0)=sameColorStar x φ 0 1 := by
  change star ((x:ℂ)*phase (-φ))=(x:ℂ)*phase φ
  simp [star_mul,phase_star,neg_neg,Complex.star_def,mul_comm]

theorem sameColorStar_plus_det (x φ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1) :
    (sameColorStar x φ+S).det =
      (((1+x+(S 0 0).re)*(1+x+(S 1 1).re)-‖S 0 1+(x:ℂ)*phase φ‖^2:ℝ):ℂ) := by
  have H10 : (sameColorStar x φ+S) 1 0=star ((sameColorStar x φ+S) 0 1) := by
    have H : star ((sameColorStar x φ+S) 1 0)=(sameColorStar x φ+S) 0 1 := by
      simp only [Matrix.add_apply,star_add,sameColorStar_herm,hs]
    rw [←H,star_star]
  rw [Matrix.det_fin_two,H10,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h00 : (sameColorStar x φ+S) 0 0=(((1+x+(S 0 0).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [real_of_complex_nonneg _ (hd 0)]
    push_cast
    ring
  have h11 : (sameColorStar x φ+S) 1 1=(((1+x+(S 1 1).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [real_of_complex_nonneg _ (hd 1)]
    push_cast
    ring
  have h01 : (sameColorStar x φ+S) 0 1=S 0 1+(x:ℂ)*phase φ := by
    change (x:ℂ)*phase φ+S 0 1=S 0 1+(x:ℂ)*phase φ
    ring
  rw [h00,h11,h01]
  push_cast
  ring

/-- Actual whole determinant optimality with the center spokes' relative
phase varied forces the isolated background two-port correction at zero
to be negative real. Positivity is the original bipartite determinant
positivity; no independent false cofactor modulus monotonicity assumed. -/
theorem sameColorStar_phase_max_forces_sign (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1)
    (x : ℝ) (hx : 0<x)
    (hpos : ∀ φ,0≤D*(sameColorStar x φ+S).det)
    (hmax : ∀ φ,‖D*(sameColorStar x φ+S).det‖≤‖D*(sameColorStar x 0+S).det‖) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hDre : 0<D.re := (RCLike.pos_iff.mp hD).1
  apply same_color_phase_min_forces_negative_real _ x hx
  intro φ
  have H := hmax φ
  rw [complex_norm_eq_re_of_nonneg _ (hpos φ),complex_norm_eq_re_of_nonneg _ (hpos 0),
    sameColorStar_plus_det x φ S hd hs,sameColorStar_plus_det x 0 S hd hs] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at H
  have H' := le_of_mul_le_mul_left H hDre
  linarith only [H']

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedPositivePortAlignV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]

/-- Rotate a PSD outside two-port correction to positive real cross
coupling. Rotating the remaining sector back preserves its *entire*
scalar data, and preserves the exact two-terminal determinant. -/
theorem align_same_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq' 
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedOutsideSchurV1 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Astra2.BenzenoidOneInterior.Geometry.FluxHex Matrix
open scoped Matrix ComplexOrder BigOperators

lemma terminalBlockLift_psd (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) : (terminalBlockLift i S).PosSemidef := by
  let F : Matrix (Fin 2) (Fin 3) ℂ := fun j k=>if k=sectorEnds i j then 1 else 0
  have he : terminalBlockLift i S=Fᴴ*S*F := by
    ext j k
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [F,terminalBlockLift,sectorEnds]
  rw [he]
  exact hS.conjTranspose_mul_mul_same F

/-- The three-terminal glued core exceeds its identity in PSD order,
for arbitrary phases in the individual genuine Schur sectors. -/
theorem gluedCore_minus_one_psd (x : ℝ) (hx : 0≤x)
    (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,(S i).PosSemidef) :
    (gluedCore x S-1).PosSemidef := by
  let J : Matrix (Fin 1) (Fin 3) ℂ := fun _ _=>1
  let X : Matrix (Fin 3) (Fin 3) ℂ := fun _ _=>(x:ℂ)
  have hX : X.PosSemidef := by
    have H : (Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun _=>show 0≤(x:ℂ) by exact_mod_cast hx)
    have he : X=Jᴴ*Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))*J := by
      ext i j
      simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
      simp [J,X]
    rw [he]
    exact H.conjTranspose_mul_mul_same J
  have he : gluedCore x S-1=X+((terminalBlockLift 0 (S 0)+terminalBlockLift 1 (S 1))+terminalBlockLift 2 (S 2)) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply]
    simp [gluedCore,X,Fin.sum_univ_three]
    ring
  rw [he]
  exact hX.add (((terminalBlockLift_psd 0 _ (hS 0)).add (terminalBlockLift_psd 1 _ (hS 1))).add
    (terminalBlockLift_psd 2 _ (hS 2)))

def corePortIndex (i : Fin 3) : Fin 2 ⊕ Fin 1 → Fin 3 :=
  fun j=>match j with | .inl k=>sectorEnds i k | .inr _=>i

lemma corePortIndex_bijective (i : Fin 3) : Function.Bijective (corePortIndex i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl (sectorEnds_injective i h)
    · exact False.elim (sectorEnds_ne i j h.symm)
    · exact False.elim (sectorEnds_ne i k h)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro j
    by_cases h : j=i
    · exact ⟨.inr 0,h.symm⟩
    · obtain ⟨k,hk⟩ := sectorEnds_cover i j (Ne.symm h)
      exact ⟨.inl k,hk⟩

noncomputable def corePortEquiv (i : Fin 3) : (Fin 2 ⊕ Fin 1) ≃ Fin 3 :=
  Equiv.ofBijective _ (corePortIndex_bijective i)

def outsideA (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  O.submatrix (sectorEnds i) (sectorEnds i)
def outsideB (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℂ :=
  O.submatrix (sectorEnds i) (fun _=>i)
def outsideD (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ :=
  O.submatrix (fun _=>i) (fun _=>i)

noncomputable def outsideT (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  outsideA O i-1-outsideB O i*(outsideD O i)⁻¹*(outsideB O i)ᴴ

/-- Eliminate the third terminal of the original outside core. If its
shifted identity part is PSD, the resulting two-port increment is PSD. -/
theorem outsideT_psd (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hK : (O-1).PosSemidef) : (outsideT O i).PosSemidef := by
  classical
  have hd : 0<O i i := by
    have h := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at h
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at h
    exact zero_lt_one.trans_le (sub_nonneg.mp h)
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have Ddiag : D=Matrix.diagonal (fun _ : Fin 1=>O i i) := by ext j k;fin_cases j <;> fin_cases k <;> rfl
  have hDp : D.PosDef := by rw [Ddiag,Matrix.posDef_diagonal_iff];intro j;exact hd
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp hDp.isUnit)
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k=>if k=i then 1 else 0)
  have hE : E.PosSemidef := Matrix.PosSemidef.diagonal (fun k=>by by_cases h : k=i <;> simp [h])
  have H := (hK.add hE).submatrix (corePortEquiv i)
  have he : (O-1+E).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A-1) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · simp [corePortEquiv,corePortIndex,A,outsideA,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_injective i).eq_iff,(sectorEnds_ne i j).symm]
      rw [Matrix.diagonal_apply]
      by_cases h : sectorEnds i j=sectorEnds i k <;> simp [h,(sectorEnds_ne i j).symm,(sectorEnds_ne i k).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_ne i j).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,sectorEnds_ne i k,hO.apply]
    · simp [corePortEquiv,corePortIndex,D,outsideD,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply]
  rw [he] at H
  exact (Matrix.PosDef.fromBlocks₂₂ (A-1) B hDp).mp H

/-- Exact outside factor for an arbitrary two-port sector correction at
the genuine two remaining terminal indices of the three-terminal core. -/
theorem outsideT_factor (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hd : 0<O i i) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+terminalBlockLift i S).det=O i i*(1+S+outsideT O i).det := by
  classical
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have hdetD : D.det=O i i := by rw [Matrix.det_fin_one];rfl
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (by rw [hdetD];exact ne_of_gt hd))
  have ee : ∀ k,(corePortEquiv i) k=corePortIndex i k := fun k=>rfl
  have he : (O+terminalBlockLift i S).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A+S) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · change O (sectorEnds i j) (sectorEnds i k)+terminalBlockLift i S (sectorEnds i j) (sectorEnds i k)=
          O (sectorEnds i j) (sectorEnds i k)+S j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O (sectorEnds i j) i+terminalBlockLift i S (sectorEnds i j) i=O (sectorEnds i j) i
      fin_cases i <;> fin_cases j <;> simp [terminalBlockLift,sectorEnds]
    · change O i (sectorEnds i k)+terminalBlockLift i S i (sectorEnds i k)=star (O (sectorEnds i k) i)
      rw [hO.apply i (sectorEnds i k)]
      fin_cases i <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O i i+terminalBlockLift i S i i=O i i
      fin_cases i <;> simp [terminalBlockLift]
  rw [←Matrix.det_submatrix_equiv_self (corePortEquiv i),he,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hdetD]
  congr 1
  apply congrArg Matrix.det
  change A+S-B*D⁻¹*Bᴴ=1+S+(A-1-B*D⁻¹*Bᴴ)
  abel

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidSharedPhysicalGlueV3 5838dab8f1fb177405741925cfd84fdb4188d6df -/
section

/- Actual component BenzenoidSharedSectorSpokePhysicalV6 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- All internal/port/center blocks of one real loaded body. The two
modified physical center spokes are those of the original shared-cell
core, and no other edge is changed. -/
theorem loaded_sector_spoke_matrix {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d)
      (fun z=>(sectorBodyEquiv p i z).val) t)=
      Matrix.fromBlocks (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) (spokePortD d))
      (Matrix.fromRows (0:Matrix (sectorInterior p i) Unit ℂ) (spokeCol α β φ))
      (Matrix.fromCols (0:Matrix Unit (sectorInterior p i) ℂ) (spokeRow α β φ))
      (1:Matrix Unit Unit ℂ) := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  have huV : u≠v := fun h=>by
    have e := (terminal_injective a b s h)
    exact (by decide : (0:Fin 2)≠1) (sectorEnds_injective i e)
  have hU (z : sectorInterior p i) : z.val≠u := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hV (z : sectorInterior p i) : z.val≠v := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hC (z : sectorInterior p i) : z.val≠c := ((sectorInterior_mem_iff p i _).mp z.property).2.1
  have heU : IsEdge (p.part i) c u :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have heV : IsEdge (p.part i) c v :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have hno (z : sectorInterior p i) : ¬IsEdge (p.part i) c z.val := by
    intro h
    obtain ⟨j,_,hj⟩ := (actual_sector_center_neigh p i _).mp h
    exact ((sectorInterior_mem_iff p i _).mp z.property).2.2 j hj
  have hnoRev (z : sectorInterior p i) : ¬IsEdge (p.part i) z.val c := fun h=>hno z (physical_edge_symm h)
  have hθ' := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have hsqrt : (Real.sqrt (1+d))^2=1+d := Real.sq_sqrt (by positivity)
  have htα : t*(α/t)=α := by field_simp [ne_of_gt ht]
  have htβ : t*(β/t)=β := by field_simp [ne_of_gt ht]
  have hC' (z : sectorInterior p i) : z.val≠(a,b,s) := hC z
  have hW (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      centerSpokeWeight (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) α β t x y=1 :=
    centerSpoke_weight_away c u v α β t x y hx hy
  have hP (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      phaseZ (centerSpokePhase (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) φ θ) x y=phaseZ θ x y := by
    unfold phaseZ
    rw [centerSpoke_phase_away c u v φ θ x y hx hy]
  rw [loadedShift_as_weighted]
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have H := congrFun (congrFun (physicalShift_weighted (p.part i) θ
        (Subtype.val : sectorInterior p i → Vertex) t) x) y
    by_cases h : x=y <;> simpa [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,
      sectorD,c,u,v,portLoadR,hU,hV,hC,hC',hW,hP,h] using H.symm
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center]
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hnoRev]
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center]
  · have hno' : ∀ j k : Fin 2,¬IsEdge (p.part i)
          (terminal a b s (sectorEnds i j)) (terminal a b s (sectorEnds i k)) := by
      intro j k h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    fin_cases x <;> fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,portLoadR,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,spokePortD,Matrix.diagonal_apply,u,v,huV,huV.symm,hno',hsqrt]
  · have hrevU := physical_edge_symm heU
    have hrevV := physical_edge_symm heV
    fin_cases x <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,spokeCol,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,hrevU,hrevV]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hno]
  · fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,spokeRow,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,heU,heV]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_center,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,portLoadR,c,u,v,hcU,hcV,Matrix.one_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedAbstractGlueV4 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

lemma terminalBlockLift_zero (i : Fin 3) : terminalBlockLift i 0=0 := by
  ext j k
  simp [terminalBlockLift]

lemma gluedCore_update (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x (Function.update S i T)=
      gluedCore x (Function.update S i 0)+terminalBlockLift i T := by
  ext j k
  fin_cases i <;>
    simp [gluedCore,Matrix.add_apply,Fin.sum_univ_three,Function.update,terminalBlockLift_zero] <;> ring

/-- Replace a genuine one-interior body by its zero-phase determinant
and an admissibly phase-rotated zero-phase sector correction. The other
two bodies' scalar certificates remain unchanged. The final comparison
uses the ordinary three-sector invariant theorem. -/
theorem shared_core_compare (x : ℝ) (hx : 0≤x)
    (i : Fin 3) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hV : ∀ j,(dataOf (d j) (S j)).Valid x)
    (hV' : ∀ j,(dataOf (d' j) (S' j)).Valid x)
    (hd : ∀ j,0≤d j)
    (hsgn : ∀ j,S' j 0 1≤0)
    (hle : ∀ j,j≠i→(dataOf (d j) (S j)).InvariantsLE (dataOf (d' j) (S' j)))
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,d' j)*(gluedCore x S').det.re := by
  classical
  let O := gluedCore x (Function.update S i 0)
  have hK : (O-1).PosSemidef := gluedCore_minus_one_psd x hx _
    (by
      intro j
      by_cases h : j=i
      · subst j
        simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
      · simpa [Function.update,h] using hS j)
  have hO : O.PosSemidef := by
    have H := hK.add Matrix.PosSemidef.one
    rw [sub_add_cancel] at H
    exact H
  have hdO : 0<O i i := by
    have H := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at H
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at H
    exact zero_lt_one.trans_le (sub_nonneg.mp H)
  let T := outsideT O i
  have hT := outsideT_psd O i hO.isHermitian hK
  obtain ⟨Q,hQ,hQ',hQT,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  let R := Qᴴ*S' i*Q
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hR : R.PosSemidef := (hS' i).conjTranspose_mul_mul_same Q
  have hdataR : dataOf (d' i) R=dataOf (d' i) (S' i) := hdata _ _
  have hsplit : gluedCore x S=O+terminalBlockLift i (S i) := by
    have H := gluedCore_update x S i (S i)
    simpa [Function.update_eq_self,O] using H
  have hsplit' : gluedCore x Ss=O+terminalBlockLift i R := gluedCore_update x S i R
  have hdre : 0≤(O i i).re := (RCLike.pos_iff.mp hdO).1.le
  have hb : (O i i).im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (gluedCore x S).det.re=(O i i).re*(1+S i+T).det.re := by
    rw [hsplit,outsideT_factor O i hO.isHermitian hdO]
    simp [T,Complex.mul_re,hb]
  have hf' : (gluedCore x Ss).det.re=(O i i).re*(1+S' i+alignedSamePort T).det.re := by
    rw [hsplit',outsideT_factor O i hO.isHermitian hdO,←hdet (S' i)]
    simp [T,Complex.mul_re,hb]
  have hprod (f : Fin 3→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0≤∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  have hfirst : (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,ds j)*(gluedCore x Ss).det.re := by
    rw [hpd,hpds,hf,hf']
    have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hdre)
    calc
      _=( (∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d i*(1+S i+T).det.re) := by ring
      _≤((∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d' i*(1+S' i+alignedSamePort T).det.re) := H
      _=_ := by ring
  refine hfirst.trans (glued_core_comparison x ds d' Ss S' hx ?_ hS' ?_ hV' hsgn ?_)
  · intro j
    by_cases h : j=i
    · subst j;simpa [Ss] using hR
    · simpa [Ss,Function.update,h] using hS j
  · intro j
    by_cases h : j=i
    · subst j;simpa [ds,Ss,hdataR] using hV' i
    · simpa [ds,Ss,Function.update,h] using hV j
  · intro j
    by_cases h : j=i
    · subst j
      have hh : (dataOf (d' i) (S' i)).InvariantsLE (dataOf (d' i) (S' i)) := ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
      simpa [ds,Ss,hdataR] using hh
    · simpa [ds,Ss,Function.update,h] using hle j h

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidAdjacentSharedCardV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- Adjacent physical vertices share exactly the two cells incident
to their common edge, in each of the six lattice orientations. -/
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedWeightedSpokeMatrixV1 df6a5daf57a7e53989d0aaac4e1706d3a9a979c4 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Load the selected sector's original degree-two center spokes and
port mass, retaining every existing internal positive load and physical
edge weight. The selected original core was protected beforehand. -/
theorem loaded_weighted_sector_spoke_matrix {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (R : Vertex → ℝ)
    (hc0 : unloadedAt W R (a,b,s))
    (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z)
      (fun z=>(sectorBodyEquiv p i z).val) t)=
      Matrix.fromBlocks (Matrix.fromBlocks (loadedSectorD p i θ W R t) (sectorB p i θ t)
        (sectorC p i θ t) (spokePortD d))
      (Matrix.fromRows (0:Matrix (sectorInterior p i) Unit ℂ) (spokeCol α β φ))
      (Matrix.fromCols (0:Matrix Unit (sectorInterior p i) ℂ) (spokeRow α β φ))
      (1:Matrix Unit Unit ℂ) := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  have huV : u≠v := fun h=>by
    have e := (terminal_injective a b s h)
    exact (by decide : (0:Fin 2)≠1) (sectorEnds_injective i e)
  have hU (z : sectorInterior p i) : z.val≠u := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hV (z : sectorInterior p i) : z.val≠v := ((sectorInterior_mem_iff p i _).mp z.property).2.2 _
  have hC (z : sectorInterior p i) : z.val≠c := ((sectorInterior_mem_iff p i _).mp z.property).2.1
  have heU : IsEdge (p.part i) c u :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have heV : IsEdge (p.part i) c v :=
    (actual_sector_center_neigh p i _).mpr ⟨_,sectorEnds_ne i _,rfl⟩
  have hno (z : sectorInterior p i) : ¬IsEdge (p.part i) c z.val := by
    intro h
    obtain ⟨j,_,hj⟩ := (actual_sector_center_neigh p i _).mp h
    exact ((sectorInterior_mem_iff p i _).mp z.property).2.2 j hj
  have hnoRev (z : sectorInterior p i) : ¬IsEdge (p.part i) z.val c := fun h=>hno z (physical_edge_symm h)
  have hθ' := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have hsqrt : (Real.sqrt (1+d))^2=1+d := Real.sq_sqrt (by positivity)
  have htα : t*(α/t)=α := by field_simp [ne_of_gt ht]
  have htβ : t*(β/t)=β := by field_simp [ne_of_gt ht]
  have hC' (z : sectorInterior p i) : z.val≠(a,b,s) := hC z
  have hwC (z : Vertex) : W c z=1 := (hc0.2 z).1
  have hwCr (z : Vertex) : W z c=1 := (hc0.2 z).2
  have hwU (z : Vertex) : W u z=1 := ((ht0 (sectorEnds i 0)).2 z).1
  have hwUr (z : Vertex) : W z u=1 := ((ht0 (sectorEnds i 0)).2 z).2
  have hwV (z : Vertex) : W v z=1 := ((ht0 (sectorEnds i 1)).2 z).1
  have hwVr (z : Vertex) : W z v=1 := ((ht0 (sectorEnds i 1)).2 z).2
  have hrC : R c=1 := hc0.1
  have hrU : R u=1 := (ht0 (sectorEnds i 0)).1
  have hrV : R v=1 := (ht0 (sectorEnds i 1)).1
  have hwT (j : Fin 2) (z : Vertex) : W (terminal a b s (sectorEnds i j)) z=1 :=
    ((ht0 (sectorEnds i j)).2 z).1
  have hwTr (j : Fin 2) (z : Vertex) : W z (terminal a b s (sectorEnds i j))=1 :=
    ((ht0 (sectorEnds i j)).2 z).2
  have hW (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      centerSpokeWeight (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) α β t x y=1 :=
    centerSpoke_weight_away c u v α β t x y hx hy
  have hP (x y : Vertex) (hx : x≠(a,b,s)) (hy : y≠(a,b,s)) :
      phaseZ (centerSpokePhase (a,b,s) (terminal a b s (sectorEnds i 0))
        (terminal a b s (sectorEnds i 1)) φ θ) x y=phaseZ θ x y := by
    unfold phaseZ
    rw [centerSpoke_phase_away c u v φ θ x y hx hy]
  rw [loadedShift_as_weighted]
  ext x y
  rcases x with (x|x)|x <;> rcases y with (y|y)|y
  · have H := congrFun (congrFun (loadedShift_as_weighted (p.part i) θ W R
        (Subtype.val : sectorInterior p i → Vertex) t) x) y
    by_cases h : x=y <;> simpa [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,
      loadedSectorD,c,u,v,portLoadR,hU,hV,hC,hC',hW,hP,h] using H.symm
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,sector_B_entry]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hnoRev]
  · rw [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,sector_C_entry _ _ _ hθ]
    simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_internal,sectorBodyEquiv_terminal,
      hW,hP,hC',terminal_ne_center,hwT,hwTr]
  · have hno' : ∀ j k : Fin 2,¬IsEdge (p.part i)
          (terminal a b s (sectorEnds i j)) (terminal a b s (sectorEnds i k)) := by
      intro j k h
      exact physical_edge_opposite h (by rw [terminal_color,terminal_color])
    fin_cases x <;> fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,portLoadR,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,spokePortD,Matrix.diagonal_apply,u,v,huV,huV.symm,hno',hsqrt,hwU,hwUr,hwV,hwVr,hrU,hrV]
  · have hrevU := physical_edge_symm heU
    have hrevV := physical_edge_symm heV
    fin_cases x <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,spokeCol,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,hrevU,hrevV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,WeightedDet.weightedPhaseMatrix,
      sectorBodyEquiv_internal,sectorBodyEquiv_center,c,hno]
  · fin_cases y <;>
      simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_terminal,sectorBodyEquiv_center,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,spokeRow,c,u,v,centerSpokeWeight,portWeight,
        centerSpokePhase,portPhase,hcU,hcV,hcU.symm,hcV.symm,huV,huV.symm,
        htα,htβ,phaseZ,phase,heU,heV,hwCr,hwC]
    exact Or.inl (congrArg Complex.exp (by ring))
  · simp [WeightedDet.weightedPhaseMatrix,sectorBodyEquiv_center,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,portLoadR,c,u,v,hcU,hcV,Matrix.one_apply,hrC]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidFigureEightLeafV4 a2a599a3c65419fc2224fc9124a90670128cc0d3 -/
section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual bicyclic graph with a figure-eight core has an outside
leaf whenever it has any vertex outside the core. The graph's degree
sum leaves exactly two excess degrees, both at the common core vertex. -/
theorem figure_eight_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card=Fintype.card V+1)
    (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hproper : ∃ v : V,v∉Finset.univ.image r) :
    ∃ v : V,v∉Finset.univ.image r ∧ G.degree v=1 := by
  classical
  let C := Finset.univ.image r
  letI : Nontrivial V := ⟨r 0,r 1,hr.ne (by decide)⟩
  have hinner (i : Fin 5) : (G.neighborFinset (r i)∩C).card=(if i=0 then 4 else 2) := by
    let N := Finset.univ.filter (figureEightAdj i)
    have he : G.neighborFinset (r i)∩C=N.image r := by
      ext v
      simp only [C,N,Finset.mem_inter,SimpleGraph.mem_neighborFinset,
        Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨h,⟨j,rfl⟩⟩
        exact ⟨j,(hcore i j).mp h,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(hcore i j).mpr h,j,rfl⟩
    rw [he,Finset.card_image_of_injective _ hr]
    change (Finset.univ.filter (figureEightAdj i)).card=_
    have f0 : Finset.univ.filter (figureEightAdj 0)={1,2,3,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f1 : Finset.univ.filter (figureEightAdj 1)={0,2} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f2 : Finset.univ.filter (figureEightAdj 2)={0,1} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f3 : Finset.univ.filter (figureEightAdj 3)={0,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f4 : Finset.univ.filter (figureEightAdj 4)={0,3} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    fin_cases i
    · change (Finset.univ.filter (figureEightAdj 0)).card=4
      rw [f0];decide
    · change (Finset.univ.filter (figureEightAdj 1)).card=2
      rw [f1];decide
    · change (Finset.univ.filter (figureEightAdj 2)).card=2
      rw [f2];decide
    · change (Finset.univ.filter (figureEightAdj 3)).card=2
      rw [f3];decide
    · change (Finset.univ.filter (figureEightAdj 4)).card=2
      rw [f4];decide
  by_contra hn
  push Not at hn
  let base (v : V) : ℕ := 2+if v=r 0 then 2 else 0
  have hbase (v : V) : base v≤G.degree v := by
    by_cases h : v∈C
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset (r i)∩C⊆G.neighborFinset (r i))
      rw [hinner,G.card_neighborFinset_eq_degree] at hh
      by_cases hi : i=0 <;> simpa [base,hr.eq_iff,hi] using hh
    · have h0 : v≠r 0 := fun h'=>h (h'.symm ▸ Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
      have hd := hconn.preconnected.degree_pos_of_nontrivial v
      have hh := hn v h
      simp [base,h0]
      omega
  have htotal : (∑ v : V,base v)=∑ v : V,G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [base,Finset.sum_add_distrib]
    omega
  have hdeg (v : V) : G.degree v=base v :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ)=>hbase v).mp htotal) v (Finset.mem_univ _)).symm
  have hstable (u v : V) (had : G.Adj u v) (hu : u∈C) : v∈C := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have hc : (G.neighborFinset (r i)).card≤(G.neighborFinset (r i)∩C).card := by
      rw [G.card_neighborFinset_eq_degree,hdeg,hinner]
      by_cases hi : i=0 <;> simp [base,hr.eq_iff,hi]
    have he : G.neighborFinset (r i)∩C=G.neighborFinset (r i) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
    have hv : v∈G.neighborFinset (r i) := (G.mem_neighborFinset (r i) v).mpr had
    rw [←he] at hv
    exact (Finset.mem_inter.mp hv).2
  obtain ⟨w,hw⟩ := hproper
  obtain ⟨p⟩ := hconn.preconnected (r 0) w
  have along {a b : V} (p : G.Walk a b) : a∈C→b∈C := by
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hstable a b hab ha)
  exact hw (along p (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidSeparatedBridgeV1 c6424af027a319eb6f013fbda9352e62d5d197ec -/
section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- A genuine walk from a set to its outside crosses an actual edge. -/
theorem crossing_edge {V : Type*} (G : SimpleGraph V) (A : Set V)
    {a b : V} (p : G.Walk a b) (ha : a∈A) (hb : b∉A) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ s(x,y)∈p.edges := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b hac q ih =>
    by_cases hc : c∈A
    · obtain ⟨x,y,hx,hy,hxy,he⟩ := ih hc hb
      exact ⟨x,y,hx,hy,hxy,by simp [SimpleGraph.Walk.edges_cons,he]⟩
    · exact ⟨a,c,ha,hc,hac,by simp [SimpleGraph.Walk.edges_cons]⟩

/-- Even when a connected graph is cut at a bridge, every vertex can
still reach at least one of the endpoints in the graph with that edge
deleted. No cardinality assumption. -/
theorem two_sides_after_delete {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (x y z : V) :
    (G.deleteEdges {s(x,y)}).Reachable x z ∨ (G.deleteEdges {s(x,y)}).Reachable y z := by
  let G' := G.deleteEdges {s(x,y)}
  have along {a b : V} (p : G.Walk a b) :
      G'.Reachable x a ∨ G'.Reachable y a →
      G'.Reachable x b ∨ G'.Reachable y b := by
    induction p with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro h
      apply ih
      by_cases he : s(a,c)=s(x,y)
      · rcases (Sym2.eq_iff.mp he) with h|h
        · exact Or.inr (h.2.symm ▸ SimpleGraph.Reachable.rfl)
        · exact Or.inl (h.2.symm ▸ SimpleGraph.Reachable.rfl)
      · have h' : G'.Adj a c := SimpleGraph.deleteEdges_adj.mpr ⟨hac,by simpa using he⟩
        exact h.imp (fun g=>g.trans h'.reachable) (fun g=>g.trans h'.reachable)
  obtain ⟨p⟩ := hG.preconnected x z
  exact along p (Or.inl SimpleGraph.Reachable.rfl)

/-- When every simple cycle edge lies in one of two disjoint complete
cores, a genuine bridge separates those cores. The proof uses a simple
path, not edge-count estimates or numerical geometry. -/
theorem bridge_separates_complete_cores {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (A B : Set V) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : ∀ x y,x∈A → y∈A → x≠y → G.Adj x y)
    (hBc : ∀ x y,x∈B → y∈B → x≠y → G.Adj x y)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ x y,p.toSubgraph.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ G.IsBridge s(x,y) ∧
      (∀ a∈A,(G.deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b∈B,(G.deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hb' : b∉A := fun h=>Set.disjoint_left.mp hAB h hb
  obtain ⟨p,hp⟩ := hG.exists_isPath a b
  obtain ⟨x,y,hx,hy,hxy,he⟩ := crossing_edge G A p ha hb'
  have hxB : x∉B := fun h=>Set.disjoint_left.mp hAB hx h
  have hbridge : G.IsBridge s(x,y) := by
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)).mpr
    intro u c hc he'
    have h := hcycle u c hc x y (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he')
    exact h.elim (fun h=>hy h.2) (fun h=>hxB h.1)
  let G' := G.deleteEdges {s(x,y)}
  have hAc' (u : V) (hu : u∈A) : G'.Reachable x u := by
    by_cases h : x=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hAc x u hx hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hy (h.2 ▸ hu)) (fun h=>hy (h.1 ▸ hx))
  have hBc' (u : V) (hu : u∈B) : G'.Reachable b u := by
    by_cases h : b=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hBc b u hb hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hxB (h.1 ▸ hb)) (fun h=>hxB (h.2 ▸ hu))
  have habridge : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbridge
  have hnay : ¬G'.Reachable a y := fun h=>habridge ((hAc' a ha).trans h)
  have hxb : ¬G'.Reachable x b := by
    intro hxb
    have hnby : ¬G'.Reachable b y := fun h=>habridge (hxb.trans h)
    exact (hp.isTrail.not_mem_edges_of_not_reachable (x:=x) hnay hnby) he
  have hyb : G'.Reachable y b := (two_sides_after_delete G hG x y b).resolve_left hxb
  exact ⟨x,y,hx,hy,hxy,hbridge,hAc',fun u hu=>hyb.trans (hBc' u hu)⟩

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidTwoAdjacentFillSupportV1 215b9d17d35ad1880a2cb05fc57fadc2784e25bc -/
section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry

end


/- Exact accepted private module BenzenoidTwoAdjacentCycleSupportV1 319eaa3d22223264fa656e65c10142c922fb4cff -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the union of complete triangular faces. -/
theorem dual_cycle_edges_in_complete_triangles (H C : Finset Cell) (hB : IsBenzenoid H)
    (hcore : ∀ w : Vertex, cellsOf w⊆H → cellsOf w⊆C)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    x.val∈C ∧ y.val∈C := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : (a,b)∈C ∧ (a+1,b)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have VC (a b : ℤ) (hn : v a b≠0) : (a,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have DC (a b : ℤ) (hn : d a b≠0) : (a+1,b)∈C ∧ (a,b+1)∈C := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨hcore _ hU (by simp [cellsOf]),hcore _ hU (by simp [cellsOf])⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨hcore _ hD (by simp [cellsOf]),hcore _ hD (by simp [cellsOf])⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
  · rw [E,flag_symm] at H0
    rw [E]
    simpa only [sub_add_cancel,and_comm] using DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidBridgePhysicalGeometryV3 8ca2ea6285d8546a09fc53065bf846c14f6beb5f -/
section

/- Source component BenzenoidSeparatedCycleEdgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the same complete triangular face; this is the exact bridge criterion. -/
theorem dual_cycle_edge_has_full_triangle (H : Finset Cell) (hB : IsBenzenoid H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    ∃ z : Vertex,cellsOf z⊆H ∧ x.val∈cellsOf z ∧ y.val∈cellsOf z := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a+1,b)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b-1,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have VC (a b : ℤ) (hn : v a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a-1,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have DC (a b : ℤ) (hn : d a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a+1,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalBridgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Two disjoint complete elementary triangles are separated by an actual
cell-adjacency bridge when they are the only complete triangles of the
hole-free benzenoid. This uses the genuine finite F₂ fill, not a
heuristic enumeration or a statement about a surrogate graph. -/
theorem separated_two_triple_bridge (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hdisj : Disjoint (cellsOf u) (cellsOf v))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v) :
    ∃ x y : ↑(H : Set Cell),x.val∈cellsOf u ∧ y.val∉cellsOf u ∧
      (cellGraph.induce (H : Set Cell)).Adj x y ∧
      (cellGraph.induce (H : Set Cell)).IsBridge s(x,y) ∧
      (∀ a : ↑(H : Set Cell),a.val∈cellsOf u →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b : ↑(H : Set Cell),b.val∈cellsOf v →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let A : Set ↑(H : Set Cell) := {x | x.val∈cellsOf u}
  let B : Set ↑(H : Set Cell) := {x | x.val∈cellsOf v}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp hdisj (show z.val∈cellsOf u from hz) (show z.val∈cellsOf v from hz')
  have hA : A.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf u).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hu hc⟩,hc⟩
  have hBc : B.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hv hc⟩,hc⟩
  have hAc (x y : ↑(H : Set Cell)) (hx : x∈A) (hy : y∈A) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hBc' (x y : ↑(H : Set Cell)) (hx : x∈B) (hy : y∈B) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hcy (z : ↑(H : Set Cell)) (p : G.Walk z z) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    rcases huniq w hw with rfl|rfl
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
  exact Astra2.BenzenoidSeparated.bridge_separates_complete_cores G hB.2.1 A B hAB hA hBc hAc hBc' hcy

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedComponentCellsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

noncomputable def componentCells (H : Finset Cell) (G : SimpleGraph ↑(H : Set Cell))
    (x : ↑(H : Set Cell)) : Finset Cell := by
  classical
  exact H.filter (fun c=>∃ h : c∈H,G.Reachable x ⟨c,h⟩)

lemma mem_componentCells {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    {x : ↑(H : Set Cell)} {c : Cell} :
    c∈componentCells H G x ↔ ∃ h : c∈H,G.Reachable x ⟨c,h⟩ := by
  classical
  simp only [componentCells,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h; exact ⟨h.choose,h⟩

lemma componentCells_connected {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    (hle : G≤cellGraph.induce (H : Set Cell)) (x : ↑(H : Set Cell)) :
    (cellGraph.induce (componentCells H G x : Set Cell)).Connected := by
  classical
  let C := G.connectedComponentMk x
  let f : C.toSimpleGraph →g cellGraph.induce (componentCells H G x : Set Cell) :=
    ⟨fun z=>⟨z.val.val,mem_componentCells.mpr ⟨z.val.property,
        (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,
      fun {_ _} h=>hle h⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨h,hh⟩ := mem_componentCells.mp z.property
    let a : C := ⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph

/-- Two genuine reachability components after cutting a bridge partition
the actual finite cell set, with only the original bridge crossing. -/
theorem bridge_cells_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (x y : ↑(H : Set Cell)) (hxy : (cellGraph.induce (H : Set Cell)).Adj x y)
    (hbr : (cellGraph.induce (H : Set Cell)).IsBridge s(x,y)) :
    let G := (cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}
    let L := componentCells H G x
    let R := componentCells H G y
    L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L∪R=H ∧
    (cellGraph.induce (L : Set Cell)).Connected ∧
    (cellGraph.induce (R : Set Cell)).Connected ∧
    (∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=x.val ∧ d=y.val) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let G' := G.deleteEdges {s(x,y)}
  let L := componentCells H G' x
  let R := componentCells H G' y
  have hnr : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbr
  have hx : x.val∈L := mem_componentCells.mpr ⟨x.property,SimpleGraph.Reachable.rfl⟩
  have hy : y.val∈R := mem_componentCells.mpr ⟨y.property,SimpleGraph.Reachable.rfl⟩
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro c hl hr
    obtain ⟨hc,hl⟩ := mem_componentCells.mp hl
    obtain ⟨hc',hr⟩ := mem_componentCells.mp hr
    exact hnr (hl.trans hr.symm)
  have he : L∪R=H := by
    ext z
    simp only [Finset.mem_union]
    change (z∈componentCells H G' x ∨ z∈componentCells H G' y) ↔ z∈H
    simp only [mem_componentCells]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hz
      rcases Astra2.BenzenoidSeparated.two_sides_after_delete G hB.2.1 x y ⟨z,hz⟩ with hl|hr
      · exact Or.inl ⟨hz,hl⟩
      · exact Or.inr ⟨hz,hr⟩
  refine ⟨⟨x.val,hx⟩,⟨y.val,hy⟩,hd,he,
    componentCells_connected (SimpleGraph.deleteEdges_le _) x,
    componentCells_connected (SimpleGraph.deleteEdges_le _) y,?_⟩
  intro c hc d hd' had
  obtain ⟨h1,hc'⟩ := mem_componentCells.mp hc
  obtain ⟨h2,hd''⟩ := mem_componentCells.mp hd'
  have heq : s((⟨c,h1⟩ : ↑(H : Set Cell)),⟨d,h2⟩)=s(x,y) := by
    by_contra hn
    have hh : G'.Adj ⟨c,h1⟩ ⟨d,h2⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨had,by simpa using hn⟩
    exact hnr (hc'.trans (hh.reachable.trans hd''.symm))
  rcases Sym2.eq_iff.mp heq with heq|heq
  · exact ⟨congrArg Subtype.val heq.1,congrArg Subtype.val heq.2⟩
  · have hc_eq : c=y.val := congrArg Subtype.val heq.1
    exact False.elim (Finset.disjoint_left.mp hd (hc_eq ▸ hc) hy)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedHoleFreeV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At least one of the two forward lattice neighbors of a cell maximal
in its first coordinate lies outside the original union when at most
one physical adjacency crosses the partition. -/
theorem partition_has_outside_neighbor (H L R : Finset Cell) (hunion : L∪R=H)
    (hR : R.Nonempty) (a b : Cell)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ c∈R,∃ d, d∉H ∧ cellGraph.Adj c d := by
  classical
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image R Prod.fst hR
  obtain ⟨i,j⟩ := c
  let d1 : Cell := (i+1,j)
  let d2 : Cell := (i+1,j-1)
  have he1 : cellGraph.Adj (i,j) d1 := by simp [d1,grid_neighbors]
  have he2 : cellGraph.Adj (i,j) d2 := by simp [d2,grid_neighbors]
  have hn1 : d1∉R := fun h=>by have hh:=hmax d1 h;dsimp [d1] at hh;omega
  have hn2 : d2∉R := fun h=>by have hh:=hmax d2 h;dsimp [d2] at hh;omega
  by_cases h1 : d1∈H
  · by_cases h2 : d2∈H
    · have hL1 : d1∈L := (Finset.mem_union.mp (hunion.symm ▸ h1)).resolve_right hn1
      have hL2 : d2∈L := (Finset.mem_union.mp (hunion.symm ▸ h2)).resolve_right hn2
      have hh1 := (hcross d1 hL1 (i,j) hc he1.symm).1
      have hh2 := (hcross d2 hL2 (i,j) hc he2.symm).1
      have hh := congrArg Prod.snd (hh1.trans hh2.symm)
      dsimp [d1,d2] at hh
      omega
    · exact ⟨(i,j),hc,d2,h2,he2⟩
  · exact ⟨(i,j),hc,d1,h1,he1⟩

/-- Both sides of a single-bridge partition of a hole-free finite
benzenoid are themselves hole-free. The complement connectivity uses
an actual outward lattice edge, not a planar picture assumption. -/
theorem bridge_partition_hole_free (H L R : Finset Cell) (hB : IsBenzenoid H)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hLc : (cellGraph.induce (L : Set Cell)).Connected)
    (hRc : (cellGraph.induce (R : Set Cell)).Connected)
    (a b : Cell) (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d→c=a∧d=b) :
    IsBenzenoid L ∧ IsBenzenoid R := by
  classical
  have hrev : ∀ c∈R,∀ d∈L,cellGraph.Adj c d→c=b∧d=a := by
    intro c hc d hd he
    exact (hcross d hd c hc he.symm).symm
  obtain ⟨c,hc,d,hd,he⟩ := partition_has_outside_neighbor H L R hunion hR a b hcross
  obtain ⟨c',hc',d',hd',he'⟩ := partition_has_outside_neighbor H R L
    (by rwa [Finset.union_comm]) hL b a hrev
  have hCL : (L : Set Cell)ᶜ=(R : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉L ↔ z∈R ∨ z∉H
    tauto
  have hCR : (R : Set Cell)ᶜ=(L : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉R ↔ z∈L ∨ z∉H
    tauto
  refine ⟨⟨hL,hLc,?_⟩,⟨hR,hRc,?_⟩⟩
  · rw [hCL]
    exact SimpleGraph.connected_induce_union hRc.preconnected hB.2.2.preconnected hc hd he
  · rw [hCR]
    exact SimpleGraph.connected_induce_union hLc.preconnected hB.2.2.preconnected hc' hd' he'

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalPortsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

theorem bridge_vertices_inter (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    verts L∩verts R=corners a∩corners b := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hl,hr⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hl
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hr
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ hd)
    obtain ⟨rfl,rfl⟩ := hcross c hc d hd (sector_cells_adj hcu hdu hne)
    exact ⟨hcu,hdu⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(vert_iff _ _).mpr ⟨a,ha,h1⟩,(vert_iff _ _).mpr ⟨b,hb,h2⟩⟩

lemma neighboring_corners_lace {a b : Cell} (he : cellGraph.Adj a b)
    {u v : Vertex} (hu : u∈corners a∩corners b) (hv : v∈corners a∩corners b)
    (hne : u≠v) : lace u v := by
  have R (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j))
      (hv : v∈corners (i,j)∩corners (i+1,j)) : lace u v := by
    rw [corner_inter_right] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inl rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inl rfl)))
    · exact False.elim (hne rfl)
  have U (i j : ℤ) (hu : u∈corners (i,j)∩corners (i,j+1))
      (hv : v∈corners (i,j)∩corners (i,j+1)) : lace u v := by
    rw [corner_inter_up] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inr rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inr rfl)))
    · exact False.elim (hne rfl)
  have D (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j-1))
      (hv : v∈corners (i,j)∩corners (i+1,j-1)) : lace u v := by
    rw [corner_inter_diag] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i (j-1) _).mpr (Or.inl rfl)
    · exact lace_symm ((lace_up i (j-1) _).mpr (Or.inl rfl))
    · exact False.elim (hne rfl)
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rcases (grid_neighbors i j k l).mp he with H|H|H|H|H|H <;> rw [H] at hu hv
  · exact R i j hu hv
  · exact R (i-1) j (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact U i j hu hv
  · exact U i (j-1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact D i j hu hv
  · exact D (i-1) (j+1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)

/-- The only overlap consists of the two vertices of one actual physical
edge, present on both sides. -/
theorem bridge_two_physical_ports (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R) (he : cellGraph.Adj a b)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ u v : Vertex,u≠v ∧ verts L∩verts R={u,v} ∧ IsEdge L u v ∧ IsEdge R u v := by
  classical
  have hc := overlap_card a b he
  obtain ⟨u,v,hne,hset⟩ := Finset.card_eq_two.mp hc
  have hu : u∈corners a∩corners b := by rw [hset];simp
  have hv : v∈corners a∩corners b := by rw [hset];simp
  have hl := neighboring_corners_lace he hu hv hne
  have hua := (corner_iff _ _).mp (Finset.mem_inter.mp hu).1
  have hva := (corner_iff _ _).mp (Finset.mem_inter.mp hv).1
  have hub := (corner_iff _ _).mp (Finset.mem_inter.mp hu).2
  have hvb := (corner_iff _ _).mp (Finset.mem_inter.mp hv).2
  exact ⟨u,v,hne,(bridge_vertices_inter L R hdisj a b ha hb hcross).trans hset,
    ⟨hl.1,hl.2,⟨a,Finset.mem_inter.mpr ⟨hua,hva⟩,ha⟩⟩,
    ⟨hl.1,hl.2,⟨b,Finset.mem_inter.mpr ⟨hub,hvb⟩,hb⟩⟩⟩

/-- An edge in the original union can only connect vertices in a single
side. There is no hidden cross-edge bypassing the two physical ports. -/
theorem bridge_original_edge_cover (H L R : Finset Cell) (hunion : L∪R=H) (u v : Vertex) :
    IsEdge H u v ↔ IsEdge L u v ∨ IsEdge R u v := by
  rw [←hunion]
  constructor
  · rintro ⟨h1,h2,c,hc,hunion'⟩
    rcases Finset.mem_union.mp hunion' with hl|hr
    · exact Or.inl ⟨h1,h2,⟨c,hc,hl⟩⟩
    · exact Or.inr ⟨h1,h2,⟨c,hc,hr⟩⟩
  · rintro (⟨h1,h2,c,hc,hl⟩|⟨h1,h2,c,hc,hr⟩)
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inl hl)⟩⟩
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inr hr)⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortNeighborsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At each corner of an original cell exactly two of the three lattice
neighbors belong to that single hexagon. -/
theorem singleton_corner_neighbors (c : Cell) (u : Vertex) (hu : c∈cellsOf u) :
    ∃ v w : Vertex,v≠w ∧ (∀ z,IsEdge {c} u z ↔ z=v∨z=w) := by
  rcases u with ⟨a,b,t⟩
  cases t
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,true),(a,b+1,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b+1,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b-1,false),(a-1,b,false),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a,b-1,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a-1,b,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega

/-- The actual incidence of a shared corner on one side derives
exclusively from its original distinguished bridge cell. -/
theorem bridge_shared_vertex_edge_iff (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R) :
    IsEdge L u v ↔ IsEdge {a} u v := by
  constructor
  · rintro ⟨h1,h2,c,hc,hcl⟩
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hcl (e.symm ▸ hd)
    have h := (hcross c hcl d hd (sector_cells_adj (Finset.mem_inter.mp hc).1 hdu hne)).1
    exact ⟨h1,h2,⟨c,hc,Finset.mem_singleton.mpr h⟩⟩
  · rintro ⟨h1,h2,c,hc,hcl⟩
    exact ⟨h1,h2,⟨c,hc,(Finset.mem_singleton.mp hcl).symm ▸ ha⟩⟩

/-- At each shared physical port there is exactly one internal edge
coupling to the region after the common edge is removed. -/
theorem bridge_port_unique_internal_neighbor (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ w : Vertex,w∈verts L ∧ w∉verts R ∧
      (∀ z,IsEdge L u z ↔ z=v∨z=w) := by
  have H := bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u v hu
  have he' := H.mp he
  obtain ⟨x,y,hne,hN⟩ := singleton_corner_neighbors a u
    ((edge_singleton_lace_iff a u v).mp he').2.1
  have hh := (hN v).mp he'
  have H' : ∃ w : Vertex,w≠v ∧ ∀ z,IsEdge {a} u z↔z=v∨z=w := by
    rcases hh with rfl|rfl
    · exact ⟨y,hne.symm,hN⟩
    · exact ⟨x,hne,fun z=>by rw [hN z,or_comm]⟩
  obtain ⟨w,hw,hW⟩ := H'
  have hew : IsEdge L u w := (bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u w hu).mpr
    ((hW w).mpr (Or.inr rfl))
  have hwL : w∈verts L := by
    obtain ⟨c,hc,hcl⟩ := hew.2.2
    exact (vert_iff _ _).mpr ⟨c,hcl,(Finset.mem_inter.mp hc).2⟩
  have hwR : w∉verts R := by
    intro h
    have hm : w∈verts L∩verts R := Finset.mem_inter.mpr ⟨hwL,h⟩
    rw [hports,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h=>hew.1 h.symm) hw
  exact ⟨w,hwL,hwR,fun z=>(bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u z hu).trans (hW z)⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortAwayCoreV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A shared vertex cannot be a complete elementary triangle in either
side, because it is incident to a cell of the other side. -/
theorem shared_not_side_triple (L R : Finset Cell) (hdisj : Disjoint L R)
    (u : Vertex) (hu : u∈verts R) :
    ¬cellsOf u⊆L := by
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  exact fun h=>Finset.disjoint_left.mp hdisj (h hcu) hc

/-- If a port shared across two disjoint physical regions neighbored an
interior center of one side, then all three cells of the port would be in
the original union. -/
theorem shared_neighbor_of_triple_is_original_triple (H L R : Finset Cell)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (o u : Vertex) (ho : cellsOf o⊆L) (hu : u∈verts R) (he : IsEdge L o u) :
    cellsOf u⊆H := by
  classical
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  let M := cellsOf o∩cellsOf u
  have hcM : c∉M := fun h=>Finset.disjoint_left.mp hdisj (ho ((Finset.mem_inter.mp h).1)) hc
  have hcard : (insert c M).card=3 := by
    rw [Finset.card_insert_of_notMem hcM]
    change M.card+1=3
    rw [show M.card=2 from he.2.1]
  have hsub : insert c M⊆cellsOf u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hcu
    · exact (Finset.mem_inter.mp hw).2
  have heq : insert c M=cellsOf u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard,cells_card])
  rw [←heq,←hunion]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Finset.mem_union.mpr (Or.inr hc)
  · exact Finset.mem_union.mpr (Or.inl (ho (Finset.mem_inter.mp hz).1))

/-- The actual bridge port is neither a center nor a spoke terminal of
either one-interior body when the two original interior triples are
both strictly on their own sides. -/
theorem shared_port_away_from_left_core {H L R : Finset Cell} {a b : ℤ} {s : Bool}
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (p : SectorPartition (coreCells a b s) L)
    (ho : cellsOf (a,b,s)⊆L) (o' : Vertex) (ho' : cellsOf o'⊆R)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s)∨w=o')
    (u : Vertex) (huL : u∈verts L) (huR : u∈verts R) :
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k := by
  have hnotleft := shared_not_side_triple L R hdisj u huR
  have hnotright := shared_not_side_triple R L hdisj.symm u huL
  have hn1 : u≠(a,b,s) := fun h=>hnotleft (h.symm ▸ ho)
  have hn2 : u≠o' := fun h=>hnotright (h.symm ▸ ho')
  refine ⟨hn1,?_⟩
  intro k hk
  have he : IsEdge L (a,b,s) u := (actual_center_neighbors p _).mpr ⟨k,hk⟩
  exact (huniq u (shared_neighbor_of_triple_is_original_triple H L R hunion hdisj _ u ho huR he)).elim hn1 hn2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeGlobalEquivV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def bridgeInterior (R : Finset Cell) (u v : Vertex) :=
  {z : verts R // z.val≠u ∧ z.val≠v}

noncomputable instance bridgeInterior_fintype (R : Finset Cell) (u v : Vertex) :
    Fintype (bridgeInterior R u v) := by
  classical
  unfold bridgeInterior
  infer_instance

instance bridgeInterior_decEq (R : Finset Cell) (u v : Vertex) :
    DecidableEq (bridgeInterior R u v) := by
  unfold bridgeInterior
  infer_instance

lemma bridge_verts_cover (H L R : Finset Cell) (hunion : L∪R=H) (z : Vertex) :
    z∈verts H ↔ z∈verts L∨z∈verts R := by
  constructor
  · intro hz
    obtain ⟨c,hc,hcz⟩ := (vert_iff H z).mp hz
    rw [←hunion,Finset.mem_union] at hc
    exact hc.imp (fun h=>(vert_iff L z).mpr ⟨c,h,hcz⟩) (fun h=>(vert_iff R z).mpr ⟨c,h,hcz⟩)
  · rintro (hz|hz)
    · obtain ⟨c,hc,hcz⟩ := (vert_iff L z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inl hc),hcz⟩
    · obtain ⟨c,hc,hcz⟩ := (vert_iff R z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inr hc),hcz⟩

lemma bridgeInternal_not_left {L R : Finset Cell} {u v : Vertex}
    (hports : verts L∩verts R={u,v}) (z : bridgeInterior R u v) : z.val.val∉verts L := by
  intro h
  have hh : z.val.val∈verts L∩verts R := Finset.mem_inter.mpr ⟨h,z.val.property⟩
  rw [hports,Finset.mem_insert,Finset.mem_singleton] at hh
  exact hh.elim z.property.1 z.property.2

noncomputable def bridgeGlobalVertex (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) : (verts L ⊕ bridgeInterior R u v) → verts H :=
  fun i=>match i with
  | .inl z=>⟨z.val,(bridge_verts_cover H L R hunion _).mpr (Or.inl z.property)⟩
  | .inr z=>⟨z.val.val,(bridge_verts_cover H L R hunion _).mpr (Or.inr z.val.property)⟩

lemma bridgeGlobalVertex_bijective (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    Function.Bijective (bridgeGlobalVertex H L R hunion u v) := by
  classical
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext hh)
    · exact False.elim (bridgeInternal_not_left hports y (hh ▸ x.property))
    · exact False.elim (bridgeInternal_not_left hports x (hh.symm ▸ y.property))
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext hh))
  · intro z
    by_cases hz : z.val∈verts L
    · exact ⟨.inl ⟨z.val,hz⟩,Subtype.ext rfl⟩
    · have hR := ((bridge_verts_cover H L R hunion _).mp z.property).resolve_left hz
      have hn (w : Vertex) (hw : w∈({u,v}:Finset Vertex)) : z.val≠w := by
        intro h
        have hmem : w∈verts L := (Finset.mem_inter.mp (hports.symm ▸ hw)).1
        exact hz (h.symm ▸ hmem)
      exact ⟨.inr ⟨⟨z.val,hR⟩,hn u (by simp),hn v (by simp)⟩,Subtype.ext rfl⟩

noncomputable def bridgeGlobalEquiv (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    (verts L ⊕ bridgeInterior R u v) ≃ verts H :=
  Equiv.ofBijective _ (bridgeGlobalVertex_bijective H L R hunion u v hports)

lemma edge_vertices_mem {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u∈verts H ∧ v∈verts H := by
  obtain ⟨_,_,c,hc,hh⟩ := h
  exact ⟨(vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).1⟩,
    (vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).2⟩⟩

/-- Edges wholly on the left side are exactly its original physical
edges; an edge from the other side would have both port endpoints. -/
theorem bridge_left_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) (he : IsEdge L u v)
    (a b : Vertex) (ha : a∈verts L) (hb : b∈verts L) :
    IsEdge H a b ↔ IsEdge L a b := by
  classical
  rw [bridge_original_edge_cover H L R hunion a b]
  constructor
  · rintro (h|h)
    · exact h
    · obtain ⟨ha',hb'⟩ := edge_vertices_mem h
      have hA := Finset.mem_inter.mpr ⟨ha,ha'⟩
      have hB := Finset.mem_inter.mpr ⟨hb,hb'⟩
      rw [hports,Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · exact False.elim (h.1 rfl)
      · exact he
      · exact physical_edge_symm he
      · exact False.elim (h.1 rfl)
  · exact Or.inl

theorem bridge_right_internal_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a b : bridgeInterior R u v) :
    IsEdge H a.val.val b.val.val ↔ IsEdge R a.val.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports a (edge_vertices_mem h).1)
    · exact h
  · exact Or.inr

theorem bridge_cross_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a : verts L) (b : bridgeInterior R u v) :
    IsEdge H a.val b.val.val ↔ IsEdge R a.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports b (edge_vertices_mem h).2)
    · exact h
  · exact Or.inr

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def bridgePortVertex (u v : Vertex) : Fin 2 → Vertex := ![u,v]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeActualNeighborsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Actual distinct-colour internal neighbor certificate at the two
shared ports of the original bridge component. -/
theorem bridge_two_port_neighbor_data (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (huR : u∈verts R) (hvR : v∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ e : Fin 2 → bridgeInterior L u v,
      (∀ j z,IsEdge L z.val.val (bridgePortVertex u v j) ↔ z=e j) ∧
      (e 0).val.val.2.2≠(e 1).val.val.2.2 := by
  classical
  obtain ⟨x,hxL,hxR,hx⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    u v huR he hports
  obtain ⟨y,hyL,hyR,hy⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    v u hvR (physical_edge_symm he) (by rw [hports];ext z;simp [or_comm])
  have ex : IsEdge L u x := (hx x).mpr (Or.inr rfl)
  have ey : IsEdge L v y := (hy y).mpr (Or.inr rfl)
  let x' : bridgeInterior L u v := ⟨⟨x,hxL⟩,
    fun h=>ex.1 h.symm,fun h=>hxR (by change x=v at h;rw [h];exact hvR)⟩
  let y' : bridgeInterior L u v := ⟨⟨y,hyL⟩,
    fun h=>hyR (by change y=u at h;rw [h];exact huR),fun h=>ey.1 h.symm⟩
  let e : Fin 2 → bridgeInterior L u v := ![x',y']
  have h0 (z : bridgeInterior L u v) : IsEdge L z.val.val u ↔ z=x' := by
    constructor
    · intro h
      rcases (hx z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.2 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ex
  have h1 (z : bridgeInterior L u v) : IsEdge L z.val.val v ↔ z=y' := by
    constructor
    · intro h
      rcases (hy z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.1 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ey
  refine ⟨e,?_,?_⟩
  · intro j z
    fin_cases j
    · exact h0 z
    · exact h1 z
  · change x.2.2≠y.2.2
    have hu := physical_edge_opposite ex
    have hv := physical_edge_opposite ey
    have huv := physical_edge_opposite he
    cases Hx : x.2.2 <;> cases Hy : y.2.2 <;> cases Hu : u.2.2 <;> cases Hv : v.2.2 <;> simp_all

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedFigureEightGraftV3 a3fb6ea2c43cc98eefafb445d5d4a26892427972 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual two opposite triple vertices give a genuine outside
dual leaf unless the benzenoid is its five-cell figure-eight core. -/
theorem shared_figure_eight_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k)
    (hproper : ∃ c∈H,c∉Finset.univ.image (sharedCore a b k)) :
    ∃ c : ↑(H : Set Cell),c.val∉Finset.univ.image (sharedCore a b k) ∧
      (cellGraph.induce (H : Set Cell)).degree c=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let C := Finset.univ.image (sharedCore a b k)
  have hcsub : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
  let r : Fin 5 → ↑(H : Set Cell) := fun i=>⟨sharedCore a b k i,hcsub (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  have hr : Function.Injective r := fun i j h=>
    sharedCore_injective a b k (congrArg Subtype.val h)
  have hcore (i j : Fin 5) : G.Adj (r i) (r j) ↔ figureEightAdj i j := sharedCore_adj a b k i j
  have hcy (u : ↑(H : Set Cell)) (p : G.Walk u u) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (∃ i : Fin 5,x=r i) ∧ (∃ j : Fin 5,y=r j) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    have Hsub : cellsOf w⊆C := by
      change cellsOf w⊆Finset.univ.image (sharedCore a b k)
      rw [sharedCore_image]
      rcases huniq w hw with h|h
      · rw [h]; exact Finset.subset_union_left
      · rw [h]; exact Finset.subset_union_right
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Hsub hx)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Hsub hy)
    exact ⟨⟨i,Subtype.ext hi.symm⟩,⟨j,Subtype.ext hj.symm⟩⟩
  have tree := figure_eight_delete_two_tree G hB.2.1 r hr hcore hcy
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have h12 : G.Adj (r 1) (r 2) := (hcore 1 2).mpr (by simp [figureEightAdj])
  have h34 : G1.Adj (r 3) (r 4) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 3 4).mpr (by simp [figureEightAdj]),?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H : Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr h12)
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr h34)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  have him (v : ↑(H : Set Cell)) : v∈Finset.univ.image r ↔ v.val∈C := by
    simp [C,r,Subtype.ext_iff]
  obtain ⟨w,hw,hout⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  obtain ⟨c,hc,hdeg⟩ := figure_eight_outside_leaf G hB.2.1 hgcard r hr hcore
    ⟨w',fun h=>hout ((him w').mp h)⟩
  exact ⟨c,fun h=>hc ((him c).mpr h),hdeg⟩

/-- Every original physical two-opposite-core set is a five-cell
figure-eight followed by genuine single-edge leaf grafts. -/
theorem shared_figure_eight_graft_order (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    GraftedCells (Finset.univ.image (sharedCore a b k)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    let C := Finset.univ.image (sharedCore a b k)
    have hC : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
    by_cases h : H=C
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H,w∉C := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn hC)
      obtain ⟨u,hn,hdeg⟩ := shared_figure_eight_physical_leaf H hB a b k hu hv huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have hCs : C⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e=>hn (e ▸ hw),hC hw⟩
      have hsubL : cellsOf (sharedLeft a b k)⊆C := by
        change cellsOf (sharedLeft a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_left
      have hsubR : cellsOf (sharedRight a b k)⊆C := by
        change cellsOf (sharedRight a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_right
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) :
          w=sharedLeft a b k∨w=sharedRight a b k :=
        huniq w (fun x hx=>Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (hsubL.trans hCs) (hsubR.trans hCs) huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv',hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e=>hv'.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell,d∈S∧cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv'⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H : Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H : Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidClusterPeelV1 8ee975b4e94a23111b80a03e9d378c3eb55ea811 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def Peelable (A : Finset Cell) (r : Cell) : Prop :=
  ∀ E : Finset Cell,Disjoint A E →
    (∀ c∈A,c≠r→∀ e∈E,¬cellGraph.Adj c e) →
    IsBenzenoid (A∪E) → IsBenzenoid (insert r E)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_cluster (K A E : Finset Cell)
    (hg : GraftedCells K A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c∉K → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (K∪E) := by
  classical
  induction hg with
  | base => exact hB
  | add S c hg hc hneighbor ih =>
    have hcr : c∉K := fun h=>hc (grafted_core_subset hg h)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c∉K → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid_peelable (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : Peelable B s) (gC : Peelable C t)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := gB (A∪C) bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := gC (insert s A) cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem cluster_sectors_benzenoid (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell)
    (p : ClusterPartition base core H) (hB : IsBenzenoid H)
    (hpeel : ∀ i,Peelable (p.part i) (core i))
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    p.root_mem i
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid_peelable _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (hpeel 1) (hpeel 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid_peelable (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (hpeel 2) (hpeel 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid_peelable (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (hpeel 0) (hpeel 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidPeelTriangleClusterV2 e301bb674c1175a188a736fbce57c37c9949f915 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- A physical branch with a whole triangular cluster attached through
one distinguished root is peelable in the same sense as a singleton
graft branch. This is a genuine erasure of the other two triangle tips. -/
theorem peelable_triangle_cluster (r x y : Cell) (A : Finset Cell)
    (hrx : cellGraph.Adj r x) (hry : cellGraph.Adj r y) (hxy : cellGraph.Adj x y)
    (hg : GraftedCells {r,x,y} A) : Peelable A r := by
  classical
  intro E hdisj hcross hB
  have hsub : ({r,x,y}:Finset Cell)⊆A := grafted_core_subset hg
  have hr : r∈A := hsub (by simp)
  have hx : x∈A := hsub (by simp)
  have hy : y∈A := hsub (by simp)
  have hxE : x∉E := fun h=>Finset.disjoint_left.mp hdisj hx h
  have hyE : y∉E := fun h=>Finset.disjoint_left.mp hdisj hy h
  have H := peel_graft_cluster {r,x,y} A E hg hdisj
    (fun c hc hn e he=>hcross c hc (fun h=>hn (by simp [h])) e he) hB
  let T := insert y (insert x (insert r E))
  have hT : IsBenzenoid T := by
    have H' : ({r,x,y}:Finset Cell)∪E=T := by ext w; simp [T,or_assoc,or_comm,or_left_comm]
    rwa [H'] at H
  let u : ↑(T : Set Cell) := ⟨y,by simp [T]⟩
  let v : ↑(T : Set Cell) := ⟨r,by simp [T]⟩
  let w : ↑(T : Set Cell) := ⟨x,by simp [T]⟩
  have honly : ∀ j,(cellGraph.induce (T : Set Cell)).Adj u j → j=v∨j=w := by
    intro j h
    have had : cellGraph.Adj y j.val := h
    have hm : j.val=y∨j.val=x∨j.val=r∨j.val∈E := by simpa [T] using j.property
    rcases hm with he|he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Or.inr (Subtype.ext he)
    · exact Or.inl (Subtype.ext he)
    · exact False.elim (hcross y hy hry.ne.symm j.val he had)
  have cut := benzenoid_erase_triangle_tip T hT u v w hry.symm hrx hxy honly
  let U := insert x (insert r E)
  have heq : T.erase u.val=U := by
    ext z
    change z∈(insert y (insert x (insert r E))).erase y ↔ z∈insert x (insert r E)
    by_cases h : z=y
    · subst z; simp [hxy.ne.symm,hry.ne.symm,hyE]
    · simp [h]
  rw [heq] at cut
  let u' : ↑(U : Set Cell) := ⟨x,by simp [U]⟩
  let v' : ↑(U : Set Cell) := ⟨r,by simp [U]⟩
  have hdeg : (cellGraph.induce (U : Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrx.symm,?_⟩
    intro j h
    have had : cellGraph.Adj x j.val := h
    have hm : j.val=x∨j.val=r∨j.val∈E := by simpa [U] using j.property
    rcases hm with he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Subtype.ext he
    · exact False.elim (hcross x hx hrx.ne.symm j.val he had)
  have last := benzenoid_erase_dual_leaf U cut u' hdeg
  have heq' : U.erase u'.val=insert r E := by
    ext z
    change z∈(insert x (insert r E)).erase x ↔ z∈insert r E
    by_cases h : z=x
    · subst z; simp [hrx.ne.symm,hxE]
    · simp [h]
  rwa [heq'] at last

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedClusterLayoutV4 8120f308492e746ad99c3aa0ab0675db13069f7f -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph BigOperators

/-- The actual left three-sector layout: the central sector is an
original one-interior body, the other two are original catacondensed
bodies, all with genuine original inter-sector incidence. -/
structure SharedClusterLayout (H : Finset Cell) (a b : ℤ) (k : Fin 3) where
  p : SharedCase.SectorPartition (coreCells (leftA a b k) (leftB a b k) true) H
  rightInside : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k)
  hBpart : ∀ i,IsBenzenoid (p.part i)
  hRightUnique : ∀ w : Vertex,cellsOf w⊆p.part (sharedIndex k)→w=sharedRight a b k
  hOuterCata : ∀ i,i≠sharedIndex k→∀ w∈verts (p.part i),(cellsOf w∩p.part i).card≤2

theorem actual_shared_cluster_layout (H : Finset Cell) (a b : ℤ) (k : Fin 3)
    (hB : IsBenzenoid H)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    Nonempty (SharedClusterLayout H a b k) := by
  classical
  let core := coreCells (leftA a b k) (leftB a b k) true
  let base := sharedBase a b k
  have g := shared_figure_eight_graft_order H hB a b k hu hv huniq
  obtain ⟨p⟩ := cluster_partition_of_graft base core (Finset.univ.image (sharedCore a b k)) H
    (sharedBase_root a b k) (sharedBase_cover a b k)
    (sharedBase_disj a b k) (sharedBase_cross a b k) g
  have hpeel (i : Fin 3) : Peelable (p.part i) (core i) := by
    by_cases hi : i=sharedIndex k
    · subst i
      have hg := p.graft (sharedIndex k)
      change GraftedCells (sharedBase a b k (sharedIndex k)) (p.part (sharedIndex k)) at hg
      rw [show sharedBase a b k (sharedIndex k)=cellsOf (sharedRight a b k) by simp [sharedBase],sharedCore_right] at hg
      have h := peelable_triangle_cluster (sharedCore a b k 0) (sharedCore a b k 3) (sharedCore a b k 4)
        (p.part (sharedIndex k)) ((sharedCore_adj a b k 0 3).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 0 4).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 3 4).mpr (by simp [figureEightAdj])) hg
      change Peelable (p.part (sharedIndex k)) (coreCells (leftA a b k) (leftB a b k) true (sharedIndex k))
      rw [sharedIndex_root]
      have he : sharedCore a b k 0=(a,b) := by fin_cases k <;> rfl
      rw [he] at h
      exact h
    · have hg := p.graft i
      change GraftedCells (sharedBase a b k i) (p.part i) at hg
      simp only [sharedBase,if_neg hi] at hg
      intro E hdisj hcross hB'
      exact peel_graft_branch (core i) (p.part i) E hg hdisj hcross hB'
  have hBpart := cluster_sectors_benzenoid base core H p hB hpeel (coreCells_adj _ _ _)
  let p' : SharedCase.SectorPartition core H :=
    ⟨p.part,p.root_mem,p.cover,p.disj,p.cross⟩
  have hright : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k) := by
    have h := core_subset_of_grafted (p.graft (sharedIndex k))
    simpa [base,sharedBase] using h
  have left_not_inside (i : Fin 3) : ¬cellsOf (sharedLeft a b k)⊆p.part i := by
    intro h
    obtain ⟨j,hji⟩ := exists_ne i
    have hj : core j∈cellsOf (sharedLeft a b k) := by
      rw [sharedLeft_coords,←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact Finset.disjoint_left.mp (p.disj i j hji.symm) (h hj) (p.root_mem j)
  have right_not_outer (i : Fin 3) (hi : i≠sharedIndex k) :
      ¬cellsOf (sharedRight a b k)⊆p.part i := by
    intro h
    obtain ⟨z,hz⟩ : (cellsOf (sharedRight a b k)).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact Finset.disjoint_left.mp (p.disj i (sharedIndex k) hi) (h hz) (hright hz)
  refine ⟨⟨p',hright,hBpart,?_,?_⟩⟩
  · intro w hw
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨sharedIndex k,hw hz⟩)
    rcases hh with h|h
    · exact False.elim (left_not_inside (sharedIndex k) (h ▸ hw))
    · exact h
  · intro i hi w hw
    change (cellsOf w∩p.part i).card≤2
    by_contra hn
    have hcard : (cellsOf w∩p.part i).card=3 := by
      have hc := Finset.card_le_card (Finset.inter_subset_left :
        cellsOf w∩p.part i⊆cellsOf w)
      rw [cells_card] at hc
      omega
    have he : cellsOf w∩p.part i=cellsOf w := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [hcard,cells_card]
    have hsub : cellsOf w⊆p.part i := Finset.inter_eq_left.mp he
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨i,hsub hz⟩)
    rcases hh with h|h
    · exact left_not_inside i (h ▸ hsub)
    · exact right_not_outer i hi (h ▸ hsub)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedLayoutLocalInvariantV2 53b00368577b72e6539f0535fa96801076357564 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open scoped SimpleGraph BigOperators

theorem sector_all_cycle_parity {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {u : Vertex} (q : (primalGraph (p.part i)).Walk u u) (hq : q.IsCycle) :
    q.length%4=2 := primal_cycle_mod (p.part i) hB hcata q hq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
/- Adapted only the actual individual catacondensed sector hypothesis: BenzenoidOneInteriorPhysicalDetBoundsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma sector_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph (p.part i)
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := sector_all_cycle_parity p i hB hcata (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

theorem sector_weighted_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))).det‖ ≤
    ‖(WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)).det‖ := by
  exact WeightedDet.weighted_determinant_bound _ _ _ ha
    (fun x y _ => phaseZ_norm θ (f x) (f y))
    (fun σ hσ=>sector_cycleType_any_embedding p i hB hcata f σ hσ)

theorem sector_artificial_cycleType_any_embedding {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (σ : Perm ι) (hσ : σ u=v)
    (hedge : ∀ x,σ x≠x → x≠u → IsEdge (p.part i) (f (σ x)) (f x)) :
    ∃ L rest,σ.cycleType=L ::ₘ rest ∧ L%4=1 ∧ ∀ n∈rest,n%4=2 := by
  let G := primalGraph (p.part i)
  exact FluxPermCycle.one_artificial_cycleType G
    (fun _ q hq=>sector_all_cycle_parity p i hB hcata q hq) f (a,b,s) ho u v huv
    ((primal_adj _ _ _).mpr hu) ((primal_adj _ _ _).mpr hv).symm σ hσ
    (fun x hx hxu=>(primal_adj _ _ _).mpr (hedge x hx hxu))

theorem sector_directed_norm_bound {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) (θ : Vertex → Vertex → ℝ) :
    let M := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun x y=>phaseZ θ (f x) (f y))
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    ‖(WeightedDet.addArc M u v).det-M.det‖≤‖(WeightedDet.addArc N u v).det-N.det‖ := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v,WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_norm_bound _ _ _ _ _ huv ha
      (fun x y _=>phaseZ_norm θ (f x) (f y))
      (sector_artificial_cycleType_any_embedding p i hB hcata f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]

theorem sector_directed_zero_nonneg {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (ho : ∀ x,f x≠(a,b,s)) (u v : ι) (huv : u≠v)
    (hu : IsEdge (p.part i) (a,b,s) (f u)) (hv : IsEdge (p.part i) (a,b,s) (f v))
    (hno : ¬ IsEdge (p.part i) (f v) (f u))
    (amp : ι → ι → ℝ) (ha : ∀ x y,0≤amp x y) :
    let N := WeightedDet.weightedPhaseMatrix (fun x y=>IsEdge (p.part i) (f x) (f y)) amp
      (fun _ _=>1)
    0≤(WeightedDet.addArc N u v).det-N.det := by
  classical
  dsimp only
  rw [WeightedDet.det_arc_difference _ u v]
  · exact WeightedDet.weighted_interface_zero_nonneg _ _ _ _ huv ha
      (sector_artificial_cycleType_any_embedding p i hB hcata f ho u v huv hu hv)
  · simp [WeightedDet.weightedPhaseMatrix,huv.symm,hno]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted only the actual individual catacondensed sector hypothesis: BenzenoidOneInteriorPhysicalInvariantV4 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def oneTerminalEmbedding {ι : Type*} (k : Fin 2) : (ι ⊕ Fin 1) ↪ (ι ⊕ Fin 2) where
  toFun := fun u=>match u with | .inl v=>.inl v | .inr _=>.inr k
  inj' := by
    intro u v h
    rcases u with u|u <;> rcases v with v|v
    · have he : u=v := Sum.inl.inj (show (Sum.inl u : ι ⊕ Fin 2)=Sum.inl v from h)
      subst v; rfl
    · contradiction
    · contradiction
    · have he : u=v := Subsingleton.elim _ _
      subst v; rfl

lemma fromBlocks_one_terminal_submatrix {ι : Type*}
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (k : Fin 2) :
    Matrix.fromBlocks D (B.submatrix id (fun _ : Fin 1=>k))
      (C.submatrix (fun _ : Fin 1=>k) id) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
    (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
      (oneTerminalEmbedding k) (oneTerminalEmbedding k) := by
  ext u v
  rcases u with u|u <;> rcases v with v|v <;> rfl

lemma weightedPhase_submatrix {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) :
    (WeightedDet.weightedPhaseMatrix R amp z).submatrix e e =
    WeightedDet.weightedPhaseMatrix (fun u v=>R (e u) (e v)) (fun u v=>amp (e u) (e v))
      (fun u v=>z (e u) (e v)) := by
  classical
  ext u v
  simp [WeightedDet.weightedPhaseMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

theorem sector_invariants_compare {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) (ht : 0≤t) :
    (dataOf (sectorD p i θ t).det.re (sectorS p i θ t)).InvariantsLE
    (dataOf (sectorD p i (fun _ _=>0) t).det.re (sectorS p i (fun _ _=>0) t)) := by
  classical
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ₀ : ∀ u v,θ₀ v u = -θ₀ u v := by simp [θ₀]
  let D := sectorD p i θ t
  let D' := sectorD p i θ₀ t
  let B := sectorB p i θ t
  let B' := sectorB p i θ₀ t
  let C := sectorC p i θ t
  let C' := sectorC p i θ₀ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hdpos' : 0<D'.det := sectorD_pos p i θ₀ hθ₀ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have hD' : IsUnit D' := (Matrix.isUnit_iff_isUnit_det D').mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos'))
  have hS : (-C*D⁻¹*B).PosSemidef := by
    change (-sectorC p i θ t*(sectorD p i θ t)⁻¹*sectorB p i θ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ hθ t).1
  have hS' : (-C'*D'⁻¹*B').PosSemidef := by
    change (-sectorC p i θ₀ t*(sectorD p i θ₀ t)⁻¹*sectorB p i θ₀ t).PosSemidef
    rw [←sectorS_eq]
    exact (sectorS_psd_valid p i θ₀ hθ₀ t).1
  change (dataOf D.det.re (sectorS p i θ t)).InvariantsLE
    (dataOf D'.det.re (sectorS p i θ₀ t))
  rw [sectorS_eq,sectorS_eq]
  apply invariant_comparison_from_norms D D' B B' C C' hD hD' hdpos.le hdpos'.le hS hS'
  · change ‖(sectorD p i θ t).det‖≤‖(sectorD p i θ₀ t).det‖
    unfold sectorD
    rw [physicalShift_weighted,physicalShift_weighted]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound p i hB hcata
      ⟨Subtype.val,Subtype.val_injective⟩ _ (fun u v=>by split <;> positivity) θ
  · intro k
    change ‖(Matrix.fromBlocks (sectorD p i θ t)
      ((sectorB p i θ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t)
      ((sectorB p i θ₀ t).submatrix id (fun _ : Fin 1=>k))
      ((sectorC p i θ₀ t).submatrix (fun _ : Fin 1=>k) id) 0).det‖
    rw [fromBlocks_one_terminal_submatrix,fromBlocks_one_terminal_submatrix,
      local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀,
      weightedPhase_submatrix,weightedPhase_submatrix]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound p i hB hcata
      ((oneTerminalEmbedding k).trans (localPhysicalEmbedding p i)) _
      (fun u v=>localAmp_nonneg t ht _ _) θ
  · change ‖(Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖≤
      ‖(Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    exact sector_weighted_norm_bound p i hB hcata (localPhysicalEmbedding p i) _
      (localAmp_nonneg t ht) θ
  · change ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
      (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det‖ ≤
      ‖(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t)
      (sectorC p i θ₀ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ₀ t) (sectorB p i θ₀ t) (sectorC p i θ₀ t) 0).det‖
    rw [local_sector_matrix_eq _ _ _ hθ,local_sector_matrix_eq _ _ _ hθ₀]
    simp only [θ₀,phaseZ_zero]
    have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
      (Finset.mem_erase.mp (localSectorVertex p i u).property).1
    have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
        (localPhysicalEmbedding p i (.inr j)) :=
      (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
    have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
      intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
    exact sector_directed_norm_bound p i hB hcata (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht) θ

theorem sector_zero_sign {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcata : ∀ v∈verts (p.part i),(cellsOf v∩p.part i).card≤2) (t : ℝ) (ht : 0≤t) :
    sectorS p i (fun _ _=>0) t 0 1 ≤ 0 := by
  classical
  let θ : Vertex → Vertex → ℝ := fun _ _=>0
  have hθ : ∀ u v,θ v u = -θ u v := by simp [θ]
  let D := sectorD p i θ t
  let B := sectorB p i θ t
  let C := sectorC p i θ t
  have hdpos : 0<D.det := sectorD_pos p i θ hθ t
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hdpos))
  have ho (u : sectorInterior p i ⊕ Fin 2) : localPhysicalEmbedding p i u≠(a,b,s) :=
    (Finset.mem_erase.mp (localSectorVertex p i u).property).1
  have hu (j : Fin 2) : IsEdge (p.part i) (a,b,s)
      (localPhysicalEmbedding p i (.inr j)) :=
    (actual_sector_center_neigh p i _).mpr ⟨sectorEnds i j,sectorEnds_ne i j,rfl⟩
  have hno : ¬IsEdge (p.part i) (localPhysicalEmbedding p i (.inr 1)) (localPhysicalEmbedding p i (.inr 0)) := by
    intro h; exact physical_edge_opposite h (by rw [localPhysicalEmbedding_inr,localPhysicalEmbedding_inr,terminal_color,terminal_color])
  have hh : 0≤(WeightedDet.addArc (Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ))
      (Sum.inr 0) (Sum.inr 1)).det-(Matrix.fromBlocks D B C (0 : Matrix (Fin 2) (Fin 2) ℂ)).det := by
    change 0≤(WeightedDet.addArc (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t)
        (sectorC p i θ t) 0) (Sum.inr 0) (Sum.inr 1)).det-
      (Matrix.fromBlocks (sectorD p i θ t) (sectorB p i θ t) (sectorC p i θ t) 0).det
    rw [local_sector_matrix_eq _ _ _ hθ]
    simp only [θ,phaseZ_zero]
    exact sector_directed_zero_nonneg p i hB hcata (localPhysicalEmbedding p i) ho
      (.inr 0) (.inr 1) (by simp) (hu 0) (hu 1) hno _ (localAmp_nonneg t ht)
  rw [interface_det_signed _ _ _ hD] at hh
  have hs : sectorS p i θ t= -C*D⁻¹*B := sectorS_eq p i θ t
  rw [←hs,real_of_complex_nonneg D.det hdpos.le] at hh
  have hd : 0<D.det.re := (RCLike.pos_iff.mp hdpos).1
  let z := sectorS p i θ t 0 1
  have hr := (RCLike.nonneg_iff.mp hh).1
  have hi := (RCLike.nonneg_iff.mp hh).2
  change 0≤(-((D.det.re:ℂ)*z)).re at hr
  change (-((D.det.re:ℂ)*z)).im=0 at hi
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [Complex.neg_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,neg_eq_zero] at hi
  have hz1 : z.re≤0 := by
    by_contra hn
    have hh := mul_pos hd (lt_of_not_ge hn)
    linarith only [hr,hh]
  have hz2 : z.im=0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt hd)
  apply neg_nonneg.mp
  apply RCLike.nonneg_iff.mpr
  change 0 ≤ -z.re ∧ -z.im=0
  exact ⟨neg_nonneg.mpr hz1,by simp [hz2]⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidSharedEnergyChainV5 add8afefadbbaab0bed2b67c91becfe3dfa013ea -/
section

/- Actual component BenzenoidSharedSectorSpokeDetV3 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

lemma centerSpokePhase_zero (c u v : Vertex) :
    centerSpokePhase c u v 0 (fun _ _=>0)=fun _ _=>0 := by
  funext x y
  simp [centerSpokePhase,portPhase]

/-- Determinant of the complete original sector including its physical
degree-two center, with exactly those center spokes weighted and a
diagonal port increment. This supplies all outside-load comparisons. -/
theorem loaded_sector_spoke_det {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d)
      (Subtype.val : verts (p.part i)→Vertex) t).det =
      (sectorD p i θ t).det*(1+sectorS p i θ t+spokeCorrection α β d φ).det := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  let w := centerSpokeWeight c u v α β t
  let r := portLoadR u v 0 d
  let ψ := centerSpokePhase c u v φ θ
  let e := sectorBodyEquiv p i
  have he : (loadedShift (p.part i) ψ w r (Subtype.val : verts (p.part i)→Vertex) t).submatrix e e =
      loadedShift (p.part i) ψ w r (fun z=>(e z).val) t := by
    ext x y
    simp [loadedShift_as_weighted,Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,e.injective.eq_iff]
  letI : Invertible (sectorD p i θ t) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (sectorD_pos p i θ hθ t)))
  change (loadedShift (p.part i) ψ w r Subtype.val t).det=_
  rw [←Matrix.det_submatrix_equiv_self e,he]
  change (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (centerSpokeWeight c u v α β t) (portLoadR u v 0 d) (fun z=>(sectorBodyEquiv p i z).val) t).det=_
  rw [loaded_sector_spoke_matrix p i θ hθ t α β d φ ht hd,
    two_spoke_body_det,sectorS_eq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedLoadedBodyCompareV4 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex Astra2.BenzenoidOneInterior
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- An arbitrary PSD outside load at the two original same-colour
ports of a one-interior body is dominated by the aligned load and
zero phases. It is represented through the original degree-two
center, not by inserting any new graph edge or vertex. -/
theorem one_interior_shared_loaded_compare {H : Finset Cell}
    {a b ra rb : ℤ} {s rs : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hB : IsBenzenoid (p.part i))
    (hcore : cellsOf (ra,rb,rs)⊆p.part i)
    (huniq : ∀ w : Vertex,cellsOf w⊆p.part i→w=(ra,rb,rs))
    (hawayC : (a,b,s)≠(ra,rb,rs) ∧ ∀ k,(a,b,s)≠terminal ra rb rs k)
    (hawayT : ∀ j,terminal a b s (sectorEnds i j)≠(ra,rb,rs) ∧
      ∀ k,terminal a b s (sectorEnds i j)≠terminal ra rb rs k)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    ((sectorD p i θ t).det*(1+sectorS p i θ t+T).det).re≤
    ((sectorD p i (fun _ _=>0) t).det*(1+sectorS p i (fun _ _=>0) t+alignedSamePort T).det).re := by
  classical
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  obtain ⟨α,β,d,φ,hα,hβ,hd,h00,h11,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun _=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) (psd_two_offdiag_bound T hT)
  have hrep : spokeCorrection α β d φ=T := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [spokeCorrection,h00,h11,h01,h10]
  have hrep' : spokeCorrection α β d 0=alignedSamePort T := by
    have hab : ‖T 0 1‖=α*β := by
      rw [h01,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα hβ)]
      simp [phase,Complex.norm_exp,Complex.mul_re]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [spokeCorrection,alignedSamePort,phase_zero,h00,h11,hab,Complex.star_def,Complex.conj_ofReal]
  let w := centerSpokeWeight c u v α β t
  let r := portLoadR u v 0 d
  let ψ := centerSpokePhase c u v φ θ
  have hw := centerSpokeWeight_symm c u v α β t
  have hwn := centerSpokeWeight_nonneg c u v α β t hα hβ ht
  have hr := portLoadR_ge_one u v 0 d le_rfl hd
  have hψ := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have hθ0 : ∀ x y : Vertex,(0:ℝ)= -0 := by simp
  have hc : unloadedAt w r (ra,rb,rs) := centerSpoke_unloaded c u v α β t d _
    hawayC.1.symm (hawayT 0).1.symm (hawayT 1).1.symm
  have htm (k : Fin 3) : unloadedAt w r (terminal ra rb rs k) :=
    centerSpoke_unloaded c u v α β t d _ (hawayC.2 k).symm
      ((hawayT 0).2 k).symm ((hawayT 1).2 k).symm
  obtain ⟨q⟩ := actual_one_interior_partition (p.part i) hB ra rb rs hcore huniq
  have H := actual_loaded_one_interior_det_compare hB huniq q ψ hψ w hw hwn r hr hc htm t ht.le
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ x y,f y x= -f x y) :
      0<(loadedShift (p.part i) f w r (Subtype.val : verts (p.part i)→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) f w Subtype.val) _
      (fun z=>by dsimp;linarith [hr z.val]) (fun z : verts (p.part i)=>z.val.2.2) rs
      (loadedAdj_hermitian (p.part i) f hf w hw Subtype.val)
      (loadedAdj_same_color (p.part i) f w Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp)).le] at H
  have h1 := loaded_sector_spoke_det p i θ hθ t α β d φ ht hd
  have h2 := loaded_sector_spoke_det p i (fun _ _=>0) (by simp) t α β d 0 ht hd
  dsimp only at h1 h2
  rw [hrep] at h1
  rw [hrep',centerSpokePhase_zero] at h2
  change _ ≤ (loadedShift (p.part i) (fun _ _=>0) w r Subtype.val t).det.re at H
  dsimp [ψ,w,r,c,u,v] at H
  rw [h1,h2] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Actual component BenzenoidSharedStarSignV4 -/
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

lemma sameColorStar_load_psd (x φ : ℝ) (hx : 0≤x) :
    (sameColorStar x φ-1).PosSemidef := by
  let F : Matrix (Fin 1) (Fin 2) ℂ := fun _ j=>if j=0 then 1 else phase φ
  have H := (Matrix.PosSemidef.diagonal (fun _ : Fin 1=>show 0≤(x:ℂ) by exact_mod_cast hx)).conjTranspose_mul_mul_same F
  have hunit : star (phase φ)*phase φ=1 := by
    rw [phase_star,phase,phase,←Complex.exp_add]
    simp
  have he : sameColorStar x φ-1=Fᴴ*(Matrix.diagonal (fun _ : Fin 1=>(x:ℂ)))*F := by
    ext i j
    simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Matrix.sub_apply,Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [F,sameColorStar,phase_star] <;> try ring
    have hu : phase (-φ)*phase φ=1 := by rw [←phase_star,hunit]
    rw [show phase (-φ)*(x:ℂ)*phase φ=(x:ℂ)*(phase (-φ)*phase φ) by ring,hu,mul_one]
  rw [he]
  exact H

lemma sameColorStar_load_align (x φ : ℝ) (hx : 0≤x) :
    alignedSamePort (sameColorStar x φ-1)=sameColorStar x 0-1 := by
  have H : ‖(x:ℂ)*phase φ‖=x := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hunit : ‖phase φ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alignedSamePort,sameColorStar,Matrix.sub_apply,Matrix.one_apply,H,phase_zero,
      abs_of_nonneg hx,hunit]

/-- At zero phase in the original one-interior body, comparison with
every physical degree-two center phase forces the residual two-terminal
off-diagonal to be a negative real number. -/
theorem shared_body_zero_sign_of_comparison (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (x : ℝ) (hx : 0<x)
    (hmax : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      (D*(1+S+T).det).re≤(D*(1+S+alignedSamePort T).det).re) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hp (φ : ℝ) : 0≤D*(sameColorStar x φ+S).det := by
    have H := (Matrix.PosSemidef.one.add hS).add (sameColorStar_load_psd x φ hx.le)
    have he : 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S := by abel
    rw [he] at H
    exact mul_nonneg hD.le H.det_nonneg
  apply sameColorStar_phase_max_forces_sign D hD S (fun _=>hS.diag_nonneg)
    (hS.isHermitian.apply 0 1) x hx hp
  intro φ
  have H := hmax (sameColorStar x φ-1) (sameColorStar_load_psd x φ hx.le)
  rw [sameColorStar_load_align x φ hx.le] at H
  rw [show 1+S+(sameColorStar x φ-1)=sameColorStar x φ+S by abel,
      show 1+S+(sameColorStar x 0-1)=sameColorStar x 0+S by abel] at H
  rw [complex_norm_eq_re_of_nonneg _ (hp φ),complex_norm_eq_re_of_nonneg _ (hp 0)]
  exact H

end Astra2.BenzenoidSeparated

/- Actual component BenzenoidSharedFullCompareV5 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

/-- Entire actual physical determinant for the exactly-two opposite
corners sharing one cell. The shared-sector body is controlled by its
weighted one-interior theorem, rather than assuming it catacondensed. -/
theorem shared_two_det_compare (H : Finset Cell) (a b : ℤ) (k : Fin 3)
    (L : SharedClusterLayout H a b k)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (t : ℝ) (ht : 0<t) :
    ‖(physicalShift H θ (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(physicalShift H (fun _ _=>0) (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let p := L.p
  let A := leftA a b k
  let B := leftB a b k
  let i := sharedIndex k
  let ψ := zeroSpokePhase θ (A,B,true)
  let θ₀ : Vertex → Vertex → ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (A,B,true) hθ
  have hψg : ∀ v,ψ (A,B,true) v=0 := fun v=>zeroSpokePhase_spoke θ (A,B,true) v hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (A,B,true) v=0 := by simp [θ₀]
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      0<(physicalShift H f (Subtype.val : verts H→Vertex) t).det :=
    bipartite_det_positive (physicalAdj H f Subtype.val) (fun u : verts H=>u.val.2.2) true
      (physicalAdj_hermitian H f hf Subtype.val) (physicalAdj_same_color H f Subtype.val) t
  have hD (j : Fin 3) (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      0<(SharedCase.sectorD p j f t).det := SharedCase.sectorD_pos p j f hf t
  have hcore : cellsOf (rightA a b k,rightB a b k,false)⊆p.part i := by
    rw [←sharedRight_coords];exact L.rightInside
  have huniq : ∀ w : Vertex,cellsOf w⊆p.part i→w=(rightA a b k,rightB a b k,false) := by
    rw [←sharedRight_coords];exact L.hRightUnique
  have hc : (A,B,true)≠(rightA a b k,rightB a b k,false) ∧
      ∀ j,(A,B,true)≠terminal (rightA a b k) (rightB a b k) false j := by
    rw [←sharedLeft_coords,←sharedRight_coords]
    exact shared_left_center_away a b k
  have hterm : ∀ j,terminal A B true (SharedCase.sectorEnds i j)≠
      (rightA a b k,rightB a b k,false) ∧
      ∀ l,terminal A B true (SharedCase.sectorEnds i j)≠
        terminal (rightA a b k) (rightB a b k) false l := by
    rw [←sharedRight_coords]
    intro j
    exact shared_left_terminal_away a b k (SharedCase.sectorEnds i j)
  have hcMid (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :=
    SharedCase.one_interior_shared_loaded_compare p i (L.hBpart i) hcore huniq hc hterm f hf t ht T hT
  have hsign (j : Fin 3) : SharedCase.sectorS p j θ₀ t 0 1≤0 := by
    by_cases hj : j=i
    · subst j
      have h := shared_body_zero_sign_of_comparison (SharedCase.sectorD p i θ₀ t).det
        (hD i θ₀ hθ₀) (SharedCase.sectorS p i θ₀ t) (SharedCase.sectorS_psd_valid p i θ₀ hθ₀ t).1
        (t^2) (pow_pos ht 2) (hcMid θ₀ hθ₀)
      rw [h]
      exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
    · exact SharedCase.sector_zero_sign p j (L.hBpart j) (L.hOuterCata j hj) t ht.le
  rw [←physicalShift_gauge_det H θ (A,B,true) Subtype.val t]
  change ‖(physicalShift H ψ Subtype.val t).det‖≤‖(physicalShift H θ₀ Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ).le,complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀).le,
    SharedCase.full_physical_det_factorization p ψ hψ hψg t,
    SharedCase.full_physical_det_factorization p θ₀ hθ₀ hθ₀g t]
  have hprod (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v) :
      ∏ j : Fin 3,(SharedCase.sectorD p j f t).det =
        ((∏ j : Fin 3,(SharedCase.sectorD p j f t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact real_of_complex_nonneg _ (hD j f hf).le
  rw [hprod ψ hψ,hprod θ₀ hθ₀]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply shared_core_compare (t^2) (sq_nonneg t) i
  · intro j;exact (SharedCase.sectorS_psd_valid p j ψ hψ t).1
  · intro j;exact (SharedCase.sectorS_psd_valid p j θ₀ hθ₀ t).1
  · intro j;exact (SharedCase.sectorS_psd_valid p j ψ hψ t).2
  · intro j;exact (SharedCase.sectorS_psd_valid p j θ₀ hθ₀ t).2
  · intro j;exact (RCLike.pos_iff.mp (hD j ψ hψ)).1.le
  · exact hsign
  · intro j hj
    exact SharedCase.sector_invariants_compare p j (L.hBpart j) (L.hOuterCata j hj) ψ hψ t ht.le
  · intro T hT
    have H := hcMid ψ hψ T hT
    change ((SharedCase.sectorD p i ψ t).det*(1+SharedCase.sectorS p i ψ t+T).det).re≤
      ((SharedCase.sectorD p i θ₀ t).det*(1+SharedCase.sectorS p i θ₀ t+alignedSamePort T).det).re at H
    have h1 : (SharedCase.sectorD p i ψ t).det.im=0 := (RCLike.pos_iff.mp (hD i ψ hψ)).2
    have h2 : (SharedCase.sectorD p i θ₀ t).det.im=0 := (RCLike.pos_iff.mp (hD i θ₀ hθ₀)).2
    simp only [Complex.mul_re,h1,h2,zero_mul,sub_zero] at H
    exact H

/-- Complete original magnetic Hückel-energy statement for exactly
two nonadjacent interior triples with a common cell, arbitrary finite
cell count, arbitrary magnetic phase. -/
theorem shared_two_interior_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hne : u≠v)
    (hnot : ¬lace u v) (hshared : ¬Disjoint (cellsOf u) (cellsOf v))
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ x y,θ y x= -θ x y) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  obtain ⟨z,hzu,hzv⟩ : ∃ z,z∈cellsOf u∧z∈cellsOf v := by
    by_contra hn
    exact hshared (Finset.disjoint_left.mpr (fun z hz h'z=>hn ⟨z,hz,h'z⟩))
  obtain ⟨a,b⟩ := z
  have hcanon := two_shared_nonadjacent_opposite H a b u v hu hv hzu hzv hne hnot huniq
  obtain ⟨k,hk⟩ := oppositeOnCell_canonical hcanon
  have hL : Nonempty (SharedClusterLayout H a b k) := by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact actual_shared_cluster_layout H a b k hB hu hv huniq
    · exact actual_shared_cluster_layout H a b k hB hv hu (fun w hw=>(huniq w hw).symm)
  obtain ⟨L⟩ := hL
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun j=>abs_nonneg _) (fun j=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  rw [scaled_eq_physicalShift,scaled_eq_physicalShift]
  exact shared_two_det_compare H a b k L θ hθ _ (inv_pos.mpr ht)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedWeightedSpokeDetV1 2bab6d89644d26c707b99f7f2f5215a014f3f1b7 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
theorem loaded_weighted_sector_spoke_det {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (R : Vertex → ℝ)
    (hW : ∀ x y,W y x=W x y) (hR : ∀ z,1≤R z)
    (hc0 : unloadedAt W R (a,b,s))
    (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (t α β d φ : ℝ) (ht : 0<t) (hd : 0≤d) :
    let c : Vertex := (a,b,s)
    let u := terminal a b s (sectorEnds i 0)
    let v := terminal a b s (sectorEnds i 1)
    (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z)
      (Subtype.val : verts (p.part i)→Vertex) t).det =
      (loadedSectorD p i θ W R t).det*(1+loadedSectorS p i θ W R t+spokeCorrection α β d φ).det := by
  classical
  dsimp only
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  let w := fun x y=>centerSpokeWeight c u v α β t x y*W x y
  let r := fun z=>portLoadR u v 0 d z*R z
  let ψ := centerSpokePhase c u v φ θ
  let e := sectorBodyEquiv p i
  have he : (loadedShift (p.part i) ψ w r (Subtype.val : verts (p.part i)→Vertex) t).submatrix e e =
      loadedShift (p.part i) ψ w r (fun z=>(e z).val) t := by
    ext x y
    simp [loadedShift_as_weighted,Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,e.injective.eq_iff]
  letI : Invertible (loadedSectorD p i θ W R t) := Matrix.invertibleOfIsUnitDet _
    (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ W hW R hR t)))
  change (loadedShift (p.part i) ψ w r Subtype.val t).det=_
  rw [←Matrix.det_submatrix_equiv_self e,he]
  change (loadedShift (p.part i) (centerSpokePhase c u v φ θ)
      (fun x y=>centerSpokeWeight c u v α β t x y*W x y)
      (fun z=>portLoadR u v 0 d z*R z) (fun z=>(sectorBodyEquiv p i z).val) t).det=_
  rw [loaded_weighted_sector_spoke_matrix p i θ hθ W R hc0 ht0 t α β d φ ht hd,
    two_spoke_body_det,loadedSectorS_eq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidWeightedCataBaseV2 d124dc74375eba3aac26044e8553e50278dfded0 -/
section

/- Actual component BenzenoidWeightedCataBodyV1 -/
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv

lemma cata_cycleType_embedding (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge H (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph H
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := primal_cycle_mod H hB hcata (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.cycleType_mod_of_graph J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))

/-- The actual weighted catacondensed body with arbitrary positive
diagonal loads is dominated by zero phase and all larger physical edge
weights and diagonal loads. No restrictions on port positions or size. -/
theorem loaded_cata_body_compare (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    (θ : Vertex → Vertex → ℝ)
    (w w' : Vertex → Vertex → ℝ) (hw : ∀ u v,0≤w u v)
    (hwle : ∀ u v,w u v≤w' u v)
    (r r' : Vertex → ℝ) (hr : ∀ v,0≤r v) (hrle : ∀ v,r v≤r' v)
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) w' r' (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let f : verts H ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let R (u v : verts H) := IsEdge H (f u) (f v)
  let amp (u v : verts H) := if u=v then (r (f u))^2 else t*w (f u) (f v)
  let amp' (u v : verts H) := if u=v then (r' (f u))^2 else t*w' (f u) (f v)
  have hnon (u v : verts H) : 0≤amp u v := by
    unfold amp
    split_ifs
    · positivity
    · exact mul_nonneg ht (hw _ _)
  have hle (u v : verts H) : amp u v≤amp' u v := by
    unfold amp amp'
    split_ifs
    · exact pow_le_pow_left₀ (hr _) (hrle _) 2
    · exact mul_le_mul_of_nonneg_left (hwle _ _) ht
  have hcyc (σ : Perm (verts H)) (hσ : ∀ i,σ i≠i→R (σ i) i) :
      ∀ n∈σ.cycleType,n%4=2 := cata_cycleType_embedding H hB hcata f σ hσ
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  change ‖(WeightedDet.weightedPhaseMatrix R amp (fun x y=>phaseZ θ (f x) (f y))).det‖≤
    ‖(WeightedDet.weightedPhaseMatrix R amp' (fun x y=>phaseZ (fun _ _=>0) (f x) (f y))).det‖
  simp only [show ∀ x y, phaseZ (fun _ _=>0) (f x) (f y)=1 by simp [phaseZ]]
  exact (WeightedDet.weighted_determinant_bound R amp _ hnon
    (fun x y _=>phaseZ_norm θ (f x) (f y)) hcyc).trans
    (WeightedDet.weighted_zero_norm_monotone R amp amp' hnon hle hcyc)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidWeightedProtectedBaseV1 c928b25ec522035ee8fb85a30abcada002090cde -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Keep the rows of each complete interior vertex and each of its three
genuine terminal vertices physically unweighted. All other amplitudes and
positive diagonal masses may already have absorbed several bridge bodies. -/
def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k

/-- Strong physical determinant property, stable under successive
opposite-color Schur loads at edges away from every original core. -/
def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

theorem good_cata_body (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hnon hle r r' hr hrle hp hp' t ht
  exact loaded_cata_body_compare H hB hcata θ W W' hnon hle r r'
    (fun u=>(by linarith only [hr u])) hrle t ht.le

lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidSharedWeightedOutsideCompareV1 d799dacf16e295e52eaaaf219dc68286c11cf450 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex Astra2.BenzenoidOneInterior
open Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- All internal weights remain ordered after an arbitrary positive
semidefinite outside two-terminal load is represented by the actual
degree-two center's two spokes, its phase, and one diagonal increment. -/
theorem good_loaded_sector_outside_compare {H : Finset Cell}
    {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (hg : GoodLoadedBody (p.part i))
    (hawayC : awayFromCores (p.part i) (a,b,s))
    (hawayT : ∀ j,awayFromCores (p.part i) (terminal a b s j))
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0≤W u v)
    (hWle : ∀ u v,W u v≤W' u v)
    (R R' : Vertex → ℝ) (hR : ∀ u,1≤R u) (hRle : ∀ u,R u≤R' u)
    (hp : coreProtected (p.part i) W R)
    (hp' : coreProtected (p.part i) W' R')
    (hc0 : unloadedAt W R (a,b,s)) (ht0 : ∀ k,unloadedAt W R (terminal a b s k))
    (hc0' : unloadedAt W' R' (a,b,s)) (ht0' : ∀ k,unloadedAt W' R' (terminal a b s k))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    ((loadedSectorD p i θ W R t).det*(1+loadedSectorS p i θ W R t+T).det).re≤
    ((loadedSectorD p i (fun _ _=>0) W' R' t).det*
      (1+loadedSectorS p i (fun _ _=>0) W' R' t+alignedSamePort T).det).re := by
  classical
  let c : Vertex := (a,b,s)
  let u := terminal a b s (sectorEnds i 0)
  let v := terminal a b s (sectorEnds i 1)
  have hcU : c≠u := (terminal_ne_center a b s _).symm
  have hcV : c≠v := (terminal_ne_center a b s _).symm
  obtain ⟨α,β,d,φ,hα,hβ,hd,h00,h11,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun _=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) (psd_two_offdiag_bound T hT)
  have hrep : spokeCorrection α β d φ=T := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [spokeCorrection,h00,h11,h01,h10]
  have hrep' : spokeCorrection α β d 0=alignedSamePort T := by
    have hab : ‖T 0 1‖=α*β := by
      rw [h01,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hα hβ)]
      simp [phase,Complex.norm_exp,Complex.mul_re]
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [spokeCorrection,alignedSamePort,phase_zero,h00,h11,hab,Complex.star_def,Complex.conj_ofReal]
  let wF := centerSpokeWeight c u v α β t
  let rF := portLoadR u v 0 d
  let w := fun x y=>wF x y*W x y
  let w' := fun x y=>wF x y*W' x y
  let r := fun z=>rF z*R z
  let r' := fun z=>rF z*R' z
  let ψ := centerSpokePhase c u v φ θ
  have hws := centerSpokeWeight_symm c u v α β t
  have hwFn := centerSpokeWeight_nonneg c u v α β t hα hβ ht
  have hrF := portLoadR_ge_one u v 0 d le_rfl hd
  have hw (x y : Vertex) : w y x=w x y := by simp [w,wF,hws,hW]
  have hw' (x y : Vertex) : w' y x=w' x y := by simp [w',wF,hws,hW']
  have hwn (x y : Vertex) : 0≤w x y := mul_nonneg (hwFn x y) (hn x y)
  have hwle (x y : Vertex) : w x y≤w' x y :=
    mul_le_mul_of_nonneg_left (hWle x y) (hwFn x y)
  have hr (z : Vertex) : 1≤r z := one_le_mul_of_one_le_of_one_le (hrF z) (hR z)
  have hrle (z : Vertex) : r z≤r' z :=
    mul_le_mul_of_nonneg_left (hRle z) (zero_le_one.trans (hrF z))
  have hr' (z : Vertex) : 1≤r' z := (hr z).trans (hrle z)
  have hRp (z : Vertex) : 1≤R' z := (hR z).trans (hRle z)
  have hψ := centerSpokePhase_antisymm c u v φ θ hcU hcV hθ
  have prot (X : Vertex→Vertex→ℝ) (Y : Vertex→ℝ)
      (hX : coreProtected (p.part i) X Y) :
      coreProtected (p.part i) (fun x y=>wF x y*X x y) (fun z=>rF z*Y z) := by
    intro x y e h
    obtain ⟨hc,hm⟩ := hX x y e h
    obtain ⟨ha,hb⟩ := hawayC x y e h
    obtain ⟨hu,hu'⟩ := hawayT (sectorEnds i 0) x y e h
    obtain ⟨hv,hv'⟩ := hawayT (sectorEnds i 1) x y e h
    have preserve (z : Vertex) (hz : z≠c) (hzu : z≠u) (hzv : z≠v)
        (hpz : unloadedAt X Y z) : unloadedAt
          (fun x y=>wF x y*X x y) (fun z=>rF z*Y z) z := by
      have hh := centerSpoke_unloaded c u v α β t d z hz hzu hzv
      exact ⟨by simp [rF,hh.1,hpz.1],fun a=>by
        simp [wF,(hh.2 a).1,(hh.2 a).2,(hpz.2 a).1,(hpz.2 a).2]⟩
    exact ⟨preserve _ ha.symm hu.symm hv.symm hc,
      fun k=>preserve _ (hb k).symm (hu' k).symm (hv' k).symm (hm k)⟩
  have H := hg ψ hψ w w' hw hw' hwn hwle r r' hr hrle (prot W R hp) (prot W' R' hp') t ht
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (D : Vertex→ℝ) (hD : ∀ u,1≤D u) :
      0<(loadedShift (p.part i) f A D (Subtype.val : verts (p.part i)→Vertex) t).det := by
    -- The argument order below is the original physical loaded matrix.
    exact weightedShift_det_positive (loadedAdj (p.part i) f A Subtype.val) _
      (fun z=>by dsimp;linarith [hD z.val]) (fun z : verts (p.part i)=>z.val.2.2) s
      (loadedAdj_hermitian (p.part i) f hf A hA Subtype.val)
      (loadedAdj_same_color (p.part i) f A Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ w hw r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) w' hw' r' hr').le] at H
  have h1 := loaded_weighted_sector_spoke_det p i θ hθ W R hW hR hc0 ht0 t α β d φ ht hd
  have h2 := loaded_weighted_sector_spoke_det p i (fun _ _=>0) (by simp) W' R'
    hW' hRp hc0' ht0' t α β d 0 ht hd
  dsimp only at h1 h2
  rw [hrep] at h1
  rw [hrep',centerSpokePhase_zero] at h2
  dsimp [ψ,w,w',r,r',wF,rF,c,u,v] at H
  rw [h1,h2] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end


/- Exact accepted private module BenzenoidAllSectorOutsideCompareV1 0a803cf4bdbc69a3e5db5527c62f6df8047d4656 -/
section

namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- A single actual sector replacement. The remaining sector matrices
stay unchanged; the new sector may be phase-rotated to align its present
outside Schur load. This operation does not require the other sectors to
be catacondensed or already compared. -/
theorem glued_core_replace_one (x : ℝ) (hx : 0≤x)
    (i : Fin 3) (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hd : ∀ j,0≤d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,R.PosSemidef ∧
      dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      (∏ j,d j)*(gluedCore x S).det.re≤
        (∏ j,Function.update d i (d' i) j)*
          (gluedCore x (Function.update S i R)).det.re := by
  classical
  let O := gluedCore x (Function.update S i 0)
  have hK : (O-1).PosSemidef := gluedCore_minus_one_psd x hx _
    (by
      intro j
      by_cases h : j=i
      · subst j
        simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
      · simpa [Function.update,h] using hS j)
  have hO : O.PosSemidef := by
    have H := hK.add Matrix.PosSemidef.one
    rw [sub_add_cancel] at H
    exact H
  have hdO : 0<O i i := by
    have H := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at H
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at H
    exact zero_lt_one.trans_le (sub_nonneg.mp H)
  let T := outsideT O i
  have hT := outsideT_psd O i hO.isHermitian hK
  obtain ⟨Q,hQ,hQ',hQT,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  let R := Qᴴ*S' i*Q
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hR : R.PosSemidef := (hS' i).conjTranspose_mul_mul_same Q
  have hdataR : dataOf (d' i) R=dataOf (d' i) (S' i) := hdata _ _
  have hsplit : gluedCore x S=O+terminalBlockLift i (S i) := by
    have H := gluedCore_update x S i (S i)
    simpa [Function.update_eq_self,O] using H
  have hsplit' : gluedCore x Ss=O+terminalBlockLift i R := gluedCore_update x S i R
  have hdre : 0≤(O i i).re := (RCLike.pos_iff.mp hdO).1.le
  have hb : (O i i).im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (gluedCore x S).det.re=(O i i).re*(1+S i+T).det.re := by
    rw [hsplit,outsideT_factor O i hO.isHermitian hdO]
    simp [T,Complex.mul_re,hb]
  have hf' : (gluedCore x Ss).det.re=(O i i).re*(1+S' i+alignedSamePort T).det.re := by
    rw [hsplit',outsideT_factor O i hO.isHermitian hdO,←hdet (S' i)]
    simp [T,Complex.mul_re,hb]
  have hprod (f : Fin 3→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0≤∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  have hfirst : (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,ds j)*(gluedCore x Ss).det.re := by
    rw [hpd,hpds,hf,hf']
    have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hdre)
    calc
      _=( (∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d i*(1+S i+T).det.re) := by ring
      _≤((∏ j∈Finset.univ.erase i,d j)*(O i i).re)*
          (d' i*(1+S' i+alignedSamePort T).det.re) := H
      _=_ := by ring
  exact ⟨R,hR,hdataR,hfirst⟩

/-- Three successive genuine sector replacements followed by a single
alignment comparison. The only required local inequality is domination
for each arbitrary outside positive-semidefinite two-port matrix. -/
theorem glued_core_compare_all_loaded (x : ℝ) (hx : 0≤x)
    (d d' : Fin 3 → ℝ)
    (S S' : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,(S j).PosSemidef) (hS' : ∀ j,(S' j).PosSemidef)
    (hV' : ∀ j,(dataOf (d' j) (S' j)).Valid x)
    (hd : ∀ j,0≤d j) (hd' : ∀ j,0≤d' j)
    (hsgn : ∀ j,S' j 0 1≤0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),T.PosSemidef →
      d i*(1+S i+T).det.re≤d' i*(1+S' i+alignedSamePort T).det.re) :
    (∏ j,d j)*(gluedCore x S).det.re≤
      (∏ j,d' j)*(gluedCore x S').det.re := by
  classical
  obtain ⟨R0,hR0,hdata0,h0⟩ := glued_core_replace_one x hx 0 d d' S S' hS hS' hd (hmid 0)
  let d0 := Function.update d 0 (d' 0)
  let S0 := Function.update S 0 R0
  have hd0 (j : Fin 3) : 0≤d0 j := by
    by_cases h : j=0
    · subst j;simpa [d0] using hd' 0
    · simpa [d0,Function.update,h] using hd j
  have hS0 (j : Fin 3) : (S0 j).PosSemidef := by
    by_cases h : j=0
    · subst j;simpa [S0] using hR0
    · simpa [S0,Function.update,h] using hS j
  have hm1 (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      d0 1*(1+S0 1+T).det.re≤d' 1*(1+S' 1+alignedSamePort T).det.re := by
    simpa [d0,S0,Function.update] using hmid 1 T hT
  obtain ⟨R1,hR1,hdata1,h1⟩ := glued_core_replace_one x hx 1 d0 d' S0 S' hS0 hS' hd0 hm1
  let d1 := Function.update d0 1 (d' 1)
  let S1 := Function.update S0 1 R1
  have hd1 (j : Fin 3) : 0≤d1 j := by
    by_cases h : j=1
    · subst j;simpa [d1] using hd' 1
    · simpa [d1,Function.update,h] using hd0 j
  have hS1 (j : Fin 3) : (S1 j).PosSemidef := by
    by_cases h : j=1
    · subst j;simpa [S1] using hR1
    · simpa [S1,Function.update,h] using hS0 j
  have hm2 (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      d1 2*(1+S1 2+T).det.re≤d' 2*(1+S' 2+alignedSamePort T).det.re := by
    simpa [d1,d0,S1,S0,Function.update] using hmid 2 T hT
  obtain ⟨R2,hR2,hdata2,h2⟩ := glued_core_replace_one x hx 2 d1 d' S1 S' hS1 hS' hd1 hm2
  let d2 := Function.update d1 2 (d' 2)
  let S2 := Function.update S1 2 R2
  have hd2 : d2=d' := by
    funext j
    fin_cases j <;> simp [d2,d1,d0,Function.update]
  have hS2 (j : Fin 3) : (S2 j).PosSemidef := by
    fin_cases j
    · simpa [S2,S1,S0,Function.update] using hR0
    · simpa [S2,S1,S0,Function.update] using hR1
    · simpa [S2,S1,S0,Function.update] using hR2
  have hdata (j : Fin 3) : dataOf (d2 j) (S2 j)=dataOf (d' j) (S' j) := by
    rw [hd2]
    fin_cases j
    · simpa [S2,S1,S0,Function.update] using hdata0
    · simpa [S2,S1,S0,Function.update] using hdata1
    · simpa [S2,S1,S0,Function.update] using hdata2
  have hlast := glued_core_comparison x d2 d' S2 S' hx hS2 hS'
    (fun j=>by rw [hdata];exact hV' j) hV' hsgn (fun j=>by
      rw [hdata]
      exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩)
  exact h0.trans (h1.trans (h2.trans hlast))

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidCoreCombinatoricsNarrowV4 cf27ee5a2b95cd2473009ae97f3d690d07ae35d0 -/
section

namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph

/-- An induced complete triple cannot straddle a unique cross edge. -/
theorem three_clique_one_bridge_side {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H L R T : Finset V) (hunion : L∪R=H)
    (hdisj : Disjoint L R) (hT : T⊆H) (hcard : T.card=3)
    (hadj : ∀ c∈T,∀ d∈T,c≠d→G.Adj c d)
    (x y : V) (hx : x∈L) (hy : y∈R)
    (hcross : ∀ c∈L,∀ d∈R,G.Adj c d→c=x∧d=y) :
    T⊆L∨T⊆R := by
  classical
  by_contra hn
  obtain ⟨hl,hr⟩ := not_or.mp hn
  obtain ⟨c,hcT,hcn⟩ := Finset.not_subset.mp hr
  obtain ⟨d,hdT,hdn⟩ := Finset.not_subset.mp hl
  have HC := hT hcT
  have HD := hT hdT
  rw [←hunion] at HC HD
  have hc : c∈L := (Finset.mem_union.mp HC).resolve_right hcn
  have hd : d∈R := (Finset.mem_union.mp HD).resolve_left hdn
  have hsub : T⊆({x,y}:Finset V) := by
    intro z hz
    have HZ := hT hz
    rw [←hunion] at HZ
    rcases Finset.mem_union.mp HZ with HZ|HZ
    · have hzd : z≠d := fun e=>Finset.disjoint_left.mp hdisj HZ (e.symm ▸ hd)
      have hz0 := (hcross z HZ d hd (hadj z hz d hdT hzd)).1
      simp [hz0]
    · have hcz : c≠z := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ HZ)
      have hz0 := (hcross c hc z HZ (hadj c hcT z hz hcz)).2
      simp [hz0]
  have hle := Finset.card_le_card hsub
  have hxy : x≠y := fun e=>Finset.disjoint_left.mp hdisj hx (e.symm ▸ hy)
  rw [hcard,Finset.card_pair hxy] at hle
  omega

/-- The two two-cell intersections of a possible common physical
terminal cover its three cells whenever their original cores intersect
in at most one cell. This uses only finite set cardinalities. -/
theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)

/-- If every point of the original set has an edge to its connected
outside, removing arbitrary additional points from the set cannot
disconnect the complement. This is the actual hole-free inheritance
used by edge-disjoint dual core subsets. -/
theorem complement_connected_of_external_neighbor {V : Type*}
    (G : SimpleGraph V) (H S : Set V) (hs : S⊆H)
    (hc : (G.induce Hᶜ).Connected)
    (hout : ∀ c∈H, ∃ d, d∉H ∧ G.Adj c d) :
    (G.induce Sᶜ).Connected := by
  classical
  let L := G.induce Sᶜ
  let K := G.induce Hᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑Sᶜ) : ∃ v : ↑Hᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨d,hd,had⟩ := hout u.val hu
      let v : ↑Hᶜ := ⟨d,hd⟩
      have h : L.Adj u (f v) := had
      exact ⟨v,h.reachable⟩
    · let v : ↑Hᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hc.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hc x y).map f).trans hy.symm)

end Astra2.BenzenoidCoreCombinatorics

end


/- Exact accepted private module BenzenoidEdgeDisjointCoreSubsetsV2 fdf1bb2f388e2ebabe983035b7cdc8d4648ac4cb -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- The complete elementary triangles do not share an original dual edge.
They may share one physical cell. -/
def edgeDisjointCores (H : Finset Cell) : Prop :=
  ∀ u v : Vertex, cellsOf u⊆H → cellsOf v⊆H → u≠v →
    (cellsOf u∩cellsOf v).card≤1

lemma edgeDisjointCores_restrict {S H : Finset Cell} (hs : S⊆H)
    (h : edgeDisjointCores H) : edgeDisjointCores S := by
  intro u v hu hv hne
  exact h u v (hu.trans hs) (hv.trans hs) hne

/-- No occupied cell is surrounded when no two complete elementary
triangles share a dual edge. In fact one of three specified neighbors
must be outside the original set. -/
theorem edgeDisjoint_cell_outside_neighbor (H : Finset Cell)
    (hp : edgeDisjointCores H) (c : Cell) (hc : c∈H) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj c d := by
  rcases c with ⟨a,b⟩
  let x : Cell := (a+1,b)
  let y : Cell := (a,b+1)
  let z : Cell := (a+1,b-1)
  have hxadj : cellGraph.Adj (a,b) x := (grid_neighbors ..).mpr (Or.inl rfl)
  have hyadj : cellGraph.Adj (a,b) y := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hzadj : cellGraph.Adj (a,b) z := (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  by_cases hx : x∈H
  · by_cases hy : y∈H
    · by_cases hz : z∈H
      · have hu : cellsOf (a,b,true)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,y,hx,hy]
        have hv : cellsOf (a,b-1,false)⊆H := by
          simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff,hc,x,z,hx,hz]
        have hn : (a,b,true)≠(a,b-1,false) := by simp
        have hs : ({(a,b),x} : Finset Cell)⊆cellsOf (a,b,true)∩cellsOf (a,b-1,false) := by
          simp [x,cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff]
        have hc2 : ({(a,b),x} : Finset Cell).card=2 := by
          apply Finset.card_pair
          simp [x,Prod.mk.injEq]
        have hle := Finset.card_le_card hs
        have Hle := hp (a,b,true) (a,b-1,false) hu hv hn
        omega
      · exact ⟨z,hz,hzadj⟩
    · exact ⟨y,hy,hyadj⟩
  · exact ⟨x,hx,hxadj⟩

/-- Every nonempty connected physical subset of an edge-disjoint-core
benzenoid is itself a benzenoid. Any newly removed cell is adjacent to
the original connected empty-cell region; this prevents all holes. -/
theorem edgeDisjoint_connected_subset_benzenoid (H S : Finset Cell)
    (hB : IsBenzenoid H) (hp : edgeDisjointCores H) (hs : S⊆H)
    (hn : S.Nonempty) (hconn : (cellGraph.induce (S:Set Cell)).Connected) : IsBenzenoid S := by
  refine ⟨hn,hconn,?_⟩
  exact Astra2.BenzenoidCoreCombinatorics.complement_connected_of_external_neighbor
    cellGraph (H:Set Cell) (S:Set Cell) (fun _ h=>hs h) hB.2.2
    (fun c hc=>edgeDisjoint_cell_outside_neighbor H hp c hc)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidEdgeDisjointDiagonalCycleV2 6e3bb686c90954d8640177808c811e2eb060c542 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- In a physical hole-free set whose complete triangles share no dual
edge, every dual cycle must contain the diagonal edge of a full original
triangle. This uses the genuine finite F₂ triangle fill, not a planarity
or graph-Euler assumption. -/
theorem edgeDisjoint_cycle_has_full_diagonal (H : Finset Cell) (hB : IsBenzenoid H)
    (hpair : edgeDisjointCores H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    ∃ a b : ℤ,(cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) ∧
      ∃ x y : ↑(H:Set Cell),x.val=(a+1,b) ∧ y.val=(a,b+1) ∧ c.toSubgraph.Adj x y := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel] 
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  by_contra hn
  have hnoDouble (a b : ℤ) : ¬ (cellsOf (a,b,true)⊆H ∧ cellsOf (a,b,false)⊆H) := by
    rintro ⟨hu,hv⟩
    have hp2 := hpair (a,b,true) (a,b,false) hu hv (by simp)
    have hs : ({(a+1,b),(a,b+1)} : Finset Cell)⊆cellsOf (a,b,true)∩cellsOf (a,b,false) := by
      simp [cellsOf,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    have hcard : ({(a+1,b),(a,b+1)} : Finset Cell).card=2 := by
      apply Finset.card_pair
      simp [Prod.mk.injEq]
    have hle := Finset.card_le_card hs
    omega
  have hd0full (a b : ℤ) (hfull : cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) : d a b=0 := by
    by_contra hd
    have H := (flag_nonzero p (a+1,b) (a,b+1)).mp hd
    change (c.map φ).toSubgraph.Adj (a+1,b) (a,b+1) at H
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at H
    obtain ⟨x,y,hxy,hx,hy⟩ := H
    exact hn ⟨a,b,hfull,x,y,hx,hy,hxy⟩
  have hzU (a b : ℤ) : U a b=0 := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · have hD : ¬cellsOf (a,b,false)⊆H := fun hd=>hnoDouble a b ⟨hU,hd⟩
      have e := eD a b
      rw [Dout a b hD,add_zero,hd0full a b (Or.inl hU)] at e
      exact e
    · exact Uout a b hU
  have hzD (a b : ℤ) : D a b=0 := by
    by_cases hD : cellsOf (a,b,false)⊆H
    · have e := eD a b
      rw [hzU a b,zero_add,hd0full a b (Or.inr hD)] at e
      exact e
    · exact Dout a b hD
  have hh0 (a b : ℤ) : h a b=0 := by rw [←eH,hzU,hzD,add_zero]
  have hv0 (a b : ℤ) : v a b=0 := by rw [←eV,hzU,hzD,add_zero]
  have hd0 (a b : ℤ) : d a b=0 := by rw [←eD,hzU,hzD,add_zero]
  have hnoAdj (x y : Cell) : ¬p.toSubgraph.Adj x y := by
    intro H
    rcases x with ⟨a,b⟩;rcases y with ⟨i,j⟩
    have h0 := (flag_nonzero p (a,b) (i,j)).mpr H
    rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub H) with E|E|E|E|E|E
    · rw [E] at h0
      exact h0 (hh0 a b)
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [h,sub_add_cancel] using hh0 (a-1) b)
    · rw [E] at h0
      exact h0 (hv0 a b)
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [v,sub_add_cancel] using hv0 a (b-1))
    · rw [E,flag_symm] at h0
      exact h0 (by simpa only [d,sub_add_cancel] using hd0 a (b-1))
    · rw [E] at h0
      exact h0 (by simpa only [d,sub_add_cancel] using hd0 (a-1) b)
  have hmem : u.val∈p.support := p.start_mem_support
  have hCard := hp.ncard_neighborSet_toSubgraph_eq_two hmem
  have hEmpty : p.toSubgraph.neighborSet u.val=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hnoAdj _ _ hy
  rw [hEmpty,Set.ncard_empty] at hCard
  omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidEdgeDisjointDiagonalTreeV3 3240c6bd6b0e9d2e5d1724b86e4099e08f2ccbd5 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Remove exactly the diagonal side of every full elementary triangle.
Under edge-disjointness there is at most one full face at any such side. -/
def fullDiagonalCut (H : Finset Cell) : Set (Sym2 ↑(H:Set Cell)) :=
  {e | ∃ a b : ℤ,(cellsOf (a,b,true)⊆H ∨ cellsOf (a,b,false)⊆H) ∧
    ∃ x y : ↑(H:Set Cell),x.val=(a+1,b) ∧ y.val=(a,b+1) ∧ e=s(x,y)}

def diagonalTreeGraph (H : Finset Cell) : SimpleGraph ↑(H:Set Cell) :=
  (cellGraph.induce (H:Set Cell)).deleteEdges (fullDiagonalCut H)

lemma axis_edge_not_fullDiagonalCut (H : Finset Cell) (x y : ↑(H:Set Cell))
    (haxis : x.val.1=y.val.1 ∨ x.val.2=y.val.2) : s(x,y)∉fullDiagonalCut H := by
  rintro ⟨a,b,hfull,p,q,hp,hq,he⟩
  rw [Sym2.eq_iff] at he
  rcases he with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hxv := congrArg Subtype.val hx
    have hyv := congrArg Subtype.val hy
    rw [hxv,hyv,hp,hq] at haxis
    rcases haxis with h|h <;> simp at h
  · have hxv := congrArg Subtype.val hx
    have hyv := congrArg Subtype.val hy
    rw [hxv,hyv,hp,hq] at haxis
    rcases haxis with h|h <;> simp at h

lemma diagonalTree_axis_adj (H : Finset Cell) (x y : ↑(H:Set Cell))
    (h : cellGraph.Adj x.val y.val) (haxis : x.val.1=y.val.1∨x.val.2=y.val.2) :
    (diagonalTreeGraph H).Adj x y :=
  SimpleGraph.deleteEdges_adj.mpr ⟨h,axis_edge_not_fullDiagonalCut H x y haxis⟩

/-- Each removed diagonal is bypassed by its actual full triangle's two
axis sides, so deleting all such diagonals never disconnects the region. -/
theorem diagonalTreeGraph_connected (H : Finset Cell) (hB : IsBenzenoid H) :
    (diagonalTreeGraph H).Connected := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  have step (x y : ↑(H:Set Cell)) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈fullDiagonalCut H
    · obtain ⟨a,b,hfull,p,q,hp,hq,he⟩ := hc
      have hh : T.Reachable p q := by
        rcases hfull with hU|hD
        · let z : ↑(H:Set Cell) := ⟨(a,b),hU (by simp [cellsOf])⟩
          have hz : z.val=(a,b) := rfl
          have hpz : cellGraph.Adj p.val z.val := by
            rw [hp,hz]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
          have hzq : cellGraph.Adj z.val q.val := by
            rw [hz,hq]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have hax1 : p.val.1=z.val.1∨p.val.2=z.val.2 := by rw [hp,hz];exact Or.inr rfl
          have hax2 : z.val.1=q.val.1∨z.val.2=q.val.2 := by rw [hz,hq];exact Or.inl rfl
          exact (diagonalTree_axis_adj H p z hpz hax1).reachable.trans
            (diagonalTree_axis_adj H z q hzq hax2).reachable
        · let z : ↑(H:Set Cell) := ⟨(a+1,b+1),hD (by simp [cellsOf])⟩
          have hz : z.val=(a+1,b+1) := rfl
          have hpz : cellGraph.Adj p.val z.val := by
            rw [hp,hz]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
          have hzq : cellGraph.Adj z.val q.val := by
            rw [hz,hq]
            exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
          have hax1 : p.val.1=z.val.1∨p.val.2=z.val.2 := by rw [hp,hz];exact Or.inl rfl
          have hax2 : z.val.1=q.val.1∨z.val.2=q.val.2 := by rw [hz,hq];exact Or.inr rfl
          exact (diagonalTree_axis_adj H p z hpz hax1).reachable.trans
            (diagonalTree_axis_adj H z q hzq hax2).reachable
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · exact hh.symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : ↑(H:Set Cell)} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hB.2.1.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hB.2.1 x y
  exact lift p

/-- The diagonal-deleted physical graph is a genuine spanning tree.
The finite triangle-fill obstruction rules out every remaining cycle. -/
theorem edgeDisjoint_diagonalTreeGraph_isTree (H : Finset Cell)
    (hB : IsBenzenoid H) (hp : edgeDisjointCores H) : (diagonalTreeGraph H).IsTree := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  refine ⟨diagonalTreeGraph_connected H hB,?_⟩
  intro u c hc
  have hle : T≤G := G.deleteEdges_le _
  let p := c.mapLe hle
  have hpc : p.IsCycle := (SimpleGraph.Walk.isCycle_mapLe hle).mpr hc
  obtain ⟨a,b,hfull,x,y,hx,hy,hadj⟩ := edgeDisjoint_cycle_has_full_diagonal H hB hp p hpc
  have hTadj : T.Adj x y := by
    exact c.toSubgraph.adj_sub ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp hadj)
  have hnot := (SimpleGraph.deleteEdges_adj.mp hTadj).2
  exact hnot ⟨a,b,hfull,x,y,hx,hy,rfl⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidThreeRootTreeCutV2 d951ca1d04d86306826f231101923203cb87b767 -/
section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- The two genuine axis sides of a rooted three-cell triangle. -/
def threeRootCut {V : Type*} (r : Fin 3 → V) : Set (Sym2 V) :=
  {s(r 0,r 2),s(r 1,r 2)}

/-- Every vertex remains connected to at least one of the three roots
when the two root-bearing edges of a connected graph are removed. -/
theorem threeRootCut_cover {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (r : Fin 3 → V) : ∀ x : V,∃ i : Fin 3,(G.deleteEdges (threeRootCut r)).Reachable (r i) x := by
  classical
  let F := G.deleteEdges (threeRootCut r)
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin 3,F.Reachable (r i) x) → (∃ i : Fin 3,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hcut : s(x,y)∈threeRootCut r
      · have he : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 1,r 2) := by simpa [threeRootCut] using hcut
        rcases he with he|he
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨_,hy⟩|⟨_,hy⟩
          · apply ih; exact ⟨2,by rw [hy]⟩
          · apply ih; exact ⟨0,by rw [hy]⟩
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨_,hy⟩|⟨_,hy⟩
          · apply ih; exact ⟨2,by rw [hy]⟩
          · apply ih; exact ⟨1,by rw [hy]⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hcut⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r 2) x
  exact lift p ⟨2,SimpleGraph.Reachable.rfl⟩

/-- The three roots belong to distinct components after their two edges
are cut in a tree. This uses actual bridges, not a component-count
assumption. -/
theorem threeRootCut_separated {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r : Fin 3 → V) (hr : Function.Injective r)
    (h02 : T.Adj (r 0) (r 2)) (h12 : T.Adj (r 1) (r 2)) :
    ∀ i j : Fin 3,i≠j→¬(T.deleteEdges (threeRootCut r)).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges (threeRootCut r)
  have hb02 : T.IsBridge s(r 0,r 2) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) h02
  have hb12 : T.IsBridge s(r 1,r 2) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) h12
  have hnr02 := SimpleGraph.isBridge_iff.mp hb02
  have hnr12 := SimpleGraph.isBridge_iff.mp hb12
  have hle02 : F≤T.deleteEdges {s(r 0,r 2)} := T.deleteEdges_anti (by simp [threeRootCut])
  have hle12 : F≤T.deleteEdges {s(r 1,r 2)} := T.deleteEdges_anti (by simp [threeRootCut])
  have hn02 : ¬F.Reachable (r 0) (r 2) := fun h=>hnr02 (h.mono hle02)
  have hn12 : ¬F.Reachable (r 1) (r 2) := fun h=>hnr12 (h.mono hle12)
  have hne : s(r 1,r 2)≠s(r 0,r 2) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h,_⟩|⟨h,_⟩
    · exact (hr.ne (by decide : (1:Fin 3)≠0)) h
    · exact (hr.ne (by decide : (1:Fin 3)≠2)) h
  have hother : (T.deleteEdges {s(r 0,r 2)}).Adj (r 1) (r 2) :=
    SimpleGraph.deleteEdges_adj.mpr ⟨h12,by simpa using hne⟩
  have hn01 : ¬F.Reachable (r 0) (r 1) := fun h=>hnr02 ((h.mono hle02).trans hother.reachable)
  intro i j hij h
  fin_cases i <;> fin_cases j <;> first
    | exact hij rfl
    | exact hn01 h
    | exact hn01 h.symm
    | exact hn02 h
    | exact hn02 h.symm
    | exact hn12 h
    | exact hn12 h.symm

end Astra2.BenzenoidSeparated

end


/- Exact accepted private module BenzenoidEdgeDisjointSectorPartitionV3 d95a1f0b7e25fec694251f0665050464ee77aed8 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Two distinct complete elementary triangles cannot have a common
physical dual edge in this class. -/
lemma edgeDisjoint_triangles_no_pair (H : Finset Cell) (hp : edgeDisjointCores H)
    {w z : Vertex} (hw : cellsOf w⊆H) (hz : cellsOf z⊆H) (hn : w≠z)
    {x y : Cell} (hxy : x≠y)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf w∩cellsOf z := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxw,hyw,hxz,hyz]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hxy
  have hle := Finset.card_le_card hc
  have hbound := hp w z hw hz hn
  omega

/-- A deleted diagonal belongs to an actual full triangle and is
bypassed by the other two, retained, physical sides. -/
theorem fullDiagonal_bypass (H : Finset Cell) (x y : ↑(H:Set Cell))
    (hcut : s(x,y)∈fullDiagonalCut H) :
    ∃ (w : Vertex) (z : ↑(H:Set Cell)),cellsOf w⊆H ∧
      x.val∈cellsOf w ∧ y.val∈cellsOf w ∧ z.val∈cellsOf w ∧
      (diagonalTreeGraph H).Adj x z ∧ (diagonalTreeGraph H).Adj z y := by
  classical
  obtain ⟨a,b,hfull,p,q,hp,hq,he⟩ := hcut
  have hbypass : ∃ (w : Vertex) (z : ↑(H:Set Cell)),cellsOf w⊆H ∧
      p.val∈cellsOf w ∧ q.val∈cellsOf w ∧ z.val∈cellsOf w ∧
      (diagonalTreeGraph H).Adj p z ∧ (diagonalTreeGraph H).Adj z q := by
    rcases hfull with hU|hD
    · let z : ↑(H:Set Cell) := ⟨(a,b),hU (by simp [cellsOf])⟩
      have hz : z.val=(a,b) := rfl
      refine ⟨(a,b,true),z,hU,by rw [hp];simp [cellsOf],by rw [hq];simp [cellsOf],
        by rw [hz];simp [cellsOf],?_,?_⟩
      · apply diagonalTree_axis_adj
        · rw [hp,hz];exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
        · rw [hp,hz];exact Or.inr rfl
      · apply diagonalTree_axis_adj
        · rw [hz,hq];exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hz,hq];exact Or.inl rfl
    · let z : ↑(H:Set Cell) := ⟨(a+1,b+1),hD (by simp [cellsOf])⟩
      have hz : z.val=(a+1,b+1) := rfl
      refine ⟨(a,b,false),z,hD,by rw [hp];simp [cellsOf],by rw [hq];simp [cellsOf],
        by rw [hz];simp [cellsOf],?_,?_⟩
      · apply diagonalTree_axis_adj
        · rw [hp,hz];exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [hp,hz];exact Or.inl rfl
      · apply diagonalTree_axis_adj
        · rw [hz,hq];exact (grid_neighbors ..).mpr (Or.inr (Or.inl (by simp)))
        · rw [hz,hq];exact Or.inr rfl
  obtain ⟨w,z,hw,hpw,hqw,hzw,hpz,hzq⟩ := hbypass
  rw [Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w,z,hw,hpw,hqw,hzw,hpz,hzq⟩
  · exact ⟨w,z,hw,hqw,hpw,hzw,hzq.symm,hpz.symm⟩

/-- Cutting the two physical axis edges of a single complete triangle
in the diagonal-deleted spanning tree gives three nonempty connected
benzenoids. In the actual original graph their only cross-edges are
the three sides of that same complete triangle. -/
theorem edgeDisjoint_actual_sector_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H) :
    ∃ p : SharedCase.SectorPartition (coreCells a b s) H,
      ∀ i,IsBenzenoid (p.part i) ∧ edgeDisjointCores (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H:Set Cell)
  let T := diagonalTreeGraph H
  have hcm (i : Fin 3) : coreCells a b s i∈cellsOf (a,b,s) := by
    rw [←coreCells_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let r : Fin 3 → ↑(H:Set Cell) := fun i=>⟨coreCells a b s i,htri (hcm i)⟩
  have hr : Function.Injective r := fun _ _ e=>coreCells_injective a b s (congrArg Subtype.val e)
  have haxis02 : (r 0).val.1=(r 2).val.1 ∨ (r 0).val.2=(r 2).val.2 := by
    cases s <;> simp [r,coreCells]
  have haxis12 : (r 1).val.1=(r 2).val.1 ∨ (r 1).val.2=(r 2).val.2 := by
    cases s <;> simp [r,coreCells]
  have h02 : T.Adj (r 0) (r 2) := diagonalTree_axis_adj H _ _
    (coreCells_adj a b s 0 2 (by decide)) haxis02
  have h12 : T.Adj (r 1) (r 2) := diagonalTree_axis_adj H _ _
    (coreCells_adj a b s 1 2 (by decide)) haxis12
  let F := T.deleteEdges (threeRootCut r)
  have hsep := threeRootCut_separated T (edgeDisjoint_diagonalTreeGraph_isTree H hB hp) r hr h02 h12
  have hcover := threeRootCut_cover T (diagonalTreeGraph_connected H hB) r
  let part : Fin 3 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 3) : coreCells a b s i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 3) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hcutChosen {x y : ↑(H:Set Cell)} (hc : s(x,y)∈threeRootCut r) :
      x.val∈cellsOf (a,b,s) ∧ y.val∈cellsOf (a,b,s) := by
    have he : s(x,y)=s(r 0,r 2)∨s(x,y)=s(r 1,r 2) := by simpa [threeRootCut] using hc
    rcases he with he|he <;> rw [Sym2.eq_iff] at he <;>
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hcm 0,hcm 2⟩
    · exact ⟨hcm 2,hcm 0⟩
    · exact ⟨hcm 1,hcm 2⟩
    · exact ⟨hcm 2,hcm 1⟩
  have hcross (i j : Fin 3) (hne : i≠j) (u : Cell) (hu : u∈part i)
      (v : Cell) (hv : v∈part j) (had : cellGraph.Adj u v) :
      u=coreCells a b s i ∧ v=coreCells a b s j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv
    let x : ↑(H:Set Cell) := ⟨u,huH⟩
    let y : ↑(H:Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hboth : u∈cellsOf (a,b,s) ∧ v∈cellsOf (a,b,s) := by
      by_cases hc : s(x,y)∈fullDiagonalCut H
      · obtain ⟨w,z,hw,hx,hy,hz,hxz,hzy⟩ := fullDiagonal_bypass H x y hc
        by_cases he : w=(a,b,s)
        · exact ⟨he ▸ hx,he ▸ hy⟩
        · have hs1 : s(x,z)∉threeRootCut r := by
            intro h
            obtain ⟨h1,h2⟩ := hcutChosen h
            exact edgeDisjoint_triangles_no_pair H hp hw htri he
              (fun e=>hxz.ne (Subtype.ext e)) hx hz h1 h2
          have hs2 : s(z,y)∉threeRootCut r := by
            intro h
            obtain ⟨h1,h2⟩ := hcutChosen h
            exact edgeDisjoint_triangles_no_pair H hp hw htri he
              (fun e=>hzy.ne (Subtype.ext e)) hz hy h1 h2
          exact False.elim (hnr ((SimpleGraph.deleteEdges_adj.mpr ⟨hxz,hs1⟩ : F.Adj x z).reachable.trans
            (SimpleGraph.deleteEdges_adj.mpr ⟨hzy,hs2⟩ : F.Adj z y).reachable))
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈threeRootCut r
        · exact hcutChosen hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    have hroot_unique (k : Fin 3) (c : Cell) (hc : c∈part k) (hc' : c∈cellsOf (a,b,s)) :
        c=coreCells a b s k := by
      rw [←coreCells_image] at hc'
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hc'
      have hlk : l=k := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl.symm ▸ hc)
      rw [←hl,hlk]
    exact ⟨hroot_unique i u hu hboth.1,hroot_unique j v hv hboth.2⟩
  let p : SharedCase.SectorPartition (coreCells a b s) H := ⟨part,hroot,hall,hd,hcross⟩
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  have hn : (part i).Nonempty := ⟨_,hroot i⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn := componentCells_connected hle (r i)
  refine ⟨edgeDisjoint_connected_subset_benzenoid H _ hB hp hsub hn hconn,
    edgeDisjointCores_restrict hsub hp,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : coreCells a b s j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidEdgeDisjointProtectedStarsV3 e041e11e8b39cb83e7a4b520bd05078a442953b4 -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]

/-- No two full elementary triangles in this class have intersecting
physical center-and-terminal stars. For a common terminal, its two
two-cell intersections must cover all three incident cells; it would
itself be a full elementary triangle adjacent to the first center. -/
theorem edgeDisjoint_protected_stars (H : Finset Cell) (hp : edgeDisjointCores H)
    (a b c d : ℤ) (s t : Bool)
    (ha : cellsOf (a,b,s)⊆H) (hb : cellsOf (c,d,t)⊆H)
    (hn : (a,b,s)≠(c,d,t)) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧
        ∀ j,terminal a b s i≠terminal c d t j := by
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    have hc' := hp _ _ ha hb hn
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro e
    exact hno (e ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro e
    have H := core_terminal_lace c d t j
    rw [←e] at H
    have hcard := lace_shared_card_two H
    have hcard' := hp _ _ hb ha hn.symm
    omega
  refine ⟨⟨hn,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j e
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by rw [show w=terminal c d t j from e];exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w) ha hb hA hB
      (hp _ _ ha hb hn) (cells_card w)
  have hbound := hp (a,b,s) w ha hw hla.1
  change A.card≤1 at hbound
  omega

/-- Each cut sector loses the selected center while retaining all its
own full centers. Thus the original center and all three terminals are
safe for any physical spoke load in this sector. -/
theorem edgeDisjoint_partition_stars_away (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H) (i : Fin 3) :
    awayFromCores (p.part i) (a,b,s) ∧
      ∀ j,awayFromCores (p.part i) (terminal a b s j) := by
  classical
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hn (c d : ℤ) (t : Bool) (h : cellsOf (c,d,t)⊆p.part i) :
      (a,b,s)≠(c,d,t) := by
    intro e
    obtain ⟨j,hji⟩ := exists_ne i
    have hmem : coreCells a b s j∈cellsOf (a,b,s) := by
      rw [←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [e] at hmem
    exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (h hmem)
  exact ⟨fun c d t h=>(edgeDisjoint_protected_stars H hp a b c d s t htri
    (h.trans hsub) (hn c d t h)).1,
    fun j c d t h=>(edgeDisjoint_protected_stars H hp a b c d s t htri
      (h.trans hsub) (hn c d t h)).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidEdgeDisjointWeightedJoinV3 4b202ef8341b8c84661cb67306750300c469f41a -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

/-- Assembly at a selected full triangle, where all three sectors may
contain arbitrarily many other full triangles. Every recursive sector
retains its own protected original center/terminal stars. -/
theorem good_loaded_edgeDisjoint_join (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H)
    (hg : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hWle R R' hR hRle hprot hprot' t ht
  let ψ := zeroSpokePhase θ (a,b,s)
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := zeroSpokePhase_antisymm θ (a,b,s) hθ
  have hψg : ∀ v,ψ (a,b,s) v=0 := fun v=>zeroSpokePhase_spoke θ (a,b,s) v hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hθ₀g : ∀ v,θ₀ (a,b,s) v=0 := by simp [θ₀]
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hWle u v)
  have hR' (u : Vertex) : 1≤R' u := (hR u).trans (hRle u)
  obtain ⟨hc,hm⟩ := hprot a b s htri
  obtain ⟨hc',hm'⟩ := hprot' a b s htri
  have hsub (i : Fin 3) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  let D := fun j=>SharedCase.loadedSectorD p j ψ W R t
  let D' := fun j=>SharedCase.loadedSectorD p j θ₀ W' R' t
  let S := fun j=>SharedCase.loadedSectorS p j ψ W R t
  let S' := fun j=>SharedCase.loadedSectorS p j θ₀ W' R' t
  have hD (j : Fin 3) : 0<(D j).det :=
    SharedCase.loadedSectorD_pos p j ψ hψ W hW R hR t
  have hD' (j : Fin 3) : 0<(D' j).det :=
    SharedCase.loadedSectorD_pos p j θ₀ hθ₀ W' hW' R' hR' t
  have hV (j : Fin 3) := SharedCase.loadedSector_valid p j ψ hψ W hW R hR t
  have hV' (j : Fin 3) := SharedCase.loadedSector_valid p j θ₀ hθ₀ W' hW' R' hR' t
  have Hmid (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D i).det*(1+S i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := edgeDisjoint_partition_stars_away H hp a b s htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb ψ hψ
      W W' hW hW' hn hWle R R' hR hRle (protected_restrict (hsub i) W R hprot)
      (protected_restrict (hsub i) W' R' hprot') hc hm hc' hm' t ht T hT
  have hmid0 (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
      ((D' i).det*(1+S' i+T).det).re≤((D' i).det*(1+S' i+alignedSamePort T).det).re := by
    obtain ⟨ha,hb⟩ := edgeDisjoint_partition_stars_away H hp a b s htri p i
    exact SharedCase.good_loaded_sector_outside_compare p i (hg i) ha hb θ₀ hθ₀
      W' W' hW' hW' hn' (fun _ _=>le_rfl) R' R' hR' (fun _=>le_rfl)
      (protected_restrict (hsub i) W' R' hprot') (protected_restrict (hsub i) W' R' hprot')
      hc' hm' hc' hm' t ht T hT
  have hsign (i : Fin 3) : S' i 0 1≤0 := by
    have H := shared_body_zero_sign_of_comparison (D' i).det (hD' i)
      (S' i) (hV' i).1 (t^2) (pow_pos ht 2) (hmid0 i)
    rw [H]
    exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg _)
  have hpos (f : Vertex → Vertex → ℝ) (hf : ∀ u v,f v u= -f u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (P : Vertex→ℝ) (hP : ∀ u,1≤P u) :
      0<(loadedShift H f A P (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H f A Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts H=>z.val.2.2) s
      (loadedAdj_hermitian H f hf A hA Subtype.val)
      (loadedAdj_same_color H f A Subtype.val) t
  rw [←loadedShift_gauge_det H θ W R (a,b,s) Subtype.val t]
  change ‖(loadedShift H ψ W R Subtype.val t).det‖≤‖(loadedShift H θ₀ W' R' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' R' hR').le,
    SharedCase.loaded_full_physical_det_factorization p ψ hψ hψg W hW R hR hc hm t,
    SharedCase.loaded_full_physical_det_factorization p θ₀ hθ₀ hθ₀g W' hW' R' hR' hc' hm' t]
  change ((∏ j,(D j).det)*(gluedCore (t^2) S).det).re≤
    ((∏ j,(D' j).det)*(gluedCore (t^2) S').det).re
  have hprod (F : Fin 3→ℂ) (hF : ∀ j,0<F j) :
      ∏ j,F j=((∏ j,(F j).re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro j _
    exact real_of_complex_nonneg _ (hF j).le
  rw [hprod (fun j=>(D j).det) hD,hprod (fun j=>(D' j).det) hD']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply glued_core_compare_all_loaded (t^2) (sq_nonneg t)
  · intro j;exact (hV j).1
  · intro j;exact (hV' j).1
  · intro j;exact (hV' j).2
  · intro j;exact (RCLike.pos_iff.mp (hD j)).1.le
  · intro j;exact (RCLike.pos_iff.mp (hD' j)).1.le
  · exact hsign
  · intro j T hT
    have H := Hmid j T hT
    have h1 : (D j).det.im=0 := (RCLike.pos_iff.mp (hD j)).2
    have h2 : (D' j).det.im=0 := (RCLike.pos_iff.mp (hD' j)).2
    simp only [Complex.mul_re,h1,h2,zero_mul,sub_zero] at H
    exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


/- Exact accepted private module BenzenoidArbitraryEdgeDisjointCoreEnergyV3 87f4a3e97f2f04c9b8dfbb41ae746475a590702e -/
section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators Matrix
open Matrix

/-- Every benzenoid with pairwise edge-disjoint complete dual triangles,
regardless of the number of such triangles or of shared cells. The chosen
full triangle splits into three strictly smaller actual benzenoids;
the strong weighted determinant induction uses the true Schur assembly. -/
theorem good_body_of_edgeDisjoint_cores (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) : GoodLoadedBody H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases hfull : ∃ u : Vertex,cellsOf u⊆H
    · obtain ⟨⟨a,b,s⟩,ho⟩ := hfull
      obtain ⟨p,hp'⟩ := edgeDisjoint_actual_sector_partition H hB hp a b s ho
      apply good_loaded_edgeDisjoint_join H hp a b s ho p
      intro i
      have hsub : p.part i⊆H := fun c hc=>(p.cover c).mpr ⟨i,hc⟩
      have hss : p.part i⊂H := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub,fun e=>by have HH := (hp' i).2.2;rw [e] at HH;exact (lt_irrefl _ HH)⟩
      exact ih _ hss (hp' i).1 (hp' i).2.1
    · have hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2 := by
        intro v hv
        by_contra hn
        have hle : (cellsOf v).card≤(cellsOf v∩H).card := by rw [cells_card];omega
        have he : cellsOf v∩H=cellsOf v := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
        exact hfull ⟨v,he ▸ Finset.inter_subset_right⟩
      exact good_cata_body H hB hcata

lemma unweighted_loaded_eq_physical (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (t : ℝ) :
    loadedShift H θ (fun _ _=>1) (fun _=>1) (Subtype.val : verts H→Vertex) t=
      physicalShift H θ (Subtype.val : verts H→Vertex) t := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  ext i j
  simp [WeightedDet.weightedPhaseMatrix]

/-- Every actual benzenoid whose complete dual triangles are pairwise
edge-disjoint (allowing shared cells) maximizes its physical Hückel energy at zero flux, with
no bound on the number, sizes, or separation of the triangles. -/
theorem edgeDisjoint_cores_energy (H : Finset Cell) (hB : IsBenzenoid H)
    (hp : edgeDisjointCores H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0) := by
  let W : Vertex → Vertex → ℝ := fun _ _=>1
  let r : Vertex → ℝ := fun _=>1
  have hc : coreProtected H W r := by
    intro a b s he
    exact ⟨by simp [unloadedAt,W,r],fun _=>by simp [unloadedAt,W,r]⟩
  have Hgood := good_body_of_edgeDisjoint_cores H hB hp
  have ha : (hamiltonian H θ).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H θ hθ _
  have hb : (hamiltonian H fun _ _=>0).IsHermitian := by
    rw [hamiltonian_eq_physicalAdj];exact physicalAdj_hermitian H _ (by simp) _
  have hdet (t : ℝ) (ht : 0<t) :
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖ := by
    rw [scaled_eq_physicalShift,scaled_eq_physicalShift,←unweighted_loaded_eq_physical,←unweighted_loaded_eq_physical]
    exact Hgood θ hθ W W (by simp [W]) (by simp [W]) (by simp [W])
      (by simp) r r (by simp [r]) (by simp) hc hc _ (inv_pos.mpr ht)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht,←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

open Astra2.BenzenoidOneInterior.Geometry.FluxHex in
theorem OMA.solution :
    OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro H hB _ _ _ hdis θ hθ _
  exact edgeDisjoint_cores_energy H hB hdis θ hθ
