-- Credit: @ordinarybob
import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R2

/-!
# Finiteness of planar 4-body central configurations (Hampton-Moeckel / Albouy-Kaloshin)

Proves `OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.H1`: for arbitrary positive
masses `m : Fin 4 → ℝ`, there are only finitely many planar 4-body central
configurations up to direct affine similarity.
-/

namespace Smale4


open OMA.S_wpc_smale_6_central_configurations
open Finset

/- ## Section 1: Pair indexing and normalized algebraic central configurations -/

inductive Pair4 : Type
  | p01 | p02 | p03 | p12 | p13 | p23
  deriving DecidableEq

instance : Fintype Pair4 where
  elems := {.p01, .p02, .p03, .p12, .p13, .p23}
  complete := fun x => by cases x <;> simp

def Pair4.ofFin : Fin 4 → Fin 4 → Option Pair4
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => some .p01
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => some .p02
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => some .p03
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => some .p12
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => some .p13
  | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => some .p23
  | _, _ => none

def Pair4.fst : Pair4 → Fin 4
  | .p01 => 0 | .p02 => 0 | .p03 => 0 | .p12 => 1 | .p13 => 1 | .p23 => 2

def Pair4.snd : Pair4 → Fin 4
  | .p01 => 1 | .p02 => 2 | .p03 => 3 | .p12 => 2 | .p13 => 3 | .p23 => 3

lemma Pair4.fst_ne_snd (e : Pair4) : e.fst ≠ e.snd := by
  cases e <;> decide

lemma Pair4.ofFin_symm (i j : Fin 4) : Pair4.ofFin i j = Pair4.ofFin j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma Pair4.ofFin_self (i : Fin 4) : Pair4.ofFin i i = none := by
  fin_cases i <;> rfl

lemma Pair4.ofFin_fst_snd (e : Pair4) : Pair4.ofFin e.fst e.snd = some e := by
  cases e <;> rfl

lemma Pair4.ofFin_eq_some_iff (i j : Fin 4) (e : Pair4) :
    Pair4.ofFin i j = some e ↔ (i = e.fst ∧ j = e.snd) ∨ (i = e.snd ∧ j = e.fst) := by
  fin_cases i <;> fin_cases j <;> cases e <;> decide

lemma Pair4.ofFin_ne_none {i j : Fin 4} (h : i ≠ j) : Pair4.ofFin i j ≠ none := by
  fin_cases i <;> fin_cases j <;> simp_all [Pair4.ofFin]

inductive Var4 : Type
  | z (i : Fin 4)
  | w (i : Fin 4)
  | d (e : Pair4)
  deriving DecidableEq

instance : Fintype Var4 where
  elems := (Finset.univ.image Var4.z) ∪ (Finset.univ.image Var4.w) ∪ (Finset.univ.image Var4.d)
  complete := fun x => by cases x <;> simp

lemma sum_erase_swap {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → α) :
    (∑ i : Fin 4, ∑ j ∈ univ.erase i, f i j) = ∑ i : Fin 4, ∑ j ∈ univ.erase i, f j i := by
  have hfilt : ∀ i : Fin 4, (univ : Finset (Fin 4)).erase i = univ.filter (fun j => j ≠ i) := fun i => by
    ext j; simp
  simp_rw [hfilt, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

def dVal {K : Type*} [Zero K] (dp : Pair4 → K) (i j : Fin 4) : K :=
  match Pair4.ofFin i j with
  | some e => dp e
  | none => 0

lemma dVal_symm {K : Type*} [Zero K] (dp : Pair4 → K) (i j : Fin 4) :
    dVal dp i j = dVal dp j i := by
  simp [dVal, Pair4.ofFin_symm]

lemma dVal_self {K : Type*} [Zero K] (dp : Pair4 → K) (i : Fin 4) :
    dVal dp i i = 0 := by
  simp [dVal, Pair4.ofFin_self]

lemma dVal_fst_snd {K : Type*} [Zero K] (dp : Pair4 → K) (e : Pair4) :
    dVal dp e.fst e.snd = dp e := by
  simp [dVal, Pair4.ofFin_fst_snd]

/-- Sum of `f i j` over unordered pairs equals half the sum over ordered distinct pairs. -/
lemma two_mul_sum_pair4 {K : Type*} [CommRing K] (f : Fin 4 → Fin 4 → K)
    (hsymm : ∀ i j, f i j = f j i) :
    2 * ∑ e : Pair4, f e.fst e.snd = ∑ i : Fin 4, ∑ j ∈ univ.erase i, f i j := by
  have hL : ∑ e : Pair4, f e.fst e.snd =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
    have : (univ : Finset Pair4) = {.p01, .p02, .p03, .p12, .p13, .p23} := by decide
    rw [this]
    simp [Pair4.fst, Pair4.snd, add_assoc]
  have hR : ∑ i : Fin 4, ∑ j ∈ univ.erase i, f i j =
      (f 0 1 + f 0 2 + f 0 3) + (f 1 0 + f 1 2 + f 1 3) +
      (f 2 0 + f 2 1 + f 2 3) + (f 3 0 + f 3 1 + f 3 2) := by
    rw [Fin.sum_univ_four]
    have e0 : (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    have e1 : (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
    have e2 : (univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
    have e3 : (univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
    rw [e0, e1, e2, e3]
    simp [add_assoc]
  rw [hL, hR, hsymm 1 0, hsymm 2 0, hsymm 2 1, hsymm 3 0, hsymm 3 1, hsymm 3 2]
  ring

/-- Normalized algebraic 4-body central configuration over a `ℂ`-algebra `K`. -/
structure NormSol (K : Type*) [CommRing K] [Algebra ℂ K] (m : Fin 4 → ℝ) where
  z : Fin 4 → K
  w : Fin 4 → K
  dp : Pair4 → K
  fz : ∀ i : Fin 4, z i = ∑ j ∈ univ.erase i,
    algebraMap ℂ K (m j : ℂ) * ((z i - z j) * dVal dp i j ^ 3)
  fw : ∀ i : Fin 4, w i = ∑ j ∈ univ.erase i,
    algebraMap ℂ K (m j : ℂ) * ((w i - w j) * dVal dp i j ^ 3)
  dist_eq : ∀ e : Pair4, dp e ^ 2 * (z e.fst - z e.snd) * (w e.fst - w e.snd) = 1

namespace NormSol

variable {K : Type*} [CommRing K] [Algebra ℂ K] {m : Fin 4 → ℝ}

def d (s : NormSol K m) (i j : Fin 4) : K := dVal s.dp i j

lemma d_symm (s : NormSol K m) (i j : Fin 4) : s.d i j = s.d j i := dVal_symm s.dp i j

lemma dist_eq_ij (s : NormSol K m) {i j : Fin 4} (hij : i ≠ j) :
    s.d i j ^ 2 * (s.z i - s.z j) * (s.w i - s.w j) = 1 := by
  have hne := Pair4.ofFin_ne_none hij
  cases h : Pair4.ofFin i j with
  | none => exact (hne h).elim
  | some e =>
    have he := (Pair4.ofFin_eq_some_iff i j e).mp h
    have hd : s.d i j = s.dp e := by simp [d, dVal, h]
    rw [hd]
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact s.dist_eq e
    · have h1 := s.dist_eq e
      linear_combination h1

def U (s : NormSol K m) : K :=
  ∑ e : Pair4, algebraMap ℂ K (m e.fst : ℂ) * algebraMap ℂ K (m e.snd : ℂ) * s.dp e

def I (s : NormSol K m) : K :=
  ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i * s.w i

lemma sum_m_z (s : NormSol K m) : ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i = 0 := by
  have hsum : ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i =
      ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((s.z i - s.z j) * s.d i j ^ 3) := by
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [s.fz i]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp [d, mul_assoc]
  have hanti : ∀ i j : Fin 4,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((s.z i - s.z j) * s.d i j ^ 3) +
      algebraMap ℂ K (m j : ℂ) * algebraMap ℂ K (m i : ℂ) * ((s.z j - s.z i) * s.d j i ^ 3) = 0 := by
    intro i j; rw [s.d_symm j i]; ring
  have hdouble : 2 * ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i = 0 := by
    have hswap : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
        algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((s.z i - s.z j) * s.d i j ^ 3)) =
      ∑ i : Fin 4, ∑ j ∈ univ.erase i,
        algebraMap ℂ K (m j : ℂ) * algebraMap ℂ K (m i : ℂ) * ((s.z j - s.z i) * s.d j i ^ 3) :=
      sum_erase_swap (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((s.z i - s.z j) * s.d i j ^ 3))
    calc 2 * ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i
        = (∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i) +
          (∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i) := two_mul _
      _ = (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((s.z i - s.z j) * s.d i j ^ 3)) +
          (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m j : ℂ) * algebraMap ℂ K (m i : ℂ) * ((s.z j - s.z i) * s.d j i ^ 3)) :=
          congrArg₂ (· + ·) hsum (hsum.trans hswap)
      _ = ∑ i : Fin 4, ∑ j ∈ univ.erase i, (0 : K) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            exact sum_congr rfl fun j _ => hanti i j
      _ = 0 := by simp
  have h2 : (algebraMap ℂ K (2 : ℂ)) * (∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i) = 0 := by
    simpa [map_ofNat] using hdouble
  have h2inv : algebraMap ℂ K ((2 : ℂ)⁻¹) * algebraMap ℂ K (2 : ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  calc ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.z i
      = (algebraMap ℂ K ((2 : ℂ)⁻¹) * algebraMap ℂ K (2 : ℂ)) * _ := by rw [h2inv, one_mul]
    _ = algebraMap ℂ K ((2 : ℂ)⁻¹) * (algebraMap ℂ K (2 : ℂ) * _) := by rw [mul_assoc]
    _ = 0 := by rw [h2, mul_zero]

lemma sum_m_w (s : NormSol K m) : ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * s.w i = 0 := by
  let s' : NormSol K m :=
    { z := s.w, w := s.z, dp := s.dp, fz := s.fw, fw := s.fz
      dist_eq := fun e => by have h := s.dist_eq e; linear_combination h }
  exact s'.sum_m_z

lemma U_eq_I (s : NormSol K m) : s.U = s.I := by
  have h1 : s.I = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * (s.w i * (s.z i - s.z j) * s.d i j ^ 3) := by
    unfold I
    refine sum_congr rfl fun i _ => ?_
    conv_lhs => rw [s.fz i]
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp [d]; ring
  have hswap : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * (s.w i * (s.z i - s.z j) * s.d i j ^ 3)) =
    ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((-s.w j) * (s.z i - s.z j) * s.d i j ^ 3) := by
    rw [sum_erase_swap (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * (s.w i * (s.z i - s.z j) * s.d i j ^ 3))]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [s.d_symm j i]; ring
  have h2I : 2 * s.I = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * s.d i j := by
    calc 2 * s.I = s.I + s.I := two_mul _
      _ = (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * (s.w i * (s.z i - s.z j) * s.d i j ^ 3)) +
          (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * ((-s.w j) * (s.z i - s.z j) * s.d i j ^ 3)) :=
          congrArg₂ (· + ·) h1 (h1.trans hswap)
      _ = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) *
              ((s.d i j ^ 2 * (s.z i - s.z j) * (s.w i - s.w j)) * s.d i j) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            rw [← sum_add_distrib]
            refine sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * s.d i j := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
            have hij : i ≠ j := (mem_erase.mp hj).1.symm
            rw [s.dist_eq_ij hij, one_mul]
  have h2U : 2 * s.U = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * s.d i j := by
    unfold U
    have h := two_mul_sum_pair4 (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * s.d i j)
      (fun i j => by rw [s.d_symm j i]; ring)
    simpa [d, dVal_fst_snd] using h
  have hdiff : algebraMap ℂ K (2 : ℂ) * (s.U - s.I) = 0 := by
    have : 2 * s.U = 2 * s.I := h2U.trans h2I.symm
    simpa [map_ofNat, mul_sub] using sub_eq_zero.mpr this
  have h2inv : algebraMap ℂ K ((2 : ℂ)⁻¹) * algebraMap ℂ K (2 : ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hsub0 : s.U - s.I = 0 := by
    calc s.U - s.I = (algebraMap ℂ K ((2 : ℂ)⁻¹) * algebraMap ℂ K (2 : ℂ)) * (s.U - s.I) := by
            rw [h2inv, one_mul]
      _ = algebraMap ℂ K ((2 : ℂ)⁻¹) * (algebraMap ℂ K (2 : ℂ) * (s.U - s.I)) := by rw [mul_assoc]
      _ = 0 := by rw [hdiff, mul_zero]
  exact sub_eq_zero.mp hsub0

end NormSol

/- ## Section 2: Physical normalization and the physical lower bound `M * U^3 ≥ e2^3` -/

def totalMass (m : Fin 4 → ℝ) : ℝ := ∑ i : Fin 4, m i

def pairMassSum (m : Fin 4 → ℝ) : ℝ := ∑ e : Pair4, m e.fst * m e.snd

lemma totalMass_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) : 0 < totalMass m :=
  sum_pos (fun i _ => hm i) ⟨0, mem_univ 0⟩

lemma pairMassSum_pos {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) : 0 < pairMassSum m :=
  sum_pos (fun e _ => mul_pos (hm e.fst) (hm e.snd)) ⟨Pair4.p01, mem_univ Pair4.p01⟩

lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm]

lemma complex_star_mul (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star]

/-- Elementary 1-line real lower bound for physical normalized 4-body central configurations:
`M * U^3 ≥ e2^3`. -/
lemma physical_U_lower_bound {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    (p : Fin 4 → ℂ) (hinj : Function.Injective p)
    (hcm : ∑ i : Fin 4, m i • p i = 0)
    (hUI : ∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖ =
      ∑ i : Fin 4, m i * ‖p i‖ ^ 2) :
    pairMassSum m ^ 3 ≤ totalMass m * (∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖) ^ 3 := by
  set M := totalMass m
  set e2 := pairMassSum m
  set U := ∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖
  have hM : 0 < M := totalMass_pos hm
  have hU_pos : 0 < U := by
    refine sum_pos (fun e _ => div_pos (mul_pos (hm e.fst) (hm e.snd)) ?_) ⟨Pair4.p01, mem_univ Pair4.p01⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne e.fst_ne_snd))
  -- Lagrange identity: ∑_{i < j} m_i m_j ‖p_i - p_j‖^2 = M * ∑_i m_i ‖p_i‖^2 = M * U
  have hLag : ∑ e : Pair4, m e.fst * m e.snd * ‖p e.fst - p e.snd‖ ^ 2 = M * U := by
    have h2L := two_mul_sum_pair4 (fun i j => m i * m j * ‖p i - p j‖ ^ 2)
      (fun i j => by rw [norm_sub_rev]; ring)
    have hcmRe : ∑ i : Fin 4, m i * (p i).re = 0 := by
      have := congrArg Complex.re hcm
      simpa [Complex.re_sum, Complex.real_smul] using this
    have hcmIm : ∑ i : Fin 4, m i * (p i).im = 0 := by
      have := congrArg Complex.im hcm
      simpa [Complex.im_sum, Complex.real_smul] using this
    have hnormSq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsum_all : ∑ i : Fin 4, ∑ j ∈ univ.erase i, m i * m j * ‖p i - p j‖ ^ 2 =
        ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * ‖p i - p j‖ ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← add_sum_erase _ _ (mem_univ i)]
      simp
    have hexpand : ∑ i : Fin 4, ∑ j : Fin 4, m i * m j * ‖p i - p j‖ ^ 2 =
        2 * M * ∑ i : Fin 4, m i * ‖p i‖ ^ 2 := by
      have hterm : ∀ i j : Fin 4, m i * m j * ‖p i - p j‖ ^ 2 =
          (m j * (m i * ‖p i‖ ^ 2) + m i * (m j * ‖p j‖ ^ 2)) -
          (2 * ((m i * (p i).re) * (m j * (p j).re)) + 2 * ((m i * (p i).im) * (m j * (p j).im))) := by
        intro i j
        rw [hnormSq (p i - p j), hnormSq (p i), hnormSq (p j)]
        simp only [Complex.sub_re, Complex.sub_im]
        ring
      have h1 : ∑ i : Fin 4, ∑ j : Fin 4, m j * (m i * ‖p i‖ ^ 2) =
          M * ∑ i : Fin 4, m i * ‖p i‖ ^ 2 := by
        simp_rw [← sum_mul]; rw [← mul_sum]; rfl
      have h2 : ∑ i : Fin 4, ∑ j : Fin 4, m i * (m j * ‖p j‖ ^ 2) =
          M * ∑ j : Fin 4, m j * ‖p j‖ ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul]; rfl
      have h3 : ∑ i : Fin 4, ∑ j : Fin 4, 2 * ((m i * (p i).re) * (m j * (p j).re)) = 0 := by
        have hinner : ∀ i : Fin 4, ∑ j : Fin 4, 2 * ((m i * (p i).re) * (m j * (p j).re)) = 0 := fun i => by
          rw [← mul_sum, ← mul_sum, hcmRe, mul_zero, mul_zero]
        simp_rw [hinner, sum_const_zero]
      have h4 : ∑ i : Fin 4, ∑ j : Fin 4, 2 * ((m i * (p i).im) * (m j * (p j).im)) = 0 := by
        have hinner : ∀ i : Fin 4, ∑ j : Fin 4, 2 * ((m i * (p i).im) * (m j * (p j).im)) = 0 := fun i => by
          rw [← mul_sum, ← mul_sum, hcmIm, mul_zero, mul_zero]
        simp_rw [hinner, sum_const_zero]
      simp_rw [hterm, sum_sub_distrib, sum_add_distrib]
      rw [h1, h2, h3, h4]
      ring
    have h2LU : 2 * ∑ e : Pair4, m e.fst * m e.snd * ‖p e.fst - p e.snd‖ ^ 2 = 2 * (M * U) := by
      rw [h2L, hsum_all, hexpand, ← hUI]; ring
    linarith
  -- Pointwise cubic AM-GM: for c = M^(1/3), 2 c^3 / r + r^2 ≥ 3 c^2
  set c := Real.rpow M (1 / 3 : ℝ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hM _
  have hc3 : c ^ 3 = M := by
    calc c ^ (3 : ℕ) = Real.rpow c ((3 : ℕ) : ℝ) := (Real.rpow_natCast c 3).symm
      _ = Real.rpow M ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hM.le (1 / 3 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = Real.rpow M 1 := by norm_num
      _ = M := Real.rpow_one M
  have hpt : ∀ e : Pair4,
      3 * c ^ 2 * (m e.fst * m e.snd) ≤
        2 * c ^ 3 * (m e.fst * m e.snd / ‖p e.fst - p e.snd‖) +
        m e.fst * m e.snd * ‖p e.fst - p e.snd‖ ^ 2 := by
    intro e
    set r := ‖p e.fst - p e.snd‖
    have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne e.fst_ne_snd))
    have hmm : 0 < m e.fst * m e.snd := mul_pos (hm e.fst) (hm e.snd)
    have hpoly : 0 ≤ (r - c) ^ 2 * (r + 2 * c) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    have hstep : 3 * c ^ 2 ≤ 2 * c ^ 3 / r + r ^ 2 := by
      have h1 : 3 * c ^ 2 * r ≤ 2 * c ^ 3 + r ^ 2 * r := by nlinarith only [hpoly]
      have hdiv : (2 * c ^ 3 / r + r ^ 2) * r = 2 * c ^ 3 + r ^ 2 * r := by
        field_simp [hr.ne']
      nlinarith only [h1, hdiv, hr]
    have hmul_step := mul_le_mul_of_nonneg_left hstep hmm.le
    have heq_rhs : m e.fst * m e.snd * (2 * c ^ 3 / r + r ^ 2) =
        2 * c ^ 3 * (m e.fst * m e.snd / r) + m e.fst * m e.snd * r ^ 2 := by ring
    linarith only [hmul_step, heq_rhs]
  have hsum_ineq := sum_le_sum (s := (univ : Finset Pair4)) (fun e _ => hpt e)
  simp only [← mul_sum, sum_add_distrib] at hsum_ineq
  change 3 * c ^ 2 * e2 ≤ 2 * c ^ 3 * U + ∑ e : Pair4, m e.fst * m e.snd * ‖p e.fst - p e.snd‖ ^ 2 at hsum_ineq
  rw [hLag, hc3] at hsum_ineq
  have hlin : c ^ 2 * e2 ≤ M * U := by linarith
  have hc2e2 : 0 ≤ c ^ 2 * e2 := mul_nonneg (sq_nonneg c) (pairMassSum_pos hm).le
  have hpow : (c ^ 2 * e2) ^ 3 ≤ (M * U) ^ 3 :=
    pow_le_pow_left₀ hc2e2 hlin 3
  have hcalc : (c ^ 2 * e2) ^ 3 = M ^ 2 * e2 ^ 3 := by
    have : (c ^ 2) ^ 3 = (c ^ 3) ^ 2 := by ring
    rw [mul_pow, this, hc3]
  rw [hcalc, mul_pow] at hpow
  nlinarith only [hpow, pow_pos hM 2]

/-- Every physical 4-body central configuration is directly similar to a normalized physical
solution in `ℂ` with `z 1 - z 0 = w 1 - w 0`, `U > 0`, and `M * U^3 ≥ e2^3`. -/
lemma exists_physical_normSol {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin 4 → ℂ} (hq : IsCentralConfiguration m q) :
    ∃ (a b : ℂ), a ≠ 0 ∧
      ∃ (s : NormSol ℂ m),
        s.z 1 - s.z 0 = s.w 1 - s.w 0 ∧
        (∀ i, q i = a * s.z i + b) ∧
        (∃ uR : ℝ, 0 < uR ∧ s.U = (uR : ℂ) ∧ pairMassSum m ^ 3 ≤ totalMass m * uR ^ 3) := by
  obtain ⟨hinj, l, hl⟩ := hq
  set c := centreOfMass m q
  set q' : Fin 4 → ℂ := fun i => q i - c
  have hM : 0 < totalMass m := totalMass_pos hm
  have hcm' : ∑ i : Fin 4, m i • q' i = 0 := by
    simp only [q', smul_sub, sum_sub_distrib, ← sum_smul, c, centreOfMass]
    change ∑ x : Fin 4, m x • q x - (totalMass m) • ((totalMass m)⁻¹ • ∑ k : Fin 4, m k • q k) = 0
    rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul, sub_self]
  have hinj' : Function.Injective q' := fun i j h => hinj (sub_left_inj.mp h)
  have hl' : ∀ i : Fin 4,
      ∑ j ∈ univ.erase i, (m j / ‖q' j - q' i‖ ^ 3) • (q' j - q' i) = l • q' i := by
    intro i
    have hdiff : ∀ j, q' j - q' i = q j - q i := fun j => by simp [q']
    simpa [hdiff] using hl i
  -- Dot with m_i * star (q' i) to prove l < 0
  have hI'_pos : 0 < ∑ i : Fin 4, m i * ‖q' i‖ ^ 2 := by
    have h01 : q' 0 ≠ 0 ∨ q' 1 ≠ 0 := by
      by_contra h; push Not at h
      exact absurd (hinj' (h.1.trans h.2.symm)) (by decide)
    rcases h01 with h0 | h1
    · exact sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
        ⟨0, mem_univ 0, mul_pos (hm 0) (sq_pos_of_pos (norm_pos_iff.mpr h0))⟩
    · exact sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
        ⟨1, mem_univ 1, mul_pos (hm 1) (sq_pos_of_pos (norm_pos_iff.mpr h1))⟩
  have hU'_pos : 0 < ∑ e : Pair4, m e.fst * m e.snd / ‖q' e.fst - q' e.snd‖ :=
    sum_pos (fun e _ => div_pos (mul_pos (hm e.fst) (hm e.snd))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj'.ne e.fst_ne_snd)))) ⟨Pair4.p01, mem_univ Pair4.p01⟩
  have h_l_eq : -(∑ e : Pair4, m e.fst * m e.snd / ‖q' e.fst - q' e.snd‖) =
      l * ∑ i : Fin 4, m i * ‖q' i‖ ^ 2 := by
    have hC : ∑ i : Fin 4, (m i : ℂ) * star (q' i) * (l • q' i) =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' i) * (q' j - q' i)) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← hl' i, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
      ring
    have hLHS : (∑ i : Fin 4, (m i : ℂ) * star (q' i) * (l • q' i)).re =
        l * ∑ i : Fin 4, m i * ‖q' i‖ ^ 2 := by
      rw [Complex.re_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hmul : (m i : ℂ) * star (q' i) * (l • q' i) =
          ((l * m i * ‖q' i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.real_smul]
        calc (m i : ℂ) * star (q' i) * ((l : ℂ) * q' i)
            = (l : ℂ) * (m i : ℂ) * (star (q' i) * q' i) := by ring
          _ = ((l * m i * ‖q' i‖ ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul]; push_cast; ring
      rw [hmul, Complex.ofReal_re]; ring
    have h2R : 2 * (∑ i : Fin 4, ∑ j ∈ univ.erase i,
          (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' i) * (q' j - q' i))) =
        -(∑ i : Fin 4, ∑ j ∈ univ.erase i,
          ((m i * m j / ‖q' i - q' j‖ : ℝ) : ℂ)) := by
      have hsw : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' i) * (q' j - q' i))) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' j) * (q' i - q' j)) := by
        rw [sum_erase_swap (fun i j => (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' i) * (q' j - q' i)))]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [norm_sub_rev (q' i) (q' j)]; ring
      calc 2 * _ = (∑ i : Fin 4, ∑ j ∈ univ.erase i,
              (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' i) * (q' j - q' i))) +
            (∑ i : Fin 4, ∑ j ∈ univ.erase i,
              (m i : ℂ) * (m j : ℂ) * ((‖q' j - q' i‖ ^ 3 : ℝ)⁻¹ : ℂ) * (star (q' j) * (q' i - q' j))) := by
              rw [two_mul]; exact congrArg (_ + ·) hsw
        _ = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
              -((m i * m j / ‖q' i - q' j‖ : ℝ) : ℂ) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              rw [← sum_add_distrib]
              refine sum_congr rfl fun j hj => ?_
              have hne : ‖q' i - q' j‖ ≠ 0 :=
                norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj'.ne (mem_erase.mp hj).1.symm))
              have hst : star (q' i - q' j) * (q' i - q' j) = ((‖q' i - q' j‖ ^ 2 : ℝ) : ℂ) :=
                complex_star_mul (q' i - q' j)
              have hcomb : star (q' i) * (q' j - q' i) + star (q' j) * (q' i - q' j) =
                  -(star (q' i - q' j) * (q' i - q' j)) := by
                simp only [Complex.star_def, map_sub]; ring
              have hneC : (‖q' i - q' j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
              rw [← mul_add, hcomb, hst, norm_sub_rev (q' j) (q' i)]
              push_cast
              field_simp [hneC]
        _ = -(∑ i : Fin 4, ∑ j ∈ univ.erase i, ((m i * m j / ‖q' i - q' j‖ : ℝ) : ℂ)) := by
              simp [sum_neg_distrib]
    have hRe := congrArg Complex.re (congrArg (2 * ·) hC)
    rw [h2R] at hRe
    have h2L : (2 * ∑ i : Fin 4, (m i : ℂ) * star (q' i) * (l • q' i)).re =
        2 * (l * ∑ i : Fin 4, m i * ‖q' i‖ ^ 2) := by
      have : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul, hLHS]
    rw [h2L] at hRe
    have h2U := two_mul_sum_pair4 (fun i j => m i * m j / ‖q' i - q' j‖)
      (fun i j => by rw [norm_sub_rev]; ring)
    have hRre : (-(∑ i : Fin 4, ∑ j ∈ univ.erase i, ((m i * m j / ‖q' i - q' j‖ : ℝ) : ℂ))).re =
        -(2 * ∑ e : Pair4, m e.fst * m e.snd / ‖q' e.fst - q' e.snd‖) := by
      rw [Complex.neg_re, Complex.re_sum]
      simp_rw [Complex.re_sum, Complex.ofReal_re]
      rw [h2U]
    rw [hRre] at hRe
    linarith
  have hl_neg : l < 0 := by nlinarith only [h_l_eq, hI'_pos, hU'_pos]
  -- Scale by lam = (-l)^(1/3) and rotate so p 1 - p 0 ∈ ℝ_{>0}
  set lam := Real.rpow (-l) (1 / 3 : ℝ)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (by linarith) _
  have hlam3 : lam ^ 3 = -l := by
    calc lam ^ (3 : ℕ) = Real.rpow lam ((3 : ℕ) : ℝ) := (Real.rpow_natCast lam 3).symm
      _ = Real.rpow (-l) ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
          (Real.rpow_mul (by linarith) (1 / 3 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = Real.rpow (-l) 1 := by norm_num
      _ = -l := Real.rpow_one (-l)
  have h10_ne : q' 1 - q' 0 ≠ 0 := sub_ne_zero.mpr (hinj'.ne (by decide))
  have h10_norm : ‖q' 1 - q' 0‖ ≠ 0 := norm_ne_zero_iff.mpr h10_ne
  set rot : ℂ := star (q' 1 - q' 0) / (‖q' 1 - q' 0‖ : ℂ)
  have hrot_norm : ‖rot‖ = 1 := by
    rw [show rot = star (q' 1 - q' 0) / (‖q' 1 - q' 0‖ : ℂ) from rfl, norm_div, norm_star,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr h10_ne), div_self h10_norm]
  have hrot_ne : rot ≠ 0 := by
    intro h; rw [h, norm_zero] at hrot_norm; norm_num at hrot_norm
  set p : Fin 4 → ℂ := fun i => rot * ((lam : ℂ) * q' i)
  have hp_norm_diff : ∀ i j, ‖p i - p j‖ = lam * ‖q' i - q' j‖ := by
    intro i j
    have : p i - p j = rot * ((lam : ℂ) * (q' i - q' j)) := by simp [p]; ring
    rw [this, norm_mul, hrot_norm, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlam_pos]
  have hp_inj : Function.Injective p := by
    intro i j h
    apply hinj'
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    exact mul_left_cancel₀ hlamC (mul_left_cancel₀ hrot_ne h)
  have hp_cm : ∑ i : Fin 4, m i • p i = 0 := by
    have : ∑ i : Fin 4, m i • p i = rot * ((lam : ℂ) * ∑ i : Fin 4, m i • q' i) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [p, Complex.real_smul]; ring
    rw [this, hcm', mul_zero, mul_zero]
  have hp_fz : ∀ i : Fin 4,
      p i = ∑ j ∈ univ.erase i, (m j : ℂ) * ((p i - p j) * ((‖p i - p j‖⁻¹ : ℝ) : ℂ) ^ 3) := by
    intro i
    have h1 := congrArg (fun z : ℂ => rot * ((lam : ℂ) * z)) (hl' i)
    simp only [mul_sum] at h1
    have hRHS : rot * ((lam : ℂ) * (l • q' i)) = (-l : ℂ) * (-(p i)) := by
      simp only [p, Complex.real_smul]; ring
    have hLHS : (∑ j ∈ univ.erase i, rot * ((lam : ℂ) * ((m j / ‖q' j - q' i‖ ^ 3) • (q' j - q' i)))) =
        (-l : ℂ) * -(∑ j ∈ univ.erase i, (m j : ℂ) * ((p i - p j) * ((‖p i - p j‖⁻¹ : ℝ) : ℂ) ^ 3)) := by
      rw [mul_neg, mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hne : ‖q' i - q' j‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj'.ne (mem_erase.mp hj).1.symm))
      have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
      rw [norm_sub_rev (q' j) (q' i), hp_norm_diff i j]
      simp only [p, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
        Complex.ofReal_mul]
      have hlam3C : (lam : ℂ) ^ 3 = (-l : ℂ) := by exact_mod_cast hlam3
      rw [← hlam3C]
      have hneC : (‖q' i - q' j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      field_simp [hneC, hlamC]
      ring
    rw [hLHS, hRHS] at h1
    have hnl : (-l : ℂ) ≠ 0 := by
      have : (-l : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    exact neg_injective (mul_left_cancel₀ hnl h1.symm)
  let dp : Pair4 → ℂ := fun e => ((‖p e.fst - p e.snd‖⁻¹ : ℝ) : ℂ)
  have hdVal_eq : ∀ i j : Fin 4, i ≠ j → dVal dp i j = ((‖p i - p j‖⁻¹ : ℝ) : ℂ) := by
    intro i j hij
    cases h : Pair4.ofFin i j with
    | none => exact (Pair4.ofFin_ne_none hij h).elim
    | some e =>
      have he := (Pair4.ofFin_eq_some_iff i j e).mp h
      simp only [dVal, h, dp]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [norm_sub_rev]
  let sol : NormSol ℂ m :=
    { z := p
      w := fun i => star (p i)
      dp := dp
      fz := fun i => (hp_fz i).trans (sum_congr rfl fun j hj => by
        rw [hdVal_eq i j (mem_erase.mp hj).1.symm]
        simp only [Algebra.algebraMap_self, RingHom.id_apply])
      fw := fun i => by
        have h := congrArg star (hp_fz i)
        simp only [star_sum, star_mul', star_sub, star_pow] at h
        refine h.trans (sum_congr rfl fun j hj => ?_)
        rw [hdVal_eq i j (mem_erase.mp hj).1.symm]
        have hm_st : star (m j : ℂ) = (m j : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
        have hd_st : star ((‖p i - p j‖⁻¹ : ℝ) : ℂ) = ((‖p i - p j‖⁻¹ : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, hm_st, hd_st]
      dist_eq := fun e => by
        have hne : ‖p e.fst - p e.snd‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp_inj.ne e.fst_ne_snd))
        have hst : (p e.fst - p e.snd) * (star (p e.fst) - star (p e.snd)) =
            ((‖p e.fst - p e.snd‖ ^ 2 : ℝ) : ℂ) := by
          rw [← star_sub, complex_mul_star]
        calc dp e ^ 2 * (p e.fst - p e.snd) * (star (p e.fst) - star (p e.snd))
            = dp e ^ 2 * ((p e.fst - p e.snd) * (star (p e.fst) - star (p e.snd))) := by ring
          _ = (((‖p e.fst - p e.snd‖⁻¹ : ℝ) ^ 2 * ‖p e.fst - p e.snd‖ ^ 2 : ℝ) : ℂ) := by
              rw [hst]; simp [dp]
          _ = 1 := by
              have : (‖p e.fst - p e.snd‖⁻¹ : ℝ) ^ 2 * ‖p e.fst - p e.snd‖ ^ 2 = 1 := by
                field_simp [hne]
              rw [this]; norm_num }
  have hgauge : sol.z 1 - sol.z 0 = sol.w 1 - sol.w 0 := by
    have hreal : p 1 - p 0 = ((lam * ‖q' 1 - q' 0‖ : ℝ) : ℂ) := by
      have : p 1 - p 0 = (lam : ℂ) * (star (q' 1 - q' 0) * (q' 1 - q' 0) / (‖q' 1 - q' 0‖ : ℂ)) := by
        simp only [p, rot]; ring
      rw [this, complex_star_mul]
      have hneC : (‖q' 1 - q' 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h10_norm
      push_cast; field_simp [hneC]
    change p 1 - p 0 = star (p 1) - star (p 0)
    rw [← star_sub, hreal, Complex.star_def, Complex.conj_ofReal]
  have hUI_real : ∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖ =
      ∑ i : Fin 4, m i * ‖p i‖ ^ 2 := by
    have hC := congrArg Complex.re sol.U_eq_I
    have hUre : sol.U.re = ∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖ := by
      unfold NormSol.U
      rw [Complex.re_sum]
      refine sum_congr rfl fun e _ => ?_
      have : algebraMap ℂ ℂ (m e.fst : ℂ) * algebraMap ℂ ℂ (m e.snd : ℂ) * dp e =
          ((m e.fst * m e.snd / ‖p e.fst - p e.snd‖ : ℝ) : ℂ) := by
        simp [dp, div_eq_mul_inv]
      simpa using congrArg Complex.re this
    have hIre : sol.I.re = ∑ i : Fin 4, m i * ‖p i‖ ^ 2 := by
      unfold NormSol.I
      rw [Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      have hterm : algebraMap ℂ ℂ (m i : ℂ) * sol.z i * sol.w i = ((m i * ‖p i‖ ^ 2 : ℝ) : ℂ) := by
        change (m i : ℂ) * p i * star (p i) = _
        rw [mul_assoc, complex_mul_star]; push_cast; ring
      rw [hterm, Complex.ofReal_re]
    rw [← hUre, ← hIre, hC]
  set uR := ∑ e : Pair4, m e.fst * m e.snd / ‖p e.fst - p e.snd‖
  have huR_pos : 0 < uR := sum_pos (fun e _ => div_pos (mul_pos (hm e.fst) (hm e.snd))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_inj.ne e.fst_ne_snd)))) ⟨Pair4.p01, mem_univ Pair4.p01⟩
  have huR_eq : sol.U = (uR : ℂ) := by
    unfold NormSol.U
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, sol, dp, div_eq_mul_inv,
      Complex.ofReal_mul, Complex.ofReal_inv]
  have hlb := physical_U_lower_bound hm p hp_inj hp_cm hUI_real
  refine ⟨(rot * (lam : ℂ))⁻¹, c, inv_ne_zero (mul_ne_zero hrot_ne (Complex.ofReal_ne_zero.mpr hlam_pos.ne')),
    sol, hgauge, ?_, ⟨uR, huR_pos, huR_eq, hlb⟩⟩
  intro i
  have hne : rot * (lam : ℂ) ≠ 0 := mul_ne_zero hrot_ne (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  change q i = (rot * (lam : ℂ))⁻¹ * (rot * ((lam : ℂ) * (q i - c))) + c
  calc q i = 1 * (q i - c) + c := by ring
    _ = ((rot * (lam : ℂ))⁻¹ * (rot * (lam : ℂ))) * (q i - c) + c := by rw [inv_mul_cancel₀ hne]
    _ = (rot * (lam : ℂ))⁻¹ * (rot * ((lam : ℂ) * (q i - c))) + c := by ring

/- ## Section 3: Elementary derivation extension for finitely generated fields over `ℂ` -/

/-- Apply a derivation `D : F → F` to the coefficients of a polynomial in `F[X]`. -/
noncomputable def derivPoly {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (p : Polynomial F) : Polynomial F :=
  ∑ n ∈ p.support, Polynomial.monomial n (D (p.coeff n))

lemma derivPoly_coeff {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (p : Polynomial F) (n : ℕ) : (derivPoly D p).coeff n = D (p.coeff n) := by
  classical
  simp only [derivPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h0 : p.coeff n = 0 := not_not.mp (mt Polynomial.mem_support_iff.mpr h)
    rw [h0, map_zero]

lemma derivPoly_add {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (p q : Polynomial F) : derivPoly D (p + q) = derivPoly D p + derivPoly D q := by
  ext n; simp [derivPoly_coeff]

lemma derivPoly_C {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) (a : F) :
    derivPoly D (Polynomial.C a) = Polynomial.C (D a) := by
  ext n; rcases n with _ | n <;> simp [derivPoly_coeff]

lemma derivPoly_X {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) :
    derivPoly D Polynomial.X = 0 := by
  ext n
  rw [derivPoly_coeff, Polynomial.coeff_zero, Polynomial.coeff_X]
  split_ifs <;> simp [D.map_one_eq_zero]

lemma derivPoly_mul {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F)
    (p q : Polynomial F) :
    derivPoly D (p * q) = derivPoly D p * q + p * derivPoly D q := by
  ext n
  rw [derivPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Polynomial.coeff_mul, map_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [derivPoly_coeff, derivPoly_coeff, D.leibniz]
  simp only [smul_eq_mul]; ring

lemma derivPoly_C_algebraMap {F : Type*} [Field F] [Algebra ℂ F] (D : Derivation ℂ F F) (c : ℂ) :
    derivPoly D (Polynomial.C (algebraMap ℂ F c)) = 0 := by
  rw [derivPoly_C, D.map_algebraMap, map_zero]

/-- Extend a `ℂ`-derivation on an intermediate field `F` of `K/ℂ` to `F⟮α⟯`. -/
lemma extend_derivation_simple {K : Type*} [Field K] [Algebra ℂ K]
    (F : IntermediateField ℂ K) (D : Derivation ℂ F F) (α : K) :
    ∃ D' : Derivation ℂ (IntermediateField.adjoin ℂ ((F : Set K) ∪ {α}))
      (IntermediateField.adjoin ℂ ((F : Set K) ∪ {α})),
      ∀ x : F, (D' ⟨x.1, IntermediateField.subset_adjoin _ _ (Or.inl x.2)⟩ : K) = (D x : K) := by
  classical
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ ((F : Set K) ∪ {α})
  have hFE : F ≤ E := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  let ι : F →ₐ[ℂ] E := Subalgebra.inclusion hFE
  have hαE : α ∈ E := IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  let αE : E := ⟨α, hαE⟩
  -- Every element of E is a ratio of two polynomials in α over F
  let ev : Polynomial F →ₐ[ℂ] E :=
    { toRingHom := Polynomial.eval₂RingHom ι.toRingHom αE
      commutes' := fun c => by
        change Polynomial.eval₂ ι.toRingHom αE (Polynomial.C (algebraMap ℂ F c)) = algebraMap ℂ E c
        simp [ι] }
  have hev_C : ∀ a : F, ev (Polynomial.C a) = ι a := fun a => by simp [ev]
  have hev_X : ev Polynomial.X = αE := by simp [ev]
  have hev_mem : ∀ x : E, ∃ p q : Polynomial F, ev q ≠ 0 ∧ x = ev p / ev q := by
    let S : IntermediateField ℂ K :=
      { carrier := {y : K | ∃ p q : Polynomial F, ev q ≠ 0 ∧ y = ((ev p / ev q : E) : K)}
        mul_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * p2, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
          have hE : (ev p1 / ev q1) * (ev p2 / ev q2) = ev (p1 * p2) / ev (q1 * q2) := by
            rw [map_mul, map_mul]; field_simp [hq1, hq2]
          exact congrArg Subtype.val hE
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * q2 + p2 * q1, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
          have hE : ev p1 / ev q1 + ev p2 / ev q2 = ev (p1 * q2 + p2 * q1) / ev (q1 * q2) := by
            rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1, hq2]
          exact congrArg Subtype.val hE
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : ev p = 0
          · refine ⟨0, 1, by simp, ?_⟩
            rw [hp, zero_div]; simp
          · refine ⟨q, p, hp, ?_⟩
            push_cast; rw [inv_div]
        algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap ℂ F c), 1, by simp, by
          rw [hev_C, map_one, div_one]; rfl⟩ }
    have hES : E ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro y (hy | rfl)
      · exact ⟨Polynomial.C ⟨y, hy⟩, 1, by simp, by rw [hev_C, map_one, div_one]; rfl⟩
      · exact ⟨Polynomial.X, 1, by simp, by rw [hev_X, map_one, div_one]⟩
    intro x
    obtain ⟨p, q, hq, hx⟩ := hES x.2
    exact ⟨p, q, hq, Subtype.ext hx⟩
  -- Choose dα ∈ E: 0 if α is transcendental over F, else -(D_poly f)(α)/f'(α)
  let : Algebra F E := ι.toRingHom.toAlgebra
  have hev_aeval : ∀ p : Polynomial F, ev p = Polynomial.aeval αE p := fun _ => rfl
  have exists_dα : ∃ dα : E, ∀ p : Polynomial F, ev p = 0 →
      ev (derivPoly D p) + ev p.derivative * dα = 0 := by
    by_cases halg : IsIntegral F αE
    · let f := minpoly F αE
      have hf_irr : Irreducible f := minpoly.irreducible halg
      have hf_root : ev f = 0 := by rw [hev_aeval]; exact minpoly.aeval F αE
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
      have hf_sep : f.Separable := hf_irr.separable
      have hf'_ne : ev f.derivative ≠ 0 := by
        intro h0
        have hdvd : f ∣ f.derivative := by
          rw [hev_aeval] at h0
          exact minpoly.dvd F αE h0
        have hdeg : f.derivative.natDegree < f.natDegree := by
          have hpos : 0 < f.natDegree := minpoly.natDegree_pos halg
          exact Polynomial.natDegree_derivative_lt (by omega)
        have hf'_zero : f.derivative = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
        have hcop := hf_sep
        rw [Polynomial.Separable, hf'_zero, isCoprime_zero_right] at hcop
        exact hf_irr.not_isUnit hcop
      refine ⟨-(ev (derivPoly D f)) / ev f.derivative, fun p hp => ?_⟩
      have hdvd : f ∣ p := by rw [hev_aeval] at hp; exact minpoly.dvd F αE hp
      obtain ⟨r, rfl⟩ := hdvd
      rw [derivPoly_mul, Polynomial.derivative_mul, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul, hf_root]
      field_simp [hf'_ne]
      ring
    · refine ⟨0, fun p hp => ?_⟩
      have hp0 : p = 0 := by
        by_contra hne
        apply halg
        refine ⟨p * Polynomial.C p.leadingCoeff⁻¹, Polynomial.monic_mul_leadingCoeff_inv hne, ?_⟩
        rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def, ← hev_aeval, hp, zero_mul]
      subst hp0
      simp [derivPoly]
  obtain ⟨dα, hdα⟩ := exists_dα
  let δ : Polynomial F → E := fun p => ev (derivPoly D p) + ev p.derivative * dα
  have hδ_zero : ∀ p, ev p = 0 → δ p = 0 := hdα
  have hδ_add : ∀ p q, δ (p + q) = δ p + δ q := fun p q => by
    simp only [δ, derivPoly_add, map_add]; ring
  have hδ_mul : ∀ p q, δ (p * q) = δ p * ev q + ev p * δ q := fun p q => by
    simp only [δ, derivPoly_mul, Polynomial.derivative_mul, map_add, map_mul]; ring
  have hδ_C : ∀ a : F, δ (Polynomial.C a) = ι (D a) := fun a => by
    simp [δ, derivPoly_C, hev_C]
  -- Well-defined extension to ratios ev p / ev q
  have hratio_eq : ∀ p1 q1 p2 q2 : Polynomial F, ev q1 ≠ 0 → ev q2 ≠ 0 →
      ev p1 / ev q1 = ev p2 / ev q2 →
      (δ p1 * ev q1 - ev p1 * δ q1) / ev q1 ^ 2 = (δ p2 * ev q2 - ev p2 * δ q2) / ev q2 ^ 2 := by
    intro p1 q1 p2 q2 hq1 hq2 heq
    have hcross : ev (p1 * q2 - p2 * q1) = 0 := by
      rw [map_sub, map_mul, map_mul, sub_eq_zero]
      have := (div_eq_div_iff hq1 hq2).mp heq
      exact this
    have h0 := hδ_zero (p1 * q2 - p2 * q1) hcross
    have hsub : δ (p1 * q2 - p2 * q1) = δ (p1 * q2) - δ (p2 * q1) := by
      have : p1 * q2 - p2 * q1 + p2 * q1 = p1 * q2 := sub_add_cancel _ _
      have := congrArg δ this
      rw [hδ_add] at this
      exact eq_sub_of_add_eq this
    rw [hsub, hδ_mul, hδ_mul] at h0
    have hcross' : ev p1 * ev q2 = ev p2 * ev q1 := (div_eq_div_iff hq1 hq2).mp heq
    field_simp [hq1, hq2]
    linear_combination ev q1 * ev q2 * h0 - (δ q1 * ev q2 + ev q1 * δ q2) * hcross'
  let fn : E → E := fun x =>
    let p := Classical.choose (hev_mem x)
    let q := Classical.choose (Classical.choose_spec (hev_mem x))
    (δ p * ev q - ev p * δ q) / ev q ^ 2
  have hfn_eq : ∀ (x : E) (p q : Polynomial F), ev q ≠ 0 → x = ev p / ev q →
      fn x = (δ p * ev q - ev p * δ q) / ev q ^ 2 := by
    intro x p q hq hx
    have hspec := Classical.choose_spec (Classical.choose_spec (hev_mem x))
    exact hratio_eq _ _ p q hspec.1 hq (hspec.2.symm.trans hx)
  have hfn_add : ∀ x y : E, fn (x + y) = fn x + fn y := by
    intro x y
    obtain ⟨p1, q1, hq1, rfl⟩ := hev_mem x
    obtain ⟨p2, q2, hq2, rfl⟩ := hev_mem y
    have hq12 : ev (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
    have hxy : ev p1 / ev q1 + ev p2 / ev q2 = ev (p1 * q2 + p2 * q1) / ev (q1 * q2) := by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1, hq2]
    rw [hfn_eq _ (p1 * q2 + p2 * q1) (q1 * q2) hq12 hxy,
      hfn_eq _ p1 q1 hq1 rfl, hfn_eq _ p2 q2 hq2 rfl,
      hδ_add, hδ_mul, hδ_mul, hδ_mul, map_add, map_mul, map_mul, map_mul]
    field_simp [hq1, hq2]; ring
  have hfn_mul : ∀ x y : E, fn (x * y) = x * fn y + y * fn x := by
    intro x y
    obtain ⟨p1, q1, hq1, rfl⟩ := hev_mem x
    obtain ⟨p2, q2, hq2, rfl⟩ := hev_mem y
    have hq12 : ev (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
    have hxy : (ev p1 / ev q1) * (ev p2 / ev q2) = ev (p1 * p2) / ev (q1 * q2) := by
      rw [map_mul, map_mul]; ring
    rw [hfn_eq _ (p1 * p2) (q1 * q2) hq12 hxy,
      hfn_eq _ p1 q1 hq1 rfl, hfn_eq _ p2 q2 hq2 rfl,
      hδ_mul, hδ_mul, map_mul, map_mul]
    field_simp [hq1, hq2]; ring
  have hfn_ι : ∀ a : F, fn (ι a) = ι (D a) := by
    intro a
    rw [hfn_eq (ι a) (Polynomial.C a) 1 (by simp) (by simp [hev_C])]
    have hδ1 : δ 1 = 0 := by
      have h1 : (1 : Polynomial F) = Polynomial.C 1 := by simp
      rw [h1, hδ_C, D.map_one_eq_zero, map_zero]
    rw [hδ_C, hδ1]; simp
  have hfn_smul : ∀ (c : ℂ) (x : E), fn (c • x) = c • fn x := by
    intro c x
    have hc : c • x = ι (algebraMap ℂ F c) * x := by
      rw [Algebra.smul_def]; congr 1
    rw [hc, hfn_mul, hfn_ι, D.map_algebraMap, map_zero, mul_zero, add_zero, Algebra.smul_def]
    congr 1
  have hfn_one : fn 1 = 0 := by
    have : (1 : E) = ι 1 := (map_one ι).symm
    rw [this, hfn_ι, D.map_one_eq_zero, map_zero]
  refine ⟨{
    toFun := fn
    map_add' := hfn_add
    map_smul' := hfn_smul
    map_one_eq_zero' := hfn_one
    leibniz' := fun x y => by simp only [smul_eq_mul]; exact hfn_mul x y
  }, fun x => ?_⟩
  change (fn (ι x) : K) = (D x : K)
  rw [hfn_ι]; rfl

noncomputable def transportDeriv {F E : Type*} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
    (e : E ≃ₐ[ℂ] F) (D : Derivation ℂ F F) : Derivation ℂ E E where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

/-- Base derivation on `ℂ(u)` for transcendental `u` with `D u = 1`. -/
lemma exists_base_derivation {K : Type*} [Field K] [Algebra ℂ K]
    (u : K) (htrans : Transcendental ℂ u) :
    ∃ D0 : Derivation ℂ (IntermediateField.adjoin ℂ ({u} : Set K))
      (IntermediateField.adjoin ℂ ({u} : Set K)),
      (D0 ⟨u, IntermediateField.subset_adjoin _ _ rfl⟩ : K) = 1 := by
  classical
  let F0 : IntermediateField ℂ K := IntermediateField.adjoin ℂ {u}
  have huF0 : u ∈ F0 := IntermediateField.subset_adjoin _ _ rfl
  let u0 : F0 := ⟨u, huF0⟩
  let ev0 : Polynomial ℂ →ₐ[ℂ] F0 := Polynomial.aeval u0
  have hev0_val : ∀ r : Polynomial ℂ, (ev0 r : K) = Polynomial.aeval u r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r1 r2 h1 h2 => simp [map_add, h1, h2]
    | monomial n c => simp [ev0, u0]
  have hev0_inj : Function.Injective ev0 := by
    intro p q hpq
    rw [← sub_eq_zero]
    by_contra hne
    have h0 : Polynomial.aeval u (p - q) = 0 := by
      rw [← hev0_val, map_sub, hpq, sub_self]; rfl
    exact htrans ⟨p - q, hne, h0⟩
  have hev0_mem : ∀ x : F0, ∃ p q : Polynomial ℂ, ev0 q ≠ 0 ∧ x = ev0 p / ev0 q := by
    let S : IntermediateField ℂ K :=
      { carrier := {y : K | ∃ p q : Polynomial ℂ, ev0 q ≠ 0 ∧ y = ((ev0 p / ev0 q : F0) : K)}
        mul_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * p2, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
          have hF : (ev0 p1 / ev0 q1) * (ev0 p2 / ev0 q2) = ev0 (p1 * p2) / ev0 (q1 * q2) := by
            rw [map_mul, map_mul]; field_simp [hq1, hq2]
          exact congrArg Subtype.val hF
        one_mem' := ⟨1, 1, by simp, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p1, q1, hq1, rfl⟩ ⟨p2, q2, hq2, rfl⟩
          refine ⟨p1 * q2 + p2 * q1, q1 * q2, by rw [map_mul]; exact mul_ne_zero hq1 hq2, ?_⟩
          have hF : ev0 p1 / ev0 q1 + ev0 p2 / ev0 q2 = ev0 (p1 * q2 + p2 * q1) / ev0 (q1 * q2) := by
            rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1, hq2]
          exact congrArg Subtype.val hF
        zero_mem' := ⟨0, 1, by simp, by simp⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩
          by_cases hp : ev0 p = 0
          · exact ⟨0, 1, by simp, by rw [hp, zero_div]; simp⟩
          · exact ⟨q, p, hp, by push_cast; rw [inv_div]⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C c, 1, by simp, by simp [ev0]⟩ }
    have hF0S : F0 ≤ S := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro y rfl
      exact ⟨Polynomial.X, 1, by simp, by simp [ev0, u0]⟩
    intro x
    obtain ⟨p, q, hq, hx⟩ := hF0S x.2
    exact ⟨p, q, hq, Subtype.ext hx⟩
  have hratio0 : ∀ p1 q1 p2 q2 : Polynomial ℂ, ev0 q1 ≠ 0 → ev0 q2 ≠ 0 →
      ev0 p1 / ev0 q1 = ev0 p2 / ev0 q2 →
      (ev0 p1.derivative * ev0 q1 - ev0 p1 * ev0 q1.derivative) / ev0 q1 ^ 2 =
      (ev0 p2.derivative * ev0 q2 - ev0 p2 * ev0 q2.derivative) / ev0 q2 ^ 2 := by
    intro p1 q1 p2 q2 hq1 hq2 heq
    have hpoly : p1 * q2 = p2 * q1 := by
      apply hev0_inj
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hq1 hq2).mp heq
    have hder := congrArg (fun p => ev0 p.derivative) hpoly
    simp only [Polynomial.derivative_mul, map_add, map_mul] at hder
    have hcross : ev0 p1 * ev0 q2 = ev0 p2 * ev0 q1 := (div_eq_div_iff hq1 hq2).mp heq
    field_simp [hq1, hq2]
    linear_combination ev0 q1 * ev0 q2 * hder - (ev0 q1.derivative * ev0 q2 + ev0 q1 * ev0 q2.derivative) * hcross
  let fn0 : F0 → F0 := fun x =>
    let p := Classical.choose (hev0_mem x)
    let q := Classical.choose (Classical.choose_spec (hev0_mem x))
    (ev0 p.derivative * ev0 q - ev0 p * ev0 q.derivative) / ev0 q ^ 2
  have hfn0_eq : ∀ (x : F0) (p q : Polynomial ℂ), ev0 q ≠ 0 → x = ev0 p / ev0 q →
      fn0 x = (ev0 p.derivative * ev0 q - ev0 p * ev0 q.derivative) / ev0 q ^ 2 := by
    intro x p q hq hx
    have hspec := Classical.choose_spec (Classical.choose_spec (hev0_mem x))
    exact hratio0 _ _ p q hspec.1 hq (hspec.2.symm.trans hx)
  have hfn0_add : ∀ x y : F0, fn0 (x + y) = fn0 x + fn0 y := by
    intro x y
    obtain ⟨p1, q1, hq1, rfl⟩ := hev0_mem x
    obtain ⟨p2, q2, hq2, rfl⟩ := hev0_mem y
    have hq12 : ev0 (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
    have hxy : ev0 p1 / ev0 q1 + ev0 p2 / ev0 q2 = ev0 (p1 * q2 + p2 * q1) / ev0 (q1 * q2) := by
      rw [map_add, map_mul, map_mul, map_mul]; field_simp [hq1, hq2]
    rw [hfn0_eq _ (p1 * q2 + p2 * q1) (q1 * q2) hq12 hxy,
      hfn0_eq _ p1 q1 hq1 rfl, hfn0_eq _ p2 q2 hq2 rfl]
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq1, hq2]; ring
  have hfn0_smul : ∀ (c : ℂ) (x : F0), fn0 (c • x) = c • fn0 x := by
    intro c x
    obtain ⟨p, q, hq, rfl⟩ := hev0_mem x
    have hC : ev0 (Polynomial.C c) = algebraMap ℂ F0 c := Polynomial.aeval_C u0 c
    have hcx : c • (ev0 p / ev0 q) = ev0 (Polynomial.C c * p) / ev0 q := by
      rw [map_mul, hC, Algebra.smul_def, mul_div_assoc]
    rw [hfn0_eq _ (Polynomial.C c * p) q hq hcx, hfn0_eq _ p q hq rfl]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      map_mul, hC, Algebra.smul_def]
    field_simp [hq]
  have hfn0_one : fn0 1 = 0 := by
    rw [hfn0_eq 1 1 1 (by simp) (by simp)]; simp
  have hfn0_mul : ∀ x y : F0, fn0 (x * y) = x * fn0 y + y * fn0 x := by
    intro x y
    obtain ⟨p1, q1, hq1, rfl⟩ := hev0_mem x
    obtain ⟨p2, q2, hq2, rfl⟩ := hev0_mem y
    have hq12 : ev0 (q1 * q2) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq1 hq2
    have hxy : (ev0 p1 / ev0 q1) * (ev0 p2 / ev0 q2) = ev0 (p1 * p2) / ev0 (q1 * q2) := by
      rw [map_mul, map_mul]; ring
    rw [hfn0_eq _ (p1 * p2) (q1 * q2) hq12 hxy,
      hfn0_eq _ p1 q1 hq1 rfl, hfn0_eq _ p2 q2 hq2 rfl]
    simp only [Polynomial.derivative_mul, map_add, map_mul]
    field_simp [hq1, hq2]; ring
  refine ⟨{
    toFun := fn0
    map_add' := hfn0_add
    map_smul' := hfn0_smul
    map_one_eq_zero' := hfn0_one
    leibniz' := fun x y => by simp only [smul_eq_mul]; exact hfn0_mul x y
  }, ?_⟩
  have h1 : fn0 u0 = 1 := by
    rw [hfn0_eq u0 Polynomial.X 1 (by simp) (by simp [ev0])]
    simp
  exact congrArg Subtype.val h1

/-- If `K` is generated as a field over `ℂ` by a finite set `gens` and `u ∈ K` is transcendental
over `ℂ`, then there exists a `ℂ`-derivation `D : Derivation ℂ K K` with `D u ≠ 0`. -/
lemma exists_derivation_ne_zero_of_transcendental {K : Type*} [Field K] [Algebra ℂ K]
    (gens : Set K) (hfin : gens.Finite) (hgen : IntermediateField.adjoin ℂ gens = ⊤)
    (u : K) (htrans : Transcendental ℂ u) :
    ∃ D : Derivation ℂ K K, D u ≠ 0 := by
  classical
  let gensF : Finset K := hfin.toFinset
  have hgenF : IntermediateField.adjoin ℂ (gensF : Set K) = ⊤ := by
    simpa [gensF] using hgen
  let F0 : IntermediateField ℂ K := IntermediateField.adjoin ℂ {u}
  have huF0 : u ∈ F0 := IntermediateField.subset_adjoin _ _ rfl
  obtain ⟨D0, hD0_u⟩ := exists_base_derivation u htrans
  -- Step 2: Induct over gensF : Finset K to extend D0 from F0 to F0(gensF) = ⊤
  have hstep : ∀ (s : Finset K) (F : IntermediateField ℂ K) (D : Derivation ℂ F F)
      (huF : u ∈ F) (hDu : (D ⟨u, huF⟩ : K) = 1),
      ∃ (D' : Derivation ℂ (IntermediateField.adjoin ℂ ((F : Set K) ∪ (s : Set K)))
          (IntermediateField.adjoin ℂ ((F : Set K) ∪ (s : Set K)))),
        ∀ huF' : u ∈ IntermediateField.adjoin ℂ ((F : Set K) ∪ (s : Set K)),
          (D' ⟨u, huF'⟩ : K) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro F D huF hDu
      have heq : IntermediateField.adjoin ℂ ((F : Set K) ∪ ((∅ : Finset K) : Set K)) = F := by
        simp [IntermediateField.adjoin_self]
      let e := IntermediateField.equivOfEq heq
      refine ⟨transportDeriv e D, fun huF' => ?_⟩
      change (e.symm (D (e ⟨u, huF'⟩)) : K) = 1
      have heu : e ⟨u, huF'⟩ = ⟨u, huF⟩ := Subtype.ext rfl
      rw [heu]
      exact hDu
    | @insert a tl _ ih =>
      intro F D huF hDu
      obtain ⟨D1, hD1⟩ := extend_derivation_simple F D a
      let F1 := IntermediateField.adjoin ℂ ((F : Set K) ∪ {a})
      have huF1 : u ∈ F1 := IntermediateField.subset_adjoin _ _ (Or.inl huF)
      have hD1u : (D1 ⟨u, huF1⟩ : K) = 1 := by rw [hD1 ⟨u, huF⟩]; exact hDu
      obtain ⟨D2, hD2⟩ := ih F1 D1 huF1 hD1u
      have heq : IntermediateField.adjoin ℂ ((F : Set K) ∪ ((insert a tl : Finset K) : Set K)) =
          IntermediateField.adjoin ℂ ((F1 : Set K) ∪ (tl : Set K)) := by
        apply le_antisymm
        · apply IntermediateField.adjoin_le_iff.mpr
          rintro x (hx | hx)
          · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ (Or.inl hx)))
          · simp only [Finset.coe_insert, Set.mem_insert_iff] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ (Or.inr rfl)))
            · exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
        · apply IntermediateField.adjoin_le_iff.mpr
          rintro x (hx | hx)
          · have hF1le : F1 ≤ IntermediateField.adjoin ℂ ((F : Set K) ∪ ((insert a tl : Finset K) : Set K)) := by
              apply IntermediateField.adjoin_le_iff.mpr
              rintro y (hy | rfl)
              · exact IntermediateField.subset_adjoin _ _ (Or.inl hy)
              · exact IntermediateField.subset_adjoin _ _ (Or.inr (by simp))
            exact hF1le hx
          · exact IntermediateField.subset_adjoin _ _ (Or.inr (by simp [hx]))
      let e := IntermediateField.equivOfEq heq
      refine ⟨transportDeriv e D2, fun huF' => ?_⟩
      change (e.symm (D2 (e ⟨u, huF'⟩)) : K) = 1
      have hmem : u ∈ IntermediateField.adjoin ℂ ((F1 : Set K) ∪ (tl : Set K)) := (e ⟨u, huF'⟩).2
      have heu : e ⟨u, huF'⟩ = ⟨u, hmem⟩ := Subtype.ext rfl
      rw [heu]
      exact hD2 hmem
  obtain ⟨D', hD'⟩ := hstep gensF F0 D0 huF0 hD0_u
  have htop : IntermediateField.adjoin ℂ ((F0 : Set K) ∪ (gensF : Set K)) = ⊤ := by
    rw [eq_top_iff, ← hgenF]
    exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
  let eTop : K ≃ₐ[ℂ] IntermediateField.adjoin ℂ ((F0 : Set K) ∪ (gensF : Set K)) :=
    (IntermediateField.topEquiv.symm).trans (IntermediateField.equivOfEq htop.symm)
  refine ⟨transportDeriv eTop D', ?_⟩
  change (eTop.symm (D' (eTop u)) : K) ≠ 0
  have heu : eTop u = ⟨u, (eTop u).2⟩ := Subtype.ext rfl
  have hval : (eTop.symm (D' (eTop u)) : K) = (D' (eTop u) : K) := rfl
  rw [hval, heu, hD' (eTop u).2]
  exact one_ne_zero

/- ## Section 4: Krull valuation subring with `v(y) > 1` and balanced `ValNormSol` -/

/-- Any element algebraic over `ℂ` in a `ℂ`-field lies in `range (algebraMap ℂ L)`. -/
lemma mem_range_algebraMap_of_isAlgebraic {L : Type*} [Field L] [Algebra ℂ L]
    {y : L} (halg : IsAlgebraic ℂ y) : y ∈ Set.range (algebraMap ℂ L) := by
  obtain ⟨p, hp_ne, hp_root⟩ := halg
  suffices ∀ n : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ n → q ≠ 0 → Polynomial.aeval y q = 0 →
      y ∈ Set.range (algebraMap ℂ L) from this p.natDegree p le_rfl hp_ne hp_root
  intro n
  induction n with
  | zero =>
    intro q hdeg hq_ne hq_root
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hq_ne hq_root
    simp only [Polynomial.aeval_C] at hq_root
    have hc0 : q.coeff 0 = 0 := (algebraMap ℂ L).injective (by simpa using hq_root)
    exact (hq_ne (by simp [hc0])).elim
  | succ n ih =>
    intro q hdeg hq_ne hq_root
    by_cases h0 : q.natDegree = 0
    · exact ih q (by omega) hq_ne hq_root
    · have hdeg_ne : q.degree ≠ 0 := by
        intro hd
        exact h0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hd))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq'_ne : q' ≠ 0 := fun h => hq_ne (by rw [hq', h, mul_zero])
      have hdeg_sum : q.natDegree = 1 + q'.natDegree := by
        rw [hq', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq'_ne,
          Polynomial.natDegree_X_sub_C]
      rw [hq', map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_eq_zero] at hq_root
      rcases hq_root with hyr | hq'_root
      · exact ⟨r, (sub_eq_zero.mp hyr).symm⟩
      · exact ih q' (by omega) hq'_ne hq'_root

/-- If `y ∈ L` is not in `range (algebraMap ℂ L)`, then `y` is transcendental over `ℂ` and there
exists a valuation subring `𝒪` of `L` containing `ℂ` with `𝒪.valuation y > 1`. -/
lemma exists_valuationSubring_gt_one {L : Type*} [Field L] [Algebra ℂ L]
    (y : L) (hy : y ∉ Set.range (algebraMap ℂ L)) :
    ∃ 𝒪 : ValuationSubring L,
      (∀ c : ℂ, algebraMap ℂ L c ∈ 𝒪) ∧ 1 < 𝒪.valuation y := by
  have hy_ne : y ≠ 0 := by
    intro h; exact hy ⟨0, by simp [h]⟩
  have htrans_y : Transcendental ℂ y := fun halg =>
    hy (mem_range_algebraMap_of_isAlgebraic halg)
  -- y⁻¹ is also transcendental over ℂ
  have htrans_inv : Transcendental ℂ y⁻¹ := by
    intro ⟨p, hp_ne, hp_root⟩
    let d := p.natDegree
    let q : Polynomial ℂ := ∑ i ∈ Finset.range (d + 1),
      Polynomial.C (p.coeff i) * Polynomial.X ^ (d - i)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have h0 : q.coeff 0 = 0 := by rw [hq0, Polynomial.coeff_zero]
      have hcoeff : q.coeff 0 = p.leadingCoeff := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single d]
        · simp only [Nat.sub_self, ↓reduceIte, mul_one]; rfl
        · intro i hi hne
          have hlt : i < d := by
            have := Finset.mem_range.mp hi
            omega
          have hsub : d - i ≠ 0 := by omega
          simp [hsub.symm]
        · intro hd; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd
      rw [hcoeff] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne h0
    have hq_root : Polynomial.aeval y q = 0 := by
      have hsum_p : Polynomial.aeval y⁻¹ p =
          ∑ i ∈ Finset.range (d + 1), algebraMap ℂ L (p.coeff i) * (y⁻¹) ^ i := by
        rw [Polynomial.aeval_eq_sum_range]
        simp only [Algebra.smul_def]
        rfl
      have hmul : y ^ d * Polynomial.aeval y⁻¹ p = Polynomial.aeval y q := by
        rw [hsum_p, Finset.mul_sum]
        simp only [q, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : y ^ d * (y⁻¹) ^ i = y ^ (d - i) := by
          have : d = (d - i) + i := (Nat.sub_add_cancel hle).symm
          conv_lhs => rw [this, pow_add]
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hy_ne, one_pow, mul_one]
        calc y ^ d * (algebraMap ℂ L (p.coeff i) * (y⁻¹) ^ i)
            = algebraMap ℂ L (p.coeff i) * (y ^ d * (y⁻¹) ^ i) := by ring
          _ = algebraMap ℂ L (p.coeff i) * y ^ (d - i) := by rw [hpow]
      rw [← hmul, hp_root, mul_zero]
    exact htrans_y ⟨q, hq_ne, hq_root⟩
  -- Build subring B = ℂ[y⁻¹] ⊆ L and prime ideal P = (y⁻¹) = ker (ev₀)
  let B : Subring L := (Algebra.adjoin ℂ ({y⁻¹} : Set L)).toSubring
  have hC_B : ∀ c : ℂ, algebraMap ℂ L c ∈ B := fun c => Subalgebra.algebraMap_mem _ c
  have hinv_B : y⁻¹ ∈ B := Algebra.subset_adjoin rfl
  let ev : Polynomial ℂ →ₐ[ℂ] Algebra.adjoin ℂ ({y⁻¹} : Set L) :=
    Polynomial.aeval (⟨y⁻¹, hinv_B⟩ : Algebra.adjoin ℂ ({y⁻¹} : Set L))
  have hev_val : ∀ r : Polynomial ℂ, (ev r : L) = Polynomial.aeval y⁻¹ r := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r1 r2 h1 h2 => simp [map_add, h1, h2]
    | monomial n c => simp [ev]
  have hev_bij : Function.Bijective ev := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      rw [← sub_eq_zero]
      by_contra hne
      have h0 : Polynomial.aeval y⁻¹ (p - q) = 0 := by
        rw [← hev_val, map_sub, hpq, sub_self]; rfl
      exact htrans_inv ⟨p - q, hne, h0⟩
    · rintro ⟨x, hx⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨p, hp⟩ := hx
      exact ⟨p, Subtype.ext ((hev_val p).trans hp)⟩
  let eqv := AlgEquiv.ofBijective ev hev_bij
  let ev0 : B →+* ℂ := (Polynomial.evalRingHom (0 : ℂ)).comp eqv.symm.toAlgHom.toRingHom
  let P : Ideal B := RingHom.ker ev0
  have hP_prime : P.IsPrime := by
    have : IsDomain ℂ := inferInstance
    exact RingHom.ker_isPrime ev0
  -- Directly construct the localization B_P as a LocalSubring L
  have hb_ne_L : ∀ b : B, b ∉ P → (b : L) ≠ 0 := fun b hb h =>
    hb (by have : b = 0 := Subtype.ext h; rw [this]; exact P.zero_mem)
  let A0_sub : Subring L :=
    { carrier := {x : L | ∃ a b : B, b ∉ P ∧ x = (a : L) / (b : L)}
      mul_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        exact ⟨a1 * a2, b1 * b2, hP_prime.mul_notMem hb1 hb2, by push_cast; ring⟩
      one_mem' := ⟨1, 1, P.one_notMem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a1, b1, hb1, rfl⟩ ⟨a2, b2, hb2, rfl⟩
        exact ⟨a1 * b2 + a2 * b1, b1 * b2, hP_prime.mul_notMem hb1 hb2, by
          push_cast; field_simp [hb_ne_L b1 hb1, hb_ne_L b2 hb2]⟩
      zero_mem' := ⟨0, 1, P.one_notMem, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        exact ⟨-a, b, hb, by push_cast; ring⟩ }
  have : Nontrivial A0_sub := ⟨⟨0, 1, by
    intro h; exact zero_ne_one (congrArg Subtype.val h)⟩⟩
  have hA0_local : IsLocalRing A0_sub := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
    rintro ⟨x, a, b, hb, rfl⟩
    by_cases ha : a ∈ P
    · right
      have hba : b - a ∉ P := fun h => hb (by
        have : b = (b - a) + a := by ring
        rw [this]; exact P.add_mem h ha)
      have h1sub : (1 : A0_sub) - ⟨(a : L) / (b : L), ⟨a, b, hb, rfl⟩⟩ =
          ⟨((b - a : B) : L) / (b : L), ⟨b - a, b, hb, rfl⟩⟩ := by
        apply Subtype.ext
        change (1 : L) - (a : L) / (b : L) = ((b : L) - (a : L)) / (b : L)
        field_simp [hb_ne_L b hb]
      rw [h1sub]
      refine isUnit_iff_exists_inv.mpr ⟨⟨(b : L) / ((b - a : B) : L), ⟨b, b - a, hba, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change (((b - a : B) : L) / (b : L)) * ((b : L) / ((b - a : B) : L)) = 1
      have hba_ne : ((b - a : B) : L) ≠ 0 := hb_ne_L (b - a) hba
      have hb_ne : (b : L) ≠ 0 := hb_ne_L b hb
      calc (((b - a : B) : L) / (b : L)) * ((b : L) / ((b - a : B) : L))
          = ((b - a : B) : L) / ((b - a : B) : L) := by
              rw [div_mul_div_comm, mul_comm ((b - a : B) : L), mul_div_mul_left _ _ hb_ne]
        _ = 1 := div_self hba_ne
    · left
      refine isUnit_iff_exists_inv.mpr ⟨⟨(b : L) / (a : L), ⟨b, a, ha, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change ((a : L) / (b : L)) * ((b : L) / (a : L)) = 1
      field_simp [hb_ne_L b hb, hb_ne_L a ha]
  let A0 : LocalSubring L := ⟨A0_sub⟩
  obtain ⟨𝒪, hle⟩ := LocalSubring.exists_le_valuationSubring A0
  rw [LocalSubring.le_def] at hle
  obtain ⟨hsub, hloc⟩ := hle
  have : IsLocalHom (Subring.inclusion hsub) := hloc
  have hmem_B_A0 : ∀ x : B, (x : L) ∈ A0.toSubring := fun x =>
    ⟨x, 1, P.one_notMem, by simp⟩
  refine ⟨𝒪, fun c => hsub (hmem_B_A0 ⟨algebraMap ℂ L c, hC_B c⟩), ?_⟩
  have hinv_A0 : y⁻¹ ∈ A0.toSubring := hmem_B_A0 ⟨y⁻¹, hinv_B⟩
  have hinv_P : (⟨y⁻¹, hinv_B⟩ : B) ∈ P := by
    change ev0 ⟨y⁻¹, hinv_B⟩ = 0
    have hX : eqv Polynomial.X = ⟨y⁻¹, hinv_B⟩ := by simp [eqv, ev]
    have hsymm : eqv.symm ⟨y⁻¹, hinv_B⟩ = Polynomial.X := by
      rw [← hX, AlgEquiv.symm_apply_apply]
    change Polynomial.eval 0 (eqv.symm ⟨y⁻¹, hinv_B⟩) = 0
    rw [hsymm]; simp
  have hinv_nonunit : ¬ IsUnit (⟨y⁻¹, hinv_A0⟩ : A0.toSubring) := by
    rintro ⟨u, hu⟩
    have hy_A0 : y ∈ A0_sub := by
      have hprod : ((u.val : A0.toSubring) : L) * ((u.inv : A0.toSubring) : L) = 1 :=
        congrArg Subtype.val u.val_inv
      have hval : ((u.val : A0.toSubring) : L) = y⁻¹ := congrArg Subtype.val hu
      rw [hval] at hprod
      have heq : ((u.inv : A0.toSubring) : L) = y := by
        calc ((u.inv : A0.toSubring) : L) = y * (y⁻¹ * ((u.inv : A0.toSubring) : L)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hy_ne, one_mul]
          _ = y := by rw [hprod, mul_one]
      rw [← heq]
      exact u.inv.2
    obtain ⟨a, b, hb, hy_eq⟩ := hy_A0
    have ha_ne : (a : L) ≠ 0 := fun h => hy_ne (by rw [hy_eq, h, zero_div])
    have hba : (b : L) = y⁻¹ * (a : L) := by
      rw [hy_eq]; field_simp [hb_ne_L b hb, ha_ne]
    have hb_eq : b = ⟨y⁻¹, hinv_B⟩ * a := Subtype.ext hba
    exact hb (hb_eq ▸ P.mul_mem_right a hinv_P)
  have hinv_max_O : (⟨y⁻¹, hsub hinv_A0⟩ : 𝒪) ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hunit
    have hunit' : IsUnit (Subring.inclusion hsub ⟨y⁻¹, hinv_A0⟩) := hunit
    exact hinv_nonunit (IsLocalHom.map_nonunit (f := Subring.inclusion hsub) (⟨y⁻¹, hinv_A0⟩ : A0.toSubring) hunit')
  have hlt : 𝒪.valuation y⁻¹ < 1 := (𝒪.valuation_lt_one_iff ⟨y⁻¹, hsub hinv_A0⟩).mp hinv_max_O
  rw [map_inv₀] at hlt
  have hvy_ne : 𝒪.valuation y ≠ 0 := by
    intro h0; exact hy_ne ((Valuation.zero_iff _).mp h0)
  have hvy_pos : 0 < 𝒪.valuation y := zero_lt_iff.mpr hvy_ne
  have hmul := mul_lt_mul_of_pos_right hlt hvy_pos
  rw [inv_mul_cancel₀ hvy_ne, one_mul] at hmul
  exact hmul

/-- Balanced valued 4-body algebraic central configuration in an algebraically closed field `L`. -/
structure ValNormSol (m : Fin 4 → ℝ) where
  L : Type
  instField : Field L
  instAlg : Algebra ℂ L
  instClosed : IsAlgClosed L
  sol : @NormSol L instField.toCommRing instAlg m
  𝒪 : @ValuationSubring L instField
  C_mem : ∀ c : ℂ, algebraMap ℂ L c ∈ 𝒪
  c0 : ℝ
  hc0_pos : 0 < c0
  hc0_lb : pairMassSum m ^ 3 ≤ totalMass m * c0 ^ 3
  hU : sol.U = algebraMap ℂ L (c0 : ℂ)
  e : L
  s : L
  hs2 : s * s = e
  he_gt : 1 < 𝒪.valuation e
  hZ_le : ∀ i : Fin 4, 𝒪.valuation (sol.z i) ≤ 𝒪.valuation e
  hZ_edge_le : ∀ i j : Fin 4, i ≠ j →
    𝒪.valuation ((sol.z i - sol.z j) * sol.d i j ^ 3) ≤ 𝒪.valuation e
  hZ_att : (∃ i : Fin 4, 𝒪.valuation (sol.z i) = 𝒪.valuation e) ∨
    (∃ i j : Fin 4, i ≠ j ∧ 𝒪.valuation ((sol.z i - sol.z j) * sol.d i j ^ 3) = 𝒪.valuation e)
  hW_le : ∀ i : Fin 4, 𝒪.valuation (sol.w i) ≤ 𝒪.valuation e
  hW_edge_le : ∀ i j : Fin 4, i ≠ j →
    𝒪.valuation ((sol.w i - sol.w j) * sol.d i j ^ 3) ≤ 𝒪.valuation e
  hW_att : (∃ i : Fin 4, 𝒪.valuation (sol.w i) = 𝒪.valuation e) ∨
    (∃ i j : Fin 4, i ≠ j ∧ 𝒪.valuation ((sol.w i - sol.w j) * sol.d i j ^ 3) = 𝒪.valuation e)
  hP_ge : 1 ≤ 𝒪.valuation (∏ e' : Pair4, (sol.z e'.fst - sol.z e'.snd) * (sol.w e'.fst - sol.w e'.snd))

/- ## Section 5: Infinite physical set yields a `ValNormSol m` -/

lemma adjoin_fractionRing_quotient_mvPoly_eq_top {σ : Type*}
    (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime] :
    IntermediateField.adjoin ℂ
      (Set.range fun v : σ =>
        algebraMap (MvPolynomial σ ℂ ⧸ P) (FractionRing (MvPolynomial σ ℂ ⧸ P))
          (Ideal.Quotient.mk P (MvPolynomial.X v))) = ⊤ := by
  let A := MvPolynomial σ ℂ ⧸ P
  let K := FractionRing A
  let gens : Set K := Set.range fun v : σ =>
    algebraMap A K (Ideal.Quotient.mk P (MvPolynomial.X v))
  let E : IntermediateField ℂ K := IntermediateField.adjoin ℂ gens
  change E = ⊤
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  have hmemA : ∀ y : A, algebraMap A K y ∈ E := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : algebraMap A K (Ideal.Quotient.mk P (MvPolynomial.C c)) = algebraMap ℂ K c := rfl
      rw [this]; exact E.algebraMap_mem c
    | add p q hp hq =>
      rw [map_add, map_add]; exact E.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, map_mul]
      exact E.mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨v, rfl⟩)
  exact E.div_mem (hmemA a) (hmemA b)

lemma deriv_U_eq_zero {K : Type*} [Field K] [Algebra ℂ K] {m : Fin 4 → ℝ}
    (solK : NormSol K m) (D : Derivation ℂ K K) : D solK.U = 0 := by
  have hD_d : ∀ i j : Fin 4, i ≠ j →
      2 * D (solK.d i j) = -(solK.d i j ^ 3 *
        ((solK.w i - solK.w j) * D (solK.z i - solK.z j) +
         (solK.z i - solK.z j) * D (solK.w i - solK.w j))) := by
    intro i j hij
    have h1 := solK.dist_eq_ij hij
    have hD1 := congrArg D h1
    rw [D.map_one_eq_zero] at hD1
    simp only [D.leibniz, smul_eq_mul, pow_two] at hD1
    have hmul := congrArg (solK.d i j * ·) hD1
    rw [mul_zero] at hmul
    linear_combination hmul - 2 * D (solK.d i j) * h1
  have h2U : 2 * solK.U = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j := by
    unfold NormSol.U
    simpa [NormSol.d, dVal_fst_snd] using
      two_mul_sum_pair4 (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j)
        (fun i j => by rw [solK.d_symm j i]; ring)
  have hD_2U : 4 * D solK.U = ∑ i : Fin 4, ∑ j ∈ univ.erase i,
      -(algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
        ((solK.w i - solK.w j) * (D (solK.z i) - D (solK.z j)) +
         (solK.z i - solK.z j) * (D (solK.w i) - D (solK.w j)))) := by
    have h1 := congrArg (fun x => 2 * D x) h2U
    have hL : 2 * D (2 * solK.U) = 4 * D solK.U := by
      have : (2 : K) * solK.U = (2 : ℂ) • solK.U := by rw [Algebra.smul_def, map_ofNat]
      rw [this, D.map_smul, Algebra.smul_def, map_ofNat]; ring
    rw [hL] at h1
    rw [h1, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    have hconst : D (algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j) =
        algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * D (solK.d i j) := by
      rw [← map_mul, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul]
    rw [hconst]
    have hdd := hD_d i j hij
    simp only [map_sub] at hdd
    linear_combination algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * hdd
  have hD_I : D solK.I = ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) *
      (solK.w i * D (solK.z i) + solK.z i * D (solK.w i)) := by
    unfold NormSol.I
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, D.leibniz]
    simp only [smul_eq_mul]; ring
  have h4D_eq : 4 * D solK.U = -(2 * D solK.I) := by
    rw [hD_2U, hD_I]
    have hIz : ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * (solK.w i * D (solK.z i)) =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.w i - solK.w j) * D (solK.z i)) := by
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [solK.fw i]
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [NormSol.d]; ring
    have hIw : ∑ i : Fin 4, algebraMap ℂ K (m i : ℂ) * (solK.z i * D (solK.w i)) =
        ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.z i - solK.z j) * D (solK.w i)) := by
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [solK.fz i]
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [NormSol.d]; ring
    have hsym_z : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.w i - solK.w j) * (D (solK.z i) - D (solK.z j)))) =
        2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.w i - solK.w j) * D (solK.z i)) := by
      have hsw : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
              ((solK.w i - solK.w j) * (-D (solK.z j)))) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
              ((solK.w i - solK.w j) * D (solK.z i)) := by
        rw [sum_erase_swap (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 * ((solK.w i - solK.w j) * (-D (solK.z j))))]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [solK.d_symm j i]; ring
      conv_rhs => rw [two_mul]; arg 2; rw [← hsw]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    have hsym_w : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.z i - solK.z j) * (D (solK.w i) - D (solK.w j)))) =
        2 * ∑ i : Fin 4, ∑ j ∈ univ.erase i,
          algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
            ((solK.z i - solK.z j) * D (solK.w i)) := by
      have hsw : (∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
              ((solK.z i - solK.z j) * (-D (solK.w j)))) =
          ∑ i : Fin 4, ∑ j ∈ univ.erase i,
            algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 *
              ((solK.z i - solK.z j) * D (solK.w i)) := by
        rw [sum_erase_swap (fun i j => algebraMap ℂ K (m i : ℂ) * algebraMap ℂ K (m j : ℂ) * solK.d i j ^ 3 * ((solK.z i - solK.z j) * (-D (solK.w j))))]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [solK.d_symm j i]; ring
      conv_rhs => rw [two_mul]; arg 2; rw [← hsw]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [mul_add, sum_neg_distrib, sum_add_distrib]
    rw [hIz, hIw, hsym_z, hsym_w]
    ring
  rw [solK.U_eq_I] at h4D_eq
  have h6 : (6 : K) * D solK.I = 0 := by linear_combination h4D_eq
  have h6ne : (6 : K) ≠ 0 := by
    have : (6 : K) = algebraMap ℂ K 6 := (map_ofNat (algebraMap ℂ K) 6).symm
    rw [this]; exact (map_ne_zero_iff (algebraMap ℂ K) (algebraMap ℂ K).injective).mpr (by norm_num)
  rw [solK.U_eq_I]
  exact (mul_eq_zero.mp h6).resolve_left h6ne

lemma vg_one_lt_sq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h : 1 < x) : 1 < x ^ 2 := by
  rw [pow_two]
  calc (1 : Γ) = 1 * 1 := (one_mul 1).symm
    _ < x * 1 := mul_lt_mul_of_pos_right h zero_lt_one
    _ < x * x := mul_lt_mul_of_pos_left h (zero_lt_one.trans h)

lemma vg_sq_lt_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γ} (h : x < 1) : x ^ 2 < 1 := by
  rw [pow_two]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hxpos : 0 < x := zero_lt_iff.mpr hx0
    calc x * x < x * 1 := mul_lt_mul_of_pos_left h hxpos
      _ = x := mul_one x
      _ < 1 := h

lemma balance_valNormSol {L : Type} [Field L] [Algebra ℂ L] [IsAlgClosed L]
    {m : Fin 4 → ℝ} (solL0 : NormSol L m)
    (hgaugeL0 : solL0.z 1 - solL0.z 0 = solL0.w 1 - solL0.w 0)
    (𝒪 : ValuationSubring L) (hC : ∀ c : ℂ, algebraMap ℂ L c ∈ 𝒪)
    {uR : ℝ} (huR_pos : 0 < uR) (huR_lb : pairMassSum m ^ 3 ≤ totalMass m * uR ^ 3)
    (hUL0 : solL0.U = algebraMap ℂ L (uR : ℂ))
    (hP_ge : 1 ≤ 𝒪.valuation (∏ e' : Pair4, (solL0.z e'.fst - solL0.z e'.snd) * (solL0.w e'.fst - solL0.w e'.snd)))
    (hbig : (∃ i, 1 < 𝒪.valuation (solL0.z i)) ∨ (∃ i, 1 < 𝒪.valuation (solL0.w i)) ∨
      (∃ e', 1 < 𝒪.valuation (solL0.dp e'))) :
    Nonempty (ValNormSol m) := by
  classical
  let Zvals : Finset L := (univ.image solL0.z) ∪
    (univ.image fun e' : Pair4 => (solL0.z e'.fst - solL0.z e'.snd) * solL0.dp e' ^ 3)
  let Wvals : Finset L := (univ.image solL0.w) ∪
    (univ.image fun e' : Pair4 => (solL0.w e'.fst - solL0.w e'.snd) * solL0.dp e' ^ 3)
  have hZne : Zvals.Nonempty := ⟨solL0.z 0, mem_union_left _ (mem_image_of_mem _ (mem_univ 0))⟩
  have hWne : Wvals.Nonempty := ⟨solL0.w 0, mem_union_left _ (mem_image_of_mem _ (mem_univ 0))⟩
  obtain ⟨az, haz_mem, haz_max⟩ := Finset.exists_max_image Zvals 𝒪.valuation hZne
  obtain ⟨bw, hbw_mem, hbw_max⟩ := Finset.exists_max_image Wvals 𝒪.valuation hWne
  have hZ_all : ∀ i, 𝒪.valuation (solL0.z i) ≤ 𝒪.valuation az := fun i =>
    haz_max _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have hZ_edge_all : ∀ i j, i ≠ j →
      𝒪.valuation ((solL0.z i - solL0.z j) * solL0.d i j ^ 3) ≤ 𝒪.valuation az := by
    intro i j hij
    cases h : Pair4.ofFin i j with
    | none => exact (Pair4.ofFin_ne_none hij h).elim
    | some e' =>
      have he' := (Pair4.ofFin_eq_some_iff i j e').mp h
      have hd : solL0.d i j = solL0.dp e' := by simp [NormSol.d, dVal, h]
      rw [hd]
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact haz_max _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e')))
      · have : (solL0.z e'.snd - solL0.z e'.fst) * solL0.dp e' ^ 3 =
            -((solL0.z e'.fst - solL0.z e'.snd) * solL0.dp e' ^ 3) := by ring
        rw [this, Valuation.map_neg]
        exact haz_max _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e')))
  have hW_all : ∀ i, 𝒪.valuation (solL0.w i) ≤ 𝒪.valuation bw := fun i =>
    hbw_max _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
  have hW_edge_all : ∀ i j, i ≠ j →
      𝒪.valuation ((solL0.w i - solL0.w j) * solL0.d i j ^ 3) ≤ 𝒪.valuation bw := by
    intro i j hij
    cases h : Pair4.ofFin i j with
    | none => exact (Pair4.ofFin_ne_none hij h).elim
    | some e' =>
      have he' := (Pair4.ofFin_eq_some_iff i j e').mp h
      have hd : solL0.d i j = solL0.dp e' := by simp [NormSol.d, dVal, h]
      rw [hd]
      rcases he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbw_max _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e')))
      · have : (solL0.w e'.snd - solL0.w e'.fst) * solL0.dp e' ^ 3 =
            -((solL0.w e'.fst - solL0.w e'.snd) * solL0.dp e' ^ 3) := by ring
        rw [this, Valuation.map_neg]
        exact hbw_max _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e')))
  have hz10_ne : solL0.z 1 - solL0.z 0 ≠ 0 := by
    intro h0; have h1 := solL0.dist_eq .p01
    have : solL0.z 0 - solL0.z 1 = 0 := by linear_combination -h0
    simp [Pair4.fst, Pair4.snd, this] at h1
  have hw10_ne : solL0.w 1 - solL0.w 0 ≠ 0 := hgaugeL0 ▸ hz10_ne
  have haz_ne : az ≠ 0 := by
    intro h0
    have h1 := hZ_all 0; have h2 := hZ_all 1
    rw [h0, map_zero] at h1 h2
    have h0' := (Valuation.zero_iff _).mp (le_antisymm h1 zero_le)
    have h1' := (Valuation.zero_iff _).mp (le_antisymm h2 zero_le)
    exact hz10_ne (by simp [h0', h1'])
  have hbw_ne : bw ≠ 0 := by
    intro h0
    have h1 := hW_all 0; have h2 := hW_all 1
    rw [h0, map_zero] at h1 h2
    have h0' := (Valuation.zero_iff _).mp (le_antisymm h1 zero_le)
    have h1' := (Valuation.zero_iff _).mp (le_antisymm h2 zero_le)
    exact hw10_ne (by simp [h0', h1'])
  have hmax_gt : 1 < max (𝒪.valuation az) (𝒪.valuation bw) := by
    by_contra hle
    push Not at hle
    have haz1 : 𝒪.valuation az ≤ 1 := (le_max_left _ _).trans hle
    have hbw1 : 𝒪.valuation bw ≤ 1 := (le_max_right _ _).trans hle
    rcases hbig with ⟨i, hv_big⟩ | ⟨i, hv_big⟩ | ⟨e', hv_big⟩
    · exact not_le_of_gt hv_big ((hZ_all i).trans haz1)
    · exact not_le_of_gt hv_big ((hW_all i).trans hbw1)
    · have hprod : solL0.dp e' ^ 4 =
          ((solL0.z e'.fst - solL0.z e'.snd) * solL0.dp e' ^ 3) *
          ((solL0.w e'.fst - solL0.w e'.snd) * solL0.dp e' ^ 3) := by
        have h1 := solL0.dist_eq e'
        linear_combination -solL0.dp e' ^ 4 * h1
      have hv4 : 𝒪.valuation (solL0.dp e') ^ 4 ≤ 1 := by
        rw [← map_pow, hprod, map_mul]
        have h1 := (hZ_edge_all e'.fst e'.snd e'.fst_ne_snd).trans haz1
        have h2 := (hW_edge_all e'.fst e'.snd e'.fst_ne_snd).trans hbw1
        have hd1 : solL0.d e'.fst e'.snd = solL0.dp e' := dVal_fst_snd _ e'
        rw [hd1] at h1 h2
        calc 𝒪.valuation _ * 𝒪.valuation _ ≤ 1 * 1 := mul_le_mul' h1 h2
          _ = 1 := one_mul 1
      have hgt4 : (1 : 𝒪.ValueGroup) < 𝒪.valuation (solL0.dp e') ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
        exact vg_one_lt_sq (vg_one_lt_sq hv_big)
      exact not_le_of_gt hgt4 hv4
  have hprod_gt : 1 < 𝒪.valuation az * 𝒪.valuation bw := by
    by_contra hle
    push Not at hle
    have hd01_4 : 𝒪.valuation (solL0.dp .p01) ^ 4 ≤ 1 := by
      have hprod : solL0.dp .p01 ^ 4 =
          ((solL0.z 0 - solL0.z 1) * solL0.dp .p01 ^ 3) *
          ((solL0.w 0 - solL0.w 1) * solL0.dp .p01 ^ 3) := by
        have h1 := solL0.dist_eq .p01
        simp only [Pair4.fst, Pair4.snd] at h1
        linear_combination -solL0.dp .p01 ^ 4 * h1
      rw [← map_pow, hprod, map_mul]
      have h1 := hZ_edge_all 0 1 (by decide)
      have h2 := hW_edge_all 0 1 (by decide)
      have hd : solL0.d 0 1 = solL0.dp .p01 := rfl
      rw [hd] at h1 h2
      exact (mul_le_mul' h1 h2).trans hle
    have hd01_le : 𝒪.valuation (solL0.dp .p01) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h4 : (1 : 𝒪.ValueGroup) < 𝒪.valuation (solL0.dp .p01) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
        exact vg_one_lt_sq (vg_one_lt_sq hgt)
      exact not_le_of_gt h4 hd01_4
    have hsq : (solL0.dp .p01 * (solL0.z 1 - solL0.z 0)) ^ 2 = 1 := by
      have h1 := solL0.dist_eq .p01
      simp only [Pair4.fst, Pair4.snd] at h1
      linear_combination h1 + solL0.dp .p01 ^ 2 * (solL0.z 1 - solL0.z 0) * hgaugeL0
    have hprod1 : 𝒪.valuation (solL0.dp .p01) * 𝒪.valuation (solL0.z 1 - solL0.z 0) = 1 := by
      have h2 : (𝒪.valuation (solL0.dp .p01) * 𝒪.valuation (solL0.z 1 - solL0.z 0)) ^ 2 = 1 := by
        rw [← map_mul, ← map_pow, hsq, map_one]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ne_of_lt (vg_sq_lt_one hlt) h2
      · exact ne_of_gt (vg_one_lt_sq hgt) h2
    have hz10_ge : 1 ≤ 𝒪.valuation (solL0.z 1 - solL0.z 0) := by
      by_contra hlt; push Not at hlt
      have : 𝒪.valuation (solL0.dp .p01) * 𝒪.valuation (solL0.z 1 - solL0.z 0) < 1 := by
        calc _ ≤ 1 * 𝒪.valuation (solL0.z 1 - solL0.z 0) := mul_le_mul' hd01_le le_rfl
          _ = 𝒪.valuation (solL0.z 1 - solL0.z 0) := one_mul _
          _ < 1 := hlt
      exact ne_of_lt this hprod1
    have haz_ge : 1 ≤ 𝒪.valuation az := by
      have h1 : 𝒪.valuation (solL0.z 1 - solL0.z 0) ≤ max (𝒪.valuation (solL0.z 1)) (𝒪.valuation (solL0.z 0)) :=
        𝒪.valuation.map_sub _ _
      exact hz10_ge.trans (h1.trans (max_le (hZ_all 1) (hZ_all 0)))
    have hbw_ge : 1 ≤ 𝒪.valuation bw := by
      rw [hgaugeL0] at hz10_ge
      have h1 : 𝒪.valuation (solL0.w 1 - solL0.w 0) ≤ max (𝒪.valuation (solL0.w 1)) (𝒪.valuation (solL0.w 0)) :=
        𝒪.valuation.map_sub _ _
      exact hz10_ge.trans (h1.trans (max_le (hW_all 1) (hW_all 0)))
    rcases lt_max_iff.mp hmax_gt with h1 | h2
    · have : 1 < 𝒪.valuation az * 𝒪.valuation bw := by
        calc (1 : 𝒪.ValueGroup) = 1 * 1 := (one_mul 1).symm
          _ < 𝒪.valuation az * 1 := by simpa using h1
          _ ≤ 𝒪.valuation az * 𝒪.valuation bw := mul_le_mul' le_rfl hbw_ge
      exact not_le_of_gt this hle
    · have : 1 < 𝒪.valuation az * 𝒪.valuation bw := by
        calc (1 : 𝒪.ValueGroup) = 1 * 1 := (one_mul 1).symm
          _ < 1 * 𝒪.valuation bw := by simpa using h2
          _ ≤ 𝒪.valuation az * 𝒪.valuation bw := mul_le_mul' haz_ge le_rfl
      exact not_le_of_gt this hle
  obtain ⟨lam, hlam_sq⟩ := IsAlgClosed.exists_eq_mul_self (bw / az)
  have hlam_ne : lam ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hlam_sq
    exact div_ne_zero hbw_ne haz_ne hlam_sq
  let e : L := lam * az
  obtain ⟨s, hs2⟩ := IsAlgClosed.exists_eq_mul_self e
  have he_sq : e * e = az * bw := by
    calc e * e = (lam * lam) * (az * az) := by ring
      _ = (bw / az) * (az * az) := by rw [← hlam_sq]
      _ = az * bw := by field_simp [haz_ne]
  have he_gt : 1 < 𝒪.valuation e := by
    by_contra hle; push Not at hle
    have h2 : 𝒪.valuation (e * e) ≤ 1 := by
      rw [map_mul]; calc _ ≤ 1 * 1 := mul_le_mul' hle hle
        _ = 1 := one_mul 1
    rw [he_sq, map_mul] at h2
    exact not_le_of_gt hprod_gt h2
  have hW_e : 𝒪.valuation (lam⁻¹ * bw) = 𝒪.valuation e := by
    have hmul : lam⁻¹ * bw = e := by
      have h1 : lam * (lam⁻¹ * bw) = bw := by field_simp [hlam_ne]
      have h2 : lam * e = bw := by
        calc lam * (lam * az) = (lam * lam) * az := by ring
          _ = (bw / az) * az := by rw [← hlam_sq]
          _ = bw := div_mul_cancel₀ bw haz_ne
      exact mul_left_cancel₀ hlam_ne (h1.trans h2.symm)
    rw [hmul]
  let solB : NormSol L m :=
    { z := fun i => lam * solL0.z i
      w := fun i => lam⁻¹ * solL0.w i
      dp := solL0.dp
      fz := fun i => by
        have h := congrArg (lam * ·) (solL0.fz i)
        rw [mul_sum] at h
        refine h.trans (sum_congr rfl fun j _ => by ring)
      fw := fun i => by
        have h := congrArg (lam⁻¹ * ·) (solL0.fw i)
        rw [mul_sum] at h
        refine h.trans (sum_congr rfl fun j _ => by ring)
      dist_eq := fun e' => by
        have h := solL0.dist_eq e'
        calc solL0.dp e' ^ 2 * (lam * solL0.z e'.fst - lam * solL0.z e'.snd) *
              (lam⁻¹ * solL0.w e'.fst - lam⁻¹ * solL0.w e'.snd)
            = (lam * lam⁻¹) * (solL0.dp e' ^ 2 * (solL0.z e'.fst - solL0.z e'.snd) *
                (solL0.w e'.fst - solL0.w e'.snd)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hlam_ne, h, one_mul] }
  have hUB : solB.U = algebraMap ℂ L (uR : ℂ) := hUL0
  have hPB : (∏ e' : Pair4, (solB.z e'.fst - solB.z e'.snd) * (solB.w e'.fst - solB.w e'.snd)) =
      ∏ e' : Pair4, (solL0.z e'.fst - solL0.z e'.snd) * (solL0.w e'.fst - solL0.w e'.snd) := by
    refine prod_congr rfl fun e' _ => ?_
    change (lam * solL0.z e'.fst - lam * solL0.z e'.snd) * (lam⁻¹ * solL0.w e'.fst - lam⁻¹ * solL0.w e'.snd) = _
    calc _ = (lam * lam⁻¹) * ((solL0.z e'.fst - solL0.z e'.snd) * (solL0.w e'.fst - solL0.w e'.snd)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hlam_ne, one_mul]
  refine ⟨{
    L := L
    instField := inferInstance
    instAlg := inferInstance
    instClosed := inferInstance
    sol := solB
    𝒪 := 𝒪
    C_mem := hC
    c0 := uR
    hc0_pos := huR_pos
    hc0_lb := huR_lb
    hU := hUB
    e := e
    s := s
    hs2 := hs2.symm
    he_gt := he_gt
    hZ_le := fun i => by
      change 𝒪.valuation (lam * solL0.z i) ≤ 𝒪.valuation (lam * az)
      rw [map_mul, map_mul]
      exact mul_le_mul' le_rfl (hZ_all i)
    hZ_edge_le := fun i j hij => by
      have : (solB.z i - solB.z j) * solB.d i j ^ 3 = lam * ((solL0.z i - solL0.z j) * solL0.d i j ^ 3) := by
        simp [solB, NormSol.d]; ring
      rw [this, map_mul, map_mul]
      exact mul_le_mul' le_rfl (hZ_edge_all i j hij)
    hZ_att := by
      rcases mem_union.mp haz_mem with hz | hze
      · obtain ⟨i, _, hi⟩ := mem_image.mp hz
        left; exact ⟨i, by simp [solB, e, hi]⟩
      · obtain ⟨e', _, he'⟩ := mem_image.mp hze
        right
        refine ⟨e'.fst, e'.snd, e'.fst_ne_snd, ?_⟩
        have : (solB.z e'.fst - solB.z e'.snd) * solB.d e'.fst e'.snd ^ 3 = lam * az := by
          simp only [solB, NormSol.d, dVal_fst_snd, ← he']; ring
        rw [this]
    hW_le := fun i => by
      rw [← hW_e]
      change 𝒪.valuation (lam⁻¹ * solL0.w i) ≤ 𝒪.valuation (lam⁻¹ * bw)
      rw [map_mul, map_mul]
      exact mul_le_mul' le_rfl (hW_all i)
    hW_edge_le := fun i j hij => by
      rw [← hW_e]
      have : (solB.w i - solB.w j) * solB.d i j ^ 3 = lam⁻¹ * ((solL0.w i - solL0.w j) * solL0.d i j ^ 3) := by
        simp [solB, NormSol.d]; ring
      rw [this, map_mul, map_mul]
      exact mul_le_mul' le_rfl (hW_edge_all i j hij)
    hW_att := by
      rcases mem_union.mp hbw_mem with hw | hwe
      · obtain ⟨i, _, hi⟩ := mem_image.mp hw
        left; exact ⟨i, by rw [← hW_e]; simp [solB, hi]⟩
      · obtain ⟨e', _, he'⟩ := mem_image.mp hwe
        right
        refine ⟨e'.fst, e'.snd, e'.fst_ne_snd, ?_⟩
        rw [← hW_e]
        have : (solB.w e'.fst - solB.w e'.snd) * solB.d e'.fst e'.snd ^ 3 = lam⁻¹ * bw := by
          simp only [solB, NormSol.d, dVal_fst_snd, ← he']; ring
        rw [this]
    hP_ge := by rw [hPB]; exact hP_ge
  }⟩

lemma exists_valNormSol_of_infinite {m : Fin 4 → ℝ} (_hm : ∀ i, 0 < m i)
    (S : Set (Var4 → ℂ)) (hS_inf : S.Infinite)
    (hS_sol : ∀ x ∈ S, ∃ sol : NormSol ℂ m,
      (∀ i, x (.z i) = sol.z i) ∧ (∀ i, x (.w i) = sol.w i) ∧ (∀ e, x (.d e) = sol.dp e) ∧
      sol.z 1 - sol.z 0 = sol.w 1 - sol.w 0 ∧
      ∃ uR : ℝ, 0 < uR ∧ sol.U = (uR : ℂ) ∧ pairMassSum m ^ 3 ≤ totalMass m * uR ^ 3) :
    Nonempty (ValNormSol m) := by
  classical
  let R := MvPolynomial Var4 ℂ
  let J : Ideal R :=
    { carrier := {f : R | ∀ x ∈ S, MvPolynomial.eval x f = 0}
      add_mem' := fun hf hg x hx => by simp [hf x hx, hg x hx]
      zero_mem' := fun x _ => by simp
      smul_mem' := fun r f hf x hx => by simp [hf x hx] }
  have hmin_fin : J.minimalPrimes.Finite := by
    rw [Ideal.minimalPrimes_eq_comap]
    have : IsNoetherianRing (R ⧸ J) := inferInstance
    exact (minimalPrimes.finite_of_isNoetherianRing (R ⧸ J)).image _
  -- Every x ∈ S maps to some P ∈ J.minimalPrimes with P ≤ ker (eval x)
  have hex_P : ∀ x ∈ S, ∃ P ∈ J.minimalPrimes, P ≤ RingHom.ker (MvPolynomial.eval x) := by
    intro x hx
    have hJle : J ≤ RingHom.ker (MvPolynomial.eval x) := fun f hf => hf x hx
    have : (RingHom.ker (MvPolynomial.eval x)).IsPrime := RingHom.ker_isPrime _
    exact Ideal.exists_minimalPrimes_le hJle
  -- Pigeonhole: some P ∈ J.minimalPrimes contains infinitely many x ∈ S
  have hP_inf : ∃ P ∈ J.minimalPrimes, {x ∈ S | P ≤ RingHom.ker (MvPolynomial.eval x)}.Infinite := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ ⋃ P ∈ J.minimalPrimes, {x ∈ S | P ≤ RingHom.ker (MvPolynomial.eval x)} := by
      intro x hx
      obtain ⟨P, hP, hle⟩ := hex_P x hx
      exact Set.mem_biUnion hP ⟨hx, hle⟩
    exact hS_inf ((hmin_fin.biUnion hall).subset hsub)
  obtain ⟨P, hP_min, hSP_inf⟩ := hP_inf
  have hP_prime : P.IsPrime := hP_min.1.1
  -- Pick two distinct points x0 ≠ x1 in S with P ≤ ker (eval x0) and P ≤ ker (eval x1)
  obtain ⟨x0, hx0⟩ := hSP_inf.nonempty
  obtain ⟨x1, hx1, hx10⟩ := (hSP_inf.sdiff (Set.finite_singleton x0)).nonempty
  have hne_x01 : x0 ≠ x1 := fun h => hx10 (by simp [h])
  -- A = R ⧸ P is a domain, K = FractionRing A, L = AlgebraicClosure K
  let A := R ⧸ P
  let mk : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ P
  let K := FractionRing A
  let L := AlgebraicClosure K
  let toL : A →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ K L).comp (IsScalarTower.toAlgHom ℂ A K)
  have htoL_inj : Function.Injective toL :=
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  -- Evaluation at x0 factors through A →ₐ[ℂ] ℂ
  let φ0 : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (MvPolynomial.aeval x0) (fun f hf => hx0.2 hf)
  let φ1 : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ P (MvPolynomial.aeval x1) (fun f hf => hx1.2 hf)
  have hφ0_X : ∀ v : Var4, φ0 (mk (MvPolynomial.X v)) = x0 v := fun v => by
    change MvPolynomial.aeval x0 (MvPolynomial.X v) = x0 v; simp
  have hφ1_X : ∀ v : Var4, φ1 (mk (MvPolynomial.X v)) = x1 v := fun v => by
    change MvPolynomial.aeval x1 (MvPolynomial.X v) = x1 v; simp
  -- Some generator X v is NOT in range (algebraMap ℂ A) (because φ0 and φ1 disagree on it!)
  have hex_nonconst : ∃ v : Var4, mk (MvPolynomial.X v) ∉ Set.range (algebraMap ℂ A) := by
    have ⟨v, hv⟩ : ∃ v : Var4, x0 v ≠ x1 v := by
      by_contra h; push Not at h; exact hne_x01 (funext h)
    refine ⟨v, fun ⟨c, hc⟩ => hv ?_⟩
    have h0 := congrArg φ0 hc
    have h1 := congrArg φ1 hc
    rw [hφ0_X, AlgHom.commutes] at h0
    rw [hφ1_X, AlgHom.commutes] at h1
    exact h0.symm.trans h1
  -- Build NormSol A m (and lift to K and L)
  have hmk_zero : ∀ f : R, (∀ x ∈ S, MvPolynomial.eval x f = 0) → mk f = 0 := fun f hf => by
    have : f ∈ P := hP_min.1.2 hf
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr this
  let zA : Fin 4 → A := fun i => mk (MvPolynomial.X (.z i))
  let wA : Fin 4 → A := fun i => mk (MvPolynomial.X (.w i))
  let dpA : Pair4 → A := fun e => mk (MvPolynomial.X (.d e))
  have hdpA_val : ∀ i j : Fin 4, dVal dpA i j =
      match Pair4.ofFin i j with
      | some e => mk (MvPolynomial.X (.d e))
      | none => 0 := fun _ _ => rfl
  let solA : NormSol A m :=
    { z := zA, w := wA, dp := dpA
      fz := fun i => by
        let poly : R := MvPolynomial.X (.z i) - ∑ j ∈ univ.erase i,
          MvPolynomial.C (m j : ℂ) * ((MvPolynomial.X (.z i) - MvPolynomial.X (.z j)) *
            (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0) ^ 3)
        have h0 : mk poly = 0 := hmk_zero poly fun x hx => by
          obtain ⟨sx, hxz, _, hxd, _, _⟩ := hS_sol x hx
          simp only [poly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_X,
            MvPolynomial.eval_C, hxz]
          have hmatch : ∀ j ∈ univ.erase i,
              MvPolynomial.eval x (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0) =
              dVal sx.dp i j := by
            intro j _
            cases h : Pair4.ofFin i j with
            | none => simp [dVal, h]
            | some e => simp [dVal, h, hxd e]
          have hsum : ∑ j ∈ univ.erase i, (m j : ℂ) * ((sx.z i - sx.z j) *
              (MvPolynomial.eval x (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0)) ^ 3) =
              sx.z i := by
            conv_rhs => rw [sx.fz i]
            refine sum_congr rfl fun j hj => ?_
            rw [hmatch j hj]; simp
          rw [hsum, sub_self]
        have hmk_p : mk poly = zA i - ∑ j ∈ univ.erase i,
            algebraMap ℂ A (m j : ℂ) * ((zA i - zA j) * dVal dpA i j ^ 3) := by
          simp only [poly, map_sub, map_sum, map_mul, map_pow, zA]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          have hC : mk (MvPolynomial.C (m j : ℂ)) = algebraMap ℂ A (m j : ℂ) := rfl
          rw [hC]
          congr 2
          cases h : Pair4.ofFin i j <;> simp [dVal, dpA, h]
        rw [hmk_p, sub_eq_zero] at h0
        exact h0
      fw := fun i => by
        let poly : R := MvPolynomial.X (.w i) - ∑ j ∈ univ.erase i,
          MvPolynomial.C (m j : ℂ) * ((MvPolynomial.X (.w i) - MvPolynomial.X (.w j)) *
            (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0) ^ 3)
        have h0 : mk poly = 0 := hmk_zero poly fun x hx => by
          obtain ⟨sx, _, hxw, hxd, _, _⟩ := hS_sol x hx
          simp only [poly, map_sub, map_sum, map_mul, map_pow, MvPolynomial.eval_X,
            MvPolynomial.eval_C, hxw]
          have hmatch : ∀ j ∈ univ.erase i,
              MvPolynomial.eval x (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0) =
              dVal sx.dp i j := by
            intro j _
            cases h : Pair4.ofFin i j with
            | none => simp [dVal, h]
            | some e => simp [dVal, h, hxd e]
          have hsum : ∑ j ∈ univ.erase i, (m j : ℂ) * ((sx.w i - sx.w j) *
              (MvPolynomial.eval x (match Pair4.ofFin i j with | some e => MvPolynomial.X (.d e) | none => 0)) ^ 3) =
              sx.w i := by
            conv_rhs => rw [sx.fw i]
            refine sum_congr rfl fun j hj => ?_
            rw [hmatch j hj]; simp
          rw [hsum, sub_self]
        have hmk_p : mk poly = wA i - ∑ j ∈ univ.erase i,
            algebraMap ℂ A (m j : ℂ) * ((wA i - wA j) * dVal dpA i j ^ 3) := by
          simp only [poly, map_sub, map_sum, map_mul, map_pow, wA]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          have hC : mk (MvPolynomial.C (m j : ℂ)) = algebraMap ℂ A (m j : ℂ) := rfl
          rw [hC]
          congr 2
          cases h : Pair4.ofFin i j <;> simp [dVal, dpA, h]
        rw [hmk_p, sub_eq_zero] at h0
        exact h0
      dist_eq := fun e => by
        let poly : R := MvPolynomial.X (.d e) ^ 2 *
          (MvPolynomial.X (.z e.fst) - MvPolynomial.X (.z e.snd)) *
          (MvPolynomial.X (.w e.fst) - MvPolynomial.X (.w e.snd)) - 1
        have h0 : mk poly = 0 := hmk_zero poly fun x hx => by
          obtain ⟨sx, hxz, hxw, hxd, _, _⟩ := hS_sol x hx
          simp only [poly, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X, hxz, hxw, hxd]
          rw [sx.dist_eq e, sub_self]
        simp only [poly, map_sub, map_mul, map_pow, map_one, sub_eq_zero] at h0
        exact h0 }
  have hgaugeA : solA.z 1 - solA.z 0 = solA.w 1 - solA.w 0 := by
    let poly : R := (MvPolynomial.X (.z 1) - MvPolynomial.X (.z 0)) -
      (MvPolynomial.X (.w 1) - MvPolynomial.X (.w 0))
    have h0 : mk poly = 0 := hmk_zero poly fun x hx => by
      obtain ⟨sx, hxz, hxw, _, hg, _⟩ := hS_sol x hx
      simp only [poly, map_sub, MvPolynomial.eval_X, hxz, hxw]
      rw [hg, sub_self]
    simp only [poly, map_sub, sub_eq_zero] at h0
    exact h0
  -- Map solA into K = FractionRing A and prove U_K is constant = c0 ∈ ℝ_{>0}!
  let toK : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K
  let solK : NormSol K m :=
    { z := fun i => toK (solA.z i)
      w := fun i => toK (solA.w i)
      dp := fun e => toK (solA.dp e)
      fz := fun i => by
        have h := congrArg toK (solA.fz i)
        simp only [map_sum, map_mul, map_sub, map_pow, AlgHom.commutes] at h
        refine h.trans (sum_congr rfl fun j _ => ?_)
        have hd : toK (dVal solA.dp i j) = dVal (fun e => toK (solA.dp e)) i j := by
          cases hh : Pair4.ofFin i j <;> simp [dVal, hh]
        rw [hd]
      fw := fun i => by
        have h := congrArg toK (solA.fw i)
        simp only [map_sum, map_mul, map_sub, map_pow, AlgHom.commutes] at h
        refine h.trans (sum_congr rfl fun j _ => ?_)
        have hd : toK (dVal solA.dp i j) = dVal (fun e => toK (solA.dp e)) i j := by
          cases hh : Pair4.ofFin i j <;> simp [dVal, hh]
        rw [hd]
      dist_eq := fun e => by
        have h := congrArg toK (solA.dist_eq e)
        simpa [map_mul, map_sub, map_pow] using h }
  -- Prove D(solK.U) = 0 for every ℂ-derivation D : Derivation ℂ K K!
  have hDU_zero : ∀ D : Derivation ℂ K K, D solK.U = 0 := deriv_U_eq_zero solK
  -- Since K is generated over ℂ by the 14 vars, solK.U is algebraic over ℂ, hence in ℂ!
  have hgen_K := adjoin_fractionRing_quotient_mvPoly_eq_top P
  have hU_alg : IsAlgebraic ℂ solK.U := by
    by_contra htr
    obtain ⟨D, hD⟩ := exists_derivation_ne_zero_of_transcendental _ (Set.finite_range _) hgen_K solK.U htr
    exact hD (hDU_zero D)
  -- Since ℂ is algebraically closed, solK.U = algebraMap ℂ K c_val for some c_val : ℂ
  have hU_in_C : ∃ c_val : ℂ, solA.U = algebraMap ℂ A c_val := by
    obtain ⟨c_val, hc_val⟩ := mem_range_algebraMap_of_isAlgebraic hU_alg
    have hUK : solK.U = algebraMap A K solA.U := by
      unfold NormSol.U
      simp only [map_sum, map_mul]
      refine sum_congr rfl fun e _ => ?_
      have h1 : algebraMap A K (algebraMap ℂ A (m e.fst : ℂ)) = algebraMap ℂ K (m e.fst : ℂ) :=
        (IsScalarTower.algebraMap_apply ℂ A K _).symm
      have h2 : algebraMap A K (algebraMap ℂ A (m e.snd : ℂ)) = algebraMap ℂ K (m e.snd : ℂ) :=
        (IsScalarTower.algebraMap_apply ℂ A K _).symm
      rw [h1, h2]; rfl
    rw [hUK] at hc_val
    refine ⟨c_val, IsFractionRing.injective A K ?_⟩
    rw [← IsScalarTower.algebraMap_apply ℂ A K]
    exact hc_val.symm
  obtain ⟨c_val, hU_A⟩ := hU_in_C
  -- Evaluate at physical point x0 to identify c_val = uR ∈ ℝ_{>0} with M * uR^3 ≥ e2^3!
  obtain ⟨s0, hx0z, hx0w, hx0d, _, uR, huR_pos, huR_eq, huR_lb⟩ := hS_sol x0 hx0.1
  have hc_val_eq : c_val = (uR : ℂ) := by
    have h1 := congrArg φ0 hU_A
    rw [AlgHom.commutes] at h1
    have hφ0_U : φ0 solA.U = s0.U := by
      unfold NormSol.U
      simp only [map_sum, map_mul, AlgHom.commutes, solA, dpA, hφ0_X, hx0d]
    rw [hφ0_U, huR_eq] at h1
    exact h1.symm
  -- Lift to L = AlgebraicClosure K
  let solL0 : NormSol L m :=
    { z := fun i => toL (solA.z i)
      w := fun i => toL (solA.w i)
      dp := fun e => toL (solA.dp e)
      fz := fun i => by
        have h := congrArg toL (solA.fz i)
        simp only [map_sum, map_mul, map_sub, map_pow, AlgHom.commutes] at h
        refine h.trans (sum_congr rfl fun j _ => ?_)
        have hd : toL (dVal solA.dp i j) = dVal (fun e => toL (solA.dp e)) i j := by
          cases hh : Pair4.ofFin i j <;> simp [dVal, hh]
        rw [hd]
      fw := fun i => by
        have h := congrArg toL (solA.fw i)
        simp only [map_sum, map_mul, map_sub, map_pow, AlgHom.commutes] at h
        refine h.trans (sum_congr rfl fun j _ => ?_)
        have hd : toL (dVal solA.dp i j) = dVal (fun e => toL (solA.dp e)) i j := by
          cases hh : Pair4.ofFin i j <;> simp [dVal, hh]
        rw [hd]
      dist_eq := fun e => by
        have h := congrArg toL (solA.dist_eq e)
        simpa [map_mul, map_sub, map_pow] using h }
  have hgaugeL0 : solL0.z 1 - solL0.z 0 = solL0.w 1 - solL0.w 0 := by
    have h := congrArg toL hgaugeA
    simpa [solL0] using h
  have hUL0 : solL0.U = algebraMap ℂ L (uR : ℂ) := by
    have h := congrArg toL hU_A
    rw [hc_val_eq, AlgHom.commutes] at h
    have hUeq : solL0.U = toL solA.U := by
      unfold NormSol.U; simp only [map_sum, map_mul, AlgHom.commutes]; rfl
    rw [hUeq, h]
  -- Pick valuation subring 𝒪 of L containing ℂ with v(P_prod) ≥ 1 AND some var ∉ 𝒪!
  let P_prod : L := ∏ e' : Pair4, (solL0.z e'.fst - solL0.z e'.snd) * (solL0.w e'.fst - solL0.w e'.snd)
  have hP_ne : P_prod ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun e' _ => ?_
    intro h0
    have h1 := solL0.dist_eq e'
    rw [mul_assoc, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hex_O : ∃ 𝒪 : ValuationSubring L, (∀ c : ℂ, algebraMap ℂ L c ∈ 𝒪) ∧
      1 ≤ 𝒪.valuation P_prod ∧
      (∃ v : Var4, 1 < 𝒪.valuation (toL (mk (MvPolynomial.X v)))) := by
    by_cases hP_C : P_prod ∈ Set.range (algebraMap ℂ L)
    · obtain ⟨v0, hv0⟩ := hex_nonconst
      have hv0L : toL (mk (MvPolynomial.X v0)) ∉ Set.range (algebraMap ℂ L) := by
        rintro ⟨c, hc⟩
        apply hv0
        refine ⟨c, htoL_inj ?_⟩
        simpa [toL] using hc
      obtain ⟨𝒪, hC, hgt⟩ := exists_valuationSubring_gt_one (toL (mk (MvPolynomial.X v0))) hv0L
      obtain ⟨cP, hcP⟩ := hP_C
      have hcP_ne : cP ≠ 0 := fun h => hP_ne (by rw [← hcP, h, map_zero])
      have hvP : 𝒪.valuation P_prod = 1 := by
        rw [← hcP]
        have h1 : 𝒪.valuation (algebraMap ℂ L cP) ≤ 1 := (𝒪.valuation_le_one_iff _).mpr (hC cP)
        have h2 : 𝒪.valuation (algebraMap ℂ L cP⁻¹) ≤ 1 := (𝒪.valuation_le_one_iff _).mpr (hC cP⁻¹)
        rw [map_inv₀, map_inv₀] at h2
        have hne : 𝒪.valuation (algebraMap ℂ L cP) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap ℂ L).injective).mpr hcP_ne)
        have hpos : 0 < 𝒪.valuation (algebraMap ℂ L cP) := zero_lt_iff.mpr hne
        have hge : 1 ≤ 𝒪.valuation (algebraMap ℂ L cP) := by
          have hm := mul_le_mul_of_nonneg_right h2 hpos.le
          rw [inv_mul_cancel₀ hne, one_mul] at hm
          exact hm
        exact le_antisymm h1 hge
      exact ⟨𝒪, hC, by rw [hvP], ⟨v0, hgt⟩⟩
    · obtain ⟨𝒪, hC, hgt⟩ := exists_valuationSubring_gt_one P_prod hP_C
      have hex_var : ∃ v : Var4, 1 < 𝒪.valuation (toL (mk (MvPolynomial.X v))) := by
        by_contra hall
        push Not at hall
        have hall_mem : ∀ v : Var4, toL (mk (MvPolynomial.X v)) ∈ 𝒪 := fun v =>
          (𝒪.valuation_le_one_iff _).mp (hall v)
        have hP_mem : P_prod ∈ 𝒪 := by
          refine prod_mem fun e' _ => mul_mem (sub_mem (hall_mem (.z _)) (hall_mem (.z _)))
            (sub_mem (hall_mem (.w _)) (hall_mem (.w _)))
        exact not_le_of_gt hgt ((𝒪.valuation_le_one_iff _).mpr hP_mem)
      exact ⟨𝒪, hC, hgt.le, hex_var⟩
  obtain ⟨𝒪, hC, hP_ge, v_big, hv_big⟩ := hex_O
  have hbig : (∃ i, 1 < 𝒪.valuation (solL0.z i)) ∨ (∃ i, 1 < 𝒪.valuation (solL0.w i)) ∨
      (∃ e', 1 < 𝒪.valuation (solL0.dp e')) := by
    cases v_big with
    | z i => exact Or.inl ⟨i, hv_big⟩
    | w i => exact Or.inr (Or.inl ⟨i, hv_big⟩)
    | d e' => exact Or.inr (Or.inr ⟨e', hv_big⟩)
  exact balance_valNormSol solL0 hgaugeL0 𝒪 hC huR_pos huR_lb hUL0 hP_ge hbig


/- ## Section 6: Elementary helpers for Fin 4, ValueGroup, complex cube roots, and real inequalities -/

lemma fin4_univ_eq {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> decide

lemma fin4_sum_four {α : Type*} [AddCommMonoid α] (f : Fin 4 → α)
    {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∑ i : Fin 4, f i) = f a + f b + f c + f d := by
  rw [fin4_univ_eq hab hac had hbc hbd hcd]
  rw [Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]),
    Finset.sum_singleton]
  abel

lemma fin4_erase_three {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Finset.univ : Finset (Fin 4)).erase a = {b, c, d} := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all <;> decide

lemma fin4_exists_two_others {a b : Fin 4} (hab : a ≠ b) :
    ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma fin4_exists_fourth {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first | contradiction | decide

/-- Induced permutation on `Pair4` from any four pairwise distinct elements `(a, b, c, d) : Fin 4`. -/
noncomputable def pair4Perm {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Pair4 ≃ Pair4 := by
  let σ : Fin 4 → Fin 4 := fun i => match i with
    | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  have hσ_inj : Function.Injective σ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [σ]
  let g : Pair4 → Pair4 := fun e =>
    (Pair4.ofFin (σ e.fst) (σ e.snd)).get (Option.isSome_iff_ne_none.mpr
      (Pair4.ofFin_ne_none (hσ_inj.ne e.fst_ne_snd)))
  have hg_inj : Function.Injective g := by
    intro e1 e2 heq
    have h1 : Pair4.ofFin (σ e1.fst) (σ e1.snd) = some (g e1) := Option.some_get _ |>.symm
    have h2 : Pair4.ofFin (σ e2.fst) (σ e2.snd) = some (g e2) := Option.some_get _ |>.symm
    rw [heq] at h1
    have hp1 := (Pair4.ofFin_eq_some_iff _ _ _).mp h1
    have hp2 := (Pair4.ofFin_eq_some_iff _ _ _).mp h2
    have hpair : (e1.fst = e2.fst ∧ e1.snd = e2.snd) ∨ (e1.fst = e2.snd ∧ e1.snd = e2.fst) := by
      rcases hp1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hp2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact Or.inl ⟨hσ_inj (h1a.trans h2a.symm), hσ_inj (h1b.trans h2b.symm)⟩
      · exact Or.inr ⟨hσ_inj (h1a.trans h2b.symm), hσ_inj (h1b.trans h2a.symm)⟩
      · exact Or.inr ⟨hσ_inj (h1a.trans h2b.symm), hσ_inj (h1b.trans h2a.symm)⟩
      · exact Or.inl ⟨hσ_inj (h1a.trans h2a.symm), hσ_inj (h1b.trans h2b.symm)⟩
    cases e1 <;> cases e2 <;> simp_all [Pair4.fst, Pair4.snd]
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)

lemma pair4_prod_eq_six {α : Type*} [CommMonoid α] (f : Fin 4 → Fin 4 → α)
    (hsym : ∀ i j, f i j = f j i)
    {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∏ e : Pair4, f e.fst e.snd) =
      f a b * f a c * f b c * f a d * f b d * f c d := by
  let σ : Fin 4 → Fin 4 := fun i => match i with
    | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  let τ := pair4Perm hab hac had hbc hbd hcd
  have hτ : ∀ e : Pair4, f (τ e).fst (τ e).snd = f (σ e.fst) (σ e.snd) := by
    intro e
    have hsome : Pair4.ofFin (σ e.fst) (σ e.snd) = some (τ e) := (Option.some_get _).symm
    rcases (Pair4.ofFin_eq_some_iff _ _ _).mp hsome with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hsym]
  have h1 : (∏ e : Pair4, f e.fst e.snd) = ∏ e : Pair4, f (σ e.fst) (σ e.snd) := by
    rw [← Equiv.prod_comp τ (fun e => f e.fst e.snd)]
    exact Finset.prod_congr rfl fun e _ => hτ e
  rw [h1]
  have huniv : (Finset.univ : Finset Pair4) = {.p01, .p02, .p03, .p12, .p13, .p23} := by decide
  rw [huniv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [Pair4.fst, Pair4.snd, σ]
  ac_rfl

lemma pair4_sum_eq_six {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → α)
    (hsym : ∀ i j, f i j = f j i)
    {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (∑ e : Pair4, f e.fst e.snd) =
      f a b + f c d + f a c + f b d + f a d + f b c := by
  let σ : Fin 4 → Fin 4 := fun i => match i with
    | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d
  let τ := pair4Perm hab hac had hbc hbd hcd
  have hτ : ∀ e : Pair4, f (τ e).fst (τ e).snd = f (σ e.fst) (σ e.snd) := by
    intro e
    have hsome : Pair4.ofFin (σ e.fst) (σ e.snd) = some (τ e) := (Option.some_get _).symm
    rcases (Pair4.ofFin_eq_some_iff _ _ _).mp hsome with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hsym]
  have h1 : (∑ e : Pair4, f e.fst e.snd) = ∑ e : Pair4, f (σ e.fst) (σ e.snd) := by
    rw [← Equiv.sum_comp τ (fun e => f e.fst e.snd)]
    exact Finset.sum_congr rfl fun e _ => hτ e
  rw [h1]
  have huniv : (Finset.univ : Finset Pair4) = {.p01, .p02, .p03, .p12, .p13, .p23} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Pair4.fst, Pair4.snd, σ]
  ac_rfl

/- ### ValueGroup order helpers -/

lemma vg_pow_lt_pow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    (hab : a < b) : ∀ n : ℕ, 0 < n → a ^ n < b ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ m =>
      have hk : a ^ (m + 1) < b ^ (m + 1) := ih (Nat.succ_pos m)
      have hb_pos : 0 < b := lt_of_le_of_lt zero_le hab
      rw [pow_succ a (m + 1), pow_succ b (m + 1)]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hab.le) (mul_lt_mul_of_pos_right hk hb_pos)

lemma vg_le_of_pow_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt; push Not at hlt
  exact not_le_of_gt (vg_pow_lt_pow hlt n hn) h

lemma vg_eq_of_pow_eq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    {n : ℕ} (hn : 0 < n) (h : a ^ n = b ^ n) : a = b :=
  le_antisymm (vg_le_of_pow_le hn h.le) (vg_le_of_pow_le hn h.symm.le)

lemma vg_mul_lt_mul_of_lt_of_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b c d : Γ} (hab : a < b) (hcd : c ≤ d) (hd : 0 < d) : a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hcd) (mul_lt_mul_of_pos_right hab hd)

lemma vg_mul_lt_mul_of_le_of_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b c d : Γ} (hab : a ≤ b) (hcd : c < d) (hb : 0 < b) : a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' hab le_rfl) (mul_lt_mul_of_pos_left hcd hb)

lemma vg_eq_of_le_and_mul_eq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b c d : Γ} (hac : a ≤ c) (hbd : b ≤ d) (hc : 0 < c) (hd : 0 < d)
    (heq : a * b = c * d) : a = c ∧ b = d := by
  constructor
  · by_contra hne
    exact ne_of_lt (vg_mul_lt_mul_of_lt_of_le (lt_of_le_of_ne hac hne) hbd hd) heq
  · by_contra hne
    exact ne_of_lt (vg_mul_lt_mul_of_le_of_lt hac (lt_of_le_of_ne hbd hne) hc) heq

lemma vg_inv_le_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    (ha : 0 < a) : a⁻¹ ≤ b ↔ 1 ≤ a * b := by
  constructor
  · intro h
    calc (1 : Γ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
      _ ≤ a * b := mul_le_mul' le_rfl h
  · intro h
    calc a⁻¹ = a⁻¹ * 1 := (mul_one _).symm
      _ ≤ a⁻¹ * (a * b) := mul_le_mul' le_rfl h
      _ = (a⁻¹ * a) * b := (mul_assoc _ _ _).symm
      _ = b := by rw [inv_mul_cancel₀ ha.ne', one_mul]

lemma vg_le_inv_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ}
    (hb : 0 < b) : a ≤ b⁻¹ ↔ a * b ≤ 1 := by
  constructor
  · intro h
    calc a * b ≤ b⁻¹ * b := mul_le_mul' h le_rfl
      _ = 1 := inv_mul_cancel₀ hb.ne'
  · intro h
    calc a = a * (b * b⁻¹) := by rw [mul_inv_cancel₀ hb.ne', mul_one]
      _ = (a * b) * b⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ 1 * b⁻¹ := mul_le_mul' h le_rfl
      _ = b⁻¹ := one_mul _

lemma vg_lt_one_of_one_lt_inv {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a : Γ}
    (ha : 1 < a) : a⁻¹ < 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  by_contra hge; push Not at hge
  have hgt : 1 < a⁻¹ * a := by
    calc (1 : Γ) = 1 * 1 := (one_mul 1).symm
      _ < 1 * a := mul_lt_mul_of_pos_left ha zero_lt_one
      _ ≤ a⁻¹ * a := mul_le_mul' hge le_rfl
  exact ne_of_gt hgt h1

lemma val_add_eq_of_lt {L : Type*} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {a b : L} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (v.map_add a b).trans (max_le le_rfl h.le)
  · have h1 : a = (a + b) + (-b) := by ring
    have h2 : v a ≤ max (v (a + b)) (v (-b)) := by
      conv_lhs => rw [h1]
      exact v.map_add (a + b) (-b)
    rw [v.map_neg] at h2
    rcases le_max_iff.mp h2 with hle | hle
    · exact hle
    · exact (not_le_of_gt h hle).elim

lemma val_sum_eq_of_unique_max {L : Type*} [Field L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {ι : Type*} [DecidableEq ι] (v : Valuation L Γ) (s : Finset ι) (f : ι → L)
    {i0 : ι} (hi0 : i0 ∈ s) (hmax : ∀ j ∈ s, j ≠ i0 → v (f j) < v (f i0)) :
    v (∑ i ∈ s, f i) = v (f i0) := by
  have hsplit : ∑ i ∈ s, f i = f i0 + ∑ j ∈ s.erase i0, f j := (Finset.add_sum_erase s f hi0).symm
  rw [hsplit]
  by_cases hemp : s.erase i0 = ∅
  · rw [hemp, Finset.sum_empty, add_zero]
  · apply val_add_eq_of_lt
    obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hpos : 0 < v (f i0) := lt_of_le_of_lt zero_le (hmax j0 (Finset.mem_of_mem_erase hj0) (Finset.ne_of_mem_erase hj0))
    have hlt' : ∀ t : Finset ι, (∀ j ∈ t, v (f j) < v (f i0)) → v (∑ j ∈ t, f j) < v (f i0) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; rw [Finset.sum_empty, map_zero]; exact hpos
      | @insert a t ha ih =>
        intro ht
        rw [Finset.sum_insert ha]
        exact (v.map_add _ _).trans_lt (max_lt (ht a (Finset.mem_insert_self a t))
          (ih fun j hj => ht j (Finset.mem_insert_of_mem hj)))
    exact hlt' (s.erase i0) (fun j hj => hmax j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

/- ### Complex cube roots and real D1 / D10 inequalities -/

lemma cube_root_in_C {k : Type*} [Field k] (c2k : ℂ →+* k)
    {x : k} {r : ℝ} (hr : 0 < r) (hx3 : x ^ 3 = c2k (r : ℂ)) :
    ∃ z : ℂ, c2k z = x ∧ ‖z‖ = Real.rpow r (1 / 3 : ℝ) := by
  set ρ := Real.rpow r (1 / 3 : ℝ)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hr _
  have hρ3 : ρ ^ 3 = r := by
    calc ρ ^ (3 : ℕ) = Real.rpow ρ ((3 : ℕ) : ℝ) := (Real.rpow_natCast ρ 3).symm
      _ = Real.rpow r ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
          (Real.rpow_mul hr.le (1 / 3 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = Real.rpow r 1 := by norm_num
      _ = r := Real.rpow_one r
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    apply Complex.ext
    · simp only [ω, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith only [hs]
    · simp only [ω, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have hω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [ω]
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith only [hs]
    nlinarith only [hsq, norm_nonneg ω]
  have hfac : (x - c2k (ρ : ℂ)) * (x - c2k ((ρ : ℂ) * ω)) * (x - c2k ((ρ : ℂ) * ω ^ 2)) = 0 := by
    have h1 : (x - c2k (ρ : ℂ)) * (x - c2k ((ρ : ℂ) * ω)) * (x - c2k ((ρ : ℂ) * ω ^ 2)) =
        x ^ 3 - c2k ((ρ : ℂ) ^ 3) -
          c2k ((ρ : ℂ) * (ω ^ 2 + ω + 1)) * x ^ 2 +
          c2k ((ρ : ℂ) ^ 2 * ω * (ω ^ 2 + ω + 1)) * x -
          c2k ((ρ : ℂ) ^ 3 * (ω ^ 3 - 1)) := by
      simp only [map_mul, map_add, map_sub, map_pow, map_one]; ring
    rw [h1, hω_sq, hω_cube]
    have hρ3C : (ρ : ℂ) ^ 3 = (r : ℂ) := by exact_mod_cast hρ3
    rw [hρ3C, hx3]; simp
  simp only [mul_eq_zero] at hfac
  rcases hfac with (h0 | h1) | h2
  · refine ⟨(ρ : ℂ), (sub_eq_zero.mp h0).symm, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
  · refine ⟨(ρ : ℂ) * ω, (sub_eq_zero.mp h1).symm, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, hω_norm, mul_one]
  · refine ⟨(ρ : ℂ) * ω ^ 2, (sub_eq_zero.mp h2).symm, ?_⟩
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, hω_norm, one_pow, mul_one]

lemma rpow_one_third_le {t : ℝ} (ht : 0 < t) :
    Real.rpow t (1 / 3 : ℝ) ≤ 1 + (t - 1) / 3 := by
  set u := Real.rpow t (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu3 : u ^ 3 = t := by
    calc u ^ (3 : ℕ) = Real.rpow u ((3 : ℕ) : ℝ) := (Real.rpow_natCast u 3).symm
      _ = Real.rpow t ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
          (Real.rpow_mul ht.le (1 / 3 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = Real.rpow t 1 := by norm_num
      _ = t := Real.rpow_one t
  have hpoly : 0 ≤ (u - 1) ^ 2 * (u + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [hu3, hpoly]

lemma rpow_two_thirds_le {t : ℝ} (ht : 0 < t) :
    Real.rpow t (2 / 3 : ℝ) ≤ (1 + 2 * t) / 3 := by
  set u := Real.rpow t (1 / 3 : ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos ht _
  have hu3 : u ^ 3 = t := by
    calc u ^ (3 : ℕ) = Real.rpow u ((3 : ℕ) : ℝ) := (Real.rpow_natCast u 3).symm
      _ = Real.rpow t ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) :=
          (Real.rpow_mul ht.le (1 / 3 : ℝ) ((3 : ℕ) : ℝ)).symm
      _ = Real.rpow t 1 := by norm_num
      _ = t := Real.rpow_one t
  have hu2 : u ^ 2 = Real.rpow t (2 / 3 : ℝ) := by
    calc u ^ (2 : ℕ) = Real.rpow u ((2 : ℕ) : ℝ) := (Real.rpow_natCast u 2).symm
      _ = Real.rpow t ((1 / 3 : ℝ) * ((2 : ℕ) : ℝ)) :=
          (Real.rpow_mul ht.le (1 / 3 : ℝ) ((2 : ℕ) : ℝ)).symm
      _ = Real.rpow t (2 / 3 : ℝ) := by norm_num
  have hpoly : 0 ≤ (u - 1) ^ 2 * (2 * u + 1) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [hu2, hu3, hpoly]

lemma rpow_five_thirds_pair_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * Real.rpow x (2 / 3 : ℝ) + (1 - x) * Real.rpow (1 - x) (2 / 3 : ℝ) ≤
      1 - (4 / 3 : ℝ) * (x * (1 - x)) := by
  have h1 := rpow_two_thirds_le hx0
  have h2 := rpow_two_thirds_le (show 0 < 1 - x by linarith)
  nlinarith only [h1, h2, hx0, hx1]

lemma kill_D1_ineq {ma mb mc md c0 : ℝ}
    (hma : 0 < ma) (hmb : 0 < mb) (hmc : 0 < mc) (hmd : 0 < md) (hc0 : 0 < c0)
    (hc0_le : c0 ≤ ma * mb * Real.rpow (ma + mb)⁻¹ (1 / 3 : ℝ) +
      mc * md * Real.rpow (mc + md)⁻¹ (1 / 3 : ℝ)) :
    (ma + mb + mc + md) * c0 ^ 3 <
      (ma * mb + mc * md + ma * mc + ma * md + mb * mc + mb * md) ^ 3 := by
  set A := ma + mb
  set B := mc + md
  set M := A + B
  set e2 := ma * mb + mc * md + A * B
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hM : 0 < M := by linarith
  have hM13 : 0 < Real.rpow M (1 / 3 : ℝ) := Real.rpow_pos_of_pos hM _
  have h1 : Real.rpow M (1 / 3 : ℝ) * Real.rpow A⁻¹ (1 / 3 : ℝ) ≤ 1 + B / (3 * A) := by
    have hmul : Real.rpow M (1 / 3 : ℝ) * Real.rpow A⁻¹ (1 / 3 : ℝ) = Real.rpow (M / A) (1 / 3 : ℝ) := by
      calc M ^ (1 / 3 : ℝ) * A⁻¹ ^ (1 / 3 : ℝ)
          = (M * A⁻¹) ^ (1 / 3 : ℝ) := (Real.mul_rpow hM.le (inv_nonneg.mpr hA.le)).symm
        _ = (M / A) ^ (1 / 3 : ℝ) := by rw [div_eq_mul_inv M A]
    rw [hmul]
    have hle := rpow_one_third_le (div_pos hM hA)
    have hrew : 1 + (M / A - 1) / 3 = 1 + B / (3 * A) := by
      have : M = A + B := rfl; rw [this]; field_simp [hA.ne']; ring
    linarith
  have h2 : Real.rpow M (1 / 3 : ℝ) * Real.rpow B⁻¹ (1 / 3 : ℝ) ≤ 1 + A / (3 * B) := by
    have hmul : Real.rpow M (1 / 3 : ℝ) * Real.rpow B⁻¹ (1 / 3 : ℝ) = Real.rpow (M / B) (1 / 3 : ℝ) := by
      calc M ^ (1 / 3 : ℝ) * B⁻¹ ^ (1 / 3 : ℝ)
          = (M * B⁻¹) ^ (1 / 3 : ℝ) := (Real.mul_rpow hM.le (inv_nonneg.mpr hB.le)).symm
        _ = (M / B) ^ (1 / 3 : ℝ) := by rw [div_eq_mul_inv M B]
    rw [hmul]
    have hle := rpow_one_third_le (div_pos hM hB)
    have hrew : 1 + (M / B - 1) / 3 = 1 + A / (3 * B) := by
      have : M = A + B := rfl; rw [this]; field_simp [hB.ne']; ring
    linarith
  have hab_le : ma * mb ≤ A ^ 2 / 4 := by
    have : 0 ≤ (ma - mb) ^ 2 := sq_nonneg _
    nlinarith only [this, show A = ma + mb from rfl]
  have hcd_le : mc * md ≤ B ^ 2 / 4 := by
    have : 0 ≤ (mc - md) ^ 2 := sq_nonneg _
    nlinarith only [this, show B = mc + md from rfl]
  have hterm1 : ma * mb * (B / (3 * A)) ≤ A * B / 12 := by
    have h3A : 0 < 3 * A := by linarith
    have hmul := mul_le_mul_of_nonneg_right hab_le (div_nonneg hB.le h3A.le)
    have hsimp : A ^ 2 / 4 * (B / (3 * A)) = A * B / 12 := by field_simp [hA.ne']; ring
    linarith
  have hterm2 : mc * md * (A / (3 * B)) ≤ A * B / 12 := by
    have h3B : 0 < 3 * B := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcd_le (div_nonneg hA.le h3B.le)
    have hsimp : B ^ 2 / 4 * (A / (3 * B)) = A * B / 12 := by field_simp [hB.ne']; ring
    linarith
  have hM13_c0 : Real.rpow M (1 / 3 : ℝ) * c0 < e2 := by
    have hmul := mul_le_mul_of_nonneg_left hc0_le hM13.le
    have hlt1 : Real.rpow M (1 / 3 : ℝ) * (ma * mb * Real.rpow A⁻¹ (1 / 3 : ℝ)) ≤
        ma * mb * (1 + B / (3 * A)) := by
      have : Real.rpow M (1 / 3 : ℝ) * (ma * mb * Real.rpow A⁻¹ (1 / 3 : ℝ)) =
          ma * mb * (Real.rpow M (1 / 3 : ℝ) * Real.rpow A⁻¹ (1 / 3 : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h1 (mul_pos hma hmb).le
    have hlt2 : Real.rpow M (1 / 3 : ℝ) * (mc * md * Real.rpow B⁻¹ (1 / 3 : ℝ)) ≤
        mc * md * (1 + A / (3 * B)) := by
      have : Real.rpow M (1 / 3 : ℝ) * (mc * md * Real.rpow B⁻¹ (1 / 3 : ℝ)) =
          mc * md * (Real.rpow M (1 / 3 : ℝ) * Real.rpow B⁻¹ (1 / 3 : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h2 (mul_pos hmc hmd).le
    have hAB : 0 < A * B := mul_pos hA hB
    nlinarith only [hmul, hlt1, hlt2, hterm1, hterm2, hAB, show e2 = ma * mb + mc * md + A * B from rfl]
  have hpow : (Real.rpow M (1 / 3 : ℝ) * c0) ^ 3 < e2 ^ 3 :=
    pow_lt_pow_left₀ hM13_c0 (mul_pos hM13 hc0).le (by norm_num)
  have hM3 : Real.rpow M (1 / 3 : ℝ) ^ 3 = M := by
    calc Real.rpow M (1 / 3 : ℝ) ^ (3 : ℕ) = Real.rpow (Real.rpow M (1 / 3 : ℝ)) ((3 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 3).symm
      _ = Real.rpow M ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hM.le _ _).symm
      _ = Real.rpow M 1 := by norm_num
      _ = M := Real.rpow_one M
  rw [mul_pow, hM3] at hpow
  have hM_eq : M = ma + mb + mc + md := by ring
  have he2_eq : e2 = ma * mb + mc * md + ma * mc + ma * md + mb * mc + mb * md := by ring
  rw [← hM_eq, ← he2_eq]; exact hpow

lemma kill_D10_ineq {ma mb mc md c0 : ℝ}
    (hma : 0 < ma) (hmb : 0 < mb) (hmc : 0 < mc) (hmd : 0 < md) (hc0 : 0 < c0)
    (hmass : ma * md = mb * mc)
    (hc0_le : c0 ≤ ma * mb * Real.rpow (ma + mb)⁻¹ (1 / 3 : ℝ) +
      mc * md * Real.rpow (mc + md)⁻¹ (1 / 3 : ℝ) +
      ma * mc * Real.rpow (ma + mc)⁻¹ (1 / 3 : ℝ) +
      mb * md * Real.rpow (mb + md)⁻¹ (1 / 3 : ℝ)) :
    (ma + mb + mc + md) * c0 ^ 3 <
      (ma * mb + mc * md + ma * mc + ma * md + mb * mc + mb * md) ^ 3 := by
  set M := ma + mb + mc + md
  set e2 := ma * mb + mc * md + ma * mc + ma * md + mb * mc + mb * md
  have hM : 0 < M := by linarith
  set ta := ma / M; set tb := mb / M; set tc := mc / M; set td := md / M
  have hta : 0 < ta := div_pos hma hM; have htb : 0 < tb := div_pos hmb hM
  have htc : 0 < tc := div_pos hmc hM; have htd : 0 < td := div_pos hmd hM
  have hsum1 : ta + tb + tc + td = 1 := by simp only [ta, tb, tc, td]; field_simp [hM.ne']; ring
  have htmass : ta * td = tb * tc := by simp only [ta, tb, tc, td]; field_simp [hM.ne']; linarith
  set x := ta + tb; set y := ta + tc
  have hx0 : 0 < x := by linarith
  have hx1 : x < 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := by linarith
  have h1mx : 1 - x = tc + td := by linarith
  have h1my : 1 - y = tb + td := by linarith
  have hta_xy : ta = x * y := by
    have : x * y = ta * (ta + tb + tc + td) + (tb * tc - ta * td) := by ring
    rw [hsum1, htmass] at this; linarith
  have htb_xy : tb = x * (1 - y) := by nlinarith only [hta_xy, show x = ta + tb from rfl]
  have htc_xy : tc = (1 - x) * y := by nlinarith only [hta_xy, show y = ta + tc from rfl]
  have htd_xy : td = (1 - x) * (1 - y) := by nlinarith only [hta_xy, htb_xy, htc_xy, hsum1]
  have hM13 : 0 < Real.rpow M (1 / 3 : ℝ) := Real.rpow_pos_of_pos hM _
  have hterm_id : ∀ u v : ℝ, 0 < u → 0 < v →
      Real.rpow M (1 / 3 : ℝ) * (u * v * Real.rpow (u + v)⁻¹ (1 / 3 : ℝ)) / M ^ 2 =
      ((u / M) * (v / M) / ((u / M) + (v / M))) * Real.rpow ((u / M) + (v / M)) (2 / 3 : ℝ) := by
    intro u v hu hv
    have huv : 0 < u + v := by linarith
    have hs_eq : u / M + v / M = (u + v) / M := by ring
    have hrpow : Real.rpow ((u + v) / M) (2 / 3 : ℝ) =
        ((u + v) / M) * Real.rpow (M / (u + v)) (1 / 3 : ℝ) := by
      have hpos : 0 < (u + v) / M := div_pos huv hM
      calc ((u + v) / M) ^ (2 / 3 : ℝ)
          = ((u + v) / M) ^ ((1 : ℝ) + (-(1 / 3 : ℝ))) := by norm_num
        _ = ((u + v) / M) ^ (1 : ℝ) * ((u + v) / M) ^ (-(1 / 3 : ℝ)) := Real.rpow_add hpos _ _
        _ = ((u + v) / M) * (((u + v) / M)⁻¹ ^ (1 / 3 : ℝ)) := by
            rw [Real.rpow_one, Real.rpow_neg hpos.le, Real.inv_rpow hpos.le]
        _ = ((u + v) / M) * (M / (u + v)) ^ (1 / 3 : ℝ) := by rw [inv_div]
    have hmul_rpow : Real.rpow M (1 / 3 : ℝ) * Real.rpow (u + v)⁻¹ (1 / 3 : ℝ) =
        Real.rpow (M / (u + v)) (1 / 3 : ℝ) := by
      calc M ^ (1 / 3 : ℝ) * (u + v)⁻¹ ^ (1 / 3 : ℝ)
          = (M * (u + v)⁻¹) ^ (1 / 3 : ℝ) := (Real.mul_rpow hM.le (inv_nonneg.mpr huv.le)).symm
        _ = (M / (u + v)) ^ (1 / 3 : ℝ) := by rw [div_eq_mul_inv M (u + v)]
    rw [hs_eq, hrpow]
    calc Real.rpow M (1 / 3 : ℝ) * (u * v * Real.rpow (u + v)⁻¹ (1 / 3 : ℝ)) / M ^ 2
        = (u * v / M ^ 2) * (Real.rpow M (1 / 3 : ℝ) * Real.rpow (u + v)⁻¹ (1 / 3 : ℝ)) := by ring
      _ = (u * v / M ^ 2) * Real.rpow (M / (u + v)) (1 / 3 : ℝ) := by rw [hmul_rpow]
      _ = (u / M * (v / M) / ((u + v) / M)) * (((u + v) / M) * Real.rpow (M / (u + v)) (1 / 3 : ℝ)) := by
          field_simp [huv.ne', hM.ne']
  have h1 := hterm_id ma mb hma hmb
  have h2 := hterm_id mc md hmc hmd
  have h3 := hterm_id ma mc hma hmc
  have h4 := hterm_id mb md hmb hmd
  have hcoeff1 : ta * tb / x = x * (y * (1 - y)) := by rw [hta_xy, htb_xy]; field_simp [hx0.ne']
  have hcoeff2 : tc * td / (1 - x) = (1 - x) * (y * (1 - y)) := by
    rw [htc_xy, htd_xy]; field_simp [(show 1 - x ≠ 0 by linarith)]
  have hcoeff3 : ta * tc / y = y * (x * (1 - x)) := by rw [hta_xy, htc_xy]; field_simp [hy0.ne']
  have hcoeff4 : tb * td / (1 - y) = (1 - y) * (x * (1 - x)) := by
    rw [htb_xy, htd_xy]; field_simp [(show 1 - y ≠ 0 by linarith)]
  have hU_le : Real.rpow M (1 / 3 : ℝ) * c0 / M ^ 2 ≤
      (y * (1 - y)) * (x * Real.rpow x (2 / 3 : ℝ) + (1 - x) * Real.rpow (1 - x) (2 / 3 : ℝ)) +
      (x * (1 - x)) * (y * Real.rpow y (2 / 3 : ℝ) + (1 - y) * Real.rpow (1 - y) (2 / 3 : ℝ)) := by
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc0_le hM13.le) (sq_nonneg M)
    have hsplit : Real.rpow M (1 / 3 : ℝ) * (ma * mb * Real.rpow (ma + mb)⁻¹ (1 / 3 : ℝ) +
          mc * md * Real.rpow (mc + md)⁻¹ (1 / 3 : ℝ) +
          ma * mc * Real.rpow (ma + mc)⁻¹ (1 / 3 : ℝ) +
          mb * md * Real.rpow (mb + md)⁻¹ (1 / 3 : ℝ)) / M ^ 2 =
        Real.rpow M (1 / 3 : ℝ) * (ma * mb * Real.rpow (ma + mb)⁻¹ (1 / 3 : ℝ)) / M ^ 2 +
        Real.rpow M (1 / 3 : ℝ) * (mc * md * Real.rpow (mc + md)⁻¹ (1 / 3 : ℝ)) / M ^ 2 +
        Real.rpow M (1 / 3 : ℝ) * (ma * mc * Real.rpow (ma + mc)⁻¹ (1 / 3 : ℝ)) / M ^ 2 +
        Real.rpow M (1 / 3 : ℝ) * (mb * md * Real.rpow (mb + md)⁻¹ (1 / 3 : ℝ)) / M ^ 2 := by ring
    rw [hsplit, h1, h2, h3, h4] at hmul
    change Real.rpow M (1 / 3 : ℝ) * c0 / M ^ 2 ≤
        ta * tb / (ta + tb) * Real.rpow (ta + tb) (2 / 3 : ℝ) +
        tc * td / (tc + td) * Real.rpow (tc + td) (2 / 3 : ℝ) +
        ta * tc / (ta + tc) * Real.rpow (ta + tc) (2 / 3 : ℝ) +
        tb * td / (tb + td) * Real.rpow (tb + td) (2 / 3 : ℝ) at hmul
    rw [show ta + tb = x from rfl, ← h1mx, show ta + tc = y from rfl, ← h1my,
      hcoeff1, hcoeff2, hcoeff3, hcoeff4] at hmul
    linarith
  have hpx := rpow_five_thirds_pair_le hx0 hx1
  have hpy := rpow_five_thirds_pair_le hy0 hy1
  have hxx : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have hyy : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have he2_xy : e2 / M ^ 2 = x * (1 - x) + y * (1 - y) - 2 * (x * (1 - x) * (y * (1 - y))) := by
    have h1 : e2 / M ^ 2 = ta * tb + tc * td + ta * tc + tb * td + ta * td + tb * tc := by
      simp only [e2, ta, tb, tc, td]; field_simp [hM.ne']; ring
    rw [h1, hta_xy, htb_xy, htc_xy, htd_xy]; ring
  have hstrict : Real.rpow M (1 / 3 : ℝ) * c0 / M ^ 2 < e2 / M ^ 2 := by
    have hA := mul_le_mul_of_nonneg_left hpx hyy.le
    have hB := mul_le_mul_of_nonneg_left hpy hxx.le
    have hprod_pos : 0 < x * (1 - x) * (y * (1 - y)) := mul_pos hxx hyy
    nlinarith only [hU_le, hA, hB, he2_xy, hprod_pos]
  have hM13_c0 : Real.rpow M (1 / 3 : ℝ) * c0 < e2 :=
    (div_lt_div_iff_of_pos_right (sq_pos_of_pos hM)).mp hstrict
  have hpow : (Real.rpow M (1 / 3 : ℝ) * c0) ^ 3 < e2 ^ 3 :=
    pow_lt_pow_left₀ hM13_c0 (mul_pos hM13 hc0).le (by norm_num)
  have hM3 : Real.rpow M (1 / 3 : ℝ) ^ 3 = M := by
    calc Real.rpow M (1 / 3 : ℝ) ^ (3 : ℕ) = Real.rpow (Real.rpow M (1 / 3 : ℝ)) ((3 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 3).symm
      _ = Real.rpow M ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := (Real.rpow_mul hM.le _ _).symm
      _ = Real.rpow M 1 := by norm_num
      _ = M := Real.rpow_one M
  rw [mul_pow, hM3] at hpow
  exact hpow

/- ## Section 7: Modular Albouy-Kaloshin diagram analysis for `ValNormSol m` -/

namespace ValNormSol

section AK

variable {m : Fin 4 → ℝ} (V : ValNormSol m)

local instance (V : ValNormSol m) : Field V.L := V.instField
local instance (V : ValNormSol m) : Algebra ℂ V.L := V.instAlg
local instance (V : ValNormSol m) : IsAlgClosed V.L := V.instClosed

noncomputable abbrev v : Valuation V.L V.𝒪.ValueGroup := V.𝒪.valuation
abbrev k : Type := IsLocalRing.ResidueField V.𝒪
noncomputable abbrev π : V.𝒪 →+* V.k := IsLocalRing.residue V.𝒪

noncomputable def c2O : ℂ →+* V.𝒪 where
  toFun c := ⟨algebraMap ℂ V.L c, V.C_mem c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

noncomputable def c2k : ℂ →+* V.k := V.π.comp V.c2O

lemma c2k_inj : Function.Injective V.c2k := V.c2k.injective

noncomputable def E : V.𝒪.ValueGroup := V.v V.e
noncomputable def S : V.𝒪.ValueGroup := V.v V.s

lemma S_mul_S : V.S * V.S = V.E := by
  change V.v V.s * V.v V.s = V.v V.e
  rw [← map_mul, V.hs2]

lemma one_lt_E : (1 : V.𝒪.ValueGroup) < V.E := V.he_gt
lemma E_pos : (0 : V.𝒪.ValueGroup) < V.E := zero_lt_one.trans V.one_lt_E

lemma v_div_e_lt_one_iff {x : V.L} : V.v (x / V.e) < 1 ↔ V.v x < V.E := by
  rw [map_div₀]; exact div_lt_one₀ V.E_pos

lemma one_lt_S : (1 : V.𝒪.ValueGroup) < V.S := by
  by_contra hle; push Not at hle
  have : V.S * V.S ≤ 1 := by
    calc V.S * V.S ≤ 1 * 1 := mul_le_mul' hle hle
      _ = 1 := one_mul 1
  rw [V.S_mul_S] at this
  exact not_le_of_gt V.one_lt_E this

lemma S_pos : (0 : V.𝒪.ValueGroup) < V.S := zero_lt_one.trans V.one_lt_S
lemma S_inv_lt_one : V.S⁻¹ < (1 : V.𝒪.ValueGroup) := vg_lt_one_of_one_lt_inv V.one_lt_S
lemma E_inv_lt_one : V.E⁻¹ < (1 : V.𝒪.ValueGroup) := vg_lt_one_of_one_lt_inv V.one_lt_E

lemma v_C {c : ℂ} (hc : c ≠ 0) : V.v (algebraMap ℂ V.L c) = 1 := by
  have h1 : V.v (algebraMap ℂ V.L c) ≤ 1 := (V.𝒪.valuation_le_one_iff _).mpr (V.C_mem c)
  have h2 : V.v (algebraMap ℂ V.L c⁻¹) ≤ 1 := (V.𝒪.valuation_le_one_iff _).mpr (V.C_mem c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.v (algebraMap ℂ V.L c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap ℂ V.L).injective).mpr hc)
  have hge : (1 : V.𝒪.ValueGroup) ≤ V.v (algebraMap ℂ V.L c) := by
    calc (1 : V.𝒪.ValueGroup) = V.v (algebraMap ℂ V.L c)⁻¹ * V.v (algebraMap ℂ V.L c) := (inv_mul_cancel₀ hne).symm
      _ ≤ 1 * V.v (algebraMap ℂ V.L c) := mul_le_mul' h2 le_rfl
      _ = V.v (algebraMap ℂ V.L c) := one_mul _
  exact le_antisymm h1 hge

lemma v_m (hm : ∀ i, 0 < m i) (i : Fin 4) : V.v (algebraMap ℂ V.L (m i : ℂ)) = 1 :=
  V.v_C (Complex.ofReal_ne_zero.mpr (hm i).ne')

noncomputable def res (x : V.L) (hx : V.v x ≤ 1) : V.k :=
  V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩

lemma res_eq_zero_iff {x : V.L} (hx : V.v x ≤ 1) : V.res x hx = 0 ↔ V.v x < 1 := by
  change V.π ⟨x, _⟩ = 0 ↔ V.v x < 1
  rw [IsLocalRing.residue_eq_zero_iff]
  exact V.𝒪.valuation_lt_one_iff ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩

lemma res_eq_of_eq {x y : V.L} (hx : V.v x ≤ 1) (hy : V.v y ≤ 1) (h : x = y) :
    V.res x hx = V.res y hy := by subst h; rfl

lemma res_add {x y : V.L} (hx : V.v x ≤ 1) (hy : V.v y ≤ 1) (hxy : V.v (x + y) ≤ 1) :
    V.res (x + y) hxy = V.res x hx + V.res y hy :=
  map_add V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩ ⟨y, (V.𝒪.valuation_le_one_iff y).mp hy⟩

lemma res_sub {x y : V.L} (hx : V.v x ≤ 1) (hy : V.v y ≤ 1) (hxy : V.v (x - y) ≤ 1) :
    V.res (x - y) hxy = V.res x hx - V.res y hy :=
  map_sub V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩ ⟨y, (V.𝒪.valuation_le_one_iff y).mp hy⟩

lemma res_neg {x : V.L} (hx : V.v x ≤ 1) (hnx : V.v (-x) ≤ 1) :
    V.res (-x) hnx = -V.res x hx :=
  map_neg V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩

lemma res_mul {x y : V.L} (hx : V.v x ≤ 1) (hy : V.v y ≤ 1) (hxy : V.v (x * y) ≤ 1) :
    V.res (x * y) hxy = V.res x hx * V.res y hy :=
  map_mul V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩ ⟨y, (V.𝒪.valuation_le_one_iff y).mp hy⟩

lemma res_pow {x : V.L} (hx : V.v x ≤ 1) (n : ℕ) (hxn : V.v (x ^ n) ≤ 1) :
    V.res (x ^ n) hxn = V.res x hx ^ n :=
  map_pow V.π ⟨x, (V.𝒪.valuation_le_one_iff x).mp hx⟩ n

lemma res_C (c : ℂ) (hc : V.v (algebraMap ℂ V.L c) ≤ 1) :
    V.res (algebraMap ℂ V.L c) hc = V.c2k c := rfl

lemma res_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → V.L) (g : ι → V.k)
    (hfg : ∀ i ∈ s, ∃ hi : V.v (f i) ≤ 1, V.res (f i) hi = g i) :
    ∃ hsum : V.v (∑ i ∈ s, f i) ≤ 1, V.res (∑ i ∈ s, f i) hsum = ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simp only [Finset.sum_empty]; change V.π 0 = 0; exact map_zero V.π
  | @insert a t ha ih =>
    obtain ⟨ha1, hga⟩ := hfg a (Finset.mem_insert_self a t)
    obtain ⟨ht1, hgt⟩ := ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hsum1 : V.v (∑ i ∈ insert a t, f i) ≤ 1 := by
      rw [Finset.sum_insert ha]; exact (V.v.map_add _ _).trans (max_le ha1 ht1)
    refine ⟨hsum1, ?_⟩
    calc V.res (∑ i ∈ insert a t, f i) hsum1
        = V.res (f a + ∑ i ∈ t, f i) (by rwa [← Finset.sum_insert ha]) :=
            V.res_eq_of_eq _ _ (Finset.sum_insert ha)
      _ = V.res (f a) ha1 + V.res (∑ i ∈ t, f i) ht1 := V.res_add ha1 ht1 _
      _ = g a + ∑ i ∈ t, g i := by rw [hga, hgt]
      _ = ∑ i ∈ insert a t, g i := (Finset.sum_insert ha).symm

-- Coordinate shorthands
abbrev z (i : Fin 4) : V.L := V.sol.z i
abbrev w (i : Fin 4) : V.L := V.sol.w i
abbrev d (i j : Fin 4) : V.L := V.sol.d i j
abbrev mC (i : Fin 4) : V.L := algebraMap ℂ V.L (m i : ℂ)
def Z (i j : Fin 4) : V.L := (V.z i - V.z j) * V.d i j ^ 3
def W (i j : Fin 4) : V.L := (V.w i - V.w j) * V.d i j ^ 3
def r2 (i j : Fin 4) : V.L := (V.z i - V.z j) * (V.w i - V.w j)

lemma Z_symm (i j : Fin 4) : V.Z j i = -V.Z i j := by simp only [Z, d, V.sol.d_symm j i]; ring
lemma W_symm (i j : Fin 4) : V.W j i = -V.W i j := by simp only [W, d, V.sol.d_symm j i]; ring
lemma r2_symm (i j : Fin 4) : V.r2 j i = V.r2 i j := by simp only [r2]; ring

lemma dist_eq {i j : Fin 4} (hij : i ≠ j) : V.d i j ^ 2 * V.r2 i j = 1 := by
  have h := V.sol.dist_eq_ij hij; simp only [d, r2]; linear_combination h

lemma v_d2_r2 {i j : Fin 4} (hij : i ≠ j) : V.v (V.d i j) ^ 2 * V.v (V.r2 i j) = 1 := by
  have h := congrArg V.v (V.dist_eq hij); simpa [map_mul, map_pow, map_one] using h

lemma r2_pos {i j : Fin 4} (hij : i ≠ j) : (0 : V.𝒪.ValueGroup) < V.v (V.r2 i j) := by
  have h := V.v_d2_r2 hij
  refine zero_lt_iff.mpr fun h0 => ?_
  rw [h0, mul_zero] at h; exact zero_ne_one h

lemma d4_eq {i j : Fin 4} (hij : i ≠ j) : V.d i j ^ 4 = V.Z i j * V.W i j := by
  have h := V.dist_eq hij; simp only [Z, W, r2] at *; linear_combination -V.d i j ^ 4 * h

lemma Z_mul_w {i j : Fin 4} (hij : i ≠ j) : V.Z i j * (V.w i - V.w j) = V.d i j := by
  have h := V.dist_eq hij; simp only [Z, r2] at *; linear_combination V.d i j * h

lemma W_mul_z {i j : Fin 4} (hij : i ≠ j) : V.W i j * (V.z i - V.z j) = V.d i j := by
  have h := V.dist_eq hij; simp only [W, r2] at *; linear_combination V.d i j * h

lemma v_ze (i : Fin 4) : V.v (V.z i / V.e) ≤ 1 := by
  rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr (V.hZ_le i)

lemma v_we (i : Fin 4) : V.v (V.w i / V.e) ≤ 1 := by
  rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr (V.hW_le i)

lemma v_Ze {i j : Fin 4} (hij : i ≠ j) : V.v (V.Z i j / V.e) ≤ 1 := by
  rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr (V.hZ_edge_le i j hij)

lemma v_We {i j : Fin 4} (hij : i ≠ j) : V.v (V.W i j / V.e) ≤ 1 := by
  rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr (V.hW_edge_le i j hij)

noncomputable def zh (i : Fin 4) : V.k := V.res (V.z i / V.e) (V.v_ze i)
noncomputable def wh (i : Fin 4) : V.k := V.res (V.w i / V.e) (V.v_we i)
noncomputable def Zh (i j : Fin 4) : V.k := if h : i ≠ j then V.res (V.Z i j / V.e) (V.v_Ze h) else 0
noncomputable def Wh (i j : Fin 4) : V.k := if h : i ≠ j then V.res (V.W i j / V.e) (V.v_We h) else 0

lemma res_z_sub_div_e {x y : Fin 4} (h : V.v ((V.z x - V.z y) / V.e) ≤ 1) :
    V.res ((V.z x - V.z y) / V.e) h = V.zh x - V.zh y := by
  have hsub : V.v (V.z x / V.e - V.z y / V.e) ≤ 1 := by rw [← sub_div]; exact h
  exact (V.res_eq_of_eq h hsub (sub_div _ _ _)).trans (V.res_sub (V.v_ze x) (V.v_ze y) hsub)

lemma res_w_sub_div_e {x y : Fin 4} (h : V.v ((V.w x - V.w y) / V.e) ≤ 1) :
    V.res ((V.w x - V.w y) / V.e) h = V.wh x - V.wh y := by
  have hsub : V.v (V.w x / V.e - V.w y / V.e) ≤ 1 := by rw [← sub_div]; exact h
  exact (V.res_eq_of_eq h hsub (sub_div _ _ _)).trans (V.res_sub (V.v_we x) (V.v_we y) hsub)

lemma Zh_self (i : Fin 4) : V.Zh i i = 0 := by simp [Zh]
lemma Wh_self (i : Fin 4) : V.Wh i i = 0 := by simp [Wh]
lemma Zh_of_ne {i j : Fin 4} (hij : i ≠ j) : V.Zh i j = V.res (V.Z i j / V.e) (V.v_Ze hij) := by simp [Zh, hij]
lemma Wh_of_ne {i j : Fin 4} (hij : i ≠ j) : V.Wh i j = V.res (V.W i j / V.e) (V.v_We hij) := by simp [Wh, hij]

lemma Zh_symm (i j : Fin 4) : V.Zh j i = -V.Zh i j := by
  by_cases hij : i = j
  · subst hij; simp [Zh]
  · rw [V.Zh_of_ne (Ne.symm hij), V.Zh_of_ne hij]
    have hdiv : V.Z j i / V.e = -(V.Z i j / V.e) := by rw [V.Z_symm i j, neg_div]
    have hneg : V.v (-(V.Z i j / V.e)) ≤ 1 := by rw [Valuation.map_neg]; exact V.v_Ze hij
    exact (V.res_eq_of_eq (V.v_Ze (Ne.symm hij)) hneg hdiv).trans (V.res_neg (V.v_Ze hij) hneg)

lemma Wh_symm (i j : Fin 4) : V.Wh j i = -V.Wh i j := by
  by_cases hij : i = j
  · subst hij; simp [Wh]
  · rw [V.Wh_of_ne (Ne.symm hij), V.Wh_of_ne hij]
    have hdiv : V.W j i / V.e = -(V.W i j / V.e) := by rw [V.W_symm i j, neg_div]
    have hneg : V.v (-(V.W i j / V.e)) ≤ 1 := by rw [Valuation.map_neg]; exact V.v_We hij
    exact (V.res_eq_of_eq (V.v_We (Ne.symm hij)) hneg hdiv).trans (V.res_neg (V.v_We hij) hneg)

-- Graph predicates
def zCirc (i : Fin 4) : Prop := V.v (V.z i) = V.E
def wCirc (i : Fin 4) : Prop := V.v (V.w i) = V.E
def zEdge (i j : Fin 4) : Prop := i ≠ j ∧ V.v (V.Z i j) = V.E
def wEdge (i j : Fin 4) : Prop := i ≠ j ∧ V.v (V.W i j) = V.E
def dblEdge (i j : Fin 4) : Prop := V.zEdge i j ∧ V.wEdge i j
def zReach : Fin 4 → Fin 4 → Prop := Relation.ReflTransGen V.zEdge
def wReach : Fin 4 → Fin 4 → Prop := Relation.ReflTransGen V.wEdge

lemma zCirc_iff (i : Fin 4) : V.zCirc i ↔ V.zh i ≠ 0 := by
  change V.v (V.z i) = V.E ↔ V.res (V.z i / V.e) (V.v_ze i) ≠ 0
  rw [ne_eq, V.res_eq_zero_iff, V.v_div_e_lt_one_iff]
  exact ⟨fun h => not_lt_of_ge h.ge, fun h => le_antisymm (V.hZ_le i) (le_of_not_gt h)⟩

lemma wCirc_iff (i : Fin 4) : V.wCirc i ↔ V.wh i ≠ 0 := by
  change V.v (V.w i) = V.E ↔ V.res (V.w i / V.e) (V.v_we i) ≠ 0
  rw [ne_eq, V.res_eq_zero_iff, V.v_div_e_lt_one_iff]
  exact ⟨fun h => not_lt_of_ge h.ge, fun h => le_antisymm (V.hW_le i) (le_of_not_gt h)⟩

lemma zEdge_iff {i j : Fin 4} : V.zEdge i j ↔ V.Zh i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; simp [zEdge, Zh]
  · change (i ≠ j ∧ V.v (V.Z i j) = V.E) ↔ V.Zh i j ≠ 0
    conv_rhs => rw [V.Zh_of_ne hij, ne_eq, V.res_eq_zero_iff, V.v_div_e_lt_one_iff]
    exact ⟨fun h => not_lt_of_ge h.2.ge, fun h => ⟨hij, le_antisymm (V.hZ_edge_le i j hij) (le_of_not_gt h)⟩⟩

lemma wEdge_iff {i j : Fin 4} : V.wEdge i j ↔ V.Wh i j ≠ 0 := by
  by_cases hij : i = j
  · subst hij; simp [wEdge, Wh]
  · change (i ≠ j ∧ V.v (V.W i j) = V.E) ↔ V.Wh i j ≠ 0
    conv_rhs => rw [V.Wh_of_ne hij, ne_eq, V.res_eq_zero_iff, V.v_div_e_lt_one_iff]
    exact ⟨fun h => not_lt_of_ge h.2.ge, fun h => ⟨hij, le_antisymm (V.hW_edge_le i j hij) (le_of_not_gt h)⟩⟩

lemma zEdge_symm {i j : Fin 4} (h : V.zEdge i j) : V.zEdge j i :=
  ⟨h.1.symm, by rw [V.Z_symm, Valuation.map_neg]; exact h.2⟩

lemma wEdge_symm {i j : Fin 4} (h : V.wEdge i j) : V.wEdge j i :=
  ⟨h.1.symm, by rw [V.W_symm, Valuation.map_neg]; exact h.2⟩

lemma dblEdge_symm {i j : Fin 4} (h : V.dblEdge i j) : V.dblEdge j i :=
  ⟨V.zEdge_symm h.1, V.wEdge_symm h.2⟩

-- Rule 0
lemma vd_le_S {i j : Fin 4} (hij : i ≠ j) : V.v (V.d i j) ≤ V.S := by
  apply vg_le_of_pow_le (n := 4) (by norm_num)
  rw [← map_pow, V.d4_eq hij, map_mul]
  have hS4 : V.S ^ 4 = V.E * V.E := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, V.S_mul_S]
  rw [hS4]; exact mul_le_mul' (V.hZ_edge_le i j hij) (V.hW_edge_le i j hij)

lemma vd_eq_S_iff {i j : Fin 4} (hij : i ≠ j) : V.v (V.d i j) = V.S ↔ V.dblEdge i j := by
  have hS4 : V.S ^ 4 = V.E * V.E := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, V.S_mul_S]
  constructor
  · intro h
    have hmul : V.v (V.Z i j) * V.v (V.W i j) = V.E * V.E := by
      rw [← map_mul, ← V.d4_eq hij, map_pow, h, hS4]
    have ⟨hZ, hW⟩ := vg_eq_of_le_and_mul_eq (V.hZ_edge_le i j hij) (V.hW_edge_le i j hij) V.E_pos V.E_pos hmul
    exact ⟨⟨hij, hZ⟩, ⟨hij, hW⟩⟩
  · rintro ⟨⟨_, hZ⟩, ⟨_, hW⟩⟩
    apply vg_eq_of_pow_eq (n := 4) (by norm_num)
    rw [← map_pow, V.d4_eq hij, map_mul, hZ, hW, hS4]

lemma vr2_ge {i j : Fin 4} (hij : i ≠ j) : V.E⁻¹ ≤ V.v (V.r2 i j) := by
  rw [vg_inv_le_iff V.E_pos]
  have h2 : V.v (V.d i j) ^ 2 ≤ V.E := by
    rw [pow_two, ← V.S_mul_S]; exact mul_le_mul' (V.vd_le_S hij) (V.vd_le_S hij)
  calc (1 : V.𝒪.ValueGroup) = V.v (V.d i j) ^ 2 * V.v (V.r2 i j) := (V.v_d2_r2 hij).symm
    _ ≤ V.E * V.v (V.r2 i j) := mul_le_mul' h2 le_rfl

lemma vr2_eq_iff {i j : Fin 4} (hij : i ≠ j) : V.v (V.r2 i j) = V.E⁻¹ ↔ V.dblEdge i j := by
  rw [← V.vd_eq_S_iff hij]
  constructor
  · intro h
    apply vg_eq_of_pow_eq (n := 2) (by norm_num)
    have h1 := V.v_d2_r2 hij; rw [h] at h1
    have h2 : V.v (V.d i j) ^ 2 = V.E := by
      calc V.v (V.d i j) ^ 2 = (V.v (V.d i j) ^ 2 * V.E⁻¹) * V.E := by
            rw [mul_assoc, inv_mul_cancel₀ V.E_pos.ne', mul_one]
        _ = V.E := by rw [h1, one_mul]
    rw [h2, pow_two, V.S_mul_S]
  · intro h
    have h1 := V.v_d2_r2 hij; rw [h, pow_two, V.S_mul_S] at h1
    calc V.v (V.r2 i j) = V.E⁻¹ * (V.E * V.v (V.r2 i j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ V.E_pos.ne', one_mul]
      _ = V.E⁻¹ := by rw [h1, mul_one]

-- Rule 1a / 2a
lemma zEdge_wdiff {i j : Fin 4} (h : V.zEdge i j) : V.v (V.w i - V.w j) ≤ V.S⁻¹ := by
  rw [vg_le_inv_iff V.S_pos]
  have h1 : V.E * V.v (V.w i - V.w j) = V.v (V.d i j) := by rw [← h.2, ← map_mul, V.Z_mul_w h.1]
  have h2 : V.S * (V.S * V.v (V.w i - V.w j)) ≤ V.S * 1 := by
    rw [← mul_assoc, V.S_mul_S, h1, mul_one]; exact V.vd_le_S h.1
  by_contra hgt; push Not at hgt
  exact not_le_of_gt (mul_lt_mul_of_pos_left (by rwa [mul_comm]) V.S_pos) h2

lemma wEdge_zdiff {i j : Fin 4} (h : V.wEdge i j) : V.v (V.z i - V.z j) ≤ V.S⁻¹ := by
  rw [vg_le_inv_iff V.S_pos]
  have h1 : V.E * V.v (V.z i - V.z j) = V.v (V.d i j) := by rw [← h.2, ← map_mul, V.W_mul_z h.1]
  have h2 : V.S * (V.S * V.v (V.z i - V.z j)) ≤ V.S * 1 := by
    rw [← mul_assoc, V.S_mul_S, h1, mul_one]; exact V.vd_le_S h.1
  by_contra hgt; push Not at hgt
  exact not_le_of_gt (mul_lt_mul_of_pos_left (by rwa [mul_comm]) V.S_pos) h2

lemma zEdge_vd_ge_one {i j : Fin 4} (h : V.zEdge i j) : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d i j) := by
  apply vg_le_of_pow_le (n := 3) (by norm_num); rw [one_pow]
  have hzdiff : V.v (V.z i - V.z j) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hZ_le i) (V.hZ_le j))
  have hmul : V.E ≤ V.E * V.v (V.d i j) ^ 3 := by
    calc V.E = V.v (V.Z i j) := h.2.symm
      _ = V.v (V.z i - V.z j) * V.v (V.d i j) ^ 3 := by simp only [Z, map_mul, map_pow]
      _ ≤ V.E * V.v (V.d i j) ^ 3 := mul_le_mul' hzdiff le_rfl
  by_contra hlt; push Not at hlt
  have := mul_lt_mul_of_pos_left hlt V.E_pos; rw [mul_one] at this
  exact not_le_of_gt this hmul

lemma wEdge_vd_ge_one {i j : Fin 4} (h : V.wEdge i j) : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d i j) := by
  apply vg_le_of_pow_le (n := 3) (by norm_num); rw [one_pow]
  have hwdiff : V.v (V.w i - V.w j) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hW_le i) (V.hW_le j))
  have hmul : V.E ≤ V.E * V.v (V.d i j) ^ 3 := by
    calc V.E = V.v (V.W i j) := h.2.symm
      _ = V.v (V.w i - V.w j) * V.v (V.d i j) ^ 3 := by simp only [W, map_mul, map_pow]
      _ ≤ V.E * V.v (V.d i j) ^ 3 := mul_le_mul' hwdiff le_rfl
  by_contra hlt; push Not at hlt
  have := mul_lt_mul_of_pos_left hlt V.E_pos; rw [mul_one] at this
  exact not_le_of_gt this hmul

lemma vr2_le_one_of_vd_ge {i j : Fin 4} (hij : i ≠ j) (hd1 : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d i j)) :
    V.v (V.r2 i j) ≤ 1 := by
  have hd2 : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d i j) ^ 2 := by
    rw [pow_two]; calc (1 : V.𝒪.ValueGroup) = 1 * 1 := (one_mul 1).symm
      _ ≤ V.v (V.d i j) * V.v (V.d i j) := mul_le_mul' hd1 hd1
  calc V.v (V.r2 i j) = 1 * V.v (V.r2 i j) := (one_mul _).symm
    _ ≤ V.v (V.d i j) ^ 2 * V.v (V.r2 i j) := mul_le_mul' hd2 le_rfl
    _ = 1 := V.v_d2_r2 hij

-- Reachability and Rule 2c
lemma zReach_symm {i j : Fin 4} (h : V.zReach i j) : V.zReach j i := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (V.zEdge_symm hstep) ih

lemma wReach_symm {i j : Fin 4} (h : V.wReach i j) : V.wReach j i := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (V.wEdge_symm hstep) ih

lemma zReach_wdiff {i j : Fin 4} (h : V.zReach i j) : V.v (V.w i - V.w j) ≤ V.S⁻¹ := by
  induction h with
  | refl => rw [sub_self, map_zero]; exact zero_le
  | @tail b c _ hstep ih =>
    have heq : V.w i - V.w c = (V.w i - V.w b) + (V.w b - V.w c) := by ring
    rw [heq]; exact (V.v.map_add _ _).trans (max_le ih (V.zEdge_wdiff hstep))

lemma wReach_zdiff {i j : Fin 4} (h : V.wReach i j) : V.v (V.z i - V.z j) ≤ V.S⁻¹ := by
  induction h with
  | refl => rw [sub_self, map_zero]; exact zero_le
  | @tail b c _ hstep ih =>
    have heq : V.z i - V.z c = (V.z i - V.z b) + (V.z b - V.z c) := by ring
    rw [heq]; exact (V.v.map_add _ _).trans (max_le ih (V.wEdge_zdiff hstep))

lemma zReach_wh_eq {i j : Fin 4} (h : V.zReach i j) : V.wh i = V.wh j := by
  have hdiff_lt : V.v ((V.w i - V.w j) / V.e) < 1 :=
    V.v_div_e_lt_one_iff.mpr ((V.zReach_wdiff h).trans_lt (V.S_inv_lt_one.trans V.one_lt_E))
  have hsub0 : V.res ((V.w i - V.w j) / V.e) hdiff_lt.le = 0 := (V.res_eq_zero_iff _).mpr hdiff_lt
  exact sub_eq_zero.mp ((V.res_w_sub_div_e hdiff_lt.le).symm.trans hsub0)

lemma wReach_zh_eq {i j : Fin 4} (h : V.wReach i j) : V.zh i = V.zh j := by
  have hdiff_lt : V.v ((V.z i - V.z j) / V.e) < 1 :=
    V.v_div_e_lt_one_iff.mpr ((V.wReach_zdiff h).trans_lt (V.S_inv_lt_one.trans V.one_lt_E))
  have hsub0 : V.res ((V.z i - V.z j) / V.e) hdiff_lt.le = 0 := (V.res_eq_zero_iff _).mpr hdiff_lt
  exact sub_eq_zero.mp ((V.res_z_sub_div_e hdiff_lt.le).symm.trans hsub0)

lemma zReach_wCirc_iff {i j : Fin 4} (h : V.zReach i j) : V.wCirc i ↔ V.wCirc j := by
  rw [V.wCirc_iff, V.wCirc_iff, V.zReach_wh_eq h]

lemma wReach_zCirc_iff {i j : Fin 4} (h : V.wReach i j) : V.zCirc i ↔ V.zCirc j := by
  rw [V.zCirc_iff, V.zCirc_iff, V.wReach_zh_eq h]

lemma rule2c {i j : Fin 4} (hij : i ≠ j) (hz : V.zReach i j) (hw : V.wReach i j) : V.dblEdge i j := by
  rw [← V.vr2_eq_iff hij]
  apply le_antisymm _ (V.vr2_ge hij)
  rw [show V.v (V.r2 i j) = V.v (V.z i - V.z j) * V.v (V.w i - V.w j) from map_mul V.v _ _]
  calc V.v (V.z i - V.z j) * V.v (V.w i - V.w j) ≤ V.S⁻¹ * V.S⁻¹ :=
        mul_le_mul' (V.wReach_zdiff hw) (V.zReach_wdiff hz)
    _ = (V.S * V.S)⁻¹ := (mul_inv _ _).symm
    _ = V.E⁻¹ := by rw [V.S_mul_S]

lemma vr2_le_S_of_zReach {i j : Fin 4} (h : V.zReach i j) : V.v (V.r2 i j) ≤ V.S := by
  have h1 : V.v (V.z i - V.z j) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hZ_le i) (V.hZ_le j))
  rw [show V.v (V.r2 i j) = V.v (V.z i - V.z j) * V.v (V.w i - V.w j) from map_mul V.v _ _]
  calc V.v (V.z i - V.z j) * V.v (V.w i - V.w j) ≤ V.E * V.S⁻¹ := mul_le_mul' h1 (V.zReach_wdiff h)
    _ = V.S * V.S * V.S⁻¹ := by rw [V.S_mul_S]
    _ = V.S := by rw [mul_assoc, mul_inv_cancel₀ V.S_pos.ne', mul_one]

lemma vr2_le_S_of_wReach {i j : Fin 4} (h : V.wReach i j) : V.v (V.r2 i j) ≤ V.S := by
  have h2 : V.v (V.w i - V.w j) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hW_le i) (V.hW_le j))
  rw [show V.v (V.r2 i j) = V.v (V.z i - V.z j) * V.v (V.w i - V.w j) from map_mul V.v _ _]
  calc V.v (V.z i - V.z j) * V.v (V.w i - V.w j) ≤ V.S⁻¹ * V.E := mul_le_mul' (V.wReach_zdiff h) h2
    _ = V.S⁻¹ * (V.S * V.S) := by rw [V.S_mul_S]
    _ = V.S := by rw [← mul_assoc, inv_mul_cancel₀ V.S_pos.ne', one_mul]

-- Rule 1b
lemma zh_sum (hm : ∀ i, 0 < m i) (i : Fin 4) :
    V.zh i = ∑ j ∈ univ.erase i, V.c2k (m j : ℂ) * V.Zh i j := by
  have hdiv : V.z i / V.e = ∑ j ∈ univ.erase i, V.mC j * (V.Z i j / V.e) := by
    have h1 := congrArg (· / V.e) (V.sol.fz i)
    rw [Finset.sum_div] at h1
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [mC, Z, d, NormSol.d]; ring
  obtain ⟨hsum1, hsum_eq⟩ := V.res_sum (univ.erase i) (fun j => V.mC j * (V.Z i j / V.e))
    (fun j => V.c2k (m j : ℂ) * V.Zh i j) (fun j hj => by
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hle : V.v (V.mC j * (V.Z i j / V.e)) ≤ 1 := by
        rw [map_mul, V.v_m hm j, one_mul]; exact V.v_Ze hij
      exact ⟨hle, by rw [V.res_mul (V.v_m hm j).le (V.v_Ze hij) hle, V.res_C, V.Zh_of_ne hij]⟩)
  exact (V.res_eq_of_eq (V.v_ze i) hsum1 hdiv).trans hsum_eq

lemma wh_sum (hm : ∀ i, 0 < m i) (i : Fin 4) :
    V.wh i = ∑ j ∈ univ.erase i, V.c2k (m j : ℂ) * V.Wh i j := by
  have hdiv : V.w i / V.e = ∑ j ∈ univ.erase i, V.mC j * (V.W i j / V.e) := by
    have h1 := congrArg (· / V.e) (V.sol.fw i)
    rw [Finset.sum_div] at h1
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [mC, W, d, NormSol.d]; ring
  obtain ⟨hsum1, hsum_eq⟩ := V.res_sum (univ.erase i) (fun j => V.mC j * (V.W i j / V.e))
    (fun j => V.c2k (m j : ℂ) * V.Wh i j) (fun j hj => by
      have hij : i ≠ j := (mem_erase.mp hj).1.symm
      have hle : V.v (V.mC j * (V.W i j / V.e)) ≤ 1 := by
        rw [map_mul, V.v_m hm j, one_mul]; exact V.v_We hij
      exact ⟨hle, by rw [V.res_mul (V.v_m hm j).le (V.v_We hij) hle, V.res_C, V.Wh_of_ne hij]⟩)
  exact (V.res_eq_of_eq (V.v_we i) hsum1 hdiv).trans hsum_eq

lemma rule1b_z_circ (hm : ∀ i, 0 < m i) {i : Fin 4} (hc : V.zCirc i) : ∃ j, V.zEdge i j := by
  by_contra hall; push Not at hall
  have h0 : V.zh i = 0 := by
    rw [V.zh_sum hm i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hZ0 : V.Zh i j = 0 := by by_contra hne; exact hall j (V.zEdge_iff.mpr hne)
    rw [hZ0, mul_zero]
  exact (V.zCirc_iff i).mp hc h0

lemma rule1b_w_circ (hm : ∀ i, 0 < m i) {i : Fin 4} (hc : V.wCirc i) : ∃ j, V.wEdge i j := by
  by_contra hall; push Not at hall
  have h0 : V.wh i = 0 := by
    rw [V.wh_sum hm i]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hW0 : V.Wh i j = 0 := by by_contra hne; exact hall j (V.wEdge_iff.mpr hne)
    rw [hW0, mul_zero]
  exact (V.wCirc_iff i).mp hc h0

lemma rule1b_z_uniq (hm : ∀ i, 0 < m i) {i j0 : Fin 4} (h0 : V.zEdge i j0)
    (huniq : ∀ j, V.zEdge i j → j = j0) :
    V.zh i = V.c2k (m j0 : ℂ) * V.Zh i j0 ∧ V.zCirc i := by
  have hj0_mem : j0 ∈ (univ : Finset (Fin 4)).erase i := Finset.mem_erase.mpr ⟨h0.1.symm, Finset.mem_univ _⟩
  have hzh : V.zh i = V.c2k (m j0 : ℂ) * V.Zh i j0 := by
    rw [V.zh_sum hm i, Finset.sum_eq_single j0]
    · intro j _ hne
      have hZ0 : V.Zh i j = 0 := by by_contra hnz; exact hne (huniq j (V.zEdge_iff.mpr hnz))
      rw [hZ0, mul_zero]
    · intro habs; exact (habs hj0_mem).elim
  refine ⟨hzh, (V.zCirc_iff i).mpr ?_⟩
  rw [hzh]
  exact mul_ne_zero ((map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (hm j0).ne'))
    (V.zEdge_iff.mp h0)

lemma rule1b_w_uniq (hm : ∀ i, 0 < m i) {i j0 : Fin 4} (h0 : V.wEdge i j0)
    (huniq : ∀ j, V.wEdge i j → j = j0) :
    V.wh i = V.c2k (m j0 : ℂ) * V.Wh i j0 ∧ V.wCirc i := by
  have hj0_mem : j0 ∈ (univ : Finset (Fin 4)).erase i := Finset.mem_erase.mpr ⟨h0.1.symm, Finset.mem_univ _⟩
  have hwh : V.wh i = V.c2k (m j0 : ℂ) * V.Wh i j0 := by
    rw [V.wh_sum hm i, Finset.sum_eq_single j0]
    · intro j _ hne
      have hW0 : V.Wh i j = 0 := by by_contra hnz; exact hne (huniq j (V.wEdge_iff.mpr hnz))
      rw [hW0, mul_zero]
    · intro habs; exact (habs hj0_mem).elim
  refine ⟨hwh, (V.wCirc_iff i).mpr ?_⟩
  rw [hwh]
  exact mul_ne_zero ((map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (hm j0).ne'))
    (V.wEdge_iff.mp h0)

lemma exists_zEdge (hm : ∀ i, 0 < m i) : ∃ i j, V.zEdge i j := by
  rcases V.hZ_att with ⟨i, hi⟩ | ⟨i, j, hij, hijv⟩
  · obtain ⟨j, hj⟩ := V.rule1b_z_circ hm hi; exact ⟨i, j, hj⟩
  · exact ⟨i, j, hij, hijv⟩

lemma exists_wEdge (hm : ∀ i, 0 < m i) : ∃ i j, V.wEdge i j := by
  rcases V.hW_att with ⟨i, hi⟩ | ⟨i, j, hij, hijv⟩
  · obtain ⟨j, hj⟩ := V.rule1b_w_circ hm hi; exact ⟨i, j, hj⟩
  · exact ⟨i, j, hij, hijv⟩

-- Rule 1c
lemma rule1c_z (hm : ∀ i, 0 < m i) (C : Finset (Fin 4))
    (hclosed : ∀ i ∈ C, ∀ j, j ∉ C → ¬ V.zEdge i j) :
    ∑ i ∈ C, V.c2k (m i : ℂ) * V.zh i = 0 := by
  let g : Fin 4 → Fin 4 → V.k := fun i j => V.c2k (m i : ℂ) * V.c2k (m j : ℂ) * V.Zh i j
  have hg_anti : ∀ i j, g j i = -g i j := fun i j => by simp only [g, V.Zh_symm i j]; ring
  have hsum_eq : ∑ i ∈ C, V.c2k (m i : ℂ) * V.zh i = ∑ i ∈ C, ∑ j ∈ C, g i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [V.zh_sum hm i, Finset.mul_sum]
    have hsplit : ∑ j ∈ univ.erase i, V.c2k (m i : ℂ) * (V.c2k (m j : ℂ) * V.Zh i j) =
        ∑ j ∈ univ, g i j := by
      rw [← Finset.add_sum_erase _ (g i) (Finset.mem_univ i)]
      have hgi : g i i = 0 := by simp [g, V.Zh_self]
      rw [hgi, zero_add]
      exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
    rw [hsplit]
    symm
    refine Finset.sum_subset (Finset.subset_univ C) fun j _ hjC => ?_
    have hZ0 : V.Zh i j = 0 := by by_contra hnz; exact hclosed i hi j hjC (V.zEdge_iff.mpr hnz)
    simp [g, hZ0]
  have h2 : (2 : V.k) * ∑ i ∈ C, ∑ j ∈ C, g i j = 0 := by
    have hsw : ∑ i ∈ C, ∑ j ∈ C, g i j = ∑ i ∈ C, ∑ j ∈ C, g j i := Finset.sum_comm
    have hadd : (∑ i ∈ C, ∑ j ∈ C, g i j) + (∑ i ∈ C, ∑ j ∈ C, g j i) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [hg_anti]; ring
    rw [two_mul]; conv_lhs => arg 2; rw [hsw]
    exact hadd
  rw [hsum_eq]
  have h2ne : (2 : V.k) ≠ 0 := by
    have : (2 : V.k) = V.c2k 2 := (map_ofNat V.c2k 2).symm
    rw [this]; exact (map_ne_zero_iff V.c2k V.c2k_inj).mpr (by norm_num)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

lemma rule1c_w (hm : ∀ i, 0 < m i) (C : Finset (Fin 4))
    (hclosed : ∀ i ∈ C, ∀ j, j ∉ C → ¬ V.wEdge i j) :
    ∑ i ∈ C, V.c2k (m i : ℂ) * V.wh i = 0 := by
  let g : Fin 4 → Fin 4 → V.k := fun i j => V.c2k (m i : ℂ) * V.c2k (m j : ℂ) * V.Wh i j
  have hg_anti : ∀ i j, g j i = -g i j := fun i j => by simp only [g, V.Wh_symm i j]; ring
  have hsum_eq : ∑ i ∈ C, V.c2k (m i : ℂ) * V.wh i = ∑ i ∈ C, ∑ j ∈ C, g i j := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [V.wh_sum hm i, Finset.mul_sum]
    have hsplit : ∑ j ∈ univ.erase i, V.c2k (m i : ℂ) * (V.c2k (m j : ℂ) * V.Wh i j) =
        ∑ j ∈ univ, g i j := by
      rw [← Finset.add_sum_erase _ (g i) (Finset.mem_univ i)]
      have hgi : g i i = 0 := by simp [g, V.Wh_self]
      rw [hgi, zero_add]
      exact Finset.sum_congr rfl fun j _ => by simp only [g]; ring
    rw [hsplit]
    symm
    refine Finset.sum_subset (Finset.subset_univ C) fun j _ hjC => ?_
    have hW0 : V.Wh i j = 0 := by by_contra hnz; exact hclosed i hi j hjC (V.wEdge_iff.mpr hnz)
    simp [g, hW0]
  have h2 : (2 : V.k) * ∑ i ∈ C, ∑ j ∈ C, g i j = 0 := by
    have hsw : ∑ i ∈ C, ∑ j ∈ C, g i j = ∑ i ∈ C, ∑ j ∈ C, g j i := Finset.sum_comm
    have hadd : (∑ i ∈ C, ∑ j ∈ C, g i j) + (∑ i ∈ C, ∑ j ∈ C, g j i) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => by rw [hg_anti]; ring
    rw [two_mul]; conv_lhs => arg 2; rw [hsw]
    exact hadd
  rw [hsum_eq]
  have h2ne : (2 : V.k) ≠ 0 := by
    have : (2 : V.k) = V.c2k 2 := (map_ofNat V.c2k 2).symm
    rw [this]; exact (map_ne_zero_iff V.c2k V.c2k_inj).mpr (by norm_num)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

-- Rule U
lemma ruleU (hm : ∀ i, 0 < m i) (e0 : Pair4) (he0 : V.dblEdge e0.fst e0.snd) :
    ∃ e1 : Pair4, e1 ≠ e0 ∧ V.dblEdge e1.fst e1.snd := by
  by_contra hall; push Not at hall
  have hvU : V.v V.sol.U = V.S := by
    unfold NormSol.U
    have hmax : ∀ e' ∈ (univ : Finset Pair4), e' ≠ e0 →
        V.v (V.mC e'.fst * V.mC e'.snd * V.sol.dp e') < V.v (V.mC e0.fst * V.mC e0.snd * V.sol.dp e0) := by
      intro e' _ hne
      rw [map_mul, map_mul, map_mul, map_mul, V.v_m hm, V.v_m hm, V.v_m hm, V.v_m hm,
        one_mul, one_mul, one_mul]
      have he0_eq : V.v (V.sol.dp e0) = V.S := by
        rw [← dVal_fst_snd V.sol.dp e0]; exact (V.vd_eq_S_iff e0.fst_ne_snd).mpr he0
      have he'_lt : V.v (V.sol.dp e') < V.S := by
        rw [← dVal_fst_snd V.sol.dp e']
        exact lt_of_le_of_ne (V.vd_le_S e'.fst_ne_snd) (fun heq =>
          hall e' hne ((V.vd_eq_S_iff e'.fst_ne_snd).mp heq))
      rwa [he0_eq]
    have heq := val_sum_eq_of_unique_max V.v univ (fun e' => V.mC e'.fst * V.mC e'.snd * V.sol.dp e')
      (Finset.mem_univ e0) hmax
    rw [heq, map_mul, map_mul, V.v_m hm, V.v_m hm, one_mul, one_mul, ← dVal_fst_snd V.sol.dp e0]
    exact (V.vd_eq_S_iff e0.fst_ne_snd).mpr he0
  have hvU1 : V.v V.sol.U = 1 := by
    rw [V.hU]; exact V.v_C (Complex.ofReal_ne_zero.mpr V.hc0_pos.ne')
  rw [hvU1] at hvU
  exact ne_of_lt V.one_lt_S hvU

lemma vP_six {a b c u : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hau : a ≠ u) (hbc : b ≠ c) (hbu : b ≠ u) (hcu : c ≠ u) :
    (1 : V.𝒪.ValueGroup) ≤ V.v (V.r2 a b) * V.v (V.r2 a c) * V.v (V.r2 b c) *
      V.v (V.r2 a u) * V.v (V.r2 b u) * V.v (V.r2 c u) := by
  have h1 := V.hP_ge
  rw [map_prod] at h1
  have h2 := pair4_prod_eq_six (fun i j => V.v (V.r2 i j))
    (fun i j => by rw [V.r2_symm]) hab hac hau hbc hbu hcu
  exact h1.trans_eq h2

-- CLAIM A: No double triangle
lemma no_dblTriangle (hm : ∀ i, 0 < m i) {a b c : Fin 4}
    (hab_d : V.dblEdge a b) (hac_d : V.dblEdge a c) (hbc_d : V.dblEdge b c) : False := by
  have hab : a ≠ b := hab_d.1.1
  have hac : a ≠ c := hac_d.1.1
  have hbc : b ≠ c := hbc_d.1.1
  obtain ⟨u, hau, hbu, hcu⟩ := fin4_exists_fourth hab hac hbc
  have htri : V.v (V.r2 a b) * V.v (V.r2 a c) * V.v (V.r2 b c) = V.E⁻¹ * V.E⁻¹ * V.E⁻¹ := by
    rw [(V.vr2_eq_iff hab).mpr hab_d, (V.vr2_eq_iff hac).mpr hac_d, (V.vr2_eq_iff hbc).mpr hbc_d]
  have hP := V.vP_six hab hac hau hbc hbu hcu
  rw [htri] at hP
  have hEdge_u_contra : ∀ {x y t : Fin 4},
      x ≠ y → x ≠ t → y ≠ t → x ≠ u → y ≠ u → t ≠ u →
      V.dblEdge x y → V.dblEdge x t → V.dblEdge y t →
      (V.zEdge x u ∨ V.wEdge x u) → False := by
    intro x y t hxy hxt hyt hxu hyu htu hxy_d hxt_d hyt_d hedge
    have hP' := V.vP_six hxy hxt hxu hyt hyu htu
    rw [(V.vr2_eq_iff hxy).mpr hxy_d, (V.vr2_eq_iff hxt).mpr hxt_d, (V.vr2_eq_iff hyt).mpr hyt_d] at hP'
    have hxu1 : V.v (V.r2 x u) ≤ 1 := by
      rcases hedge with hz | hw
      · exact V.vr2_le_one_of_vd_ge hxu (V.zEdge_vd_ge_one hz)
      · exact V.vr2_le_one_of_vd_ge hxu (V.wEdge_vd_ge_one hw)
    have hyuS : V.v (V.r2 y u) ≤ V.S := by
      rcases hedge with hz | hw
      · exact V.vr2_le_S_of_zReach
          ((Relation.ReflTransGen.single (V.zEdge_symm hxy_d.1)).trans (Relation.ReflTransGen.single hz))
      · exact V.vr2_le_S_of_wReach
          ((Relation.ReflTransGen.single (V.wEdge_symm hxy_d.2)).trans (Relation.ReflTransGen.single hw))
    have htuS : V.v (V.r2 t u) ≤ V.S := by
      rcases hedge with hz | hw
      · exact V.vr2_le_S_of_zReach
          ((Relation.ReflTransGen.single (V.zEdge_symm hxt_d.1)).trans (Relation.ReflTransGen.single hz))
      · exact V.vr2_le_S_of_wReach
          ((Relation.ReflTransGen.single (V.wEdge_symm hxt_d.2)).trans (Relation.ReflTransGen.single hw))
    have hlt : V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 x u) * V.v (V.r2 y u) * V.v (V.r2 t u) < 1 := by
      calc V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 x u) * V.v (V.r2 y u) * V.v (V.r2 t u)
          ≤ V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * 1 * V.S * V.S :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hxu1) hyuS) htuS
        _ = V.E⁻¹ * V.E⁻¹ * (V.E⁻¹ * (V.S * V.S)) := by ac_rfl
        _ = V.E⁻¹ * V.E⁻¹ := by rw [V.S_mul_S, inv_mul_cancel₀ V.E_pos.ne', mul_one]
        _ < 1 * 1 := vg_mul_lt_mul_of_lt_of_le V.E_inv_lt_one V.E_inv_lt_one.le zero_lt_one
        _ = 1 := one_mul 1
    exact not_le_of_gt hlt hP'
  by_cases he : (V.zEdge a u ∨ V.wEdge a u) ∨ (V.zEdge b u ∨ V.wEdge b u) ∨ (V.zEdge c u ∨ V.wEdge c u)
  · rcases he with ha | hb | hc
    · exact hEdge_u_contra hab hac hbc hau hbu hcu hab_d hac_d hbc_d ha
    · exact hEdge_u_contra hab.symm hbc hac hbu hau hcu (V.dblEdge_symm hab_d) hbc_d hac_d hb
    · exact hEdge_u_contra hac.symm hbc.symm hab hcu hau hbu (V.dblEdge_symm hac_d) (V.dblEdge_symm hbc_d) hab_d hc
  have hz_ab : V.v (V.z a - V.z b) ≤ V.S⁻¹ := V.wEdge_zdiff hab_d.2
  have hz_ac : V.v (V.z a - V.z c) ≤ V.S⁻¹ := V.wEdge_zdiff hac_d.2
  have hw_ab : V.v (V.w a - V.w b) ≤ V.S⁻¹ := V.zEdge_wdiff hab_d.1
  have hw_ac : V.v (V.w a - V.w c) ≤ V.S⁻¹ := V.zEdge_wdiff hac_d.1
  by_cases hclose : V.v (V.z u - V.z a) ≤ V.S⁻¹ ∨ V.v (V.w u - V.w a) ≤ V.S⁻¹
  · have hS_bound : V.v (V.r2 a u) ≤ V.S ∧ V.v (V.r2 b u) ≤ V.S ∧ V.v (V.r2 c u) ≤ V.S := by
      rcases hclose with hzu | hwu
      · have hzx : ∀ x, V.v (V.z a - V.z x) ≤ V.S⁻¹ → V.v (V.r2 x u) ≤ V.S := fun x hax => by
          have h1 : V.v (V.z x - V.z u) ≤ V.S⁻¹ := by
            have : V.z x - V.z u = -(V.z a - V.z x) - (V.z u - V.z a) := by ring
            rw [this]; exact (V.v.map_sub _ _).trans (max_le (by rw [Valuation.map_neg]; exact hax) hzu)
          have h2 : V.v (V.w x - V.w u) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hW_le x) (V.hW_le u))
          rw [show V.v (V.r2 x u) = V.v (V.z x - V.z u) * V.v (V.w x - V.w u) from map_mul V.v _ _]
          calc V.v (V.z x - V.z u) * V.v (V.w x - V.w u) ≤ V.S⁻¹ * V.E := mul_le_mul' h1 h2
            _ = V.S⁻¹ * (V.S * V.S) := by rw [V.S_mul_S]
            _ = V.S := by rw [← mul_assoc, inv_mul_cancel₀ V.S_pos.ne', one_mul]
        exact ⟨hzx a (by rw [sub_self, map_zero]; exact zero_le), hzx b hz_ab, hzx c hz_ac⟩
      · have hwx : ∀ x, V.v (V.w a - V.w x) ≤ V.S⁻¹ → V.v (V.r2 x u) ≤ V.S := fun x hax => by
          have h1 : V.v (V.w x - V.w u) ≤ V.S⁻¹ := by
            have : V.w x - V.w u = -(V.w a - V.w x) - (V.w u - V.w a) := by ring
            rw [this]; exact (V.v.map_sub _ _).trans (max_le (by rw [Valuation.map_neg]; exact hax) hwu)
          have h2 : V.v (V.z x - V.z u) ≤ V.E := (V.v.map_sub _ _).trans (max_le (V.hZ_le x) (V.hZ_le u))
          rw [show V.v (V.r2 x u) = V.v (V.z x - V.z u) * V.v (V.w x - V.w u) from map_mul V.v _ _]
          calc V.v (V.z x - V.z u) * V.v (V.w x - V.w u) ≤ V.E * V.S⁻¹ := mul_le_mul' h2 h1
            _ = V.S * V.S * V.S⁻¹ := by rw [V.S_mul_S]
            _ = V.S := by rw [mul_assoc, mul_inv_cancel₀ V.S_pos.ne', mul_one]
        exact ⟨hwx a (by rw [sub_self, map_zero]; exact zero_le), hwx b hw_ab, hwx c hw_ac⟩
    have hlt : V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 a u) * V.v (V.r2 b u) * V.v (V.r2 c u) < 1 := by
      calc V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 a u) * V.v (V.r2 b u) * V.v (V.r2 c u)
          ≤ V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.S * V.S * V.S :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hS_bound.1) hS_bound.2.1) hS_bound.2.2
        _ = (V.S⁻¹ * V.S⁻¹) * (V.S⁻¹ * V.S⁻¹) * (V.S⁻¹ * V.S⁻¹) * V.S * V.S * V.S := by
            rw [← V.S_mul_S, mul_inv]
        _ = V.S⁻¹ * V.S⁻¹ * V.S⁻¹ * ((V.S⁻¹ * V.S) * (V.S⁻¹ * V.S) * (V.S⁻¹ * V.S)) := by ac_rfl
        _ = V.S⁻¹ * V.S⁻¹ * V.S⁻¹ := by rw [inv_mul_cancel₀ V.S_pos.ne', one_mul, one_mul, mul_one]
        _ < 1 * 1 * 1 := vg_mul_lt_mul_of_lt_of_le
            (vg_mul_lt_mul_of_lt_of_le V.S_inv_lt_one V.S_inv_lt_one.le zero_lt_one) V.S_inv_lt_one.le zero_lt_one
        _ = 1 := by simp
    exact not_le_of_gt hlt hP
  · push Not at hclose
    obtain ⟨hzu_gt, hwu_gt⟩ := hclose
    have hzu_b : V.v (V.z u - V.z b) = V.v (V.z u - V.z a) := by
      have : V.z u - V.z b = (V.z u - V.z a) + (V.z a - V.z b) := by ring
      rw [this]; exact val_add_eq_of_lt V.v (hz_ab.trans_lt hzu_gt)
    have hzu_c : V.v (V.z u - V.z c) = V.v (V.z u - V.z a) := by
      have : V.z u - V.z c = (V.z u - V.z a) + (V.z a - V.z c) := by ring
      rw [this]; exact val_add_eq_of_lt V.v (hz_ac.trans_lt hzu_gt)
    have hwu_b : V.v (V.w u - V.w b) = V.v (V.w u - V.w a) := by
      have : V.w u - V.w b = (V.w u - V.w a) + (V.w a - V.w b) := by ring
      rw [this]; exact val_add_eq_of_lt V.v (hw_ab.trans_lt hwu_gt)
    have hwu_c : V.v (V.w u - V.w c) = V.v (V.w u - V.w a) := by
      have : V.w u - V.w c = (V.w u - V.w a) + (V.w a - V.w c) := by ring
      rw [this]; exact val_add_eq_of_lt V.v (hw_ac.trans_lt hwu_gt)
    have hr2_ub : V.v (V.r2 u b) = V.v (V.r2 u a) := by simp only [r2, map_mul, hzu_b, hwu_b]
    have hr2_uc : V.v (V.r2 u c) = V.v (V.r2 u a) := by simp only [r2, map_mul, hzu_c, hwu_c]
    have hd_ub : V.v (V.d u b) = V.v (V.d u a) := by
      apply vg_eq_of_pow_eq (n := 2) (by norm_num)
      have h1 := V.v_d2_r2 hau.symm; have h2 := V.v_d2_r2 hbu.symm; rw [hr2_ub] at h2
      have hrpos := V.r2_pos hau.symm
      calc V.v (V.d u b) ^ 2 = (V.v (V.d u b) ^ 2 * V.v (V.r2 u a)) * (V.v (V.r2 u a))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
        _ = (V.v (V.d u a) ^ 2 * V.v (V.r2 u a)) * (V.v (V.r2 u a))⁻¹ := by rw [h2, h1]
        _ = V.v (V.d u a) ^ 2 := by rw [mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
    have hd_uc : V.v (V.d u c) = V.v (V.d u a) := by
      apply vg_eq_of_pow_eq (n := 2) (by norm_num)
      have h1 := V.v_d2_r2 hau.symm; have h2 := V.v_d2_r2 hcu.symm; rw [hr2_uc] at h2
      have hrpos := V.r2_pos hau.symm
      calc V.v (V.d u c) ^ 2 = (V.v (V.d u c) ^ 2 * V.v (V.r2 u a)) * (V.v (V.r2 u a))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
        _ = (V.v (V.d u a) ^ 2 * V.v (V.r2 u a)) * (V.v (V.r2 u a))⁻¹ := by rw [h2, h1]
        _ = V.v (V.d u a) ^ 2 := by rw [mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
    have hcm_z : V.mC u * V.z u + V.mC a * V.z a + V.mC b * V.z b + V.mC c * V.z c = 0 := by
      have h0 := V.sol.sum_m_z
      rwa [fin4_sum_four (fun i => V.mC i * V.z i) hau.symm hbu.symm hcu.symm hab hac hbc] at h0
    have hM_zu : algebraMap ℂ V.L ((m u + m a + m b + m c : ℝ) : ℂ) * V.z u =
        algebraMap ℂ V.L ((m a + m b + m c : ℝ) : ℂ) * (V.z u - V.z a) +
        (V.mC b * (V.z a - V.z b) + V.mC c * (V.z a - V.z c)) := by
      simp only [Complex.ofReal_add, map_add, mC] at *; linear_combination hcm_z
    have hv_zu : V.v (V.z u) = V.v (V.z u - V.z a) := by
      have hLHS : V.v (algebraMap ℂ V.L ((m u + m a + m b + m c : ℝ) : ℂ) * V.z u) = V.v (V.z u) := by
        rw [map_mul, V.v_C (Complex.ofReal_ne_zero.mpr (by linarith [hm u, hm a, hm b, hm c])), one_mul]
      have hmain : V.v (algebraMap ℂ V.L ((m a + m b + m c : ℝ) : ℂ) * (V.z u - V.z a)) = V.v (V.z u - V.z a) := by
        rw [map_mul, V.v_C (Complex.ofReal_ne_zero.mpr (by linarith [hm a, hm b, hm c])), one_mul]
      have herr : V.v (V.mC b * (V.z a - V.z b) + V.mC c * (V.z a - V.z c)) < V.v (V.z u - V.z a) := by
        refine (V.v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, V.v_m hm b, one_mul]; exact hz_ab.trans_lt hzu_gt
        · rw [map_mul, V.v_m hm c, one_mul]; exact hz_ac.trans_lt hzu_gt
      rw [← hLHS, hM_zu]
      exact (val_add_eq_of_lt V.v (by rwa [hmain])).trans hmain
    have hfzu : V.z u = V.mC a * ((V.z u - V.z a) * V.d u a ^ 3) +
        V.mC b * ((V.z u - V.z b) * V.d u b ^ 3) + V.mC c * ((V.z u - V.z c) * V.d u c ^ 3) := by
      have h := V.sol.fz u
      rw [fin4_erase_three hau.symm hbu.symm hcu.symm hab hac hbc] at h
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton] at h
      simpa [mC, d, NormSol.d, add_assoc] using h
    have hv_zu_le : V.v (V.z u) ≤ V.v (V.z u - V.z a) * V.v (V.d u a) ^ 3 := by
      conv_lhs => rw [hfzu]
      have hta : V.v (V.mC a * ((V.z u - V.z a) * V.d u a ^ 3)) = V.v (V.z u - V.z a) * V.v (V.d u a) ^ 3 := by
        rw [map_mul, V.v_m hm a, one_mul, map_mul, map_pow]
      have htb : V.v (V.mC b * ((V.z u - V.z b) * V.d u b ^ 3)) = V.v (V.z u - V.z a) * V.v (V.d u a) ^ 3 := by
        rw [map_mul, V.v_m hm b, one_mul, map_mul, map_pow, hzu_b, hd_ub]
      have htc : V.v (V.mC c * ((V.z u - V.z c) * V.d u c ^ 3)) = V.v (V.z u - V.z a) * V.v (V.d u a) ^ 3 := by
        rw [map_mul, V.v_m hm c, one_mul, map_mul, map_pow, hzu_c, hd_uc]
      have h12 : V.v (V.mC a * ((V.z u - V.z a) * V.d u a ^ 3) + V.mC b * ((V.z u - V.z b) * V.d u b ^ 3)) ≤
          V.v (V.z u - V.z a) * V.v (V.d u a) ^ 3 :=
        (V.v.map_add _ _).trans (max_le hta.le htb.le)
      exact (V.v.map_add _ _).trans (max_le h12 htc.le)
    have hdua_ge : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d u a) := by
      apply vg_le_of_pow_le (n := 3) (by norm_num); rw [one_pow]
      rw [hv_zu] at hv_zu_le
      have hzu_pos : (0 : V.𝒪.ValueGroup) < V.v (V.z u - V.z a) := lt_of_le_of_lt zero_le hzu_gt
      by_contra hlt; push Not at hlt
      have := mul_lt_mul_of_pos_left hlt hzu_pos; rw [mul_one] at this
      exact not_le_of_gt this hv_zu_le
    have hr2_ua_le : V.v (V.r2 u a) ≤ 1 := V.vr2_le_one_of_vd_ge hau.symm hdua_ge
    have hlt : V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 a u) * V.v (V.r2 b u) * V.v (V.r2 c u) < 1 := by
      rw [V.r2_symm u a, V.r2_symm u b, V.r2_symm u c, hr2_ub, hr2_uc]
      calc V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * V.v (V.r2 u a) * V.v (V.r2 u a) * V.v (V.r2 u a)
          ≤ V.E⁻¹ * V.E⁻¹ * V.E⁻¹ * 1 * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hr2_ua_le) hr2_ua_le) hr2_ua_le
        _ = V.E⁻¹ * V.E⁻¹ * V.E⁻¹ := by simp
        _ < 1 * 1 * 1 := vg_mul_lt_mul_of_lt_of_le
            (vg_mul_lt_mul_of_lt_of_le V.E_inv_lt_one V.E_inv_lt_one.le zero_lt_one) V.E_inv_lt_one.le zero_lt_one
        _ = 1 := by simp
    exact not_le_of_gt hlt hP

-- CLAIM B: No double edges at all
lemma no_dblEdge (hm : ∀ i, 0 < m i) {a b : Fin 4} (hab_d : V.dblEdge a b) : False := by
  have hab : a ≠ b := hab_d.1.1
  cases hpair : Pair4.ofFin a b with
  | none => exact (Pair4.ofFin_ne_none hab hpair).elim
  | some e0 =>
    have he0_d : V.dblEdge e0.fst e0.snd := by
      rcases (Pair4.ofFin_eq_some_iff a b e0).mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab_d
      · exact V.dblEdge_symm hab_d
    obtain ⟨e1, he1_ne, he1_d⟩ := V.ruleU hm e0 he0_d
    have hne_set : ({e0.fst, e0.snd} : Finset (Fin 4)) ≠ {e1.fst, e1.snd} := by
      intro heq; apply he1_ne
      cases e0 <;> cases e1 <;> (try rfl) <;> exact absurd heq (by decide)
    revert he0_d he1_d hne_set
    generalize e0.fst = p; generalize e0.snd = q; generalize e1.fst = r; generalize e1.snd = s
    intro he0_d he1_d hne_set
    have hpq_ne : p ≠ q := he0_d.1.1
    have hrs_ne : r ≠ s := he1_d.1.1
    by_cases hpr : p = r
    · subst hpr
      have hqs : q ≠ s := fun h => hne_set (by subst h; rfl)
      have hqs_d := V.rule2c hqs
        ((Relation.ReflTransGen.single (V.zEdge_symm he0_d.1)).trans (Relation.ReflTransGen.single he1_d.1))
        ((Relation.ReflTransGen.single (V.wEdge_symm he0_d.2)).trans (Relation.ReflTransGen.single he1_d.2))
      exact V.no_dblTriangle hm he0_d he1_d hqs_d
    by_cases hps : p = s
    · subst hps
      have hqr : q ≠ r := fun h => hne_set (by subst h; ext x; simp [or_comm])
      have hrs' := V.dblEdge_symm he1_d
      have hqr_d := V.rule2c hqr
        ((Relation.ReflTransGen.single (V.zEdge_symm he0_d.1)).trans (Relation.ReflTransGen.single hrs'.1))
        ((Relation.ReflTransGen.single (V.wEdge_symm he0_d.2)).trans (Relation.ReflTransGen.single hrs'.2))
      exact V.no_dblTriangle hm he0_d hrs' hqr_d
    by_cases hqr : q = r
    · subst hqr
      have hpq' := V.dblEdge_symm he0_d
      have hps_d := V.rule2c hps
        ((Relation.ReflTransGen.single he0_d.1).trans (Relation.ReflTransGen.single he1_d.1))
        ((Relation.ReflTransGen.single he0_d.2).trans (Relation.ReflTransGen.single he1_d.2))
      exact V.no_dblTriangle hm hpq' he1_d hps_d
    by_cases hqs : q = s
    · subst hqs
      have hpq' := V.dblEdge_symm he0_d; have hrs' := V.dblEdge_symm he1_d
      have hpr_d := V.rule2c hpr
        ((Relation.ReflTransGen.single he0_d.1).trans (Relation.ReflTransGen.single hrs'.1))
        ((Relation.ReflTransGen.single he0_d.2).trans (Relation.ReflTransGen.single hrs'.2))
      exact V.no_dblTriangle hm hpq' hrs' hpr_d
    have hex_z_cross : ∃ x ∈ ({p, q} : Finset (Fin 4)), ∃ y ∈ ({r, s} : Finset (Fin 4)), V.zEdge x y := by
      by_contra hnone; push Not at hnone
      have hclosed : ∀ i ∈ ({p, q} : Finset (Fin 4)), ∀ j, j ∉ ({p, q} : Finset (Fin 4)) → ¬ V.zEdge i j := by
        intro i hi j hj
        have hj_rs : j ∈ ({r, s} : Finset (Fin 4)) := by
          have hu := fin4_univ_eq hpq_ne hpr hps hqr hqs hrs_ne
          have : j ∈ ({p, q, r, s} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ j
          simp only [Finset.mem_insert, Finset.mem_singleton] at this hj ⊢; tauto
        exact hnone i hi j hj_rs
      have h1c := V.rule1c_z hm {p, q} hclosed
      rw [Finset.sum_insert (by simp [hpq_ne]), Finset.sum_singleton] at h1c
      rw [← V.wReach_zh_eq (Relation.ReflTransGen.single he0_d.2)] at h1c
      have hzh0 : V.zh p = 0 := by
        have hfac : V.c2k ((m p + m q : ℝ) : ℂ) * V.zh p = 0 := by
          simp only [Complex.ofReal_add, map_add]; linear_combination h1c
        have hne : V.c2k ((m p + m q : ℝ) : ℂ) ≠ 0 :=
          (map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm p, hm q]))
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have huniq : ∀ j, V.zEdge p j → j = q := fun j hj => by
        by_contra hjq; exact hclosed p (by simp) j (by simp [hj.1.symm, hjq]) hj
      exact (V.zCirc_iff p).mp (V.rule1b_z_uniq hm he0_d.1 huniq).2 hzh0
    have hex_w_cross : ∃ x ∈ ({p, q} : Finset (Fin 4)), ∃ y ∈ ({r, s} : Finset (Fin 4)), V.wEdge x y := by
      by_contra hnone; push Not at hnone
      have hclosed : ∀ i ∈ ({p, q} : Finset (Fin 4)), ∀ j, j ∉ ({p, q} : Finset (Fin 4)) → ¬ V.wEdge i j := by
        intro i hi j hj
        have hj_rs : j ∈ ({r, s} : Finset (Fin 4)) := by
          have hu := fin4_univ_eq hpq_ne hpr hps hqr hqs hrs_ne
          have : j ∈ ({p, q, r, s} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ j
          simp only [Finset.mem_insert, Finset.mem_singleton] at this hj ⊢; tauto
        exact hnone i hi j hj_rs
      have h1c := V.rule1c_w hm {p, q} hclosed
      rw [Finset.sum_insert (by simp [hpq_ne]), Finset.sum_singleton] at h1c
      rw [← V.zReach_wh_eq (Relation.ReflTransGen.single he0_d.1)] at h1c
      have hwh0 : V.wh p = 0 := by
        have hfac : V.c2k ((m p + m q : ℝ) : ℂ) * V.wh p = 0 := by
          simp only [Complex.ofReal_add, map_add]; linear_combination h1c
        have hne : V.c2k ((m p + m q : ℝ) : ℂ) ≠ 0 :=
          (map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm p, hm q]))
        exact (mul_eq_zero.mp hfac).resolve_left hne
      have huniq : ∀ j, V.wEdge p j → j = q := fun j hj => by
        by_contra hjq; exact hclosed p (by simp) j (by simp [hj.1.symm, hjq]) hj
      exact (V.wCirc_iff p).mp (V.rule1b_w_uniq hm he0_d.2 huniq).2 hwh0
    obtain ⟨xz, hxz, yz, hyz, hz_xy⟩ := hex_z_cross
    obtain ⟨xw, hxw, yw, hyw, hw_xy⟩ := hex_w_cross
    have hpr_z : V.zReach p r := by
      have hpx : V.zReach p xz := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxz
        rcases hxz with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single he0_d.1
      have hyr : V.zReach yz r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyz
        rcases hyz with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single (V.zEdge_symm he1_d.1)
      exact hpx.trans ((Relation.ReflTransGen.single hz_xy).trans hyr)
    have hpr_w : V.wReach p r := by
      have hpx : V.wReach p xw := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxw
        rcases hxw with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single he0_d.2
      have hyr : V.wReach yw r := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyw
        rcases hyw with rfl | rfl
        · exact .refl
        · exact Relation.ReflTransGen.single (V.wEdge_symm he1_d.2)
      exact hpx.trans ((Relation.ReflTransGen.single hw_xy).trans hyr)
    have hqr_z : V.zReach q r := (Relation.ReflTransGen.single (V.zEdge_symm he0_d.1)).trans hpr_z
    have hqr_w : V.wReach q r := (Relation.ReflTransGen.single (V.wEdge_symm he0_d.2)).trans hpr_w
    exact V.no_dblTriangle hm he0_d (V.rule2c hpr hpr_z hpr_w) (V.rule2c hqr hqr_z hqr_w)

lemma eq_of_zReach_wReach (hm : ∀ i, 0 < m i) {i j : Fin 4}
    (hz : V.zReach i j) (hw : V.wReach i j) : i = j := by
  by_contra hne; exact V.no_dblEdge hm (V.rule2c hne hz hw)

-- CLAIM C1: max z-degree ≤ 1 and max w-degree ≤ 1
lemma z_deg_le_one (hm : ∀ i, 0 < m i) {x y t : Fin 4} (hxy : V.zEdge x y) (hxt : V.zEdge x t) :
    y = t := by
  by_contra hyt
  obtain ⟨u, hxu, hyu, htu⟩ := fin4_exists_fourth hxy.1 hxt.1 hyt
  have hz_xy : V.zReach x y := Relation.ReflTransGen.single hxy
  have hz_xt : V.zReach x t := Relation.ReflTransGen.single hxt
  have hmem_z : ∀ a : Fin 4, a ≠ u → V.zReach a x := fun a hau => by
    have hu := fin4_univ_eq hxy.1 hxt.1 hxu hyt hyu htu
    have ha : a ∈ ({x, y, t, u} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact .refl
    · exact V.zReach_symm hz_xy
    · exact V.zReach_symm hz_xt
    · exact (hau rfl).elim
  have hw_to_u : ∀ p q, V.wEdge p q → p = u ∨ q = u := by
    intro p q hpq; by_contra hne; push Not at hne
    exact hpq.1 (V.eq_of_zReach_wReach hm ((hmem_z p hne.1).trans (V.zReach_symm (hmem_z q hne.2)))
      (Relation.ReflTransGen.single hpq))
  obtain ⟨p0, q0, hpq0⟩ := V.exists_wEdge hm
  have hex_w_u : ∃ v0, v0 ≠ u ∧ V.wEdge v0 u := by
    rcases hw_to_u p0 q0 hpq0 with rfl | rfl
    · exact ⟨q0, hpq0.1.symm, V.wEdge_symm hpq0⟩
    · exact ⟨p0, hpq0.1, hpq0⟩
  obtain ⟨v0, hv0u, hw_v0u⟩ := hex_w_u
  have hv0_wCirc : V.wCirc v0 :=
    (V.rule1b_w_uniq hm hw_v0u (fun j hj => (hw_to_u v0 j hj).resolve_left hv0u)).2
  have hwCirc_x : V.wCirc x := (V.zReach_wCirc_iff (hmem_z v0 hv0u)).mp hv0_wCirc
  have hwCirc_y : V.wCirc y := (V.zReach_wCirc_iff hz_xy).mp hwCirc_x
  obtain ⟨rx, hrx⟩ := V.rule1b_w_circ hm hwCirc_x
  obtain ⟨ry, hry⟩ := V.rule1b_w_circ hm hwCirc_y
  have hrxu : rx = u := (hw_to_u x rx hrx).resolve_left hxu
  have hryu : ry = u := (hw_to_u y ry hry).resolve_left hyu
  subst hrxu; subst hryu
  exact hxy.1 (V.eq_of_zReach_wReach hm hz_xy
    ((Relation.ReflTransGen.single hrx).trans (Relation.ReflTransGen.single (V.wEdge_symm hry))))

lemma w_deg_le_one (hm : ∀ i, 0 < m i) {x y t : Fin 4} (hxy : V.wEdge x y) (hxt : V.wEdge x t) :
    y = t := by
  by_contra hyt
  obtain ⟨u, hxu, hyu, htu⟩ := fin4_exists_fourth hxy.1 hxt.1 hyt
  have hw_xy : V.wReach x y := Relation.ReflTransGen.single hxy
  have hw_xt : V.wReach x t := Relation.ReflTransGen.single hxt
  have hmem_w : ∀ a : Fin 4, a ≠ u → V.wReach a x := fun a hau => by
    have hu := fin4_univ_eq hxy.1 hxt.1 hxu hyt hyu htu
    have ha : a ∈ ({x, y, t, u} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact .refl
    · exact V.wReach_symm hw_xy
    · exact V.wReach_symm hw_xt
    · exact (hau rfl).elim
  have hz_to_u : ∀ p q, V.zEdge p q → p = u ∨ q = u := by
    intro p q hpq; by_contra hne; push Not at hne
    exact hpq.1 (V.eq_of_zReach_wReach hm (Relation.ReflTransGen.single hpq)
      ((hmem_w p hne.1).trans (V.wReach_symm (hmem_w q hne.2))))
  obtain ⟨p0, q0, hpq0⟩ := V.exists_zEdge hm
  have hex_z_u : ∃ v0, v0 ≠ u ∧ V.zEdge v0 u := by
    rcases hz_to_u p0 q0 hpq0 with rfl | rfl
    · exact ⟨q0, hpq0.1.symm, V.zEdge_symm hpq0⟩
    · exact ⟨p0, hpq0.1, hpq0⟩
  obtain ⟨v0, hv0u, hz_v0u⟩ := hex_z_u
  have hv0_zCirc : V.zCirc v0 :=
    (V.rule1b_z_uniq hm hz_v0u (fun j hj => (hz_to_u v0 j hj).resolve_left hv0u)).2
  have hzCirc_x : V.zCirc x := (V.wReach_zCirc_iff (hmem_w v0 hv0u)).mp hv0_zCirc
  have hzCirc_y : V.zCirc y := (V.wReach_zCirc_iff hw_xy).mp hzCirc_x
  obtain ⟨rx, hrx⟩ := V.rule1b_z_circ hm hzCirc_x
  obtain ⟨ry, hry⟩ := V.rule1b_z_circ hm hzCirc_y
  have hrxu : rx = u := (hz_to_u x rx hrx).resolve_left hxu
  have hryu : ry = u := (hz_to_u y ry hry).resolve_left hyu
  subst hrxu; subst hryu
  exact hxy.1 (V.eq_of_zReach_wReach hm
    ((Relation.ReflTransGen.single hrx).trans (Relation.ReflTransGen.single (V.zEdge_symm hry))) hw_xy)

-- Isolated edge residue cube root and diagonal decay
lemma iso_zEdge_d (hm : ∀ i, 0 < m i) {x y : Fin 4} (hxy : V.zEdge x y) :
    ∃ (hle : V.v (V.d x y) ≤ 1) (cxy : ℂ), V.c2k cxy = V.res (V.d x y) hle ∧
      ‖cxy‖ = Real.rpow (m x + m y)⁻¹ (1 / 3 : ℝ) := by
  have hzhx := (V.rule1b_z_uniq hm hxy (fun j hj => V.z_deg_le_one hm hj hxy)).1
  have hzhy := (V.rule1b_z_uniq hm (V.zEdge_symm hxy) (fun j hj => V.z_deg_le_one hm hj (V.zEdge_symm hxy))).1
  have hsub : V.zh x - V.zh y = V.c2k ((m x + m y : ℝ) : ℂ) * V.Zh x y := by
    rw [hzhx, hzhy, V.Zh_symm x y]; simp only [Complex.ofReal_add, map_add]; ring
  have hsub_ne : V.zh x - V.zh y ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero
      ((map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm x, hm y])))
      (V.zEdge_iff.mp hxy)
  have hvdiff : V.v (V.z x - V.z y) = V.E := by
    refine le_antisymm ((V.v.map_sub _ _).trans (max_le (V.hZ_le x) (V.hZ_le y)))
      (le_of_not_gt fun hlt => hsub_ne ?_)
    have hdiv_lt : V.v ((V.z x - V.z y) / V.e) < 1 := V.v_div_e_lt_one_iff.mpr hlt
    have h0 := (V.res_eq_zero_iff hdiv_lt.le).mpr hdiv_lt
    exact (V.res_z_sub_div_e hdiv_lt.le).symm.trans h0
  have hd1 : V.v (V.d x y) = 1 := by
    apply vg_eq_of_pow_eq (n := 3) (by norm_num); rw [one_pow]
    have hZ : V.E * V.v (V.d x y) ^ 3 = V.E := by
      calc V.E * V.v (V.d x y) ^ 3 = V.v (V.z x - V.z y) * V.v (V.d x y) ^ 3 := by rw [hvdiff]
        _ = V.v (V.Z x y) := by rw [← map_pow, ← map_mul]; rfl
        _ = V.E := hxy.2
    calc V.v (V.d x y) ^ 3 = V.E⁻¹ * (V.E * V.v (V.d x y) ^ 3) := by
          rw [← mul_assoc, inv_mul_cancel₀ V.E_pos.ne', one_mul]
      _ = 1 := by rw [hZ, inv_mul_cancel₀ V.E_pos.ne']
  have hZ_eq : V.Zh x y = (V.zh x - V.zh y) * V.res (V.d x y) hd1.le ^ 3 := by
    have heqL : V.Z x y / V.e = ((V.z x - V.z y) / V.e) * V.d x y ^ 3 := by simp only [Z]; ring
    have hdiff_le : V.v ((V.z x - V.z y) / V.e) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr hvdiff.le
    have hd3_le : V.v (V.d x y ^ 3) ≤ 1 := by rw [map_pow, hd1, one_pow]
    calc V.Zh x y = V.res (V.Z x y / V.e) (V.v_Ze hxy.1) := V.Zh_of_ne hxy.1
      _ = V.res (((V.z x - V.z y) / V.e) * V.d x y ^ 3) (by rw [← heqL]; exact V.v_Ze hxy.1) :=
          V.res_eq_of_eq _ _ heqL
      _ = V.res ((V.z x - V.z y) / V.e) hdiff_le * V.res (V.d x y ^ 3) hd3_le := V.res_mul _ _ _
      _ = (V.zh x - V.zh y) * V.res (V.d x y) hd1.le ^ 3 := by
          rw [V.res_z_sub_div_e hdiff_le, V.res_pow hd1.le 3]
  have hcube : V.res (V.d x y) hd1.le ^ 3 = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) := by
    rw [hsub] at hZ_eq
    have h1 : V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3 = 1 := by
      apply mul_right_cancel₀ (V.zEdge_iff.mp hxy)
      calc V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3 * V.Zh x y
          = V.c2k ((m x + m y : ℝ) : ℂ) * V.Zh x y * V.res (V.d x y) hd1.le ^ 3 := by ring
        _ = 1 * V.Zh x y := by rw [← hZ_eq, one_mul]
    have hinv : V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * V.c2k ((m x + m y : ℝ) : ℂ) = 1 := by
      rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hm x, hm y]),
        Complex.ofReal_one, map_one]
    calc V.res (V.d x y) hd1.le ^ 3
        = (V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * V.c2k ((m x + m y : ℝ) : ℂ)) * V.res (V.d x y) hd1.le ^ 3 := by
            rw [hinv, one_mul]
      _ = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * (V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3) := by
            rw [mul_assoc]
      _ = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) := by rw [h1, mul_one]
  obtain ⟨cxy, hcxy_eq, hcxy_norm⟩ := cube_root_in_C V.c2k (inv_pos.mpr (by linarith [hm x, hm y])) hcube
  exact ⟨hd1.le, cxy, hcxy_eq, hcxy_norm⟩

lemma iso_wEdge_d (hm : ∀ i, 0 < m i) {x y : Fin 4} (hxy : V.wEdge x y) :
    ∃ (hle : V.v (V.d x y) ≤ 1) (cxy : ℂ), V.c2k cxy = V.res (V.d x y) hle ∧
      ‖cxy‖ = Real.rpow (m x + m y)⁻¹ (1 / 3 : ℝ) := by
  have hwhx := (V.rule1b_w_uniq hm hxy (fun j hj => V.w_deg_le_one hm hj hxy)).1
  have hwhy := (V.rule1b_w_uniq hm (V.wEdge_symm hxy) (fun j hj => V.w_deg_le_one hm hj (V.wEdge_symm hxy))).1
  have hsub : V.wh x - V.wh y = V.c2k ((m x + m y : ℝ) : ℂ) * V.Wh x y := by
    rw [hwhx, hwhy, V.Wh_symm x y]; simp only [Complex.ofReal_add, map_add]; ring
  have hsub_ne : V.wh x - V.wh y ≠ 0 := by
    rw [hsub]
    exact mul_ne_zero
      ((map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm x, hm y])))
      (V.wEdge_iff.mp hxy)
  have hvdiff : V.v (V.w x - V.w y) = V.E := by
    refine le_antisymm ((V.v.map_sub _ _).trans (max_le (V.hW_le x) (V.hW_le y)))
      (le_of_not_gt fun hlt => hsub_ne ?_)
    have hdiv_lt : V.v ((V.w x - V.w y) / V.e) < 1 := V.v_div_e_lt_one_iff.mpr hlt
    have h0 := (V.res_eq_zero_iff hdiv_lt.le).mpr hdiv_lt
    exact (V.res_w_sub_div_e hdiv_lt.le).symm.trans h0
  have hd1 : V.v (V.d x y) = 1 := by
    apply vg_eq_of_pow_eq (n := 3) (by norm_num); rw [one_pow]
    have hW : V.E * V.v (V.d x y) ^ 3 = V.E := by
      calc V.E * V.v (V.d x y) ^ 3 = V.v (V.w x - V.w y) * V.v (V.d x y) ^ 3 := by rw [hvdiff]
        _ = V.v (V.W x y) := by rw [← map_pow, ← map_mul]; rfl
        _ = V.E := hxy.2
    calc V.v (V.d x y) ^ 3 = V.E⁻¹ * (V.E * V.v (V.d x y) ^ 3) := by
          rw [← mul_assoc, inv_mul_cancel₀ V.E_pos.ne', one_mul]
      _ = 1 := by rw [hW, inv_mul_cancel₀ V.E_pos.ne']
  have hW_eq : V.Wh x y = (V.wh x - V.wh y) * V.res (V.d x y) hd1.le ^ 3 := by
    have heqL : V.W x y / V.e = ((V.w x - V.w y) / V.e) * V.d x y ^ 3 := by simp only [W]; ring
    have hdiff_le : V.v ((V.w x - V.w y) / V.e) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ V.E_pos).mpr hvdiff.le
    have hd3_le : V.v (V.d x y ^ 3) ≤ 1 := by rw [map_pow, hd1, one_pow]
    calc V.Wh x y = V.res (V.W x y / V.e) (V.v_We hxy.1) := V.Wh_of_ne hxy.1
      _ = V.res (((V.w x - V.w y) / V.e) * V.d x y ^ 3) (by rw [← heqL]; exact V.v_We hxy.1) :=
          V.res_eq_of_eq _ _ heqL
      _ = V.res ((V.w x - V.w y) / V.e) hdiff_le * V.res (V.d x y ^ 3) hd3_le := V.res_mul _ _ _
      _ = (V.wh x - V.wh y) * V.res (V.d x y) hd1.le ^ 3 := by
          rw [V.res_w_sub_div_e hdiff_le, V.res_pow hd1.le 3]
  have hcube : V.res (V.d x y) hd1.le ^ 3 = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) := by
    rw [hsub] at hW_eq
    have h1 : V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3 = 1 := by
      apply mul_right_cancel₀ (V.wEdge_iff.mp hxy)
      calc V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3 * V.Wh x y
          = V.c2k ((m x + m y : ℝ) : ℂ) * V.Wh x y * V.res (V.d x y) hd1.le ^ 3 := by ring
        _ = 1 * V.Wh x y := by rw [← hW_eq, one_mul]
    have hinv : V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * V.c2k ((m x + m y : ℝ) : ℂ) = 1 := by
      rw [← map_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith [hm x, hm y]),
        Complex.ofReal_one, map_one]
    calc V.res (V.d x y) hd1.le ^ 3
        = (V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * V.c2k ((m x + m y : ℝ) : ℂ)) * V.res (V.d x y) hd1.le ^ 3 := by
            rw [hinv, one_mul]
      _ = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) * (V.c2k ((m x + m y : ℝ) : ℂ) * V.res (V.d x y) hd1.le ^ 3) := by
            rw [mul_assoc]
      _ = V.c2k (((m x + m y)⁻¹ : ℝ) : ℂ) := by rw [h1, mul_one]
  obtain ⟨cxy, hcxy_eq, hcxy_norm⟩ := cube_root_in_C V.c2k (inv_pos.mpr (by linarith [hm x, hm y])) hcube
  exact ⟨hd1.le, cxy, hcxy_eq, hcxy_norm⟩

lemma diag_d_lt {x y : Fin 4} (hxy : x ≠ y) (hzh : V.zh x ≠ V.zh y) (hwh : V.wh x ≠ V.wh y) :
    V.v (V.d x y) < 1 := by
  have hvz : V.v (V.z x - V.z y) = V.E := by
    refine le_antisymm ((V.v.map_sub _ _).trans (max_le (V.hZ_le x) (V.hZ_le y))) (le_of_not_gt fun hlt => ?_)
    have hdiv : V.v ((V.z x - V.z y) / V.e) < 1 := V.v_div_e_lt_one_iff.mpr hlt
    have h0 := (V.res_eq_zero_iff hdiv.le).mpr hdiv
    exact hzh (sub_eq_zero.mp ((V.res_z_sub_div_e hdiv.le).symm.trans h0))
  have hvw : V.v (V.w x - V.w y) = V.E := by
    refine le_antisymm ((V.v.map_sub _ _).trans (max_le (V.hW_le x) (V.hW_le y))) (le_of_not_gt fun hlt => ?_)
    have hdiv : V.v ((V.w x - V.w y) / V.e) < 1 := V.v_div_e_lt_one_iff.mpr hlt
    have h0 := (V.res_eq_zero_iff hdiv.le).mpr hdiv
    exact hwh (sub_eq_zero.mp ((V.res_w_sub_div_e hdiv.le).symm.trans h0))
  have h1 := V.v_d2_r2 hxy
  rw [show V.v (V.r2 x y) = V.E * V.E by simp only [r2, map_mul, hvz, hvw]] at h1
  by_contra hge; push Not at hge
  have hd2 : (1 : V.𝒪.ValueGroup) ≤ V.v (V.d x y) ^ 2 := by
    rw [pow_two]; calc (1 : V.𝒪.ValueGroup) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul' hge hge
  have hEE : (1 : V.𝒪.ValueGroup) < V.E * V.E := by
    simpa only [one_mul] using vg_mul_lt_mul_of_lt_of_le V.one_lt_E V.one_lt_E.le V.E_pos
  have hgt : (1 : V.𝒪.ValueGroup) < V.v (V.d x y) ^ 2 * (V.E * V.E) := by
    calc (1 : V.𝒪.ValueGroup) = 1 * 1 := (one_mul 1).symm
      _ < 1 * (V.E * V.E) := mul_lt_mul_of_pos_left hEE zero_lt_one
      _ ≤ V.v (V.d x y) ^ 2 * (V.E * V.E) := mul_le_mul' hd2 le_rfl
  exact ne_of_gt hgt h1

lemma res_U_six (hm : ∀ i, 0 < m i) {p q r s : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hpq_le : V.v (V.d p q) ≤ 1) (hrs_le : V.v (V.d r s) ≤ 1)
    (hpr_le : V.v (V.d p r) ≤ 1) (hqs_le : V.v (V.d q s) ≤ 1)
    (hps_le : V.v (V.d p s) ≤ 1) (hqr_le : V.v (V.d q r) ≤ 1) :
    V.c2k (V.c0 : ℂ) =
      V.c2k ((m p * m q : ℝ) : ℂ) * V.res (V.d p q) hpq_le +
      V.c2k ((m r * m s : ℝ) : ℂ) * V.res (V.d r s) hrs_le +
      V.c2k ((m p * m r : ℝ) : ℂ) * V.res (V.d p r) hpr_le +
      V.c2k ((m q * m s : ℝ) : ℂ) * V.res (V.d q s) hqs_le +
      V.c2k ((m p * m s : ℝ) : ℂ) * V.res (V.d p s) hps_le +
      V.c2k ((m q * m r : ℝ) : ℂ) * V.res (V.d q r) hqr_le := by
  have hU_eq6 : V.sol.U = V.mC p * V.mC q * V.d p q + V.mC r * V.mC s * V.d r s +
      V.mC p * V.mC r * V.d p r + V.mC q * V.mC s * V.d q s +
      V.mC p * V.mC s * V.d p s + V.mC q * V.mC r * V.d q r := by
    unfold NormSol.U
    have h := pair4_sum_eq_six (fun i j => V.mC i * V.mC j * V.d i j)
      (fun i j => by dsimp only [d]; rw [V.sol.d_symm j i]; ring) hpq hpr hps hqr hqs hrs
    simpa [mC, d, NormSol.d, dVal_fst_snd] using h
  have hv_t : ∀ {x y : Fin 4}, V.v (V.d x y) ≤ 1 → V.v (V.mC x * V.mC y * V.d x y) ≤ 1 := by
    intro x y h; rw [map_mul, map_mul, V.v_m hm, V.v_m hm, one_mul, one_mul]; exact h
  have hterm : ∀ {x y : Fin 4} (hle : V.v (V.d x y) ≤ 1) (ht : V.v (V.mC x * V.mC y * V.d x y) ≤ 1),
      V.res (V.mC x * V.mC y * V.d x y) ht = V.c2k ((m x * m y : ℝ) : ℂ) * V.res (V.d x y) hle := by
    intro x y hle ht
    have hxy : V.v (V.mC x * V.mC y) ≤ 1 := by rw [map_mul, V.v_m hm, V.v_m hm, mul_one]
    rw [V.res_mul hxy hle ht, V.res_mul (V.v_m hm x).le (V.v_m hm y).le hxy, V.res_C, V.res_C]
    simp only [Complex.ofReal_mul, map_mul]
  have hU_le1 : V.v V.sol.U ≤ 1 := by rw [V.hU]; exact (V.v_C (Complex.ofReal_ne_zero.mpr V.hc0_pos.ne')).le
  have h1 : V.res V.sol.U hU_le1 = V.c2k (V.c0 : ℂ) :=
    (V.res_eq_of_eq _ (by rw [← V.hU]; exact hU_le1) V.hU).trans (V.res_C _ _)
  have h2 : V.v (V.mC p * V.mC q * V.d p q + V.mC r * V.mC s * V.d r s) ≤ 1 :=
    (V.v.map_add _ _).trans (max_le (hv_t hpq_le) (hv_t hrs_le))
  have h3 : V.v (V.mC p * V.mC q * V.d p q + V.mC r * V.mC s * V.d r s + V.mC p * V.mC r * V.d p r) ≤ 1 :=
    (V.v.map_add _ _).trans (max_le h2 (hv_t hpr_le))
  have h4 : V.v (V.mC p * V.mC q * V.d p q + V.mC r * V.mC s * V.d r s +
      V.mC p * V.mC r * V.d p r + V.mC q * V.mC s * V.d q s) ≤ 1 :=
    (V.v.map_add _ _).trans (max_le h3 (hv_t hqs_le))
  have h5 : V.v (V.mC p * V.mC q * V.d p q + V.mC r * V.mC s * V.d r s +
      V.mC p * V.mC r * V.d p r + V.mC q * V.mC s * V.d q s + V.mC p * V.mC s * V.d p s) ≤ 1 :=
    (V.v.map_add _ _).trans (max_le h4 (hv_t hps_le))
  rw [← h1]
  calc V.res V.sol.U hU_le1
      = V.res _ (by rwa [← hU_eq6]) := V.res_eq_of_eq _ _ hU_eq6
    _ = V.res _ h5 + V.res _ (hv_t hqr_le) := V.res_add h5 _ _
    _ = V.res _ h4 + V.res _ (hv_t hps_le) + V.res _ (hv_t hqr_le) := by rw [V.res_add h4]
    _ = V.res _ h3 + V.res _ (hv_t hqs_le) + V.res _ (hv_t hps_le) + V.res _ (hv_t hqr_le) := by
          rw [V.res_add h3]
    _ = V.res _ h2 + V.res _ (hv_t hpr_le) + V.res _ (hv_t hqs_le) + V.res _ (hv_t hps_le) +
          V.res _ (hv_t hqr_le) := by rw [V.res_add h2]
    _ = V.res _ (hv_t hpq_le) + V.res _ (hv_t hrs_le) + V.res _ (hv_t hpr_le) +
          V.res _ (hv_t hqs_le) + V.res _ (hv_t hps_le) + V.res _ (hv_t hqr_le) := by
          rw [V.res_add (hv_t hpq_le)]
    _ = _ := by
          rw [hterm hpq_le, hterm hrs_le, hterm hpr_le, hterm hqs_le, hterm hps_le, hterm hqr_le]

-- Kill D10
lemma kill_D10 (hm : ∀ i, 0 < m i) {p q r s0 : Fin 4}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s0) (hqr : q ≠ r) (hqs : q ≠ s0) (hrs : r ≠ s0)
    (hz_pq : V.zEdge p q) (hz_rs : V.zEdge r s0) (hw_pr : V.wEdge p r) : False := by
  have hwCirc_p : V.wCirc p := (V.rule1b_w_uniq hm hw_pr (fun j hj => V.w_deg_le_one hm hj hw_pr)).2
  have hwCirc_q : V.wCirc q := (V.zReach_wCirc_iff (Relation.ReflTransGen.single hz_pq)).mp hwCirc_p
  obtain ⟨t, hw_qt⟩ := V.rule1b_w_circ hm hwCirc_q
  have hts : t = s0 := by
    have hu := fin4_univ_eq hpq hpr hps hqr hqs hrs
    have h : t ∈ ({p, q, r, s0} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ t
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (V.no_dblEdge hm ⟨V.zEdge_symm hz_pq, hw_qt⟩).elim
    · exact (hw_qt.1 rfl).elim
    · exact (hpq (V.w_deg_le_one hm (V.wEdge_symm hw_pr) (V.wEdge_symm hw_qt))).elim
    · rfl
  subst t
  have hclosed_pq : ∀ i ∈ ({p, q} : Finset (Fin 4)), ∀ j, j ∉ ({p, q} : Finset (Fin 4)) → ¬ V.zEdge i j := by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl
    · exact hj (Or.inr (V.z_deg_le_one hm hij hz_pq))
    · exact hj (Or.inl (V.z_deg_le_one hm hij (V.zEdge_symm hz_pq)))
  have hclosed_rs : ∀ i ∈ ({r, s0} : Finset (Fin 4)), ∀ j, j ∉ ({r, s0} : Finset (Fin 4)) → ¬ V.zEdge i j := by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl
    · exact hj (Or.inr (V.z_deg_le_one hm hij hz_rs))
    · exact hj (Or.inl (V.z_deg_le_one hm hij (V.zEdge_symm hz_rs)))
  have h1c_pq := V.rule1c_z hm {p, q} hclosed_pq
  rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton] at h1c_pq
  have h1c_rs := V.rule1c_z hm {r, s0} hclosed_rs
  rw [Finset.sum_insert (by simp [hrs]), Finset.sum_singleton] at h1c_rs
  have hzh_pr : V.zh p = V.zh r := V.wReach_zh_eq (Relation.ReflTransGen.single hw_pr)
  have hzh_qs : V.zh q = V.zh s0 := V.wReach_zh_eq (Relation.ReflTransGen.single hw_qt)
  rw [← hzh_pr, ← hzh_qs] at h1c_rs
  have hzh_p_ne : V.zh p ≠ 0 :=
    (V.zCirc_iff p).mp (V.rule1b_z_uniq hm hz_pq (fun j hj => V.z_deg_le_one hm hj hz_pq)).2
  have hmass : m p * m s0 = m q * m r := by
    have h0 : V.c2k ((m p * m s0 - m q * m r : ℝ) : ℂ) * V.zh p = 0 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, map_sub, map_mul]
      linear_combination V.c2k (m s0 : ℂ) * h1c_pq - V.c2k (m q : ℂ) * h1c_rs
    have hc0 := (mul_eq_zero.mp h0).resolve_right hzh_p_ne
    have hC0 : ((m p * m s0 - m q * m r : ℝ) : ℂ) = 0 := V.c2k_inj (hc0.trans (map_zero V.c2k).symm)
    linarith [Complex.ofReal_eq_zero.mp hC0]
  have hzh_pq_ne : V.zh p ≠ V.zh q := by
    intro heq; rw [← heq] at h1c_pq
    have h0 : V.c2k ((m p + m q : ℝ) : ℂ) * V.zh p = 0 := by
      simp only [Complex.ofReal_add, map_add]; linear_combination h1c_pq
    have hne : V.c2k ((m p + m q : ℝ) : ℂ) ≠ 0 :=
      (map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm p, hm q]))
    exact hzh_p_ne ((mul_eq_zero.mp h0).resolve_left hne)
  have hclosed_pr_w : ∀ i ∈ ({p, r} : Finset (Fin 4)), ∀ j, j ∉ ({p, r} : Finset (Fin 4)) → ¬ V.wEdge i j := by
    intro i hi j hj hij
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl
    · exact hj (Or.inr (V.w_deg_le_one hm hij hw_pr))
    · exact hj (Or.inl (V.w_deg_le_one hm hij (V.wEdge_symm hw_pr)))
  have h1c_pr_w := V.rule1c_w hm {p, r} hclosed_pr_w
  rw [Finset.sum_insert (by simp [hpr]), Finset.sum_singleton] at h1c_pr_w
  have hwh_p_ne : V.wh p ≠ 0 := (V.wCirc_iff p).mp hwCirc_p
  have hwh_pr_ne : V.wh p ≠ V.wh r := by
    intro heq; rw [← heq] at h1c_pr_w
    have h0 : V.c2k ((m p + m r : ℝ) : ℂ) * V.wh p = 0 := by
      simp only [Complex.ofReal_add, map_add]; linear_combination h1c_pr_w
    have hne : V.c2k ((m p + m r : ℝ) : ℂ) ≠ 0 :=
      (map_ne_zero_iff V.c2k V.c2k_inj).mpr (Complex.ofReal_ne_zero.mpr (by linarith [hm p, hm r]))
    exact hwh_p_ne ((mul_eq_zero.mp h0).resolve_left hne)
  have hwh_pq : V.wh p = V.wh q := V.zReach_wh_eq (Relation.ReflTransGen.single hz_pq)
  have hwh_rs : V.wh r = V.wh s0 := V.zReach_wh_eq (Relation.ReflTransGen.single hz_rs)
  have hd_ps_lt : V.v (V.d p s0) < 1 :=
    V.diag_d_lt hps (by rw [← hzh_qs]; exact hzh_pq_ne) (by rw [← hwh_rs]; exact hwh_pr_ne)
  have hd_qr_lt : V.v (V.d q r) < 1 :=
    V.diag_d_lt hqr (by rw [← hzh_pr]; exact hzh_pq_ne.symm) (by rw [← hwh_pq]; exact hwh_pr_ne)
  obtain ⟨hd_pq_le, dpq, hdpq_eq, hdpq_norm⟩ := V.iso_zEdge_d hm hz_pq
  obtain ⟨hd_rs_le, drs, hdrs_eq, hdrs_norm⟩ := V.iso_zEdge_d hm hz_rs
  obtain ⟨hd_pr_le, dpr, hdpr_eq, hdpr_norm⟩ := V.iso_wEdge_d hm hw_pr
  obtain ⟨hd_qs_le, dqs, hdqs_eq, hdqs_norm⟩ := V.iso_wEdge_d hm hw_qt
  have hres_U := V.res_U_six hm hpq hpr hps hqr hqs hrs
    hd_pq_le hd_rs_le hd_pr_le hd_qs_le hd_ps_lt.le hd_qr_lt.le
  rw [← hdpq_eq, ← hdrs_eq, ← hdpr_eq, ← hdqs_eq,
    (V.res_eq_zero_iff hd_ps_lt.le).mpr hd_ps_lt, (V.res_eq_zero_iff hd_qr_lt.le).mpr hd_qr_lt] at hres_U
  simp only [mul_zero, add_zero] at hres_U
  have hc0_C : (V.c0 : ℂ) = ((m p * m q : ℝ) : ℂ) * dpq + ((m r * m s0 : ℝ) : ℂ) * drs +
      ((m p * m r : ℝ) : ℂ) * dpr + ((m q * m s0 : ℝ) : ℂ) * dqs := by
    apply V.c2k_inj; simpa [map_add, map_mul] using hres_U
  have hc0_le : V.c0 ≤ m p * m q * Real.rpow (m p + m q)⁻¹ (1 / 3 : ℝ) +
      m r * m s0 * Real.rpow (m r + m s0)⁻¹ (1 / 3 : ℝ) +
      m p * m r * Real.rpow (m p + m r)⁻¹ (1 / 3 : ℝ) +
      m q * m s0 * Real.rpow (m q + m s0)⁻¹ (1 / 3 : ℝ) := by
    have hnorm : ‖(V.c0 : ℂ)‖ = V.c0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos V.hc0_pos]
    rw [← hnorm, hc0_C]
    have htri := norm_add_le
      (((m p * m q : ℝ) : ℂ) * dpq + ((m r * m s0 : ℝ) : ℂ) * drs + ((m p * m r : ℝ) : ℂ) * dpr)
      (((m q * m s0 : ℝ) : ℂ) * dqs)
    have htri2 := norm_add_le
      (((m p * m q : ℝ) : ℂ) * dpq + ((m r * m s0 : ℝ) : ℂ) * drs)
      (((m p * m r : ℝ) : ℂ) * dpr)
    have htri3 := norm_add_le (((m p * m q : ℝ) : ℂ) * dpq) (((m r * m s0 : ℝ) : ℂ) * drs)
    have hn : ∀ (x y : Fin 4) (z0 : ℂ), ‖((m x * m y : ℝ) : ℂ) * z0‖ = m x * m y * ‖z0‖ := fun x y z0 => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (hm x) (hm y))]
    rw [hn q s0, hdqs_norm] at htri
    rw [hn p r, hdpr_norm] at htri2
    rw [hn p q, hn r s0, hdpq_norm, hdrs_norm] at htri3
    linarith
  have hstrict := kill_D10_ineq (hm p) (hm q) (hm r) (hm s0) V.hc0_pos hmass hc0_le
  have hM' : totalMass m = m p + m q + m r + m s0 := fin4_sum_four m hpq hpr hps hqr hqs hrs
  have he2' : pairMassSum m = m p * m q + m r * m s0 + m p * m r + m p * m s0 + m q * m r + m q * m s0 := by
    unfold pairMassSum
    have h := pair4_sum_eq_six (fun i j => m i * m j) (fun i j => mul_comm _ _) hpq hpr hps hqr hqs hrs
    linarith
  have hlb := V.hc0_lb
  rw [hM', he2'] at hlb; linarith

-- Kill D1
lemma kill_D1 (hm : ∀ i, 0 < m i) {a b c d0 : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d0) (hbc : b ≠ c) (hbd : b ≠ d0) (hcd : c ≠ d0)
    (hz_ab : V.zEdge a b) (hno_z_cd : ¬ V.zEdge c d0) : False := by
  have hmem4 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d0 := fun x => by
    have hu := fin4_univ_eq hab hac had hbc hbd hcd
    have h : x ∈ ({a, b, c, d0} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using h
  have hzCirc_iff_ab : ∀ x : Fin 4, V.zCirc x ↔ x = a ∨ x = b := by
    intro x; constructor
    · intro hzx
      obtain ⟨y, hxy⟩ := V.rule1b_z_circ hm hzx
      rcases hmem4 x with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rcases hmem4 y with rfl | rfl | rfl | rfl
        · exact (hbc (V.z_deg_le_one hm hz_ab (V.zEdge_symm hxy))).elim
        · exact (hac (V.z_deg_le_one hm (V.zEdge_symm hz_ab) (V.zEdge_symm hxy))).elim
        · exact (hxy.1 rfl).elim
        · exact (hno_z_cd hxy).elim
      · rcases hmem4 y with rfl | rfl | rfl | rfl
        · exact (hbd (V.z_deg_le_one hm hz_ab (V.zEdge_symm hxy))).elim
        · exact (had (V.z_deg_le_one hm (V.zEdge_symm hz_ab) (V.zEdge_symm hxy))).elim
        · exact (hno_z_cd (V.zEdge_symm hxy)).elim
        · exact (hxy.1 rfl).elim
    · rintro (rfl | rfl)
      · exact (V.rule1b_z_uniq hm hz_ab (fun j hj => V.z_deg_le_one hm hj hz_ab)).2
      · exact (V.rule1b_z_uniq hm (V.zEdge_symm hz_ab) (fun j hj => V.z_deg_le_one hm hj (V.zEdge_symm hz_ab))).2
  have hw_is_cd : ∀ p q, V.wEdge p q → (p = c ∧ q = d0) ∨ (p = d0 ∧ q = c) := by
    intro p q hpq
    have hnot_ab : ∀ x y, V.wEdge x y → (x = a ∨ x = b) → False := by
      intro x y hxy hx
      have hy_ab : y = a ∨ y = b :=
        (hzCirc_iff_ab y).mp ((V.wReach_zCirc_iff (Relation.ReflTransGen.single hxy)).mp ((hzCirc_iff_ab x).mpr hx))
      rcases hx with rfl | rfl <;> rcases hy_ab with rfl | rfl
      · exact hxy.1 rfl
      · exact V.no_dblEdge hm ⟨hz_ab, hxy⟩
      · exact V.no_dblEdge hm ⟨V.zEdge_symm hz_ab, hxy⟩
      · exact hxy.1 rfl
    have hp_cd : p = c ∨ p = d0 := by
      rcases hmem4 p with h | h | h | h
      · exact (hnot_ab p q hpq (Or.inl h)).elim
      · exact (hnot_ab p q hpq (Or.inr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    have hq_cd : q = c ∨ q = d0 := by
      rcases hmem4 q with h | h | h | h
      · exact (hnot_ab q p (V.wEdge_symm hpq) (Or.inl h)).elim
      · exact (hnot_ab q p (V.wEdge_symm hpq) (Or.inr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hp_cd with rfl | rfl <;> rcases hq_cd with rfl | rfl
    · exact (hpq.1 rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hpq.1 rfl).elim
  have hw_cd : V.wEdge c d0 := by
    obtain ⟨p, q, hpq⟩ := V.exists_wEdge hm
    rcases hw_is_cd p q hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpq
    · exact V.wEdge_symm hpq
  have hwCirc_iff_cd : ∀ x : Fin 4, V.wCirc x ↔ x = c ∨ x = d0 := by
    intro x; constructor
    · intro hwx
      obtain ⟨y, hxy⟩ := V.rule1b_w_circ hm hwx
      rcases hw_is_cd x y hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact (V.rule1b_w_uniq hm hw_cd (fun j hj => V.w_deg_le_one hm hj hw_cd)).2
      · exact (V.rule1b_w_uniq hm (V.wEdge_symm hw_cd) (fun j hj => V.w_deg_le_one hm hj (V.wEdge_symm hw_cd))).2
  have hcross_lt : ∀ {x y : Fin 4}, x ≠ y → (x = a ∨ x = b) → (y = c ∨ y = d0) → V.v (V.d x y) < 1 := by
    intro x y hxy hx hy
    have hzx : V.zh x ≠ 0 := (V.zCirc_iff x).mp ((hzCirc_iff_ab x).mpr hx)
    have hzy : V.zh y = 0 := by
      by_contra hne
      have h := (hzCirc_iff_ab y).mp ((V.zCirc_iff y).mpr hne)
      rcases hy with rfl | rfl <;> rcases h with h1 | h1
      · exact hac h1.symm
      · exact hbc h1.symm
      · exact had h1.symm
      · exact hbd h1.symm
    have hwy : V.wh y ≠ 0 := (V.wCirc_iff y).mp ((hwCirc_iff_cd y).mpr hy)
    have hwx : V.wh x = 0 := by
      by_contra hne
      have h := (hwCirc_iff_cd x).mp ((V.wCirc_iff x).mpr hne)
      rcases hx with rfl | rfl <;> rcases h with h1 | h1
      · exact hac h1
      · exact had h1
      · exact hbc h1
      · exact hbd h1
    exact V.diag_d_lt hxy (by rw [hzy]; exact hzx) (by rw [hwx]; exact hwy.symm)
  have hd_ac_lt := hcross_lt hac (Or.inl rfl) (Or.inl rfl)
  have hd_bd_lt := hcross_lt hbd (Or.inr rfl) (Or.inr rfl)
  have hd_ad_lt := hcross_lt had (Or.inl rfl) (Or.inr rfl)
  have hd_bc_lt := hcross_lt hbc (Or.inr rfl) (Or.inl rfl)
  obtain ⟨hd_ab_le, dab, hdab_eq, hdab_norm⟩ := V.iso_zEdge_d hm hz_ab
  obtain ⟨hd_cd_le, dcd, hdcd_eq, hdcd_norm⟩ := V.iso_wEdge_d hm hw_cd
  have hres_U := V.res_U_six hm hab hac had hbc hbd hcd
    hd_ab_le hd_cd_le hd_ac_lt.le hd_bd_lt.le hd_ad_lt.le hd_bc_lt.le
  rw [← hdab_eq, ← hdcd_eq,
    (V.res_eq_zero_iff hd_ac_lt.le).mpr hd_ac_lt, (V.res_eq_zero_iff hd_bd_lt.le).mpr hd_bd_lt,
    (V.res_eq_zero_iff hd_ad_lt.le).mpr hd_ad_lt, (V.res_eq_zero_iff hd_bc_lt.le).mpr hd_bc_lt] at hres_U
  simp only [mul_zero, add_zero] at hres_U
  have hc0_C : (V.c0 : ℂ) = ((m a * m b : ℝ) : ℂ) * dab + ((m c * m d0 : ℝ) : ℂ) * dcd := by
    apply V.c2k_inj; simpa [map_add, map_mul] using hres_U
  have hc0_le : V.c0 ≤ m a * m b * Real.rpow (m a + m b)⁻¹ (1 / 3 : ℝ) +
      m c * m d0 * Real.rpow (m c + m d0)⁻¹ (1 / 3 : ℝ) := by
    have hnorm : ‖(V.c0 : ℂ)‖ = V.c0 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos V.hc0_pos]
    rw [← hnorm, hc0_C]
    have htri := norm_add_le (((m a * m b : ℝ) : ℂ) * dab) (((m c * m d0 : ℝ) : ℂ) * dcd)
    have hn : ∀ (x y : Fin 4) (z0 : ℂ), ‖((m x * m y : ℝ) : ℂ) * z0‖ = m x * m y * ‖z0‖ := fun x y z0 => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (hm x) (hm y))]
    rw [hn a b, hn c d0, hdab_norm, hdcd_norm] at htri; exact htri
  have hstrict := kill_D1_ineq (hm a) (hm b) (hm c) (hm d0) V.hc0_pos hc0_le
  have hM_eq : totalMass m = m a + m b + m c + m d0 := fin4_sum_four m hab hac had hbc hbd hcd
  have he2_eq : pairMassSum m = m a * m b + m c * m d0 + m a * m c + m a * m d0 + m b * m c + m b * m d0 := by
    unfold pairMassSum
    have h := pair4_sum_eq_six (fun i j => m i * m j) (fun i j => mul_comm _ _) hab hac had hbc hbd hcd
    linarith
  have hlb := V.hc0_lb
  rw [hM_eq, he2_eq] at hlb; linarith

end AK

end ValNormSol

/-- No balanced valued 4-body algebraic central configuration exists (`ValNormSol m → False`). -/
lemma valNormSol_false {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) (V : ValNormSol m) : False := by
  classical
  obtain ⟨a, b, hz_ab⟩ := V.exists_zEdge hm
  have hab : a ≠ b := hz_ab.1
  obtain ⟨c, d0, hac, had, hbc, hbd, hcd⟩ := fin4_exists_two_others hab
  by_cases hz_cd : V.zEdge c d0
  · obtain ⟨p0, q0, hw_pq0⟩ := V.exists_wEdge hm
    have hmem4 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d0 := fun x => by
      have hu := fin4_univ_eq hab hac had hbc hbd hcd
      have h : x ∈ ({a, b, c, d0} : Finset (Fin 4)) := by rw [← hu]; exact Finset.mem_univ x
      simpa [Finset.mem_insert, Finset.mem_singleton] using h
    rcases hmem4 p0 with rfl | rfl | rfl | rfl <;> rcases hmem4 q0 with rfl | rfl | rfl | rfl
    · exact hw_pq0.1 rfl
    · exact V.no_dblEdge hm ⟨hz_ab, hw_pq0⟩
    · exact V.kill_D10 hm hab hac had hbc hbd hcd hz_ab hz_cd hw_pq0
    · exact V.kill_D10 hm hab had hac hbd hbc hcd.symm hz_ab (V.zEdge_symm hz_cd) hw_pq0
    · exact V.no_dblEdge hm ⟨V.zEdge_symm hz_ab, hw_pq0⟩
    · exact hw_pq0.1 rfl
    · exact V.kill_D10 hm hab.symm hbc hbd hac had hcd (V.zEdge_symm hz_ab) hz_cd hw_pq0
    · exact V.kill_D10 hm hab.symm hbd hbc had hac hcd.symm (V.zEdge_symm hz_ab) (V.zEdge_symm hz_cd) hw_pq0
    · exact V.kill_D10 hm hab hac had hbc hbd hcd hz_ab hz_cd (V.wEdge_symm hw_pq0)
    · exact V.kill_D10 hm hab.symm hbc hbd hac had hcd (V.zEdge_symm hz_ab) hz_cd (V.wEdge_symm hw_pq0)
    · exact hw_pq0.1 rfl
    · exact V.no_dblEdge hm ⟨hz_cd, hw_pq0⟩
    · exact V.kill_D10 hm hab had hac hbd hbc hcd.symm hz_ab (V.zEdge_symm hz_cd) (V.wEdge_symm hw_pq0)
    · exact V.kill_D10 hm hab.symm hbd hbc had hac hcd.symm (V.zEdge_symm hz_ab) (V.zEdge_symm hz_cd) (V.wEdge_symm hw_pq0)
    · exact V.no_dblEdge hm ⟨V.zEdge_symm hz_cd, hw_pq0⟩
    · exact hw_pq0.1 rfl
  · exact V.kill_D1 hm hab hac had hbc hbd hcd hz_ab hz_cd


end Smale4

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.H1 := by
  classical
  intro m hm
  let S : Set (Smale4.Var4 → ℂ) :=
    {x | ∃ sol : Smale4.NormSol ℂ m,
      (∀ i, x (.z i) = sol.z i) ∧ (∀ i, x (.w i) = sol.w i) ∧ (∀ e, x (.d e) = sol.dp e) ∧
      sol.z 1 - sol.z 0 = sol.w 1 - sol.w 0 ∧
      ∃ uR : ℝ, 0 < uR ∧ sol.U = (uR : ℂ) ∧ Smale4.pairMassSum m ^ 3 ≤ Smale4.totalMass m * uR ^ 3}
  have hS_fin : S.Finite := by
    by_contra hS_inf
    obtain ⟨V⟩ := Smale4.exists_valNormSol_of_infinite hm S hS_inf (fun x hx => hx)
    exact Smale4.valNormSol_false hm V
  refine ⟨hS_fin.toFinset.image (fun x i => x (.z i)), fun q hq _ => ?_⟩
  obtain ⟨a, b, ha, sol, hgauge, hq_eq, uR, huR_pos, huR_eq, huR_lb⟩ :=
    Smale4.exists_physical_normSol hm hq
  let x : Smale4.Var4 → ℂ := fun v => match v with
    | .z i => sol.z i
    | .w i => sol.w i
    | .d e => sol.dp e
  have hx_mem : x ∈ S := ⟨sol, fun _ => rfl, fun _ => rfl, fun _ => rfl, hgauge, uR, huR_pos, huR_eq, huR_lb⟩
  exact ⟨fun i => x (.z i), Finset.mem_image.mpr ⟨x, hS_fin.mem_toFinset.mpr hx_mem, rfl⟩,
    a, b, ha, hq_eq⟩
