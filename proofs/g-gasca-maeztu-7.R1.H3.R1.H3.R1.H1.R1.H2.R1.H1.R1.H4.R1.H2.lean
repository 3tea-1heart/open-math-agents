import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

namespace GridMatch

open Finset
open scoped Classical

abbrev R := Fin 7
abbrev H := Fin 6
abbrev Perm := Equiv.Perm R

variable {X Y Z : R → ℚ} {c : H → ℚ} {P S : H → Perm}

def repeated (Y Z : R → ℚ) (P : H → Perm) (c : H → ℚ) (j : H) : Prop :=
  ∃ (b d : H) (i k : R), i ≠ k ∧
    Z i + Y (P b i) = c j ∧ Z k + Y (P d k) = c j

end GridMatch

/-!
# When the second row labels are affine in the first, all private
omissions can be tested using a slope from a pair of used cells.
-/
noncomputable section
namespace GridMatch
open Finset
open scoped Classical

def affine (X Z : R → ℚ) : Prop :=
  ∀ i, (X 1 - X 0) * (Z i - Z 0) = (Z 1 - Z 0) * (X i - X 0)

theorem slope_exists {X Y Z : R → ℚ} {c : H → ℚ} {P : H → Perm}
    (xi : Function.Injective X) (zi : Function.Injective Z)
    (shift : Function.Injective (fun i => X i - Z i))
    (rep : 3 ≤ (univ.filter (repeated Y Z P c)).card)
    (aff : affine X Z) :
    ∃ (b d : H) (i k : R), i ≠ k ∧ P b i ≠ P d k ∧
      X i + Y (P b i) ≠ X k + Y (P d k) ∧
      let s := Y (P d k) - Y (P b i)
      let r := X i - X k
      let w := fun p q => s * X p + r * Y q
      ∀ p q m n, (Z p + Y q = Z m + Y n ↔ w p q = w m n) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) rep)
  obtain ⟨b,d,i,k,ne,eb,ed⟩ := (mem_filter.mp hj).2
  have eq := eb.trans ed.symm
  have col : P b i ≠ P d k := by
    intro e
    rw [e] at eq
    exact ne (zi (add_right_cancel eq))
  have sym : X i + Y (P b i) ≠ X k + Y (P d k) := by
    intro e
    exact ne (shift (show X i - Z i = X k - Z k from by linarith))
  refine ⟨b,d,i,k,ne,col,sym,?_⟩
  let t := (Z 1 - Z 0) / (X 1 - X 0)
  let e := Z 0 - t * X 0
  have dn : X 1 - X 0 ≠ 0 := sub_ne_zero.mpr (xi.ne (by decide))
  have dz (p : R) : Z p = t * X p + e := by
    have h : Z p - Z 0 = t * (X p - X 0) := by
      unfold t
      rw [div_mul_eq_mul_div,eq_div_iff dn,mul_comm]
      exact aff p
    unfold e
    linarith
  let r := X i - X k
  have rn : r ≠ 0 := sub_ne_zero.mpr (xi.ne ne)
  have coeff : Y (P d k) - Y (P b i) = t * r := by
    rw [dz i,dz k] at eq
    unfold r
    linarith
  dsimp only
  intro p q m n
  rw [coeff,dz p,dz m]
  have reduce (p q : R) : t * r * X p + (X i - X k) * Y q =
      r * (t * X p + Y q) := by unfold r; ring
  rw [reduce,reduce,mul_right_inj' rn]
  constructor <;> intro h <;> linarith

end GridMatch
end

/-!
# A full-rank subsystem of tight rational inequalities

At a feasible point with the most tight rows, a direction annihilating
those rows would permit movement to a new tight row. When all normals
together detect nonzero directions, the tight rows thus contain a basis.
-/
noncomputable section
namespace GridBound
open Finset Matrix Module
open scoped Classical
variable {ι κ : Type} [Fintype ι]

theorem maximal_tight {S : Finset κ} {A : κ → ι → ℚ} {b : κ → ℚ}
    (feas : ∃ y, ∀ j ∈ S, b j ≤ A j ⬝ᵥ y) :
    ∃ y, (∀ j ∈ S, b j ≤ A j ⬝ᵥ y) ∧
      ∀ d : ι → ℚ, (∀ j ∈ S, b j = A j ⬝ᵥ y → A j ⬝ᵥ d = 0) →
      ∀ j ∈ S, A j ⬝ᵥ d = 0 := by
  classical
  let good := fun y => ∀ j ∈ S, b j ≤ A j ⬝ᵥ y
  let tight := fun y => S.filter fun j => b j = A j ⬝ᵥ y
  let P := S.powerset.filter fun U => ∃ y, good y ∧ U = tight y
  have inp (y) (hy : good y) : tight y ∈ P :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),y,hy,rfl⟩
  obtain ⟨x,hx⟩ := feas
  obtain ⟨U,hU,largest⟩ := exists_max_image P Finset.card ⟨_,inp x hx⟩
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp hU).2
  refine ⟨y,hy,?_⟩
  have step (d : ι → ℚ) (hd : ∀ j ∈ S, b j = A j ⬝ᵥ y → A j ⬝ᵥ d = 0) :
      ∀ j ∈ S, 0 ≤ A j ⬝ᵥ d := by
    intro j hj
    by_contra! neg
    let T := S.filter fun k => A k ⬝ᵥ d < 0
    let ratio := fun k => (A k ⬝ᵥ y - b k) / -(A k ⬝ᵥ d)
    obtain ⟨i,hi,minimum⟩ := exists_min_image T ratio ⟨j,mem_filter.mpr ⟨hj,neg⟩⟩
    obtain ⟨his,hi0⟩ := mem_filter.mp hi
    have slack : b i < A i ⬝ᵥ y :=
      lt_of_le_of_ne (hy i his) fun e => hi0.ne (hd i his e)
    have ri : 0 < ratio i := div_pos (sub_pos.mpr slack) (neg_pos.mpr hi0)
    let z := y + ratio i • d
    have atz (k : κ) : A k ⬝ᵥ z = A k ⬝ᵥ y + ratio i * (A k ⬝ᵥ d) := by
      unfold z
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    have hz : good z := by
      intro k hk
      rw [atz]
      by_cases h : A k ⬝ᵥ d < 0
      · have rr := (le_div_iff₀ (neg_pos.mpr h)).mp (minimum k (mem_filter.mpr ⟨hk,h⟩))
        linarith
      · exact (hy k hk).trans (le_add_of_nonneg_right (mul_nonneg ri.le (not_lt.mp h)))
    have sub : tight y ⊆ tight z := by
      intro k hk
      obtain ⟨hs,e⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hs,?_⟩
      rw [atz,hd k hs e,mul_zero,add_zero]
      exact e
    have iz : i ∈ tight z := by
      refine mem_filter.mpr ⟨his,?_⟩
      rw [atz]
      have h : ratio i * -(A i ⬝ᵥ d) = A i ⬝ᵥ y - b i :=
        div_mul_cancel₀ _ (neg_pos.mpr hi0).ne'
      linarith
    have strip : tight y ⊂ tight z :=
      ⟨sub,fun bad => slack.ne (mem_filter.mp (bad iz)).2⟩
    exact (card_lt_card strip).not_ge (largest _ (inp z hz))
  intro d hd j hj
  have pos := step d hd j hj
  have neg := step (-d) (fun k hk e => by rw [dotProduct_neg,hd k hk e,neg_zero]) j hj
  rw [dotProduct_neg] at neg
  exact le_antisymm (neg_nonneg.mp neg) pos

theorem full_rows {S : Finset κ} {A : κ → ι → ℚ}
    (detect : ∀ d : ι → ℚ, (∀ j ∈ S, A j ⬝ᵥ d = 0) → d = 0) :
    ∃ f : ι → κ, (∀ i, f i ∈ S) ∧ LinearIndependent ℚ (A ∘ f) := by
  classical
  let M : Matrix (↑S) ι ℚ := Matrix.of fun j => A j.val
  have inj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro d h
    exact detect d (fun j hj => congrFun h ⟨j,hj⟩)
  have span : Submodule.span ℚ (Set.range M.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row]
    exact LinearMap.finrank_range_of_inj inj
  obtain ⟨J,a,ai,eq,li⟩ := exists_linearIndependent' ℚ M.row
  rw [span] at eq
  let bs := Module.Basis.mk li eq.ge
  let _ := Fintype.ofInjective a ai
  have count : Fintype.card ι = Fintype.card J :=
    (Module.finrank_pi ℚ).symm.trans (Module.finrank_eq_card_basis bs)
  let e := Fintype.equivOfCardEq count
  exact ⟨fun i => (a (e i)).val,fun i => (a (e i)).property,li.comp e e.injective⟩

theorem vertex {S : Finset κ} {A : κ → ι → ℚ} {b : κ → ℚ}
    (feas : ∃ y, ∀ j ∈ S, b j ≤ A j ⬝ᵥ y)
    (detect : ∀ d : ι → ℚ, (∀ j ∈ S, A j ⬝ᵥ d = 0) → d = 0) :
    ∃ y, (∀ j ∈ S, b j ≤ A j ⬝ᵥ y) ∧
      ∃ f : ι → κ, (∀ i, f i ∈ S ∧ b (f i) = A (f i) ⬝ᵥ y) ∧
        LinearIndependent ℚ (A ∘ f) := by
  obtain ⟨y,hy,kill⟩ := maximal_tight feas
  let T := S.filter fun j => b j = A j ⬝ᵥ y
  have h (d : ι → ℚ) (hd : ∀ j ∈ T, A j ⬝ᵥ d = 0) : d = 0 :=
    detect d (kill d (fun j hj e => hd j (mem_filter.mpr ⟨hj,e⟩)))
  obtain ⟨f,hf,li⟩ := full_rows h
  exact ⟨y,hy,f,fun i => mem_filter.mp (hf i),li⟩

end GridBound
end

/-!
# Hadamard's inequality on squared row lengths

Rewriting the volume of the row vectors gives a bound on the square of
the determinant, with no square roots needed in the integer statement.
-/
noncomputable section
namespace GridBound
open Matrix Finset Module
open scoped Classical

theorem hadamard_sq {n : ℕ} {K : ℝ} (M : Matrix (Fin n) (Fin n) ℝ)
    (small : ∀ i, ∑ j, (M i j)^2 ≤ K) : |M.det|^2 ≤ K^n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let x : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun i => WithLp.toLp 2 (fun j => M i j)
  let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let o := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le x
  rw [o.volumeForm_robust' b,Module.Basis.det_apply] at h
  have e : b.toBasis.toMatrix x = Mᵀ := by
    ext i j
    simp [Module.Basis.toMatrix_apply,b,x]
  rw [e,Matrix.det_transpose] at h
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) h 2) ?_
  rw [← prod_pow]
  have bound (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : ‖x i‖^2 ≤ K := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    exact small i
  simpa using prod_le_prod (fun i _ => sq_nonneg ‖x i‖) bound

theorem det_sq {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℤ}
    (M : Matrix ι ι ℤ) (small : ∀ i, ∑ j, (M i j)^2 ≤ K) :
    |M.det|^2 ≤ K^Fintype.card ι := by
  let N := (Int.castRingHom ℝ).mapMatrix M
  let e := (Fintype.equivFin ι).symm
  have b (i) : (∑ j, (N.submatrix e e i j)^2) ≤ (K : ℝ) := by
    change (∑ j, (M (e i) (e j) : ℝ)^2) ≤ (K : ℝ)
    rw [Equiv.sum_comp e (fun j => (M (e i) j : ℝ)^2)]
    exact_mod_cast small (e i)
  have h := hadamard_sq (N.submatrix e e) b
  rw [Matrix.det_submatrix_equiv_self] at h
  unfold N at h
  rw [← RingHom.map_det] at h
  change |(M.det : ℝ)|^2 ≤ (K:ℝ)^Fintype.card ι at h
  exact_mod_cast h

end GridBound
end

/-!
# Homogeneous comparison data have bounded integer solutions

Rescale so all strict comparisons have slack at least one. A full-rank
tight subsystem then yields the integer representative by Cramer's rule.
-/
noncomputable section
namespace GridBound
open Finset Matrix Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem scale_cramer {K L : ℤ} (hl : 0 ≤ L)
    (hn : (K + 1)^Fintype.card ι ≤ L^2) (M : Matrix ι ι ℤ) (v : ι → ℤ) (x : ι → ℚ)
    (small : ∀ i, ∑ j, (M i j)^2 ≤ K) (rhs : ∀ i, |v i| ≤ 1)
    (li : LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix M).row)
    (eq : (Int.castRingHom ℚ).mapMatrix M *ᵥ x = fun i => (v i : ℚ)) :
    ∃ (z : ι → ℤ) (t : ℚ), 0 < t ∧
      (∀ i, |z i| ≤ L) ∧ (fun i => (z i : ℚ)) = t • x := by
  let N := (Int.castRingHom ℚ).mapMatrix M
  have nd : N.det ≠ 0 :=
    (N.isUnit_iff_isUnit_det.mp (Matrix.linearIndependent_rows_iff_isUnit.mp li)).ne_zero
  let u := fun i => (v i : ℚ)
  have solve : N.cramer u = N.det • x := by
    rw [show u = N *ᵥ x from eq.symm,Matrix.cramer_eq_adjugate_mulVec,
      Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have bound (i : ι) : |M.cramer v i| ≤ L := by
    rw [Matrix.cramer_apply]
    have m (j : ι) : (∑ k, (M.updateCol i v j k)^2) ≤ K + 1 := by
      calc
        _ ≤ ∑ k, ((M j k)^2 + if k = i then (v j)^2 else 0) := by
          apply sum_le_sum
          intro k _
          rw [Matrix.updateCol_apply]
          split <;> simp [*,sq_nonneg]
        _ = (∑ k, (M j k)^2) + (v j)^2 := by simp [sum_add_distrib]
        _ ≤ K + 1 := add_le_add (small j) (by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (rhs j))
    have h := (det_sq _ m).trans hn
    exact le_of_sq_le_sq h hl
  have cast : (fun i => (M.cramer v i : ℚ)) = N.det • x := by
    rw [← solve]
    ext i
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    have aux : (Int.castRingHom ℚ).mapMatrix (M.updateCol i v) = N.updateCol i u := by
      ext j k
      change ((M.updateCol i v j k : ℤ) : ℚ) = _
      rw [Matrix.updateCol_apply,Matrix.updateCol_apply]
      split <;> rfl
    exact ((Int.castRingHom ℚ).map_det (M.updateCol i v)).trans (congrArg Matrix.det aux)
  rcases lt_or_gt_of_ne nd with h|h
  · refine ⟨fun i => -(M.cramer v i),-N.det,neg_pos.mpr h,fun i => by
      rw [abs_neg];exact bound i,?_⟩
    rw [neg_smul,← cast]
    ext i
    simp
  · exact ⟨M.cramer v,N.det,h,bound,cast⟩

def coeff (a : ι → ℤ) := fun i => (a i : ℚ)

omit [DecidableEq ι] in
theorem coeff_neg (a : ι → ℤ) (x : ι → ℚ) :
    coeff (-a) ⬝ᵥ x = -(coeff a ⬝ᵥ x) := by
  simp [coeff,dotProduct]

theorem unit_eval (i : ι) (x : ι → ℚ) :
    coeff (Pi.single i 1) ⬝ᵥ x = x i := by
  have h : coeff (Pi.single i 1) = Pi.single i 1 := by
    ext j
    simp [coeff, Pi.single_apply]
  rw [h,single_dotProduct,one_mul]

theorem homogeneous {K L : ℤ} (hk : 1 ≤ K) (hl : 0 ≤ L)
    (hn : (K + 1)^Fintype.card ι ≤ L^2) (x : ι → ℚ) :
    ∃ z : ι → ℤ, (∀ i, |z i| ≤ L) ∧
      ∀ a : ι → ℤ, (∀ i, |a i| ≤ 1) → (∑ i, (a i)^2) ≤ K →
        (0 < coeff a ⬝ᵥ x ↔ 0 < coeff a ⬝ᵥ coeff z) := by
  classical
  let small := fun a : ι → ℤ => (∀ i, |a i| ≤ 1) ∧ (∑ i, (a i)^2) ≤ K
  let S := (Fintype.piFinset (fun _ : ι => Icc (-1 : ℤ) 1)).filter
    (fun a => (∑ i, (a i)^2) ≤ K ∧ 0 ≤ coeff a ⬝ᵥ x)
  have ms (a : ι → ℤ) : a ∈ S ↔ small a ∧ 0 ≤ coeff a ⬝ᵥ x := by
    simp only [S,mem_filter,Fintype.mem_piFinset,mem_Icc,small,abs_le,and_assoc]
  have neg (a) (ha : small a) : small (-a) := by
    simpa [small] using ha
  let b := fun a : ι → ℤ => if 0 < coeff a ⬝ᵥ x then (1 : ℤ) else 0
  have detect (d : ι → ℚ) (hd : ∀ a ∈ S, coeff a ⬝ᵥ d = 0) : d = 0 := by
    ext i
    let u : ι → ℤ := Pi.single i (1 : ℤ)
    have h : small u := by
      constructor
      · intro j
        simp only [u,Pi.single_apply]
        split <;> norm_num
      · simpa [u,Pi.single_apply,ite_pow] using hk
    by_cases p : 0 ≤ coeff u ⬝ᵥ x
    · exact (unit_eval i d).symm.trans (hd u ((ms u).mpr ⟨h,p⟩))
    have hn := hd (-u) ((ms _).mpr ⟨neg u h,by rw [coeff_neg];linarith⟩)
    rw [coeff_neg,neg_eq_zero] at hn
    exact (unit_eval i d).symm.trans hn
  have feas : ∃ y, ∀ a ∈ S, (b a : ℚ) ≤ coeff a ⬝ᵥ y := by
    let T := S.filter fun a => 0 < coeff a ⬝ᵥ x
    by_cases ne : T.Nonempty
    · obtain ⟨q,hq,least⟩ := exists_min_image T (fun a => coeff a ⬝ᵥ x) ne
      have h : 0 < coeff q ⬝ᵥ x := (mem_filter.mp hq).2
      refine ⟨(coeff q ⬝ᵥ x)⁻¹ • x,?_⟩
      intro a ha
      rw [dotProduct_smul,smul_eq_mul]
      unfold b
      split
      · rename_i pa
        rw [Int.cast_one,one_le_inv_mul₀ h]
        exact least a (mem_filter.mpr ⟨ha,pa⟩)
      · rw [Int.cast_zero]
        exact mul_nonneg (inv_pos.mpr h).le ((ms a).mp ha).2
    · refine ⟨x,?_⟩
      intro a ha
      have h : ¬ 0 < coeff a ⬝ᵥ x := fun e => ne ⟨a,mem_filter.mpr ⟨ha,e⟩⟩
      simp only [b,if_neg h,Int.cast_zero]
      exact ((ms a).mp ha).2
  obtain ⟨y,hy,f,hf,li⟩ := vertex feas detect
  let M : Matrix ι ι ℤ := Matrix.of f
  have m (i : ι) : (∑ j, (M i j)^2) ≤ K := ((ms _).mp (hf i).1).1.2
  have rhs (i) : |b (f i)| ≤ 1 := by unfold b;split <;> norm_num
  have eq : (Int.castRingHom ℚ).mapMatrix M *ᵥ y = fun i => (b (f i) : ℚ) := by
    ext i
    exact (hf i).2.symm
  obtain ⟨z,t,ht,bz,ez⟩ := scale_cramer hl hn M (b ∘ f) y m rhs li eq
  have ez' : coeff z = t • y := ez
  have weak (a : ι → ℤ) (ha : small a) (h : 0 ≤ coeff a ⬝ᵥ x) :
      (b a : ℚ) ≤ coeff a ⬝ᵥ y := hy a ((ms a).mpr ⟨ha,h⟩)
  refine ⟨z,bz,?_⟩
  intro a h1 h2
  have ha : small a := ⟨h1,h2⟩
  rw [ez',dotProduct_smul,smul_eq_mul,mul_pos_iff_of_pos_left ht]
  constructor
  · intro h
    have le := weak a ha h.le
    rw [show b a = 1 from if_pos h,Int.cast_one] at le
    exact lt_of_lt_of_le zero_lt_one le
  · intro h
    by_contra! nonpos
    have le := weak (-a) (neg a ha) (by rw [coeff_neg];linarith)
    have nb : (0 : ℚ) ≤ b (-a) := by unfold b;split <;> norm_num
    rw [coeff_neg] at le
    linarith

end GridBound
end

/-!
# Two arrays with seven entries

Only comparisons of sums matter. Subtract the first entry of each array
to leave twelve free coordinates. In a sum select one signed entry
per array. The difference of two readings with the same signs has
coefficients from {-1,0,1}.
-/
noncomputable section
namespace GridSmall
open GridBound
open Finset Matrix
open scoped Classical
abbrev Row := Fin 7
abbrev Axis := Fin 2
abbrev Free := Axis × Fin 6
abbrev Table := Axis → Row → ℚ
abbrev Choice := Axis → Row

def chart (x : Table) : Free → ℚ := fun p => x p.1 p.2.succ - x p.1 0
def reading (s : Axis → ℤ) (x : Table) (p : Choice) : ℚ := ∑ k, s k * x k (p k)
def pick (s : Axis → ℤ) (p : Choice) : Free → ℤ :=
  fun u => if u.2.succ = p u.1 then s u.1 else 0
def diff (s : Axis → ℤ) (p q : Choice) : Free → ℤ := pick s q - pick s p

theorem pick_eval (s : Axis → ℤ) (x : Table) (p : Choice) :
    coeff (pick s p) ⬝ᵥ chart x = reading s x p - reading s x (fun _ => 0) := by
  unfold dotProduct reading
  rw [Fintype.sum_prod_type,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  change (∑ i : Fin 6, ((if i.succ = p k then s k else 0 : ℤ) : ℚ) *
    (x k i.succ - x k 0)) = s k * x k (p k) - s k * x k 0
  generalize p k = a
  cases a using Fin.cases with
  | zero => simp
  | succ j =>
    rw [sum_eq_single j]
    · simp [mul_sub]
    · intro i _ ne
      simp [ne]
    · simp

theorem diff_eval (s : Axis → ℤ) (x : Table) (p q : Choice) :
    coeff (diff s p q) ⬝ᵥ chart x = reading s x q - reading s x p := by
  have e : coeff (diff s p q) = coeff (pick s q) - coeff (pick s p) := by
    ext i
    simp [coeff,diff]
  rw [e,sub_dotProduct,pick_eval,pick_eval]
  ring

theorem diff_small {s : Axis → ℤ} (hs : ∀ i, |s i| ≤ 1) (p q : Choice) :
    ∀ i, |diff s p q i| ≤ 1 := by
  intro i
  simp only [diff,Pi.sub_apply,pick]
  split <;> split <;> simp [hs]


theorem diff_weight {s : Axis → ℤ} (hs : (∑ k, (s k)^2) ≤ 2) (p q : Choice) :
    (∑ i, (diff s p q i)^2) ≤ 4 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ k, 2 * (s k)^2 := by
      refine sum_le_sum fun k _ => ?_
      have one (p : Choice) : (∑ i : Fin 6, (pick s p (k,i))^2) ≤ (s k)^2 := by
        simp only [pick]
        generalize p k = a
        cases a using Fin.cases with
        | zero => simp [sq_nonneg]
        | succ j => simp [ite_pow]
      rw [two_mul]
      refine le_trans ?_ (add_le_add (one q) (one p))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      simp only [diff,Pi.sub_apply,pick]
      split <;> split <;> simp [sq_nonneg]
    _ ≤ 4 := by rw [← mul_sum]; linarith

/-- A finite register for each of the fourteen entries. -/
abbrev Word := Fin (2 * 5^6 + 1)

def encode (z : ℤ) (h : |z| ≤ (5:ℤ)^6) : Word :=
  ⟨(z + 5^6).toNat,by rw [abs_le] at h; norm_num at h ⊢;omega⟩

theorem encode_value (z : ℤ) (h : |z| ≤ (5:ℤ)^6) :
    ((encode z h).val : ℚ) = z + (5:ℚ)^6 := by
  have nonneg : 0 ≤ z + (5:ℤ)^6 := by rw [abs_le] at h;linarith
  have eq : ((encode z h).val : ℤ) = z + (5:ℤ)^6 := Int.toNat_of_nonneg nonneg
  exact_mod_cast eq

def decoded (y : Axis → Row → Word) : Table := fun i j => (y i j).val

theorem pack (x : Table) :
    ∃ y : Axis → Row → Word, ∀ s : Axis → ℤ, (∀ i, |s i| ≤ 1) → (∑ k, (s k)^2) ≤ 2 →
      ∀ p q, (reading s x p < reading s x q ↔
        reading s (decoded y) p < reading s (decoded y) q) := by
  have n : Fintype.card Free = 12 := by simp [Free,Axis]
  obtain ⟨z,bz,sign⟩ := homogeneous (K := 4) (L := 5^6)
    (by decide) (by decide) (by rw [n]; decide) (chart x)
  let y : Axis → Row → Word := fun k i => Fin.cases (encode 0 (by norm_num))
    (fun j => encode (z (k,j)) (bz (k,j))) i
  have ey : chart (decoded y) = coeff z := by
    ext u
    rcases u with ⟨k,j⟩
    simp [chart,decoded,y,encode_value,coeff]
  refine ⟨y,?_⟩
  intro s hs hw p q
  have e := sign (diff s p q) (diff_small hs p q) (diff_weight hw p q)
  rw [← ey,diff_eval,diff_eval,sub_pos,sub_pos] at e
  exact e


structure Labels (X Y A B : Row → ℚ) : Prop where
  xeq : ∀ i j, X i = X j ↔ A i = A j
  yeq : ∀ i j, Y i = Y j ↔ B i = B j
  veq : ∀ i j k l, X i + Y j = X k + Y l ↔ A i + B j = A k + B l

def val (a : Row → Word) : Row → ℚ := fun i => (a i).val

theorem small_labels (X Y : Row → ℚ) :
    ∃ a b : Row → Word, Labels X Y (val a) (val b) := by
  let x : Table := ![X,Y]
  obtain ⟨y,h⟩ := pack x
  have e (s : Axis → ℤ) (hs : ∀ i, |s i| ≤ 1) (hw : (∑ k, (s k)^2) ≤ 2)
      (p q : Choice) :
      reading s x p = reading s x q ↔ reading s (decoded y) p = reading s (decoded y) q := by
    simp only [le_antisymm_iff,← not_lt,h s hs hw p q,h s hs hw q p]
  refine ⟨y 0,y 1,?_⟩
  constructor
  · intro i j
    simpa [reading,Axis,Fin.sum_univ_succ,x,decoded,val] using
      e ![1,0] (by decide) (by decide) ![i,i] ![j,j]
  · intro i j
    simpa [reading,Axis,Fin.sum_univ_succ,x,decoded,val] using
      e ![0,1] (by decide) (by decide) ![i,i] ![j,j]
  · intro i j k l
    simpa [reading,Axis,Fin.sum_univ_succ,x,decoded,val] using
      e ![1,1] (by decide) (by decide) ![i,j] ![k,l]

end GridSmall
end

/-!
# A finite criterion for a one-dimensional space of label differences

Two translations account for constant row and column labels. Fixing
the first row difference also fixes the remaining scale when the kernel
has dimension one modulo translations. A violation of this criterion
can already be witnessed by a pair of 15-bit tables.
-/
noncomputable section
namespace GridSmall
open Finset
open scoped Classical
abbrev Six := Fin 6
abbrev Perm := Equiv.Perm Row

def Fits (X Y : Row → ℚ) (P S : Six → Perm) (A B : Row → ℚ) : Prop :=
  (∀ h i, A i + B (P h i) = A (S h i) + B (S h i)) ∧
  (∀ i j, X i + Y i = X j + Y j → A i + B i = A j + B j)

def Rigid (X Y : Row → ℚ) (P S : Six → Perm) : Prop :=
  ∀ a b : Row → Word, Fits X Y P S (val a) (val b) → a 0 = a 1 →
    ∀ i, a i = a 0 ∧ b i = b 0

variable {X Y A B : Row → ℚ} {P S : Six → Perm}

theorem val_eq {a : Row → Word} {i j : Row} : val a i = val a j ↔ a i = a j := by
  simp only [val,Nat.cast_inj,Fin.ext_iff]

theorem Rigid.kill (rig : Rigid X Y P S) (fits : Fits X Y P S A B) (zero : A 0 = A 1) :
    ∀ i, A i = A 0 ∧ B i = B 0 := by
  obtain ⟨a,b,l⟩ := small_labels A B
  have ok : Fits X Y P S (val a) (val b) :=
    ⟨fun h i => (l.veq _ _ _ _).mp (fits.1 h i),
      fun i j e => (l.veq _ _ _ _).mp (fits.2 i j e)⟩
  have k := rig a b ok (val_eq.mp ((l.xeq 0 1).mp zero))
  intro i
  exact ⟨(l.xeq i 0).mpr (val_eq.mpr (k i).1),(l.yeq i 0).mpr (val_eq.mpr (k i).2)⟩

theorem Rigid.scale (rig : Rigid X Y P S)
    (xi : Function.Injective X) (ai : Function.Injective A)
    (add : ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i))
    (fits : Fits X Y P S A B) :
    ∃ t r s : ℚ, t ≠ 0 ∧ ∀ i, A i = t * X i + r ∧ B i = t * Y i + s := by
  let t := (A 1 - A 0)/(X 1 - X 0)
  let u := fun i => A i - t * X i
  let v := fun i => B i - t * Y i
  have diff (i j k l : Row) (e : X i + Y j = X k + Y l) (f : A i + B j = A k + B l) :
      u i + v j = u k + v l := by
    unfold u v
    linear_combination f - t * e
  have ok : Fits X Y P S u v :=
    ⟨fun h i => diff _ _ _ _ (add h i) (fits.1 h i),
      fun i j e => diff _ _ _ _ e (fits.2 i j e)⟩
  have dx := sub_ne_zero.mpr (xi.ne (by decide : (1 : Row) ≠ 0))
  have da := sub_ne_zero.mpr (ai.ne (by decide : (1 : Row) ≠ 0))
  have z : u 0 = u 1 := by
    have eq : t * (X 1 - X 0) = A 1 - A 0 := div_mul_cancel₀ _ dx
    unfold u
    linarith
  refine ⟨t,u 0,v 0,div_ne_zero da dx,?_⟩
  intro i
  obtain ⟨l,r⟩ := rig.kill ok z i
  exact ⟨by rw [← l];unfold u;ring,by rw [← r];unfold v;ring⟩

theorem Labels.card (l : Labels X Y A B) :
    (univ.image (fun i => X i + Y i)).card ≤ (univ.image (fun i => A i + B i)).card := by
  choose! p hp using show ∀ z ∈ univ.image (fun i => X i + Y i),
      ∃ i, X i + Y i = z from by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_image.mp hz
    exact ⟨i,hi⟩
  apply card_le_card_of_injOn (fun z => A (p z) + B (p z))
  · exact fun z _ => mem_image_of_mem _ (mem_univ _)
  intro x hx y hy e
  exact (hp x hx).symm.trans (((l.veq _ _ _ _).mpr e).trans (hp y hy))

def test (X Y : Row → ℚ) (i k j l p q : Row) : ℚ :=
  (Y l - Y j) * X p + (X i - X k) * Y q

theorem test_eq {t r s : ℚ} (ht : t ≠ 0)
    (e : ∀ i, A i = t * X i + r ∧ B i = t * Y i + s)
    (i k j l p q m n : Row) :
    test X Y i k j l p q = test X Y i k j l m n ↔
      test A B i k j l p q = test A B i k j l m n := by
  have id : test A B i k j l p q - test A B i k j l m n =
      t^2 * (test X Y i k j l p q - test X Y i k j l m n) := by
    unfold test
    rw [(e i).1,(e k).1,(e j).2,(e l).2,(e p).1,(e q).2,(e m).1,(e n).2]
    ring
  conv_rhs => rw [← sub_eq_zero,id,mul_eq_zero,or_iff_right (pow_ne_zero 2 ht),sub_eq_zero]

end GridSmall
end

open GridSmall

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  classical
  intro X Y Z W c P S xi yi zi shift syms add fit rep rig
  have r : Rigid X Y P S := rig
  obtain ⟨t,u,v,_,h⟩ := r.scale xi zi add (show Fits X Y P S Z W from fit)
  have aff : GridMatch.affine X Z := by
    intro i
    rw [(h i).1,(h 0).1,(h 1).1]
    ring
  have bound : 3 ≤ (Finset.univ.filter (GridMatch.repeated Y Z P c)).card := by
    apply rep.trans
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  obtain ⟨g,d,i,k,ne,col,sym,eq⟩ := GridMatch.slope_exists xi zi shift bound aff
  obtain ⟨a,b,l⟩ := small_labels X Y
  have ax : Function.Injective (val a) := fun p q e => xi ((l.xeq p q).mpr e)
  have by' : Function.Injective (val b) := fun p q e => yi ((l.yeq p q).mpr e)
  have ok : Fits X Y P S (val a) (val b) :=
    ⟨fun b i => (l.veq _ _ _ _).mp (add b i),fun i j => (l.veq i i j j).mp⟩
  obtain ⟨f,w,z,nz,scale⟩ := r.scale xi ax add ok
  refine ⟨a,b,ax,by',le_trans syms l.card,ok.1,ok.2,g,d,i,k,ne,col,
    fun e => sym ((l.veq i (P g i) k (P d k)).mpr e),?_⟩
  exact fun p q m n => (eq p q m n).trans (test_eq nz scale i k (P g i) (P d k) p q m n)
