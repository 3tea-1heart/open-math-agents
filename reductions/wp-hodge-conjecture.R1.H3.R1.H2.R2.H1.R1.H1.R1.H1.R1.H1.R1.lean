import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite transport on a projective mesh

By @William7743, with the original problem by @Hennyrick and preceding
reductions by @AnilAlapati, @jimmyvosika and @William7743.

The open assertion below only concerns finite configurations, balanced
four-point moves, and a price game. Prices sum to at most one at each
terminal. The moves may depend on the prices. They do not have to stay
in the manifold and the balance equation allows a transport error.
The proof converts the price game to a common bound by real separation,
then takes limits to obtain a single functional for all holomorphic tests.
The analytic input is a fourth-order estimate on complex lines.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric Filter
open scoped BigOperators Topology ContDiff

/-- At a fixed squared scale, uniformly as the mesh is refined, the
total cost for simultaneous tests can be made subcritical. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X (2*k) k α → period α c = 0) →
  ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧
  ∀ t : ℝ, 0 < t → t < a → t < 1/2 →
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace (2*k))) (g : HChartSpace (2*k) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace (2*k),
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε →
  ∃ (N : ℕ) (z : Fin N → E),
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    ∀ g : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ g i j) → (∀ j, (∑ i, g i j) ≤ 1) →
    ∃ W : Fin N → Fin N → ℝ, t^(k+1) * (∑ i, ∑ j, W i j * g i j) ≤ δ ∧
    ∀ i, let b := fun j => ∑ l, star (z i l) * z j l
    let p := W i
    (∑ j, p j) = 1 ∧
      (∀ j, 0 ≤ p j ∧ (p j ≠ 0 → 1-t ≤ ‖b j‖)) ∧
      ∃ (M : ℕ) (u h : Fin M → E) (q : Fin M → ℝ),
        (∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2) ∧
        (∑ j, q j * ‖h j‖^4) ≤ ε ∧
        let A := {z i} ∪ range (fun j => (b j)⁻¹ • z j) ∪ range u ∪
          range (u+h) ∪ range (u-h) ∪ range (u+Complex.I • h) ∪ range (u-Complex.I • h)
        ∀ f : E → ℝ, (∀ a ∈ A, ∀ b ∈ A, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε → |f a - f b| ≤ 1) →
          |(∑ j, p j * f ((b j)⁻¹ • z j)) - f (z i) -
            ∑ j, q j * (f (u j + h j) + f (u j - h j) +
              f (u j + Complex.I • h j) + f (u j - Complex.I • h j) - 4 * f (u j))| ≤ 1

/-- Uniform control of a balanced step by its fourth moment. -/
def H2 : Prop :=
  ∀ n : ℕ, let E := Fin (n+1) → ℂ
  ∀ P : E → ℂ, Differentiable ℂ P →
  ∃ C : ℝ, 0 < C ∧ ∀ u h : E, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
    ‖P (u + h) + P (u - h) + P (u + Complex.I • h) + P (u - Complex.I • h) -
      4 * P u‖ ≤ C * ‖h‖^4

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Function
open scoped BigOperators Topology

/-- The linear form supplied by separation can be written as a price matrix. -/
lemma price_matrix {N : ℕ} (L : (Fin N → Fin N → ℝ) →L[ℝ] ℝ) :
    ∃ g : Fin N → Fin N → ℝ, (∀ p, L p = ∑ i, ∑ j, p i j * g i j) ∧
      (∀ i j, ∃ p : Fin N → Fin N → ℝ, (∀ x y, p x y ≤ 0) ∧ L p = -g i j) := by
  classical
  let e : Fin N → Fin N → Fin N → Fin N → ℝ :=
    fun i j x y => if i = x then if j = y then 1 else 0 else 0
  refine ⟨fun i j => L (e i j),?_,?_⟩
  · intro p
    have eq : (∑ i, ∑ j, p i j • e i j) = p := by
      funext x y
      simp [Finset.sum_apply,Pi.smul_apply,e,smul_eq_mul,mul_ite]
    have h := congrArg L eq
    simpa only [map_sum,map_smul,smul_eq_mul] using h.symm
  · intro i j
    refine ⟨-(e i j),?_,map_neg L _⟩
    intro x y
    simp only [Pi.neg_apply,e,neg_nonpos]
    split_ifs <;> norm_num

lemma price_open {N : ℕ} {T η : ℝ} :
    IsOpen {p : Fin N → Fin N → ℝ | ∃ w : Fin N → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ T ∧ ∀ i j, p i j < w j + η} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w,hw,cw,bw⟩
  let V : Set (Fin N → Fin N → ℝ) := ⋂ i, ⋂ j, {a | a i j < w j + η}
  refine ⟨V,?_,?_,?_⟩
  · intro a ha
    exact ⟨w,hw,cw,fun i j => mem_iInter.mp (mem_iInter.mp ha i) j⟩
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((continuous_apply j).comp (continuous_apply i)) continuous_const
  · exact mem_iInter.mpr (fun i => mem_iInter.mpr (fun j => bw i j))

lemma price_convex {N : ℕ} {T η : ℝ} :
    Convex ℝ {p : Fin N → Fin N → ℝ | ∃ w : Fin N → ℝ,
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ T ∧ ∀ i j, p i j < w j + η} := by
  rintro p ⟨v,hv,cv,bv⟩ q ⟨w,hw,cw,bw⟩ a b ha hb hab
  refine ⟨fun j => a * v j + b * w j,fun j => add_nonneg (mul_nonneg ha (hv j))
    (mul_nonneg hb (hw j)),?_,?_⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left cv ha) (mul_le_mul_of_nonneg_left cw hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  · intro i j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have h : 0 < a * (v j + η - p i j) + b * (w j + η - q i j) := by
      rcases ha.eq_or_lt with e|h
      · have bp : 0 < b := by linarith
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr (bv i j).le))
          (mul_pos bp (sub_pos.mpr (bw i j)))
      · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr (bv i j)))
          (mul_nonneg hb (sub_nonneg.mpr (bw i j).le))
    nlinarith [congrArg (fun x : ℝ => x * η) hab]
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Function
open scoped BigOperators Topology

/-- A family of matrices that can respond separately to every nonnegative
system of column prices admits a single mixed response dominated by one
column weight vector. The argument does not require closedness or a
bound on the number of possible responses. -/
lemma price_game {N : ℕ} {P : Set (Fin N → Fin N → ℝ)} {B D : ℝ}
    (b : 0 ≤ B) (d : B < D)
    (respond : ∀ g : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ g i j) →
      (∀ j, (∑ i, g i j) ≤ 1) → ∃ p ∈ P, (∑ i, ∑ j, p i j * g i j) ≤ B) :
    ∃ p ∈ convexHull ℝ P, ∃ w : Fin N → ℝ, (∀ j, 0 ≤ w j) ∧
      (∑ j, w j) < D ∧ ∀ i j, p i j ≤ w j := by
  classical
  let T := (B+D)/2
  have bt : B < T := by unfold T; linarith
  have pt := b.trans_lt bt
  have td : T < D := by unfold T; linarith
  let η := (D-T)/(N+1 : ℝ)
  have pe : 0 < η := div_pos (sub_pos.mpr td) (by positivity)
  have add : T + (N:ℝ)*η < D := by
    have eq : (N+1:ℝ)*η = D-T := mul_div_cancel₀ _ (by positivity)
    nlinarith
  let U := {p : Fin N → Fin N → ℝ | ∃ w : Fin N → ℝ,
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) ≤ T ∧ ∀ i j, p i j < w j + η}
  by_cases sep : Disjoint U (convexHull ℝ P)
  · obtain ⟨L,u,lo,hi⟩ := geometric_hahn_banach_open price_convex price_open
      (convex_convexHull ℝ P) sep
    have neg (p : Fin N → Fin N → ℝ) (hp : ∀ i j, p i j ≤ 0) : L p < u :=
      lo _ ⟨0,fun j => le_rfl,by simpa using pt.le,fun i j => by
        simp only [Pi.zero_apply,zero_add]; exact (hp i j).trans_lt pe⟩
    have pu : 0 < u := by simpa using neg 0 (fun _ _ => le_rfl)
    obtain ⟨g,exp,atom⟩ := price_matrix L
    have ng (i j) : 0 ≤ g i j := by
      by_contra! nq
      obtain ⟨p,hp,ep⟩ := atom i j
      have pos : 0 < L p := ep.symm ▸ neg_pos.mpr nq
      have h := neg ((u / L p) • p) (fun x y =>
        mul_nonpos_of_nonneg_of_nonpos (div_pos pu pos).le (hp x y))
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne'] at h
      exact lt_irrefl _ h
    have col (j : Fin N) : (∑ i, T/u * g i j) ≤ 1 := by
      let w := fun y : Fin N => if y=j then T else 0
      have c : (∑ l, w l) ≤ T := by simp [w]
      have h := lo (fun _ => w) ⟨w,fun l => by
        unfold w
        split_ifs <;> first | exact pt.le | exact le_rfl,
        c,fun _ _ => lt_add_of_pos_right _ pe⟩
      rw [exp] at h
      have eq : (∑ i, T/u * g i j) = (∑ i, ∑ y, w y * g i y) / u := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [w,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
        ring
      rw [eq]
      exact (div_le_one pu).mpr h.le
    obtain ⟨p,hp,cheap⟩ := respond (fun i j => T/u * g i j)
      (fun i j => mul_nonneg (div_pos pt pu).le (ng _ _)) col
    have pricey : T ≤ (T/u)*L p := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ pu).mpr (mul_le_mul_of_nonneg_left
        (hi p (subset_convexHull ℝ P hp)) pt.le)
    have eq : (T/u)*L p = ∑ i, ∑ j, p i j * (T/u * g i j) := by
      rw [exp,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    exact False.elim (bt.not_ge (pricey.trans (eq.trans_le cheap)))
  · obtain ⟨p,⟨w,nw,cw,bw⟩,hp⟩ := not_disjoint_iff.mp sep
    refine ⟨p,hp,fun j => w j + η,fun j => add_nonneg (nw j) pe.le,?_,
      fun i j => (bw i j).le⟩
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact lt_of_le_of_lt (add_le_add_left cw _) add

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Function
open scoped BigOperators Topology

section Balance
variable {n N M : ℕ}

lemma local_balance {x : Fin (n+1) → ℂ} {y : Fin N → Fin (n+1) → ℂ}
    {u h : Fin M → Fin (n+1) → ℂ} {q : Fin M → ℝ} {p : Fin N → ℝ}
    {ε : ℝ} {A : Set (Fin (n+1) → ℂ)}
    (nodes : ∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2)
    (mom : (∑ j, q j * ‖h j‖^4) ≤ ε)
    (bal : ∀ f : (Fin (n+1) → ℂ) → ℝ,
      (∀ a ∈ A, ∀ b ∈ A, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε → |f a - f b| ≤ 1) →
      |(∑ j, p j * f (y j)) - f x -
        ∑ j, q j * (f (u j + h j) + f (u j - h j) +
          f (u j + Complex.I • h j) + f (u j - Complex.I • h j) - 4 * f (u j))| ≤ 1)
    (f : (Fin (n+1) → ℂ) → ℝ) (C r : ℝ) (hc : 0 < C) (hr : 0 < r)
    (step : ∀ u h, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
      |f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u| ≤ C * ‖h‖^4)
    (osc : ∀ a b, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε → |f a - f b| ≤ r) :
    |(∑ j, p j * f (y j)) - f x| ≤ r + C * ε := by
  let d := fun j => f (u j + h j) + f (u j - h j) +
    f (u j + Complex.I • h j) + f (u j - Complex.I • h j) - 4 * f (u j)
  have b := bal (fun z => f z / r) (by
    intro a _ b _ ha hb e
    rw [← sub_div,abs_div,abs_of_pos hr]
    exact (div_le_one hr).mpr (osc a b ha hb e))
  simp only [← mul_div_assoc,← add_div,← sub_div,← Finset.sum_div,abs_div,abs_of_pos hr] at b
  have s : |(∑ j, p j * f (y j)) - f x - ∑ j, q j * d j| ≤ r :=
    (div_le_one hr).mp b
  have m : |∑ j, q j * d j| ≤ C * ε := by
    calc
      _ ≤ ∑ j, |q j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, C * (q j * ‖h j‖^4) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul,abs_of_nonneg (nodes j).1,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (step _ _ (nodes j).2.1 (nodes j).2.2) (nodes j).1
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left mom hc.le
  rw [abs_le] at s m ⊢
  constructor <;> linarith
end Balance
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Function
open scoped BigOperators Topology

lemma common_weights {n N : ℕ} {B t ε : ℝ} (bp : 0 < B)
    (z : Fin N → Fin (n+1) → ℂ) (b : Fin N → Fin N → ℂ)
    (response : ∀ g : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ g i j) → (∀ j, (∑ i, g i j) ≤ 1) →
    ∃ W : Fin N → Fin N → ℝ, (∑ i, ∑ j, W i j * g i j) ≤ B ∧
    ∀ i, let b := b i
    let p := W i
    (∑ j, p j) = 1 ∧
      (∀ j, 0 ≤ p j ∧ (p j ≠ 0 → 1-t ≤ ‖b j‖)) ∧
      ∃ (M : ℕ) (u h : Fin M → (Fin (n+1) → ℂ)) (q : Fin M → ℝ),
        (∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2) ∧
        (∑ j, q j * ‖h j‖^4) ≤ ε ∧
        let A := {z i} ∪ range (fun j => (b j)⁻¹ • z j) ∪ range u ∪
          range (u+h) ∪ range (u-h) ∪ range (u+Complex.I • h) ∪ range (u-Complex.I • h)
        ∀ f : (Fin (n+1) → ℂ) → ℝ, (∀ a ∈ A, ∀ b ∈ A, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε → |f a - f b| ≤ 1) →
          |(∑ j, p j * f ((b j)⁻¹ • z j)) - f (z i) -
            ∑ j, q j * (f (u j + h j) + f (u j - h j) +
              f (u j + Complex.I • h j) + f (u j - Complex.I • h j) - 4 * f (u j))| ≤ 1) :
    let E := Fin (n+1) → ℂ
    ∃ (w : Fin N → ℝ) (W : Fin N → Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) < 2 * B ∧ (∀ i j, W i j ≤ w j) ∧
      ∀ i, (∑ j, W i j) = 1 ∧
        (∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → 1-t ≤ ‖b i j‖)) ∧
        ∀ (f : E → ℝ) (C r : ℝ), 0 < C → 0 < r →
        (∀ u h, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
          |f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u| ≤ C * ‖h‖^4) →
        (∀ a d, ‖a‖ ≤ 4 → ‖d‖ ≤ 4 → ‖a-d‖ ≤ ε → |f a - f d| ≤ r) →
          f (z i) ≤ (∑ j, W i j * f ((b i j)⁻¹ • z j)) + (r + C * ε) := by
  classical
  let E := Fin (n+1) → ℂ
  let P : Set (Fin N → Fin N → ℝ) := {W | ∀ i, (∑ j, W i j) = 1 ∧
        (∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → 1-t ≤ ‖b i j‖)) ∧
        ∀ (f : E → ℝ) (C r : ℝ), 0 < C → 0 < r →
        (∀ u h, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
          |f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u| ≤ C * ‖h‖^4) →
        (∀ a d, ‖a‖ ≤ 4 → ‖d‖ ≤ 4 → ‖a-d‖ ≤ ε → |f a - f d| ≤ r) →
          f (z i) ≤ (∑ j, W i j * f ((b i j)⁻¹ • z j)) + (r + C * ε)}
  have game : ∀ g : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ g i j) →
      (∀ j, (∑ i, g i j) ≤ 1) → ∃ W ∈ P, (∑ i, ∑ j, W i j * g i j) ≤ B := by
    intro g hg sg
    obtain ⟨W,cost,rows⟩ := response g hg sg
    refine ⟨W,?_,cost⟩
    intro i
    obtain ⟨mass,cap,M,u,h,q,nodes,mom,bal⟩ := rows i
    refine ⟨mass,cap,?_⟩
    intro f C r hc hr step osc
    have a := local_balance (x:=z i) (y:=fun j => (b i j)⁻¹ • z j) (p:=W i)
      nodes mom bal f C r hc hr step osc
    linarith [(abs_le.mp a).1]
  have cv : Convex ℝ P := by
    intro U hu V hv a d pa pd ad i
    obtain ⟨su,nu,au⟩ := hu i
    obtain ⟨sv,nv,av⟩ := hv i
    refine ⟨?_,?_,?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
        ← Finset.mul_sum,su,sv,mul_one,ad]
    · intro j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg pa (nu j).1) (mul_nonneg pd (nv j).1),?_⟩
      intro nz
      by_contra fail
      have u : U i j = 0 := Classical.byContradiction fun h => fail ((nu j).2 h)
      have v : V i j = 0 := Classical.byContradiction fun h => fail ((nv j).2 h)
      simp [u,v] at nz
    · intro f C r pc pr step osc
      have mp := add_le_add (mul_le_mul_of_nonneg_left (au f C r pc pr step osc) pa)
        (mul_le_mul_of_nonneg_left (av f C r pc pr step osc) pd)
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
        Finset.sum_add_distrib,← Finset.mul_sum]
      rw [← add_mul,ad,one_mul] at mp
      simp only [mul_add] at mp
      have last : a * (r + C * ε) + d * (r + C * ε) = r + C * ε :=
        by rw [← add_mul,ad,one_mul]
      linarith
  obtain ⟨W,mw,w,nw,cw,bw⟩ := price_game bp.le (show B < 2*B by linarith) game
  exact ⟨w,W,nw,cw,bw,convexHull_min (Subset.refl P) cv mw⟩
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Filter Metric
open scoped BigOperators Topology

section Limits

lemma compact_limit {E : Type} [TopologicalSpace E]
    {K : Set E} (hk : IsCompact K) (u : Ultrafilter ℕ)
    (f : ℕ → E) (hf : ∀ j, f j ∈ K) :
    ∃ x ∈ K, Tendsto f (u : Filter ℕ) (𝓝 x) := by
  obtain ⟨x,mx,hx⟩ := hk.ultrafilter_le_nhds (u.map f) (by
    apply le_principal_iff.mpr
    change ∀ᶠ i in (u : Filter ℕ), f i ∈ K
    exact Eventually.of_forall hf)
  exact ⟨x,mx,hx⟩

lemma eventually_all_labels {I : ℕ → Type} (choice : ∀ i, I i)
    {u : Filter ℕ} {R : ∀ i, I i → Prop}
    (h : ∀ j : ∀ i, I i, ∀ᶠ i in u, R i (j i)) :
    ∀ᶠ i in u, ∀ j, R i j := by
  classical
  have ex (i : ℕ) : ∃ j, R i j → ∀ l, R i l := by
    by_cases ok : ∀ l, R i l
    · exact ⟨choice i,fun _ => ok⟩
    · obtain ⟨l,bad⟩ := not_forall.mp ok
      exact ⟨l,fun hl => False.elim (bad hl)⟩
  choose j hj using ex
  exact (h j).mono fun i hi => hj i hi

/-- A common ultrafilter for all the terminal readings. The linear
extension outside continuous functions is used only for the ambient
type of the functional in the parent statement. -/
lemma bounded_functional {E : Type} [TopologicalSpace E]
    {K : Set E} (hk : IsCompact K) (u : Ultrafilter ℕ)
    {N : ℕ → ℕ} (z : ∀ m, Fin (N m) → E) (sz : ∀ m j, z m j ∈ K)
    (w : ∀ m, Fin (N m) → ℝ) (nw : ∀ m j, 0 ≤ w m j)
    (D : ℝ) (dw : ∀ m, (∑ j, w m j) < D) :
    ∃ L : (E → ℂ) →ₗ[ℂ] ℂ, (L (fun _ => 1)).re ≤ D ∧
      ∀ g : E → ℂ, Continuous g →
        Tendsto (fun m => ∑ j, w m j * (g (z m j)).re) (u : Filter ℕ) (𝓝 (L g).re) := by
  classical
  let V : Submodule ℂ (E → ℂ) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun hf hg => Continuous.add hf hg
      smul_mem' := fun a _ hf => continuous_const.smul hf }
  let R : V → ℕ → ℂ := fun f m => ∑ j, (w m j : ℂ) * f.val (z m j)
  have ex (f : V) : ∃ y, Tendsto (R f) (u : Filter ℕ) (𝓝 y) := by
    have cf : Continuous f.val := f.property
    obtain ⟨B,hb⟩ := hk.exists_bound_of_continuousOn cf.continuousOn
    obtain ⟨y,_,hy⟩ := compact_limit (isCompact_closedBall (0 : ℂ) (D * |B|)) u (R f) (by
      intro m
      rw [mem_closedBall,dist_zero_right]
      calc
        _ ≤ ∑ j, ‖(w m j : ℂ) * f.val (z m j)‖ := norm_sum_le _ _
        _ ≤ ∑ j, w m j * |B| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (nw m j)]
          exact mul_le_mul_of_nonneg_left ((hb _ (sz m j)).trans (le_abs_self _)) (nw m j)
        _ ≤ D * |B| := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (dw m).le (abs_nonneg _))
    exact ⟨y,hy⟩
  choose A hA using ex
  let T : V →ₗ[ℂ] ℂ :=
    { toFun := A
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hA (f+g))
        have eq : R (f+g) = fun m => R f m + R g m := by
          funext m
          simp only [R,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
        rw [eq]
        exact (hA f).add (hA g)
      map_smul' := by
        intro a f
        change A (a • f) = a • A f
        apply tendsto_nhds_unique (hA (a • f))
        have eq : R (a • f) = fun m => a * R f m := by
          funext m
          simp only [R,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
        rw [eq]
        exact tendsto_const_nhds.mul (hA f) }
  obtain ⟨L,hL⟩ := T.exists_extend
  have conv (g : E → ℂ) (cg : Continuous g) :
      Tendsto (fun m => ∑ j, w m j * (g (z m j)).re) (u : Filter ℕ) (𝓝 (L g).re) := by
    let f : V := ⟨g,cg⟩
    have lg : L g = A f := DFunLike.congr_fun hL f
    rw [lg]
    have re := (Complex.continuous_re.tendsto _).comp (hA f)
    simpa only [Function.comp_def,R,f,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] using re
  refine ⟨L,?_,conv⟩
  have h := conv (fun _ => 1) continuous_const
  simp only [Complex.one_re,mul_one] at h
  exact le_of_tendsto h (Eventually.of_forall fun m => (dw m).le)

end Limits
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Filter Metric
open scoped BigOperators Topology

section Compare
variable {n : ℕ}

lemma cap_eventually {N : ℕ → ℕ} {u : Filter ℕ}
    (z : ∀ m, Fin (N m) → Fin (n+1) → ℂ)
    (S : Set (Fin (n+1) → ℂ))
    (limits : ∀ j : ∀ m, Fin (N m), ∃ y ∈ S, Tendsto (fun m => z m (j m)) u (𝓝 y))
    (i : ∀ m, Fin (N m)) {x : Fin (n+1) → ℂ}
    (tx : Tendsto (fun m => z m (i m)) u (𝓝 x))
    {t : ℝ} (lt : t < 1/2)
    {f : (Fin (n+1) → ℂ) → ℝ} (cf : Continuous f)
    {g : (Fin (n+1) → ℂ) → ℂ} (cg : Continuous g)
    (ng : ∀ y ∈ S, 0 ≤ (g y).re)
    (major : ∀ y ∈ S, let b := ∑ l, star (x l) * y l
      1-t ≤ ‖b‖ → f (b⁻¹ • y) ≤ (g y).re)
    {r : ℝ} (pr : 0 < r) :
    ∀ᶠ m in u, ∀ j, let b := ∑ l, star (z m (i m) l) * z m j l
      0 ≤ (g (z m j)).re + r ∧ (1-t ≤ ‖b‖ → f (b⁻¹ • z m j) ≤ (g (z m j)).re + r) := by
  apply eventually_all_labels i
  intro j
  obtain ⟨y,my,ty⟩ := limits j
  let a := fun m => ∑ l, star (z m (i m) l) * z m (j m) l
  let b := ∑ l, star (x l) * y l
  have ta : Tendsto a u (𝓝 b) := by
    apply tendsto_finsetSum
    intro l _
    exact ((tendsto_pi_nhds.mp tx l).star).mul (tendsto_pi_nhds.mp ty l)
  have tg : Tendsto (fun m => (g (z m (j m))).re + r) u (𝓝 ((g y).re + r)) :=
    ((Complex.continuous_re.tendsto _).comp ((cg.tendsto _).comp ty)).add tendsto_const_nhds
  have pos := tg.eventually_const_lt (show 0 < (g y).re + r from add_pos_of_nonneg_of_pos (ng y my) pr)
  by_cases inCap : 1-t ≤ ‖b‖
  · have nb : b ≠ 0 := norm_pos_iff.mp (by linarith)
    have tf : Tendsto (fun m => f ((a m)⁻¹ • z m (j m))) u (𝓝 (f (b⁻¹ • y))) :=
      (cf.tendsto _).comp ((ta.inv₀ nb).smul ty)
    have h : f (b⁻¹ • y) < (g y).re + r := (major y my inCap).trans_lt (lt_add_of_pos_right _ pr)
    filter_upwards [pos,tf.eventually_lt tg h] with m hm em
    exact ⟨hm.le,fun _ => em.le⟩
  · filter_upwards [pos,ta.norm.eventually_lt_const (lt_of_not_ge inCap)] with m hm em
    exact ⟨hm.le,fun he => False.elim (em.not_ge he)⟩

end Compare
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Filter Metric
open scoped BigOperators Topology

section Functional
variable {n : ℕ}

lemma functional_bound {N : ℕ → ℕ} {u : Filter ℕ} [u.NeBot]
    (z : ∀ m, Fin (N m) → Fin (n+1) → ℂ)
    (S : Set (Fin (n+1) → ℂ))
    (limits : ∀ j : ∀ m, Fin (N m), ∃ y ∈ S, Tendsto (fun m => z m (j m)) u (𝓝 y))
    (i : ∀ m, Fin (N m)) {x : Fin (n+1) → ℂ}
    (tx : Tendsto (fun m => z m (i m)) u (𝓝 x))
    {t : ℝ} (lt : t < 1/2)
    {ε : ℕ → ℝ} (te : Tendsto ε u (𝓝 0))
    {D : ℝ} (pd : 0 < D)
    (w p : ∀ m, Fin (N m) → ℝ)
    (nw : ∀ m j, 0 ≤ w m j)
    (dw : ∀ m, (∑ j, w m j) < D)
    (wp : ∀ m j, p m j ≤ w m j)
    (cap : ∀ m j, 0 ≤ p m j ∧ (p m j ≠ 0 → 1-t ≤ ‖∑ l, star (z m (i m) l) * z m j l‖))
    {f : (Fin (n+1) → ℂ) → ℝ} (cf : Continuous f)
    {g : (Fin (n+1) → ℂ) → ℂ} (cg : Continuous g)
    (ng : ∀ y ∈ S, 0 ≤ (g y).re)
    (major : ∀ y ∈ S, let b := ∑ l, star (x l) * y l
      1-t ≤ ‖b‖ → f (b⁻¹ • y) ≤ (g y).re)
    {a C : ℝ} (tg : Tendsto (fun m => ∑ j, w m j * (g (z m j)).re) u (𝓝 a))
    (walk : ∀ m (r : ℝ), 0 < r →
      (∀ y d, ‖y‖ ≤ 4 → ‖d‖ ≤ 4 → ‖y-d‖ ≤ ε m → |f y - f d| ≤ r) →
      f (z m (i m)) ≤ (∑ j, p m j * f ((∑ l, star (z m (i m) l) * z m j l)⁻¹ • z m j)) +
        (r + C * ε m)) : f x ≤ a := by
  apply le_of_forall_pos_le_add
  intro d hd
  let r := d / (D + 1)
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨ρ,pρ,osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Fin (n+1) → ℂ) 4).uniformContinuousOn_of_continuous
      cf.continuousOn) r pr
  have bound : f x ≤ (a + D*r) + (r + C*(0:ℝ)) := by
    refine le_of_tendsto_of_tendsto ((cf.tendsto _).comp tx)
      ((tg.add tendsto_const_nhds).add (tendsto_const_nhds.add (tendsto_const_nhds.mul te))) ?_
    filter_upwards [te.eventually_lt_const pρ,cap_eventually z S limits i tx lt cf cg ng major pr]
      with m hm am
    have vr : ∀ y d, ‖y‖ ≤ 4 → ‖d‖ ≤ 4 → ‖y-d‖ ≤ ε m → |f y - f d| ≤ r := by
      intro y d hy hd' h
      rw [← Real.dist_eq]
      exact (osc y (by simpa using hy) d (by simpa using hd')
        (by rw [dist_eq_norm]; exact h.trans_lt hm)).le
    apply le_trans (walk m r pr vr)
    apply add_le_add_left
    calc
      _ ≤ ∑ j, w m j * ((g (z m j)).re + r) := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨nn,bk⟩ := am j
        by_cases hp : p m j = 0
        · rw [hp,zero_mul]
          exact mul_nonneg (nw m j) nn
        · exact (mul_le_mul_of_nonneg_left (bk ((cap m j).2 hp)) (cap m j).1).trans
            (mul_le_mul_of_nonneg_right (wp m j) nn)
      _ ≤ (∑ j, w m j * (g (z m j)).re) + D*r := by
        simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (dw m).le pr.le) _
  have eq : r * (D+1) = d := div_mul_cancel₀ d (by positivity)
  linarith

end Functional
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open Set Filter Metric
open scoped BigOperators Topology

section Functional
variable {n : ℕ}

lemma analytic_bound (analytic : H2) {N : ℕ → ℕ} {u : Filter ℕ} [u.NeBot]
    (z : ∀ m, Fin (N m) → Fin (n+1) → ℂ)
    (S : Set (Fin (n+1) → ℂ))
    (limits : ∀ j : ∀ m, Fin (N m), ∃ y ∈ S, Tendsto (fun m => z m (j m)) u (𝓝 y))
    (i : ∀ m, Fin (N m)) {x : Fin (n+1) → ℂ}
    (tx : Tendsto (fun m => z m (i m)) u (𝓝 x))
    {t : ℝ} (lt : t < 1/2)
    {ε : ℕ → ℝ} (te : Tendsto ε u (𝓝 0))
    {D : ℝ} (pd : 0 < D)
    (w p : ∀ m, Fin (N m) → ℝ)
    (nw : ∀ m j, 0 ≤ w m j)
    (dw : ∀ m, (∑ j, w m j) < D)
    (wp : ∀ m j, p m j ≤ w m j)
    (cap : ∀ m j, 0 ≤ p m j ∧ (p m j ≠ 0 → 1-t ≤ ‖∑ l, star (z m (i m) l) * z m j l‖))
    (P : (Fin (n+1) → ℂ) → ℂ) (hp : Differentiable ℂ P)
    {g : (Fin (n+1) → ℂ) → ℂ} (cg : Continuous g)
    (ng : ∀ y ∈ S, 0 ≤ (g y).re)
    (major : ∀ y ∈ S, let b := ∑ l, star (x l) * y l
      1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re)
    {a : ℝ} (tg : Tendsto (fun m => ∑ j, w m j * (g (z m j)).re) u (𝓝 a))
    (walk : ∀ m (f : (Fin (n+1) → ℂ) → ℝ) (C r : ℝ), 0 < C → 0 < r →
      (∀ v h, ‖v‖ ≤ 3 → ‖h‖ ≤ 1/2 →
        |f (v+h) + f (v-h) + f (v+Complex.I • h) + f (v-Complex.I • h) - 4*f v| ≤ C * ‖h‖^4) →
      (∀ y d, ‖y‖ ≤ 4 → ‖d‖ ≤ 4 → ‖y-d‖ ≤ ε m → |f y - f d| ≤ r) →
      f (z m (i m)) ≤ (∑ j, p m j * f ((∑ l, star (z m (i m) l) * z m j l)⁻¹ • z m j)) +
        (r + C * ε m)) : ‖P x‖ ^ 2 ≤ a := by
  let Q := fun y => 2 * (P y * star (P x)) - P x * star (P x)
  have dq : Differentiable ℂ Q := by unfold Q; fun_prop
  let f := fun y => (Q y).re
  have cf : Continuous f := Complex.continuous_re.comp dq.continuous
  have gap (y) : f y = ‖P y‖ ^ 2 - ‖P y - P x‖ ^ 2 := by
    simp only [f,Q,Complex.star_def,Complex.mul_conj,← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub,Complex.sub_re,Complex.ofReal_re,two_mul,Complex.add_re]
    ring
  have bound (y) : f y ≤ ‖P y‖^2 := by rw [gap]; exact sub_le_self _ (sq_nonneg _)
  have eq : f x = ‖P x‖^2 := by simp [gap]
  obtain ⟨C,hC,diff⟩ := analytic n Q dq
  have step (v h) (hv : ‖v‖ ≤ 3) (hh : ‖h‖ ≤ 1/2) :
      |f (v+h) + f (v-h) + f (v+Complex.I • h) + f (v-Complex.I • h) - 4*f v| ≤ C * ‖h‖^4 := by
    have p₀ := (Complex.abs_re_le_norm _).trans (diff v h hv hh)
    simpa [f,Complex.mul_re] using p₀
  rw [← eq]
  exact functional_bound z S limits i tx lt te pd w p nw dw wp cap cf cg ng
    (fun y hy h => (bound _).trans (major y hy h)) tg (C:=C)
    (fun m r hr => walk m f C r hC hr step)

end Functional
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2.PairCompact
open Set Filter Metric
open scoped BigOperators Topology ContDiff

section Limits
variable {n : ℕ}

lemma lift_cont {u : Fin (n+1) → ℂ} (hu : u ≠ 0) :
    ContinuousAt (projPt (n:=n)) u := by
  apply continuousAt_pi.mpr
  intro p
  exact ((continuous_apply p.1).mul (continuous_apply p.2).star).continuousAt.div
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_apply i).star).continuousAt (normSum_ne_zero' hu)

lemma weights_limit (analytic : H2)
    {k : ℕ} {X : Set (HSpace n)} (sx : SmoothProj n (2*k) X)
    {F : Finset (AmbientForm (HSpace n) (2*k))} (ne : F.Nonempty)
    (cf : ∀ β ∈ F, Continuous β)
    {δ t η D : ℝ} (pt : 0 < t) (lt : t < 1/2) (ph : 0 < η)
    (pd : 0 < D) (cost : t^(k+1)*D < δ)
    {ε : ℕ → ℝ} (te : Tendsto ε atTop (𝓝 0))
    {N : ℕ → ℕ} (z : ∀ m, Fin (N m) → Fin (n+1) → ℂ)
    (w : ∀ m, Fin (N m) → ℝ)
    (W : ∀ m, Fin (N m) → Fin (N m) → ℝ)
    (sz : ∀ m i, (∑ l, z m i l * star (z m i l)) = 1 ∧ projPt (z m i) ∈ X)
    (hit : ∀ m, ∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z m i))‖)
    (nw : ∀ m j, 0 ≤ w m j)
    (dw : ∀ m, (∑ j, w m j) < D)
    (ww : ∀ m i j, W m i j ≤ w m j)
    (row : ∀ m, let E := Fin (n+1) → ℂ
      let z := z m
      let W := W m
      let b := fun i j => ∑ l, star (z i l) * z j l
      let ε := ε m
      ∀ i, (∑ j, W i j) = 1 ∧
        (∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → 1-t ≤ ‖b i j‖)) ∧
        ∀ (f : E → ℝ) (C r : ℝ), 0 < C → 0 < r →
        (∀ u h, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
          |f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u| ≤ C * ‖h‖^4) →
        (∀ a d, ‖a‖ ≤ 4 → ‖d‖ ≤ 4 → ‖a-d‖ ≤ ε → |f a - f d| ≤ r) →
          f (z i) ≤ (∑ j, W i j * f ((b i j)⁻¹ • z j)) + (r + C * ε)) :
  let E := Fin (n+1) → ℂ
  ∃ (S : Set E) (L : (E → ℂ) →ₗ[ℂ] ℂ) (w : E → ℝ),
    (∀ z ∈ S, (∑ i, z i * star (z i)) = 1 ∧ projPt z ∈ X) ∧
    (∀ β ∈ F, ∃ z ∈ S, β (projPt z) ≠ 0) ∧
    (∀ g : E → ℂ, Continuous g → (∀ x ∈ S, 0 ≤ (g x).re) → 0 ≤ (L g).re) ∧
    Continuous w ∧ (∀ x ∈ S, 0 ≤ w x) ∧ t * (L (fun x => (w x : ℂ))).re < δ ∧
    ∀ x ∈ S, ∀ P : E → ℂ, Differentiable ℂ P →
    ∀ g : E → ℂ, Continuous g → (∀ y ∈ S, 0 ≤ (g y).re) →
      (∀ y ∈ S, let b := ∑ i, star (x i) * y i; 1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) →
      t ^ k * ‖P x‖ ^ 2 ≤ w x * (L g).re := by
  classical
  let E := Fin (n+1) → ℂ
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let S : Set E := {x | ∃ i : ∀ m, Fin (N m), Tendsto (fun m => z m (i m)) (u : Filter ℕ) (𝓝 x)}
  have ke := OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.normsum_compact n
  have limits (i : ∀ m, Fin (N m)) :
      ∃ y ∈ S, Tendsto (fun m => z m (i m)) (u : Filter ℕ) (𝓝 y) := by
    obtain ⟨y,_,ty⟩ := compact_limit ke u (fun m => z m (i m)) (fun m => (sz m (i m)).1)
    exact ⟨y,⟨i,ty⟩,ty⟩
  have sp (y) (hy : y ∈ S) : (∑ l, y l * star (y l)) = 1 ∧ projPt y ∈ X := by
    obtain ⟨i,ty⟩ := hy
    have ny : (∑ l, y l * star (y l)) = 1 :=
      ke.isClosed.mem_of_tendsto ty (Eventually.of_forall fun m => (sz m (i m)).1)
    have py := (lift_cont (OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.normsum_one_ne ny)).tendsto.comp ty
    exact ⟨ny,(projective_compact sx.1).isClosed.mem_of_tendsto py
      (Eventually.of_forall fun m => (sz m (i m)).2)⟩
  have readout (β) (hβ : β ∈ F) : ∃ y ∈ S, β (projPt y) ≠ 0 := by
    choose i hi using fun m => hit m β hβ
    obtain ⟨y,my,ty⟩ := limits i
    have py := (lift_cont (OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.normsum_one_ne (sp y my).1)).tendsto.comp ty
    have lb : η ≤ ‖β (projPt y)‖ :=
      ge_of_tendsto (((cf β hβ).tendsto _).comp py).norm (Eventually.of_forall hi)
    exact ⟨y,my,norm_pos_iff.mp (ph.trans_le lb)⟩
  obtain ⟨L,bL,conv⟩ := bounded_functional ke u z (fun m j => (sz m j).1) w nw D dw
  have mean (x) (mx : x ∈ S) (P : E → ℂ) (hp : Differentiable ℂ P)
      (g : E → ℂ) (cg : Continuous g) (ng : ∀ y ∈ S, 0 ≤ (g y).re)
      (major : ∀ y ∈ S, let b := ∑ l, star (x l) * y l
        1-t ≤ ‖b‖ → ‖P (b⁻¹ • y)‖ ^ 2 ≤ (g y).re) :
      ‖P x‖ ^ 2 ≤ (L g).re := by
    obtain ⟨i,tx⟩ := mx
    exact analytic_bound analytic z S limits i tx lt (te.mono_left (Ultrafilter.of_le _)) pd
      w (fun m => W m (i m)) nw dw (fun m => ww m (i m)) (fun m => (row m (i m)).2.1)
      P hp cg ng major (conv g cg) (fun m => (row m (i m)).2.2)
  refine ⟨S,L,fun _ => t^k,sp,readout,?_,continuous_const,fun _ _ => pow_nonneg pt.le k,?_,?_⟩
  · intro g cg ng
    obtain ⟨β,hβ⟩ := ne
    obtain ⟨x,mx,_⟩ := readout β hβ
    have h := mean x mx (fun _ => 0) (differentiable_const _) g cg ng
      (fun y my _ => by simpa using ng y my)
    simpa using h
  · have const : (fun _ : E => ((t^k:ℝ) : ℂ)) = (((t^k:ℝ) : ℂ)) • (fun _ : E => (1:ℂ)) := by
      ext; simp
    rw [const,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,← mul_assoc,← pow_succ']
    exact (mul_le_mul_of_nonneg_left bL (pow_nonneg pt.le _)).trans_lt cost
  · intro x mx P hp g cg ng major
    exact mul_le_mul_of_nonneg_left (mean x mx P hp g cg ng major) (pow_nonneg pt.le k)

end Limits
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Filter
open scoped BigOperators Topology ContDiff

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro game analytic n k X sx hk c hc sc zc diag δ pd
  obtain ⟨a,pa,geo⟩ := game n k X sx hk c hc sc zc diag (δ/4) (by positivity)
  refine ⟨min a (1/2),lt_min pa (by norm_num),?_⟩
  intro t pt sm F hF
  have lt := (lt_min_iff.mp sm).2
  by_cases ne : F.Nonempty
  · obtain ⟨η,ph,fine⟩ := geo t pt (lt_min_iff.mp sm).1 lt F hF
    let E := Fin (n+1) → ℂ
    let ε := fun m : ℕ => 1 / ((m:ℝ)+1)
    have te : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let B := (δ/4) / t^(k+1)
    have pb : 0 < B := by unfold B; positivity
    have sq : 0 < t^(k+1) := by positivity
    have cost : t^(k+1)*(2*B) < δ := by
      have eq : t^(k+1)*B = δ/4 := mul_div_cancel₀ _ sq.ne'
      linarith
    have ex (m : ℕ) : ∃ (N : ℕ) (z : Fin N → E) (w : Fin N → ℝ)
        (W : Fin N → Fin N → ℝ),
        (∀ i, (∑ l, z i l * star (z i l)) = 1 ∧ projPt (z i) ∈ X) ∧
        (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) < 2 * B ∧ (∀ i j, W i j ≤ w j) ∧
        let b := fun i j => ∑ l, star (z i l) * z j l
        let ε := ε m
        ∀ i, (∑ j, W i j) = 1 ∧
          (∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → 1-t ≤ ‖b i j‖)) ∧
          ∀ (f : E → ℝ) (C r : ℝ), 0 < C → 0 < r →
          (∀ u h, ‖u‖ ≤ 3 → ‖h‖ ≤ 1/2 →
            |f (u+h) + f (u-h) + f (u+Complex.I • h) + f (u-Complex.I • h) - 4*f u| ≤ C * ‖h‖^4) →
          (∀ a d, ‖a‖ ≤ 4 → ‖d‖ ≤ 4 → ‖a-d‖ ≤ ε → |f a - f d| ≤ r) →
            f (z i) ≤ (∑ j, W i j * f ((b i j)⁻¹ • z j)) + (r + C * ε) := by
      obtain ⟨N,z,sz,hit,resp⟩ := fine (ε m) (by unfold ε; positivity)
      let b := fun i j => ∑ l, star (z i l) * z j l
      obtain ⟨w,W,good⟩ := common_weights (t:=t) (ε:=ε m) pb z b (by
        intro g ng sg
        obtain ⟨W,pr,ok⟩ := resp g ng sg
        exact ⟨W,(le_div_iff₀' sq).mpr pr,ok⟩)
      exact ⟨N,z,w,W,sz,hit,good⟩
    choose N z w W sz hit nw dw ww row using ex
    exact weights_limit analytic sx ne (fun β hb => ((hF β hb).2.1 0).continuous)
      pt lt ph (by positivity) cost te z w W sz hit nw dw ww row
  · refine ⟨∅,0,fun _ => 0,?_,?_,?_,continuous_const,?_,?_,?_⟩
    · simp
    · exact fun β hb => False.elim (ne ⟨β,hb⟩)
    · simp
    · simp
    · simpa using pd
    · simp

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1
