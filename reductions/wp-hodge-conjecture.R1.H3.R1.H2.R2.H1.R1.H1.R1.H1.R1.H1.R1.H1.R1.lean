import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Polydisk sampling and a finite price game

By @William7743. The geometric input asks for polynomial charts at
a finite panel of unit lifts. Equal labels must come from nearby
parameters. There is one mesh size r. The label count N must satisfy
N * r^(2*k) ≤ C uniformly in the panel and all sufficiently fine
meshes. The threshold for fineness may depend on the panel.
The geometry remains open.

Rescaling each chart by q of order sqrt(t) and choosing r = q / B
gives the cap, derivative and occupancy estimates at the squared scale
t. No cap or weighted coefficient bound is assumed in H1.

A sampling statement, independent of the projective variety, places
each chart on a circle and controls the occupancy of a label on one
regular polygon. Cyclic shifts turn this into a boundary matching at
every angle, with the same loads. A second analytic statement turns
these matchings into finite four-point moves.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric
open scoped BigOperators Real ContDiff

/-- Geometric input. The bound on the number of labels is uniform over the forms. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
  ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ α, OffDiagonalTest X (2*k) k α → period α c = 0) →
  ∃ C : ℝ, 1 ≤ C ∧
  ∀ F : Finset (AmbientForm (HSpace n) (2*k)), (∀ β ∈ F,
    (∀ z ∈ X, ‖β z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    (∀ (U : Set (HChartSpace (2*k))) (g : HChartSpace (2*k) → (Fin (n+1) → ℂ)),
        HolLiftInto X U g → ∀ u ∈ U,
          let Q := fun v => projPt (g v)
          let D := fderiv ℝ Q u
          ∀ v : Fin (2*k+1) → HChartSpace (2*k),
            extDeriv β (Q u) (fun i => D (v i)) = 0) ∧ period β c ≠ 0) →
  let E := Fin (n+1) → ℂ
  ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < η →
  let D := Fin k → ℂ
  ∃ (N M : ℕ) (z : Fin N → E) (m : Fin M → ℕ)
    (a : ∀ l, Fin (m l+1) → Fin k) (v : Fin N → Fin M → E)
    (f : Fin N → D → Fin N),
    (N:ℝ)*r^(2*k) ≤ C ∧
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i, (∑ l, ‖v i l‖) ≤ C) ∧
    (∀ i u, ‖u‖ ≤ 1 →
      let y := z (f i u)
      let b := ∑ j, star (z i j) * y j
      b ≠ 0 ∧ ‖b⁻¹ • y - (z i + ∑ l, (∏ j, u (a l j)) • v i l)‖ ≤ r) ∧
    ∀ i u w, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → f i u = f i w → ‖u-w‖ ≤ r

/-- A holomorphic boundary matching lemma in a finite coordinate space. -/
def H2 : Prop :=
  ∀ n N M : ℕ,
  let D := Fin (n+1)
  let E := D → ℂ
  ∀ ε B δ : ℝ, 0 < ε → 0 ≤ B → 0 < δ →
  ∀ (x : Fin N → E) (v : Fin N → Fin N → E) (ok : Fin N → Fin N → Prop),
    (∀ i, ok i i) → (∀ i, v i i = x i) →
  ∀ g : Fin N → Fin N → ℝ, (∀ i j, 0 ≤ g i j) → (∀ j, (∑ i, g i j) ≤ 1) →
  ∀ w : Fin N → Fin M → ℝ, (∀ i a, 0 ≤ w i a) → (∀ i, (∑ a, w i a) = 1) →
  ∀ P : ℂ → (Fin N × Fin M × D) → ℂ, DifferentiableOn ℂ P (ball 0 3) →
    (∀ i a l, P 0 (i,a,l) = x i l) → (∀ u : ℂ, ‖u‖ ≤ 1 → ∀ j, ‖P u j‖ ≤ 3/2) →
    (∀ c : ℂ, ‖c‖ = 1 → ∃ d : Fin N → Fin M → Fin N,
      B * (∑ i, ∑ a, w i a * g i (d i a)) ≤ δ/2 ∧
      ∀ i a, ok i (d i a) ∧ ‖v i (d i a)‖ ≤ 3 ∧
        ‖v i (d i a) - (fun l => P c (i,a,l))‖ ≤ ε/3) →
  ∃ W : Fin N → Fin N → ℝ, B * (∑ i, ∑ j, W i j * g i j) ≤ δ ∧
  ∀ i, (∑ j, W i j) = 1 ∧ (∀ j, 0 ≤ W i j ∧ (W i j ≠ 0 → ok i j)) ∧
    ∃ (m : ℕ) (u h : Fin m → E) (q : Fin m → ℝ),
      (∀ j, 0 ≤ q j ∧ ‖u j‖ ≤ 3 ∧ ‖h j‖ ≤ 1/2) ∧
      (∑ j, q j * ‖h j‖^4) ≤ ε ∧
      let A := {x i} ∪ range (v i) ∪ range u ∪ range (u+h) ∪ range (u-h) ∪
        range (u+Complex.I • h) ∪ range (u-Complex.I • h)
      ∀ f : E → ℝ, (∀ a ∈ A, ∀ b ∈ A, ‖a‖ ≤ 4 → ‖b‖ ≤ 4 → ‖a-b‖ ≤ ε → |f a - f b| ≤ 1) →
        |(∑ j, W i j * f (v i j)) - f (x i) -
          ∑ j, q j * (f (u j + h j) + f (u j - h j) +
            f (u j + Complex.I • h j) + f (u j - Complex.I • h j) - 4 * f (u j))| ≤ 1

/-- Polynomial sampling. Neither the label positions nor the admissibility rules
are assumed to have any geometric structure. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ n N M B : ℕ, 1 < B → ∀ ε : ℝ, 0 < ε →
  let E := Fin (n+1) → ℂ
  let D := Fin k → ℂ
  ∀ (z : Fin N → E) (y : Fin N → Fin N → E) (ok : Fin N → Fin N → Prop)
    (m : Fin M → ℕ) (a : ∀ l, Fin (m l+1) → Fin k) (v : Fin N → Fin M → E)
    (f : Fin N → D → Fin N),
    (∀ i, (∑ l, ‖v i l‖) ≤ 1/2 ∧
      (∑ l, ((m l:ℝ)+1)*‖v i l‖) ≤ ε*B/2) →
    (∀ i u, ‖u‖ ≤ 1 → ok i (f i u) ∧
      ‖y i (f i u) - (z i + ∑ l, (∏ j, u (a l j)) • v i l)‖ ≤ ε) →
    (∀ i u w, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → f i u = f i w → ‖u-w‖ ≤ 1/(B:ℝ)) →
    let R := B^(k*4)
    ∃ (s : ℕ) (h : Fin N → Fin s → E) (d : Fin N → Fin R → Fin N),
      (∀ i j, ((Finset.univ.filter fun b => d i b = j).card:ℝ) ≤ C*(B:ℝ)^(2*k)) ∧
      (∀ i, (∑ l, ‖h i l‖) ≤ 1/2 ∧
        (∑ l, ((l.val:ℝ)+1)*‖h i l‖) ≤ ε*R) ∧
      ∀ i b,
        let u := Complex.exp (2 * Real.pi * Complex.I * (b.val:ℂ) / (R:ℂ))
        ok i (d i b) ∧ ‖y i (d i b) - (z i + ∑ l, u^(l.val+1) • h i l)‖ ≤ ε
end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric
open scoped BigOperators Real ContDiff


lemma arg_rotation {c : ℂ} (nc : ‖c‖ = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 2 * Real.pi ∧ Complex.exp (x*Complex.I) = c := by
  have e := Complex.norm_mul_exp_arg_mul_I c
  rw [nc,Complex.ofReal_one,one_mul] at e
  by_cases pos : 0 ≤ c.arg
  · exact ⟨c.arg,pos,by linarith [Complex.arg_le_pi c,Real.pi_pos],e⟩
  refine ⟨c.arg + 2*Real.pi,by linarith [Complex.neg_pi_lt_arg c,Real.pi_pos],by linarith,?_⟩
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,add_mul,
    Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,e]

lemma exponential_step {u v : ℝ} :
    ‖Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)‖ ≤ 2 * ‖u-v‖ := by
  have nu := Complex.norm_exp_ofReal_mul_I u
  have nv := Complex.norm_exp_ofReal_mul_I v
  by_cases h : ‖u-v‖ ≤ 1
  · have eq : Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I) =
        (Complex.exp ((↑(u-v):ℂ) * Complex.I) - 1) * Complex.exp (v * Complex.I) := by
      rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub,← add_mul,sub_add_cancel]
    have norm : ‖(↑(u-v):ℂ) * Complex.I‖ = ‖u-v‖ := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    rw [eq,norm_mul,nv,mul_one]
    exact (Complex.norm_exp_sub_one_le (norm.trans_le h)).trans_eq (by rw [norm])
  exact (norm_sub_le _ _).trans (by linarith)

lemma rotation_grid {R : ℕ} (pr : 0 < R) {c : ℂ} (nc : ‖c‖ = 1) :
    let r := fun a : Fin R => Complex.exp (2 * Real.pi * Complex.I * (a.val:ℂ) / (R:ℂ))
    (∀ a, ‖r a‖ = 1) ∧ (∀ a b, r (a+b) = r a * r b) ∧
      ∃ b : Fin R, ‖r b - c‖ ≤ 16/(R:ℝ) := by
  intro r
  have p : 0 < (R:ℝ) := by exact_mod_cast pr
  have nr : (R:ℂ) ≠ 0 := by exact_mod_cast pr.ne'
  have formula (a : Fin R) :
      r a = Complex.exp ((↑(2 * Real.pi * (a.val:ℝ) / (R:ℝ)):ℂ) * Complex.I) := by
    unfold r
    push_cast
    congr 1
    ring
  refine ⟨fun a => by rw [formula,Complex.norm_exp_ofReal_mul_I],?_,?_⟩
  · intro a b
    unfold r
    rw [Fin.val_add_eq_ite,← Complex.exp_add]
    split
    next ge =>
      rw [Nat.cast_sub ge,Nat.cast_add]
      have eq : 2 * (Real.pi:ℂ) * Complex.I * ((a.val:ℂ) + b.val - R) / R =
          2 * (Real.pi:ℂ) * Complex.I * a.val / R +
          2 * (Real.pi:ℂ) * Complex.I * b.val / R - 2 * (Real.pi:ℂ) * Complex.I := by
        field_simp
      rw [eq,Complex.exp_sub,Complex.exp_two_pi_mul_I,div_one]
    next =>
      rw [Nat.cast_add]
      congr 1
      ring
  · obtain ⟨x,px,lx,ex⟩ := arg_rotation nc
    let u := x*R/(2*Real.pi)
    have pu : 0 ≤ u := by unfold u; positivity
    have su : u < R := by
      apply (div_lt_iff₀ Real.two_pi_pos).mpr
      rw [mul_comm (R:ℝ)]
      exact mul_lt_mul_of_pos_right lx p
    let b : Fin R := ⟨⌊u⌋₊,(Nat.floor_lt pu).mpr su⟩
    have l : (b.val:ℝ) * (2*Real.pi) ≤ x*R :=
      (le_div_iff₀ Real.two_pi_pos).mp (Nat.floor_le pu)
    have h : x*R < ((b.val:ℝ)+1) * (2*Real.pi) :=
      (div_lt_iff₀ Real.two_pi_pos).mp (Nat.lt_floor_add_one u)
    let y := 2 * Real.pi * (b.val:ℝ) / (R:ℝ)
    have ey : y * R = 2 * Real.pi * (b.val:ℝ) := div_mul_cancel₀ _ p.ne'
    have low : y ≤ x := le_of_mul_le_mul_right (by rw [ey]; linarith) p
    have upper : 2 * ‖y-x‖ ≤ 16/(R:ℝ) := by
      rw [Real.norm_of_nonpos (sub_nonpos.mpr low)]
      apply (le_div_iff₀ p).mpr
      linarith [Real.pi_le_four]
    refine ⟨b,?_⟩
    rw [formula,← ex]
    exact exponential_step.trans upper

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric
open scoped BigOperators Real ContDiff


lemma unit_powers {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (j : ℕ) :
    ‖u^j - v^j‖ ≤ j * ‖u-v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    have eq : u^j * u - v^j * v = (u^j - v^j) * u + v^j * (u-v) := by ring
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hu,norm_pow,hv,one_pow,mul_one,one_mul]
    exact add_le_add ih le_rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : ℕ}

lemma small_series (v : Fin M → E) (hv : (∑ l, ‖v l‖) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖∑ l, u^(l.val+1) • v l‖ ≤ 1/2 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans hv)
  rw [norm_smul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)

lemma series_grid (v : Fin M → E) {R ε : ℝ} (p : 0 < R)
    (hv : (∑ l, ((l.val:ℝ)+1) * ‖v l‖) ≤ ε*R)
    {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (close : ‖u-z‖ ≤ 16/R) :
    ‖(∑ l, u^(l.val+1) • v l) - ∑ l, z^(l.val+1) • v l‖ ≤ 16*ε := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l, (16/R) * (((l.val:ℝ)+1) * ‖v l‖) := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← sub_smul,norm_smul]
      have le := (unit_powers hu hz (l.val+1)).trans
        (mul_le_mul_of_nonneg_left close (by positivity))
      push_cast at le
      exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16/R)).trans_eq (by field_simp)

lemma cyclic_load {N R : ℕ} (pr : 0 < R) [NeZero R] (b : Fin R)
    (d : Fin R → Fin N) (j : Fin N) {L : ℝ}
    (bound : ((Finset.univ.filter fun a => d a = j).card : ℝ) ≤ R * L) :
    (∑ a : Fin R, if d (a+b) = j then (1/(R:ℝ)) else 0) ≤ L := by
  have p : 0 < (R:ℝ) := by exact_mod_cast pr
  have eq := Equiv.sum_comp (Equiv.addRight b) (fun a => if d a = j then (1/(R:ℝ)) else 0)
  refine le_trans eq.le ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact (div_le_iff₀' p).mpr bound

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Set Filter Function Metric OMA.S_wp_hodge_conjecture
open scoped Topology BigOperators ContDiff


lemma rotation_bill {N : ℕ} {A : Type} [Fintype A]
    {B δ : ℝ} (pb : 0 ≤ B)
    (r : Fin N → A → ℝ) (dest : Fin N → A → Fin N)
    (L : Fin N → ℝ) (nl : ∀ j, 0 ≤ L j) (sl : B * (∑ j, L j) ≤ δ)
    (bound : ∀ i j, (∑ a, if dest i a = j then r i a else 0) ≤ L j)
    (g : Fin N → Fin N → ℝ) (ng : ∀ i j, 0 ≤ g i j) (sg : ∀ j, (∑ i, g i j) ≤ 1) :
    B * (∑ i, ∑ a, r i a * g i (dest i a)) ≤ δ := by
  have group (i : Fin N) :
      (∑ a, r i a * g i (dest i a)) =
      ∑ j, (∑ a, if dest i a = j then r i a else 0) * g i j := by
    simp only [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    simp [ite_mul]
  simp only [group]
  rw [Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) pb).trans sl
  calc
    _ ≤ ∑ i, L j * g i j := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (bound i j) (ng i j)
    _ ≤ L j := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (nl j) (sg j)

variable {n : ℕ}

lemma unit_lift {x : Fin (n+1) → ℂ} (hx : (∑ j, x j * star (x j)) = 1) : ‖x‖ ≤ 1 := by
  have sum : (∑ j, ‖x j‖^2) = 1 := by
    simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,Complex.one_re] using congrArg Complex.re hx
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
  intro i
  have h := (Finset.single_le_sum (f:=fun j => ‖x j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq sum
  nlinarith

lemma cap_lift {x y : Fin (n+1) → ℂ} (hy : (∑ j, y j * star (y j)) = 1)
    {t : ℝ} (lt : t < 1/2) (cap : 1-t ≤ ‖∑ j, star (x j) * y j‖) :
    ‖(∑ j, star (x j) * y j)⁻¹ • y‖ ≤ 3 := by
  let b := ∑ j, star (x j) * y j
  have pb : 0 < ‖b‖ := by change 1-t ≤ ‖b‖ at cap; linarith
  rw [norm_smul,norm_inv]
  apply (mul_le_of_le_one_right (inv_nonneg.mpr pb.le) (unit_lift hy)).trans
  rw [inv_le_iff_one_le_mul₀ pb]
  change 1-t ≤ ‖b‖ at cap
  linarith

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set Metric
open scoped BigOperators Real ContDiff


lemma affine_square {n : ℕ} {x y : Fin (n+1) → ℂ}
    (hx : (∑ j, x j * star (x j)) = 1) (hy : (∑ j, y j * star (y j)) = 1)
    {b : ℂ} (hb : (∑ j, star (x j) * y j) = b) :
    (∑ j, ‖(y - b • x) j‖^2) = 1-‖b‖^2 := by
  have conj : (∑ j, x j * star (y j)) = star b := by
    rw [← hb,star_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul,star_star,mul_comm]
  have sq :
      (∑ j, (y - b • x) j * star ((y - b • x) j)) = 1 - b * star b := by
    calc
      _ = ∑ j, ((y j * star (y j) - b * (x j * star (y j))) -
          star b * (star (x j) * y j) + b * star b * (x j * star (x j))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.sub_apply, Pi.smul_apply,smul_eq_mul,star_sub,star_mul]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hx,hy,hb,conj]
        ring
  simpa only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.sub_re,Complex.one_re] using congrArg Complex.re sq

lemma cap_from_chart {n : ℕ} {x y : Fin (n+1) → ℂ}
    (hx : (∑ j, x j * star (x j)) = 1) (hy : (∑ j, y j * star (y j)) = 1)
    {b : ℂ} (hb : (∑ j, star (x j) * y j) = b) (nb : b ≠ 0)
    {d t : ℝ} (pt : 0 < t) (le : ((n:ℝ)+1)*d^2 ≤ t)
    (near : ‖b⁻¹ • y - x‖ ≤ d) : 1-t ≤ ‖b‖ := by
  by_contra! lo
  have lb : ‖b‖ ≤ 1 := by linarith
  have delta : ‖y - b • x‖ ≤ d := by
    have eq : y - b • x = b • (b⁻¹ • y - x) := by rw [smul_sub,smul_inv_smul₀ nb]
    rw [eq,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) lb).trans near
  have cost : (∑ j, ‖(y - b • x) j‖^2) ≤ t := by
    calc
      _ ≤ ∑ _ : Fin (n+1), d^2 := by
        exact Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i).trans delta) _
      _ ≤ _ := by simpa [nsmul_eq_mul] using le
  rw [affine_square hx hy hb] at cost
  nlinarith [norm_nonneg b]

lemma weighted_power {q : ℝ} (pq : 0 ≤ q) (sq : q ≤ 1/2) (m : ℕ) :
    ((m:ℝ)+1)*q^(m+1) ≤ 1 := by
  induction m with
  | zero => norm_num; linarith
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ q (m+1)]
    calc
      _ = (((m:ℝ)+1+1)*q)*q^(m+1) := by ring
      _ ≤ ((m:ℝ)+1)*q^(m+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [show 0 ≤ (m:ℝ) by positivity]
      _ ≤ 1 := ih

lemma shrink_series {M k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : Fin M → ℕ) (a : ∀ l, Fin (m l+1) → Fin k)
    (v : Fin M → E) {C q : ℝ} (hv : (∑ l, ‖v l‖) ≤ C)
    (pq : 0 < q) (sq : q ≤ 1/2) :
    let w := fun l => ((q:ℂ)^(m l+1)) • v l
    (∑ l, ‖w l‖) ≤ q*C ∧ (∑ l, ((m l:ℝ)+1)*‖w l‖) ≤ C ∧
    ∀ u : Fin k → ℂ, ‖u‖ ≤ 1 →
      (∑ l, (∏ j, ((q:ℂ) • u) (a l j)) • v l) = ∑ l, (∏ j, u (a l j)) • w l ∧
      ‖∑ l, (∏ j, u (a l j)) • w l‖ ≤ q*C := by
  intro w
  have norm (l) : ‖w l‖ = q^(m l+1)*‖v l‖ := by
    unfold w
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg pq.le]
  have sum : (∑ l, ‖w l‖) ≤ q*C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hv pq.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm,pow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left pq.le (pow_le_one₀ pq.le (by linarith))) (norm_nonneg _)
  refine ⟨sum,?_,?_⟩
  · apply le_trans _ hv
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm,← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (weighted_power pq.le sq _)
  intro u hu
  constructor
  · apply Finset.sum_congr rfl
    intro l _
    simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    unfold w
    rw [smul_smul,mul_comm]
  · apply (norm_sum_le _ _).trans
    apply le_trans _ sum
    refine Finset.sum_le_sum fun l _ => ?_
    rw [norm_smul,norm_prod]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => (norm_le_pi_norm u _).trans hu)

lemma lower_scale (n : ℕ) {C t : ℝ} (pc : 1 ≤ C) (pt : 0 < t) (lt : t < 1/2) :
    let D := 4*((n:ℝ)+1)*C
    let q := Real.sqrt t / D
    0 < q ∧ q ≤ 1/2 ∧ q*C ≤ 1/2 ∧ ((n:ℝ)+1)*(2*(q*C))^2 ≤ t := by
  intro D q
  have pc' : 0 < C := by linarith
  have pn : 1 ≤ (n:ℝ)+1 := by simp
  have s := Real.sq_sqrt pt.le
  have sq : Real.sqrt t ≤ 1 := by nlinarith
  have pD : 0 < D := by unfold D; positivity
  have pq : 0 < q := by unfold q; positivity
  have small : q*C ≤ 1/2 := by
    unfold q
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ pD).mpr
    unfold D
    nlinarith [mul_le_mul_of_nonneg_right sq pc'.le,
      mul_le_mul_of_nonneg_right pn pc'.le]
  refine ⟨pq,(le_mul_of_one_le_right pq.le pc).trans small,small,?_⟩
  have exact_sq : t = (q*D)^2 := by unfold q; rw [div_mul_cancel₀ _ pD.ne',s]
  calc
    _ ≤ (q*D)^2 := by
      unfold D
      have aux : (n:ℝ)+1 ≤ (2*((n:ℝ)+1))^2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right aux (sq_nonneg (2*(q*C)))).trans_eq ?_
      ring
    _ = t := exact_sq.symm

lemma scale_price {B N k : ℕ} {t D δ C : ℝ}
    (pD : 0 < D) (pt : 0 < t) (pc : 0 < C) (pB : 0 < (B:ℝ))
    (lt : t < δ / (C * D^(2*k)))
    (cost : (N:ℝ)*(Real.sqrt t / D / (B:ℝ))^(2*k) ≤ C) :
    t^(k+1)*N ≤ δ*(B:ℝ)^(2*k) := by
  rw [div_pow,div_pow,pow_mul,Real.sq_sqrt pt.le] at cost
  rw [← mul_div_assoc,← mul_div_assoc] at cost
  have first : (N:ℝ)*t^k ≤ C * (B:ℝ)^(2*k) * D^(2*k) := by
    exact (div_le_iff₀ (by positivity : 0 < D^(2*k))).mp
      ((div_le_iff₀ (by positivity : 0 < (B:ℝ)^(2*k))).mp cost)
  have second := (lt_div_iff₀ (by positivity : 0 < C*D^(2*k))).mp lt
  calc
    _ = (N:ℝ)*t^k*t := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right first pt.le).trans (by
      convert mul_le_mul_of_nonneg_right second.le
        (by positivity : 0 ≤ (B:ℝ)^(2*k)) using 1
      ring)

lemma scaled (geometry : H1) :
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
  let D := Fin k → ℂ
  ∃ (N M B : ℕ) (z : Fin N → E) (m : Fin M → ℕ)
    (a : ∀ l, Fin (m l+1) → Fin k) (v : Fin N → Fin M → E)
    (f : Fin N → D → Fin N),
    1 < B ∧ t^(k+1)*N ≤ δ*(B:ℝ)^(2*k) ∧
    (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ i, (∑ l, ‖v i l‖) ≤ 1/2 ∧
      (∑ l, ((m l:ℝ)+1)*‖v i l‖) ≤ ε*B/2) ∧
    (∀ i u, ‖u‖ ≤ 1 →
      let y := z (f i u)
      let b := ∑ j, star (z i j) * y j
      1-t ≤ ‖b‖ ∧ ‖b⁻¹ • y - (z i + ∑ l, (∏ j, u (a l j)) • v i l)‖ ≤ ε) ∧
    ∀ i u w, ‖u‖ ≤ 1 → ‖w‖ ≤ 1 → f i u = f i w → ‖u-w‖ ≤ 1/(B:ℝ) := by
  intro n k X hx hk c hc hs hc' hp δ pd
  obtain ⟨C,pc,cert⟩ := geometry n k X hx hk c hc hs hc' hp
  have pc' : 0 < C := by linarith
  let D := 4*((n:ℝ)+1)*C
  have pD : 0 < D := by unfold D; positivity
  refine ⟨δ/(C * D^(2*k)),by positivity,?_⟩
  intro t pt lt half F ok E
  let q := Real.sqrt t / D
  obtain ⟨pq,sq,small,cap⟩ := lower_scale n pc pt half
  change 0 < q at pq
  change q ≤ 1/2 at sq
  change q*C ≤ 1/2 at small
  change ((n:ℝ)+1)*(2*(q*C))^2 ≤ t at cap
  obtain ⟨η,pe,charts⟩ := cert F ok
  refine ⟨η,pe,?_⟩
  intro ε pos A
  obtain ⟨B,large⟩ := exists_nat_gt (max (max (2*C/ε) 1) (q/η))
  have hB : max (2*C/ε) 1 < (B:ℝ) := (le_max_left _ _).trans_lt large
  have mesh : q / (B:ℝ) < η := by
    have p : 0 < (B:ℝ) := lt_trans zero_lt_one ((le_max_right _ _).trans_lt hB)
    apply (div_lt_iff₀ p).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ pe).mp ((le_max_right _ _).trans_lt large)
  have pB : 1 < (B:ℝ) := (le_max_right _ _).trans_lt hB
  have pb : 0 < (B:ℝ) := by linarith
  have length : C ≤ ε*(B:ℝ)/2 := by
    have h := (div_lt_iff₀ pos).mp ((le_max_left _ _).trans_lt hB)
    linarith
  let r := q/(B:ℝ)
  have pr : 0 < r := by unfold r; positivity
  have rq : r ≤ q := div_le_self pq.le pB.le
  have re : r ≤ ε := by
    apply (div_le_iff₀ pb).mpr
    linarith
  obtain ⟨N,M,z,m,a,v,f,bill,sz,hits,budget,matchAt,fibers⟩ :=
    charts r pr mesh
  let w := fun i l => ((q:ℂ)^(m l+1)) • v i l
  let g := fun i (u : A) => f i ((q:ℂ) • u)
  have num : 1 < B := by exact_mod_cast pB
  have sh (i) := shrink_series m a (v i) (budget i) pq sq
  have unit (u : A) (hu : ‖u‖ ≤ 1) : ‖(q:ℂ) • u‖ ≤ 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg pq.le]
    exact (mul_le_of_le_one_right pq.le hu).trans (by linarith)
  refine ⟨N,M,B,z,m,a,w,g,num,scale_price pD pt pc' pb lt bill,sz,hits,
    fun i => ⟨(sh i).1.trans small,(sh i).2.1.trans length⟩,?_,?_⟩
  · intro i u hu y b
    have h := matchAt i _ (unit u hu)
    change b ≠ 0 ∧ ‖b⁻¹ • y - (z i + ∑ l, (∏ j, ((q:ℂ) • u) (a l j)) • v i l)‖ ≤ r at h
    obtain ⟨eq,le⟩ := (sh i).2.2 u hu
    rw [eq] at h
    refine ⟨cap_from_chart (sz i).1 (sz (g i u)).1 rfl h.1 pt cap ?_, h.2.trans re⟩
    have sub : ‖b⁻¹ • y - z i‖ ≤ r + q*C := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (z i + ∑ l, (∏ j, u (a l j)) • w i l) _).trans ?_
      rw [add_sub_cancel_left]
      exact add_le_add h.2 le
    exact sub.trans (by linarith [le_mul_of_one_le_right pq.le pc])
  · intro i u v hu hv e
    have close := fibers i _ _ (unit u hu) (unit v hv) e
    rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_of_nonneg pq.le] at close
    apply le_of_mul_le_mul_left _ pq
    rw [← mul_div_assoc,mul_one]
    exact close

lemma polygon (geometry : H1) (sampling : H3) :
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
  ∃ (N M R : ℕ) (z : Fin N → E) (v : Fin N → Fin M → E)
    (d : Fin N → Fin R → Fin N) (L : Fin N → ℝ),
    0 < R ∧ (∀ i, (∑ j, z i j * star (z i j)) = 1 ∧ projPt (z i) ∈ X) ∧
    (∀ β ∈ F, ∃ i, η ≤ ‖β (projPt (z i))‖) ∧
    (∀ j, 0 ≤ L j) ∧ t^(k+1) * (∑ j, L j) ≤ δ ∧
    (∀ i j, ((Finset.univ.filter fun a => d i a = j).card : ℝ) ≤ R * L j) ∧
    (∀ i, (∑ l, ‖v i l‖) ≤ 1/2 ∧
      (∑ l, ((l.val:ℝ)+1) * ‖v i l‖) ≤ ε*R) ∧
    ∀ i a,
      let u := Complex.exp (2 * Real.pi * Complex.I * (a.val:ℂ) / (R:ℂ))
      let y := z (d i a)
      let b := ∑ l, star (z i l) * y l
      1-t ≤ ‖b‖ ∧ ‖b⁻¹ • y - (z i + ∑ l, u^(l.val+1) • v i l)‖ ≤ ε := by
  intro n k X hx hk c hc hs hc' hp δ pd
  obtain ⟨C,pc,sample⟩ := sampling k
  obtain ⟨a,pa,fin⟩ := scaled geometry n k X hx hk c hc hs hc' hp (δ/C) (by positivity)
  refine ⟨a,pa,?_⟩
  intro t pt lt half F ok E
  obtain ⟨η,pe,charts⟩ := fin t pt lt half F ok
  refine ⟨η,pe,?_⟩
  intro ε pos
  obtain ⟨N,M,B,z,m,A,v,f,p,bill,sz,hits,budget,matchAt,fibers⟩ := charts ε pos
  let b := fun i j => ∑ l, star (z i l) * z j l
  let y := fun i j => (b i j)⁻¹ • z j
  let g := fun i j => 1-t ≤ ‖b i j‖
  obtain ⟨s,h,d,freq,size,hit⟩ :=
    sample n N M B p ε pos z y g m A v f budget matchAt fibers
  let L := fun _ : Fin N => C / (B:ℝ)^(2*k)
  refine ⟨N,s,B^(k*4),z,h,d,L,by positivity,sz,hits,
    fun j => by unfold L; positivity,?_,?_,size,hit⟩
  · simp only [L,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_assoc,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < (B:ℝ)^(2*k))).mpr
    rw [div_mul_eq_mul_div] at bill
    exact (le_div_iff₀ pc).mp bill
  · intro i j
    refine (freq i j).trans_eq ?_
    unfold L
    push_cast
    rw [show k*4 = 2*k+2*k by omega,pow_add]
    field_simp

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro atlas transport sampling n k X sx hk c hc sc zc diag δ pd
  obtain ⟨a,pa,geo⟩ := polygon atlas sampling n k X sx hk c hc sc zc diag (δ/2) (by positivity)
  refine ⟨a,pa,?_⟩
  intro t pt sm lt F hF
  obtain ⟨η,ph,small⟩ := geo t pt sm lt F hF
  refine ⟨η,ph,?_⟩
  intro ε pe
  let e := ε/51
  obtain ⟨N,M,R,z,v,d,L,pr,sz,hit,nl,sl,load,bound,matchAt⟩ := small e (by unfold e; positivity)
  let : NeZero R := ⟨pr.ne'⟩
  have p : 0 < (R:ℝ) := by exact_mod_cast pr
  refine ⟨N,z,sz,hit,?_⟩
  intro g ng sg
  let s := fun i j => ∑ l, star (z i l) * z j l
  let y := fun i j => (s i j)⁻¹ • z j
  let ok := fun i j => 1-t ≤ ‖s i j‖
  have unit (i) : s i i = 1 := by simpa only [s,mul_comm] using (sz i).1
  have self (i) : ok i i := by unfold ok; rw [unit,norm_one]; linarith
  have fixed (i) : y i i = z i := by simp [y,unit]
  let r := fun a : Fin R => Complex.exp (2 * Real.pi * Complex.I * (a.val:ℂ) / (R:ℂ))
  have nr : ∀ a, ‖r a‖ = 1 := (rotation_grid pr (c:=1) norm_one).1
  let Q := fun (i : Fin N) (u : ℂ) => z i + ∑ l, u^(l.val+1) • v i l
  let P := fun (u : ℂ) (j : Fin N × Fin R × Fin (n+1)) =>
    Q j.1 (r j.2.1 * u) j.2.2
  have hol : Differentiable ℂ P := by
    apply differentiable_pi.mpr
    intro j
    have dg : Differentiable ℂ (fun u : ℂ => Q j.1 (r j.2.1 * u)) := by
      unfold Q
      fun_prop
    exact (differentiable_apply j.2.2).comp dg
  have center (i a l) : P 0 (i,a,l) = z i l := by simp [P,Q]
  have size (u : ℂ) (hu : ‖u‖ ≤ 1) (j) : ‖P u j‖ ≤ 3/2 := by
    have le : ‖r j.2.1 * u‖ ≤ 1 := by rwa [norm_mul,nr,one_mul]
    apply (norm_le_pi_norm (Q j.1 _) _).trans
    exact (norm_add_le _ _).trans ((add_le_add (unit_lift (sz j.1).1)
      (small_series (v j.1) (bound j.1).1 le)).trans (by norm_num))
  let w := fun (_ : Fin N) (_ : Fin R) => 1/(R:ℝ)
  have nw (i a) : 0 ≤ w i a := by unfold w; positivity
  have sw (i) : (∑ a, w i a) = 1 := by
    simp only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  apply transport n N R ε (t^(k+1)) δ pe (by positivity) pd z y ok self fixed g ng sg w nw sw
    P hol.differentiableOn center size
  intro u hu
  obtain ⟨_,add,b,hb⟩ := rotation_grid pr hu
  let dest := fun i (a : Fin R) => d i (a+b)
  have cap (i j) : (∑ a, if dest i a = j then w i a else 0) ≤ L j :=
    cyclic_load pr b (d i) j (load i j)
  refine ⟨dest,rotation_bill (by positivity) w dest L nl sl cap g ng sg,?_⟩
  intro i a
  have h : ok i (dest i a) ∧ ‖y i (dest i a) - Q i (r (a+b))‖ ≤ e := matchAt i (a+b)
  refine ⟨h.1,cap_lift (sz _).1 lt h.1,?_⟩
  have near : ‖r (a+b) - r a * u‖ ≤ 16/(R:ℝ) := by
    have rc : r (a+b) = r a * r b := add a b
    rwa [rc,← mul_sub,norm_mul,nr,one_mul]
  have norm : ‖r a * u‖ = 1 := by rw [norm_mul,nr,hu,mul_one]
  have error : ‖Q i (r (a+b)) - Q i (r a * u)‖ ≤ 16*e := by
    unfold Q
    rw [add_sub_add_left_eq_sub]
    exact series_grid (v i) p (bound i).2 (nr _) norm near
  change ‖y i (dest i a) - Q i (r a * u)‖ ≤ ε/3
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Q i (r (a+b))) _).trans
    ((add_le_add h.2 error).trans (by unfold e; linarith))

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
