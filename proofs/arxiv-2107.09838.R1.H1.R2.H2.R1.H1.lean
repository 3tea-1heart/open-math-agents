import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1

-- Credit: @Cube-Oakley

/-!
# Two principal exclusions in the third correlation inequality

We prove the two-filter case of the inequality in Lieb and Sahi,
arXiv:2107.09838, (2.1), on the uniform Boolean cube. The event in the
first slot is the complement of the union of the two filters.

* `lift_gate` separates out the common coordinates of the two masks.
* If one remaining mask is a singleton, restrict to its bottom slice
  and apply the single-filter estimate.
* Otherwise split into blocks X and Y for the masks and Z for the other
  bits. Extend the two remaining indicators maximally from the event
  X ≠ top and Y ≠ top. When an extended indicator drops at the top of
  one block, it must also drop at some lower point of that block.
  Consequently its sum off the top minus its value at the top is
  antitone in the remaining variables.
* `Cert.certificate` writes four times the unnormalized difference
  as a sum of nonnegative multiples of thirteen inequalities and their
  images under exchange of the blocks and indicators. The terms come
  from Harris correlation and the product of two ordered differences.
-/

namespace PairExclusion
open Finset

section

-- Uniform averaging and single-row inequalities from the parent reduction.
-- Credit: @czm111111
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42074e5eb28a1ba66d9b6b623b8674d1bc6c0683/reductions/arxiv-2107.09838.R1.H1.R2.H2.R1.lean#L20-L151 (via LTS Wiki)
variable {d : ℕ} {E : ((Fin d → Bool) → ℝ) → ℝ}

private theorem avg_sub (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ) :
    E (fun x => f x - g x) = E f - E g := by
  rw [ev,ev,ev,sum_sub_distrib,sub_div]

private theorem avg_add (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ) :
    E (fun x => f x + g x) = E f + E g := by
  rw [ev,ev,ev,sum_add_distrib,add_div]

private theorem avg_mul (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (c : ℝ) (f : (Fin d → Bool) → ℝ) :
    E (fun x => c * f x) = c * E f := by
  rw [ev,ev,← mul_sum]
  ring

private theorem avg_times (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f : (Fin d → Bool) → ℝ) (c : ℝ) :
    E (fun x => f x * c) = E f * c := by
  rw [ev,ev,← sum_mul]
  ring

private theorem avg_const (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (c : ℝ) : E (fun _ => c) = c := by
  rw [ev]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  field_simp

private theorem avg_le (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) {f g : (Fin d → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    E f ≤ E g := by
  rw [ev,ev]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_nn (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) {f : (Fin d → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E f := by
  rw [ev]
  exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

private theorem avg_flip (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f : (Fin d → Bool) → (Fin d → Bool) → ℝ) :
    E (fun x => E (f x)) = E (fun y => E (fun x => f x y)) := by
  simp_rw [ev,← sum_div]
  rw [sum_comm]

/-- Harris for nonnegative antitone functions. As in the parent file,
use the four functions theorem, here with real functions in place of sets. -/
private theorem harris (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (f g : (Fin d → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    E f * E g ≤ E (fun x => f x * g x) := by
  have h := four_functions_theorem_univ f g (fun x => f x * g x) (fun _ => (1:ℝ))
    hn hm (fun x => mul_nonneg (hn x) (hm x)) (fun _ => zero_le_one)
    (fun x y => by
      rw [mul_one]
      exact mul_le_mul (hf inf_le_left) (hg inf_le_right) (hm _) (hn _))
  simp at h
  rw [ev,ev,ev,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_assoc ..)

variable {u : (Fin d → Bool)} {M : (Fin d → Bool) → (Fin d → Bool) → (Fin d → Bool)}

private theorem mix_left (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (y) : Monotone (fun x => M x y) := by
  intro a b h i
  simp only [row]
  split
  · exact h i
  · exact le_rfl

private theorem mix_right (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (x) : Monotone (M x) := by
  intro a b h i
  simp only [row]
  split
  · exact le_rfl
  · exact h i

private theorem mix_avg (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (f : (Fin d → Bool) → ℝ) :
    E (fun x => E (fun y => f (M x y))) = E f := by
  let T := fun (a : (Fin d → Bool) × (Fin d → Bool)) => (M a.1 a.2,M a.2 a.1)
  have inv : Function.Involutive T := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp only [T,row] <;> cases u i <;> rfl
  have h := Equiv.sum_comp (inv.toPerm T) (fun a => f a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hh : E (fun x => E (fun y => f (M x y))) = E (fun x => E (fun _ => f x)) := by
    simp_rw [ev,← sum_div]
    exact congrArg (fun z => z / (2:ℝ)^d / (2:ℝ)^d) h
  simpa only [avg_const ev] using hh

/-- Both the diagonal and independent averages of K are bounded by
the covariance on the full cube. -/
private theorem kernel_bounds (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i)
    (f g : (Fin d → Bool) → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    let k := fun x y => E (fun z => f (M x z) * g (M y z)) -
      E (fun z => f (M x z)) * E (fun z => g (M y z))
    let G := E (fun x => f x * g x) - E f * E g
    (∀ x y, 0 ≤ k x y) ∧ E (fun x => k x x) ≤ G ∧ E (fun x => E (k x)) ≤ G := by
  intro k G
  have nonneg (x y) : 0 ≤ k x y :=
    sub_nonneg.mpr (harris ev _ _ (fun _ => hn _) (fun _ => hm _)
      (hf.comp_monotone (mix_right row x)) (hg.comp_monotone (mix_right row y)))
  let B := fun x => E (fun z => f (M x z))
  let C := fun x => E (fun z => g (M x z))
  have b0 : E B = E f := mix_avg ev row f
  have c0 : E C = E g := mix_avg ev row g
  have fg := mix_avg ev row (fun x => f x * g x)
  refine ⟨nonneg,?_,?_⟩
  · have low : E B * E C ≤ E (fun x => B x * C x) := by
      refine harris ev B C (fun _ => avg_nn ev (fun _ => hn _))
        (fun _ => avg_nn ev (fun _ => hm _)) (fun _ _ h => ?_) (fun _ _ h => ?_)
      · exact avg_le ev fun z => hf (mix_left row z h)
      · exact avg_le ev fun z => hg (mix_left row z h)
    rw [b0,c0] at low
    unfold k G
    rw [avg_sub ev,fg]
    exact sub_le_sub_left low _
  · have e (x) : E (k x) =
        E (fun z => f (M x z) * E (fun y => g (M y z))) - B x * E C := by
      unfold k
      rw [avg_sub ev,avg_mul ev,avg_flip ev (fun y z => f (M x z) * g (M y z))]
      simp_rw [avg_mul ev]
      rfl
    have h (z) :
        E (fun x => f (M x z)) * E (fun y => g (M y z)) ≤
          E (fun x => f (M x z) * g (M x z)) :=
      harris ev _ _ (fun _ => hn _) (fun _ => hm _)
        (hf.comp_monotone (mix_left row z)) (hg.comp_monotone (mix_left row z))
    simp_rw [e]
    rw [avg_sub ev,avg_times ev,b0,c0]
    unfold G
    refine sub_le_sub ?_ le_rfl
    rw [avg_flip ev (fun x z => f (M x z) * E (fun y => g (M y z))),
      ← fg,avg_flip ev (fun x z => f (M x z) * g (M x z))]
    simp_rw [avg_times ev]
    exact avg_le ev h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42074e5eb28a1ba66d9b6b623b8674d1bc6c0683/reductions/arxiv-2107.09838.R1.H1.R2.H2.R1.lean#L180-L214 (via LTS Wiki)
private theorem row_bound (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d) (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i) (I : (Fin d → Bool) → ℝ)
    (flag : ∀ x, I x = 0 ∨ I x = 1)
    (fixed : ∀ x z, I (M x z) = I x)
    (top : ∀ x y z, I x = 1 → M y z ≤ M x z)
    (f g : (Fin d → Bool) → ℝ) (hn : ∀ x, 0 ≤ f x) (hg : Antitone g) :
    let k := fun x y => E (fun z => f (M x z) * g (M y z)) -
      E (fun z => f (M x z)) * E (fun z => g (M y z))
    E (fun x => I x * (f x * g x)) - E (fun x => I x * f x) * E g ≤
      E (fun x => I x * E (k x)) := by
  intro k
  have cmp (x) :
      I x * E (fun z => f (M x z) * g (M x z)) -
        I x * E (fun z => f (M x z)) * E g ≤ I x * E (k x) := by
    rcases flag x with hy | hy
    · simp [hy]
    rw [hy, one_mul, one_mul, one_mul]
    unfold k
    rw [avg_sub ev,avg_mul ev,mix_avg ev row g]
    refine sub_le_sub ?_ le_rfl
    have low (y) : E (fun z => f (M x z) * g (M x z)) ≤
        E (fun z => f (M x z) * g (M y z)) :=
      avg_le ev fun z => mul_le_mul_of_nonneg_left (hg (top x y z hy)) (hn _)
    have all := avg_le ev (f := fun _ => E (fun z => f (M x z) * g (M x z)))
      (g := fun y => E (fun z => f (M x z) * g (M y z))) low
    rwa [avg_const ev] at all
  have weight (v : (Fin d → Bool) → ℝ) :
      E (fun x => I x * E (fun z => v (M x z))) = E (fun x => I x * v x) := by
    have h := mix_avg ev row (fun x => I x * v x)
    simp_rw [fixed,avg_mul ev] at h
    exact h
  have h := avg_le ev
    (f := fun x => I x * E (fun z => f (M x z) * g (M x z)) -
        I x * E (fun z => f (M x z)) * E g)
    (g := fun x => I x * E (k x)) cmp
  rwa [avg_sub ev,avg_times ev,weight f,weight (fun z => f z * g z)] at h

/-- A covariance estimate on the top slice pays for the intersection
of the marked rows and columns. Outside this intersection, at most one
of the two terms uses the nonnegative covariance K. -/
private theorem cut_bound (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (I : (Fin d → Bool) → ℝ)
    (K X Y : (Fin d → Bool) → (Fin d → Bool) → ℝ)
    (G a : ℝ) (ha : 0 ≤ a)
    (Gd : E (fun x => K x x) ≤ G) (Gi : E (fun x => E (K x)) ≤ G)
    (kn : ∀ x y, 0 ≤ K x y) (flag : ∀ x, I x = 0 ∨ I x = 1)
    (hx : ∀ x y, X x y ≤ K x y) (hy : ∀ x y, Y x y ≤ K x y)
    (corner : ∀ x y, I x = 1 → I y = 1 → X x y + Y x y ≤ K x y + a * K x x) :
    E (fun x => I x * E (X x)) +
      E (fun y => I y * E (fun x => Y x y)) ≤ (1 + E I * a) * G := by
  have cut (x y) : I x * X x y + I y * Y x y ≤ K x y + I y * (a * K x x) := by
    rcases flag x with e|e <;> rcases flag y with f|f <;> simp only [e, f, zero_mul,
      one_mul, add_zero, zero_add]
    · exact kn x y
    · exact (hy x y).trans (le_add_of_nonneg_right (mul_nonneg ha (kn x x)))
    · exact hx x y
    · exact corner x y e f
  have cmp (x) : I x * E (X x) + E (fun y => I y * Y x y) ≤
      E (K x) + E I * (a * K x x) := by
    have h := avg_le ev (f := fun y => I x * X x y + I y * Y x y)
      (g := fun y => K x y + I y * (a * K x x)) (cut x)
    rwa [avg_add ev, avg_mul ev, avg_add ev, avg_times ev] at h
  have h := avg_le ev (f := fun x => I x * E (X x) + E (fun y => I y * Y x y))
    (g := fun x => E (K x) + E I * (a * K x x)) cmp
  rw [avg_add ev, avg_add ev, avg_mul ev, avg_mul ev,
    avg_flip ev (fun x y => I y * Y x y)] at h
  simp_rw [avg_mul ev] at h
  have pos : 0 ≤ E I := avg_nn ev fun x => by rcases flag x with e|e <;> norm_num [e]
  rw [add_mul, one_mul, mul_assoc]
  exact h.trans (add_le_add Gi (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left Gd ha) pos))

/-- Removing the part on which a monotone flag vanishes can only
reduce the covariance with an antitone function. -/
private theorem gate_le (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (J f g : (Fin d → Bool) → ℝ)
    (hj : Monotone J) (j1 : ∀ x, J x ≤ 1)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    E (fun z => J z * f z * g z) - E (fun z => J z * f z) * E g ≤
    E (fun z => f z * g z) - E f * E g := by
  have h := harris ev (fun z => (1 - J z) * f z) g
    (fun z => mul_nonneg (sub_nonneg.mpr (j1 z)) (hn z)) hm
    (fun x y le => mul_le_mul (sub_le_sub_left (hj le) 1) (hf le) (hn _) (sub_nonneg.mpr (j1 _))) hg
  simp_rw [sub_mul, one_mul, avg_sub ev] at h
  linarith only [h]

/-- If a forbidden event is the product of a principal upper set on
one group of bits and an increasing event on the others, it suffices to
bound the latter event with those first bits fixed at the top. -/
private theorem lift_gate (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i)
    (I J f g : (Fin d → Bool) → ℝ)
    (flag : ∀ x, I x = 0 ∨ I x = 1)
    (fixed : ∀ x z, I (M x z) = I x)
    (top : ∀ x y z, I x = 1 → M y z ≤ M x z)
    (outside : ∀ x z, J (M x z) = J z)
    (hj : Monotone J) (j0 : ∀ x, 0 ≤ J x) (j1 : ∀ x, J x ≤ 1)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g)
    (bound : ∀ x, I x = 1 →
      let b := fun z => f (M x z)
      let c := fun z => g (M x z)
      2 * E (fun z => J z * (b z * c z)) -
        (E (fun z => J z * b z) * E c + E (fun z => J z * c z) * E b) ≤
        (1 + E J) * (E (fun z => b z * c z) - E b * E c)) :
    2 * E (fun z => (I z * J z) * (f z * g z)) -
      (E (fun z => (I z * J z) * f z) * E g + E (fun z => (I z * J z) * g z) * E f) ≤
      (1 + E (fun z => I z * J z)) * (E (fun z => f z * g z) - E f * E g) := by
  let K := fun x y => E (fun z => f (M x z) * g (M y z)) -
    E (fun z => f (M x z)) * E (fun z => g (M y z))
  let X := fun x y => E (fun z => J z * f (M x z) * g (M y z)) -
    E (fun z => J z * f (M x z)) * E (fun z => g (M y z))
  let Y := fun x y => E (fun z => J z * g (M y z) * f (M x z)) -
    E (fun z => J z * g (M y z)) * E (fun z => f (M x z))
  have hx (x y) : X x y ≤ K x y := gate_le ev J (f ∘ M x) (g ∘ M y) hj j1
    (fun _ => hn _) (fun _ => hm _) (hf.comp_monotone (mix_right row x))
    (hg.comp_monotone (mix_right row y))
  have hy (x y) : Y x y ≤ K x y := by
    have h := gate_le ev J (g ∘ M y) (f ∘ M x) hj j1 (fun _ => hm _) (fun _ => hn _)
      (hg.comp_monotone (mix_right row y)) (hf.comp_monotone (mix_right row x))
    dsimp only [Function.comp_apply] at h
    rw [show (fun z => g (M y z) * f (M x z)) = (fun z => f (M x z) * g (M y z))
      from funext fun _ => mul_comm .., mul_comm (E (g ∘ M y))] at h
    exact h
  have corner (x y) (ix : I x = 1) (iy : I y = 1) :
      X x y + Y x y ≤ K x y + E J * K x x := by
    have eq : M y = M x := funext fun z => le_antisymm (top x y z ix) (top y x z iy)
    have h := bound x ix
    dsimp only [X, Y, K] at *
    rw [eq]
    simp_rw [mul_assoc (J _), mul_comm (g (M x _)) (f (M x _))]
    linarith only [h]
  obtain ⟨nn, diag, indep⟩ := kernel_bounds ev row f g hn hm hf hg
  have cut := cut_bound ev I K X Y _ (E J) (avg_nn ev j0) diag indep nn flag hx hy corner
  have left := row_bound ev row I flag fixed top (fun z => J z * f z) g
    (fun z => mul_nonneg (j0 z) (hn z)) hg
  have right := row_bound ev row I flag fixed top (fun z => J z * g z) f
    (fun z => mul_nonneg (j0 z) (hm z)) hf
  have mass := mix_avg ev row (fun z => I z * J z)
  simp_rw [fixed, outside, avg_mul ev, avg_times ev] at mass
  dsimp only at left right
  simp_rw [outside] at left right
  change _ ≤ E (fun x => I x * E (X x)) at left
  change _ ≤ E (fun y => I y * E (fun x => Y x y)) at right
  have aux := (add_le_add left right).trans cut
  simp_rw [mul_assoc (I _), mul_assoc (J _), mul_comm (g _) (f _), mass] at aux ⊢
  linarith only [aux]

/-- Replacing the background means and the joint moment by smaller
ones is harmless, by Harris for the two products with the first event. -/
private theorem lower_means (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (A b c f g : (Fin d → Bool) → ℝ)
    (an : ∀ x, 0 ≤ A x) (ha : Antitone A)
    (bn : ∀ x, 0 ≤ b x) (cn : ∀ x, 0 ≤ c x) (hb : Antitone b) (hc : Antitone c)
    (fn : ∀ x, 0 ≤ f x) (fl : ∀ x, f x ≤ b x) (gl : ∀ x, g x ≤ c x)
    (base : E A * (E (fun z => b z * c z) - E b * E c) ≤
      2 * E (fun z => A z * (b z * c z)) -
      (E (fun z => A z * b z) * E c + E (fun z => A z * c z) * E b)) :
    E A * (E (fun z => f z * g z) - E f * E g) ≤
      2 * E (fun z => A z * (b z * c z)) -
      (E (fun z => A z * b z) * E g + E (fun z => A z * c z) * E f) := by
  have m := avg_nn ev an
  have b0 := sub_nonneg.mpr (avg_le ev fl)
  have c0 := sub_nonneg.mpr (avg_le ev gl)
  have h0 := avg_le ev (f := fun z => f z * g z) (g := fun z => b z * c z)
    (fun z => (mul_le_mul_of_nonneg_left (gl z) (fn z)).trans
      (mul_le_mul_of_nonneg_right (fl z) (cn z)))
  linarith only [base, mul_le_mul_of_nonneg_left h0 m,
    mul_le_mul_of_nonneg_right (harris ev A b an bn ha hb) c0,
    mul_le_mul_of_nonneg_right (harris ev A c an cn ha hc) b0,
    mul_nonneg m (mul_nonneg b0 c0)]

private theorem lower_principal (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (v : Fin d → Bool) (P f g : (Fin d → Bool) → ℝ)
    (hp : ∀ x, (v ≤ x → P x = 0) ∧ (¬v ≤ x → P x = 1))
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    E P * (E (fun z => f z * g z) - E f * E g) ≤
      2 * E (fun z => P z * (f z * g z)) -
      (E (fun z => P z * f z) * E g + E (fun z => P z * g z) * E f) := by
  have h := OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1.principal_bound ev v
    (fun z => 1 - P z)
    (fun z => ⟨fun k => by rw [(hp z).1 k, sub_zero], fun k => by rw [(hp z).2 k, sub_self]⟩)
    f g hn hm hf hg
  simp_rw [sub_mul, one_mul, avg_sub ev, avg_const ev] at h
  linarith only [h]

private theorem bottom_mean (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i)
    (R : (Fin d → Bool) → ℝ)
    (flag : ∀ x, R x = 0 ∨ R x = 1)
    (fixed : ∀ x z, R (M x z) = R x)
    (bottom : ∀ x z, R x = 1 → M x z = M ⊥ z)
    (f : (Fin d → Bool) → ℝ) :
    E (fun z => R z * f z) = E R * E (fun z => f (M ⊥ z)) := by
  rw [← mix_avg ev row (fun z => R z * f z), ← avg_times ev]
  refine congrArg E (funext fun x => ?_)
  simp_rw [fixed, avg_mul ev]
  rcases flag x with h|h
  · simp [h]
  · simp_rw [fun z => bottom x z h]

/-- A principal exclusion, intersected with the event that some
independent bits are all zero. -/
private theorem bottom_principal (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (row : ∀ (x y : Fin d → Bool) i, M x y i = if u i then x i else y i)
    (R P f g : (Fin d → Bool) → ℝ) (v : Fin d → Bool)
    (flag : ∀ x, R x = 0 ∨ R x = 1) (fixed : ∀ x z, R (M x z) = R x)
    (bottom : ∀ x z, R x = 1 → M x z = M ⊥ z)
    (outside : ∀ z, P (M ⊥ z) = P z)
    (hp : ∀ x, (v ≤ x → P x = 0) ∧ (¬v ≤ x → P x = 1))
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    E (fun z => R z * P z) * (E (fun z => f z * g z) - E f * E g) ≤
      2 * E (fun z => (R z * P z) * (f z * g z)) -
      (E (fun z => (R z * P z) * f z) * E g + E (fun z => (R z * P z) * g z) * E f) := by
  have ar : 0 ≤ E R := avg_nn ev fun x => by rcases flag x with h|h <;> simp [h]
  have ap : ∀ x, 0 ≤ P x := fun x => by
    by_cases e : v ≤ x
    · simp [(hp x).1 e]
    · simp [(hp x).2 e]
  have am : Antitone P := by
    intro x y le
    by_cases e : v ≤ y
    · rw [(hp y).1 e]; exact ap _
    · rw [(hp y).2 e, (hp x).2 (fun h => e (h.trans le))]
  have bot (z) : M ⊥ z ≤ z := by
    intro i
    rw [row]
    split
    · exact bot_le
    · exact le_rfl
  have bh := hf.comp_monotone (mix_right row ⊥)
  have ch := hg.comp_monotone (mix_right row ⊥)
  have base := lower_principal ev v P (f ∘ M ⊥) (g ∘ M ⊥) hp (fun _ => hn _) (fun _ => hm _) bh ch
  have h := lower_means ev P (f ∘ M ⊥) (g ∘ M ⊥) f g ap am (fun _ => hn _) (fun _ => hm _)
    bh ch hn (fun z => hf (bot z)) (fun z => hg (bot z)) base
  simp_rw [mul_assoc (R _), bottom_mean ev row R flag fixed bottom, outside]
  dsimp only [Function.comp_apply] at h
  linarith only [mul_le_mul_of_nonneg_left h ar]

open Classical in
private theorem one_bit (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^d)
    (u v : Fin d → Bool) (uv : ∀ i, u i = true → v i = false) (ne : ¬ u ≤ v)
    (small : ¬ ∃ i j, i ≠ j ∧ u i = true ∧ u j = true)
    (J f g : (Fin d → Bool) → ℝ)
    (hj : ∀ x, J x = if u ≤ x ∨ v ≤ x then 1 else 0)
    (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    2 * E (fun z => J z * (f z * g z)) -
      (E (fun z => J z * f z) * E g + E (fun z => J z * g z) * E f) ≤
      (1 + E J) * (E (fun z => f z * g z) - E f * E g) := by
  have someBit : ∃ i, u i = true := by
    by_contra! allzero
    apply ne
    intro i
    cases h : u i
    · exact Bool.false_le _
    · exact (allzero i h).elim
  obtain ⟨i, hi⟩ := someBit
  have atBit (j) (h : u j = true) : j = i :=
    by_contra fun k => small ⟨j,i,k,h,hi⟩
  have iffBit (x : Fin d → Bool) : u ≤ x ↔ x i = true := by
    constructor
    · intro h
      have l := h i
      rw [hi] at l
      exact le_antisymm (Bool.le_true _) l
    · intro h j
      cases e : u j
      · exact Bool.false_le _
      · rw [atBit j e,h]
  let M := fun (x z : Fin d → Bool) j => if u j then x j else z j
  let R := fun x : Fin d → Bool => if x i then (0:ℝ) else 1
  let P := fun x => if v ≤ x then (0:ℝ) else 1
  have row (x z j) : M x z j = if u j then x j else z j := rfl
  have flag (x) : R x = 0 ∨ R x = 1 := by unfold R; split <;> simp
  have fixed (x z) : R (M x z) = R x := by simp [R,row,hi]
  have bottom (x z) (e : R x = 1) : M x z = M ⊥ z := by
    have xi : x i = false := by cases l : x i <;> simp [R,l] at e ⊢
    funext j
    cases hu : u j with
    | false => simp [row,hu]
    | true => simp [row,atBit j hu,hi,xi]
  have outside (z) : P (M ⊥ z) = P z := by
    have e : v ≤ M ⊥ z ↔ v ≤ z := by
      constructor <;> intro h j <;> have hj' := h j
      · cases l : u j with
        | false => simpa only [row,l,Bool.false_eq_true,if_false] using hj'
        | true => simp [uv j l]
      · cases l : u j with
        | false => simpa only [row,l,Bool.false_eq_true,if_false] using hj'
        | true => simp [uv j l]
    simp only [P,e]
  have hp (x) : (v ≤ x → P x = 0) ∧ (¬v ≤ x → P x = 1) :=
    ⟨fun e => if_pos e, fun e => if_neg e⟩
  have h := bottom_principal ev row R P f g v flag fixed bottom outside hp hn hm hf hg
  have eq (z) : R z * P z = 1 - J z := by
    by_cases e : v ≤ z <;> cases l : z i <;> simp [R,P,hj,iffBit,e,l]
  simp_rw [eq, sub_mul, one_mul, avg_sub ev, avg_const ev] at h
  linarith only [h]

end

noncomputable section
namespace Cert

/-- In a block of coordinates we use five ways to choose the two
inputs. D sums over equal non-top inputs, E over all non-top pairs,
L and R put only the second or the first at top, T puts both there. -/
private inductive Pick where
  | D | E | L | R | T

open Pick

private abbrev Table := Pick → Pick → Bool → ℝ

private def rev : Pick → Pick
  | L => R
  | R => L
  | i => i

private def transpose (h : Table) : Table := fun i j k => h j i k

private def exchange (h : Table) : Table := fun i j k => h (rev i) (rev j) k

/-- The unnormalized two-function Harris inequality in the first block.
Here l is the number of non-top points. -/
private def cov (l : ℝ) (h : Table) (j : Pick) (k : Bool) : ℝ :=
  (l+1) * (h D j k + h T j k) -
    (h E j k + h L j k + h R j k + h T j k)

private def diff (l : ℝ) (h : Table) (j : Pick) (k : Bool) : ℝ :=
  h L j k - l * h T j k

/-- Subtract the top value from the sum over non-top points, in
both inputs of the second block. -/
private def residual (h : Table) (i : Pick) (k : Bool) : ℝ :=
  h i E k - h i L k - h i R k + h i T k

private def rcov (l : ℝ) (h : Table) : ℝ :=
  (l + 1) * (residual h D false + residual h T false) -
    (residual h E false + residual h L false + residual h R false + residual h T false)

private def cross (l m : ℝ) (h : Table) : ℝ :=
  h E L false - l * h L L false - m * (h E T false - l * h L T false)

private def gap (h : Table) (i j : Pick) : ℝ := h i j true - h i j false

private def rgap (h : Table) (i : Pick) : ℝ :=
  residual h i true - residual h i false

private structure Valid (l m : ℝ) (h : Table) : Prop where
  cd : 0 ≤ cov l h D true
  bd : 0 ≤ diff l h D true
  ct : 0 ≤ cov l h T true
  bt : 0 ≤ diff l h T true
  ce : 0 ≤ cov l h E false
  br : 0 ≤ diff l h R false
  cw : 0 ≤ rcov l h
  pc : 0 ≤ cross l m h
  de : 0 ≤ gap h D E
  dw : 0 ≤ rgap h D
  rt : 0 ≤ gap h R T
  tg : 0 ≤ gap h T E - gap h T L
  tw : 0 ≤ rgap h T

/-- One contribution to the certificate. Symmetrize in the two
blocks and in the two events. Write the weights in l−3 and m−3 so
that their signs can be checked without expanding any products. -/
private def part (l m : ℝ) (h : Table) : ℝ :=
  let x := l - 3
  let y := m - 3
  (92 + 43*y + 5*y^2 + x*(20 + 9*y + y^2)) * cov l h D true +
  (224 + 120*y + 16*y^2 + x*(56 + 30*y + 4*y^2)) * diff l h D true +
  (22 + 16*y + 3*y^2 + x*(6 + 5*y + y^2)) * cov l h T true +
  (72 + 42*y + 6*y^2 + x*(24 + 14*y + 2*y^2)) * diff l h T true +
  (18 + 3*y + 2*x) * cov l h E false +
  (8 + 2*y) * diff l h R false +
  (5 + 2*y + x*(3+y)) * rcov l h +
  (8 + 2*y) * cross l m h +
  (72 + 12*y + x*(26 + 3*y) + 2*x^2) * gap h D E +
  (20 + 8*y + x*(17 + 6*y) + x^2*(3+y)) * rgap h D +
  (14*y + 6*y^2 + x*(5*y + 2*y^2)) * gap h R T +
  (16 + x*(8+y)) * (gap h T E - gap h T L) +
  (6 + 6*y + x*(8+4*y) + x^2*(3+y)) * rgap h T

private theorem part_nn {l m : ℝ} (hl : 3 ≤ l) (hm : 3 ≤ m) {h : Table}
    (ok : Valid l m h) : 0 ≤ part l m h := by
  have x := sub_nonneg.mpr hl
  have y := sub_nonneg.mpr hm
  obtain ⟨cd,bd,ct,bt,ce,br,cw,pc,de,dw,rt,tg,tw⟩ := ok
  unfold part
  dsimp only
  positivity

/-- Sum over both blocks, with all input pairs independent. -/
private def allPairs (h : Table) : ℝ :=
  (h E E false + h E L false + h E R false + h E T false) +
  (h L E false + h L L false + h L R false + h L T false) +
  (h R E false + h R L false + h R R false + h R T false) +
  (h T E false + h T L false + h T R false + h T T false)

private def score (l m : ℝ) (h : Table) : ℝ :=
  let n := (l+1)*(m+1)
  n * (2*n*h D D true -
    l*m*(h D D true + h D T true + h T D true + h T T true)) -
  n * ((h E E false + h E L false + h L E false + h L L false) +
       (h E E false + h E R false + h R E false + h R R false)) +
  l*m*allPairs h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem certificate (l m : ℝ) (h : Table) :
    part l m h + part l m (exchange h) + part m l (transpose h) +
      part m l (exchange (transpose h)) = 4 * score l m h := by
  simp only [part, score, cov, diff, rcov, cross, gap, rgap, residual, allPairs,
    transpose, exchange, rev]
  ring

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DistribLattice X] [DistribLattice Y] [OrderTop X] [OrderTop Y]

open Classical in
private def low (X : Type) [Fintype X] [Top X] := univ.erase (⊤ : X)

private def size (X : Type) [Fintype X] [Top X] : ℝ := #(low X)

private theorem mem_low {x : X} : x ∈ low X ↔ x ≠ ⊤ := by
  classical
  simp [low]

private theorem add_top (f : X → ℝ) :
    (∑ x ∈ low X, f x) + f ⊤ = ∑ x, f x := by
  classical
  exact sum_erase_add _ _ (mem_univ _)

private theorem size_succ (X : Type) [Fintype X] [Top X] :
    size X + 1 = (Fintype.card X : ℝ) := by
  classical
  unfold size low
  exact_mod_cast (card_erase_add_one (mem_univ (⊤ : X))).trans card_univ

private def picks (X : Type) [Fintype X] [Top X] : Pick → Finset (X × X)
  | D => (low X).diag
  | E => low X ×ˢ low X
  | L => low X ×ˢ {⊤}
  | R => {⊤} ×ˢ low X
  | T => {(⊤,⊤)}

private theorem rev_sum (i : Pick) (f : X → X → ℝ) :
    (∑ x ∈ picks X (rev i), f x.1 x.2) = ∑ x ∈ picks X i, f x.2 x.1 := by
  cases i <;> simp only [rev, picks, sum_diag, sum_product, sum_singleton]
  exact sum_comm

private def kern (k : Bool) (f g : Z → ℝ) : ℝ :=
  if k then (Fintype.card Z : ℝ) * ∑ z, f z * g z else (∑ z, f z) * (∑ z, g z)

private def grid (f g : X → Y → Z → ℝ) : Table := fun i j k =>
  ∑ x ∈ picks X i, ∑ y ∈ picks Y j, kern k (f x.1 y.1) (g x.2 y.2)

private def turn (f : X → Y → Z → ℝ) : Y → X → Z → ℝ := fun y x => f x y

private theorem grid_trans (f g : X → Y → Z → ℝ) :
    transpose (grid f g) = grid (turn f) (turn g) := by
  funext i j k
  exact sum_comm

private theorem grid_exch (f g : X → Y → Z → ℝ) :
    exchange (grid f g) = grid g f := by
  have h (b c : Z → ℝ) (k) : kern k b c = kern k c b := by simp [kern,mul_comm]
  funext i j k
  unfold exchange grid
  rw [rev_sum i (fun a b => ∑ y ∈ picks Y (rev j), kern k (f a y.1) (g b y.2))]
  apply sum_congr rfl
  intro x _
  rw [rev_sum j (fun a b => kern k (f x.2 a) (g x.1 b))]
  exact sum_congr rfl fun _ _ => h ..

private def Dec {α : Type} [Preorder α] (f : α → ℝ) : Prop :=
  (∀ a, 0 ≤ f a) ∧ Antitone f

private theorem dec_sum {α β : Type} [Preorder α] (s : Finset β) (f : α → β → ℝ)
    (h : ∀ b, Dec (fun a => f a b)) : Dec (fun a => ∑ b ∈ s, f a b) :=
  ⟨fun _ => sum_nonneg fun b _ => (h b).1 _, fun _ _ e => sum_le_sum fun b _ => (h b).2 e⟩

private theorem harris_sum [DistribLattice Z] {f g : Z → ℝ} (hf : Dec f) (hg : Dec g) :
    (∑ z, f z) * (∑ z, g z) ≤ (Fintype.card Z : ℝ) * ∑ z, f z * g z := by
  have h := four_functions_theorem_univ f g (fun z => f z * g z) (fun _ => (1:ℝ))
    hf.1 hg.1 (fun z => mul_nonneg (hf.1 z) (hg.1 z)) (fun _ => zero_le_one)
    (fun x y => by
      rw [mul_one]
      exact mul_le_mul (hf.2 inf_le_left) (hg.2 inf_le_right) (hg.1 _) (hf.1 _))
  simpa [mul_comm] using h

private theorem kern_gap [DistribLattice Z] {f g : Z → ℝ} (hf : Dec f) (hg : Dec g) :
    0 ≤ kern true f g - kern false f g :=
  sub_nonneg.mpr (harris_sum hf hg)

private theorem kern_sum {α : Type} (k : Bool) (s : Finset α) (f : α → Z → ℝ) (g : Z → ℝ) :
    (∑ a ∈ s, kern k (f a) g) = kern k (fun z => ∑ a ∈ s, f a z) g := by
  cases k <;> simp only [kern, if_true, Bool.false_eq_true, if_false, ← mul_sum, ← sum_mul]
  · rw [sum_comm (s := s)]
  · simp_rw [sum_mul]
    rw [sum_comm (s := s)]

private theorem kern_right {α : Type} (k : Bool) (s : Finset α) (g : α → Z → ℝ) (f : Z → ℝ) :
    (∑ a ∈ s, kern k f (g a)) = kern k f (fun z => ∑ a ∈ s, g a z) := by
  have h (b c : Z → ℝ) : kern k b c = kern k c b := by simp [kern,mul_comm]
  simp_rw [h f]
  exact kern_sum k s g f

private theorem kern_sub (k : Bool) (f a g b : Z → ℝ) :
    kern k f g - kern k f b - kern k a g + kern k a b =
      kern k (fun z => f z - a z) (fun z => g z - b z) := by
  cases k <;> simp only [kern, if_true, Bool.false_eq_true, if_false,
    sub_mul, mul_sub, sum_sub_distrib] <;> ring

private def tot (f : X → Y → Z → ℝ) (x : X) (z : Z) := ∑ y ∈ low Y, f x y z

private def less (f : X → Y → Z → ℝ) (x : X) (z : Z) := tot f x z - f x ⊤ z

private theorem grid_E (f g : X → Y → Z → ℝ) (i k) :
    grid f g i E k = ∑ x ∈ picks X i, kern k (tot f x.1) (tot g x.2) := by
  unfold grid tot
  simp only [picks, sum_product, kern_right, kern_sum]

private theorem grid_L (f g : X → Y → Z → ℝ) (i k) :
    grid f g i L k = ∑ x ∈ picks X i, kern k (tot f x.1) (g x.2 ⊤) := by
  unfold grid tot
  simp only [picks, sum_product, sum_singleton, kern_sum]

private theorem grid_R (f g : X → Y → Z → ℝ) (i k) :
    grid f g i R k = ∑ x ∈ picks X i, kern k (f x.1 ⊤) (tot g x.2) := by
  unfold grid tot
  simp only [picks, sum_product, sum_singleton, kern_right]

private theorem grid_T (f g : X → Y → Z → ℝ) (i k) :
    grid f g i T k = ∑ x ∈ picks X i, kern k (f x.1 ⊤) (g x.2 ⊤) := by
  simp only [grid, picks, sum_singleton]

private theorem grid_W (f g : X → Y → Z → ℝ) (i k) :
    residual (grid f g) i k = ∑ x ∈ picks X i, kern k (less f x.1) (less g x.2) := by
  simp only [residual, grid_E, grid_L, grid_R, grid_T, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => kern_sub ..
variable [DistribLattice Z]

/-- The last two conditions hold for the maximal lower extension from
the rectangle. In a section the top cannot be the only zero. -/
private structure Regular (f : X → Y → Z → ℝ) : Prop where
  bits : ∀ x y z, f x y z = 0 ∨ f x y z = 1
  anti : ∀ {x x' y y' z z'}, x ≤ x' → y ≤ y' → z ≤ z' → f x' y' z' ≤ f x y z
  fst : ∀ y z, f ⊤ y z = 0 → ∃ x ∈ low X, f x y z = 0
  snd : ∀ x z, f x ⊤ z = 0 → ∃ y ∈ low Y, f x y z = 0

variable {f g : X → Y → Z → ℝ}

section
omit [Fintype Z]

private theorem Regular.rotate (h : Regular f) : Regular (turn f) where
  bits y x z := h.bits x y z
  anti hx hy hz := h.anti hy hx hz
  fst := h.snd
  snd := h.fst

private theorem Regular.nn (h : Regular f) (x y z) : 0 ≤ f x y z := by
  rcases h.bits x y z with e|e <;> simp [e]

private theorem Regular.dx (h : Regular f) (y z) : Dec (fun x => f x y z) :=
  ⟨fun _ => h.nn .., fun _ _ e => h.anti e le_rfl le_rfl⟩

private theorem Regular.dz (h : Regular f) (x y) : Dec (f x y) :=
  ⟨fun _ => h.nn .., fun _ _ e => h.anti le_rfl le_rfl e⟩

private theorem Regular.tx (h : Regular f) (z) : Dec (fun x => tot f x z) :=
  dec_sum (low Y) (fun x y => f x y z) (fun y => h.dx y z)

private theorem Regular.tz (h : Regular f) (x) : Dec (tot f x) :=
  dec_sum (low Y) (fun z y => f x y z) (fun y => h.dz x y)

private theorem Regular.less_nn (h : Regular f) (hm : 3 ≤ size Y) (x z) :
    0 ≤ less f x z := by
  have p : 0 < #(low Y) := by
    have : 0 < size Y := lt_of_lt_of_le (by norm_num) hm
    unfold size at this
    exact_mod_cast this
  obtain ⟨y,hy⟩ := card_pos.mp p
  exact sub_nonneg.mpr ((h.anti (x := x) le_rfl (y := y) le_top (z := z) le_rfl).trans
    (single_le_sum (f := fun t => f x t z) (fun _ _ => h.nn ..) hy))

/-- The residual is still antitone. If the top value drops, one
summand drops as well, by the defining property of the extension. -/
private theorem Regular.less_le (h : Regular f) {x x' : X} {z z' : Z}
    (hx : x ≤ x') (hz : z ≤ z') : less f x' z' ≤ less f x z := by
  have mono (y) : f x' y z' ≤ f x y z := h.anti hx le_rfl hz
  have claim : f x ⊤ z - f x' ⊤ z' ≤ tot f x z - tot f x' z' := by
    unfold tot
    rw [← sum_sub_distrib]
    have pos (y) (_ : y ∈ low Y) := sub_nonneg.mpr (mono y)
    by_cases zero : f x' ⊤ z' = 0
    · obtain ⟨y, hy, ey⟩ := h.snd x' z' zero
      refine le_trans ?_ (single_le_sum pos hy)
      rw [zero,ey]
      exact sub_le_sub (h.anti le_rfl le_top le_rfl) le_rfl
    · have eq : f x' ⊤ z' = 1 := (h.bits x' ⊤ z').resolve_left zero
      have b : f x ⊤ z ≤ 1 := by rcases h.bits x ⊤ z with e|e <;> simp [e]
      exact le_trans (sub_nonpos.mpr (b.trans_eq eq.symm)) (sum_nonneg pos)
  unfold less
  linarith only [claim]

private theorem Regular.rx (h : Regular f) (hm : 3 ≤ size Y) (z) :
    Dec (fun x => less f x z) :=
  ⟨fun _ => h.less_nn hm _ _, fun _ _ e => h.less_le e le_rfl⟩

private theorem Regular.rz (h : Regular f) (hm : 3 ≤ size Y) (x) :
    Dec (less f x) :=
  ⟨fun _ => h.less_nn hm _ _, fun _ _ e => h.less_le le_rfl e⟩

end
/-- Check a Harris inequality first on a single pair of functions
and then on sums of such pairs. -/
private def minor (l : ℝ) (w : Pick → ℝ) :=
  (l+1) * (w D + w T) - (w E + w L + w R + w T)

private theorem minor_sum {α : Type} {l : ℝ} (s : Finset α) (u : α → Pick → ℝ)
    (h : ∀ a, 0 ≤ minor l (u a)) : 0 ≤ minor l (fun i => ∑ a ∈ s, u a i) := by
  have hs := sum_nonneg (s := s) (fun a _ => h a)
  simpa only [minor, sum_sub_distrib, sum_add_distrib, ← mul_sum] using hs

private theorem minor_pair {b c : X → ℝ} (hb : Dec b) (hc : Dec c) :
    0 ≤ minor (size X) (fun i => ∑ x ∈ picks X i, b x.1 * c x.2) := by
  have h := harris_sum hb hc
  rw [← add_top b, ← add_top c, ← add_top (fun x => b x * c x)] at h
  simp only [minor, size_succ, picks, sum_diag, sum_product, sum_singleton,
    ← mul_sum, ← sum_mul]
  linarith only [h]

private theorem cov_shared (hf : Regular f) (hg : Regular g) (j) :
    0 ≤ cov (size X) (grid f g) j true := by
  let w := fun (y : Y × Y) (z : Z) (i : Pick) =>
    ∑ x ∈ picks X i, f x.1 y.1 z * g x.2 y.2 z
  have h := minor_sum (l := size X) (picks Y j)
    (fun y i => ∑ z, w y z i)
    (fun y => minor_sum univ (w y) (fun z => minor_pair (hf.dx _ z) (hg.dx _ z)))
  have eq (i) : grid f g i j true =
      (Fintype.card Z : ℝ) * ∑ y ∈ picks Y j, ∑ z, w y z i := by
    simp only [grid, kern, if_true, ← mul_sum]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  unfold cov
  simp_rw [eq]
  unfold minor at h
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card Z)) h]

private theorem cov_indep (hf : Regular f) (hg : Regular g) :
    0 ≤ cov (size X) (grid f g) E false := by
  have df := dec_sum univ (tot f) hf.tx
  have dg := dec_sum univ (tot g) hg.tx
  simp only [cov, grid_E, kern, Bool.false_eq_true, if_false]
  exact minor_pair df dg

private theorem cov_res (hf : Regular f) (hg : Regular g) (hm : 3 ≤ size Y) :
    0 ≤ rcov (size X) (grid f g) := by
  have df := dec_sum univ (less f) (hf.rx hm)
  have dg := dec_sum univ (less g) (hg.rx hm)
  simp only [rcov, grid_W, kern, Bool.false_eq_true, if_false]
  exact minor_pair df dg

/-- Raising the first input to top can only decrease the product. -/
private theorem diff_nn (hf : Regular f) (hg : Regular g) (j k) :
    0 ≤ diff (size X) (grid f g) j k := by
  have mono (x : X) (y : Y × Y) :
      kern k (f ⊤ y.1) (g ⊤ y.2) ≤ kern k (f x y.1) (g ⊤ y.2) := by
    cases k
    · exact mul_le_mul_of_nonneg_right
        (sum_le_sum fun z _ => hf.anti (x := x) le_top (y := y.1) le_rfl (z := z) le_rfl)
        (sum_nonneg fun z _ => hg.nn ⊤ y.2 z)
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (hf.anti (x := x) le_top (y := y.1) le_rfl (z := z) le_rfl) (hg.nn ⊤ y.2 z))
        (Nat.cast_nonneg (Fintype.card Z))
  have h := sum_le_sum (s := low X) fun x _ => sum_le_sum (s := picks Y j) fun y _ => mono x y
  simp only [sum_const, nsmul_eq_mul] at h
  simp only [diff, grid, picks, sum_product, sum_singleton, size, sub_nonneg]
  exact h

private theorem z_res (hf : Regular f) (hg : Regular g) (hm : 3 ≤ size Y) (i) :
    0 ≤ rgap (grid f g) i := by
  simp only [rgap, grid_W, ← sum_sub_distrib]
  exact sum_nonneg fun x _ => kern_gap (hf.rz hm x.1) (hg.rz hm x.2)

private theorem z_sep (hf : Regular f) (hg : Regular g) (i) :
    0 ≤ gap (grid f g) i E := by
  simp only [gap, grid_E, ← sum_sub_distrib]
  exact sum_nonneg fun x _ => kern_gap (hf.tz x.1) (hg.tz x.2)

private theorem z_top (hf : Regular f) (hg : Regular g) (i) :
    0 ≤ gap (grid f g) i T := by
  simp only [gap, grid_T, ← sum_sub_distrib]
  exact sum_nonneg fun x _ => kern_gap (hf.dz x.1 ⊤) (hg.dz x.2 ⊤)

private theorem z_mixed (hf : Regular f) (hg : Regular g) (hm : 3 ≤ size Y) :
    0 ≤ gap (grid f g) T E - gap (grid f g) T L := by
  have h := kern_gap (hf.tz ⊤) (hg.rz hm ⊤)
  simp only [gap, grid_E, grid_L, picks, sum_singleton]
  simp only [less, kern, if_true, Bool.false_eq_true, if_false, sum_sub_distrib, mul_sub] at h ⊢
  linarith only [h]

private def box (f : X → Y → Z → ℝ) (s : Finset X) (t : Finset Y) :=
  ∑ x ∈ s, ∑ y ∈ t, ∑ z, f x y z

omit [DistribLattice Z] in
private theorem box_total (f : X → Y → Z → ℝ) :
    box f univ univ = box f (low X) (low Y) + box f (low X) {⊤} +
      box f {⊤} (low Y) + box f {⊤} {⊤} := by
  unfold box
  simp only [sum_singleton]
  rw [← add_top (fun x => ∑ y, ∑ z, f x y z)]
  simp_rw [← add_top (fun y => ∑ z, f _ y z), sum_add_distrib]
  ring

private theorem cross_nn (hf : Regular f) (hg : Regular g) :
    0 ≤ cross (size X) (size Y) (grid f g) := by
  have h₁ : size Y * box f (low X) {⊤} ≤ box f (low X) (low Y) := by
    have h := sum_le_sum (s := low X) fun x _ => sum_le_sum (s := low Y) fun y _ =>
      sum_le_sum (s := univ) fun z _ => hf.anti (x := x) le_rfl (y := y) le_top (z := z) le_rfl
    simpa only [size, box, sum_singleton, sum_const, nsmul_eq_mul, ← mul_sum] using h
  have h₂ : size X * box g {⊤} {⊤} ≤ box g (low X) {⊤} := by
    have h := sum_le_sum (s := low X) fun x _ => sum_le_sum (s := univ) fun z _ =>
      hg.anti (x := x) le_top (y := ⊤) le_rfl (z := z) le_rfl
    simpa only [size, box, sum_singleton, sum_const, nsmul_eq_mul] using h
  have h := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  simp only [cross, grid, picks, sum_product, sum_singleton, kern, Bool.false_eq_true, if_false,
    ← mul_sum, ← sum_mul, box] at h ⊢
  linarith only [h]

private theorem valid_grid (hm : 3 ≤ size Y) (hf : Regular f) (hg : Regular g) :
    Valid (size X) (size Y) (grid f g) :=
  ⟨cov_shared hf hg D, diff_nn hf hg D true, cov_shared hf hg T, diff_nn hf hg T true,
    cov_indep hf hg, diff_nn hf hg R false, cov_res hf hg hm, cross_nn hf hg,
    z_sep hf hg D, z_res hf hg hm D, z_top hf hg R, z_mixed hf hg hm, z_res hf hg hm T⟩

omit [DistribLattice Z] in
private theorem mass_product (f g : X → Y → Z → ℝ) :
    allPairs (grid f g) = box f univ univ * box g univ univ := by
  rw [box_total f, box_total g]
  simp only [allPairs, grid, picks, sum_product, sum_singleton, kern, Bool.false_eq_true, if_false,
    ← mul_sum, ← sum_mul, box]
  ring

omit [DistribLattice Z] in
private theorem diag_product (f g : X → Y → Z → ℝ) :
    grid f g D D true + grid f g D T true + grid f g T D true + grid f g T T true =
    (Fintype.card Z : ℝ) * box (fun x y z => f x y z * g x y z) univ univ := by
  rw [box_total]
  simp only [grid, picks, sum_diag, sum_singleton, kern, if_true, ← mul_sum, box]
  ring

omit [DistribLattice Z] in
private theorem half_product (f g : X → Y → Z → ℝ) :
    grid f g E E false + grid f g E L false + grid f g L E false + grid f g L L false =
      box f (low X) (low Y) * box g univ univ := by
  rw [box_total g]
  simp only [grid, picks, sum_product, sum_singleton, kern, Bool.false_eq_true, if_false,
    ← mul_sum, ← sum_mul, box]
  ring

private theorem box_bound (hl : 3 ≤ size X) (hm : 3 ≤ size Y)
    (hf : Regular f) (hg : Regular g) :
    let n := (size X + 1) * (size Y + 1)
    let c := (Fintype.card Z : ℝ)
    let fg := fun x y z => f x y z * g x y z
    0 ≤ n * (2*n*(c * box fg (low X) (low Y)) -
       size X * size Y * (c * box fg univ univ)) -
       n * (box f (low X) (low Y) * box g univ univ +
         box g (low X) (low Y) * box f univ univ) +
       size X * size Y * (box f univ univ * box g univ univ) := by
  have hx := part_nn hl hm (valid_grid hm hf hg)
  have hy := part_nn hl hm (valid_grid hm hg hf)
  have hz := part_nn hm hl (valid_grid hl hf.rotate hg.rotate)
  have hw := part_nn hm hl (valid_grid hl hg.rotate hf.rotate)
  have hh : 0 ≤ 4 * score (size X) (size Y) (grid f g) := by
    rw [← certificate, grid_trans, grid_exch, grid_exch]
    exact add_nonneg (add_nonneg (add_nonneg hx hy) hz) hw
  have h : 0 ≤ score (size X) (size Y) (grid f g) := by linarith only [hh]
  have right := half_product g f
  rw [← grid_exch] at right
  simp only [exchange,rev] at right
  have diag : grid f g D D true =
      (Fintype.card Z : ℝ) * box (fun x y z => f x y z * g x y z) (low X) (low Y) := by
    simp only [grid,picks,sum_diag,kern,if_true,box,← mul_sum]
  unfold score at h
  rw [diag_product, half_product, right, mass_product, diag] at h
  exact h

open Classical in
/-- The maximal lower extension of an indicator away from the
permitted rectangle. -/
private def extendLow {W : Type} [PartialOrder W] (A b : W → ℝ) (x : W) : ℝ :=
  if ∀ t ≤ x, A t = 1 → b t = 1 then 1 else 0

private theorem extend_props {W : Type} [PartialOrder W] (A b : W → ℝ) (hb : ∀ x, b x = 0 ∨ b x = 1)
    (ha : Antitone b) :
    (∀ x, extendLow A b x = 0 ∨ extendLow A b x = 1) ∧ Antitone (extendLow A b) ∧
    (∀ x, b x ≤ extendLow A b x) ∧ (∀ x, A x = 1 → extendLow A b x = b x) ∧
    (∀ x, extendLow A b x = 0 → ∃ w ≤ x, A w = 1 ∧ extendLow A b w = 0) := by
  classical
  have bit (x) : extendLow A b x = 0 ∨ extendLow A b x = 1 := by
    unfold extendLow; split <;> simp
  have anti : Antitone (extendLow A b) := by
    intro x y le
    unfold extendLow
    split
    · rename_i e
      rw [if_pos (fun t h => e t (h.trans le))]
    · split <;> simp
  have sub (x) : b x ≤ extendLow A b x := by
    rcases hb x with h|h
    · rcases bit x with e|e <;> simp [h,e]
    · have e (t) (l : t ≤ x) (_ : A t = 1) : b t = 1 := by
        have k := ha l
        rcases hb t with u|u <;> linarith
      rw [h, extendLow, if_pos e]
  have eq (x) (ax : A x = 1) : extendLow A b x = b x := by
    refine le_antisymm ?_ (sub x)
    unfold extendLow
    split
    · rename_i h
      exact (h x le_rfl ax).symm.le
    · rcases hb x with e|e <;> simp [e]
  refine ⟨bit,anti,sub,eq,?_⟩
  intro x ex
  have h : ¬ ∀ t ≤ x, A t = 1 → b t = 1 := fun h => by
    rw [extendLow, if_pos h] at ex
    exact one_ne_zero ex
  push Not at h
  obtain ⟨w,hw,aw,bw⟩ := h
  exact ⟨w,hw,aw,(eq w aw).trans ((hb w).resolve_right bw)⟩
variable {W : Type} [PartialOrder W]

private def unpack (e : W ≃ X × Y × Z) (b : W → ℝ) (x : X) (y : Y) (z : Z) :=
  b (e.symm (x,y,z))

omit [Fintype Z] in
private theorem regular_of_extension (e : W ≃ X × Y × Z)
    (he : Monotone e) (hi : Monotone e.symm)
    (b A : W → ℝ) (allow : ∀ w, A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤)
    (bits : ∀ w, b w = 0 ∨ b w = 1) (anti : Antitone b)
    (sat : ∀ w, b w = 0 → ∃ v ≤ w, A v = 1 ∧ b v = 0) :
    Regular (unpack e b) := by
  refine ⟨fun _ _ _ => bits _, fun hx hy hz => anti (hi ⟨hx,hy,hz⟩),?_,?_⟩
  · intro y z h
    obtain ⟨v,hv,av,ev⟩ := sat _ h
    have vv := he hv
    rw [e.apply_symm_apply] at vv
    refine ⟨(e v).1, mem_low.mpr ((allow v).mp av).1, ?_⟩
    have le : v ≤ e.symm ((e v).1,y,z) := by
      simpa only [e.symm_apply_apply] using
        hi (show e v ≤ ((e v).1,y,z) from ⟨le_rfl,vv.2⟩)
    apply le_antisymm ((anti le).trans_eq ev)
    rcases bits (e.symm ((e v).1,y,z)) with h|h <;> simp [h]
  · intro x z h
    obtain ⟨v,hv,av,ev⟩ := sat _ h
    have vv := he hv
    rw [e.apply_symm_apply] at vv
    refine ⟨(e v).2.1, mem_low.mpr ((allow v).mp av).2, ?_⟩
    have le : v ≤ e.symm (x,(e v).2.1,z) := by
      simpa only [e.symm_apply_apply] using
        hi (show e v ≤ (x,(e v).2.1,z) from ⟨vv.1,le_rfl,vv.2.2⟩)
    apply le_antisymm ((anti le).trans_eq ev)
    rcases bits (e.symm (x,(e v).2.1,z)) with h|h <;> simp [h]

variable [Fintype W]

omit [PartialOrder W] [DistribLattice X] [DistribLattice Y] [DistribLattice Z]
  [OrderTop X] [OrderTop Y] in
private theorem sum_box (e : W ≃ X × Y × Z) (b : W → ℝ) :
    ∑ w, b w = box (unpack e b) univ univ := by
  rw [← e.symm.sum_comp b]
  simp only [Fintype.sum_prod_type,box,unpack]

omit [PartialOrder W] [DistribLattice Z] in
private theorem sum_low (e : W ≃ X × Y × Z) (A : W → ℝ)
    (allow : ∀ w, A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤)
    (flag : ∀ w, A w = 0 ∨ A w = 1) (b : W → ℝ) :
    (∑ w, A w * b w) = box (unpack e b) (low X) (low Y) := by
  classical
  have aux (x : X) (y : Y) (z : Z) :
      A (e.symm (x,y,z)) * b (e.symm (x,y,z)) =
      if x ≠ ⊤ then (if y ≠ ⊤ then b (e.symm (x,y,z)) else 0) else 0 := by
    have q := allow (e.symm (x,y,z))
    rw [e.apply_symm_apply] at q
    rcases flag (e.symm (x,y,z)) with h|h <;> rw [h] at q ⊢ <;>
      by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤ <;> simp [hx,hy] at q ⊢
  have r (U : Type) [Fintype U] [Top U] : low U = univ.filter (fun x : U => x ≠ ⊤) := by
    ext x; simp [low]
  rw [sum_box e, r X, r Y]
  simp only [unpack, box, sum_filter]
  simp_rw [aux]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = ⊤
  · simp [hx]
  simp only [hx, ne_eq, not_false_eq_true, if_true]
  apply sum_congr rfl
  intro y _
  by_cases hy : y = ⊤ <;> simp [hy]

omit [PartialOrder W] [DistribLattice Z] in
private theorem card_low (e : W ≃ X × Y × Z) (A : W → ℝ)
    (allow : ∀ w, A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤)
    (flag : ∀ w, A w = 0 ∨ A w = 1) :
    (∑ w, A w) = size X * size Y * (Fintype.card Z : ℝ) := by
  have h := sum_low e A allow flag (fun _ => 1)
  simpa only [mul_one, box, unpack, sum_const, card_univ, nsmul_eq_mul,
    size, mul_assoc] using h
private theorem normalize (n c a N b e h r s t : ℝ) (hc : 0 ≤ c)
    (hn : 0 < N) (eq : n * c = N)
    (given : 0 ≤ n * (2*n*(c*t) - a*(c*h)) - n*(r*e+s*b) + a*(b*e)) :
    a*c/N * (h/N - b/N * (e/N)) ≤ 2*(t/N) - (r/N * (e/N) + s/N * (b/N)) := by
  subst N
  have n0 : n ≠ 0 := left_ne_zero_of_mul hn.ne'
  have c0 : c ≠ 0 := right_ne_zero_of_mul hn.ne'
  apply sub_nonneg.mp
  rw [show 2*(t/(n*c)) - (r/(n*c) * (e/(n*c)) + s/(n*c) * (b/(n*c))) -
      a*c/(n*c) * (h/(n*c) - b/(n*c) * (e/(n*c))) =
      c * (n * (2*n*(c*t) - a*(c*h)) - n*(r*e+s*b) + a*(b*e)) / (n*c)^3 from by
        field_simp
        ring]
  exact div_nonneg (mul_nonneg hc given) (pow_nonneg hn.le _)

private theorem normalized_bound {d : ℕ} {avg : ((Fin d → Bool) → ℝ) → ℝ}
    (ev : ∀ h, avg h = (∑ x, h x) / (2:ℝ)^d) (e : (Fin d → Bool) ≃ X × Y × Z)
    (hl : 3 ≤ size X) (hm : 3 ≤ size Y) (A b c : (Fin d → Bool) → ℝ)
    (allow : ∀ w, A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤)
    (flag : ∀ w, A w = 0 ∨ A w = 1)
    (hf : Regular (unpack e b)) (hg : Regular (unpack e c)) :
    avg A * (avg (fun w => b w * c w) - avg b * avg c) ≤
      2*avg (fun w => A w * (b w * c w)) -
      (avg (fun w => A w * b w) * avg c + avg (fun w => A w * c w) * avg b) := by
  have eq : (size X + 1) * (size Y + 1) * (Fintype.card Z : ℝ) = (2:ℝ)^d := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod] at h
    rw [size_succ,size_succ,mul_assoc]
    exact_mod_cast h.symm
  simp_rw [ev]
  rw [card_low e A allow flag, sum_low e A allow flag, sum_low e A allow flag,
    sum_low e A allow flag]
  rw [sum_box e (fun w => b w * c w), sum_box e b, sum_box e c]
  exact normalize _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by positivity) eq
    (box_bound hl hm hf hg)
private theorem rectangle {d : ℕ} {avg : ((Fin d → Bool) → ℝ) → ℝ}
    (ev : ∀ h, avg h = (∑ x, h x) / (2:ℝ)^d) (e : (Fin d → Bool) ≃ X × Y × Z)
    (he : Monotone e) (hi : Monotone e.symm) (hl : 3 ≤ size X) (hm : 3 ≤ size Y)
    (A b c : (Fin d → Bool) → ℝ)
    (allow : ∀ w, A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤)
    (flag : ∀ w, A w = 0 ∨ A w = 1) (ha : Antitone A)
    (bits : ∀ w, b w = 0 ∨ b w = 1) (more : ∀ w, c w = 0 ∨ c w = 1)
    (hb : Antitone b) (hc : Antitone c) :
    avg A * (avg (fun w => b w * c w) - avg b * avg c) ≤
      2*avg (fun w => A w * (b w * c w)) -
      (avg (fun w => A w * b w) * avg c + avg (fun w => A w * c w) * avg b) := by
  obtain ⟨bf,af,sf,ef,tf⟩ := extend_props A b bits hb
  obtain ⟨bg,ag,sg,eg,tg⟩ := extend_props A c more hc
  have rf := regular_of_extension e he hi _ _ allow bf af tf
  have rg := regular_of_extension e he hi _ _ allow bg ag tg
  have ext := normalized_bound ev e hl hm A _ _ allow flag rf rg
  have nn {b : (Fin d → Bool) → ℝ} (h : ∀ w, b w = 0 ∨ b w = 1) (w) : 0 ≤ b w := by
    rcases h w with a|a <;> simp [a]
  have h := lower_means ev A _ _ b c (nn flag) ha (nn bf) (nn bg) af ag (nn bits) sf sg ext
  have aux (v w : (Fin d → Bool) → ℝ) (hw : ∀ x, A x = 1 → v x = w x) :
      (fun x => A x * v x) = (fun x => A x * w x) := by
    funext x
    rcases flag x with k|k
    · simp [k]
    · rw [hw x k]
  rw [aux _ _ ef, aux _ _ eg,
    aux (fun x => extendLow A b x * extendLow A c x) (fun x => b x * c x)
      (fun x k => by rw [ef x k,eg x k])] at h
  exact h
/-- Two genuinely different indices give a block with at least
three non-top inputs. -/
private theorem block_size {I : Type} [Fintype I] [DecidableEq I] (i j : I) (ne : i ≠ j) :
    3 ≤ size (I → Bool) := by
  have k : 2 ≤ Fintype.card I :=
    Fintype.one_lt_card_iff.mpr ⟨i,j,ne⟩
  have b : (4:ℕ) ≤ Fintype.card (I → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right (show 0 < (2:ℕ) from by decide) k
  have l : (4:ℝ) ≤ Fintype.card (I → Bool) := by exact_mod_cast b
  rw [← size_succ] at l
  linarith

open Classical in
private theorem large_blocks {d : ℕ} (u v : Fin d → Bool)
    (uv : ∀ i, u i = true → v i = false)
    (big : ∃ i j, i ≠ j ∧ u i = true ∧ u j = true)
    (large : ∃ i j, i ≠ j ∧ v i = true ∧ v j = true)
    {avg : ((Fin d → Bool) → ℝ) → ℝ}
    (ev : ∀ h, avg h = (∑ x, h x) / (2:ℝ)^d)
    (J b c : (Fin d → Bool) → ℝ)
    (hj : ∀ x, J x = if u ≤ x ∨ v ≤ x then 1 else 0)
    (hb : ∀ x, b x = 0 ∨ b x = 1) (hc : ∀ x, c x = 0 ∨ c x = 1)
    (ab : Antitone b) (ac : Antitone c) :
    2 * avg (fun z => J z * (b z * c z)) -
      (avg (fun z => J z * b z) * avg c + avg (fun z => J z * c z) * avg b) ≤
      (1 + avg J) * (avg (fun z => b z * c z) - avg b * avg c) := by
  classical
  let P := fun i => u i = true
  let I := {i : Fin d // P i}
  let O := {i : Fin d // ¬ P i}
  let Q := fun i : O => v i.val = true
  let K := {i : O // Q i}
  let H := {i : O // ¬ Q i}
  let e : (Fin d → Bool) ≃ (I → Bool) × (K → Bool) × (H → Bool) :=
    (Equiv.piEquivPiSubtypeProd P (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.piEquivPiSubtypeProd Q (fun _ => Bool)))
  have he : Monotone e := fun _ _ l =>
    ⟨fun i => l i.val,fun i => l i.val.val,fun i => l i.val.val⟩
  have reflect {w t : Fin d → Bool} (h : e w ≤ e t) : w ≤ t := by
    intro i
    by_cases x : P i
    · exact h.1 (⟨i,x⟩ : I)
    by_cases y : Q ⟨i,x⟩
    · exact h.2.1 (⟨⟨i,x⟩,y⟩ : K)
    · exact h.2.2 (⟨⟨i,x⟩,y⟩ : H)
  have hi : Monotone e.symm := by
    intro w t h
    apply reflect
    simpa only [e.apply_symm_apply] using h
  have ov (i) (h : v i = true) : ¬ P i := by
    intro k
    have bad := uv i k
    rw [h] at bad
    cases bad
  have left (w) : u ≤ w ↔ (e w).1 = ⊤ := by
    constructor
    · intro h
      funext i
      have l := h i.val
      rw [show u i.val = true from i.property] at l
      exact le_antisymm (Bool.le_true _) l
    · intro h i
      cases l : u i
      · exact Bool.false_le _
      · have k : w i = true := congrFun h (⟨i,l⟩ : I)
        rw [k]
  have right (w) : v ≤ w ↔ (e w).2.1 = ⊤ := by
    constructor
    · intro h
      funext i
      have l := h i.val.val
      rw [show v i.val.val = true from i.property] at l
      exact le_antisymm (Bool.le_true _) l
    · intro h i
      cases l : v i
      · exact Bool.false_le _
      · have k : w i = true := congrFun h (⟨⟨i,ov i l⟩,l⟩ : K)
        rw [k]
  obtain ⟨i,j,ne,li,lj⟩ := big
  obtain ⟨r,s,ns,lr,ls⟩ := large
  have hl := block_size (⟨i,li⟩ : I) ⟨j,lj⟩ (fun a => ne (congrArg Subtype.val a))
  have hm := block_size (⟨⟨r,ov r lr⟩,lr⟩ : K) ⟨⟨s,ov s ls⟩,ls⟩
    (fun a => ns (congrArg (fun i : K => i.val.val) a))
  let A := fun w => 1 - J w
  have allow (w) : A w = 1 ↔ (e w).1 ≠ ⊤ ∧ (e w).2.1 ≠ ⊤ := by
    rw [← not_or, ← left, ← right]
    by_cases k : u ≤ w ∨ v ≤ w <;> simp only [A,hj,k,if_true,if_false,sub_zero,
      sub_self,zero_ne_one,not_true_eq_false,not_false_eq_true]
  have flag (w) : A w = 0 ∨ A w = 1 := by
    unfold A
    rw [hj]
    split <;> simp
  have ha : Antitone A := by
    intro w t h
    apply sub_le_sub_left
    rw [hj,hj]
    by_cases k : u ≤ w ∨ v ≤ w
    · rw [if_pos k, if_pos (k.imp (fun hu => hu.trans h) (fun hv => hv.trans h))]
    · rw [if_neg k]
      split <;> simp
  have h := rectangle ev e he hi hl hm A b c allow flag ha hb hc ab ac
  simp_rw [A,sub_mul,one_mul,avg_sub ev,avg_const ev] at h
  linarith only [h]

end Cert
end

open Classical in
private theorem disjoint_bound : ∀ (d : ℕ) (u v : Fin d → Bool),
    (∀ i, u i = true → v i = false) → ¬u ≤ v → ¬v ≤ u →
    ∀ (E : ((Fin d → Bool) → ℝ) → ℝ),
    (∀ h, E h = (∑ x, h x) / (2:ℝ)^d) →
    ∀ (J f g : (Fin d → Bool) → ℝ),
    (∀ x, J x = if u ≤ x ∨ v ≤ x then 1 else 0) →
    (∀ x, f x = 0 ∨ f x = 1) → (∀ x, g x = 0 ∨ g x = 1) →
    Antitone f → Antitone g →
    2 * E (fun z => J z * (f z * g z)) -
      (E (fun z => J z * f z) * E g + E (fun z => J z * g z) * E f) ≤
      (1 + E J) * (E (fun z => f z * g z) - E f * E g) := by
  intro d u v uv ne en E ev J f g hj hf hg af ag
  have hn (x) : 0 ≤ f x := by rcases hf x with e|e <;> simp [e]
  have hm (x) : 0 ≤ g x := by rcases hg x with e|e <;> simp [e]
  by_cases h : ∃ i j, i ≠ j ∧ u i = true ∧ u j = true
  · by_cases k : ∃ i j, i ≠ j ∧ v i = true ∧ v j = true
    · exact Cert.large_blocks u v uv h k ev J f g hj hf hg af ag
    · have vu (i) (hi : v i = true) : u i = false := by
        cases p : u i with
        | false => rfl
        | true => rw [uv i p] at hi; cases hi
      have jv (z) : J z = if v ≤ z ∨ u ≤ z then 1 else 0 := by
        simpa only [or_comm] using hj z
      exact one_bit ev v u vu en k J f g jv hn hm af ag
  · exact one_bit ev u v uv ne h J f g hj hn hm af ag

open Classical in
/-- The signed overlap bound for arbitrary incomparable masks. Both masks
may lie outside either lower set. Lift the disjoint case through the
coordinates common to the two masks. -/
theorem two_filter_bound : ∀ (d : ℕ) (B C : Set (Fin d → Bool)),
    IsLowerSet B → IsLowerSet C →
    let p := fun X : Set (Fin d → Bool) => (∑ x, X.indicator (fun _ => (1:ℝ)) x) / (2:ℝ)^d
    let F := fun w : (Fin d → Bool) => {x | w ≤ x}
    let G := p (B ∩ C) - p B * p C
    let W := fun w => 2 * p (F w ∩ (B ∩ C)) - p (F w ∩ B) * p C - p (F w ∩ C) * p B - p (F w) * G
    ∀ u v, ¬u ≤ v → ¬v ≤ u → W u + W v ≤ G + W (u ⊔ v) := by
  classical
  intro d B C hb hc p F G W u v huv hvu
  let E := fun h : (Fin d → Bool) → ℝ => (∑ x, h x) / (2:ℝ)^d
  have ev (h) : E h = (∑ x, h x) / (2:ℝ)^d := rfl
  let L := fun X : Set (Fin d → Bool) => X.indicator (fun _ => (1:ℝ))
  have bit (X x) : L X x = 0 ∨ L X x = 1 := by by_cases h : x ∈ X <;> simp [L, h]
  have nn (X x) : 0 ≤ L X x := by rcases bit X x with h|h <;> simp [h]
  have anti (X) (h : IsLowerSet X) : Antitone (L X) := by
    intro x y le
    by_cases hy : y ∈ X
    · simp [L, hy, h le hy]
    · simpa [L, hy] using nn X x
  let w := fun i => u i && v i
  let a := fun i => u i && !v i
  let b := fun i => v i && !u i
  let M := fun (x z : Fin d → Bool) i => if w i then x i else z i
  let I := fun x => if w ≤ x then (1:ℝ) else 0
  let J := fun x => if a ≤ x ∨ b ≤ x then (1:ℝ) else 0
  have row (x z i) : M x z i = if w i then x i else z i := rfl
  have flag (x) : I x = 0 ∨ I x = 1 := by unfold I; split <;> simp
  have fixed (x z) : I (M x z) = I x := by
    have h : w ≤ M x z ↔ w ≤ x := by
      constructor
      · intro q i
        have qi := q i
        cases e : w i <;> simp [row, e] at qi ⊢
        exact qi
      · intro q i
        have qi := q i
        cases e : w i <;> simp [row, e] at qi ⊢
        exact qi
    simp only [I, h]
  have top (x y z) (h : I x = 1) : M y z ≤ M x z := by
    have wx : w ≤ x := by simpa [I] using h
    intro i
    have h' := wx i
    rw [row, row]
    split
    · rename_i e
      rw [e] at h'
      exact le_trans (Bool.le_true _) h'
    · exact le_rfl
  have off (t : Fin d → Bool) (dt : ∀ i, w i = true → t i = false) (x z) :
      t ≤ M x z ↔ t ≤ z := by
    constructor <;> intro h i <;> have hh := h i
    · cases e : w i with
      | false => simpa only [row, e, Bool.false_eq_true, if_false] using hh
      | true => simp [dt i e]
    · cases e : w i with
      | false => simpa only [row, e, Bool.false_eq_true, if_false] using hh
      | true => simp [dt i e]
  have outside (x z) : J (M x z) = J z := by
    have wa (i) : w i = true → a i = false := by
      cases e : u i <;> cases k : v i <;> simp [w,a,e,k]
    have wb (i) : w i = true → b i = false := by
      cases e : u i <;> cases k : v i <;> simp [w,b,e,k]
    simp only [J, off a wa, off b wb]
  have ju (x) : J x = 0 ∨ J x = 1 := by unfold J; split <;> simp
  have jm : Monotone J := by
    intro x y le
    have h : a ≤ x ∨ b ≤ x → a ≤ y ∨ b ≤ y :=
      Or.imp (fun q => q.trans le) (fun q => q.trans le)
    unfold J
    split
    · rename_i e
      simp [h e]
    · split <;> simp
  have ua : w ⊔ a = u := by
    funext i
    cases e : u i <;> cases k : v i <;> simp [Pi.sup_apply, w, a, e, k]
  have vb : w ⊔ b = v := by
    funext i
    cases e : u i <;> cases k : v i <;> simp [Pi.sup_apply, w, b, e, k]
  have ab (i) : a i = true → b i = false := by cases e : u i <;> simp [a,b,e]
  have nab : ¬a ≤ b := fun h => huv (ua ▸ vb ▸ sup_le_sup_left h w)
  have nba : ¬b ≤ a := fun h => hvu (vb ▸ ua ▸ sup_le_sup_left h w)
  have bound (x) (_ : I x = 1) :
      let f := fun z => L B (M x z)
      let g := fun z => L C (M x z)
      2 * E (fun z => J z * (f z * g z)) -
        (E (fun z => J z * f z) * E g + E (fun z => J z * g z) * E f) ≤
        (1 + E J) * (E (fun z => f z * g z) - E f * E g) := by
    exact disjoint_bound d a b ab nab nba E ev J (L B ∘ M x) (L C ∘ M x) (fun _ => rfl)
      (fun _ => bit _ _) (fun _ => bit _ _) ((anti B hb).comp_monotone (mix_right row x))
      ((anti C hc).comp_monotone (mix_right row x))
  have h := lift_gate ev row I J (L B) (L C) flag fixed top outside jm
    (fun x => by rcases ju x with h|h <;> simp [h])
    (fun x => by rcases ju x with h|h <;> simp [h])
    (nn B) (nn C) (anti B hb) (anti C hc) bound
  have hit (X Y : Set (Fin d → Bool)) (z) : L X z * L Y z = L (X ∩ Y) z := by
    by_cases hx : z ∈ X <;> by_cases hy : z ∈ Y <;> simp [L, hx, hy]
  have ind (z) : I z * J z = L (F u) z + L (F v) z - L (F (u ⊔ v)) z := by
    have eq : w ≤ z ∧ (a ≤ z ∨ b ≤ z) ↔ u ≤ z ∨ v ≤ z := by
      rw [and_or_left, ← sup_le_iff, ← sup_le_iff, ua, vb]
    have h' : I z * J z = if u ≤ z ∨ v ≤ z then 1 else 0 := by
      simp only [← eq]
      by_cases h1 : w ≤ z <;> by_cases h2 : a ≤ z ∨ b ≤ z <;> simp [I,J,h1,h2]
    rw [h']
    by_cases e : u ≤ z <;> by_cases k : v ≤ z <;>
      norm_num [L, F, Set.indicator, sup_le_iff, e, k]
  simp_rw [hit B C, ind, sub_mul, add_mul, avg_sub ev, avg_add ev, hit] at h
  unfold W G
  unfold p
  unfold E L at h
  linarith only [h]

end PairExclusion

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1.H1 := by
  intro d B C hb hc p F G W u v _ _ huv hvu
  exact PairExclusion.two_filter_bound d B C hb hc u v huv hvu
