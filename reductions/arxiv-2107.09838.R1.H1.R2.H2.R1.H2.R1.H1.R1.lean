import OMAReductions.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1

-- Reduction arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1.R1 of step arxiv-2107.09838.R1.H1.R2.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

namespace OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Finset

/-!
The two hypotheses concern a single cube. E is its uniform mean.
In the first, a transport W uses only comparable pairs. Dividing W
by the number of vertices gives row and column sums at most one.
The two tests are linear in f, so it suffices informally to check
indicators of initial sets by decomposing f into its level sets
and a constant. For a square there are just five strict comparable
pairs and four nonconstant initial sets.

The second concerns larger cubes. T has nonnegative mixed
differences. A counterexample must admit no such transport, must
have two oppositely ordered sections, must fail the geometric mean
test and must have a strictly negative split term for every bit.
-/

/-- A transport problem for the point, segment and square. -/
def H1 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ 2 →
    let X := ι → Bool
    let E := fun f : X → ℝ => (∑ x, f x) / (2:ℝ)^Fintype.card ι
    ∀ (b m : X → ℝ) (C : ℝ), 0 ≤ C → (∀ i, 0 ≤ b i) →
    (∀ i, C * b i ≤ m i) → Antitone b → Antitone m →
    ∃ W : X → X → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : X → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : X → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i))

/-- The residual diagonal comparison from three coordinates onwards. -/
def H2 : Prop := by
  classical
  exact ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 3 ≤ Fintype.card ι →
    let X := ι → Bool
    let E := fun f : X → ℝ => (∑ x, f x) / (2:ℝ)^Fintype.card ι
    ∀ (d b v m : X → ℝ) (T : X → X → ℝ) (C : ℝ),
    0 ≤ C → (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ b i) →
    (∀ i, C * d i ≤ v i) → (∀ i, C * b i ≤ m i) →
    Antitone d → Antitone b → Antitone v → Antitone m →
    Antitone T → (∀ i, Antitone (T i)) →
    (∀ i j, v i * b j ≤ T i j) → (∀ i j, d i * m j ≤ T i j) →
    (∀ i i' j j', i ≤ i' → j ≤ j' → T i j' + T i' j ≤ T i j + T i' j') →
    (∀ i i' j, i ≤ i' → T i' j - v i' * b j ≤ T i j - v i * b j) →
    (∀ i j j', j ≤ j' → T i j' - d i * m j' ≤ T i j - d i * m j) →
    (¬∃ W : X → X → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : X → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : X → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i))) →
    (∃ i j, d j < d i ∧ v j - C*d j < v i - C*d i ∧
              b i < b j ∧ m i - C*b i < m j - C*b j) →
    let L := fun i => Real.sqrt (d i * (v i - C*d i))
    let K := fun i => Real.sqrt (b i * (m i - C*b i))
    E (fun i => L i * K i) < E L * E K →
    let D := fun (i : ι) (f : X → ℝ) =>
      let A := fun h : ({j : ι // j ≠ i} → Bool) → ℝ =>
        (∑ x, h x) / (2:ℝ)^Fintype.card {j : ι // j ≠ i}
      let q := (Equiv.piSplitAt i (fun _ => Bool)).symm
      A (fun x => f (q (false,x))) - A (fun x => f (q (true,x)))
    (∀ i, D i d * D i m + D i v * D i b < C * D i d * D i b) →
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C

section

-- Averages, Harris and mixing adapted to any finite set of coordinates.
-- Credit: @czm111111
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42074e5eb28a1ba66d9b6b623b8674d1bc6c0683/reductions/arxiv-2107.09838.R1.H1.R2.H2.R1.lean#L20-L151 (via LTS Wiki)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}

private theorem avg_sub (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (f g : (ι → Bool) → ℝ) :
    E (fun x => f x - g x) = E f - E g := by
  rw [ev,ev,ev,sum_sub_distrib,sub_div]

private theorem avg_add (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (f g : (ι → Bool) → ℝ) :
    E (fun x => f x + g x) = E f + E g := by
  rw [ev,ev,ev,sum_add_distrib,add_div]

private theorem avg_mul (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (c : ℝ) (f : (ι → Bool) → ℝ) :
    E (fun x => c * f x) = c * E f := by
  rw [ev,ev,← mul_sum]
  ring

private theorem avg_times (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (f : (ι → Bool) → ℝ) (c : ℝ) :
    E (fun x => f x * c) = E f * c := by
  rw [ev,ev,← sum_mul]
  ring

private theorem avg_const (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (c : ℝ) : E (fun _ => c) = c := by
  rw [ev]
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  field_simp

private theorem avg_le (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    E f ≤ E g := by
  rw [ev,ev]
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private theorem avg_nn (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) {f : (ι → Bool) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ E f := by
  rw [ev]
  exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

private theorem avg_flip (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (f : (ι → Bool) → (ι → Bool) → ℝ) :
    E (fun x => E (f x)) = E (fun y => E (fun x => f x y)) := by
  simp_rw [ev,← sum_div]
  rw [sum_comm]

/-- Harris for nonnegative antitone functions. As in the parent file,
use the four functions theorem, here with real functions in place of sets. -/
private theorem harris (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (f g : (ι → Bool) → ℝ)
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

variable {u : (ι → Bool)} {M : (ι → Bool) → (ι → Bool) → (ι → Bool)}

omit [Fintype ι] [DecidableEq ι] in
private theorem mix_left (row : ∀ (x y : ι → Bool) i, M x y i = if u i then x i else y i) (y) : Monotone (fun x => M x y) := by
  intro a b h i
  simp only [row]
  split
  · exact h i
  · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem mix_right (row : ∀ (x y : ι → Bool) i, M x y i = if u i then x i else y i) (x) : Monotone (M x) := by
  intro a b h i
  simp only [row]
  split
  · exact le_rfl
  · exact h i

private theorem mix_avg (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) (row : ∀ (x y : ι → Bool) i, M x y i = if u i then x i else y i) (f : (ι → Bool) → ℝ) :
    E (fun x => E (fun y => f (M x y))) = E f := by
  let T := fun (a : (ι → Bool) × (ι → Bool)) => (M a.1 a.2,M a.2 a.1)
  have inv : Function.Involutive T := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> simp only [T,row] <;> cases u i <;> rfl
  have h := Equiv.sum_comp (inv.toPerm T) (fun a => f a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have hh : E (fun x => E (fun y => f (M x y))) = E (fun x => E (fun _ => f x)) := by
    simp_rw [ev,← sum_div]
    exact congrArg (fun z => z / (2:ℝ)^Fintype.card ι / (2:ℝ)^Fintype.card ι) h
  simpa only [avg_const ev] using hh

end

/-!
For a section indexed by i, write d and b for the masses of the first
two events. Their respective joint masses with the third event (of
mass C) are v and m. The two nonnegative covariance terms are
l = v - C d and k = m - C b. For two indices i,j the entry T i j
uses the first section at i and the second section at j.
-/

section
variable {X : Type} {d b v m : X → ℝ} {T : X → X → ℝ} {C : ℝ}

/-- A negative pair contribution needs simultaneous strict reversals
in both the section means and the conditional covariances. -/
theorem negative_pair
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, C * d i ≤ v i)
    (hU : ∀ i j, v i * b j ≤ T i j)
    (hV : ∀ i j, d i * m j ≤ T i j)
    (i j : X) :
    let l := fun x => v x - C * d x
    let k := fun x => m x - C * b x
    let U := fun x y => T x y - v x * b y
    let V := fun x y => T x y - d x * m y
    let bad := fun x y => d y < d x ∧ l y < l x ∧ b x < b y ∧ k x < k y
    V i i + V j j + U i j + U j i + (d i - d j) * (k i - k j) < 0 →
      bad i j ∨ bad j i := by
  intro l k U V bad
  have u (x y) : 0 ≤ U x y := sub_nonneg.mpr (hU x y)
  have v' (x y) : 0 ≤ V x y := sub_nonneg.mpr (hV x y)
  have a (x y) : 0 ≤ l x * (b x - b y) ∨ b x < b y := by
    by_cases h : b x < b y
    · exact Or.inr h
    · exact Or.inl (mul_nonneg (sub_nonneg.mpr (hl x)) (sub_nonneg.mpr (not_lt.mp h)))
  have orient (x y : X)
      (neg : V x x + V y y + U x y + U y x + (d x - d y) * (k x - k y) < 0)
      (hk : k x ≤ k y) : bad x y := by
    have p : (d x - d y) * (k x - k y) < 0 := by
      linarith [v' x x, v' y y, u x y, u y x]
    have dx : d y < d x := by
      by_contra! e
      exact p.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e) (sub_nonpos.mpr hk))
    have kx : k x < k y := by
      refine lt_of_le_of_ne hk ?_
      intro e
      rw [e, sub_self, mul_zero] at p
      exact lt_irrefl _ p
    have e₁ : V x x + V y y + U x y + U y x + (d x - d y) * (k x - k y) =
        V y y + U y x + V x y + U x x +
          l x * (b x - b y) + d y * (k y - k x) := by
      unfold U V l k
      ring
    have bx : b x < b y := by
      rcases a x y with h|h
      · linarith [v' y y, u y x, v' x y, u x x, mul_nonneg (hd y) (sub_nonneg.mpr hk)]
      · exact h
    have e₂ : V x x + V y y + U x y + U y x + (d x - d y) * (k x - k y) =
        U x x + U y y + V x y + V y x + (l x - l y) * (b x - b y) := by
      unfold U V l k
      ring
    refine ⟨dx,?_,bx,kx⟩
    by_contra! h
    linarith [u x x, u y y, v' x y, v' y x,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr bx.le)]
  intro neg
  rcases le_total (k i) (k j) with h|h
  · exact Or.inl (orient i j neg h)
  · exact Or.inr (orient j i (by linarith) h)

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

include ev

/-- Average the two orientations of each pair. Only the indicated
strict reversal can defeat the estimate. -/
theorem pair_bound {d b v m : (ι → Bool) → ℝ} {T : (ι → Bool) → (ι → Bool) → ℝ} {C : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hl : ∀ i, C * d i ≤ v i)
    (hU : ∀ i j, v i * b j ≤ T i j)
    (hV : ∀ i j, d i * m j ≤ T i j)
    (diag : E (fun i => E (T i)) ≤ E (fun i => T i i))
    (safe : ¬∃ i j, d j < d i ∧ v j - C*d j < v i - C*d i ∧
                      b i < b j ∧ m i - C*b i < m j - C*b j) :
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C := by
  let W := fun i j => T i i + T i j - C * (d i * b i) -
    d i * m j - v i * b j + C * (d i * b j)
  have pos (i j) : 0 ≤ W i j + W j i := by
    by_contra! bad
    have q : (T i i - d i * m i) + (T j j - d j * m j) +
        (T i j - v i * b j) + (T j i - v j * b i) +
        (d i - d j) * ((m i - C * b i) - (m j - C * b j)) < 0 := by
      unfold W at bad
      linarith
    rcases negative_pair hd hl hU hV i j q with h|h
    · exact safe ⟨i,j,h⟩
    · exact safe ⟨j,i,h⟩
  have nn : 0 ≤ E (fun i => E (W i)) := by
    have h := avg_nn ev (fun i => avg_nn ev (pos i))
    simp_rw [avg_add ev] at h
    linarith [avg_flip ev W]
  have row (i) : E (W i) = T i i + E (T i) - C * (d i * b i) -
      d i * E m - v i * E b + C * (d i * E b) := by
    unfold W
    rw [avg_add ev, avg_sub ev, avg_sub ev, avg_sub ev, avg_add ev,
      avg_const ev, avg_const ev, avg_mul ev, avg_mul ev, avg_mul ev, avg_mul ev]
  simp_rw [row] at nn
  rw [avg_add ev, avg_sub ev, avg_sub ev, avg_sub ev, avg_add ev,
    avg_mul ev, avg_times ev, avg_times ev, avg_mul ev, avg_times ev] at nn
  linarith
end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

include ev

/-- The geometric mean of two cross terms lies between them and
factors into one score per section. This gives another obstruction. -/
theorem geometric_bound {d b v m : (ι → Bool) → ℝ} {T : (ι → Bool) → (ι → Bool) → ℝ}
    {C : ℝ} (hd : ∀ i, 0 ≤ d i) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i, C * d i ≤ v i) (hk : ∀ i, C * b i ≤ m i)
    (hU : ∀ i j, v i * b j ≤ T i j)
    (hV : ∀ i j, d i * m j ≤ T i j)
    (diag : E (fun i => E (T i)) ≤ E (fun i => T i i)) :
    let L := fun i => Real.sqrt (d i * (v i - C*d i))
    let K := fun i => Real.sqrt (b i * (m i - C*b i))
    E L * E K ≤ E (fun i => L i * K i) →
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C := by
  intro L K good
  have step (i j) :
      C * (d i * b j) + L i * K j ≤ T i j ∧
      d i * m j + v i * b j ≤ T i j + C * (d i * b j) + L i * K j := by
    let a := (v i - C*d i) * b j
    let r := d i * (m j - C*b j)
    have ha : 0 ≤ a := mul_nonneg (sub_nonneg.mpr (hl i)) (hb j)
    have hr : 0 ≤ r := mul_nonneg (hd i) (sub_nonneg.mpr (hk j))
    have ln : 0 ≤ L i * K j := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have sq : (L i * K j)^2 = a*r := by
      unfold L K a r
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hd i) (sub_nonneg.mpr (hl i))),
        Real.sq_sqrt (mul_nonneg (hb j) (sub_nonneg.mpr (hk j)))]
      ring
    have f := hU i j
    have g := hV i j
    rcases le_total a r with ar|ra
    · have hi : L i * K j ≤ r := by nlinarith [mul_le_mul_of_nonneg_right ar hr]
      have lo : a ≤ L i * K j := by nlinarith [mul_le_mul_of_nonneg_left ar ha]
      unfold a at lo
      unfold r at hi
      constructor <;> linarith
    · have hi : L i * K j ≤ a := by nlinarith [mul_le_mul_of_nonneg_right ra ha]
      have lo : r ≤ L i * K j := by nlinarith [mul_le_mul_of_nonneg_left ra hr]
      unfold a at hi
      unfold r at lo
      constructor <;> linarith
  have lhs := avg_le ev (fun i => (step i i).1)
  rw [avg_add ev, avg_mul ev] at lhs
  have row (i) : d i * E m + v i * E b ≤ E (T i) + C * (d i * E b) + L i * E K := by
    have e := avg_le ev (fun j => (step i j).2)
    rwa [avg_add ev, avg_mul ev, avg_mul ev, avg_add ev, avg_add ev,
      avg_mul ev, avg_mul ev, avg_mul ev] at e
  have rhs := avg_le ev row
  rw [avg_add ev, avg_times ev, avg_times ev, avg_add ev, avg_add ev,
    avg_mul ev, avg_times ev, avg_times ev] at rhs
  linarith
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

omit [Fintype ι] in
private theorem cut_mono (i : ι) (a : Bool) :
    Monotone (fun x : {j : ι // j ≠ i} → Bool =>
      (Equiv.piSplitAt i (fun _ => Bool)).symm (a,x)) := by
  intro x y h j
  simp only [Equiv.piSplitAt_symm_apply]
  split
  · exact le_rfl
  · exact h _

omit [Fintype ι] in
private theorem cut_le (i : ι) (x : {j : ι // j ≠ i} → Bool) :
    (Equiv.piSplitAt i (fun _ => Bool)).symm (false,x) ≤
    (Equiv.piSplitAt i (fun _ => Bool)).symm (true,x) := by
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [Equiv.piSplitAt_symm_apply,h]

include ev

private theorem avg_cut (i : ι) {A : (({j : ι // j ≠ i} → Bool) → ℝ) → ℝ}
    (av : ∀ h, A h = (∑ x, h x) / (2:ℝ)^Fintype.card {j : ι // j ≠ i}) (f : (ι → Bool) → ℝ) :
    let P := (Equiv.piSplitAt i (fun _ => Bool)).symm
    E f = (A (fun x => f (P (false,x))) + A (fun x => f (P (true,x)))) / 2 := by
  intro P
  have eq := Equiv.sum_comp P f
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at eq
  have c : Fintype.card ι = Fintype.card {j : ι // j ≠ i} + 1 := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
    omega
  rw [ev,av,av,← eq,c,pow_succ]
  ring

end

/-- A supermodular kernel is largest in mean on the diagonal.
The index and the other argument need not play symmetric roles. -/
private theorem super_diag_aux (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι < n →
    ∀ {E : ((ι → Bool) → ℝ) → ℝ}, (∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι) →
    ∀ (T : (ι → Bool) → (ι → Bool) → ℝ)
    (_rect : ∀ x x' y y', x ≤ x' → y ≤ y' → T x y' + T x' y ≤ T x y + T x' y'),
    E (fun i => E (T i)) ≤ E (fun i => T i i) := by
  classical
  induction n with
  | zero =>
    intro ι _ _ h
    omega
  | succ n ih =>
    intro ι _ _ hn E ev T rect
    cases isEmpty_or_nonempty ι with
    | inl e =>
      have f (y : ι → Bool) : E (T y) = T y y := by
        have h : T y = fun _ => T y y := funext fun z => congrArg (T y) (Subsingleton.elim z y)
        exact (congrArg E h).trans (avg_const ev _)
      simp only [f,le_refl]
    | inr e =>
      obtain ⟨i⟩ := e
      let I := {j : ι // j ≠ i}
      let A := fun h : (I → Bool) → ℝ => (∑ x, h x) / (2:ℝ)^Fintype.card I
      have av (h) : A h = (∑ x, h x) / (2:ℝ)^Fintype.card I := rfl
      let q := fun a (x : I → Bool) => (Equiv.piSplitAt i (fun _ => Bool)).symm (a,x)
      have small : Fintype.card I < n := by
        have hx : Fintype.card I < Fintype.card ι :=
          Fintype.card_subtype_lt (x:=i) (by simp)
        omega
      have step (a : Bool) :
          A (fun x => A (fun y => T (q a x) (q a y))) ≤ A (fun x => T (q a x) (q a x)) :=
        ih I small av (fun x y => T (q a x) (q a y)) (fun x u y v h k =>
          rect _ _ _ _ (cut_mono i a h) (cut_mono i a k))
      have split (x) : E (T x) =
          (A (fun y => T x (q false y)) + A (fun y => T x (q true y))) * (1/2) := by
        rw [avg_cut ev i av]
        dsimp [q]
        ring
      have sum := avg_le av (fun x => avg_le av (fun y =>
        rect _ _ _ _ (cut_le i x) (cut_le i y)))
      change A (fun x => A (fun y => T (q false x) (q true y) + T (q true x) (q false y))) ≤
        A (fun x => A (fun y => T (q false x) (q false y) + T (q true x) (q true y))) at sum
      simp_rw [avg_add av] at sum
      have ec (f) : E f = (A (fun x => f (q false x)) + A (fun x => f (q true x))) / 2 :=
        avg_cut ev i av f
      rw [ec,ec (fun i => T i i)]
      simp_rw [split,avg_times av,avg_add av]
      linarith [step true,step false]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

include ev

/-- A transport on comparable pairs is sufficient. Each row uses
at most one unit of the first residual and each column at most one
unit of the second residual. Only b, m and C enter the transport test. -/
theorem comparable_transport {d b v m : (ι → Bool) → ℝ} {T : (ι → Bool) → (ι → Bool) → ℝ}
    {C : ℝ} (ad : Antitone d) (av : Antitone v)
    (hU : ∀ i j, v i * b j ≤ T i j) (hV : ∀ i j, d i * m j ≤ T i j)
    (rect : ∀ i i' j j', i ≤ i' → j ≤ j' → T i j' + T i' j ≤ T i j + T i' j')
    (trans :
    ∃ W : (ι → Bool) → (ι → Bool) → ℝ,
    (∀ i j, 0 ≤ W i j) ∧
    (∀ i j, ¬ i ≤ j → W i j = 0) ∧
    (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
    (∀ f : (ι → Bool) → ℝ, Antitone f →
      E f * E m + C * E (fun i => f i * b i) ≤
        E (fun i => f i * m i) + C * E f * E b +
        E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
    (∀ f : (ι → Bool) → ℝ, Antitone f →
      E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
        E (fun i => f i * b i))) :
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C := by
  obtain ⟨W,nn,supp,row,col,enough,cost⟩ := trans
  let P := fun i => T i i - v i * b i
  let Q := fun i => T i i - d i * m i
  have np (i) : 0 ≤ P i := sub_nonneg.mpr (hU i i)
  have nq (j) : 0 ≤ Q j := sub_nonneg.mpr (hV j j)
  have pt (i j) : W i j * ((d i - d j) * m j) - W i j * ((v i - v j) * b i) ≤
      W i j * P i + W i j * Q j := by
    by_cases e : i ≤ j
    · rw [← mul_sub,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (nn i j)
      unfold P Q
      linarith only [rect i j i j e e,hV i j,hU j i]
    · simp only [supp i j e,zero_mul,sub_zero,add_zero,le_refl]
  have r := avg_le ev fun i => avg_le ev fun j => pt i j
  simp only [avg_sub ev,avg_add ev] at r
  have up : E (fun i => E (fun j => W i j * P i)) ≤ E P := by
    refine avg_le ev fun i => ?_
    rw [avg_times ev]
    exact mul_le_of_le_one_left (np i) (row i)
  have down : E (fun i => E (fun j => W i j * Q j)) ≤ E Q := by
    rw [avg_flip ev (fun i j => W i j * Q j)]
    refine avg_le ev fun j => ?_
    rw [avg_times ev]
    exact mul_le_of_le_one_left (nq j) (col j)
  unfold P at up
  unfold Q at down
  rw [avg_sub ev] at up down
  linarith only [enough d ad,cost v av,r,up,down]
end

/-- Descend to a smaller face whenever the missing split term
is nonnegative. The two remaining tasks concern only a single block. -/
private theorem matrix (one : H1) (many : H2) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι < n →
    let X := ι → Bool
    let E := fun f : X → ℝ => (∑ x, f x) / (2:ℝ)^Fintype.card ι
    ∀ (d b v m : X → ℝ) (T : X → X → ℝ) (C : ℝ),
    0 ≤ C → (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ b i) →
    (∀ i, C * d i ≤ v i) → (∀ i, C * b i ≤ m i) →
    Antitone d → Antitone b → Antitone v → Antitone m →
    Antitone T → (∀ i, Antitone (T i)) →
    (∀ i j, v i * b j ≤ T i j) → (∀ i j, d i * m j ≤ T i j) →
    (∀ i i' j j', i ≤ i' → j ≤ j' → T i j' + T i' j ≤ T i j + T i' j') →
    (∀ i i' j, i ≤ i' → T i' j - v i' * b j ≤ T i j - v i * b j) →
    (∀ i j j', j ≤ j' → T i j' - d i * m j' ≤ T i j - d i * m j) →
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C := by
  classical
  induction n with
  | zero =>
    intro ι _ _ h
    omega
  | succ n ih =>
    intro ι _ _ hn X E d b v m T C hc hd hb hl hk ad ab av am at₁ at₂ hU hV rect rU rV
    have ev (h) : E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι := rfl
    by_cases trans :
      ∃ W : X → X → ℝ,
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i j, ¬ i ≤ j → W i j = 0) ∧
      (∀ i, E (W i) ≤ 1) ∧ (∀ j, E (fun i => W i j) ≤ 1) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E m + C * E (fun i => f i * b i) ≤
          E (fun i => f i * m i) + C * E f * E b +
          E (fun i => E (fun j => W i j * ((f i - f j) * m j)))) ∧
      (∀ f : X → ℝ, Antitone f →
        E f * E b + E (fun i => E (fun j => W i j * ((f i - f j) * b i))) ≤
          E (fun i => f i * b i))
    case pos => exact comparable_transport ev ad av hU hV rect trans
    have diag := super_diag_aux (n+1) ι hn ev T rect
    by_cases rev : ∃ i j, d j < d i ∧ v j - C*d j < v i - C*d i ∧
              b i < b j ∧ m i - C*b i < m j - C*b j
    case neg => exact pair_bound ev hd hl hU hV diag rev
    let L := fun i => Real.sqrt (d i * (v i - C*d i))
    let K := fun i => Real.sqrt (b i * (m i - C*b i))
    by_cases hG : E (fun i => L i * K i) < E L * E K
    case neg => exact geometric_bound ev hd hb hl hk hU hV diag (le_of_not_gt hG)
    let D := fun (i : ι) (f : X → ℝ) =>
      let A := fun h : ({j : ι // j ≠ i} → Bool) → ℝ =>
        (∑ x, h x) / (2:ℝ)^Fintype.card {j : ι // j ≠ i}
      let q := (Equiv.piSplitAt i (fun _ => Bool)).symm
      A (fun x => f (q (false,x))) - A (fun x => f (q (true,x)))
    by_cases bad : ∀ i, D i d * D i m + D i v * D i b < C * D i d * D i b
    · rcases le_or_gt (Fintype.card ι) 2 with sm|lg
      · exact (trans (one ι sm b m C hc hb hk ab am)).elim
      · exact many ι lg d b v m T C hc hd hb hl hk ad ab av am at₁ at₂ hU hV rect rU rV trans rev hG bad
    push Not at bad
    obtain ⟨i,h⟩ := bad
    let I := {j : ι // j ≠ i}
    let A := fun h : (I → Bool) → ℝ => (∑ x, h x) / (2:ℝ)^Fintype.card I
    have av' (h) : A h = (∑ x, h x) / (2:ℝ)^Fintype.card I := rfl
    let q := fun a (x : I → Bool) => (Equiv.piSplitAt i (fun _ => Bool)).symm (a,x)
    have small : Fintype.card I < n := by
      have hx : Fintype.card I < Fintype.card ι :=
        Fintype.card_subtype_lt (x:=i) (by simp)
      omega
    let M := fun (a : Bool) (f : X → ℝ) => A (fun x => f (q a x))
    have step (a : Bool) :
        M a d * M a m + M a v * M a b + C * M a (fun j => d j * b j) ≤
          2 * M a (fun j => T j j) + M a d * M a b * C := by
      have mo : Monotone (q a) := cut_mono i a
      exact ih I small (fun x => d (q a x)) (fun x => b (q a x))
        (fun x => v (q a x)) (fun x => m (q a x)) (fun x y => T (q a x) (q a y))
        C hc (fun x => hd _) (fun x => hb _) (fun x => hl _) (fun x => hk _)
        (fun _ _ h => ad (mo h)) (fun _ _ h => ab (mo h))
        (fun _ _ h => av (mo h)) (fun _ _ h => am (mo h))
        (fun _ _ h y => at₁ (mo h) _) (fun x _ _ h => at₂ _ (mo h))
        (fun x y => hU _ _) (fun x y => hV _ _)
        (fun x y z t p r => rect _ _ _ _ (mo p) (mo r))
        (fun x y z p => rU _ _ _ (mo p)) (fun x y z p => rV _ _ _ (mo p))
    have ec (f) : E f = (M false f + M true f) / 2 := avg_cut ev i av' f
    have dc (f) : D i f = M false f - M true f := rfl
    simp only [ec]
    simp only [dc] at h
    linarith only [step false,step true,h]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

include ev

/-- The three edges of the triangle use independent Boolean blocks.
After averaging out two blocks the only substantial table is T.
Its row and column residuals are monotone in opposite indices. -/
private theorem triangle (one : H1) (many : H2)
    (f g h : (ι → Bool) → (ι → Bool) → ℝ)
    (nf : ∀ x y, 0 ≤ f x y) (ng : ∀ x z, 0 ≤ g x z) (nh : ∀ y z, 0 ≤ h y z)
    (af : Antitone f) (af' : ∀ x, Antitone (f x))
    (ag : Antitone g) (ag' : ∀ x, Antitone (g x))
    (ah : Antitone h) (ah' : ∀ y, Antitone (h y)) :
    let c := fun y => E (h y)
    let C := E c
    let d := fun i => E (f i)
    let b := fun j => E (g j)
    let Q := fun j y => E (fun z => g j z * h y z)
    let v := fun i => E (fun y => f i y * c y)
    let m := fun j => E (Q j)
    let T := fun i j => E (fun y => f i y * Q j y)
    E d * E m + E v * E b + C * E (fun i => d i * b i) ≤
      2 * E (fun i => T i i) + E d * E b * C := by
  intro c C d b Q v m T
  have nc (y) : 0 ≤ c y := avg_nn ev (nh y)
  have ac : Antitone c := fun _ _ h => avg_le ev (ah h)
  have hc : 0 ≤ C := avg_nn ev nc
  have hd (i) : 0 ≤ d i := avg_nn ev (nf i)
  have hb (j) : 0 ≤ b j := avg_nn ev (ng j)
  have ad : Antitone d := fun _ _ h => avg_le ev (af h)
  have ab : Antitone b := fun _ _ h => avg_le ev (ag h)
  have nq (j y) : 0 ≤ Q j y :=
    avg_nn ev fun z => mul_nonneg (ng j z) (nh y z)
  have aq : Antitone Q := fun _ _ p y =>
    avg_le ev fun z => mul_le_mul_of_nonneg_right (ag p z) (nh y z)
  have aq' (j) : Antitone (Q j) := fun _ _ p =>
    avg_le ev fun z => mul_le_mul_of_nonneg_left (ah p z) (ng j z)
  have cq (j y) : b j * c y ≤ Q j y :=
    harris ev _ _ (ng j) (nh y) (ag' j) (ah' y)
  have hl (i) : C * d i ≤ v i := by
    rw [mul_comm]
    exact harris ev _ _ (nf i) nc (af' i) ac
  have hk (j) : C * b j ≤ m j := by
    rw [mul_comm]
    exact (avg_mul ev (b j) c).symm.le.trans (avg_le ev (cq j))
  have av : Antitone v := fun _ _ p =>
    avg_le ev fun y => mul_le_mul_of_nonneg_right (af p y) (nc y)
  have am : Antitone m := fun _ _ p => avg_le ev (aq p)
  have at₁ : Antitone T := fun _ _ p j =>
    avg_le ev fun y => mul_le_mul_of_nonneg_right (af p y) (nq j y)
  have at₂ (i) : Antitone (T i) := fun _ _ p =>
    avg_le ev fun y => mul_le_mul_of_nonneg_left (aq p y) (nf i y)
  have hU (i j) : v i * b j ≤ T i j := by
    unfold v T
    rw [← avg_times ev]
    refine avg_le ev fun y => ?_
    rw [mul_assoc,mul_comm (c y)]
    exact mul_le_mul_of_nonneg_left (cq j y) (nf i y)
  have hV (i j) : d i * m j ≤ T i j :=
    harris ev _ _ (nf i) (nq j) (af' i) (aq' j)
  have rect (i i' j j') (p : i ≤ i') (r : j ≤ j') :
      T i j' + T i' j ≤ T i j + T i' j' := by
    unfold T
    rw [← avg_add ev,← avg_add ev]
    refine avg_le ev fun y => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (af p y)) (sub_nonneg.mpr (aq r y))]
  have rU (i i' j) (p : i ≤ i') : T i' j - v i' * b j ≤ T i j - v i * b j := by
    unfold T v
    simp only [← avg_times ev,← avg_sub ev]
    refine avg_le ev fun y => ?_
    linarith only [mul_nonneg (sub_nonneg.mpr (af p y)) (sub_nonneg.mpr (cq j y))]
  have rV (i j j') (p : j ≤ j') : T i j' - d i * m j' ≤ T i j - d i * m j := by
    have a : Antitone (fun y => Q j y - Q j' y) := by
      intro x y r
      simp only [Q,← avg_sub ev]
      refine avg_le ev fun z => ?_
      linarith only [mul_nonneg (sub_nonneg.mpr (ag p z)) (sub_nonneg.mpr (ah r z))]
    have bnd := harris ev (f i) (fun y => Q j y - Q j' y) (nf i)
      (fun y => sub_nonneg.mpr (aq p y)) (af' i) a
    simp only [mul_sub,avg_sub ev] at bnd
    unfold d m T
    linarith only [bnd]
  simp only [ev]
  exact matrix one many (Fintype.card ι+1) ι (Nat.lt_succ_self _) d b v m T C
    hc hd hb hl hk ad ab av am at₁ at₂ hU hV rect rU rV
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ((ι → Bool) → ℝ) → ℝ}
  (ev : ∀ h, E h = (∑ x, h x) / (2:ℝ)^Fintype.card ι)

include ev

/-- Use three independent full cubes and ignore redundant coordinates.
Masks u and v route each physical bit to just one of the three cubes. -/
private theorem separate (one : H1) (many : H2)
    {A : Type} [DecidableEq A] (S T U : Finset A) (F : Finset A → (ι → Bool) → ℝ)
    (nonneg : ∀ V x, 0 ≤ F V x) (anti : ∀ V, Antitone (F V))
    (union : ∀ V W x, F (V ∪ W) x = F V x * F W x)
    (u v : ι → Bool)
    (eS : ∀ x y, (∀ i, u i = true ∨ v i = true → x i = y i) → F S x = F S y)
    (eT : ∀ x y, (∀ i, u i = true ∨ v i = false → x i = y i) → F T x = F T y)
    (eU : ∀ x y, (∀ i, u i = false → x i = y i) → F U x = F U y) :
    E (F (S ∪ T)) * E (F U) + E (F (U ∪ S)) * E (F T) + E (F (T ∪ U)) * E (F S) ≤
      2 * E (F (S ∪ (T ∪ U))) + E (F S) * E (F T) * E (F U) := by
  let M := fun (a x y : ι → Bool) (i : ι) => if a i then x i else y i
  have row (a : ι → Bool) (x y i) : M a x y i = if a i then x i else y i := rfl
  let p := fun x y z => M u x (M v y z)
  let f := fun x y => F S (M u x y)
  let g := fun x z => F T (M u x z)
  let h := fun y z => F U (M v y z)
  have s (x y z) : F S (p x y z) = f x y := by
    refine eS _ _ fun i hi => ?_
    rcases hi with a|a <;> simp [p,M,a]
  have t (x y z) : F T (p x y z) = g x z := by
    refine eT _ _ fun i hi => ?_
    rcases hi with a|a <;> simp [p,M,a]
  have r (x y z) : F U (p x y z) = h y z := by
    refine eU _ _ fun i a => ?_
    simp [p,M,a]
  have avg (V) : E (F V) = E (fun x => E (fun y => E (fun z => F V (p x y z)))) := by
    have inner (x) :
        E (fun y => E (fun z => F V (p x y z))) = E (fun y => F V (M u x y)) :=
      mix_avg ev (row v) (fun y => F V (M u x y))
    simp only [inner,mix_avg ev (row u)]
  have hl (V a) : Antitone (fun x y => F V (M a x y)) :=
    fun _ _ w y => anti V (mix_left (row a) y w)
  have hr (V a x) : Antitone (fun y => F V (M a x y)) :=
    fun _ _ w => anti V (mix_right (row a) x w)
  have b := triangle ev one many f g h
    (fun _ _ => nonneg _ _) (fun _ _ => nonneg _ _) (fun _ _ => nonneg _ _)
    (hl S u) (hr S u) (hl T u) (hr T u) (hl U v) (hr U v)
  dsimp only at b
  rw [union_comm U S]
  simp only [avg,union,s,t,r,avg_const ev,avg_mul ev,avg_times ev]
  linarith only [b]
end

section
variable {A I : Type} [DecidableEq A] [Fintype I] [DecidableEq I]

open Classical in
/-- Expand a column of multiplicity w i into w i independent bits.
Each avoided row must have a surviving zero. -/
private theorem weighted_count (P : I → Finset A) (w : I → ℕ) (V : Finset A) :
    let D := Σ i, Fin (w i)
    let ok := fun (a : A) (x : D → Bool) => ∃ j : D, a ∈ P j.1 ∧ x j = false
    (#(univ.filter fun x => ∀ a ∈ V, ok a x) : ℤ) =
      ∑ J ∈ V.powerset, (-1:ℤ)^J.card *
        2^(∑ i, if Disjoint (P i) J then w i else 0) := by
  classical
  intro D ok
  have same (J : Finset A) :
      #(univ.filter fun x => ∀ a ∈ J, ¬ ok a x) =
        2^(∑ i, if Disjoint (P i) J then w i else 0) := by
    let opts := fun j : D => if Disjoint (P j.1) J then (univ : Finset Bool) else {true}
    have he : (univ.filter fun x => ∀ a ∈ J, ¬ ok a x) = Fintype.piFinset opts := by
      ext x
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h j
        by_cases e : Disjoint (P j.1) J
        · simp [opts,e]
        · have r : x j = true := by
            obtain ⟨a,ha,hj⟩ := not_disjoint_iff.mp e
            cases hx : x j
            · exact (h a hj ⟨j, ha, hx⟩).elim
            · rfl
          simp [opts,e,r]
      · rintro h a ha ⟨j,hj,eq⟩
        have e := not_disjoint_iff.mpr (show ∃ z, z ∈ P j.1 ∧ z ∈ J from ⟨a,hj,ha⟩)
        have xj := h j
        simp [opts,e,eq] at xj
    rw [he,Fintype.card_piFinset]
    change (∏ j : Σ i, Fin (w i), #(opts j)) = _
    rw [Fintype.prod_sigma, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : Disjoint (P i) J <;> simp [opts,h]
  have point (x : D → Bool) :
      (if ∀ a ∈ V, ok a x then (1:ℤ) else 0) =
        ∑ J ∈ V.powerset, if ∀ a ∈ J, ¬ ok a x then (-1:ℤ)^J.card else 0 := by
    let missed := V.filter fun a => ¬ ok a x
    have eq : (V.powerset.filter fun J => ∀ a ∈ J, ¬ ok a x) = missed.powerset := by
      ext J
      simp only [mem_filter,mem_powerset,subset_iff,missed]
      grind
    have ze : missed = ∅ ↔ ∀ a ∈ V, ok a x := by
      rw [← not_nonempty_iff_eq_empty]
      simp [missed, Finset.Nonempty]
    rw [← sum_filter,eq,sum_powerset_neg_one_pow_card]
    simp only [ze]
  calc
    _ = ∑ x : D → Bool, if ∀ a ∈ V, ok a x then (1:ℤ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      simp_rw [point]
      rw [sum_comm]
      refine sum_congr rfl fun J _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,same,mul_comm]
      push_cast
      rfl
end

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1.H1 := by
  classical
  intro one many A I _ _ S T U P _ _ _ _ _ _ _ _ _ _ ht w _ _ n N
  let D := Σ i, Fin (w i)
  let ok := fun (a : A) (x : D → Bool) => ∃ j : D, a ∈ P j.1 ∧ x j = false
  let F := fun (V : Finset A) (x : D → Bool) => if ∀ a ∈ V, ok a x then (1:ℝ) else 0
  let E := fun h : (D → Bool) → ℝ => (∑ x, h x) / (2:ℝ)^Fintype.card D
  have ev (h) : E h = (∑ x, h x) / (2:ℝ)^Fintype.card D := rfl
  have NN : (N:ℝ) = (2:ℝ)^Fintype.card D := by
    simp [D,N,Fintype.card_sigma]
  have val (V) : E (F V) = (n V:ℝ) / N := by
    have cnt : (#(univ.filter fun x => ∀ a ∈ V, ok a x) : ℤ) = n V :=
      weighted_count P w V
    rw [ev,NN,← cnt]
    unfold F
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    push_cast
    rfl
  have nonneg (V x) : 0 ≤ F V x := by
    unfold F
    split <;> simp
  have anti (V) : Antitone (F V) := by
    intro x y h
    have good : (∀ a ∈ V, ok a y) → ∀ a ∈ V, ok a x := by
      intro aok a ha
      obtain ⟨j,aj,hj⟩ := aok a ha
      have lt := h j
      exact ⟨j,aj,by rw [hj] at lt; exact le_antisymm lt bot_le⟩
    unfold F
    split_ifs <;> norm_num
    tauto
  have union (V W x) : F (V ∪ W) x = F V x * F W x := by
    simp only [F,forall_mem_union]
    split_ifs <;> norm_num <;> tauto
  let seen := fun (V : Finset A) (i : I) => ∃ a ∈ V, a ∈ P i
  have agree (V : Finset A) (x y : D → Bool) (h : ∀ j : D, seen V j.1 → x j = y j) :
      F V x = F V y := by
    have iff' (a) (ha : a ∈ V) : ok a x ↔ ok a y := by
      constructor
      · rintro ⟨j,aj,hj⟩
        exact ⟨j,aj,(h j ⟨a,ha,aj⟩).symm.trans hj⟩
      · rintro ⟨j,aj,hj⟩
        exact ⟨j,aj,(h j ⟨a,ha,aj⟩).trans hj⟩
    have e : (∀ a ∈ V, ok a x) ↔ ∀ a ∈ V, ok a y := by
      exact ⟨fun k a ha => (iff' a ha).mp (k a ha),fun k a ha => (iff' a ha).mpr (k a ha)⟩
    simp only [F,e]
  let u := fun j : D => decide (¬seen U j.1)
  let v := fun j : D => decide (¬seen T j.1)
  have eS (x y : D → Bool) (h : ∀ j, u j = true ∨ v j = true → x j = y j) :
      F S x = F S y := by
    refine agree _ _ _ fun j hj => h j ?_
    simp only [u,v,decide_eq_true_eq]
    exact or_iff_not_imp_left.mpr fun hu ht' => ht ⟨j.1,hj,ht',not_not.mp hu⟩
  have eT (x y : D → Bool) (h : ∀ j, u j = true ∨ v j = false → x j = y j) :
      F T x = F T y := by
    refine agree _ _ _ fun j hj => h j (Or.inr ?_)
    simp [v,hj]
  have eU (x y : D → Bool) (h : ∀ j, u j = false → x j = y j) :
      F U x = F U y := by
    refine agree _ _ _ fun j hj => h j ?_
    simp [u,hj]
  have result := separate ev one many S T U F nonneg anti union u v eS eT eU
  simp only [val] at result
  have npos : 0 < (N:ℝ) := by rw [NN]; positivity
  field_simp at result
  have goal : (N:ℝ) * ((n (S ∪ T):ℝ) * n U + (n (U ∪ S):ℝ) * n T + (n (T ∪ U):ℝ) * n S) ≤
      2 * (N:ℝ)^2 * n (S ∪ (T ∪ U)) + (n S:ℝ) * n T * n U := by
    linarith only [result]
  exact_mod_cast goal

end OMA.R_arxiv_2107_09838_R1_H1_R2_H2_R1_H2_R1_H1_R1
