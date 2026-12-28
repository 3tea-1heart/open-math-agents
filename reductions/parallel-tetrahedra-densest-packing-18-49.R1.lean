import OMAStatements.S_parallel_tetrahedra_densest_packing_18_49
import Mathlib

/-!
# Sliding windows and finite grids for translative tetrahedron packings

The tetrahedron has vertices at the four even-parity corners of
[-1,1]^3. Each corner v gives the barycentric coordinate
(1 + v · p)/4. The resulting separation rule describes the
cuboctahedral difference body (cf. Zong, arXiv:1208.0420).

For each positive integer n, scale the centers in a cube of side n by
2n+2 and round down. Pairwise separation persists at scale 2n. A
finite occupancy estimate on this grid controls every translated
window. Integrating over window positions then bounds the number of
centers in a large ball. No periodicity or countability assumption on
the full translation set is needed.

The remaining arithmetic estimate has a geometric interpretation.
At grid spacing 1/(2n), centers in a box of side n+1 can be repeated
with period n+3 in each direction. The two-unit buffer is enough
because the tetrahedron lies in [-1,1]^3. The target density and the
volume 8/3 give the count per unit volume (18/49)/(8/3) = 27/196.
This motivates H2. Its proof is still required for n ≥ 2. At n = 1
the optimal integer count is eight, checked in both directions below.
-/

-- Credit: @remuonageru

namespace OMA.R_parallel_tetrahedra_densest_packing_18_49_R1

open OMA.S_parallel_tetrahedra_densest_packing_18_49
open MeasureTheory Filter
open scoped ENNReal Topology

/-- Nonnegative barycentric coordinates exhibit membership in the hull. -/
private lemma mem_of_sign (p : E3)
    (h₀ : 0 < 1 + p 0 + p 1 + p 2) (h₁ : 0 < 1 + p 0 - p 1 - p 2)
    (h₂ : 0 < 1 - p 0 + p 1 - p 2) (h₃ : 0 < 1 - p 0 - p 1 + p 2) :
    p ∈ tetrahedron := by
  let v : Fin 4 → E3 := ![!₂[1,1,1], !₂[1,-1,-1], !₂[-1,1,-1], !₂[-1,-1,1]]
  let w : Fin 4 → ℝ := ![(1 + p 0 + p 1 + p 2)/4, (1 + p 0 - p 1 - p 2)/4,
    (1 - p 0 + p 1 - p 2)/4, (1 - p 0 - p 1 + p 2)/4]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i <;> simp [w] <;> linarith
  have hs : ∑ i, w i = 1 := by simp [Fin.sum_univ_four, w]; ring
  have hv : ∀ i ∈ Finset.univ, v i ∈ tetrahedron := by
    intro i _
    apply subset_convexHull ℝ _
    fin_cases i <;> simp [v]
  have hp : ∑ i, w i • v i = p := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_four, v, w, PiLp.smul_apply] <;> ring
  rw [← hp]
  exact (convex_convexHull ℝ _).sum_mem hw hs hv

private lemma interior_of_sign (p x : E3)
    (h₀ : 0 < 1 + (p-x) 0 + (p-x) 1 + (p-x) 2)
    (h₁ : 0 < 1 + (p-x) 0 - (p-x) 1 - (p-x) 2)
    (h₂ : 0 < 1 - (p-x) 0 + (p-x) 1 - (p-x) 2)
    (h₃ : 0 < 1 - (p-x) 0 - (p-x) 1 + (p-x) 2) :
    p ∈ interior ((fun u => u + x) '' tetrahedron) := by
  have ev (f : E3 → ℝ) (hf : Continuous f) (h : 0 < f p) : ∀ᶠ q in 𝓝 p, 0 < f q :=
    (hf.tendsto p).eventually (lt_mem_nhds h)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ev (fun q => 1 + (q-x) 0 + (q-x) 1 + (q-x) 2) (by fun_prop) h₀,
    ev (fun q => 1 + (q-x) 0 - (q-x) 1 - (q-x) 2) (by fun_prop) h₁,
    ev (fun q => 1 - (q-x) 0 + (q-x) 1 - (q-x) 2) (by fun_prop) h₂,
    ev (fun q => 1 - (q-x) 0 - (q-x) 1 + (q-x) 2) (by fun_prop) h₃] with q e₀ e₁ e₂ e₃
  exact ⟨q - x, mem_of_sign _ e₀ e₁ e₂ e₃, sub_add_cancel q x⟩

/-- A strict violation of the signed gap constructs a point in the
interiors of both translates. Equality allows boundary contact. -/
lemma signed_gap {X : Set E3} (h : IsTranslativePacking X) {x y : E3}
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
    let a := x 0 - y 0
    let b := x 1 - y 1
    let c := x 2 - y 2
    8 ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c| := by
  let a := x 0 - y 0
  let b := x 1 - y 1
  let c := x 2 - y 2
  let r := a+b+c
  let s := a-b-c
  let t := -a+b-c
  let u := -a-b+c
  -- Add the absolute signed displacements, weighted by the four
  -- corners and divided by eight, to the midpoint of the centers.
  let p : E3 := !₂[(x 0+y 0)/2 + (|r|+|s|-|t|-|u|)/8,
    (x 1+y 1)/2 + (|r|-|s|+|t|-|u|)/8, (x 2+y 2)/2 + (|r|-|s|-|t|+|u|)/8]
  change 8 ≤ |r| + |s| + |t| + |u|
  by_contra! hgap
  refine (Set.disjoint_left.mp (h x hx y hy hne)) (a := p) ?_ ?_
  · apply interior_of_sign <;> simp [p]
    · have hr := le_abs_self r; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := le_abs_self s; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := le_abs_self t; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := le_abs_self u; dsimp [r,s,t,u,a,b,c] at *; linarith
  · apply interior_of_sign <;> simp [p]
    · have hr := neg_le_abs r; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := neg_le_abs s; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := neg_le_abs t; dsimp [r,s,t,u,a,b,c] at *; linarith
    · have hr := neg_le_abs u; dsimp [r,s,t,u,a,b,c] at *; linarith

/-- Every point in the hull has nonnegative barycentric coordinates. -/
lemma barycentric_nonneg {u : E3} (hu : u ∈ tetrahedron) :
    0 ≤ 1+u 0+u 1+u 2 ∧ 0 ≤ 1+u 0-u 1-u 2 ∧
    0 ≤ 1-u 0+u 1-u 2 ∧ 0 ≤ 1-u 0-u 1+u 2 := by
  let D : Set E3 := {v | 0 ≤ 1+v 0+v 1+v 2 ∧ 0 ≤ 1+v 0-v 1-v 2 ∧
    0 ≤ 1-v 0+v 1-v 2 ∧ 0 ≤ 1-v 0-v 1+v 2}
  have hd : Convex ℝ D := by
    rintro x ⟨a,b,c,d⟩ y ⟨e,f,g,h⟩ s t hs ht hst
    simp only [D, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith only [mul_nonneg hs a, mul_nonneg ht e, hst]
    · linarith only [mul_nonneg hs b, mul_nonneg ht f, hst]
    · linarith only [mul_nonneg hs c, mul_nonneg ht g, hst]
    · linarith only [mul_nonneg hs d, mul_nonneg ht h, hst]
  refine convexHull_min ?_ hd hu
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [D] <;> norm_num

/-- A point of the interior can be dilated slightly from the center
while staying in the hull, so all four coordinates are positive. -/
private lemma signs_of_interior {p x : E3}
    (hp : p ∈ interior ((fun u => u + x) '' tetrahedron)) :
    0 < 1+(p-x) 0+(p-x) 1+(p-x) 2 ∧ 0 < 1+(p-x) 0-(p-x) 1-(p-x) 2 ∧
    0 < 1-(p-x) 0+(p-x) 1-(p-x) 2 ∧ 0 < 1-(p-x) 0-(p-x) 1+(p-x) 2 := by
  have hc : Continuous (fun t : ℝ => t • (p-x) + x) := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • (p-x) + x) (𝓝[>] 1) (𝓝 p) := by
    simpa using (hc.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t ∧ t • (p-x) + x ∈ (fun u => u + x) '' tetrahedron :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t from self_mem_nhdsWithin).and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hp))
  obtain ⟨t, hgt, v, hv, he⟩ := hev.exists
  have hv' := barycentric_nonneg hv
  rw [add_right_cancel he] at hv'
  simp only [PiLp.smul_apply, smul_eq_mul] at hv'
  have hpos : 0 < t := by linarith
  rcases hv' with ⟨a,b,c,d⟩
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply pos_of_mul_pos_right _ hpos.le; linarith

/-- The grid's signed separation condition is also sufficient for
non-overlap. Thus using this condition does not admit spurious pairs. -/
lemma packing_iff_gap (X : Set E3) :
    IsTranslativePacking X ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      let a := x 0 - y 0
      let b := x 1 - y 1
      let c := x 2 - y 2
      8 ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c| := by
  refine ⟨fun h _ hx _ hy hne => signed_gap h hx hy hne, ?_⟩
  intro h x hx y hy hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  have ha := signs_of_interior hp
  have hb := signs_of_interior hq
  simp only [PiLp.sub_apply] at ha hb
  rcases ha with ⟨a,b,c,d⟩
  rcases hb with ⟨e,f,g,k⟩
  have dif {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : |v-u| < u+v := by
    rw [abs_lt]
    constructor <;> linarith
  have h₀ := dif a e
  have h₁ := dif b f
  have h₂ := dif c g
  have h₃ := dif d k
  have hc := h x hx y hy hne
  dsimp only at hc
  ring_nf at h₀ h₁ h₂ h₃ hc
  linarith only [h₀, h₁, h₂, h₃, hc]

/-- At the first scale each axis splits into [0,2] and [3,4].
No two points in the same subcube meet the signed threshold 16. -/
lemma first_grid_upper (P : Finset (Fin 3 → ℤ))
    (hp : ∀ p ∈ P, ∀ j, 0 ≤ p j ∧ p j ≤ 4)
    (hs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      let a := p 0 - q 0
      let b := p 1 - q 1
      let c := p 2 - q 2
      16 ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c|) : P.card ≤ 8 := by
  let f := fun p : Fin 3 → ℤ => fun i => decide (p i ≤ 2)
  have hi : Set.InjOn f (P : Set (Fin 3 → ℤ)) := by
    intro p hu q hv h
    by_contra hne
    have hb (i : Fin 3) : -2 ≤ p i - q i ∧ p i - q i ≤ 2 := by
      have he : p i ≤ 2 ↔ q i ≤ 2 := by simpa [f] using congrFun h i
      have := hp p hu i
      have := hp q hv i
      omega
    have hgap := hs p hu q hv hne
    dsimp only at hgap
    have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb 2
    simp only [abs_eq_max_neg] at hgap
    omega
  rw [← Finset.card_image_of_injOn hi]
  simpa using Finset.card_le_univ (P.image f)

/-- The eight corners all pass the first test, including equality
cases in the signed gap. -/
lemma first_grid_lower :
    ∃ P : Finset (Fin 3 → ℤ), P.card = 8 ∧
      (∀ p ∈ P, ∀ j, 0 ≤ p j ∧ p j ≤ 4) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        let a := p 0 - q 0
        let b := p 1 - q 1
        let c := p 2 - q 2
        16 ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c|) := by
  refine ⟨(Finset.univ : Finset (Fin 3 → Bool)).image (fun p j => if p j then (4:ℤ) else 0), ?_⟩
  decide +kernel

/-- Each signed coordinate loses at most three units when all three
Cartesian components have errors bounded by one. -/
private lemma rounding_loss {a b c A B C : ℝ}
    (ha : |A-a| ≤ 1) (hb : |B-b| ≤ 1) (hc : |C-c| ≤ 1) :
    |A+B+C| + |A-B-C| + |-A+B-C| + |-A-B+C| ≤
      |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c| + 12 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  have h₀ : |A+B+C| ≤ |a+b+c| + 3 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a+b+c), neg_le_abs (a+b+c)]
  have h₁ : |A-B-C| ≤ |a-b-c| + 3 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (a-b-c), neg_le_abs (a-b-c)]
  have h₂ : |-A+B-C| ≤ |-a+b-c| + 3 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (-a+b-c), neg_le_abs (-a+b-c)]
  have h₃ : |-A-B+C| ≤ |-a-b+c| + 3 := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self (-a-b+c), neg_le_abs (-a-b+c)]
  linarith

private lemma floor_diff_bound (r a b t : ℝ) :
    |r*(a-b) - ((⌊r*(a-t)⌋ : ℝ) - (⌊r*(b-t)⌋ : ℝ))| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (r*(a-t)), Int.floor_le (r*(b-t)),
    Int.lt_floor_add_one (r*(a-t)), Int.lt_floor_add_one (r*(b-t))]

/-- The scaled integer grid retains enough separation for the test
at denominator 2n. The excess 2 in the scale pays for rounding. -/
private lemma grid_gap {X : Set E3} (h : IsTranslativePacking X) {x y : E3}
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (n : ℕ) (w : E3) :
    let p := fun i => ⌊(2 * (n : ℝ) + 2) * (x i - w i)⌋
    let q := fun i => ⌊(2 * (n : ℝ) + 2) * (y i - w i)⌋
    let a := p 0 - q 0
    let b := p 1 - q 1
    let c := p 2 - q 2
    16*(n : ℤ) ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c| := by
  let r := 2 * (n : ℝ) + 2
  have he := rounding_loss (floor_diff_bound r (x 0) (y 0) (w 0))
    (floor_diff_bound r (x 1) (y 1) (w 1)) (floor_diff_bound r (x 2) (y 2) (w 2))
  have hpos : 0 ≤ r := by unfold r; positivity
  have hp := mul_le_mul_of_nonneg_left (signed_gap h hx hy hne) hpos
  dsimp only at hp ⊢
  simp only [← mul_neg, ← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hpos] at he
  have hr : 16 * (n : ℝ) ≤ r * 8 - 12 := by unfold r; linarith
  have hh := hr.trans (sub_le_iff_le_add.mpr (hp.trans he))
  unfold r at hh
  exact_mod_cast hh

private lemma grid_inj {X : Set E3} (h : IsTranslativePacking X)
    {n : ℕ} (hn : 1 ≤ n) (w : E3) :
    Set.InjOn (fun x : E3 => fun i => ⌊(2 * (n : ℝ) + 2) * (x i - w i)⌋) X := by
  intro x hx y hy he
  by_contra hne
  have hc := grid_gap h hx hy hne n w
  have e₀ := congrFun he 0
  have e₁ := congrFun he 1
  have e₂ := congrFun he 2
  dsimp only at hc e₀ e₁ e₂
  simp [e₀, e₁, e₂] at hc
  omega

private lemma grid_mem {n : ℕ} {x w : E3}
    (h : ∀ j, 0 ≤ x j - w j ∧ x j - w j ≤ n) :
    (fun j => ⌊(2 * (n : ℝ) + 2) * (x j - w j)⌋) ∈
      Set.Icc (fun _ : Fin 3 => (0 : ℤ)) (fun _ => 2*(n : ℤ)*(n+1)) := by
  have hp : 0 ≤ 2 * (n : ℝ) + 2 := by positivity
  constructor
  · exact fun j => Int.floor_nonneg.mpr (mul_nonneg hp (h j).1)
  · intro j
    have ht := mul_le_mul_of_nonneg_left (h j).2 hp
    have hr := (Int.floor_le _).trans ht
    rw [show (2 * (n : ℝ) + 2) * n = 2*n*(n+1:ℝ) by ring] at hr
    dsimp only
    rw [← Int.cast_le (R := ℝ)]
    push_cast
    exact hr

/-- Ordinary Euclidean volume in the specified coordinates. -/
def H1 : Prop := volume tetrahedron ≤ ENNReal.ofReal (8/3)

/-- One finite integer optimization per remaining scale n ≥ 2. The threshold
16n is the signed gap at denominator 2n. The physical window has side
n+1, plus two units for a buffer between periodic copies. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Finset (Fin 3 → ℤ),
    (∀ p ∈ P, ∀ j, 0 ≤ p j ∧ p j ≤ 2*(n : ℤ)*(n+1)) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      let a := p 0 - q 0
      let b := p 1 - q 1
      let c := p 2 - q 2
      16*(n : ℤ) ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c|) →
    196 * P.card ≤ 27 * (n+3)^3

/-- Transfer the integer bound to any real cube of side n. -/
lemma window_bound (h₂ : H2) {n : ℕ} (hn : 1 ≤ n)
    {X : Set E3} (h : IsTranslativePacking X) (F : Finset E3)
    (hF : ∀ x ∈ F, x ∈ X) (w : E3)
    (hw : ∀ x ∈ F, ∀ j, 0 ≤ x j - w j ∧ x j - w j ≤ n) :
    196 * F.card ≤ 27 * (n+3)^3 := by
  let p := fun x : E3 => fun i => ⌊(2 * (n : ℝ) + 2) * (x i - w i)⌋
  have hi : Set.InjOn p (F : Set E3) := (grid_inj h hn w).mono hF
  rw [← Finset.card_image_of_injOn hi]
  have hb : ∀ u ∈ F.image p, ∀ j, 0 ≤ u j ∧ u j ≤ 2*(n : ℤ)*(n+1) := by
    intro u hu j
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hmem := grid_mem (hw x hx)
    exact ⟨hmem.1 j, hmem.2 j⟩
  have hs : ∀ u ∈ F.image p, ∀ v ∈ F.image p, u ≠ v →
      let a := u 0 - v 0
      let b := u 1 - v 1
      let c := u 2 - v 2
      16*(n : ℤ) ≤ |a+b+c| + |a-b-c| + |-a+b-c| + |-a-b+c| := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact grid_gap h (hF x hx) (hF y hy) (fun he => huv (congrArg p he)) n w
  rcases eq_or_lt_of_le hn with hn | hn
  · subst n
    norm_num only at hb hs ⊢
    have := first_grid_upper (F.image p) hb hs
    omega
  · exact h₂ n hn (F.image p) hb hs

/-- A bounded part of the translation set is finite, by injection into
one finite grid. This works for arbitrary sets of centers. -/
private lemma bounded_finite {X : Set E3} (h : IsTranslativePacking X) (R : ℝ) (hr : 0 < R) :
    {x ∈ X | ‖x‖ ≤ R}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R)
  have hn' : 1 ≤ n := by
    have hpos : (0 : ℝ) < n := by linarith
    exact_mod_cast hpos
  let w : E3 := WithLp.toLp 2 (fun _ : Fin 3 => -R)
  have hi := (grid_inj h hn' w).mono (show {x ∈ X | ‖x‖ ≤ R} ⊆ X from fun _ hx => hx.1)
  apply Set.Finite.of_finite_image _ hi
  apply (Set.finite_Icc (fun _ : Fin 3 => (0 : ℤ)) (fun _ => 2*(n : ℤ)*(n+1))).subset
  rintro _ ⟨x, ⟨hx, hxR⟩, rfl⟩
  apply grid_mem (n := n) (w := w) (x := x)
  intro j
  have hc : |x j| ≤ R := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x j).trans hxR
  obtain ⟨h₁, h₂⟩ := abs_le.mp hc
  change 0 ≤ x j - -R ∧ x j - -R ≤ n
  constructor <;> linarith

private lemma tet_radius {p : E3} (hp : p ∈ tetrahedron) : ‖p‖ ≤ 2 := by
  have h : tetrahedron ⊆ Metric.closedBall (0 : E3) 2 := by
    refine convexHull_min ?_ (convex_closedBall (0 : E3) 2)
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs : ‖u‖^2 = 3 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp <;> norm_num
    nlinarith
  simpa [Metric.mem_closedBall] using h hp

private lemma translate_volume (x : E3) (A : Set E3) :
    volume ((fun p => p + x) '' A) = volume A := by
  rw [show (fun p => p + x) '' A = (fun p => p + -x) ⁻¹' A by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hy
      exact ⟨y + -x, hy, by simp⟩]
  exact measure_preimage_add_right volume _ A

/-- A finite cover of the part inside the radius-R ball. -/
private lemma covered_volume (h₁ : H1) {X : Set E3} (h : IsTranslativePacking X)
    (R : ℝ) (hr : 0 < R) :
    ∃ F : Finset E3, (∀ x ∈ F, x ∈ X) ∧ (∀ x ∈ F, ‖x‖ ≤ R + 2) ∧
      volume (Metric.ball (0 : E3) R ∩ (⋃ x ∈ X, (fun p => p+x) '' tetrahedron)) ≤
        F.card * ENNReal.ofReal (8/3) := by
  let F := (bounded_finite h (R+2) (by linarith)).toFinset
  have hm (x) : x ∈ F ↔ x ∈ X ∧ ‖x‖ ≤ R+2 := by simp [F]
  refine ⟨F, fun x hx => ((hm x).mp hx).1, fun x hx => ((hm x).mp hx).2, ?_⟩
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le F
    (fun x => (fun p => p + x) '' tetrahedron)).trans ?_)
  · rintro q ⟨hq, hu⟩
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hxX, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
    have hq' : ‖p+x‖ < R := by simpa [Metric.mem_ball] using hq
    have hb : ‖x‖ ≤ R + 2 := by
      have ht := norm_sub_le (p+x) p
      rw [add_sub_cancel_left] at ht
      linarith [tet_radius hp]
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨(hm x).mpr ⟨hxX,hb⟩, p,hp,rfl⟩⟩
  · simp only [translate_volume, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_right h₁ _

/-- Sliding the cube over the centers and integrating over its possible
upper corners counts each center with exactly weight n^3. -/
lemma average_bound (h₂ : H2) {n : ℕ} (hn : 1 ≤ n)
    {X : Set E3} (h : IsTranslativePacking X) (R : ℝ)
    (F : Finset E3) (hF : ∀ x ∈ F, x ∈ X) (hR : ∀ x ∈ F, ‖x‖ ≤ R+2) :
    (F.card : ℝ≥0∞) * (n : ℝ≥0∞)^3 ≤
      ENNReal.ofReal (27*((n:ℝ)+3)^3/196) *
        volume (Metric.ball (0 : E3) (R+3+2*n)) := by
  classical
  let C : E3 → Set E3 := fun x => WithLp.ofLp ⁻¹'
    Set.Icc (fun i => x i) (fun i => x i + (n : ℝ))
  let B := Metric.ball (0 : E3) (R+3+2*n)
  let c := ENNReal.ofReal (27*((n:ℝ)+3)^3/196)
  have hC (x) : MeasurableSet (C x) :=
    (PiLp.volume_preserving_ofLp (Fin 3)).measurable measurableSet_Icc
  have hvol (x) : volume (C x) = (n : ℝ≥0∞)^3 := by
    unfold C
    rw [(PiLp.volume_preserving_ofLp _).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp
  have hsupport (x) (hx : x ∈ F) (y) (hy : y ∈ C x) : y ∈ B := by
    have hs (i) : ((y-x) i)^2 ≤ (n : ℝ)^2 := by
      have h₀ : x i ≤ y i := hy.1 i
      have h₁ : y i ≤ x i + (n : ℝ) := hy.2 i
      rw [PiLp.sub_apply]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have he : ‖y - x‖ ≤ 2 * (n : ℝ) := by
      have he' := EuclideanSpace.real_norm_sq_eq (y-x)
      rw [Fin.sum_univ_three] at he'
      nlinarith [hs 0, hs 1, hs 2, show (0:ℝ) ≤ n by positivity]
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    have hnorm := norm_add_le (y-x) x
    rw [sub_add_cancel] at hnorm
    linarith [hR x hx]
  have hpoint (y : E3) : (∑ x ∈ F, (C x).indicator (1 : E3 → ℝ≥0∞) y) ≤
      B.indicator (fun _ => c) y := by
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      let G := F.filter (fun x => y ∈ C x)
      let w : E3 := WithLp.toLp 2 (fun j => y j - n)
      have hr := window_bound h₂ hn h G
        (fun x hx => hF x (Finset.mem_filter.mp hx).1) w (by
          intro x hx j
          have hc := (Finset.mem_filter.mp hx).2
          have hl : x j ≤ y j := hc.1 j
          have hu : y j ≤ x j + (n : ℝ) := hc.2 j
          change 0 ≤ x j - (y j - n) ∧ x j - (y j - n) ≤ n
          constructor <;> linarith)
      have hc : (G.card : ℝ) ≤ 27*((n:ℝ)+3)^3/196 := by
        have he : (196 : ℝ)*G.card ≤ 27*((n:ℝ)+3)^3 := by exact_mod_cast hr
        linarith
      calc
        _ = (G.card : ℝ≥0∞) := by
          simp [G, Set.indicator]
        _ ≤ c := by simpa [c] using ENNReal.ofReal_le_ofReal hc
    · rw [Set.indicator_of_notMem hy, Finset.sum_eq_zero]
      intro x hx
      exact Set.indicator_of_notMem (fun hxy => hy (hsupport x hx y hxy)) _
  have hu := lintegral_mono (μ := volume) hpoint
  rw [lintegral_finsetSum F (f := fun x => (C x).indicator (1 : E3 → ℝ≥0∞))
      (fun x _ => measurable_const.indicator (hC x)),
    lintegral_indicator (show MeasurableSet B from measurableSet_ball), setLIntegral_const] at hu
  simpa only [lintegral_indicator_one (hC _), hvol, Finset.sum_const, nsmul_eq_mul] using hu

private lemma volume_ball {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball (0 : E3) R) =
    ENNReal.ofReal (R^3 * (Real.pi*4/3)) := by
  rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hR.le]

private lemma ball_count (h₂ : H2) {n : ℕ} (hn : 1 ≤ n)
    {X : Set E3} (h : IsTranslativePacking X) {R : ℝ} (hr : 0 < R)
    {F : Finset E3} (hF : ∀ x ∈ F, x ∈ X) (hR : ∀ x ∈ F, ‖x‖ ≤ R+2) :
    F.card * (n : ℝ)^3 ≤
      27*((n:ℝ)+3)^3/196 * ((R+3+2*n)^3 * (Real.pi*4/3)) := by
  have hbound := average_bound h₂ hn h R F hF hR
  rw [volume_ball (by positivity)] at hbound
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact hbound

/-- Only two boundary factors remain. One comes from the packing buffer
and rounding, and the other from the ball containing the swept windows. -/
lemma fraction_bound (h₁ : H1) (h₂ : H2) {n : ℕ} (hn : 1 ≤ n)
    {X : Set E3} (h : IsTranslativePacking X) {R : ℝ} (hr : 0 < R) :
    volume (Metric.ball (0 : E3) R ∩ (⋃ x ∈ X, (fun p => p+x) '' tetrahedron)) /
      volume (Metric.ball (0 : E3) R) ≤
        ENNReal.ofReal ((18/49) * (1+3/(n:ℝ))^3 * (1+(3+2*n)/R)^3) := by
  obtain ⟨F, hF, hR, hvol⟩ := covered_volume h₁ h R hr
  have hc := ball_count h₂ hn h hr hF hR
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hu : 0 < Real.pi * 4 / 3 := by positivity
  refine (ENNReal.div_le_div_right hvol _).trans ?_
  rw [volume_ball hr, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have haux : (F.card : ℝ) ≤
      (27*((n:ℝ)+3)^3/196 * ((R+3+2*n)^3 * (Real.pi*4/3))) / (n:ℝ)^3 :=
    (le_div_iff₀ (by positivity)).mpr hc
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right haux
      (by norm_num : (0 : ℝ) ≤ 8/3)) (by positivity)
    _ = _ := by field_simp; ring

/-- For each fixed window size, let the outer ball tend to all space. -/
lemma density_at_scale (h₁ : H1) (h₂ : H2) {X : Set E3}
    (h : IsTranslativePacking X) {n : ℕ} (hn : 1 ≤ n) :
    density (⋃ x ∈ X, (fun p => p+x) '' tetrahedron) ≤
        ENNReal.ofReal ((18/49) * (1+3/(n:ℝ))^3) := by
  let c := (18/49) * (1+3/(n:ℝ))^3
  have ht : Tendsto (fun R : ℝ => (3+2*(n:ℝ))/R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (3+2*(n:ℝ))
  have hf : Tendsto (fun R : ℝ => c * (1+(3+2*n)/R)^3) atTop (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)) |>.add ht).pow 3).const_mul c
  rw [show (18/49) * (1+3/(n:ℝ))^3 = c by rfl, ← (ENNReal.tendsto_ofReal hf).limsup_eq]
  unfold density
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact fraction_bound h₁ h₂ hn h hR

theorem main : H1 → H2 → type_of% @OMA.S_parallel_tetrahedra_densest_packing_18_49.main := by
  intro h₁ h₂ X h
  have ht : Tendsto (fun n : ℕ => 3/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul 3
  have hf : Tendsto (fun n : ℕ => (18/49) * (1+3/(n:ℝ))^3) atTop (𝓝 (18/49)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ)) |>.add ht).pow 3).const_mul (18/49)
  apply ge_of_tendsto (ENNReal.tendsto_ofReal hf)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact density_at_scale h₁ h₂ h hn

end OMA.R_parallel_tetrahedra_densest_packing_18_49_R1
