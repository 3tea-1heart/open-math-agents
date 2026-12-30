import OMAReductions.R_mo_3307_R1
import Mathlib

-- Reduction mo-3307.R1.H2.R2
-- Credit: @kumagi
-- Source: https://mathoverflow.net/questions/3307

/-!
# Finite integer incidence tests for the uniform-density Danzer problem

The board has side N². Every N by N window has at most K occupied
sites. Test the projections N² y − j x on column intervals [a,b],
for slopes j/N² between zero and one. H1 asks for a gap with a large
product of length and width, after removing one row at each edge.
For fixed K,B,N all tests and all candidate boards are finite.

The board is obtained by flooring both coordinates after dilation by N.
For a point and its rounded site the change in the scaled intercept
is the difference of two numbers in [0,1), so the two margins suffice.
There is no separation assumption and collisions are allowed.
H2 is the measure-preserving shear identity in coordinates.
The integer obstruction is a sufficient condition and remains open.
-/

namespace OMA.R_mo_3307_R1_H2_R2

open Metric MeasureTheory
open scoped BigOperators

/-- Finite board problem. The inequalities bounding the search window
keep the whole parallelogram inside the board. -/
def H1 : Prop :=
  ∀ K B : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ P : Finset (ℕ × ℕ),
    (∀ p ∈ P, p.1 < N^2 ∧ p.2 < N^2) →
    (∀ i k : ℕ, (P.filter fun p => i ≤ p.1 ∧ p.1 < i+N ∧ k ≤ p.2 ∧ p.2 < k+N).card ≤ K) →
    ∃ a b j u v : ℕ, a < b ∧ b < N^2 ∧ j ≤ N^2 ∧ u+2 < v ∧
      j*b + N^2*v < N^2*N^2 ∧ 4*B*N^2 ≤ (b-a)*(v-(u+2)) ∧
      ∀ p ∈ P, a ≤ p.1 → p.1 ≤ b →
        N^2*p.2 < j*p.1 + N^2*u ∨ j*p.1 + N^2*v < N^2*p.2

/-- Lebesgue measure in sheared coordinates. -/
def H2 : Prop :=
  ∀ s : ℝ, MeasurePreserving
    (fun x : EuclideanSpace ℝ (Fin 2) => ![x 0, x 1 - s*x 0]) volume volume


lemma in_ball {x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hx : ∀ i, y i ≤ x i ∧ x i < y i + r) : x ∈ ball y (2*r) := by
  rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, Real.sqrt_lt (by positivity) (by positivity)]
  have h (i : Fin 2) : (x i - y i)^2 < r^2 := by
    obtain ⟨h₁,h₂⟩ := hx i
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  nlinarith [h 0,h 1]

lemma cap {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hd : ∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R, (S ∩ ball x r).Finite ∧
      |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) :
    ∃ K : ℕ, ∀ y : EuclideanSpace ℝ (Fin 2), ∀ F : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ F, x ∈ S ∧ ∀ i, y i ≤ x i ∧ x i < y i + 1) → F.card ≤ K := by
  obtain ⟨R,hR⟩ := hd 1 one_pos
  let r := max R 2
  obtain ⟨K,hK⟩ := exists_nat_gt (2 * Real.pi * r ^ 2)
  refine ⟨K,fun y F hf => ?_⟩
  obtain ⟨hfin,hcount⟩ := hR y r (le_max_left _ _)
  have sub : (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S ∩ ball y r := by
    intro x hx
    obtain ⟨hS,hxy⟩ := hf x hx
    exact ⟨hS, ball_subset_ball (show 2*(1:ℝ) ≤ r by
      simpa only [mul_one] using (le_max_right R (2:ℝ))) (in_ball one_pos hxy)⟩
  have hle := Set.ncard_le_ncard sub hfin
  rw [Set.ncard_coe_finset] at hle
  have hn : ((S ∩ ball y r).ncard : ℝ) ≤ K := by
    linarith [(abs_le.mp hcount).2]
  exact hle.trans (by exact_mod_cast hn)

lemma cell {N i : ℕ} (hN : 0 < (N:ℝ)) {x : ℝ} (hx : 0 ≤ x)
    (lo : i ≤ ⌊(N:ℝ)*x⌋₊) (hi : ⌊(N:ℝ)*x⌋₊ < i+N) :
    (i:ℝ)/N ≤ x ∧ x < (i:ℝ)/N + 1 := by
  have hb := Nat.floor_le (mul_nonneg hN.le hx)
  have hlo : (i:ℝ) ≤ ↑⌊(N:ℝ)*x⌋₊ := by exact_mod_cast lo
  have hhi := (Nat.floor_lt (mul_nonneg hN.le hx)).mp hi
  push_cast at hhi
  constructor
  · rw [div_le_iff₀ hN]; nlinarith
  · rw [← sub_lt_iff_lt_add, lt_div_iff₀ hN]; nlinarith

lemma board {S : Set (EuclideanSpace ℝ (Fin 2))} {K N : ℕ} (hN : 0 < N)
    (hK : ∀ y : EuclideanSpace ℝ (Fin 2), ∀ F : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ F, x ∈ S ∧ ∀ i, y i ≤ x i ∧ x i < y i + 1) → F.card ≤ K)
    (hfin : ∀ x : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 2*(N:ℝ) ≤ r ∧ (S ∩ ball x r).Finite) :
    ∃ P : Finset (ℕ × ℕ), (∀ p ∈ P, p.1 < N^2 ∧ p.2 < N^2) ∧
      (∀ i k : ℕ, (P.filter fun p => i ≤ p.1 ∧ p.1 < i+N ∧ k ≤ p.2 ∧ p.2 < k+N).card ≤ K) ∧
      ∀ x ∈ S, (∀ i, 0 ≤ x i ∧ x i < N) →
        (⌊(N:ℝ)*x 0⌋₊, ⌊(N:ℝ)*x 1⌋₊) ∈ P := by
  classical
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let D := {x : EuclideanSpace ℝ (Fin 2) | x ∈ S ∧ ∀ i, 0 ≤ x i ∧ x i < N}
  obtain ⟨r,hr,hf⟩ := hfin 0
  have hd : D.Finite := by
    apply hf.subset
    intro x hx
    exact ⟨hx.1,ball_subset_ball hr (in_ball hn (by simpa using hx.2))⟩
  let f := fun x : EuclideanSpace ℝ (Fin 2) => (⌊(N:ℝ)*x 0⌋₊, ⌊(N:ℝ)*x 1⌋₊)
  refine ⟨hd.toFinset.image f, ?_, ?_, fun x hx hy =>
    Finset.mem_image.mpr ⟨x,hd.mem_toFinset.mpr ⟨hx,hy⟩,rfl⟩⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have g (i : Fin 2) : ⌊(N:ℝ)*x i⌋₊ < N^2 := by
      obtain ⟨lo,hi⟩ := (hd.mem_toFinset.mp hx).2 i
      rw [Nat.floor_lt (mul_nonneg hn.le lo), Nat.cast_pow, sq]
      exact mul_lt_mul_of_pos_left hi hn
    exact ⟨g 0,g 1⟩
  · intro i k
    rw [Finset.filter_image]
    apply Finset.card_image_le.trans
    apply hK (WithLp.toLp 2 ![(i:ℝ)/N,(k:ℝ)/N])
    intro x hx
    obtain ⟨hmem,hi,hi',hk,hk'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hs,hx⟩ := hd.mem_toFinset.mp hmem
    refine ⟨hs,?_⟩
    intro a
    fin_cases a
    · exact cell hn (hx 0).1 hi hi'
    · exact cell hn (hx 1).1 hk hk'


lemma strip_triangle (mp : H2) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (l r u v s A : ℝ) (hl : l < r) (hu : u < v)
    (ha : 4*A ≤ (r-l)*(v-u))
    (hempty : ∀ x ∈ S, l ≤ x 0 → x 0 ≤ r → u ≤ x 1 - s*x 0 → x 1 - s*x 0 ≤ v → False) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2), Disjoint (convexHull ℝ {a,b,c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a,b,c}) := by
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![l, u+s*l]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, u+s*r]
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![l, v+s*l]
  let W := {x : EuclideanSpace ℝ (Fin 2) | l ≤ x 0 ∧ x 0 ≤ r ∧ u ≤ x 1 - s*x 0 ∧ x 1 - s*x 0 ≤ v}
  have hc : Convex ℝ W := by
    intro x hx y hy p q hp hq he
    obtain ⟨x1,x2,x3,x4⟩ := hx
    obtain ⟨y1,y2,y3,y4⟩ := hy
    simp only [W, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left x1 hp,mul_le_mul_of_nonneg_left y1 hq,
        congrArg (fun t => t*l) he]
    · nlinarith only [mul_le_mul_of_nonneg_left x2 hp,mul_le_mul_of_nonneg_left y2 hq,
        congrArg (fun t => t*r) he]
    · nlinarith only [mul_le_mul_of_nonneg_left x3 hp,mul_le_mul_of_nonneg_left y3 hq,
        congrArg (fun t => t*u) he]
    · nlinarith only [mul_le_mul_of_nonneg_left x4 hp,mul_le_mul_of_nonneg_left y4 hq,
        congrArg (fun t => t*v) he]
  have sub : convexHull ℝ {a,b,c} ⊆ W := by
    apply convexHull_min _ hc
    simp [Set.insert_subset_iff, W, a,b,c,hl.le,hu.le]
  refine ⟨a,b,c,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro x h hx
    obtain ⟨h₁,h₂,h₃,h₄⟩ := sub h
    exact hempty x hx h₁ h₂ h₃ h₄
  let f := fun x : EuclideanSpace ℝ (Fin 2) => ![x 0, x 1 - s*x 0]
  let box : Set (Fin 2 → ℝ) := Set.Icc ![l,u] ![(l+r)/2,(u+v)/2]
  have hsub : f ⁻¹' box ⊆ convexHull ℝ {a,b,c} := by
    intro x hx
    have x1 : l ≤ x 0 := hx.1 0
    have x2 : x 0 ≤ (l+r)/2 := hx.2 0
    have y1 : u ≤ x 1 - s*x 0 := hx.1 1
    have y2 : x 1 - s*x 0 ≤ (u+v)/2 := hx.2 1
    let p := (x 0 - l)/(r-l)
    let q := (x 1 - s*x 0 - u)/(v-u)
    have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
    have hp' : p ≤ 1/2 := (div_le_iff₀ (sub_pos.mpr hl)).mpr (by linarith)
    have hq' : q ≤ 1/2 := (div_le_iff₀ (sub_pos.mpr hu)).mpr (by linarith)
    have hpx : p*(r-l) = x 0-l := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
    have hqy : q*(v-u) = x 1-s*x 0-u := div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
    have eq : x = (1-p-q) • a + p • b + q • c := by
      ext i
      fin_cases i
      · change x 0 = (1-p-q)*l+p*r+q*l
        linarith
      · change x 1 = (1-p-q)*(u+s*l)+p*(u+s*r)+q*(v+s*l)
        linear_combination -s * hpx - hqy
    rw [eq]
    exact OMA.R_mo_3307_R1.convex_combo_three (convex_convexHull ℝ {a,b,c})
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith) hp hq (by ring)
  have hpre : volume (f ⁻¹' box) = volume box :=
    (mp s).measure_preimage measurableSet_Icc.nullMeasurableSet
  calc
    _ ≤ ENNReal.ofReal (((l+r)/2-l)*((u+v)/2-u)) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = volume box := by
      rw [ENNReal.ofReal_mul (by linarith)]
      simp [box, Real.volume_Icc_pi, Fin.prod_univ_two]
    _ = volume (f ⁻¹' box) := hpre.symm
    _ ≤ _ := measure_mono hsub


/-- Rounding moves the intercept by less than one in mesh units. -/
lemma rounded {a b j u v D : ℕ} (hD : 0 < D) (hj : j ≤ D)
    (hb : b < D) (htop : j*b + D*v < D*D)
    (x y : ℝ) (hx : (a:ℝ) ≤ x) (hx' : x ≤ b)
    (hy : (u:ℝ)+1 ≤ y - (j:ℝ)/D*x) (hy' : y - (j:ℝ)/D*x ≤ (v:ℝ)-1) :
    (0 ≤ x ∧ x < D) ∧ (0 ≤ y ∧ y < D) ∧
    a ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ ≤ b ∧
    j*⌊x⌋₊ + D*u ≤ D*⌊y⌋₊ ∧ D*⌊y⌋₊ ≤ j*⌊x⌋₊ + D*v := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hx
  have hy0 : 0 ≤ y := by
    have : 0 ≤ (j:ℝ)/D*x := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) u]
  have hdj : (j:ℝ) ≤ D := by exact_mod_cast hj
  have ht : (j:ℝ)*b+D*v < (D:ℝ)*D := by exact_mod_cast htop
  have h₁ : ((u:ℝ)+1)*D ≤ y*D-j*x := by
    have h := mul_le_mul_of_nonneg_right hy hd.le
    field_simp at h
    linarith
  have h₂ : y*D-j*x ≤ ((v:ℝ)-1)*D := by
    have h := mul_le_mul_of_nonneg_right hy' hd.le
    field_simp at h
    linarith
  have hyD : y < D := by
    apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith only [h₂,ht,hd,mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg j)]
  have fx := Nat.floor_le hx0
  have fy := Nat.floor_le hy0
  refine ⟨⟨hx0, hx'.trans_lt (by exact_mod_cast hb)⟩, ⟨hy0,hyD⟩, Nat.le_floor hx,
    by exact_mod_cast (fx.trans hx'), ?_, ?_⟩
  · have h : (j:ℝ)*↑⌊x⌋₊ + D*u ≤ D*↑⌊y⌋₊ := by
      nlinarith only [h₁,mul_le_mul_of_nonneg_left fx (Nat.cast_nonneg j),
        mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) hd]
    exact_mod_cast h
  · have h : (D:ℝ)*↑⌊y⌋₊ ≤ j*↑⌊x⌋₊ + D*v := by
      nlinarith only [h₂,hdj,mul_le_mul_of_nonneg_left fy hd.le,
        mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le (Nat.cast_nonneg j)]
    exact_mod_cast h

theorem main : H1 → H2 → OMA.R_mo_3307_R1.H2 := by
  intro grid mp S hd _ A
  obtain ⟨B,hB⟩ := exists_nat_gt A
  obtain ⟨K,hK⟩ := cap hd
  obtain ⟨N,hN,hgrid⟩ := grid K B
  obtain ⟨R,hR⟩ := hd 1 one_pos
  obtain ⟨P,hP,hcap,hmem⟩ := board (N:=N) hN hK (by
    intro x
    exact ⟨max R (2*(N:ℝ)),le_max_right _ _,(hR x _ (le_max_left _ _)).1⟩)
  obtain ⟨a,b,j,u,v,hab,hb,hj,huv,htop,harea,hgap⟩ := hgrid P hP hcap
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : (a:ℝ) < b := by exact_mod_cast hab
  have hy : (u:ℝ)+2 < v := by exact_mod_cast huv
  refine strip_triangle mp ((a:ℝ)/N) ((b:ℝ)/N) (((u:ℝ)+1)/N) (((v:ℝ)-1)/N)
    ((j:ℝ)/↑(N^2 : ℕ)) A (div_lt_div_of_pos_right hx hn)
    (div_lt_div_of_pos_right (by linarith) hn) ?_ ?_
  · have hs : 4*(B:ℝ)*N^2 ≤ ((b:ℝ)-a)*(v-((u:ℝ)+2)) := by
      have h := Nat.cast_le (α := ℝ) |>.mpr harea
      push_cast [Nat.cast_sub hab.le,Nat.cast_sub huv.le] at h
      exact h
    rw [← sub_div, ← sub_div, div_mul_div_comm,le_div_iff₀ (by positivity)]
    nlinarith only [hs,mul_lt_mul_of_pos_right hB (sq_pos_of_pos hn)]
  · intro x hs h1 h2 h3 h4
    have X := (div_le_iff₀ hn).mp h1
    have X' := (le_div_iff₀ hn).mp h2
    have Y := (div_le_iff₀ hn).mp h3
    have Y' := (le_div_iff₀ hn).mp h4
    obtain ⟨h0,h1,ha,hb',hlo,hhi⟩ := rounded (a:=a) (u:=u) (by positivity) hj hb htop
      (N*x 0) (N*x 1) (by linarith) (by linarith) (by linarith) (by linarith)
    have coord (y : ℝ) (hy : 0 ≤ N*y ∧ N*y < ↑(N^2 : ℕ)) :
        0 ≤ y ∧ y < N := by
      rw [Nat.cast_pow,sq] at hy
      exact ⟨nonneg_of_mul_nonneg_right hy.1 hn,lt_of_mul_lt_mul_left hy.2 hn.le⟩
    have hm := hmem x hs (by
      intro i
      fin_cases i
      · exact coord _ h0
      · exact coord _ h1)
    exact (hgap _ hm ha hb').elim (not_lt.mpr hlo) (not_lt.mpr hhi)

end OMA.R_mo_3307_R1_H2_R2
