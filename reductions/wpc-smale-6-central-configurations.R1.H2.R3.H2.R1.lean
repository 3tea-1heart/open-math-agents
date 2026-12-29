import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

open Finset OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1

/-- An infinite set separated by finitely many real observables has a
point with a nonzero tangent on their algebra of functions. -/
def H1 : Prop :=
  ∀ (X : Type) [Infinite X] (G : Set (X → ℝ)), G.Finite →
    (∀ x y : X, x ≠ y → ∃ f ∈ G, f x ≠ f y) →
    ∃ (p : X) (D : (X → ℝ) →ₗ[ℝ] ℝ), D 1 = 0 ∧
      (∀ f ∈ Algebra.adjoin ℝ G, ∀ g ∈ Algebra.adjoin ℝ G,
        D (f * g) = f p * D g + g p * D f) ∧
      ∃ f ∈ G, D f ≠ 0

/-- The kernel of the linearized force and inverse-cube equations in the
fixed gauge contains a vector with nonzero position component. Here
u,v vary the coordinates, d varies the inverse cubes and b varies l.

The open step only counts the singular locus. This adds a rank
deficiency constraint at each point, so every full column rank case
is removed, without any assumption on separation from collisions. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p, IsCentralConfiguration m p →
      centreOfMass m p = 0 → p a = 1 → (∀ i, ‖p i‖ ≤ 1) →
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) → (
        let x := fun i => (p i).re
        let y := fun i => (p i).im
        let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
        ∃ (l b : ℝ) (u v : Fin n → ℝ) (d : Fin n → Fin n → ℝ),
          (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) ∧
          u a = 0 ∧ v a = 0 ∧ (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧
          (∀ i j, j ≠ i →
            ‖p j - p i‖ ^ 2 * d i j + 3 * w i j *
              ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) = 0) ∧
          (∀ i, ∑ j ∈ univ.erase i, m j *
              (w i j * (u j - u i) + (x j - x i) * d i j) = l * u i + x i * b) ∧
          (∀ i, ∑ j ∈ univ.erase i, m j *
              (w i j * (v j - v i) + (y j - y i) * d i j) = l * v i + y i * b)) → p ∈ T

variable {X : Type} {B : Subalgebra ℝ (X → ℝ)} {p : X} {D : (X → ℝ) →ₗ[ℝ] ℝ}

/-- Differentiate w² (x²+y²)³ = 1 inside the algebra. -/
theorem edge (ho : D 1 = 0)
    (hm : ∀ f ∈ B, ∀ g ∈ B, D (f * g) = f p * D g + g p * D f)
    {x y w : X → ℝ} (hx : x ∈ B) (hy : y ∈ B) (hw : w ∈ B)
    (hid : w * w * ((x*x + y*y) * (x*x + y*y) * (x*x + y*y)) = 1) :
    (x p * x p + y p * y p) * D w + 3 * w p * (x p * D x + y p * D y) = 0 := by
  let s := x*x + y*y
  have hs : s ∈ B := B.add_mem (B.mul_mem hx hx) (B.mul_mem hy hy)
  change w * w * (s * s * s) = 1 at hid
  have hp := congrFun hid p
  simp only [Pi.mul_apply, Pi.one_apply] at hp
  have hn : 2 * w p * (s p * s p) ≠ 0 := by
    have h1 : w p * w p * (s p * s p * s p) ≠ 0 := by rw [hp]; exact one_ne_zero
    simp only [ne_eq, mul_eq_zero, not_or] at h1
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1.1.1) (mul_ne_zero h1.2.2 h1.2.2)
  have hd := congrArg D hid
  rw [ho, hm _ (B.mul_mem hw hw) _ (B.mul_mem (B.mul_mem hs hs) hs),
    hm _ hw _ hw, hm _ (B.mul_mem hs hs) _ hs, hm _ hs _ hs] at hd
  have ds : D s = 2 * (x p * D x + y p * D y) := by
    unfold s
    rw [map_add, hm _ hx _ hx, hm _ hy _ hy]
    ring
  rw [ds] at hd
  simp only [Pi.mul_apply] at hd
  change s p * D w + 3 * w p * (x p * D x + y p * D y) = 0
  refine (mul_eq_zero.mp ?_).resolve_left hn
  linear_combination hd

variable {n : ℕ}

theorem force (hm : ∀ f ∈ B, ∀ g ∈ B, D (f * g) = f p * D g + g p * D f)
    (m : Fin n → ℝ) {x : Fin n → X → ℝ} {w : Fin n → Fin n → X → ℝ} {l : X → ℝ}
    (hx : ∀ i, x i ∈ B) (hw : ∀ i j, w i j ∈ B) (hl : l ∈ B)
    (eq : ∀ t i, (∑ j ∈ univ.erase i, m j * w i j t * (x j t - x i t)) = l t * x i t)
    (i : Fin n) :
    (∑ j ∈ univ.erase i, m j *
      (w i j p * (D (x j) - D (x i)) + (x j p - x i p) * D (w i j))) =
      l p * D (x i) + x i p * D l := by
  have e : (∑ j ∈ univ.erase i, m j • (w i j * (x j - x i))) = l * x i := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.sub_apply, ← mul_assoc]
    exact eq t i
  rw [← hm l hl _ (hx i), ← e, map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul, hm _ (hw i j) _ (B.sub_mem (hx j) (hx i)), map_sub]
  rfl

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R3.H2 := by
  classical
  intro ht hf n m pos hn a
  obtain ⟨T,hT⟩ := hf n m pos hn a
  let S : Set (Fin n → ℂ) := {q | IsCentralConfiguration m q ∧
    centreOfMass m q = 0 ∧ q a = 1 ∧ (∀ i, ‖q i‖ ≤ 1) ∧
    (∃ i, 0 < ‖q i‖ ∧ ‖q i‖ < 1) ∧ q ∉ T}
  suffices fin : S.Finite by
    refine ⟨T ∪ fin.toFinset, ?_⟩
    intro q hq hc ha hb hi
    by_cases h : q ∈ T
    · exact mem_union_left _ h
    exact mem_union_right _ (fin.mem_toFinset.mpr ⟨hq,hc,ha,hb,hi,h⟩)
  by_contra inf
  have : Infinite S := Set.infinite_coe_iff.mpr inf
  let x (i : Fin n) (t : S) := (t.val i).re
  let y (i : Fin n) (t : S) := (t.val i).im
  let w (i j : Fin n) (t : S) := (‖t.val j - t.val i‖ ^ 3)⁻¹
  have he : ∀ t : S, ∃ l : ℝ, ∀ i,
      ∑ j ∈ univ.erase i, (m j / ‖t.val j - t.val i‖ ^ 3) • (t.val j - t.val i) = l • t.val i := by
    intro t
    obtain ⟨l,h⟩ := t.property.1.2
    exact ⟨l,fun i => by simpa only [t.property.2.1, sub_zero] using h i⟩
  choose l hl using he
  let G := Set.range x ∪ Set.range y ∪ Set.range (Function.uncurry w) ∪ {l}
  have fg : G.Finite := (((Set.finite_range x).union (Set.finite_range y)).union
    (Set.finite_range _)).union (Set.finite_singleton l)
  have gx (i) : x i ∈ G := Or.inl (Or.inl (Or.inl (Set.mem_range_self i)))
  have gy (i) : y i ∈ G := Or.inl (Or.inl (Or.inr (Set.mem_range_self i)))
  have sep : ∀ s t : S, s ≠ t → ∃ f ∈ G, f s ≠ f t := by
    intro s t ne
    by_contra! h
    exact ne (Subtype.ext (funext fun i => Complex.ext (h _ (gx i)) (h _ (gy i))))
  obtain ⟨p,D,ho,hm,f,hfG,df⟩ := ht S G fg sep
  let B := Algebra.adjoin ℝ G
  have hx (i) : x i ∈ B := Algebra.subset_adjoin (gx i)
  have hy (i) : y i ∈ B := Algebra.subset_adjoin (gy i)
  have hw (i j) : w i j ∈ B :=
    Algebra.subset_adjoin (show w i j ∈ G from Or.inl (Or.inr ⟨(i,j),rfl⟩))
  have hL : l ∈ B := Algebra.subset_adjoin (show l ∈ G from Or.inr rfl)
  have fx := force hm m hx hw hL (fun t i => by
    simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re,
      div_eq_mul_inv, x, w] using congrArg Complex.re (hl t i))
  have fy := force hm m hy hw hL (fun t i => by
    simpa only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im,
      div_eq_mul_inv, y, w] using congrArg Complex.im (hl t i))
  have sq (t : S) (i j) : ‖t.val j - t.val i‖ ^ 2 =
      (x j t - x i t) * (x j t - x i t) + (y j t - y i t) * (y j t - y i t) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have de (i j) (ne : j ≠ i) : ‖p.val j - p.val i‖ ^ 2 * D (w i j) +
      3 * w i j p * ((x j p - x i p) * (D (x j) - D (x i)) +
      (y j p - y i p) * (D (y j) - D (y i))) = 0 := by
    rw [sq, ← map_sub, ← map_sub]
    apply edge ho hm (B.sub_mem (hx j) (hx i)) (B.sub_mem (hy j) (hy i)) (hw i j)
    funext t
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, ← sq, w]
    have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (t.property.1.1.ne ne))
    field_simp
  have xa : x a = 1 := by funext t; simp [x, t.property.2.2.1]
  have ya : y a = 0 := by funext t; simp [y, t.property.2.2.1]
  obtain ⟨hp,hc,ha,hb,hi,hnot⟩ := p.property
  apply hnot
  apply hT _ hp hc ha hb hi
  refine ⟨l p,D l,fun i => D (x i),fun i => D (y i),fun i j => D (w i j),
    hl p,by change D (x a) = 0; rw [xa,ho],by change D (y a) = 0; rw [ya,map_zero],?_,de,fx,fy⟩
  by_contra! zero
  have dx (i) := (zero i).1
  have dy (i) := (zero i).2
  have dw (i j) : D (w i j) = 0 := by
    by_cases ne : j = i
    · subst j
      rw [show w i i = 0 by funext t; simp [w], map_zero]
    have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne ne))
    have e := de i j ne
    simpa [dx,dy,nz] using e
  have dl : D l = 0 := by
    have e := fx a
    simp [dx,dw,xa,ho] at e
    exact e.symm
  apply df
  rcases hfG with ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨⟨i,j⟩,rfl⟩) | hf
  · exact dx i
  · exact dy i
  · exact dw i j
  · exact (show f = l from hf).symm ▸ dl

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1
