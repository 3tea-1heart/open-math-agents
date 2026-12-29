import OMAReductions.R_chen_biharmonic_submanifold_conjecture_R1

-- Reduction chen-biharmonic-submanifold-conjecture.R1.H1.R1
-- Credit: @HenryHe520

/- Finite positive semidefinite matrix tests for the sign of the tension shape.

   Fix the intrinsic dimension m and a desired lower bound q on the rank.
   Each hypothesis asks for one finite order d, uniform over all its data.
   The two orders can differ. All unknowns at order d are finite arrays of
   real numbers. The tests have no ambient dimension, function on an open
   set, differential operator or limiting process in their input.

   W indexes ordinary derivatives through d+2 by words. Permutation symmetry
   identifies the redundant entries. S enumerates the two complementary
   subwords with multiplicity, so P is Leibniz convolution. The two sets of
   rows of G are intended for the immersion (false) and its tension (true).
   K reads an entry with zero extension outside the truncation. Only entries
   inside it occur in the tests. C fixes one column.

   The arrays g, h and b give the metric, inverse metric, and common drift
   in the nondivergence form L of the induced Laplacian. The equations through
   d impose the metric identities, orthogonality of tension to the tangent
   plane, and both Laplace equations paired against every row. With g,h,b
   fixed, the geometric equations for G are linear in its entries.

   V lists tangent directions, orthonormal in the metric of the immersion.
   M true is the mixed form dF · dT in these directions, with eigenvalues c.
   The numbers r are half the derivatives of squared tension length.
   In H1 some positive direction in the eigenbasis has a radial component.
   In H2 the entire positive spectral subspace lies in the tangent space
   to a regular level of squared tension length.

   A positive direction persists on an open patch. The trace and divergence
   argument in the parent reduction supplies a regular point on this patch.
   In ambient dimension n the actual derivatives give a witness of rank
   at most n at every order. The two tests with q = n+1 thus force the sign.
   Neither rank growth assertion is assumed to have been proved here.
-/

namespace OMA.R_chen_biharmonic_submanifold_conjecture_R1_H1_R1

open OMA.S_chen_biharmonic_submanifold_conjecture
open OMA.R_chen_biharmonic_submanifold_conjecture_R1
open Set Filter Topology Matrix

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, ∃ d : ℕ,
    let W := {w : List (Fin m) // w.length ≤ d + 2}
    letI : Fintype W := (List.finite_length_le (Fin m) (d + 2)).fintype
    let Z := Bool × W
    let read := fun (a : W → ℝ) (u : List (Fin m)) =>
      if h : u.length ≤ d + 2 then a ⟨u, h⟩ else 0
    let sym := fun (a : W → ℝ) => ∀ u v : W, u.val.Perm v.val → a u = a v
    let S := fun w : List (Fin m) =>
      w.foldr (fun i ps => ps.map (fun p => (i :: p.1, p.2)) ++
        ps.map (fun p => (p.1, i :: p.2))) [([], [])]
    let P := fun (a b : List (Fin m) → ℝ) (w : List (Fin m)) =>
      ((S w).map (fun p => a p.1 * b p.2)).sum
    ∀ (G : Matrix Z Z ℝ) (g h : Fin m → Fin m → W → ℝ) (b : Fin m → W → ℝ),
    let C := fun (t : Bool) (z : Z) => read (fun w => G (t,w) z)
    let K := fun (t s : Bool) (u : List (Fin m)) => read (fun v => C t (s,v) u)
    let L := fun (a : List (Fin m) → ℝ) (w : List (Fin m)) =>
      (∑ i, ∑ j, P (read (h i j)) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (read (b j)) (fun u => a (j :: u)) w
    G.PosSemidef →
    (∀ t z, sym (fun u => G (t,u) z)) →
    (∀ i j, sym (g i j) ∧ sym (h i j)) → (∀ j, sym (b j)) →
    (∀ w : W, w.val.length ≤ d →
      (∀ i j, g i j w = ((S w.val).map
        (fun p => K false false (i :: p.1) (j :: p.2))).sum) ∧
      (∀ i j, (∑ l, P (read (g i l)) (read (h l j)) w.val) =
        if w.val = [] then (if i = j then 1 else 0) else 0) ∧
      (∀ i, ((S w.val).map (fun p => K false true (i :: p.1) p.2)).sum = 0) ∧
      (∀ z, L (C false z) w.val = C true z w.val ∧ L (C true z) w.val = 0)) →
    ∀ (V : Fin m → Fin m → ℝ) (c : Fin m → ℝ),
    let M := fun (s : Bool) (i j : Fin m) =>
      ∑ a, ∑ u, V i a * V j u * K false s [a] [u]
    let r := fun i : Fin m => ∑ a, V i a * K true true [a] []
    (∀ i j, M false i j = if i = j then 1 else 0) →
    (∀ i j, M true i j = if i = j then c j else 0) →
    (∃ i, 0 < c i ∧ r i ≠ 0) →
    q ≤ G.rank

/- Regular levels with the positive spectral subspace tangent. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, ∃ d : ℕ,
    let W := {w : List (Fin m) // w.length ≤ d + 2}
    letI : Fintype W := (List.finite_length_le (Fin m) (d + 2)).fintype
    let Z := Bool × W
    let read := fun (a : W → ℝ) (u : List (Fin m)) =>
      if h : u.length ≤ d + 2 then a ⟨u, h⟩ else 0
    let sym := fun (a : W → ℝ) => ∀ u v : W, u.val.Perm v.val → a u = a v
    let S := fun w : List (Fin m) =>
      w.foldr (fun i ps => ps.map (fun p => (i :: p.1, p.2)) ++
        ps.map (fun p => (p.1, i :: p.2))) [([], [])]
    let P := fun (a b : List (Fin m) → ℝ) (w : List (Fin m)) =>
      ((S w).map (fun p => a p.1 * b p.2)).sum
    ∀ (G : Matrix Z Z ℝ) (g h : Fin m → Fin m → W → ℝ) (b : Fin m → W → ℝ),
    let C := fun (t : Bool) (z : Z) => read (fun w => G (t,w) z)
    let K := fun (t s : Bool) (u : List (Fin m)) => read (fun v => C t (s,v) u)
    let L := fun (a : List (Fin m) → ℝ) (w : List (Fin m)) =>
      (∑ i, ∑ j, P (read (h i j)) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (read (b j)) (fun u => a (j :: u)) w
    G.PosSemidef →
    (∀ t z, sym (fun u => G (t,u) z)) →
    (∀ i j, sym (g i j) ∧ sym (h i j)) → (∀ j, sym (b j)) →
    (∀ w : W, w.val.length ≤ d →
      (∀ i j, g i j w = ((S w.val).map
        (fun p => K false false (i :: p.1) (j :: p.2))).sum) ∧
      (∀ i j, (∑ l, P (read (g i l)) (read (h l j)) w.val) =
        if w.val = [] then (if i = j then 1 else 0) else 0) ∧
      (∀ i, ((S w.val).map (fun p => K false true (i :: p.1) p.2)).sum = 0) ∧
      (∀ z, L (C false z) w.val = C true z w.val ∧ L (C true z) w.val = 0)) →
    ∀ (V : Fin m → Fin m → ℝ) (c : Fin m → ℝ),
    let M := fun (s : Bool) (i j : Fin m) =>
      ∑ a, ∑ u, V i a * V j u * K false s [a] [u]
    let r := fun i : Fin m => ∑ a, V i a * K true true [a] []
    (∀ i j, M false i j = if i = j then 1 else 0) →
    (∀ i j, M true i j = if i = j then c j else 0) →
    (∃ i, 0 < c i) → (∃ j, r j ≠ 0) →
    (∀ i, 0 < c i → r i = 0) →
    q ≤ G.rank

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {f g : (Fin m → ℝ) → ℝ}
    {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}

/- The recursion specifies evaluation of ordinary unnormalized partial
   derivatives, with the first differentiation at the head of the word. -/
lemma word_local
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (h : f =ᶠ[𝓝 x] g) (w : List (Fin m)) : J f w x = J g w x := by
  induction w generalizing f g with
  | nil => simpa only [j0] using h.eq_of_nhds
  | cons i w ih =>
    rw [js, js]
    apply ih
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]

lemma word_const
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (c : ℝ) (w : List (Fin m)) :
    J (fun _ => c) w x = if w = [] then c else 0 := by
  induction w generalizing c with
  | nil => simp [j0]
  | cons i w ih =>
    rw [js]
    simp only [fderiv_const_apply, _root_.zero_apply]
    simp [ih]

lemma word_add
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) g y)
    (w : List (Fin m)) : J (fun y => f y + g y) w x = J f w x + J g w x := by
  induction w generalizing f g with
  | nil => simp only [j0]
  | cons i w ih =>
    rw [js, js, js]
    refine Eq.trans (word_local j0 js ?_ w) (ih (hf.mono fun y h => smooth_partial h i)
      (hg.mono fun y h => smooth_partial h i))
    filter_upwards [hf, hg] with y hy hz
    rw [fderiv_fun_add (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
    rfl

lemma word_sum
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    {ι : Type} [Fintype ι] (A : ι → (Fin m → ℝ) → ℝ)
    (ha : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (A i) y)
    (w : List (Fin m)) : J (fun y => ∑ i, A i y) w x = ∑ i, J (A i) w x := by
  induction w generalizing A with
  | nil => simp only [j0]
  | cons i w ih =>
    simp only [js]
    refine Eq.trans (word_local j0 js ?_ w) (ih
      (fun k y => fderiv ℝ (A k) y (Pi.single i 1))
      (fun k => (ha k).mono fun y h => smooth_partial h i))
    filter_upwards [eventually_all.mpr ha] with y hy
    exact derivative_sum A (fun k => (hy k).differentiableAt (by simp)) _

lemma word_symmetry
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    {u v : List (Fin m)} (h : u.Perm v) : J f u x = J f v x := by
  induction h generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [js, js]
    exact ih (hf.mono fun y h => smooth_partial h i)
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)
  | swap i j w =>
    simp only [js]
    apply word_local j0 js
    filter_upwards [hf] with y hy
    have hd := (hy.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
    have he := (hy.isSymmSndFDerivAt (by
      simp
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq (Pi.single i 1) (Pi.single j 1)
    simp [fderiv_clm_apply hd (differentiableAt_const _), he]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {f g : (Fin m → ℝ) → ℝ}
    {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}

/- S keeps repetitions. Two equal indices still represent two choices. -/
lemma split_length
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    {w : List (Fin m)} {p : List (Fin m) × List (Fin m)} (h : p ∈ S w) :
    p.1.length + p.2.length = w.length := by
  induction w generalizing p with
  | nil =>
    simp [s0] at h
    simp [h]
  | cons i w ih =>
    rw [ss, List.mem_append] at h
    rcases h with h|h <;> obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h <;>
      have hn := ih hq <;> simp only [List.length_cons] <;> omega

lemma word_product
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) g y)
    (w : List (Fin m)) :
    J (fun y => f y * g y) w x = P (fun u => J f u x) (fun v => J g v x) w := by
  induction w generalizing f g with
  | nil => simp [pm, s0, j0]
  | cons i w ih =>
    rw [js]
    let a := fun y => fderiv ℝ f y (Pi.single i 1)
    let b := fun y => fderiv ℝ g y (Pi.single i 1)
    have ha : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) a y := hf.mono fun y h => smooth_partial h i
    have hb : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) b y := hg.mono fun y h => smooth_partial h i
    have hd : (fun y => fderiv ℝ (fun z => f z * g z) y (Pi.single i 1)) =ᶠ[𝓝 x]
        (fun y => a y * g y + f y * b y) := by
      filter_upwards [hf,hg] with y hy hz
      dsimp only [a,b]
      rw [derivative_mul (hy.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
      ring
    have h₁ := (ha.and hg).mono fun _ h => h.1.mul h.2
    have h₂ := (hf.and hb).mono fun _ h => h.1.mul h.2
    rw [word_local j0 js hd w, word_add j0 js h₁ h₂, ih ha hg, ih hf hb]
    simp only [pm, ss, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, js, a, b]

lemma product_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    {A B : List (Fin m) → ℝ}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) g y)
    (w : List (Fin m))
    (ha : ∀ u : List (Fin m), u.length ≤ w.length → A u = J f u x)
    (hb : ∀ v : List (Fin m), v.length ≤ w.length → B v = J g v x) :
    P A B w = J (fun y => f y * g y) w x := by
  rw [word_product j0 js s0 ss pm hf hg, pm, pm]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := split_length s0 ss hp
  rw [ha _ (by omega), hb _ (by omega)]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {f g : (Fin m → ℝ) → ℝ}
    {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}

lemma nearby_sum {ι : Type} [Fintype ι] {A : ι → (Fin m → ℝ) → ℝ}
    (h : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (A i) y) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ∑ i, A i z) y := by
  filter_upwards [eventually_all.mpr h] with y hy
  exact ContDiffAt.sum fun i _ => hy i

lemma nearby_mul
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) g y) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (fun z => f z * g z) y :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

lemma sum_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    {ι : Type} [Fintype ι] {a b : ι → (Fin m → ℝ) → ℝ}
    {A B : ι → List (Fin m) → ℝ}
    (ha : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (a i) y)
    (hb : ∀ i, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (b i) y)
    (w : List (Fin m))
    (hA : ∀ i (u : List (Fin m)), u.length ≤ w.length → A i u = J (a i) u x)
    (hB : ∀ i (v : List (Fin m)), v.length ≤ w.length → B i v = J (b i) v x) :
    (∑ i, P (A i) (B i) w) = J (fun y => ∑ i, a i y * b i y) w x := by
  rw [word_sum j0 js _ (fun i => nearby_mul (ha i) (hb i))]
  exact Finset.sum_congr rfl fun i _ =>
    product_data j0 js s0 ss pm (ha i) (hb i) w (hA i) (hB i)

variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}

lemma shift_one
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    {w : List (Fin m)} (hw : w.length ≤ d) (a : (Fin m → ℝ) → ℝ) (i : Fin m)
    (u : List (Fin m)) (hu : u.length ≤ w.length) :
    E a (i :: u) = J (fun y => fderiv ℝ a y (Pi.single i 1)) u x := by
  rw [e _ _ (by simp only [List.length_cons]; omega), js]

lemma shift_two
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    {w : List (Fin m)} (hw : w.length ≤ d) (a : (Fin m → ℝ) → ℝ) (i j : Fin m)
    (u : List (Fin m)) (hu : u.length ≤ w.length) :
    E a (j :: i :: u) =
      J (fun y => fderiv ℝ (fun z => fderiv ℝ a z (Pi.single j 1)) y (Pi.single i 1)) u x := by
  rw [e _ _ (by simp only [List.length_cons]; omega), js, js]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {b : Fin m → (Fin m → ℝ) → ℝ}

lemma smooth_drift
    (hb : ∀ j y, b j y = (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1))
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hD : (inducedMetric F x).det ≠ 0) (j : Fin m) :
    ContDiffAt ℝ (⊤ : ℕ∞) (b j) x := by
  rw [funext (hb j)]
  exact (contDiffAt_const.div (smooth_volume hF hD) (volume_ne hD)).mul
    (ContDiffAt.sum fun i _ =>
      smooth_partial ((smooth_volume hF hD).mul (smooth_inverse hF hD i j)) i)

/- A single drift works for all components, on both applications of Δ.
   Normality determines it without any volume variable in the test. -/
lemma laplace_drift {f : (Fin m → ℝ) → ℝ}
    (hb : ∀ j y, b j y = (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1))
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hD : (inducedMetric F x).det ≠ 0) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    laplaceBeltrami F f x =
      (∑ i, ∑ j, (inducedMetric F x)⁻¹ i j *
        fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)) +
      ∑ j, b j x * fderiv ℝ f x (Pi.single j 1) := by
  let r := fun y => Real.sqrt (inducedMetric F y).det
  let a := fun i j y => r y * (inducedMetric F y)⁻¹ i j
  let u := fun j y => fderiv ℝ f y (Pi.single j 1)
  have hr : r x ≠ 0 := volume_ne hD
  have ha (i j : Fin m) : DifferentiableAt ℝ (a i j) x :=
    ((smooth_volume hF hD).mul (smooth_inverse hF hD i j)).differentiableAt (by simp)
  have hu (j : Fin m) : DifferentiableAt ℝ (u j) x :=
    (smooth_partial hf j).differentiableAt (by simp)
  have he (i : Fin m) :
      (fun y => r y * ∑ j, (inducedMetric F y)⁻¹ i j * u j y) =
        fun y => ∑ j, a i j y * u j y := by
    funext y
    simp only [a, Finset.mul_sum, mul_assoc]
  have hflux (i : Fin m) :
      (1 / r x) * fderiv ℝ (fun y => r y * ∑ j, (inducedMetric F y)⁻¹ i j * u j y)
          x (Pi.single i 1) =
        (∑ j, (inducedMetric F x)⁻¹ i j * fderiv ℝ (u j) x (Pi.single i 1)) +
        ∑ j, (1 / r x) * fderiv ℝ (a i j) x (Pi.single i 1) * u j x := by
    rw [he i, derivative_sum _ (fun j => (ha i j).fun_mul (hu j)), Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_mul (ha i j) (hu j)]
    have hv : a i j x = r x * (inducedMetric F x)⁻¹ i j := rfl
    rw [hv]
    field_simp
  change (1 / r x) * (∑ i, fderiv ℝ
    (fun y => r y * ∑ j, (inducedMetric F y)⁻¹ i j * u j y) x (Pi.single i 1)) = _
  rw [Finset.mul_sum]
  simp only [hflux, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hb j, Finset.mul_sum, Finset.sum_mul]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {f g : (Fin m → ℝ) → ℝ}
    {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}
variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}
variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {b : Fin m → (Fin m → ℝ) → ℝ}

set_option maxHeartbeats 900000 in
lemma laplace_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hb : ∀ j y, b j y = (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1))
    (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) F y)
    (hD : ∀ᶠ y in 𝓝 x, (inducedMetric F y).det ≠ 0)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y)
    {w : List (Fin m)} (hw : w.length ≤ d) :
    (∑ i, ∑ j, P (E (fun y => (inducedMetric F y)⁻¹ i j))
        (fun u => E f (j :: i :: u)) w) +
      (∑ j, P (E (b j)) (fun u => E f (j :: u)) w) = E (laplaceBeltrami F f) w := by
  let H := fun (i j : Fin m) y => (inducedMetric F y)⁻¹ i j
  let u := fun (j : Fin m) y => fderiv ℝ f y (Pi.single j 1)
  let u₂ := fun (i j : Fin m) y => fderiv ℝ (u j) y (Pi.single i 1)
  have hi (i j) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (H i j) y :=
    (hF.and hD).mono fun _ h => smooth_inverse h.1 h.2 i j
  have hc (j) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (b j) y :=
    (hF.and hD).mono fun _ h => smooth_drift hb h.1 h.2 j
  have hu (j) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (u j) y :=
    hf.mono fun _ h => smooth_partial h j
  have hu₂ (i j) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (u₂ i j) y :=
    (hu j).mono fun _ h => smooth_partial h i
  have hL : laplaceBeltrami F f =ᶠ[𝓝 x] (fun y =>
      (∑ i, ∑ j, H i j y * u₂ i j y) + ∑ j, b j y * u j y) := by
    filter_upwards [hF, hD, hf] with y h₁ h₂ h₃
    exact laplace_drift hb h₁ h₂ h₃
  have h₁ (i) := nearby_sum (fun j => nearby_mul (hi i j) (hu₂ i j))
  have h₂ := nearby_sum (fun j => nearby_mul (hc j) (hu j))
  rw [e _ _ (by omega), word_local j0 js hL, word_add j0 js (nearby_sum h₁) h₂,
    word_sum j0 js _ h₁]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    apply sum_data j0 js s0 ss pm (hi i) (hu₂ i) w
    · exact fun j z hz => e _ _ (by omega)
    · exact fun j => shift_two js e hw f i j
  · apply sum_data j0 js s0 ss pm hc hu w
    · exact fun j z hz => e _ _ (by omega)
    · exact fun j => shift_one js e hw f j

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}
variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}
variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma metric_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) F y)
    {w : List (Fin m)} (hw : w.length ≤ d) (i j : Fin m) :
    E (fun y => inducedMetric F y i j) w =
      ∑ k, P (fun u => E (fun y => F y k) (i :: u))
        (fun u => E (fun y => F y k) (j :: u)) w := by
  let a := fun (l : Fin m) (k : Fin n) y =>
    fderiv ℝ (fun z => F z k) y (Pi.single l 1)
  have ha (l k) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (a l k) y :=
    hF.mono fun _ h => smooth_partial (contDiffAt_pi.mp h k) l
  have hg : (fun y => inducedMetric F y i j) =ᶠ[𝓝 x]
      (fun y => ∑ k, a i k y * a j k y) := by
    filter_upwards [hF] with y h
    simp only [inducedMetric, a, derivative_component (h.differentiableAt (by simp))]
  rw [e _ _ (by omega), word_local j0 js hg]
  symm
  apply sum_data j0 js s0 ss pm (ha i) (ha j) w
  · exact fun k => shift_one js e hw _ i
  · exact fun k => shift_one js e hw _ j

lemma inverse_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) F y)
    (hD : ∀ᶠ y in 𝓝 x, (inducedMetric F y).det ≠ 0)
    {w : List (Fin m)} (hw : w.length ≤ d) (i j : Fin m) :
    (∑ l, P (E (fun y => inducedMetric F y i l))
      (E (fun y => (inducedMetric F y)⁻¹ l j)) w) =
      if w = [] then (if i = j then 1 else 0) else 0 := by
  let a := fun (l : Fin m) y => inducedMetric F y i l
  let c := fun (l : Fin m) y => (inducedMetric F y)⁻¹ l j
  have ha (l) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (a l) y :=
    hF.mono fun _ h => smooth_metric h i l
  have hc (l) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (c l) y :=
    (hF.and hD).mono fun _ h => smooth_inverse h.1 h.2 l j
  have hi : (fun y => ∑ l, a l y * c l y) =ᶠ[𝓝 x]
      (fun _ => if i = j then (1 : ℝ) else 0) := by
    filter_upwards [hD] with y h
    change (inducedMetric F y * (inducedMetric F y)⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_apply]
  rw [← word_const j0 js (x := x), ← word_local j0 js hi]
  apply sum_data j0 js s0 ss pm ha hc w
  · exact fun _ _ h => e _ _ (by omega)
  · exact fun _ _ h => e _ _ (by omega)

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}
variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}
variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

lemma normal_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hx : x ∈ U) {w : List (Fin m)} (hw : w.length ≤ d) (i : Fin m) :
    (∑ k, P (fun u => E (fun y => F y k) (i :: u))
      (E (fun y => laplaceBeltramiVec F F y k)) w) = 0 := by
  let a := fun (k : Fin n) y => fderiv ℝ (fun z => F z k) y (Pi.single i 1)
  let t := fun (k : Fin n) y => laplaceBeltramiVec F F y k
  have ha (k) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (a k) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact smooth_partial (contDiffAt_pi.mp (hF.contDiffAt (hU.mem_nhds hy)) k) i
  have ht (k) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (t k) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact contDiffAt_pi.mp (smooth_tension (hF.contDiffAt (hU.mem_nhds hy)) (hD y hy)) k
  have hn : (fun y => ∑ k, a k y * t k y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have h := (hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    simp only [a,t,derivative_component h]
    exact tension_normal_basis hU hF hD hy i
  trans J (fun y => ∑ k, a k y * t k y) w x
  · apply sum_data j0 js s0 ss pm ha ht w
    · exact fun k => shift_one js e hw _ i
    · exact fun _ _ h => e _ _ (by omega)
  · rw [word_local j0 js hn, word_const j0 js]
    simp

lemma first_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) F x) (v : Fin m → ℝ) :
    (fun k => ∑ i, v i * E (fun y => F y k) [i]) = fderiv ℝ F x v := by
  rw [linear_expansion (fderiv ℝ F x) v]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e _ _ (by simp), js, j0, derivative_component (hf.differentiableAt (by simp))]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

lemma gram_bound {ι : Type} [Fintype ι]
    (A : ι → Fin n → ℝ) (G : Matrix ι ι ℝ)
    (h : ∀ i j, G i j = A i ⬝ᵥ A j) :
    G.PosSemidef ∧ G.rank ≤ n := by
  let M : Matrix ι (Fin n) ℝ := Matrix.of A
  have hg : G = M * Mᴴ := by
    ext i j
    simp [h, M, Matrix.mul_apply, dotProduct]
  rw [hg]
  exact ⟨Matrix.posSemidef_self_mul_conjTranspose M,
    (Matrix.rank_mul_le_left _ _).trans (by simpa using M.rank_le_card_width)⟩

lemma list_sum_commute {ι : Type} [Fintype ι] {α : Type}
    (l : List α) (a : α → ι → ℝ) :
    (l.map fun z => ∑ i, a z i).sum = ∑ i, (l.map fun z => a z i).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}

lemma dot_data
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (a b : List (Fin m) → Fin n → ℝ) (w : List (Fin m)) :
    ((S w).map fun p => a p.1 ⬝ᵥ b p.2).sum =
      ∑ k, P (fun u => a u k) (fun u => b u k) w := by
  simp only [pm, dotProduct, list_sum_commute]

lemma product_projection
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (a : List (Fin m) → ℝ) (b : List (Fin m) → Fin n → ℝ) (z : Fin n → ℝ)
    (w : List (Fin m)) :
    P a (fun u => b u ⬝ᵥ z) w =
      ∑ k, P a (fun u => b u k) w * z k := by
  simp only [pm, dotProduct, Finset.mul_sum, list_sum_commute,
    ← mul_assoc, List.sum_map_mul_right]

variable {I : Fin m → Fin m → List (Fin m) → ℝ}
    {B : Fin m → List (Fin m) → ℝ}
    {L : (List (Fin m) → ℝ) → List (Fin m) → ℝ}

lemma project_laplace
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (hl : ∀ a w, L a w =
      (∑ i, ∑ j, P (I i j) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (B j) (fun u => a (j :: u)) w)
    (a : List (Fin m) → Fin n → ℝ) (z : Fin n → ℝ) (w : List (Fin m)) :
    L (fun u => a u ⬝ᵥ z) w =
      ∑ k, L (fun u => a u k) w * z k := by
  rw [hl]
  simp only [hl, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_comm (f := fun k i => ∑ j,
      P (I i j) (fun u => a (j :: i :: u) k) w * z k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (f := fun k j =>
      P (I i j) (fun u => a (j :: i :: u) k) w * z k)]
    exact Finset.sum_congr rfl fun j _ =>
      product_projection pm (I i j) (fun u => a (j :: i :: u)) z w
  · rw [Finset.sum_comm (f := fun k j => P (B j) (fun u => a (j :: u) k) w * z k)]
    exact Finset.sum_congr rfl fun j _ =>
      product_projection pm (B j) (fun u => a (j :: u)) z w

lemma dot_linear (v u : Fin m → ℝ) (a b : Fin m → Fin n → ℝ) :
    (∑ i, ∑ j, v i * u j * (a i ⬝ᵥ b j)) =
      (∑ i, v i • a i) ⬝ᵥ (∑ j, u j • b j) := by
  rw [sum_dotProduct]
  simp only [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc, mul_left_comm]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}
variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}
variable {A : Bool → List (Fin m) → Fin n → ℝ}
    {K : Bool → Bool → List (Fin m) → List (Fin m) → ℝ}
variable {V : Fin m → Fin m → ℝ} {c : Fin m → ℝ}

lemma first_vector
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) F x) (v : Fin m → ℝ) :
    (∑ i, v i • (fun k => E (fun y => F y k) [i])) = fderiv ℝ F x v := by
  rw [← first_data j0 js e hf v]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

lemma spectrum_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hA : ∀ u, A false u = fun k => E (fun y => F y k) u)
    (hT : ∀ u, A true u = fun k => E (fun y => laplaceBeltramiVec F F y k) u)
    (hk : ∀ t s u v, K t s u v = A t u ⬝ᵥ A s v)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) F x)
    (hd : (inducedMetric F x).det ≠ 0)
    (hv : ∀ i w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (V i) =
      c i * (fderiv ℝ F x w ⬝ᵥ fderiv ℝ F x (V i)))
    (ho : ∀ i j, fderiv ℝ F x (V i) ⬝ᵥ fderiv ℝ F x (V j) = if i = j then 1 else 0) :
    let M := fun (s : Bool) (i j : Fin m) =>
      ∑ a, ∑ u, V i a * V j u * K false s [a] [u]
    let r := fun i : Fin m => ∑ a, V i a * K true true [a] []
    (∀ i j, M false i j = if i = j then 1 else 0) ∧
    (∀ i j, M true i j = if i = j then c j else 0) ∧
    ∀ i, r i = fderiv ℝ (laplaceBeltramiVec F F) x (V i) ⬝ᵥ laplaceBeltramiVec F F x := by
  intro M r
  have ht := smooth_tension hf hd
  have h₁ (v : Fin m → ℝ) :
      (∑ i, v i • A false [i]) = fderiv ℝ F x v := by
    simp only [hA]
    exact first_vector j0 js e hf v
  have h₂ (v : Fin m → ℝ) :
      (∑ i, v i • A true [i]) = fderiv ℝ (laplaceBeltramiVec F F) x v := by
    simp only [hT]
    exact first_vector j0 js e ht v
  have h₀ : A true [] = laplaceBeltramiVec F F x := by
    rw [hT]
    funext k
    rw [e _ _ (by simp), j0]
  have hm (s : Bool) (i j) : M s i j = (∑ a, V i a • A false [a]) ⬝ᵥ
      (∑ a, V j a • A s [a]) := by
    simp only [M, hk]
    exact dot_linear (V i) (V j) (fun a => A false [a]) (fun a => A s [a])
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [hm, h₁, h₁, ho]
  · intro i j
    rw [hm, h₁, h₂, hv, ho]
    split <;> simp
  · intro i
    rw [← h₂, ← h₀, sum_dotProduct]
    simp only [r, hk, smul_dotProduct, smul_eq_mul]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {J : ((Fin m → ℝ) → ℝ) → List (Fin m) → (Fin m → ℝ) → ℝ}
variable {S : List (Fin m) → List (List (Fin m) × List (Fin m))}
    {P : (List (Fin m) → ℝ) → (List (Fin m) → ℝ) → List (Fin m) → ℝ}
variable {E : ((Fin m → ℝ) → ℝ) → List (Fin m) → ℝ} {d : ℕ}
variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {b : Fin m → (Fin m → ℝ) → ℝ}
variable {U : Set (Fin m → ℝ)}
variable {A : Bool → List (Fin m) → Fin n → ℝ}
    {K : Bool → Bool → List (Fin m) → List (Fin m) → ℝ}
variable {L : (List (Fin m) → ℝ) → List (Fin m) → ℝ}

set_option maxHeartbeats 1200000 in
lemma field_data
    (j0 : ∀ a, J a [] = a)
    (js : ∀ a i w, J a (i :: w) =
      J (fun y => fderiv ℝ a y (Pi.single i 1)) w)
    (s0 : S [] = [([], [])])
    (ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)))
    (pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum)
    (e : ∀ a (u : List (Fin m)), u.length ≤ d + 2 → E a u = J a u x)
    (hb : ∀ j y, b j y = (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1))
    (hA : ∀ u, A false u = fun k => E (fun y => F y k) u)
    (hT : ∀ u, A true u = fun k => E (fun y => laplaceBeltramiVec F F y k) u)
    (hk : ∀ t s u v, K t s u v = A t u ⬝ᵥ A s v)
    (hl : ∀ a w, L a w =
      (∑ i, ∑ j, P (E (fun y => (inducedMetric F y)⁻¹ i j)) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (E (b j)) (fun u => a (j :: u)) w)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0)
    (hx : x ∈ U) {w : List (Fin m)} (hw : w.length ≤ d) :
    (∀ i j, E (fun y => inducedMetric F y i j) w = ((S w).map
      (fun p => K false false (i :: p.1) (j :: p.2))).sum) ∧
    (∀ i j, (∑ l, P (E (fun y => inducedMetric F y i l))
        (E (fun y => (inducedMetric F y)⁻¹ l j)) w) =
      if w = [] then (if i = j then 1 else 0) else 0) ∧
    (∀ i, ((S w).map (fun p => K false true (i :: p.1) p.2)).sum = 0) ∧
    (∀ z : Fin n → ℝ, L (fun u => A false u ⬝ᵥ z) w = A true w ⬝ᵥ z ∧
      L (fun u => A true u ⬝ᵥ z) w = 0) := by
  have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) F y :=
    (hU.eventually_mem hx).mono fun _ h => hF.contDiffAt (hU.mem_nhds h)
  have hd : ∀ᶠ y in 𝓝 x, (inducedMetric F y).det ≠ 0 :=
    (hU.eventually_mem hx).mono fun y h => hD y h
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (laplaceBeltramiVec F F) y :=
    (hn.and hd).mono fun _ h => smooth_tension h.1 h.2
  refine ⟨?_, inverse_data j0 js s0 ss pm e hn hd hw, ?_, ?_⟩
  · intro i j
    simp only [hk]
    rw [dot_data pm (fun u => A false (i :: u)) (fun u => A false (j :: u))]
    simp only [hA]
    exact metric_data j0 js s0 ss pm e hn hw i j
  · intro i
    simp only [hk]
    rw [dot_data pm (fun u => A false (i :: u)) (A true)]
    simp only [hA, hT]
    exact normal_data j0 js s0 ss pm e hU hF hD hx hw i
  · intro z
    rw [project_laplace pm hl, project_laplace pm hl]
    have h₁ (k : Fin n) : L (fun u => A false u k) w = A true w k := by
      simp only [hl, hA, hT]
      exact laplace_data j0 js s0 ss pm e hb hn hd
        (hn.mono fun _ h => contDiffAt_pi.mp h k) hw
    have h₂ (k : Fin n) : L (fun u => A true u k) w = 0 := by
      simp only [hl, hT]
      rw [laplace_data j0 js s0 ss pm e hb hn hd
        (ht.mono fun _ h => contDiffAt_pi.mp h k) hw]
      have hz : laplaceBeltrami F (fun y => laplaceBeltramiVec F F y k) =ᶠ[𝓝 x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact congrFun (hB y hy) k
      rw [e _ _ (by omega), word_local j0 js hz, word_const j0 js]
      simp
    simp only [h₁, h₂, zero_mul, Finset.sum_const_zero, dotProduct, and_self]

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}
variable {V : Fin m → Fin m → ℝ} {c : Fin m → ℝ}

set_option maxHeartbeats 2400000 in
lemma chart_jets
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0)
    (hx : x ∈ U)
    (hv : ∀ i w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (V i) =
      c i * (fderiv ℝ F x w ⬝ᵥ fderiv ℝ F x (V i)))
    (ho : ∀ i j, fderiv ℝ F x (V i) ⬝ᵥ fderiv ℝ F x (V j) = if i = j then 1 else 0)
    (d : ℕ) :
    let W := {w : List (Fin m) // w.length ≤ d + 2}
    letI : Fintype W := (List.finite_length_le (Fin m) (d + 2)).fintype
    let Z := Bool × W
    let read := fun (a : W → ℝ) (u : List (Fin m)) =>
      if h : u.length ≤ d + 2 then a ⟨u, h⟩ else 0
    let sym := fun (a : W → ℝ) => ∀ u v : W, u.val.Perm v.val → a u = a v
    let S := fun w : List (Fin m) =>
      w.foldr (fun i ps => ps.map (fun p => (i :: p.1, p.2)) ++
        ps.map (fun p => (p.1, i :: p.2))) [([], [])]
    let P := fun (a b : List (Fin m) → ℝ) (w : List (Fin m)) =>
      ((S w).map (fun p => a p.1 * b p.2)).sum
    ∃ (G : Matrix Z Z ℝ) (g h : Fin m → Fin m → W → ℝ) (b : Fin m → W → ℝ),
    let C := fun (t : Bool) (z : Z) => read (fun w => G (t,w) z)
    let K := fun (t s : Bool) (u : List (Fin m)) => read (fun v => C t (s,v) u)
    let L := fun (a : List (Fin m) → ℝ) (w : List (Fin m)) =>
      (∑ i, ∑ j, P (read (h i j)) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (read (b j)) (fun u => a (j :: u)) w
    G.rank ≤ n ∧
    G.PosSemidef ∧
    (∀ t z, sym (fun u => G (t,u) z)) ∧
    (∀ i j, sym (g i j) ∧ sym (h i j)) ∧ (∀ j, sym (b j)) ∧
    (∀ w : W, w.val.length ≤ d →
      (∀ i j, g i j w = ((S w.val).map
        (fun p => K false false (i :: p.1) (j :: p.2))).sum) ∧
      (∀ i j, (∑ l, P (read (g i l)) (read (h l j)) w.val) =
        if w.val = [] then (if i = j then 1 else 0) else 0) ∧
      (∀ i, ((S w.val).map (fun p => K false true (i :: p.1) p.2)).sum = 0) ∧
      (∀ z, L (C false z) w.val = C true z w.val ∧ L (C true z) w.val = 0)) ∧
    let M := fun (s : Bool) (i j : Fin m) =>
      ∑ a, ∑ u, V i a * V j u * K false s [a] [u]
    let r := fun i : Fin m => ∑ a, V i a * K true true [a] []
    (∀ i j, M false i j = if i = j then 1 else 0) ∧
    (∀ i j, M true i j = if i = j then c j else 0) ∧
    ∀ i, r i = fderiv ℝ (laplaceBeltramiVec F F) x (V i) ⬝ᵥ laplaceBeltramiVec F F x := by
  intro W Z read sym S P
  let _ : Fintype W := (List.finite_length_le (Fin m) (d + 2)).fintype
  let J := fun (f : (Fin m → ℝ) → ℝ) (w : List (Fin m)) =>
    w.foldl (fun a i y => fderiv ℝ a y (Pi.single i 1)) f
  have j0 : ∀ f, J f [] = f := fun _ => rfl
  have js : ∀ f i w, J f (i :: w) = J (fun y => fderiv ℝ f y (Pi.single i 1)) w :=
    fun _ _ _ => rfl
  have s0 : S [] = [([], [])] := rfl
  have ss : ∀ i w, S (i :: w) =
      (S w).map (fun p => (i :: p.1, p.2)) ++ (S w).map (fun p => (p.1, i :: p.2)) :=
    fun _ _ => rfl
  have pm : ∀ a b w, P a b w = ((S w).map (fun p => a p.1 * b p.2)).sum :=
    fun _ _ _ => rfl
  let raw := fun f (w : W) => J f w.val x
  let E := fun f => read (raw f)
  have e : ∀ f (u : List (Fin m)), u.length ≤ d + 2 → E f u = J f u x := by
    intro f u h
    simp only [E, read, dif_pos h, raw]
  let drift := fun (j : Fin m) y => (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1)
  have hb : ∀ j y, drift j y = (1 / Real.sqrt (inducedMetric F y).det) *
      ∑ i, fderiv ℝ (fun z => Real.sqrt (inducedMetric F z).det *
        (inducedMetric F z)⁻¹ i j) y (Pi.single i 1) := fun _ _ => rfl
  let g := fun i j => raw (fun y => inducedMetric F y i j)
  let h := fun i j => raw (fun y => (inducedMetric F y)⁻¹ i j)
  let b := fun j => raw (drift j)
  let Y := fun (t : Bool) => if t then laplaceBeltramiVec F F else F
  let X := fun (z : Z) (k : Fin n) => raw (fun y => Y z.1 y k) z.2
  let G : Matrix Z Z ℝ := Matrix.of (fun z z' => X z ⬝ᵥ X z')
  let A := fun (t : Bool) u (k : Fin n) => E (fun y => Y t y k) u
  have hA : ∀ u, A false u = fun k => E (fun y => F y k) u := fun _ => rfl
  have hT : ∀ u, A true u = fun k => E (fun y => laplaceBeltramiVec F F y k) u := fun _ => rfl
  refine ⟨G, g, h, b, ?_⟩
  intro C K L
  have ax (t : Bool) (u : W) : A t u.val = X (t,u) := by
    funext k
    exact e _ _ u.property
  have az (t : Bool) (u : List (Fin m)) (hu : ¬ u.length ≤ d + 2) : A t u = 0 := by
    funext k
    simp only [A, E, read, dif_neg hu, Pi.zero_apply]
  have hc (t : Bool) (z : Z) : C t z = fun u => A t u ⬝ᵥ X z := by
    funext u
    by_cases hu : u.length ≤ d + 2
    · rw [show A t u = X (t,⟨u,hu⟩) from ax t ⟨u,hu⟩]
      simp only [C, read, dif_pos hu, G, Matrix.of_apply]
    · simp only [C, read, dif_neg hu, az _ _ hu, zero_dotProduct]
  have hk : ∀ t s u v, K t s u v = A t u ⬝ᵥ A s v := by
    intro t s u v
    by_cases hv : v.length ≤ d + 2
    · rw [show A s v = X (s,⟨v,hv⟩) from ax s ⟨v,hv⟩]
      simp only [K, read, dif_pos hv, hc]
    · simp only [K, read, dif_neg hv, az _ _ hv, dotProduct_zero]
  have hl : ∀ a w, L a w =
      (∑ i, ∑ j, P (E (fun y => (inducedMetric F y)⁻¹ i j)) (fun u => a (j :: i :: u)) w) +
        ∑ j, P (E (drift j)) (fun u => a (j :: u)) w := fun _ _ => rfl
  have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) F y :=
    (hU.eventually_mem hx).mono fun _ h => hF.contDiffAt (hU.mem_nhds h)
  have hd : ∀ᶠ y in 𝓝 x, (inducedMetric F y).det ≠ 0 :=
    (hU.eventually_mem hx).mono fun y h => hD y h
  have ht : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (laplaceBeltramiVec F F) y :=
    (hn.and hd).mono fun _ h => smooth_tension h.1 h.2
  have hs (f : (Fin m → ℝ) → ℝ) (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y) :
      sym (raw f) := fun _ _ hp => word_symmetry j0 js hf hp
  have gy (t : Bool) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) (Y t) y := by
    cases t
    · exact hn
    · exact ht
  have hg := gram_bound X G (fun _ _ => rfl)
  refine ⟨hg.2, hg.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro t z u v hp
    have hh : X (t,u) = X (t,v) := by
      funext k
      exact hs (fun y => Y t y k) ((gy t).mono fun _ hy => contDiffAt_pi.mp hy k) u v hp
    change X (t,u) ⬝ᵥ X z = X (t,v) ⬝ᵥ X z
    rw [hh]
  · intro i j
    exact ⟨hs _ (hn.mono fun _ hy => smooth_metric hy i j),
      hs _ ((hn.and hd).mono fun _ hy => smooth_inverse hy.1 hy.2 i j)⟩
  · exact fun j => hs _ ((hn.and hd).mono fun _ hy => smooth_drift hb hy.1 hy.2 j)
  · intro w hw
    obtain ⟨h₁,h₂,h₃,h₄⟩ :=
      field_data j0 js s0 ss pm e hb hA hT hk hl hU hF hD hB hx hw
    refine ⟨?_, h₂, h₃, ?_⟩
    · intro i j
      exact (e (fun y => inducedMetric F y i j) _ w.property).symm.trans (h₁ i j)
    · intro z
      rw [hc, hc]
      exact h₄ (X z)
  · exact spectrum_data j0 js e hA hT hk hn.self_of_nhds hd.self_of_nhds hv ho

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}

/- Work on a positive Rayleigh patch. No eigenbasis has to depend
   continuously on the point. -/
lemma regular_positive
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0)
    (hx : x ∈ U) {v : Fin m → ℝ}
    (hp : 0 < fderiv ℝ F x v ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x v) :
    ∃ y ∈ U, 0 < fderiv ℝ F y v ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) y v ∧
      ∃ w, fderiv ℝ (laplaceBeltramiVec F F) y w ⬝ᵥ laplaceBeltramiVec F F y ≠ 0 := by
  have hf := hF.contDiffAt (hU.mem_nhds hx)
  have ht := smooth_tension hf (hD x hx)
  have hc : ContinuousAt (fun y => fderiv ℝ F y v ⬝ᵥ
      fderiv ℝ (laplaceBeltramiVec F F) y v) x := by
    unfold dotProduct
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) _ x from ContDiffAt.sum fun k _ =>
      (contDiffAt_pi.mp ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        (contDiffAt_const (c := v))) k).mul
      (contDiffAt_pi.mp ((ht.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        (contDiffAt_const (c := v))) k)).continuousAt
  have hV : {y | y ∈ U ∧ 0 < fderiv ℝ F y v ⬝ᵥ
      fderiv ℝ (laplaceBeltramiVec F F) y v} ∈ 𝓝 x :=
    inter_mem (hU.mem_nhds hx) (hc.eventually (lt_mem_nhds hp))
  obtain ⟨V, hv, ho, h₀⟩ := mem_nhds_iff.mp hV
  have he : V ⊆ U := fun _ h => (hv h).1
  have hn : ¬ ∀ y ∈ V, laplaceBeltramiVec F F y = 0 := by
    intro h
    exact hp.ne' (zero_shape hU hF hD hx (h x h₀) v)
  obtain ⟨y, hy, hw⟩ := radial_witness ho (hF.mono he)
    (fun z h => hD z (he h)) (fun z h => hB z (he h)) hn
  exact ⟨y, he hy, (hv hy).2, hw⟩

end

section
variable {m n : ℕ} {x : Fin m → ℝ}

variable {F : (Fin m → ℝ) → (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)}
variable {V : Fin m → Fin m → ℝ} {c : Fin m → ℝ}

/- The two rank bounds may use completely different orders. An actual
   immersion would give a witness of rank at most n at either order. -/
set_option maxHeartbeats 1500000 in
lemma spectral_cases (h₁ : H1) (h₂ : H2) (hm : 1 ≤ m)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0)
    (hx : x ∈ U)
    (hv : ∀ i w, fderiv ℝ F x w ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x (V i) =
      c i * (fderiv ℝ F x w ⬝ᵥ fderiv ℝ F x (V i)))
    (ho : ∀ i j, fderiv ℝ F x (V i) ⬝ᵥ fderiv ℝ F x (V j) = if i = j then 1 else 0)
    (hr : ∃ i, fderiv ℝ (laplaceBeltramiVec F F) x (V i) ⬝ᵥ
      laplaceBeltramiVec F F x ≠ 0) : ∀ i, c i ≤ 0 := by
  intro i
  by_contra! hi
  by_cases hs : ∃ j, 0 < c j ∧ fderiv ℝ (laplaceBeltramiVec F F) x (V j) ⬝ᵥ
      laplaceBeltramiVec F F x ≠ 0
  · obtain ⟨j,hj,hv'⟩ := hs
    obtain ⟨d,hd⟩ := h₁ m hm (n+1)
    obtain ⟨G,g,h,b,hn,hg,ha,hb,hc,he,hm₁,hm₂,hr'⟩ :=
      chart_jets hU hF hD hB hx hv ho d
    have hq := hd G g h b hg ha hb hc he V c hm₁ hm₂
      ⟨j, hj, fun h0 => hv' ((hr' j).symm.trans h0)⟩
    exact Nat.not_succ_le_self n (hq.trans hn)
  · obtain ⟨j,hj⟩ := hr
    obtain ⟨d,hd⟩ := h₂ m hm (n+1)
    obtain ⟨G,g,h,b,hn,hg,ha,hb,hc,he,hm₁,hm₂,hr'⟩ :=
      chart_jets hU hF hD hB hx hv ho d
    have hq := hd G g h b hg ha hb hc he V c hm₁ hm₂ ⟨i, hi⟩
      ⟨j, fun h0 => hj ((hr' j).symm.trans h0)⟩
      (fun k hk => (hr' k).trans (Classical.byContradiction fun h0 => hs ⟨k,hk,h0⟩))
    exact Nat.not_succ_le_self n (hq.trans hn)

lemma rank_forces_sign (h₁ : H1) (h₂ : H2) (hm : 1 ≤ m)
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hD : ∀ y ∈ U, (inducedMetric F y).det ≠ 0)
    (hB : ∀ y ∈ U, laplaceBeltramiVec F (laplaceBeltramiVec F F) y = 0)
    (hx : x ∈ U) (v : Fin m → ℝ) :
    fderiv ℝ F x v ⬝ᵥ fderiv ℝ (laplaceBeltramiVec F F) x v ≤ 0 := by
  by_contra! hp
  obtain ⟨y,hy,hp',hr⟩ := regular_positive hU hF hD hB hx hp
  obtain ⟨U',c',he,ho⟩ := shape_spectrum hU hF hD hy
  have hs := spectral_cases h₁ h₂ hm hU hF hD hB hy he ho (radial_axis U' hr)
  exact hp'.not_ge (spectrum_sign he ho hs v)

theorem main : H1 → H2 → OMA.R_chen_biharmonic_submanifold_conjecture_R1.H1 := by
  intro h₁ h₂ a ha
  refine ⟨0, ?_⟩
  intro m n hm _ _ _ x F U T D R hF hD hB _ c hc r X hX hO
  by_cases hr : r = 0
  · simp [hr]
  have hx : x ∈ U := Metric.mem_ball_self (by positivity)
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  have hs : D x (X i) ⬝ᵥ R x (X i) ≤ 0 :=
    rank_forces_sign h₁ h₂ hm Metric.isOpen_ball hF hD hB hx (X i)
  rw [hX, hO, if_pos rfl, mul_one] at hs
  exact False.elim (one_pos.not_ge (hc.trans (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg a) hs)))

end

end OMA.R_chen_biharmonic_submanifold_conjecture_R1_H1_R1
