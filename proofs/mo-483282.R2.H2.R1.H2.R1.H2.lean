import OMAReductions.R_mo_483282_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_483282_R2_H2_R1_H2_R1_H2

open OMA.S_mo_483282 (Point Coefficients partialAt christoffel)
open Set Filter
open scoped ContDiff BigOperators Topology Matrix

noncomputable def ricci {n : ℕ} (g : Coefficients n) (x : Point n) (i j : Fin n) : ℝ :=
  ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
    partialAt (fun y => christoffel g y k k j) x i +
    ∑ l, (christoffel g x k k l * christoffel g x l i j -
      christoffel g x k i l * christoffel g x l k j))

noncomputable def scalarCurv {n : ℕ} (g : Coefficients n) (x : Point n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * ricci g x a b

noncomputable def einstein {n : ℕ} (g : Coefficients n) (x : Point n) (i j : Fin n) : ℝ :=
  ricci g x i j - scalarCurv g x * g x i j / 2

noncomputable def riemann {n : ℕ} (g : Coefficients n) (x : Point n) (l k i j : Fin n) : ℝ :=
  partialAt (fun y => christoffel g y l j k) x i - partialAt (fun y => christoffel g y l i k) x j +
    ∑ m, (christoffel g x l i m * christoffel g x m j k -
      christoffel g x l j m * christoffel g x m i k)

noncomputable def covDerivRiemann {n : ℕ} (g : Coefficients n) (x : Point n)
    (m l k i j : Fin n) : ℝ :=
  partialAt (fun y => riemann g y l k i j) x m +
    ∑ p, christoffel g x l m p * riemann g x p k i j -
    ∑ p, christoffel g x p m k * riemann g x l p i j -
    ∑ p, christoffel g x p m i * riemann g x l k p j -
    ∑ p, christoffel g x p m j * riemann g x l k i p

-- Basic calculus helpers for `partialAt`

lemma partialAt_congr {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h : f₁ =ᶠ[𝓝 x] f₂) : partialAt f₁ x i = partialAt f₂ x i := by
  unfold partialAt
  rw [h.fderiv_eq]

lemma partialAt_const {n : ℕ} (c : ℝ) (x : Point n) (i : Fin n) :
    partialAt (fun _ => c) x i = 0 := by
  simp [partialAt]

lemma partialAt_add {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y + f₂ y) x i = partialAt f₁ x i + partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ + f₂) x (Pi.single i 1) = _
  rw [h]
  rfl

lemma partialAt_sub {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y - f₂ y) x i = partialAt f₁ x i - partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ - f₂) x (Pi.single i 1) = _
  rw [h]
  rfl

lemma partialAt_mul {n : ℕ} {f₁ f₂ : Point n → ℝ} {x : Point n} {i : Fin n}
    (h₁ : DifferentiableAt ℝ f₁ x) (h₂ : DifferentiableAt ℝ f₂ x) :
    partialAt (fun y => f₁ y * f₂ y) x i =
      partialAt f₁ x i * f₂ x + f₁ x * partialAt f₂ x i := by
  unfold partialAt
  have h := (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv
  change fderiv ℝ (f₁ * f₂) x (Pi.single i 1) = _
  rw [h]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma partialAt_div_const {n : ℕ} {f : Point n → ℝ} {x : Point n} {i : Fin n} {c : ℝ}
    (h : DifferentiableAt ℝ f x) :
    partialAt (fun y => f y / c) x i = partialAt f x i / c := by
  simp only [div_eq_mul_inv]
  rw [partialAt_mul h (differentiableAt_const _), partialAt_const, mul_zero, add_zero]

lemma partialAt_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Point n → ℝ)
    {x : Point n} {i : Fin n} (h : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    partialAt (fun y => ∑ a ∈ s, f a y) x i = ∑ a ∈ s, partialAt (f a) x i := by
  classical
  induction s using Finset.induction with
  | empty => simp [partialAt_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha' : DifferentiableAt ℝ (f a) x := h a (Finset.mem_insert_self a s)
    have hs' : DifferentiableAt ℝ (fun y => ∑ b ∈ s, f b y) x :=
      DifferentiableAt.fun_sum (fun b hb => h b (Finset.mem_insert_of_mem hb))
    rw [partialAt_add ha' hs', ih (fun b hb => h b (Finset.mem_insert_of_mem hb))]

lemma contDiffAt_partialAt {n : ℕ} {f : Point n → ℝ} {x : Point n} {i : Fin n}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun y => partialAt f y i) x := by
  unfold partialAt
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (m := ∞) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1

lemma contDiffOn_partialAt {n : ℕ} {Ω : Set (Point n)} {f : Point n → ℝ} {i : Fin n}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun y => partialAt f y i) Ω := by
  intro x hx
  exact (contDiffAt_partialAt (hf.contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt

lemma partialAt_comm {n : ℕ} {f : Point n → ℝ} {x : Point n} {i j : Fin n}
    (hf : ContDiffAt ℝ ∞ f x) :
    partialAt (fun y => partialAt f y j) x i = partialAt (fun y => partialAt f y i) x j := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have h1 : ∀ a b : Fin n, partialAt (fun y => partialAt f y b) x a =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    unfold partialAt
    let ev : (Point n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hcomp := (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (Pi.single a 1) = _
    rw [hcomp]
    rfl
  rw [h1 i j, h1 j i]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

-- Smoothness and basic algebraic identities

lemma contDiffOn_finset_prod {n : ℕ} {ι : Type*} {Ω : Set (Point n)} (s : Finset ι)
    (f : ι → Point n → ℝ) (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) Ω) :
    ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma contDiffOn_det {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) :
    ContDiffOn ℝ ∞ (fun x => (g x).det) Ω := by
  have hdet : (fun x => (g x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, g x (σ i) i := by
    ext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  apply ContDiffOn.sum
  intro σ _
  refine contDiffOn_const.mul ?_
  apply contDiffOn_finset_prod
  intro i _
  exact hg (σ i) i

lemma contDiffOn_adjugate {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (g x).adjugate i j) Ω := by
  have hadj : (fun x => (g x).adjugate i j) =
      fun x => ((g x).updateRow j (Pi.single i 1)).det := by
    ext x
    rw [Matrix.adjugate_apply]
  rw [hadj]
  apply contDiffOn_det
  intro a b
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]
    exact hg a b

lemma contDiffOn_inv {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i j) Ω := by
  have hinv : EqOn (fun x => (g x)⁻¹ i j) (fun x => ((g x).det)⁻¹ * (g x).adjugate i j) Ω := by
    intro x _
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ((contDiffOn_det hg).inv (fun x hx => (hdet x hx).ne_zero) |>.mul
    (contDiffOn_adjugate hg i j)).congr hinv

lemma contDiffOn_christoffel {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (l i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => christoffel g x l i j) Ω := by
  unfold christoffel
  refine (ContDiffOn.sum fun k _ => ?_).div_const 2
  refine (contDiffOn_inv hg hdet l k).mul ?_
  exact ((contDiffOn_partialAt hΩ (hg j k)).add (contDiffOn_partialAt hΩ (hg i k))).sub
    (contDiffOn_partialAt hΩ (hg i j))

lemma contDiffOn_riemann {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (l k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => riemann g x l k i j) Ω := by
  unfold riemann
  have hΓ := contDiffOn_christoffel hΩ hg hdet
  refine ((contDiffOn_partialAt hΩ (hΓ l j k)).sub (contDiffOn_partialAt hΩ (hΓ l i k))).add ?_
  apply ContDiffOn.sum
  intro m _
  exact ((hΓ l i m).mul (hΓ m j k)).sub ((hΓ l j m).mul (hΓ m i k))

lemma contDiffOn_ricci {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => ricci g x i j) Ω := by
  unfold ricci
  have hΓ := contDiffOn_christoffel hΩ hg hdet
  apply ContDiffOn.sum
  intro k _
  refine ((contDiffOn_partialAt hΩ (hΓ k i j)).sub (contDiffOn_partialAt hΩ (hΓ k k j))).add ?_
  apply ContDiffOn.sum
  intro l _
  exact ((hΓ k k l).mul (hΓ l i j)).sub ((hΓ k i l).mul (hΓ l k j))

lemma contDiffOn_scalarCurv {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hdet : ∀ x ∈ Ω, IsUnit (g x).det) :
    ContDiffOn ℝ ∞ (scalarCurv g) Ω := by
  unfold scalarCurv
  apply ContDiffOn.sum; intro a _
  apply ContDiffOn.sum; intro b _
  exact (contDiffOn_inv hg hdet a b).mul (contDiffOn_ricci hΩ hg hdet a b)

lemma christoffel_symm {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hsym : ∀ x ∈ Ω, (g x).IsSymm)
    {x : Point n} (hx : x ∈ Ω) (l i j : Fin n) :
    christoffel g x l i j = christoffel g x l j i := by
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have h1 : partialAt (fun y => g y i j) x k = partialAt (fun y => g y j i) x k := by
    apply partialAt_congr
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact Matrix.IsSymm.apply (hsym y hy) j i
  rw [h1]
  ring

lemma inv_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hsym : M.IsSymm) :
    (M⁻¹).IsSymm := by
  change (M⁻¹)ᵀ = M⁻¹
  rw [Matrix.transpose_nonsing_inv, hsym.eq]

lemma mul_inv_entry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hdet : IsUnit M.det)
    (i j : Fin n) :
    ∑ k, M i k * M⁻¹ k j = if i = j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv M hdet
  have h' := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h'

lemma inv_mul_entry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hdet : IsUnit M.det)
    (i j : Fin n) :
    ∑ k, M⁻¹ i k * M k j = if i = j then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul M hdet
  have h' := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using h'

-- Metric compatibility

lemma metric_compat {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (a b c : Fin n) :
    partialAt (fun y => g y b c) x a =
      ∑ d, (christoffel g x d a b * g x d c + christoffel g x d a c * g x b d) := by
  have hterm : ∀ u v : Fin n,
      ∑ d, christoffel g x d a u * g x d v =
        (partialAt (fun y => g y u v) x a + partialAt (fun y => g y a v) x u -
          partialAt (fun y => g y a u) x v) / 2 := by
    intro u v
    unfold christoffel
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    have : ∀ k : Fin n,
        ∑ d, (g x)⁻¹ d k *
            (partialAt (fun y => g y u k) x a + partialAt (fun y => g y a k) x u -
              partialAt (fun y => g y a u) x k) * g x d v =
        (∑ d, (g x)⁻¹ k d * g x d v) *
            (partialAt (fun y => g y u k) x a + partialAt (fun y => g y a k) x u -
              partialAt (fun y => g y a u) x k) := by
      intro k
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      have hi : (g x)⁻¹ d k = (g x)⁻¹ k d := (inv_symm (hsym x hx)).apply k d
      rw [hi]; ring
    simp_rw [this, inv_mul_entry (hdet x hx), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp
  rw [Finset.sum_add_distrib]
  have h2 : ∑ d, christoffel g x d a c * g x b d = ∑ d, christoffel g x d a c * g x d b := by
    apply Finset.sum_congr rfl
    intro d _
    rw [(hsym x hx).apply d b]
  rw [h2, hterm b c, hterm c b]
  have hcb : partialAt (fun y => g y c b) x a = partialAt (fun y => g y b c) x a := by
    apply partialAt_congr
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact (hsym y hy).apply b c
  rw [hcb]
  ring

lemma inv_metric_compat {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (a b c : Fin n) :
    partialAt (fun y => (g y)⁻¹ b c) x a =
      -∑ d, (christoffel g x b a d * (g x)⁻¹ d c + christoffel g x c a d * (g x)⁻¹ b d) := by
  have hdiff_g : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x := fun i j =>
    ((hg i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_inv : ∀ i j, DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := fun i j =>
    ((contDiffOn_inv hg hdet i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hzero : ∀ f : Fin n,
      ∑ e, (partialAt (fun y => (g y)⁻¹ b e) x a * g x e f +
        (g x)⁻¹ b e * partialAt (fun y => g y e f) x a) = 0 := by
    intro f
    have h1 : partialAt (fun y => ∑ e, (g y)⁻¹ b e * g y e f) x a = 0 := by
      have hcongr : (fun y => ∑ e, (g y)⁻¹ b e * g y e f) =ᶠ[𝓝 x]
          (fun _ => if b = f then (1 : ℝ) else 0) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact inv_mul_entry (hdet y hy) b f
      rw [partialAt_congr hcongr, partialAt_const]
    rw [← h1]
    rw [partialAt_sum _ _ (fun e _ => (hdiff_inv b e).fun_mul (hdiff_g e f))]
    apply Finset.sum_congr rfl
    intro e _
    exact (partialAt_mul (hdiff_inv b e) (hdiff_g e f)).symm
  have hsum : ∑ f, (∑ e, (partialAt (fun y => (g y)⁻¹ b e) x a * g x e f +
      (g x)⁻¹ b e * partialAt (fun y => g y e f) x a)) * (g x)⁻¹ f c = 0 := by
    simp [hzero]
  simp_rw [Finset.sum_mul, add_mul, Finset.sum_add_distrib] at hsum
  have hpart1 : ∑ f, ∑ e, partialAt (fun y => (g y)⁻¹ b e) x a * g x e f * (g x)⁻¹ f c =
      partialAt (fun y => (g y)⁻¹ b c) x a := by
    rw [Finset.sum_comm]
    trans ∑ e, partialAt (fun y => (g y)⁻¹ b e) x a * ∑ f, g x e f * (g x)⁻¹ f c
    · apply Finset.sum_congr rfl; intro e _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro f _; ring
    · simp [mul_inv_entry (hdet x hx)]
  have hpart2 : ∑ f, ∑ e, (g x)⁻¹ b e * partialAt (fun y => g y e f) x a * (g x)⁻¹ f c =
      ∑ d, (christoffel g x b a d * (g x)⁻¹ d c + christoffel g x c a d * (g x)⁻¹ b d) := by
    simp_rw [metric_compat hΩ hsym hdet hx a]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · -- ∑ f, ∑ e, ∑ d, g⁻¹ b e * (Γ^d_{af} * g_{ed}) * g⁻¹ f c = ∑ d, Γ^b_{ad} * g⁻¹ d c
      have h1 : ∀ f : Fin n,
          ∑ e, ∑ d, (g x)⁻¹ b e * (christoffel g x d a f * g x e d) * (g x)⁻¹ f c =
          christoffel g x b a f * (g x)⁻¹ f c := by
        intro f
        rw [Finset.sum_comm]
        trans ∑ d, (∑ e, (g x)⁻¹ b e * g x e d) * (christoffel g x d a f * (g x)⁻¹ f c)
        · apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; ring
        · simp [inv_mul_entry (hdet x hx)]
      simp_rw [h1]
    · -- ∑ f, ∑ e, ∑ d, g⁻¹ b e * (Γ^d_{ae} * g_{df}) * g⁻¹ f c = ∑ d, Γ^c_{ad} * g⁻¹ b d
      rw [Finset.sum_comm]
      have h2 : ∀ e : Fin n,
          ∑ f, ∑ d, (g x)⁻¹ b e * (christoffel g x d a e * g x d f) * (g x)⁻¹ f c =
          christoffel g x c a e * (g x)⁻¹ b e := by
        intro e
        rw [Finset.sum_comm]
        trans ∑ d, (∑ f, g x d f * (g x)⁻¹ f c) * (christoffel g x d a e * (g x)⁻¹ b e)
        · apply Finset.sum_congr rfl; intro d _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro f _; ring
        · simp [mul_inv_entry (hdet x hx)]
      simp_rw [h2]
  linarith

-- Algebraic symmetries of Riemann and Ricci tensors

lemma riemann_antisymm_last {n : ℕ} (g : Coefficients n) (x : Point n) (l k i j : Fin n) :
    riemann g x l k j i = -riemann g x l k i j := by
  unfold riemann
  rw [neg_add, ← Finset.sum_neg_distrib]
  have hsum : ∑ m, (christoffel g x l j m * christoffel g x m i k -
      christoffel g x l i m * christoffel g x m j k) =
      ∑ m, -(christoffel g x l i m * christoffel g x m j k -
      christoffel g x l j m * christoffel g x m i k) := by
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hsum]
  ring

lemma ricci_eq_contract_riemann {n : ℕ} (g : Coefficients n) (x : Point n) (j k : Fin n) :
    ricci g x j k = ∑ i, riemann g x i k i j := by
  unfold ricci riemann
  rfl

lemma riemann_first_bianchi {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hsym : ∀ x ∈ Ω, (g x).IsSymm)
    {x : Point n} (hx : x ∈ Ω) (l k i j : Fin n) :
    riemann g x l k i j + riemann g x l i j k + riemann g x l j k i = 0 := by
  unfold riemann
  have hsym_p : ∀ a b c : Fin n,
      partialAt (fun y => christoffel g y l a b) x c =
      partialAt (fun y => christoffel g y l b a) x c := by
    intro a b c
    apply partialAt_congr
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact christoffel_symm hΩ hsym hy l a b
  have h1 : partialAt (fun y => christoffel g y l k j) x i =
      partialAt (fun y => christoffel g y l j k) x i := hsym_p k j i
  have h2 : partialAt (fun y => christoffel g y l k i) x j =
      partialAt (fun y => christoffel g y l i k) x j := hsym_p k i j
  have h3 : partialAt (fun y => christoffel g y l i j) x k =
      partialAt (fun y => christoffel g y l j i) x k := hsym_p i j k
  have hs : ∀ m : Fin n,
      (christoffel g x l i m * christoffel g x m j k -
        christoffel g x l j m * christoffel g x m i k) +
      (christoffel g x l j m * christoffel g x m k i -
        christoffel g x l k m * christoffel g x m j i) +
      (christoffel g x l k m * christoffel g x m i j -
        christoffel g x l i m * christoffel g x m k j) = 0 := by
    intro m
    rw [christoffel_symm hΩ hsym hx m j k, christoffel_symm hΩ hsym hx m i k,
        christoffel_symm hΩ hsym hx m j i]
    ring
  have hsum : (∑ m, (christoffel g x l i m * christoffel g x m j k -
        christoffel g x l j m * christoffel g x m i k)) +
      (∑ m, (christoffel g x l j m * christoffel g x m k i -
        christoffel g x l k m * christoffel g x m j i)) +
      (∑ m, (christoffel g x l k m * christoffel g x m i j -
        christoffel g x l i m * christoffel g x m k j)) = 0 := by
    simp_rw [← Finset.sum_add_distrib, hs, Finset.sum_const_zero]
  linarith

lemma riemann_antisymm_first {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (a b c d : Fin n) :
    ∑ l, g x a l * riemann g x l b c d + ∑ l, g x b l * riemann g x l a c d = 0 := by
  have hΓ_diff : ∀ l i j, DifferentiableAt ℝ (fun y => christoffel g y l i j) x := fun l i j =>
    ((contDiffOn_christoffel hΩ hg hdet l i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hg_diff : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x := fun i j =>
    ((hg i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdd : ∀ u v : Fin n,
      partialAt (fun y => partialAt (fun z => g z a b) y v) x u =
      ∑ l, (partialAt (fun y => christoffel g y l v a) x u * g x l b +
        partialAt (fun y => christoffel g y l v b) x u * g x a l) +
      ∑ l, ∑ m, (christoffel g x l v a * christoffel g x m u l * g x m b +
        christoffel g x l v a * christoffel g x m u b * g x l m +
        christoffel g x l v b * christoffel g x m u a * g x m l +
        christoffel g x l v b * christoffel g x m u l * g x a m) := by
    intro u v
    have hcongr : (fun y => partialAt (fun z => g z a b) y v) =ᶠ[𝓝 x]
        fun y => ∑ l, (christoffel g y l v a * g y l b + christoffel g y l v b * g y a l) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact metric_compat hΩ hsym hdet hy v a b
    rw [partialAt_congr hcongr]
    rw [partialAt_sum _ _ (fun l _ =>
      ((hΓ_diff l v a).fun_mul (hg_diff l b)).fun_add ((hΓ_diff l v b).fun_mul (hg_diff a l)))]
    trans ∑ l, ((partialAt (fun y => christoffel g y l v a) x u * g x l b +
        partialAt (fun y => christoffel g y l v b) x u * g x a l) +
        ∑ m, (christoffel g x l v a * christoffel g x m u l * g x m b +
          christoffel g x l v a * christoffel g x m u b * g x l m +
          christoffel g x l v b * christoffel g x m u a * g x m l +
          christoffel g x l v b * christoffel g x m u l * g x a m))
    · apply Finset.sum_congr rfl; intro l _
      rw [partialAt_add ((hΓ_diff l v a).fun_mul (hg_diff l b)) ((hΓ_diff l v b).fun_mul (hg_diff a l)),
          partialAt_mul (hΓ_diff l v a) (hg_diff l b),
          partialAt_mul (hΓ_diff l v b) (hg_diff a l),
          metric_compat hΩ hsym hdet hx u l b,
          metric_compat hΩ hsym hdet hx u a l,
          Finset.mul_sum, Finset.mul_sum]
      have hcomb : ∑ m, christoffel g x l v a * (christoffel g x m u l * g x m b +
            christoffel g x m u b * g x l m) +
          ∑ m, christoffel g x l v b * (christoffel g x m u a * g x m l +
            christoffel g x m u l * g x a m) =
          ∑ m, (christoffel g x l v a * christoffel g x m u l * g x m b +
            christoffel g x l v a * christoffel g x m u b * g x l m +
            christoffel g x l v b * christoffel g x m u a * g x m l +
            christoffel g x l v b * christoffel g x m u l * g x a m) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro m _; ring
      linarith
    · rw [Finset.sum_add_distrib]
  have hcomm : partialAt (fun y => partialAt (fun z => g z a b) y d) x c -
      partialAt (fun y => partialAt (fun z => g z a b) y c) x d = 0 := by
    rw [partialAt_comm ((hg a b).contDiffAt (hΩ.mem_nhds hx)), sub_self]
  rw [hdd c d, hdd d c] at hcomm
  -- Compare LHS with hcomm
  unfold riemann
  simp_rw [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Symmetrize g x b l = g x l b and swap l <-> m in the quadratic sums!
  have hq1 : ∑ l, ∑ m, g x a l * (christoffel g x l c m * christoffel g x m d b -
      christoffel g x l d m * christoffel g x m c b) =
      ∑ l, ∑ m, (christoffel g x l d b * christoffel g x m c l * g x a m -
        christoffel g x l c b * christoffel g x m d l * g x a m) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro m _; ring
  have hq2 : ∑ l, ∑ m, g x b l * (christoffel g x l c m * christoffel g x m d a -
      christoffel g x l d m * christoffel g x m c a) =
      ∑ l, ∑ m, (christoffel g x l d a * christoffel g x m c l * g x m b -
        christoffel g x l c a * christoffel g x m d l * g x m b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro m _
    rw [(hsym x hx).apply m b]; ring
  have hcross : ∑ l, ∑ m, (christoffel g x l d a * christoffel g x m c b * g x l m +
      christoffel g x l d b * christoffel g x m c a * g x m l -
      (christoffel g x l c a * christoffel g x m d b * g x l m +
      christoffel g x l c b * christoffel g x m d a * g x m l)) = 0 := by
    have hpair : ∑ l, ∑ m, christoffel g x l d b * christoffel g x m c a * g x m l =
        ∑ l, ∑ m, christoffel g x l c a * christoffel g x m d b * g x l m := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro m _; ring
    have hpair2 : ∑ l, ∑ m, christoffel g x l c b * christoffel g x m d a * g x m l =
        ∑ l, ∑ m, christoffel g x l d a * christoffel g x m c b * g x l m := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro m _; ring
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  have hgb : ∀ l, g x b l = g x l b := fun l => (hsym x hx).apply l b
  have hlin : (∑ l, g x a l * partialAt (fun y => christoffel g y l d b) x c -
      ∑ l, g x a l * partialAt (fun y => christoffel g y l c b) x d) +
      (∑ l, g x b l * partialAt (fun y => christoffel g y l d a) x c -
      ∑ l, g x b l * partialAt (fun y => christoffel g y l c a) x d) =
      (∑ l, (partialAt (fun y => christoffel g y l d a) x c * g x l b +
        partialAt (fun y => christoffel g y l d b) x c * g x a l)) -
      (∑ l, (partialAt (fun y => christoffel g y l c a) x d * g x l b +
        partialAt (fun y => christoffel g y l c b) x d * g x a l)) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    rw [hgb l]; ring
  have hquad_comb : (∑ l, ∑ m, (christoffel g x l d a * christoffel g x m c l * g x m b +
        christoffel g x l d a * christoffel g x m c b * g x l m +
        christoffel g x l d b * christoffel g x m c a * g x m l +
        christoffel g x l d b * christoffel g x m c l * g x a m)) -
      (∑ l, ∑ m, (christoffel g x l c a * christoffel g x m d l * g x m b +
        christoffel g x l c a * christoffel g x m d b * g x l m +
        christoffel g x l c b * christoffel g x m d a * g x m l +
        christoffel g x l c b * christoffel g x m d l * g x a m)) =
      (∑ l, ∑ m, (christoffel g x l d b * christoffel g x m c l * g x a m -
        christoffel g x l c b * christoffel g x m d l * g x a m)) +
      (∑ l, ∑ m, (christoffel g x l d a * christoffel g x m c l * g x m b -
        christoffel g x l c a * christoffel g x m d l * g x m b)) +
      ∑ l, ∑ m, (christoffel g x l d a * christoffel g x m c b * g x l m +
        christoffel g x l d b * christoffel g x m c a * g x m l -
        (christoffel g x l c a * christoffel g x m d b * g x l m +
        christoffel g x l c b * christoffel g x m d a * g x m l)) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro m _; ring
  rw [hq1, hq2]
  linarith

lemma ricci_symm {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (j k : Fin n) :
    ricci g x j k = ricci g x k j := by
  have h1 : ∑ i, (riemann g x i k i j + riemann g x i i j k + riemann g x i j k i) = 0 := by
    simp [riemann_first_bianchi hΩ hsym hx]
  simp_rw [Finset.sum_add_distrib] at h1
  have hmid : ∑ i, riemann g x i i j k = 0 := by
    have hrewrite : ∑ i, riemann g x i i j k =
        ∑ i, ∑ a, ∑ l, (g x)⁻¹ i a * (g x a l * riemann g x l i j k) := by
      apply Finset.sum_congr rfl; intro i _
      trans ∑ l, (∑ a, (g x)⁻¹ i a * g x a l) * riemann g x l i j k
      · simp [inv_mul_entry (hdet x hx)]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro l _; ring
    rw [hrewrite]
    have hswap : ∑ i, ∑ a, ∑ l, (g x)⁻¹ i a * (g x a l * riemann g x l i j k) =
        ∑ i, ∑ a, (g x)⁻¹ i a * ∑ l, g x a l * riemann g x l i j k := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
    rw [hswap]
    have hneg : (∑ i, ∑ a, (g x)⁻¹ i a * ∑ l, g x a l * riemann g x l i j k) +
        (∑ i, ∑ a, (g x)⁻¹ i a * ∑ l, g x a l * riemann g x l i j k) = 0 := by
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro a _
      have hi : (g x)⁻¹ a i = (g x)⁻¹ i a := (inv_symm (hsym x hx)).apply i a
      have ha := riemann_antisymm_first hΩ hg hsym hdet hx a i j k
      rw [hi, ← mul_add, ha, mul_zero]
    linarith
  have hlast : ∑ i, riemann g x i j k i = -ricci g x k j := by
    rw [ricci_eq_contract_riemann, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    exact riemann_antisymm_last g x i j i k
  rw [← ricci_eq_contract_riemann, hmid, hlast] at h1
  linarith

-- Second Bianchi Identity

lemma second_bianchi {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (l k m i j : Fin n) :
    covDerivRiemann g x m l k i j + covDerivRiemann g x i l k j m +
      covDerivRiemann g x j l k m i = 0 := by
  have hΓ_cd : ∀ a b c, ContDiffAt ℝ ∞ (fun y => christoffel g y a b c) x := fun a b c =>
    (contDiffOn_christoffel hΩ hg hdet a b c).contDiffAt (hΩ.mem_nhds hx)
  have hΓ_diff : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel g y a b c) x := fun a b c =>
    (hΓ_cd a b c).differentiableAt (by simp)
  have hpΓ_diff : ∀ a b c d,
      DifferentiableAt ℝ (fun y => partialAt (fun z => christoffel g z a b c) y d) x :=
    fun a b c d => (contDiffAt_partialAt (hΓ_cd a b c)).differentiableAt (by simp)
  have hdR : ∀ u v w : Fin n,
      partialAt (fun y => riemann g y l k v w) x u =
        partialAt (fun y => partialAt (fun z => christoffel g z l w k) y v) x u -
        partialAt (fun y => partialAt (fun z => christoffel g z l v k) y w) x u +
        ∑ p, (partialAt (fun y => christoffel g y l v p) x u * christoffel g x p w k +
          christoffel g x l v p * partialAt (fun y => christoffel g y p w k) x u -
          partialAt (fun y => christoffel g y l w p) x u * christoffel g x p v k -
          christoffel g x l w p * partialAt (fun y => christoffel g y p v k) x u) := by
    intro u v w
    unfold riemann
    rw [partialAt_add ((hpΓ_diff l w k v).fun_sub (hpΓ_diff l v k w))
      (DifferentiableAt.fun_sum fun p _ =>
        ((hΓ_diff l v p).fun_mul (hΓ_diff p w k)).fun_sub ((hΓ_diff l w p).fun_mul (hΓ_diff p v k)))]
    rw [partialAt_sub (hpΓ_diff l w k v) (hpΓ_diff l v k w)]
    rw [partialAt_sum _ _ (fun p _ =>
      ((hΓ_diff l v p).fun_mul (hΓ_diff p w k)).fun_sub ((hΓ_diff l w p).fun_mul (hΓ_diff p v k)))]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [partialAt_sub ((hΓ_diff l v p).fun_mul (hΓ_diff p w k)) ((hΓ_diff l w p).fun_mul (hΓ_diff p v k)),
        partialAt_mul (hΓ_diff l v p) (hΓ_diff p w k),
        partialAt_mul (hΓ_diff l w p) (hΓ_diff p v k)]
    ring
  -- Part 1: the -Γ^p_{mi} R^l_{kpj} - Γ^p_{mj} R^l_{kip} terms cancel cyclically
  have hpart_ij : ∀ p : Fin n,
      -(christoffel g x p m i * riemann g x l k p j +
        christoffel g x p m j * riemann g x l k i p) +
      -(christoffel g x p i j * riemann g x l k p m +
        christoffel g x p i m * riemann g x l k j p) +
      -(christoffel g x p j m * riemann g x l k p i +
        christoffel g x p j i * riemann g x l k m p) = 0 := by
    intro p
    rw [christoffel_symm hΩ hsym hx p i m, christoffel_symm hΩ hsym hx p j m,
        christoffel_symm hΩ hsym hx p j i,
        riemann_antisymm_last g x l k p j, riemann_antisymm_last g x l k p m,
        riemann_antisymm_last g x l k p i]
    ring
  -- Part 2: second derivatives of Γ cancel cyclically by partialAt_comm
  have hpart_d2 :
      (partialAt (fun y => partialAt (fun z => christoffel g z l j k) y i) x m -
       partialAt (fun y => partialAt (fun z => christoffel g z l i k) y j) x m) +
      (partialAt (fun y => partialAt (fun z => christoffel g z l m k) y j) x i -
       partialAt (fun y => partialAt (fun z => christoffel g z l j k) y m) x i) +
      (partialAt (fun y => partialAt (fun z => christoffel g z l i k) y m) x j -
       partialAt (fun y => partialAt (fun z => christoffel g z l m k) y i) x j) = 0 := by
    rw [partialAt_comm (hΓ_cd l j k) (i := m) (j := i),
        partialAt_comm (hΓ_cd l i k) (i := m) (j := j),
        partialAt_comm (hΓ_cd l m k) (i := i) (j := j)]
    ring
  -- Part 3: Γ * ∂Γ terms cancel cyclically inside ∑ p
  have hpart_gdg : ∀ p : Fin n,
      (partialAt (fun y => christoffel g y l i p) x m * christoffel g x p j k +
       christoffel g x l i p * partialAt (fun y => christoffel g y p j k) x m -
       partialAt (fun y => christoffel g y l j p) x m * christoffel g x p i k -
       christoffel g x l j p * partialAt (fun y => christoffel g y p i k) x m +
       christoffel g x l m p * (partialAt (fun y => christoffel g y p j k) x i -
         partialAt (fun y => christoffel g y p i k) x j) -
       christoffel g x p m k * (partialAt (fun y => christoffel g y l j p) x i -
         partialAt (fun y => christoffel g y l i p) x j)) +
      (partialAt (fun y => christoffel g y l j p) x i * christoffel g x p m k +
       christoffel g x l j p * partialAt (fun y => christoffel g y p m k) x i -
       partialAt (fun y => christoffel g y l m p) x i * christoffel g x p j k -
       christoffel g x l m p * partialAt (fun y => christoffel g y p j k) x i +
       christoffel g x l i p * (partialAt (fun y => christoffel g y p m k) x j -
         partialAt (fun y => christoffel g y p j k) x m) -
       christoffel g x p i k * (partialAt (fun y => christoffel g y l m p) x j -
         partialAt (fun y => christoffel g y l j p) x m)) +
      (partialAt (fun y => christoffel g y l m p) x j * christoffel g x p i k +
       christoffel g x l m p * partialAt (fun y => christoffel g y p i k) x j -
       partialAt (fun y => christoffel g y l i p) x j * christoffel g x p m k -
       christoffel g x l i p * partialAt (fun y => christoffel g y p m k) x j +
       christoffel g x l j p * (partialAt (fun y => christoffel g y p i k) x m -
         partialAt (fun y => christoffel g y p m k) x i) -
       christoffel g x p j k * (partialAt (fun y => christoffel g y l i p) x m -
         partialAt (fun y => christoffel g y l m p) x i)) = 0 := by
    intro p; ring
  -- Part 4: Γ * Γ * Γ terms cancel cyclically inside ∑ p, ∑ q (after swapping p <-> q in the second block)
  have hpart_ggg :
      (∑ p, ∑ q, (christoffel g x l m p * (christoffel g x p i q * christoffel g x q j k -
         christoffel g x p j q * christoffel g x q i k) +
       christoffel g x l i p * (christoffel g x p j q * christoffel g x q m k -
         christoffel g x p m q * christoffel g x q j k) +
       christoffel g x l j p * (christoffel g x p m q * christoffel g x q i k -
         christoffel g x p i q * christoffel g x q m k))) -
      (∑ p, ∑ q, (christoffel g x p m k * (christoffel g x l i q * christoffel g x q j p -
         christoffel g x l j q * christoffel g x q i p) +
       christoffel g x p i k * (christoffel g x l j q * christoffel g x q m p -
         christoffel g x l m q * christoffel g x q j p) +
       christoffel g x p j k * (christoffel g x l m q * christoffel g x q i p -
         christoffel g x l i q * christoffel g x q m p))) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun p q => christoffel g x p m k * (christoffel g x l i q * christoffel g x q j p -
         christoffel g x l j q * christoffel g x q i p) +
       christoffel g x p i k * (christoffel g x l j q * christoffel g x q m p -
         christoffel g x l m q * christoffel g x q j p) +
       christoffel g x p j k * (christoffel g x l m q * christoffel g x q i p -
         christoffel g x l i q * christoffel g x q m p))]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro p _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro q _
    ring
  -- Assemble all four parts!
  have hexpand : ∀ u v w : Fin n,
      covDerivRiemann g x u l k v w =
        (partialAt (fun y => partialAt (fun z => christoffel g z l w k) y v) x u -
         partialAt (fun y => partialAt (fun z => christoffel g z l v k) y w) x u) +
        ∑ p, (partialAt (fun y => christoffel g y l v p) x u * christoffel g x p w k +
          christoffel g x l v p * partialAt (fun y => christoffel g y p w k) x u -
          partialAt (fun y => christoffel g y l w p) x u * christoffel g x p v k -
          christoffel g x l w p * partialAt (fun y => christoffel g y p v k) x u +
          christoffel g x l u p * (partialAt (fun y => christoffel g y p w k) x v -
            partialAt (fun y => christoffel g y p v k) x w) -
          christoffel g x p u k * (partialAt (fun y => christoffel g y l w p) x v -
            partialAt (fun y => christoffel g y l v p) x w)) +
        ∑ p, ∑ q, christoffel g x l u p * (christoffel g x p v q * christoffel g x q w k -
          christoffel g x p w q * christoffel g x q v k) -
        ∑ p, ∑ q, christoffel g x p u k * (christoffel g x l v q * christoffel g x q w p -
          christoffel g x l w q * christoffel g x q v p) +
        ∑ p, -(christoffel g x p u v * riemann g x l k p w +
          christoffel g x p u w * riemann g x l k v p) := by
    intro u v w
    unfold covDerivRiemann
    rw [hdR u v w]
    have hR1 : ∑ p, christoffel g x l u p * riemann g x p k v w =
        ∑ p, christoffel g x l u p * (partialAt (fun y => christoffel g y p w k) x v -
          partialAt (fun y => christoffel g y p v k) x w) +
        ∑ p, ∑ q, christoffel g x l u p * (christoffel g x p v q * christoffel g x q w k -
          christoffel g x p w q * christoffel g x q v k) := by
      unfold riemann
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hR2 : ∑ p, christoffel g x p u k * riemann g x l p v w =
        ∑ p, christoffel g x p u k * (partialAt (fun y => christoffel g y l w p) x v -
          partialAt (fun y => christoffel g y l v p) x w) +
        ∑ p, ∑ q, christoffel g x p u k * (christoffel g x l v q * christoffel g x q w p -
          christoffel g x l w q * christoffel g x q v p) := by
      unfold riemann
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hR1, hR2]
    have hsum1 : ∀ (a b c : Fin n → ℝ), (∑ p, a p) + (∑ p, b p) - (∑ p, c p) =
        ∑ p, (a p + b p - c p) := by
      intro a b c; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hsum2 : -(∑ p, christoffel g x p u v * riemann g x l k p w) -
        ∑ p, christoffel g x p u w * riemann g x l k v p =
        ∑ p, -(christoffel g x p u v * riemann g x l k p w +
          christoffel g x p u w * riemann g x l k v p) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at *
    linarith
  rw [hexpand m i j, hexpand i j m, hexpand j m i]
  have hsum_gdg : ∑ p, ((partialAt (fun y => christoffel g y l i p) x m * christoffel g x p j k +
       christoffel g x l i p * partialAt (fun y => christoffel g y p j k) x m -
       partialAt (fun y => christoffel g y l j p) x m * christoffel g x p i k -
       christoffel g x l j p * partialAt (fun y => christoffel g y p i k) x m +
       christoffel g x l m p * (partialAt (fun y => christoffel g y p j k) x i -
         partialAt (fun y => christoffel g y p i k) x j) -
       christoffel g x p m k * (partialAt (fun y => christoffel g y l j p) x i -
         partialAt (fun y => christoffel g y l i p) x j)) +
      (partialAt (fun y => christoffel g y l j p) x i * christoffel g x p m k +
       christoffel g x l j p * partialAt (fun y => christoffel g y p m k) x i -
       partialAt (fun y => christoffel g y l m p) x i * christoffel g x p j k -
       christoffel g x l m p * partialAt (fun y => christoffel g y p j k) x i +
       christoffel g x l i p * (partialAt (fun y => christoffel g y p m k) x j -
         partialAt (fun y => christoffel g y p j k) x m) -
       christoffel g x p i k * (partialAt (fun y => christoffel g y l m p) x j -
         partialAt (fun y => christoffel g y l j p) x m)) +
      (partialAt (fun y => christoffel g y l m p) x j * christoffel g x p i k +
       christoffel g x l m p * partialAt (fun y => christoffel g y p i k) x j -
       partialAt (fun y => christoffel g y l i p) x j * christoffel g x p m k -
       christoffel g x l i p * partialAt (fun y => christoffel g y p m k) x j +
       christoffel g x l j p * (partialAt (fun y => christoffel g y p i k) x m -
         partialAt (fun y => christoffel g y p m k) x i) -
       christoffel g x p j k * (partialAt (fun y => christoffel g y l i p) x m -
         partialAt (fun y => christoffel g y l m p) x i))) = 0 := by
    simp [hpart_gdg]
  have hsum_ij : ∑ p, (-(christoffel g x p m i * riemann g x l k p j +
        christoffel g x p m j * riemann g x l k i p) +
      -(christoffel g x p i j * riemann g x l k p m +
        christoffel g x p i m * riemann g x l k j p) +
      -(christoffel g x p j m * riemann g x l k p i +
        christoffel g x p j i * riemann g x l k m p)) = 0 :=
    Finset.sum_eq_zero (fun p _ => hpart_ij p)
  simp only [Finset.sum_add_distrib] at hsum_gdg hsum_ij hpart_ggg
  linarith

-- Contraction to Contracted Bianchi Identity (`H2`)

lemma contract_riemann_pair {n : ℕ} {Ω : Set (Point n)} {g : Coefficients n}
    (hΩ : IsOpen Ω) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω)
    (hsym : ∀ x ∈ Ω, (g x).IsSymm) (hdet : ∀ x ∈ Ω, IsUnit (g x).det)
    {x : Point n} (hx : x ∈ Ω) (i m : Fin n) :
    ∑ k, ∑ j, (g x)⁻¹ k j * riemann g x i k j m = -∑ a, (g x)⁻¹ i a * ricci g x a m := by
  have h1 : ∀ k j, riemann g x i k j m =
      ∑ a, ∑ l, (g x)⁻¹ i a * (g x a l * riemann g x l k j m) := by
    intro k j
    trans ∑ l, (∑ a, (g x)⁻¹ i a * g x a l) * riemann g x l k j m
    · simp [inv_mul_entry (hdet x hx)]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro l _; ring
  have h2 : ∑ k, ∑ j, (g x)⁻¹ k j * riemann g x i k j m =
      ∑ a, (g x)⁻¹ i a * ∑ k, ∑ j, (g x)⁻¹ k j * ∑ l, g x a l * riemann g x l k j m := by
    trans ∑ k, ∑ j, ∑ a, (g x)⁻¹ k j * ((g x)⁻¹ i a * ∑ l, g x a l * riemann g x l k j m)
    · apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      rw [h1 k j, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.sum_comm]
      trans ∑ j, ∑ a, ∑ k, (g x)⁻¹ k j * ((g x)⁻¹ i a * ∑ l, g x a l * riemann g x l k j m)
      · apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _; ring
  rw [h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro a _
  rw [← mul_neg]
  congr 1
  -- Show ∑ k, ∑ j, g⁻¹ k j * ∑ l, g a l * R^l_{kjm} = -ricci g x a m
  have hflip : ∀ k j, ∑ l, g x a l * riemann g x l k j m =
      ∑ l, g x k l * riemann g x l a m j := by
    intro k j
    have ha := riemann_antisymm_first hΩ hg hsym hdet hx a k j m
    have hb : ∑ l, g x k l * riemann g x l a m j = -(∑ l, g x k l * riemann g x l a j m) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro l _
      rw [riemann_antisymm_last g x l a j m]; ring
    linarith
  simp_rw [hflip]
  trans ∑ j, ∑ l, (∑ k, (g x)⁻¹ j k * g x k l) * riemann g x l a m j
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    have hi : (g x)⁻¹ k j = (g x)⁻¹ j k := (inv_symm (hsym x hx)).apply j k
    rw [hi]; ring
  · simp_rw [inv_mul_entry (hdet x hx), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ricci_symm hΩ hg hsym hdet hx a m, ricci_eq_contract_riemann, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    exact riemann_antisymm_last g x j a j m

theorem contracted_bianchi :
    ∀ (n : ℕ) (Ω : Set (Point n)) (g : Coefficients n),
      IsOpen Ω →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) Ω) →
      (∀ x ∈ Ω, (g x).IsSymm) →
      (∀ x ∈ Ω, IsUnit (g x).det) →
      ∀ x ∈ Ω, ∀ c : Fin n,
        let Γ := christoffel g
        let E := einstein g
        (∑ a, ∑ b, (g x)⁻¹ a b *
          (partialAt (fun y => E y b c) x a -
            ∑ d, Γ x d a b * E x d c -
            ∑ d, Γ x d a c * E x b d)) = 0 := by
  intro n Ω g hΩ hg hsym hdet x hx m
  have hdiff_inv : ∀ i j, DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := fun i j =>
    ((contDiffOn_inv hg hdet i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_g : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x := fun i j =>
    ((hg i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_R : ∀ l k i j, DifferentiableAt ℝ (fun y => riemann g y l k i j) x := fun l k i j =>
    ((contDiffOn_riemann hΩ hg hdet l k i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_Ric : ∀ i j, DifferentiableAt ℝ (fun y => ricci g y i j) x := fun i j =>
    ((contDiffOn_ricci hΩ hg hdet i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hdiff_S : DifferentiableAt ℝ (scalarCurv g) x :=
    ((contDiffOn_scalarCurv hΩ hg hdet).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  -- Step 1: Sum second_bianchi over l = i, multiply by g⁻¹ k j, sum over k, j
  have hsb : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i,
      (covDerivRiemann g x m i k i j + covDerivRiemann g x i i k j m +
        covDerivRiemann g x j i k m i) = 0 := by
    simp [second_bianchi hΩ hg hsym hdet hx]
  -- Evaluate each of the 3 pieces of ∑ k, ∑ j, g⁻¹ k j * ∑ i, covDerivRiemann
  -- Piece A: ∑ k, ∑ j, g⁻¹ k j * ∑ i, covDerivRiemann g x m i k i j = partialAt (scalarCurv g) x m
  have hA : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x m i k i j =
      partialAt (scalarCurv g) x m := by
    have hcovA : ∀ k j, ∑ i, covDerivRiemann g x m i k i j =
        partialAt (fun y => ricci g y j k) x m -
        ∑ p, christoffel g x p m k * ricci g x j p -
        ∑ p, christoffel g x p m j * ricci g x p k := by
      intro k j
      unfold covDerivRiemann
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ i, partialAt (fun y => riemann g y i k i j) x m =
          partialAt (fun y => ricci g y j k) x m := by
        rw [← partialAt_sum _ _ (fun i _ => hdiff_R i k i j)]
        rfl
      have h2 : ∑ i, ∑ p, christoffel g x i m p * riemann g x p k i j =
          ∑ i, ∑ p, christoffel g x p m i * riemann g x i k p j := by
        rw [Finset.sum_comm]
      have h3 : ∑ i, ∑ p, christoffel g x p m k * riemann g x i p i j =
          ∑ p, christoffel g x p m k * ricci g x j p := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.mul_sum, ← ricci_eq_contract_riemann]
      have h4 : ∑ i, ∑ p, christoffel g x p m j * riemann g x i k i p =
          ∑ p, christoffel g x p m j * ricci g x p k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.mul_sum, ← ricci_eq_contract_riemann]
      rw [h1, h2, h3, h4]
      ring
    simp_rw [hcovA]
    unfold scalarCurv
    rw [partialAt_sum _ _ (fun k _ => DifferentiableAt.fun_sum fun j _ =>
      (hdiff_inv k j).fun_mul (hdiff_Ric k j))]
    have hRHS : ∑ k, partialAt (fun y => ∑ j, (g y)⁻¹ k j * ricci g y k j) x m =
        ∑ k, ∑ j, (partialAt (fun y => (g y)⁻¹ k j) x m * ricci g x j k +
          (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m) := by
      apply Finset.sum_congr rfl; intro k _
      rw [partialAt_sum _ _ (fun j _ => (hdiff_inv k j).fun_mul (hdiff_Ric k j))]
      apply Finset.sum_congr rfl; intro j _
      rw [partialAt_mul (hdiff_inv k j) (hdiff_Ric k j), ricci_symm hΩ hg hsym hdet hx k j]
      have hcongr : (fun y => ricci g y k j) =ᶠ[𝓝 x] (fun y => ricci g y j k) := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        exact ricci_symm hΩ hg hsym hdet hy k j
      rw [partialAt_congr hcongr]
    rw [hRHS]
    have hL1 : ∑ k, ∑ j, (g x)⁻¹ k j *
        (partialAt (fun y => ricci g y j k) x m -
          ∑ p, christoffel g x p m k * ricci g x j p -
          ∑ p, christoffel g x p m j * ricci g x p k) =
        (∑ k, ∑ j, (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m) -
        (∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p m k * ricci g x j p)) -
        (∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p m j * ricci g x p k)) := by
      simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    have hR1 : ∑ k, ∑ j, (partialAt (fun y => (g y)⁻¹ k j) x m * ricci g x j k +
          (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m) =
        (∑ k, ∑ j, (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m) -
        (∑ k, ∑ j, ∑ d, christoffel g x k m d * (g x)⁻¹ d j * ricci g x j k) -
        (∑ k, ∑ j, ∑ d, christoffel g x j m d * (g x)⁻¹ k d * ricci g x j k) := by
      have hpt : ∀ k j, partialAt (fun y => (g y)⁻¹ k j) x m * ricci g x j k +
          (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m =
          (g x)⁻¹ k j * partialAt (fun y => ricci g y j k) x m -
          (∑ d, christoffel g x k m d * (g x)⁻¹ d j * ricci g x j k) -
          (∑ d, christoffel g x j m d * (g x)⁻¹ k d * ricci g x j k) := by
        intro k j
        rw [inv_metric_compat hΩ hg hsym hdet hx m k j]
        simp_rw [neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
        ring
      simp_rw [hpt, Finset.sum_sub_distrib]
    have hc1 : ∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p m k * ricci g x j p) =
        ∑ k, ∑ j, ∑ d, christoffel g x k m d * (g x)⁻¹ d j * ricci g x j k := by
      trans ∑ p, ∑ j, ∑ k, christoffel g x p m k * (g x)⁻¹ k j * ricci g x j p
      · rw [Finset.sum_comm]
        trans ∑ j, ∑ p, ∑ k, (g x)⁻¹ k j * (christoffel g x p m k * ricci g x j p)
        · apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _; ring
      · rfl
    have hc2 : ∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p m j * ricci g x p k) =
        ∑ k, ∑ j, ∑ d, christoffel g x j m d * (g x)⁻¹ k d * ricci g x j k := by
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hL1, hR1, hc1, hc2]
  -- Piece C: ∑ k, ∑ j, g⁻¹ k j * ∑ i, covDerivRiemann g x j i k m i = - div Ric
  have hC : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x j i k m i =
      -(∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => ricci g y b m) x a -
          ∑ d, christoffel g x d a b * ricci g x d m -
          ∑ d, christoffel g x d a m * ricci g x b d)) := by
    have hcovC : ∀ k j, ∑ i, covDerivRiemann g x j i k m i =
        -(partialAt (fun y => ricci g y m k) x j -
          ∑ p, christoffel g x p j k * ricci g x m p -
          ∑ p, christoffel g x p j m * ricci g x p k) := by
      intro k j
      unfold covDerivRiemann
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ i, partialAt (fun y => riemann g y i k m i) x j =
          -partialAt (fun y => ricci g y m k) x j := by
        rw [← partialAt_sum _ _ (fun i _ => hdiff_R i k m i)]
        have hcongr : (fun y => ∑ i, riemann g y i k m i) = fun y => -ricci g y m k := by
          ext y
          rw [ricci_eq_contract_riemann, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro i _
          exact riemann_antisymm_last g y i k i m
        rw [hcongr]
        unfold partialAt
        have h' := (hdiff_Ric m k).hasFDerivAt.neg.fderiv
        change fderiv ℝ (-fun y => ricci g y m k) x (Pi.single j 1) = _
        rw [h']; rfl
      have h2 : ∑ i, ∑ p, christoffel g x i j p * riemann g x p k m i =
          ∑ i, ∑ p, christoffel g x p j i * riemann g x i k m p := by
        rw [Finset.sum_comm]
      have h3 : ∑ i, ∑ p, christoffel g x p j k * riemann g x i p m i =
          -(∑ p, christoffel g x p j k * ricci g x m p) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.mul_sum, ricci_eq_contract_riemann, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; apply Finset.sum_congr rfl; intro i _
        exact riemann_antisymm_last g x i p i m
      have h4 : ∑ i, ∑ p, christoffel g x p j m * riemann g x i k p i =
          -(∑ p, christoffel g x p j m * ricci g x p k) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [← Finset.mul_sum, ricci_eq_contract_riemann, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; apply Finset.sum_congr rfl; intro i _
        exact riemann_antisymm_last g x i k i p
      rw [h1, h2, h3, h4]
      ring
    simp_rw [hcovC, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    have hi : (g x)⁻¹ b a = (g x)⁻¹ a b := (inv_symm (hsym x hx)).apply a b
    have hcongr : (fun y => ricci g y m b) =ᶠ[𝓝 x] (fun y => ricci g y b m) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact ricci_symm hΩ hg hsym hdet hy m b
    have hsym1 : ∀ d, ricci g x m d = ricci g x d m := fun d => ricci_symm hΩ hg hsym hdet hx m d
    have hsym2 : ∀ d, ricci g x d b = ricci g x b d := fun d => ricci_symm hΩ hg hsym hdet hx d b
    rw [hi, partialAt_congr hcongr]
    simp_rw [hsym1, hsym2]
  -- Piece B: ∑ k, ∑ j, g⁻¹ k j * ∑ i, covDerivRiemann g x i i k j m = - div Ric
  have hB : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x i i k j m =
      -(∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => ricci g y b m) x a -
          ∑ d, christoffel g x d a b * ricci g x d m -
          ∑ d, christoffel g x d a m * ricci g x b d)) := by
    have hswap_i : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x i i k j m =
        ∑ i, ∑ k, ∑ j, (g x)⁻¹ k j * covDerivRiemann g x i i k j m := by
      trans ∑ k, ∑ i, ∑ j, (g x)⁻¹ k j * covDerivRiemann g x i i k j m
      · apply Finset.sum_congr rfl; intro k _
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    rw [hswap_i, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    -- Step B1: ∂_i (∑ k, ∑ j, g⁻¹ k j * R^i_{kjm}) = ∂_i (-∑ b, g⁻¹ i b * Ric_{bm})
    have hderiv_eq :
        partialAt (fun y => ∑ k, ∑ j, (g y)⁻¹ k j * riemann g y i k j m) x i =
        partialAt (fun y => -∑ b, (g y)⁻¹ i b * ricci g y b m) x i := by
      apply partialAt_congr
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact contract_riemann_pair hΩ hg hsym hdet hy i m
    have hLHS : partialAt (fun y => ∑ k, ∑ j, (g y)⁻¹ k j * riemann g y i k j m) x i =
        ∑ k, ∑ j, (g x)⁻¹ k j *
          (partialAt (fun y => riemann g y i k j m) x i -
            ∑ p, christoffel g x p i k * riemann g x i p j m -
            ∑ p, christoffel g x p i j * riemann g x i k p m) := by
      rw [partialAt_sum _ _ (fun k _ => DifferentiableAt.fun_sum fun j _ =>
        (hdiff_inv k j).fun_mul (hdiff_R i k j m))]
      have h1 : ∀ k, partialAt (fun y => ∑ j, (g y)⁻¹ k j * riemann g y i k j m) x i =
          ∑ j, (partialAt (fun y => (g y)⁻¹ k j) x i * riemann g x i k j m +
            (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i) := by
        intro k
        rw [partialAt_sum _ _ (fun j _ => (hdiff_inv k j).fun_mul (hdiff_R i k j m))]
        apply Finset.sum_congr rfl; intro j _
        exact partialAt_mul (hdiff_inv k j) (hdiff_R i k j m)
      have hL2 : ∑ k, ∑ j, (partialAt (fun y => (g y)⁻¹ k j) x i * riemann g x i k j m +
            (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i) =
          (∑ k, ∑ j, (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i) -
          (∑ k, ∑ j, ∑ p, christoffel g x k i p * (g x)⁻¹ p j * riemann g x i k j m) -
          (∑ k, ∑ j, ∑ p, christoffel g x j i p * (g x)⁻¹ k p * riemann g x i k j m) := by
        have hpt : ∀ k j, partialAt (fun y => (g y)⁻¹ k j) x i * riemann g x i k j m +
            (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i =
            (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i -
            (∑ p, christoffel g x k i p * (g x)⁻¹ p j * riemann g x i k j m) -
            (∑ p, christoffel g x j i p * (g x)⁻¹ k p * riemann g x i k j m) := by
          intro k j
          rw [inv_metric_compat hΩ hg hsym hdet hx i k j]
          simp_rw [neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
          ring
        simp_rw [hpt, Finset.sum_sub_distrib]
      have hR2 : ∑ k, ∑ j, (g x)⁻¹ k j *
            (partialAt (fun y => riemann g y i k j m) x i -
              ∑ p, christoffel g x p i k * riemann g x i p j m -
              ∑ p, christoffel g x p i j * riemann g x i k p m) =
          (∑ k, ∑ j, (g x)⁻¹ k j * partialAt (fun y => riemann g y i k j m) x i) -
          (∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p i k * riemann g x i p j m)) -
          (∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p i j * riemann g x i k p m)) := by
        simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      have hc1 : ∑ k, ∑ j, ∑ p, christoffel g x k i p * (g x)⁻¹ p j * riemann g x i k j m =
          ∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p i k * riemann g x i p j m) := by
        trans ∑ p, ∑ j, ∑ k, christoffel g x k i p * (g x)⁻¹ p j * riemann g x i k j m
        · rw [Finset.sum_comm]
          trans ∑ j, ∑ p, ∑ k, christoffel g x k i p * (g x)⁻¹ p j * riemann g x i k j m
          · apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
        · apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro p _; ring
      have hc2 : ∑ k, ∑ j, ∑ p, christoffel g x j i p * (g x)⁻¹ k p * riemann g x i k j m =
          ∑ k, ∑ j, ∑ p, (g x)⁻¹ k j * (christoffel g x p i j * riemann g x i k p m) := by
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro p _; ring
      simp_rw [h1]
      rw [hL2, hR2, hc1, hc2]
    have hRHS : partialAt (fun y => -∑ b, (g y)⁻¹ i b * ricci g y b m) x i =
        -(∑ b, (g x)⁻¹ i b * partialAt (fun y => ricci g y b m) x i) +
        ∑ p, christoffel g x i i p * (∑ b, (g x)⁻¹ p b * ricci g x b m) +
        ∑ b, (g x)⁻¹ i b * (∑ d, christoffel g x d i b * ricci g x d m) := by
      have hneg : partialAt (fun y => -∑ b, (g y)⁻¹ i b * ricci g y b m) x i =
          -partialAt (fun y => ∑ b, (g y)⁻¹ i b * ricci g y b m) x i := by
        unfold partialAt
        have hsum_diff : DifferentiableAt ℝ (fun y => ∑ b, (g y)⁻¹ i b * ricci g y b m) x :=
          DifferentiableAt.fun_sum (u := Finset.univ) fun b _ => (hdiff_inv i b).fun_mul (hdiff_Ric b m)
        have h' := hsum_diff.hasFDerivAt.neg.fderiv
        change fderiv ℝ (-fun y => ∑ b, (g y)⁻¹ i b * ricci g y b m) x (Pi.single i 1) = _
        rw [h']; rfl
      rw [hneg, partialAt_sum _ _ (fun b _ => (hdiff_inv i b).fun_mul (hdiff_Ric b m))]
      have hmid : -(∑ b, partialAt (fun y => (g y)⁻¹ i b * ricci g y b m) x i) =
          -(∑ b, (g x)⁻¹ i b * partialAt (fun y => ricci g y b m) x i) +
          (∑ b, ∑ p, christoffel g x i i p * (g x)⁻¹ p b * ricci g x b m) +
          (∑ b, ∑ d, christoffel g x b i d * (g x)⁻¹ i d * ricci g x b m) := by
        have hstep : ∀ b, partialAt (fun y => (g y)⁻¹ i b * ricci g y b m) x i =
            (g x)⁻¹ i b * partialAt (fun y => ricci g y b m) x i -
            (∑ p, christoffel g x i i p * (g x)⁻¹ p b * ricci g x b m) -
            (∑ d, christoffel g x b i d * (g x)⁻¹ i d * ricci g x b m) := by
          intro b
          rw [partialAt_mul (hdiff_inv i b) (hdiff_Ric b m),
              inv_metric_compat hΩ hg hsym hdet hx i i b]
          simp_rw [neg_mul, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
          ring
        simp_rw [hstep, Finset.sum_sub_distrib]
        ring
      have ht1 : ∑ b, ∑ p, christoffel g x i i p * (g x)⁻¹ p b * ricci g x b m =
          ∑ p, christoffel g x i i p * ∑ b, (g x)⁻¹ p b * ricci g x b m := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      have ht2 : ∑ b, ∑ d, christoffel g x b i d * (g x)⁻¹ i d * ricci g x b m =
          ∑ b, (g x)⁻¹ i b * ∑ d, christoffel g x d i b * ricci g x d m := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
      rw [hmid, ht1, ht2]
    have hB_extra1 : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ p, christoffel g x i i p * riemann g x p k j m =
        -∑ p, christoffel g x i i p * ∑ b, (g x)⁻¹ p b * ricci g x b m := by
      simp_rw [Finset.mul_sum]
      trans ∑ p, christoffel g x i i p * ∑ k, ∑ j, (g x)⁻¹ k j * riemann g x p k j m
      · rw [Finset.sum_comm]
        trans ∑ j, ∑ p, ∑ k, (g x)⁻¹ k j * (christoffel g x i i p * riemann g x p k j m)
        · apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _; ring
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro p _
        rw [contract_riemann_pair hΩ hg hsym hdet hx p m, mul_neg, Finset.mul_sum]
    have hB_extra2 : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ p, christoffel g x p i m * riemann g x i k j p =
        -∑ b, (g x)⁻¹ i b * ∑ p, christoffel g x p i m * ricci g x b p := by
      simp_rw [Finset.mul_sum]
      trans ∑ p, christoffel g x p i m * ∑ k, ∑ j, (g x)⁻¹ k j * riemann g x i k j p
      · rw [Finset.sum_comm]
        trans ∑ j, ∑ p, ∑ k, (g x)⁻¹ k j * (christoffel g x p i m * riemann g x i k j p)
        · apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          apply Finset.sum_congr rfl; intro j _; ring
      · trans -(∑ p, christoffel g x p i m * ∑ b, (g x)⁻¹ i b * ricci g x b p)
        · rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro p _
          rw [contract_riemann_pair hΩ hg hsym hdet hx i p, mul_neg]
        · congr 1
          trans ∑ p, ∑ b, christoffel g x p i m * ((g x)⁻¹ i b * ricci g x b p)
          · apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro b _
            exact Finset.sum_congr rfl (fun p _ => by ring)
    have hexp : ∑ k, ∑ j, (g x)⁻¹ k j * covDerivRiemann g x i i k j m =
        (∑ k, ∑ j, (g x)⁻¹ k j *
          (partialAt (fun y => riemann g y i k j m) x i -
            ∑ p, christoffel g x p i k * riemann g x i p j m -
            ∑ p, christoffel g x p i j * riemann g x i k p m)) +
        (∑ k, ∑ j, (g x)⁻¹ k j * ∑ p, christoffel g x i i p * riemann g x p k j m) -
        (∑ k, ∑ j, (g x)⁻¹ k j * ∑ p, christoffel g x p i m * riemann g x i k j p) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      unfold covDerivRiemann; ring
    rw [hexp, ← hLHS, hderiv_eq, hRHS, hB_extra1, hB_extra2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  -- Step 2: From hsb, hA, hB, hC we get ∂_m (scalarCurv g) - 2 * div(Ric)_m = 0
  have hdivRic : ∑ a, ∑ b, (g x)⁻¹ a b *
      (partialAt (fun y => ricci g y b m) x a -
        ∑ d, christoffel g x d a b * ricci g x d m -
        ∑ d, christoffel g x d a m * ricci g x b d) =
      partialAt (scalarCurv g) x m / 2 := by
    have hsplit : ∑ k, ∑ j, (g x)⁻¹ k j * ∑ i,
        (covDerivRiemann g x m i k i j + covDerivRiemann g x i i k j m +
          covDerivRiemann g x j i k m i) =
        (∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x m i k i j) +
        (∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x i i k j m) +
        (∑ k, ∑ j, (g x)⁻¹ k j * ∑ i, covDerivRiemann g x j i k m i) := by
      simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [hsplit, hA, hB, hC] at hsb
    linarith
  -- Step 3: Compute div(scalarCurv * g / 2)_m = ∂_m (scalarCurv g) / 2
  have hdivRg : ∑ a, ∑ b, (g x)⁻¹ a b *
      (partialAt (fun y => scalarCurv g y * g y b m / 2) x a -
        ∑ d, christoffel g x d a b * (scalarCurv g x * g x d m / 2) -
        ∑ d, christoffel g x d a m * (scalarCurv g x * g x b d / 2)) =
      partialAt (scalarCurv g) x m / 2 := by
    have hinner : ∀ a b,
        partialAt (fun y => scalarCurv g y * g y b m / 2) x a -
        ∑ d, christoffel g x d a b * (scalarCurv g x * g x d m / 2) -
        ∑ d, christoffel g x d a m * (scalarCurv g x * g x b d / 2) =
        (partialAt (scalarCurv g) x a / 2) * g x b m := by
      intro a b
      rw [partialAt_div_const (hdiff_S.fun_mul (hdiff_g b m)),
          partialAt_mul hdiff_S (hdiff_g b m),
          metric_compat hΩ hsym hdet hx a b m]
      have hfactor' : (scalarCurv g x *
          ∑ d, (christoffel g x d a b * g x d m + christoffel g x d a m * g x b d)) / 2 =
          (∑ d, christoffel g x d a b * (scalarCurv g x * g x d m / 2)) +
          (∑ d, christoffel g x d a m * (scalarCurv g x * g x b d / 2)) := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro d _; ring
      linarith
    simp_rw [hinner]
    trans ∑ a, (partialAt (scalarCurv g) x a / 2) * ∑ b, (g x)⁻¹ a b * g x b m
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    · simp_rw [inv_mul_entry (hdet x hx), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp
  -- Step 4: Subtract hdivRg from hdivRic!
  have hsub : ∀ a b,
      partialAt (fun y => einstein g y b m) x a -
      ∑ d, christoffel g x d a b * einstein g x d m -
      ∑ d, christoffel g x d a m * einstein g x b d =
      (partialAt (fun y => ricci g y b m) x a -
        ∑ d, christoffel g x d a b * ricci g x d m -
        ∑ d, christoffel g x d a m * ricci g x b d) -
      (partialAt (fun y => scalarCurv g y * g y b m / 2) x a -
        ∑ d, christoffel g x d a b * (scalarCurv g x * g x d m / 2) -
        ∑ d, christoffel g x d a m * (scalarCurv g x * g x b d / 2)) := by
    intro a b
    unfold einstein
    have hd2 : DifferentiableAt ℝ (fun y => scalarCurv g y * g y b m / 2) x := by
      simpa only [div_eq_mul_inv] using (hdiff_S.fun_mul (hdiff_g b m)).fun_mul (differentiableAt_const (2⁻¹ : ℝ))
    rw [partialAt_sub (hdiff_Ric b m) hd2]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  have hfinal :
      ∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => einstein g y b m) x a -
          ∑ d, christoffel g x d a b * einstein g x d m -
          ∑ d, christoffel g x d a m * einstein g x b d) =
      (∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => ricci g y b m) x a -
          ∑ d, christoffel g x d a b * ricci g x d m -
          ∑ d, christoffel g x d a m * ricci g x b d)) -
      (∑ a, ∑ b, (g x)⁻¹ a b *
        (partialAt (fun y => scalarCurv g y * g y b m / 2) x a -
          ∑ d, christoffel g x d a b * (scalarCurv g x * g x d m / 2) -
          ∑ d, christoffel g x d a m * (scalarCurv g x * g x b d / 2))) := by
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [hsub a b]; ring
  dsimp only
  rw [hfinal, hdivRic, hdivRg, sub_self]


end OMA.P_mo_483282_R2_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_483282_R2_H2_R1_H2_R1.H2 :=
  fun n Ω g hΩ hg hsym hdet =>
    ⟨fun x hx i j => OMA.P_mo_483282_R2_H2_R1_H2_R1_H2.ricci_symm hΩ hg hsym hdet hx i j,
     OMA.P_mo_483282_R2_H2_R1_H2_R1_H2.contracted_bianchi n Ω g hΩ hg hsym hdet⟩
