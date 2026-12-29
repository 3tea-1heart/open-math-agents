import OMAStatements.S_mo_104559_c2
import Mathlib

/-!
SLICE FWD of mo-104559-c2:  Hausdorff ⇒ FC  (plan: /home/user/st/work/mo-104559-c2.plan.txt, section 2).
Everything in this file is fully proved; unfinished parts are listed as comments at the end.
-/

open OMA.S_mo_104559_c2

namespace MO104559

variable {G : Type} [Group G]

/-! ## Part A : the convolution algebra on raw functions -/

/-- the shear `(y, x) ↦ (y, y⁻¹ * x)` -/
def shear (G : Type) [Group G] : G × G ≃ G × G :=
  Equiv.prodShear (Equiv.refl G) (fun y => Equiv.mulLeft y⁻¹)

theorem shear_apply (p : G × G) : shear G p = (p.1, p.1⁻¹ * p.2) := rfl

theorem summable_shear_norm {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    Summable (fun p : G × G => ‖f p.1‖ * ‖g (p.1⁻¹ * p.2)‖) := by
  have h : Summable (fun p : G × G => ‖f p.1‖ * ‖g p.2‖) :=
    Summable.mul_of_nonneg (f := fun y => ‖f y‖) (g := fun y => ‖g y‖) hf hg
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h2 := (Equiv.summable_iff (shear G)).2 h
  exact h2

theorem summable_shear {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    Summable (fun p : G × G => f p.1 * g (p.1⁻¹ * p.2)) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul] using summable_shear_norm hf hg

theorem summable_fiber {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) (x : G) :
    Summable (fun y => f y * g (y⁻¹ * x)) :=
  (summable_shear hf hg).prod_symm.prod_factor x

theorem summable_fiber_norm {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) (x : G) :
    Summable (fun y => ‖f y‖ * ‖g (y⁻¹ * x)‖) :=
  (summable_shear_norm hf hg).prod_symm.prod_factor x

theorem norm_conv_le {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) (x : G) :
    ‖conv f g x‖ ≤ ∑' y, ‖f y‖ * ‖g (y⁻¹ * x)‖ := by
  have h : Summable (fun y => ‖f y * g (y⁻¹ * x)‖) := by
    simpa only [norm_mul] using summable_fiber_norm hf hg x
  have h2 := norm_tsum_le_tsum_norm h
  simpa only [conv, norm_mul] using h2

theorem inL1_conv {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) : InL1 (conv f g) := by
  have h2 : Summable (fun x : G => ∑' y : G, ‖f y‖ * ‖g (y⁻¹ * x)‖) :=
    (summable_shear_norm hf hg).prod_symm.prod
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => norm_conv_le hf hg x) h2

/-- `Σ (f * g) = Σ f · Σ g`. -/
theorem tsum_conv {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    ∑' x, conv f g x = (∑' x, f x) * ∑' x, g x := by
  have hs := summable_shear hf hg
  have h1 : ∑' x, conv f g x = ∑' y, ∑' x, f y * g (y⁻¹ * x) :=
    Summable.tsum_comm (f := fun y x => f y * g (y⁻¹ * x)) hs
  rw [h1, ← tsum_mul_right]
  refine tsum_congr (fun y => ?_)
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.mulLeft y⁻¹).tsum_eq g

/-! ### linearity -/

theorem conv_add_left {f₁ f₂ g : G → ℂ} (h₁ : InL1 f₁) (h₂ : InL1 f₂) (hg : InL1 g) :
    conv (f₁ + f₂) g = conv f₁ g + conv f₂ g := by
  funext x
  simp only [conv, Pi.add_apply, add_mul]
  exact (summable_fiber h₁ hg x).tsum_add (summable_fiber h₂ hg x)

theorem conv_add_right {f g₁ g₂ : G → ℂ} (hf : InL1 f) (h₁ : InL1 g₁) (h₂ : InL1 g₂) :
    conv f (g₁ + g₂) = conv f g₁ + conv f g₂ := by
  funext x
  simp only [conv, Pi.add_apply, mul_add]
  exact (summable_fiber hf h₁ x).tsum_add (summable_fiber hf h₂ x)

theorem conv_smul_left (c : ℂ) (f g : G → ℂ) : conv (c • f) g = c • conv f g := by
  funext x
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

theorem conv_smul_right (c : ℂ) (f g : G → ℂ) : conv f (c • g) = c • conv f g := by
  funext x
  simp only [conv, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact tsum_mul_left

theorem conv_zero_left (g : G → ℂ) : conv (0 : G → ℂ) g = 0 := by
  funext x
  simp [conv]

theorem conv_zero_right (f : G → ℂ) : conv f (0 : G → ℂ) = 0 := by
  funext x
  simp [conv]

theorem inL1_zero : InL1 (0 : G → ℂ) := by
  simpa [InL1] using (summable_zero : Summable (fun _ : G => (0 : ℝ)))

theorem inL1_add {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) : InL1 (f + g) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => norm_add_le (f x) (g x))
    (Summable.add hf hg)

theorem inL1_smul (c : ℂ) {f : G → ℂ} (hf : InL1 f) : InL1 (c • f) := by
  have h : Summable (fun x => ‖c‖ * ‖f x‖) := Summable.mul_left ‖c‖ hf
  simpa only [InL1, Pi.smul_apply, smul_eq_mul, norm_mul] using h

theorem inL1_neg {f : G → ℂ} (hf : InL1 f) : InL1 (-f) := by
  simpa only [InL1, Pi.neg_apply, norm_neg] using hf

theorem inL1_sub {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) : InL1 (f - g) := by
  rw [sub_eq_add_neg]
  exact inL1_add hf (inL1_neg hg)

theorem conv_neg_left (f g : G → ℂ) : conv (-f) g = -conv f g := by
  have h := conv_smul_left (-1 : ℂ) f g
  simpa using h

theorem conv_neg_right (f g : G → ℂ) : conv f (-g) = -conv f g := by
  have h := conv_smul_right (-1 : ℂ) f g
  simpa using h

theorem conv_sub_left {f₁ f₂ g : G → ℂ} (h₁ : InL1 f₁) (h₂ : InL1 f₂) (hg : InL1 g) :
    conv (f₁ - f₂) g = conv f₁ g - conv f₂ g := by
  rw [sub_eq_add_neg, conv_add_left h₁ (inL1_neg h₂) hg, conv_neg_left, ← sub_eq_add_neg]

theorem conv_sub_right {f g₁ g₂ : G → ℂ} (hf : InL1 f) (h₁ : InL1 g₁) (h₂ : InL1 g₂) :
    conv f (g₁ - g₂) = conv f g₁ - conv f g₂ := by
  rw [sub_eq_add_neg, conv_add_right hf h₁ (inL1_neg h₂), conv_neg_right, ← sub_eq_add_neg]

/-! ### point masses -/

open Classical in
/-- the point mass at `a` -/
noncomputable def delta (a : G) : G → ℂ := fun x => if x = a then 1 else 0

theorem delta_self (a : G) : delta a a = 1 := by simp [delta]

theorem delta_of_ne {a x : G} (h : x ≠ a) : delta a x = 0 := by simp [delta, h]

theorem inL1_delta (a : G) : InL1 (delta a) := by
  classical
  refine summable_of_ne_finset_zero (s := {a}) (fun x hx => ?_)
  have : x ≠ a := by simpa using hx
  simp [delta_of_ne this]

theorem conv_delta_left (a : G) (g : G → ℂ) (x : G) : conv (delta a) g x = g (a⁻¹ * x) := by
  unfold conv
  rw [tsum_eq_single a (fun y hy => by simp [delta_of_ne hy])]
  simp [delta_self]

theorem conv_delta_right (f : G → ℂ) (a : G) (x : G) : conv f (delta a) x = f (x * a⁻¹) := by
  unfold conv
  rw [tsum_eq_single (x * a⁻¹) (fun y hy => ?_)]
  · have : (x * a⁻¹)⁻¹ * x = a := by group
    simp [this, delta_self]
  · have : y⁻¹ * x ≠ a := by
      intro h
      apply hy
      rw [← h]
      group
    simp [delta_of_ne this]

theorem tsum_delta (a : G) : ∑' x, delta a x = 1 := by
  rw [tsum_eq_single a (fun y hy => delta_of_ne hy)]
  exact delta_self a

theorem conv_delta_one_left (g : G → ℂ) : conv (delta 1) g = g := by
  funext x
  rw [conv_delta_left]
  simp

theorem conv_delta_one_right (f : G → ℂ) : conv f (delta 1) = f := by
  funext x
  rw [conv_delta_right]
  simp

/-! ### associativity -/

theorem norm_le_tsum_norm {h : G → ℂ} (hh : InL1 h) (w : G) : ‖h w‖ ≤ ∑' y, ‖h y‖ :=
  Summable.le_tsum (f := fun y => ‖h y‖) hh w (fun _ _ => norm_nonneg _)

/-- associativity of convolution on `ℓ¹` -/
theorem conv_assoc {f g h : G → ℂ} (hf : InL1 f) (hg : InL1 g) (hh : InL1 h) :
    conv (conv f g) h = conv f (conv g h) := by
  funext x
  have hsum : Summable (Function.uncurry fun (z y : G) => f z * g (z⁻¹ * y) * h (y⁻¹ * x)) := by
    refine Summable.of_norm_bounded ((summable_shear_norm hf hg).mul_right (∑' w, ‖h w‖))
      (fun p => ?_)
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm hh _) (by positivity)
  have h1 : conv (conv f g) h x = ∑' y, ∑' z, f z * g (z⁻¹ * y) * h (y⁻¹ * x) := by
    unfold conv
    refine tsum_congr (fun y => ?_)
    rw [← tsum_mul_right]
  have h2 : conv f (conv g h) x = ∑' z, ∑' y, f z * g (z⁻¹ * y) * h (y⁻¹ * x) := by
    unfold conv
    refine tsum_congr (fun z => ?_)
    rw [← tsum_mul_left]
    have e : ∑' y, f z * (g (z⁻¹ * y) * h ((z⁻¹ * y)⁻¹ * (z⁻¹ * x)))
        = ∑' w, f z * (g w * h (w⁻¹ * (z⁻¹ * x))) :=
      (Equiv.mulLeft z⁻¹).tsum_eq (fun w => f z * (g w * h (w⁻¹ * (z⁻¹ * x))))
    rw [← e]
    refine tsum_congr (fun y => ?_)
    have : (z⁻¹ * y)⁻¹ * (z⁻¹ * x) = y⁻¹ * x := by group
    rw [this, mul_assoc]
  rw [h1, h2]
  exact Summable.tsum_comm hsum

/-! ## Part B : left ideals, the augmentation ideal -/

theorem delta_one_notMem {L : Set (G → ℂ)} (hL : ProperLeft L) : delta 1 ∉ L := by
  intro h
  obtain ⟨f, hf, hfL⟩ := hL.proper
  apply hfL
  have := hL.absorb f hf (delta 1) h
  rwa [conv_delta_one_right] at this

/-- the augmentation ideal `I₀ = {f ∈ ℓ¹ | Σ f = 0}` -/
def aug (G : Type) [Group G] : Set (G → ℂ) := {f | InL1 f ∧ ∑' x, f x = 0}

theorem properLeft_aug : ProperLeft (aug G) where
  inside := fun f hf => hf.1
  zero := ⟨inL1_zero, by simp⟩
  sub := fun f hf g hg => ⟨inL1_sub hf.1 hg.1, by
    have h := Summable.tsum_sub (Summable.of_norm hf.1) (Summable.of_norm hg.1)
    simp only [Pi.sub_apply]
    rw [h, hf.2, hg.2, sub_zero]⟩
  smul := fun c f hf => ⟨inL1_smul c hf.1, by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [tsum_mul_left, hf.2, mul_zero]⟩
  absorb := fun f hf g hg => ⟨inL1_conv hf hg.1, by rw [tsum_conv hf hg.1, hg.2, mul_zero]⟩
  proper := ⟨delta 1, inL1_delta 1, fun h => by
    have h2 := h.2
    rw [tsum_delta] at h2
    exact one_ne_zero h2⟩

theorem aug_maximal {M : Set (G → ℂ)} (hM : ProperLeft M) (h : aug G ⊆ M) : M = aug G := by
  refine Set.Subset.antisymm (fun f hf => ?_) h
  by_contra hfa
  have hf1 : InL1 f := hM.inside f hf
  have hc : (∑' x, f x) ≠ 0 := fun h0 => hfa ⟨hf1, h0⟩
  have hu : (∑' x, f x)⁻¹ • f - delta 1 ∈ aug G := by
    refine ⟨inL1_sub (inL1_smul _ hf1) (inL1_delta 1), ?_⟩
    have h1 : Summable ((∑' x, f x)⁻¹ • f) := Summable.of_norm (inL1_smul _ hf1)
    have h2 : Summable (delta (1 : G)) := Summable.of_norm (inL1_delta 1)
    have h3 : ∑' x, ((∑' x, f x)⁻¹ • f) x = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [tsum_mul_left, inv_mul_cancel₀ hc]
    simp only [Pi.sub_apply]
    rw [Summable.tsum_sub h1 h2, tsum_delta, h3, sub_self]
  have hd : delta 1 ∈ M := by
    have h3 := hM.sub _ (hM.smul (∑' x, f x)⁻¹ f hf) _ (h hu)
    simpa using h3
  exact delta_one_notMem hM hd

/-- the ideal quotient `(L : A) = {f ∈ ℓ¹ | f * g ∈ L for all g ∈ ℓ¹}` -/
def quot (L : Set (G → ℂ)) : Set (G → ℂ) :=
  {f | InL1 f ∧ ∀ g : G → ℂ, InL1 g → conv f g ∈ L}

theorem primitive_quot {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) : Primitive (quot L) :=
  ⟨L, hL, hmax, rfl⟩

theorem quot_subset (L : Set (G → ℂ)) : quot L ⊆ L := by
  intro f hf
  have h := hf.2 (delta 1) (inL1_delta 1)
  rwa [conv_delta_one_right] at h

theorem quot_aug : quot (aug G) = aug G := by
  refine Set.Subset.antisymm (quot_subset _) (fun f hf => ?_)
  exact ⟨hf.1, fun g hg => ⟨inL1_conv hf.1 hg, by rw [tsum_conv hf.1 hg, hf.2, zero_mul]⟩⟩

theorem primitive_aug : Primitive (aug G) := by
  have h := primitive_quot (properLeft_aug (G := G)) (fun M hM h => aug_maximal hM h)
  rwa [quot_aug] at h

theorem mem_add {L : Set (G → ℂ)} (hL : ProperLeft L) {f g : G → ℂ} (hf : f ∈ L) (hg : g ∈ L) :
    f + g ∈ L := by
  have h1 := hL.sub 0 hL.zero g hg
  have h2 := hL.sub f hf _ h1
  simpa using h2

/-! ### Zorn -/

theorem properLeft_sUnion {c : Set (Set (G → ℂ))} (hc : ∀ M ∈ c, ProperLeft M)
    (hch : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : ProperLeft (⋃₀ c) where
  inside := fun f hf => by
    obtain ⟨M, hM, hfM⟩ := hf
    exact (hc M hM).inside f hfM
  zero := by
    obtain ⟨M, hM⟩ := hne
    exact ⟨M, hM, (hc M hM).zero⟩
  sub := fun f hf g hg => by
    obtain ⟨M₁, hM₁, hfM⟩ := hf
    obtain ⟨M₂, hM₂, hgM⟩ := hg
    rcases hch.total hM₁ hM₂ with h | h
    · exact ⟨M₂, hM₂, (hc M₂ hM₂).sub f (h hfM) g hgM⟩
    · exact ⟨M₁, hM₁, (hc M₁ hM₁).sub f hfM g (h hgM)⟩
  smul := fun a f hf => by
    obtain ⟨M, hM, hfM⟩ := hf
    exact ⟨M, hM, (hc M hM).smul a f hfM⟩
  absorb := fun f hf g hg => by
    obtain ⟨M, hM, hgM⟩ := hg
    exact ⟨M, hM, (hc M hM).absorb f hf g hgM⟩
  proper := ⟨delta 1, inL1_delta 1, fun h => by
    obtain ⟨M, hM, hdM⟩ := h
    exact delta_one_notMem (hc M hM) hdM⟩

/-- every proper left ideal lies in a maximal one -/
theorem exists_maximal_properLeft {L : Set (G → ℂ)} (hL : ProperLeft L) :
    ∃ M : Set (G → ℂ), ProperLeft M ∧ L ⊆ M ∧
      ∀ M' : Set (G → ℂ), ProperLeft M' → M ⊆ M' → M' = M := by
  obtain ⟨M, hLM, hmax⟩ := zorn_subset_nonempty {M : Set (G → ℂ) | ProperLeft M}
    (fun c hc hch hne => ⟨⋃₀ c, properLeft_sUnion (fun M hM => hc hM) hch hne,
      fun s hs => Set.subset_sUnion_of_mem hs⟩) L hL
  exact ⟨M, hmax.1, hLM, fun M' hM' h => Set.Subset.antisymm (hmax.2 hM' h) h⟩

/-! ### Fact 1 : primitive ideals are prime -/

/-- `A * h + L` -/
def leftSpan (L : Set (G → ℂ)) (h : G → ℂ) : Set (G → ℂ) :=
  {u | ∃ a : G → ℂ, InL1 a ∧ ∃ l ∈ L, u = conv a h + l}

theorem exists_decomp {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {h : G → ℂ} (hh : InL1 h)
    (hhL : h ∉ L) {c : G → ℂ} (hc : InL1 c) :
    ∃ a : G → ℂ, InL1 a ∧ ∃ l ∈ L, c = conv a h + l := by
  by_contra hcon
  have hM : ProperLeft (leftSpan L h) :=
    { inside := by
        rintro _ ⟨a, ha, l, hl, rfl⟩
        exact inL1_add (inL1_conv ha hh) (hL.inside l hl)
      zero := ⟨0, inL1_zero, 0, hL.zero, by rw [conv_zero_left, add_zero]⟩
      sub := by
        rintro _ ⟨a₁, ha₁, l₁, hl₁, rfl⟩ _ ⟨a₂, ha₂, l₂, hl₂, rfl⟩
        refine ⟨a₁ - a₂, inL1_sub ha₁ ha₂, l₁ - l₂, hL.sub l₁ hl₁ l₂ hl₂, ?_⟩
        rw [conv_sub_left ha₁ ha₂ hh]
        abel
      smul := by
        rintro k _ ⟨a, ha, l, hl, rfl⟩
        refine ⟨k • a, inL1_smul k ha, k • l, hL.smul k l hl, ?_⟩
        rw [conv_smul_left, smul_add]
      absorb := by
        rintro f hf _ ⟨a, ha, l, hl, rfl⟩
        refine ⟨conv f a, inL1_conv hf ha, conv f l, hL.absorb f hf l hl, ?_⟩
        rw [conv_add_right hf (inL1_conv ha hh) (hL.inside l hl), conv_assoc hf ha hh]
      proper := ⟨c, hc, hcon⟩ }
  have hLM : L ⊆ leftSpan L h :=
    fun l hl => ⟨0, inL1_zero, l, hl, by rw [conv_zero_left, zero_add]⟩
  have hhM : h ∈ leftSpan L h :=
    ⟨delta 1, inL1_delta 1, 0, hL.zero, by rw [conv_delta_one_left, add_zero]⟩
  rw [hmax _ hM hLM] at hhM
  exact hhL hhM

/-- Fact 1: the primitive ideal `(L : A)` of a maximal left ideal `L` is prime. -/
theorem prime_quot {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {f g : G → ℂ}
    (hf : InL1 f) (hg : InL1 g) (hfP : f ∉ quot L) (hgP : g ∉ quot L) :
    ∃ a : G → ℂ, InL1 a ∧ conv (conv f a) g ∉ quot L := by
  have hg' : ∃ b : G → ℂ, InL1 b ∧ conv g b ∉ L := by
    by_contra hcon
    push_neg at hcon
    exact hgP ⟨hg, hcon⟩
  have hf' : ∃ c : G → ℂ, InL1 c ∧ conv f c ∉ L := by
    by_contra hcon
    push_neg at hcon
    exact hfP ⟨hf, hcon⟩
  obtain ⟨b, hb, hgb⟩ := hg'
  obtain ⟨c, hc, hfc⟩ := hf'
  obtain ⟨a, ha, l, hl, hcal⟩ := exists_decomp hL hmax (inL1_conv hg hb) hgb hc
  refine ⟨a, ha, fun hP => hfc ?_⟩
  have h1 : conv (conv (conv f a) g) b ∈ L := hP.2 b hb
  have h2 : conv f l ∈ L := hL.absorb f hf l hl
  have h3 : conv f c = conv (conv (conv f a) g) b + conv f l := by
    rw [hcal, conv_add_right hf (inL1_conv ha (inL1_conv hg hb)) (hL.inside l hl),
      conv_assoc (inL1_conv hf ha) hg hb, conv_assoc hf ha (inL1_conv hg hb)]
  rw [h3]
  exact mem_add hL h1 h2

/-! ### `(L : A)` is a two-sided ideal; Fact 2 (basic neighbourhoods) -/

theorem quot_conv_right {L : Set (G → ℂ)} {f : G → ℂ} (hf : f ∈ quot L) {a : G → ℂ}
    (ha : InL1 a) : conv f a ∈ quot L :=
  ⟨inL1_conv hf.1 ha, fun g hg => by
    rw [conv_assoc hf.1 ha hg]
    exact hf.2 _ (inL1_conv ha hg)⟩

theorem quot_conv_left {L : Set (G → ℂ)} (hL : ProperLeft L) {a : G → ℂ} (ha : InL1 a)
    {f : G → ℂ} (hf : f ∈ quot L) : conv a f ∈ quot L :=
  ⟨inL1_conv ha hf.1, fun g hg => by
    rw [conv_assoc ha hf.1 hg]
    exact hL.absorb a ha _ (hf.2 g hg)⟩

theorem delta_one_notMem_quot {L : Set (G → ℂ)} (hL : ProperLeft L) : delta 1 ∉ quot L :=
  fun h => delta_one_notMem hL (quot_subset L h)

theorem prim_eq_quot (P : Prim G) : ∃ L : Set (G → ℂ), ProperLeft L ∧
    (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) ∧ P.val = quot L := P.2

/-- Fact 2: the sets `U_f = {Q | f ∉ Q}` form a neighbourhood basis at every point. -/
theorem exists_basic_nhd {U : Set (Prim G)} (hU : IsOpen U) {P : Prim G} (hP : P ∈ U) :
    ∃ f : G → ℂ, InL1 f ∧ f ∉ P.val ∧ {Q : Prim G | f ∉ Q.val} ⊆ U := by
  have hU' : TopologicalSpace.GenerateOpen
      {U : Set (Prim G) | ∃ f : G → ℂ, InL1 f ∧ U = {P : Prim G | f ∉ P.val}} U := hU
  clear hU
  induction hU' with
  | basic s hs =>
    obtain ⟨f, hf, rfl⟩ := hs
    exact ⟨f, hf, hP, subset_rfl⟩
  | univ =>
    obtain ⟨L, hL, hmax, hPL⟩ := prim_eq_quot P
    exact ⟨delta 1, inL1_delta 1, by rw [hPL]; exact delta_one_notMem_quot hL,
      Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨f, hf, hfP, hfs⟩ := ihs hP.1
    obtain ⟨g, hg, hgP, hgt⟩ := iht hP.2
    obtain ⟨L, hL, hmax, hPL⟩ := prim_eq_quot P
    rw [hPL] at hfP hgP
    obtain ⟨a, ha, hfag⟩ := prime_quot hL hmax hf hg hfP hgP
    refine ⟨conv (conv f a) g, inL1_conv (inL1_conv hf ha) hg, by rw [hPL]; exact hfag, ?_⟩
    intro Q hQ
    obtain ⟨L', hL', hmax', hQL⟩ := prim_eq_quot Q
    have hQ' : conv (conv f a) g ∉ quot L' := by rw [← hQL]; exact hQ
    refine ⟨hfs ?_, hgt ?_⟩
    · show f ∉ Q.val
      rw [hQL]
      exact fun h => hQ' (quot_conv_right (quot_conv_right h ha) hg)
    · show g ∉ Q.val
      rw [hQL]
      exact fun h => hQ' (quot_conv_left hL' (inL1_conv hf ha) h)
  | sUnion S _ ih =>
    obtain ⟨s, hs, hPs⟩ := hP
    obtain ⟨f, hf, hfP, hfs⟩ := ih s hs hPs
    exact ⟨f, hf, hfP, hfs.trans (Set.subset_sUnion_of_mem hs)⟩

/-- the principal left ideal `A * t` -/
def principal (t : G → ℂ) : Set (G → ℂ) := {u | ∃ a : G → ℂ, InL1 a ∧ u = conv a t}

/-- If `t ∈ ℓ¹` is not left invertible, then `A * t` is a proper left ideal. -/
theorem properLeft_principal {t : G → ℂ} (ht : InL1 t)
    (hni : ∀ c : G → ℂ, InL1 c → conv c t ≠ delta 1) : ProperLeft (principal t) where
  inside := by
    rintro _ ⟨a, ha, rfl⟩
    exact inL1_conv ha ht
  zero := ⟨0, inL1_zero, (conv_zero_left t).symm⟩
  sub := by
    rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ - a₂, inL1_sub ha₁ ha₂, (conv_sub_left ha₁ ha₂ ht).symm⟩
  smul := by
    rintro k _ ⟨a, ha, rfl⟩
    exact ⟨k • a, inL1_smul k ha, (conv_smul_left k a t).symm⟩
  absorb := by
    rintro f hf _ ⟨a, ha, rfl⟩
    exact ⟨conv f a, inL1_conv hf ha, (conv_assoc hf ha ht).symm⟩
  proper := ⟨delta 1, inL1_delta 1, by
    rintro ⟨c, hc, h⟩
    exact hni c hc h.symm⟩

/-- A non-left-invertible `t ∈ ℓ¹` lies in a maximal left ideal. -/
theorem exists_maximal_of_not_leftInv {t : G → ℂ} (ht : InL1 t)
    (hni : ∀ c : G → ℂ, InL1 c → conv c t ≠ delta 1) :
    ∃ L : Set (G → ℂ), ProperLeft L ∧
      (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) ∧ t ∈ L := by
  obtain ⟨L, hL, hsub, hmax⟩ := exists_maximal_properLeft (properLeft_principal ht hni)
  exact ⟨L, hL, hmax, hsub ⟨delta 1, inL1_delta 1, (conv_delta_one_left t).symm⟩⟩

/-- a maximal left ideal `L` gives the point `(L : A)` of `Prim G` -/
noncomputable def primOf {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) : Prim G :=
  ⟨quot L, primitive_quot hL hmax⟩

theorem primOf_val {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) :
    (primOf hL hmax).val = quot L := rfl

/-- the augmentation ideal as a point of `Prim G` -/
noncomputable def augPrim (G : Type) [Group G] : Prim G := ⟨aug G, primitive_aug⟩

theorem augPrim_val : (augPrim G).val = aug G := rfl

/-! ## Final glue (conditional on the two inputs still to be formalized)

`semis`  = Fact 3 of the plan (semisimplicity: a nonzero `ℓ¹` function is outside some primitive ideal);
`second` = "Second point" + "Claim" of the plan (for a non-FC group there is a primitive `Q ≠ I₀`
           such that `f ∉ I₀`, `g ∉ Q` implies `f * a * g ≠ 0` for some `a`). -/
theorem fc_of_hausdorff_aux (H : Type) [Group H]
    (semis : ∀ h : H → ℂ, InL1 h → h ≠ 0 → ∃ R : Prim H, h ∉ R.val)
    (second : (¬ ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite) →
      ∃ Q : Prim H, Q.val ≠ aug H ∧ ∀ f g : H → ℂ, InL1 f → InL1 g → f ∉ aug H → g ∉ Q.val →
        ∃ a : H → ℂ, InL1 a ∧ conv (conv f a) g ≠ 0)
    (hT2 : T2Space (Prim H)) : ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite := by
  by_contra hFC
  obtain ⟨Q, hQne, hQ⟩ := second hFC
  have hne : augPrim H ≠ Q := fun h => hQne (by rw [← h, augPrim_val])
  obtain ⟨U, V, hU, hV, hPU, hQV, hdisj⟩ := t2_separation hne
  obtain ⟨f, hf, hfP, hfU⟩ := exists_basic_nhd hU hPU
  obtain ⟨g, hg, hgQ, hgV⟩ := exists_basic_nhd hV hQV
  obtain ⟨a, ha, hne0⟩ := hQ f g hf hg hfP hgQ
  obtain ⟨R, hR⟩ := semis _ (inL1_conv (inL1_conv hf ha) hg) hne0
  obtain ⟨L, hL, hmax, hRL⟩ := prim_eq_quot R
  rw [hRL] at hR
  have hfR : R ∈ U := hfU (by
    show f ∉ R.val
    rw [hRL]
    exact fun h => hR (quot_conv_right (quot_conv_right h ha) hg))
  have hgR : R ∈ V := hgV (by
    show g ∉ R.val
    rw [hRL]
    exact fun h => hR (quot_conv_left hL (inL1_conv hf ha) h))
  exact Set.disjoint_left.1 hdisj hfR hgR

/-! ## Part D/E preliminaries (fully proved) -/

/-- algebraic half of the "Claim": if `f * a * g = 0` for all `a ∈ ℓ¹`, then `f` annihilates all
conjugates of all left translates of `g`. -/
theorem conv_conj_eq_zero {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g)
    (h : ∀ a : G → ℂ, InL1 a → conv (conv f a) g = 0) (t x : G) :
    conv f (fun y => g (t * x⁻¹ * y * x)) = 0 := by
  have e : (fun y => g (t * x⁻¹ * y * x)) = conv (conv (delta (x * t⁻¹)) g) (delta x⁻¹) := by
    funext y
    rw [conv_delta_right, conv_delta_left]
    congr 1
    group
  rw [e, ← conv_assoc hf (inL1_conv (inL1_delta _) hg) (inL1_delta _),
    ← conv_assoc hf (inL1_delta _) hg, h _ (inL1_delta _), conv_zero_left]

/-- the FC-centre `N = {x | the conjugacy class of x is finite}` -/
def fcCentre (G : Type) [Group G] : Subgroup G where
  carrier := {x | (Set.range fun y : G => y * x * y⁻¹).Finite}
  one_mem' := by
    show (Set.range fun y : G => y * 1 * y⁻¹).Finite
    have hsub : (Set.range fun y : G => y * 1 * y⁻¹) ⊆ {1} := by
      rintro _ ⟨y, rfl⟩
      simp
    exact (Set.finite_singleton 1).subset hsub
  mul_mem' := by
    intro a b ha hb
    show (Set.range fun y : G => y * (a * b) * y⁻¹).Finite
    have hsub : (Set.range fun y : G => y * (a * b) * y⁻¹) ⊆
        Set.image2 (fun u v => u * v) (Set.range fun y : G => y * a * y⁻¹)
          (Set.range fun y : G => y * b * y⁻¹) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨y * a * y⁻¹, ⟨y, rfl⟩, y * b * y⁻¹, ⟨y, rfl⟩, ?_⟩
      show y * a * y⁻¹ * (y * b * y⁻¹) = y * (a * b) * y⁻¹
      group
    exact (Set.Finite.image2 _ ha hb).subset hsub
  inv_mem' := by
    intro a ha
    show (Set.range fun y : G => y * a⁻¹ * y⁻¹).Finite
    have hsub : (Set.range fun y : G => y * a⁻¹ * y⁻¹) ⊆
        (fun z => z⁻¹) '' (Set.range fun y : G => y * a * y⁻¹) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨y * a * y⁻¹, ⟨y, rfl⟩, ?_⟩
      show (y * a * y⁻¹)⁻¹ = y * a⁻¹ * y⁻¹
      group
    exact (Set.Finite.image _ ha).subset hsub

theorem mem_fcCentre {x : G} :
    x ∈ fcCentre G ↔ (Set.range fun y : G => y * x * y⁻¹).Finite := Iff.rfl

instance fcCentre_normal : (fcCentre G).Normal where
  conj_mem := by
    intro n hn g
    rw [mem_fcCentre] at hn ⊢
    have hsub : (Set.range fun y : G => y * (g * n * g⁻¹) * y⁻¹) ⊆
        (Set.range fun y : G => y * n * y⁻¹) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨y * g, ?_⟩
      show y * g * n * (y * g)⁻¹ = y * (g * n * g⁻¹) * y⁻¹
      group
    exact hn.subset hsub

/-- a non-FC group has an element outside its FC-centre -/
theorem exists_notMem_fcCentre
    (h : ¬ ∀ x : G, (Set.range fun y : G => y * x * y⁻¹).Finite) : ∃ k : G, k ∉ fcCentre G := by
  by_contra hcon
  exact h (fun x => mem_fcCentre.1 (by
    by_contra hx
    exact hcon ⟨x, hx⟩))

theorem quot_mono {L M : Set (G → ℂ)} (h : L ⊆ M) : quot L ⊆ quot M :=
  fun f hf => ⟨hf.1, fun g hg => h (hf.2 g hg)⟩

/-- "Second point", abstract half: a proper left ideal `L₀ ⊄ I₀` yields a point `Q ≠ I₀` of
`Prim G` with `(L₀ : A) ⊆ Q`. -/
theorem exists_prim_ne_aug {L₀ : Set (G → ℂ)} (hL₀ : ProperLeft L₀) {t : G → ℂ}
    (ht : t ∈ L₀) (hta : t ∉ aug G) :
    ∃ Q : Prim G, Q.val ≠ aug G ∧ quot L₀ ⊆ Q.val := by
  obtain ⟨L, hL, hsub, hmax⟩ := exists_maximal_properLeft hL₀
  refine ⟨primOf hL hmax, ?_, ?_⟩
  · rw [primOf_val]
    intro h
    have h1 : aug G ⊆ L := by
      rw [← h]
      exact quot_subset L
    have h2 : L = aug G := aug_maximal hL h1
    apply hta
    rw [← h2]
    exact hsub ht
  · rw [primOf_val]
    exact quot_mono hsub

/-! ## Part C preliminaries (fully proved) -/

/-- the involution `h^*(x) = conj (h x⁻¹)` -/
noncomputable def adj (h : G → ℂ) : G → ℂ := fun x => (starRingEnd ℂ) (h x⁻¹)

theorem inL1_adj {h : G → ℂ} (hh : InL1 h) : InL1 (adj h) := by
  have h1 : Summable (fun x : G => ‖h x⁻¹‖) := (Equiv.inv G).summable_iff.2 hh
  simpa only [InL1, adj, RCLike.norm_conj] using h1

/-- squared `ℓ²` norm -/
noncomputable def n2 (ξ : G → ℂ) : ℝ := ∑' x, ‖ξ x‖ ^ 2

theorem summable_sq {ξ : G → ℂ} (hξ : InL1 ξ) : Summable (fun x => ‖ξ x‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
    (Summable.mul_right (∑' y, ‖ξ y‖) hξ)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm hξ x) (norm_nonneg _)

/-- real Fubini identity behind Young's inequality -/
theorem tsum_tsum_shear_norm {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    ∑' x, ∑' y, ‖f y‖ * ‖g (y⁻¹ * x)‖ = (∑' y, ‖f y‖) * ∑' x, ‖g x‖ := by
  have hs := summable_shear_norm hf hg
  have h1 : ∑' x, ∑' y, ‖f y‖ * ‖g (y⁻¹ * x)‖ = ∑' y, ∑' x, ‖f y‖ * ‖g (y⁻¹ * x)‖ :=
    Summable.tsum_comm (f := fun y x => ‖f y‖ * ‖g (y⁻¹ * x)‖) hs
  rw [h1, ← tsum_mul_right]
  refine tsum_congr (fun y => ?_)
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.mulLeft y⁻¹).tsum_eq (fun x => ‖g x‖)

/-- weighted Cauchy–Schwarz (Jensen) via the discriminant: `(Σ w u)² ≤ (Σ w)(Σ w u²)`. -/
theorem sq_tsum_mul_le {w u : G → ℝ} (hw : Summable w) (hwu : Summable (fun y => w y * u y))
    (hwuu : Summable (fun y => w y * u y ^ 2)) (hw0 : ∀ y, 0 ≤ w y) :
    (∑' y, w y * u y) ^ 2 ≤ (∑' y, w y) * ∑' y, w y * u y ^ 2 := by
  have key : ∀ m : ℝ, 0 ≤ (∑' y, w y) * (m * m) + (-2 * ∑' y, w y * u y) * m
      + ∑' y, w y * u y ^ 2 := by
    intro m
    have hs : Summable (fun y => w y * (u y - m) ^ 2) := by
      have h3 := (hwuu.sub (hwu.mul_left (2 * m))).add (hw.mul_left (m * m))
      refine h3.congr (fun y => ?_)
      ring
    have h0 : 0 ≤ ∑' y, w y * (u y - m) ^ 2 :=
      tsum_nonneg (fun y => mul_nonneg (hw0 y) (sq_nonneg _))
    have h4 : ∑' y, w y * (u y - m) ^ 2
        = (∑' y, w y * u y ^ 2) - 2 * m * (∑' y, w y * u y) + m * m * ∑' y, w y := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hwuu.tsum_sub (hwu.mul_left (2 * m)),
        ← (hwuu.sub (hwu.mul_left (2 * m))).tsum_add (hw.mul_left (m * m))]
      refine tsum_congr (fun y => ?_)
      ring
    rw [h4] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-- Young's inequality: `‖a * ξ‖₂² ≤ ‖a‖₁² ‖ξ‖₂²`. -/
theorem n2_conv_le {a ξ : G → ℂ} (ha : InL1 a) (hξ : InL1 ξ) :
    n2 (conv a ξ) ≤ (∑' y, ‖a y‖) ^ 2 * n2 ξ := by
  have hnorm : ∀ x, ‖((‖ξ x‖ ^ 2 : ℝ) : ℂ)‖ = ‖ξ x‖ ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hg : InL1 (fun x => ((‖ξ x‖ ^ 2 : ℝ) : ℂ)) := by
    show Summable (fun x => ‖((‖ξ x‖ ^ 2 : ℝ) : ℂ)‖)
    refine (summable_sq hξ).congr (fun x => ?_)
    rw [hnorm]
  have hpt : ∀ x, ‖conv a ξ x‖ ^ 2 ≤ (∑' y, ‖a y‖) * ∑' y, ‖a y‖ * ‖ξ (y⁻¹ * x)‖ ^ 2 := by
    intro x
    have h1 := norm_conv_le ha hξ x
    have h2 : Summable (fun y => ‖a y‖ * ‖ξ (y⁻¹ * x)‖ ^ 2) := by
      refine (summable_fiber_norm ha hg x).congr (fun y => ?_)
      rw [hnorm]
    have h4 := sq_tsum_mul_le (w := fun y => ‖a y‖) (u := fun y => ‖ξ (y⁻¹ * x)‖) ha
      (summable_fiber_norm ha hξ x) h2 (fun _ => norm_nonneg _)
    calc ‖conv a ξ x‖ ^ 2 ≤ (∑' y, ‖a y‖ * ‖ξ (y⁻¹ * x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h4
  have hsumR : Summable (fun x => (∑' y, ‖a y‖) * ∑' y, ‖a y‖ * ‖ξ (y⁻¹ * x)‖ ^ 2) := by
    have h5 : Summable (fun x : G => ∑' y : G, ‖a y‖ * ‖((‖ξ (y⁻¹ * x)‖ ^ 2 : ℝ) : ℂ)‖) :=
      (summable_shear_norm ha hg).prod_symm.prod
    refine (h5.mul_left (∑' y, ‖a y‖)).congr (fun x => ?_)
    simp only [hnorm]
  have h7 := tsum_tsum_shear_norm ha hg
  simp only [hnorm] at h7
  calc n2 (conv a ξ) = ∑' x, ‖conv a ξ x‖ ^ 2 := rfl
    _ ≤ ∑' x, (∑' y, ‖a y‖) * ∑' y, ‖a y‖ * ‖ξ (y⁻¹ * x)‖ ^ 2 :=
        Summable.tsum_le_tsum hpt (summable_sq (inL1_conv ha hξ)) hsumR
    _ = (∑' y, ‖a y‖) * ∑' x, ∑' y, ‖a y‖ * ‖ξ (y⁻¹ * x)‖ ^ 2 := tsum_mul_left
    _ = (∑' y, ‖a y‖) * ((∑' y, ‖a y‖) * ∑' x, ‖ξ x‖ ^ 2) := by rw [h7]
    _ = (∑' y, ‖a y‖) ^ 2 * n2 ξ := by
        rw [n2]
        ring

theorem n2_nonneg (ξ : G → ℂ) : 0 ≤ n2 ξ := tsum_nonneg (fun _ => by positivity)

theorem n2_delta (a : G) : n2 (delta a) = 1 := by
  unfold n2
  rw [tsum_eq_single a (fun y hy => by simp [delta_of_ne hy])]
  simp [delta_self]

theorem n2_smul (c : ℂ) (ξ : G → ℂ) : n2 (c • ξ) = ‖c‖ ^ 2 * n2 ξ := by
  unfold n2
  rw [← tsum_mul_left]
  refine tsum_congr (fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

theorem n2_pos {h : G → ℂ} (hh : InL1 h) (h0 : h ≠ 0) : 0 < n2 h := by
  obtain ⟨x, hx⟩ : ∃ x, h x ≠ 0 := by
    by_contra hcon
    exact h0 (funext fun x => by
      by_contra hx
      exact hcon ⟨x, hx⟩)
  have h1 : ‖h x‖ ^ 2 ≤ n2 h :=
    Summable.le_tsum (summable_sq hh) x (fun _ _ => by positivity)
  have h2 : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  linarith

theorem adj_delta (a : G) : adj (delta a) = delta a⁻¹ := by
  funext x
  by_cases h : x = a⁻¹
  · subst h
    simp [adj, delta_self]
  · have h' : x⁻¹ ≠ a := fun e => h (by rw [← e, inv_inv])
    simp [adj, delta_of_ne h, delta_of_ne h']

/-- the pairing `⟨η, ξ⟩ = Σ conj (η x) * ξ x` -/
noncomputable def ip (η ξ : G → ℂ) : ℂ := ∑' x, (starRingEnd ℂ) (η x) * ξ x

theorem summable_ip {η ξ : G → ℂ} (hη : InL1 η) (hξ : InL1 ξ) :
    Summable (fun x => (starRingEnd ℂ) (η x) * ξ x) := by
  refine Summable.of_norm_bounded (Summable.mul_right (∑' y, ‖ξ y‖) hη) (fun x => ?_)
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm hξ x) (norm_nonneg _)

theorem ip_self (ξ : G → ℂ) : ip ξ ξ = ((n2 ξ : ℝ) : ℂ) := by
  unfold ip n2
  rw [Complex.ofReal_tsum]
  refine tsum_congr (fun x => ?_)
  rw [Complex.conj_mul']
  push_cast
  rfl

/-- Cauchy–Schwarz for `ℓ¹` functions: `(Σ ‖η‖‖ξ‖)² ≤ n2 η * n2 ξ`. -/
theorem sq_tsum_norm_mul_le {η ξ : G → ℂ} (hη : InL1 η) (hξ : InL1 ξ) :
    (∑' x, ‖η x‖ * ‖ξ x‖) ^ 2 ≤ n2 η * n2 ξ := by
  have h1 := summable_sq hη
  have h2 := summable_sq hξ
  have h3 : Summable (fun x => ‖η x‖ * ‖ξ x‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => mul_le_mul_of_nonneg_left (norm_le_tsum_norm hξ x) (norm_nonneg _))
      (Summable.mul_right (∑' y, ‖ξ y‖) hη)
  have key : ∀ m : ℝ, 0 ≤ n2 η * (m * m) + (-2 * ∑' x, ‖η x‖ * ‖ξ x‖) * m + n2 ξ := by
    intro m
    have h0 : 0 ≤ ∑' x, (‖η x‖ * m - ‖ξ x‖) ^ 2 := tsum_nonneg (fun x => sq_nonneg _)
    have h4 : ∑' x, (‖η x‖ * m - ‖ξ x‖) ^ 2
        = m * m * n2 η - 2 * m * (∑' x, ‖η x‖ * ‖ξ x‖) + n2 ξ := by
      unfold n2
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (h1.mul_left (m * m)).tsum_sub (h3.mul_left (2 * m)),
        ← ((h1.mul_left (m * m)).sub (h3.mul_left (2 * m))).tsum_add h2]
      refine tsum_congr (fun x => ?_)
      ring
    rw [h4] at h0
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith [hd]

/-
REMAINING (see the "SLICE FWD" section at the end of mo-104559-c2.plan.txt for details):
  C. semis  : ∀ h : G → ℂ, InL1 h → h ≠ 0 → ∃ R : Prim G, h ∉ R.val
     (ip pairing, adjoint identity, μ = sup n2 (conv h ξ), t = μ • delta 1 - conv (adj h) h not left
      invertible, then exists_maximal_of_not_leftInv + primOf)
  D. lemmaX : InL1 f → InL1 g → (∀ x, conv f (fun y => g (x⁻¹ * y * x)) = 0) →
       (∑' y, f y) * (∑' y : fcCentre G, g y) = 0
  E. second : the second hypothesis of fc_of_hausdorff_aux (push-forward to G ⧸ fcCentre G,
     exists_prim_ne_aug, conv_conj_eq_zero, lemmaX)
  F. theorem fc_of_hausdorff : ∀ (H : Type) [Group H] [Infinite H], T2Space (Prim H) →
       ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite :=
       fun H _ _ => fc_of_hausdorff_aux H semis second
-/


/-! ## Part C : semisimplicity (`semis`), fully proved -/

theorem ip_eq_conv (η ξ : G → ℂ) : ip η ξ = conv (adj η) ξ 1 := by
  have e : ∑' y : G, (starRingEnd ℂ) (η y⁻¹) * ξ y⁻¹ = ∑' x, (starRingEnd ℂ) (η x) * ξ x :=
    (Equiv.inv G).tsum_eq (fun x => (starRingEnd ℂ) (η x) * ξ x)
  simp only [ip, conv, adj, mul_one]
  exact e.symm

/-- the involution is anti-multiplicative -/
theorem adj_conv (a b : G → ℂ) : adj (conv a b) = conv (adj b) (adj a) := by
  funext x
  have e : ∑' y : G, (starRingEnd ℂ) (b (x * y)⁻¹) * (starRingEnd ℂ) (a ((x * y)⁻¹ * x)⁻¹)
      = ∑' z : G, (starRingEnd ℂ) (b z⁻¹) * (starRingEnd ℂ) (a (z⁻¹ * x)⁻¹) :=
    (Equiv.mulLeft x).tsum_eq
      (fun z => (starRingEnd ℂ) (b z⁻¹) * (starRingEnd ℂ) (a (z⁻¹ * x)⁻¹))
  simp only [adj, conv]
  rw [← e, Complex.conj_tsum]
  refine tsum_congr (fun y => ?_)
  have h1 : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by group
  have h2 : ((x * y)⁻¹ * x)⁻¹ = y := by group
  rw [h2, h1, map_mul]
  exact mul_comm _ _

/-- adjoint identity `⟨η, h^* * ξ⟩ = ⟨h * η, ξ⟩` -/
theorem ip_adj {h η ξ : G → ℂ} (hh : InL1 h) (hη : InL1 η) (hξ : InL1 ξ) :
    ip η (conv (adj h) ξ) = ip (conv h η) ξ := by
  rw [ip_eq_conv, ip_eq_conv, adj_conv, conv_assoc (inL1_adj hη) (inL1_adj hh) hξ]

theorem ip_smul_left (c : ℂ) (η ξ : G → ℂ) : ip (c • η) ξ = (starRingEnd ℂ) c * ip η ξ := by
  unfold ip
  rw [← tsum_mul_left]
  refine tsum_congr (fun x => ?_)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem norm_sub_sq_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ((starRingEnd ℂ) z * w).re + ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem n2_sub {a b : G → ℂ} (ha : InL1 a) (hb : InL1 b) :
    n2 (a - b) = n2 a - 2 * (ip a b).re + n2 b := by
  have h1 := summable_sq ha
  have h2 := summable_sq hb
  have h3 := summable_ip ha hb
  have h3r : Summable (fun x => ((starRingEnd ℂ) (a x) * b x).re) :=
    ((Complex.hasSum_iff _ _).1 h3.hasSum).1.summable
  have hre : (ip a b).re = ∑' x, ((starRingEnd ℂ) (a x) * b x).re := Complex.re_tsum h3
  rw [hre]
  unfold n2
  rw [← tsum_mul_left, ← h1.tsum_sub (h3r.mul_left 2), ← (h1.sub (h3r.mul_left 2)).tsum_add h2]
  refine tsum_congr (fun x => ?_)
  rw [Pi.sub_apply]
  exact norm_sub_sq_complex (a x) (b x)

theorem n2_zero : n2 (0 : G → ℂ) = 0 := by simp [n2]

theorem norm_ip_sq_le {η ξ : G → ℂ} (hη : InL1 η) (hξ : InL1 ξ) :
    ‖ip η ξ‖ ^ 2 ≤ n2 η * n2 ξ := by
  have h3 : Summable (fun x => ‖η x‖ * ‖ξ x‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun x => mul_le_mul_of_nonneg_left (norm_le_tsum_norm hξ x) (norm_nonneg _))
      (Summable.mul_right (∑' y, ‖ξ y‖) hη)
  have h1 : ‖ip η ξ‖ ≤ ∑' x, ‖η x‖ * ‖ξ x‖ := by
    have h := norm_tsum_le_tsum_norm (f := fun x => (starRingEnd ℂ) (η x) * ξ x)
      (by simpa only [norm_mul, RCLike.norm_conj] using h3)
    simpa only [ip, norm_mul, RCLike.norm_conj] using h
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_tsum_norm_mul_le hη hξ)

/-- the values `‖h * ξ‖₂²` over the `ℓ²` unit ball of `ℓ¹` functions -/
def opSet (h : G → ℂ) : Set ℝ := {r | ∃ ξ : G → ℂ, InL1 ξ ∧ n2 ξ ≤ 1 ∧ r = n2 (conv h ξ)}

/-- squared operator norm of `ξ ↦ h * ξ` on `ℓ²` -/
noncomputable def opN (h : G → ℂ) : ℝ := sSup (opSet h)

theorem opSet_bdd {h : G → ℂ} (hh : InL1 h) : BddAbove (opSet h) := by
  refine ⟨(∑' y, ‖h y‖) ^ 2, ?_⟩
  rintro r ⟨ξ, hξ, h1, rfl⟩
  have h0 : 0 ≤ (∑' y, ‖h y‖) ^ 2 := by positivity
  calc n2 (conv h ξ) ≤ (∑' y, ‖h y‖) ^ 2 * n2 ξ := n2_conv_le hh hξ
    _ ≤ (∑' y, ‖h y‖) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 h0
    _ = (∑' y, ‖h y‖) ^ 2 := mul_one _

theorem le_opN {h ξ : G → ℂ} (hh : InL1 h) (hξ : InL1 ξ) (h1 : n2 ξ ≤ 1) :
    n2 (conv h ξ) ≤ opN h :=
  le_csSup (opSet_bdd hh) ⟨ξ, hξ, h1, rfl⟩

theorem opN_nonneg {h : G → ℂ} (hh : InL1 h) : 0 ≤ opN h :=
  (n2_nonneg _).trans (le_opN hh inL1_zero (by rw [n2_zero]; exact zero_le_one))

theorem opN_pos {h : G → ℂ} (hh : InL1 h) (h0 : h ≠ 0) : 0 < opN h := by
  have h1 := le_opN hh (inL1_delta 1) (le_of_eq (n2_delta 1))
  rw [conv_delta_one_right] at h1
  exact lt_of_lt_of_le (n2_pos hh h0) h1

theorem n2_conv_le_opN {h ξ : G → ℂ} (hh : InL1 h) (hξ : InL1 ξ) :
    n2 (conv h ξ) ≤ opN h * n2 ξ := by
  by_cases h0 : ξ = 0
  · subst h0
    rw [conv_zero_right, n2_zero, mul_zero]
  · have hpos := n2_pos hξ h0
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = (n2 ξ)⁻¹ :=
      ⟨(Real.sqrt (n2 ξ))⁻¹, by rw [inv_pow, Real.sq_sqrt hpos.le]⟩
    have hs2 : ‖((s : ℝ) : ℂ)‖ ^ 2 = (n2 ξ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hs]
    have h1 : n2 (((s : ℝ) : ℂ) • ξ) ≤ 1 := by
      rw [n2_smul, hs2, inv_mul_cancel₀ hpos.ne']
    have h2 := le_opN hh (inL1_smul _ hξ) h1
    rw [conv_smul_right, n2_smul, hs2] at h2
    calc n2 (conv h ξ) = n2 ξ * ((n2 ξ)⁻¹ * n2 (conv h ξ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ n2 ξ * opN h := mul_le_mul_of_nonneg_left h2 hpos.le
      _ = opN h * n2 ξ := mul_comm _ _

theorem n2_conv_adj_le {h ζ : G → ℂ} (hh : InL1 h) (hζ : InL1 ζ) :
    n2 (conv (adj h) ζ) ≤ opN h * n2 ζ := by
  have hu := inL1_conv (inL1_adj hh) hζ
  have h1 : ((n2 (conv (adj h) ζ) : ℝ) : ℂ) = ip (conv h (conv (adj h) ζ)) ζ := by
    rw [← ip_self]
    exact ip_adj hh hu hζ
  have h2 : n2 (conv (adj h) ζ) ^ 2 ≤ n2 (conv h (conv (adj h) ζ)) * n2 ζ := by
    have h3 := norm_ip_sq_le (inL1_conv hh hu) hζ
    rw [← h1, Complex.norm_real, Real.norm_of_nonneg (n2_nonneg _)] at h3
    exact h3
  have h4 := n2_conv_le_opN hh hu
  have hμ := opN_nonneg hh
  by_cases h0 : n2 (conv (adj h) ζ) = 0
  · rw [h0]
    exact mul_nonneg hμ (n2_nonneg ζ)
  · have hpos : 0 < n2 (conv (adj h) ζ) := lt_of_le_of_ne (n2_nonneg _) (Ne.symm h0)
    have h5 : n2 (conv (adj h) ζ) ^ 2 ≤ opN h * n2 (conv (adj h) ζ) * n2 ζ :=
      h2.trans (mul_le_mul_of_nonneg_right h4 (n2_nonneg ζ))
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith [h5]

theorem n2_t_le {h ξ : G → ℂ} (hh : InL1 h) (hξ : InL1 ξ) :
    n2 (conv ((opN h : ℂ) • delta 1 - conv (adj h) h) ξ)
      ≤ opN h * (opN h * n2 ξ - n2 (conv h ξ)) := by
  have hμ := opN_nonneg hh
  have hζ := inL1_conv hh hξ
  have hw := inL1_conv (inL1_adj hh) hζ
  have e : conv ((opN h : ℂ) • delta 1 - conv (adj h) h) ξ
      = (opN h : ℂ) • ξ - conv (adj h) (conv h ξ) := by
    rw [conv_sub_left (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hh) hh) hξ,
      conv_smul_left, conv_delta_one_left, conv_assoc (inL1_adj hh) hh hξ]
  have h1 : ip ((opN h : ℂ) • ξ) (conv (adj h) (conv h ξ))
      = ((opN h * n2 (conv h ξ) : ℝ) : ℂ) := by
    rw [ip_smul_left, ip_adj hh hξ hζ, ip_self, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [e, n2_sub (inL1_smul _ hξ) hw, n2_smul, Complex.norm_real, Real.norm_of_nonneg hμ, h1,
    Complex.ofReal_re]
  have h2 := n2_conv_adj_le hh hζ
  nlinarith [h2]

/-- `μ δ₁ - h^* * h` (with `μ = ‖h‖²_op`) has no left inverse in `ℓ¹`. -/
theorem not_leftInv {h : G → ℂ} (hh : InL1 h) (h0 : h ≠ 0) (c : G → ℂ) (hc : InL1 c) :
    conv c ((opN h : ℂ) • delta 1 - conv (adj h) h) ≠ delta 1 := by
  intro hct
  have hμ := opN_pos hh h0
  have ht : InL1 ((opN h : ℂ) • delta 1 - conv (adj h) h) :=
    inL1_sub (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hh) hh)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (∑' y, ‖c y‖) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have key : ∀ ξ : G → ℂ, InL1 ξ →
      n2 ξ ≤ C * (opN h * (opN h * n2 ξ - n2 (conv h ξ))) := by
    intro ξ hξ
    have h1 : conv c (conv ((opN h : ℂ) • delta 1 - conv (adj h) h) ξ) = ξ := by
      rw [← conv_assoc hc ht hξ, hct, conv_delta_one_left]
    have h2 := n2_conv_le hc (inL1_conv ht hξ)
    rw [h1, ← hCdef] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (n2_t_le hh hξ) hC0)
  have hd := key (delta 1) (inL1_delta 1)
  rw [n2_delta, conv_delta_one_right] at hd
  have hCμ : 0 < C * opN h := by
    by_contra hcon
    have h3 : C * opN h = 0 := le_antisymm (not_lt.1 hcon) (mul_nonneg hC0 hμ.le)
    have h4 : C * (opN h * (opN h * 1 - n2 h)) = 0 := by rw [← mul_assoc, h3, zero_mul]
    linarith
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (C * opN h) = 1 :=
    ⟨(C * opN h)⁻¹, inv_pos.2 hCμ, inv_mul_cancel₀ hCμ.ne'⟩
  have hB : ∀ r ∈ opSet h, r ≤ max (opN h - ε) 0 := by
    rintro r ⟨ξ, hξ, h1, rfl⟩
    have h5 : ε * n2 ξ ≤ ε * (C * (opN h * (opN h * n2 ξ - n2 (conv h ξ)))) :=
      mul_le_mul_of_nonneg_left (key ξ hξ) hε0.le
    have h6 : ε * (C * (opN h * (opN h * n2 ξ - n2 (conv h ξ))))
        = opN h * n2 ξ - n2 (conv h ξ) := by
      rw [← mul_assoc C, ← mul_assoc ε, hε, one_mul]
    rw [h6] at h5
    have h7 : n2 (conv h ξ) ≤ (opN h - ε) * n2 ξ := by nlinarith [h5]
    by_cases hcase : 0 ≤ opN h - ε
    · exact le_max_of_le_left (h7.trans (mul_le_of_le_one_right hcase h1))
    · have hneg : opN h - ε < 0 := not_le.1 hcase
      exact le_max_of_le_right (h7.trans (by nlinarith [n2_nonneg ξ, hneg]))
  have hne : (opSet h).Nonempty :=
    ⟨_, 0, inL1_zero, by rw [n2_zero]; exact zero_le_one, rfl⟩
  have h8 : opN h ≤ max (opN h - ε) 0 := csSup_le hne hB
  rcases le_max_iff.1 h8 with h9 | h9
  · linarith
  · linarith

/-- Fact 3 (semisimplicity): a nonzero `ℓ¹` function lies outside some primitive ideal. -/
theorem semis (h : G → ℂ) (hh : InL1 h) (h0 : h ≠ 0) : ∃ R : Prim G, h ∉ R.val := by
  have hμ := opN_pos hh h0
  have ht : InL1 ((opN h : ℂ) • delta 1 - conv (adj h) h) :=
    inL1_sub (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hh) hh)
  obtain ⟨L, hL, hmax, htL⟩ := exists_maximal_of_not_leftInv ht (not_leftInv hh h0)
  refine ⟨primOf hL hmax, ?_⟩
  rw [primOf_val]
  intro hq
  have h1 : conv (adj h) h ∈ L := quot_subset L (quot_conv_left hL (inL1_adj hh) hq)
  have h2 : (opN h : ℂ) • delta 1 ∈ L := by
    have h := mem_add hL htL h1
    rwa [sub_add_cancel] at h
  have h3 : ((opN h : ℂ))⁻¹ • ((opN h : ℂ) • delta 1) ∈ L := hL.smul _ _ h2
  rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hμ.ne'), one_smul] at h3
  exact delta_one_notMem hL h3

/-- Hausdorff ⇒ FC, reduced to the single remaining input `second` (Part E). -/
theorem fc_of_hausdorff_of_second (H : Type) [Group H]
    (second : (¬ ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite) →
      ∃ Q : Prim H, Q.val ≠ aug H ∧ ∀ f g : H → ℂ, InL1 f → InL1 g → f ∉ aug H → g ∉ Q.val →
        ∃ a : H → ℂ, InL1 a ∧ conv (conv f a) g ≠ 0)
    (hT2 : T2Space (Prim H)) : ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite :=
  fc_of_hausdorff_aux H semis second hT2

/-! ## Part E, last step (E6), fully proved: `second` from Lemma X and a suitable left ideal -/

/-- E6: if `L₀` is a proper left ideal containing some `t ∉ I₀` and such that every `j ∈ ℓ¹` all of
whose `N`-coset sums vanish (`N = fcCentre G`) lies in `(L₀ : A)`, then Lemma X gives `second`. -/
theorem second_of_ideal
    (hX : ∀ f g : G → ℂ, InL1 f → InL1 g → (∀ x : G, conv f (fun y => g (x⁻¹ * y * x)) = 0) →
      (∑' y, f y) * (∑' y : fcCentre G, g (y : G)) = 0)
    {L₀ : Set (G → ℂ)} (hL₀ : ProperLeft L₀) {t : G → ℂ} (ht : t ∈ L₀) (hta : t ∉ aug G)
    (hJ : ∀ j : G → ℂ, InL1 j → (∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) →
      j ∈ quot L₀) :
    ∃ Q : Prim G, Q.val ≠ aug G ∧ ∀ f g : G → ℂ, InL1 f → InL1 g → f ∉ aug G → g ∉ Q.val →
      ∃ a : G → ℂ, InL1 a ∧ conv (conv f a) g ≠ 0 := by
  obtain ⟨Q, hQne, hQsub⟩ := exists_prim_ne_aug hL₀ ht hta
  refine ⟨Q, hQne, fun f g hf hg hfa hgQ => ?_⟩
  by_contra hcon
  have hall : ∀ a : G → ℂ, InL1 a → conv (conv f a) g = 0 := by
    intro a ha
    by_contra h
    exact hcon ⟨a, ha, h⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : G, ∑' y : fcCentre G, g (t₀ * (y : G)) ≠ 0 := by
    by_contra h
    exact hgQ (hQsub (hJ g hg (fun t₀ => by
      by_contra h'
      exact h ⟨t₀, h'⟩)))
  have hg1 : Summable (fun y : G => ‖g (t₀ * y)‖) := (Equiv.mulLeft t₀).summable_iff.2 hg
  have hg' : InL1 (fun y => g (t₀ * y)) := hg1
  have hz : ∀ x : G, conv f (fun y => g (t₀ * (x⁻¹ * y * x))) = 0 := by
    intro x
    have h1 := conv_conj_eq_zero hf hg hall t₀ x
    have e : (fun y => g (t₀ * (x⁻¹ * y * x))) = (fun y => g (t₀ * x⁻¹ * y * x)) := by
      funext y
      simp only [mul_assoc]
    rw [e]
    exact h1
  have h2 := hX f (fun y => g (t₀ * y)) hf hg' hz
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hfa ⟨hf, h3⟩
  · exact ht₀ h3

/-- Hausdorff ⇒ FC from Lemma X (`hX`, Part D) and the one remaining input `hE` (Part E1–E4: for a
non-FC group, a proper left ideal `L₀ ∌`-contained in `I₀` whose quotient ideal contains the kernel
of the push-forward to `G ⧸ fcCentre G`). -/
theorem fc_of_hausdorff_of_X_of_ideal
    (hX : ∀ (G : Type) [Group G] (f g : G → ℂ), InL1 f → InL1 g →
      (∀ x : G, conv f (fun y => g (x⁻¹ * y * x)) = 0) →
      (∑' y, f y) * (∑' y : fcCentre G, g (y : G)) = 0)
    (hE : ∀ (G : Type) [Group G], (¬ ∀ x : G, (Set.range fun y : G => y * x * y⁻¹).Finite) →
      ∃ (L₀ : Set (G → ℂ)) (t : G → ℂ), ProperLeft L₀ ∧ t ∈ L₀ ∧ t ∉ aug G ∧
        ∀ j : G → ℂ, InL1 j → (∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) →
          j ∈ quot L₀) :
    ∀ (H : Type) [Group H] [Infinite H], T2Space (Prim H) →
      ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite := by
  intro H _ _ hT2
  refine fc_of_hausdorff_of_second H (fun hFC => ?_) hT2
  obtain ⟨L₀, t, hL₀, ht, hta, hJ⟩ := hE H hFC
  exact second_of_ideal (hX H) hL₀ ht hta hJ

/-! ## Part E, reduction (E4), fully proved: the ideal `L₀` from an abstract push-forward -/

theorem adj_sub (a b : G → ℂ) : adj (a - b) = adj a - adj b := by
  funext x
  simp only [adj, Pi.sub_apply, map_sub]

theorem tsum_delta_sub (k : G) : ∑' x, (delta 1 - delta k : G → ℂ) x = 0 := by
  have e : ∑' x, (delta 1 - delta k : G → ℂ) x = ∑' x, delta (1 : G) x - ∑' x, delta k x :=
    Summable.tsum_sub (Summable.of_norm (inL1_delta 1)) (Summable.of_norm (inL1_delta k))
  rw [e, tsum_delta, tsum_delta, sub_self]

theorem tsum_t (μ : ℂ) {h : G → ℂ} (hh : InL1 h) (hs : ∑' x, h x = 0) :
    ∑' x, (μ • delta 1 - conv (adj h) h : G → ℂ) x = μ := by
  have e1 : ∑' x, (μ • delta 1 - conv (adj h) h : G → ℂ) x
      = ∑' x, (μ • delta (1 : G)) x - ∑' x, conv (adj h) h x :=
    Summable.tsum_sub (Summable.of_norm (inL1_smul μ (inL1_delta 1)))
      (Summable.of_norm (inL1_conv (inL1_adj hh) hh))
  have e2 : ∑' x, (μ • delta (1 : G)) x = μ := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [tsum_mul_left, tsum_delta, mul_one]
  rw [e1, e2, tsum_conv (inL1_adj hh) hh, hs, mul_zero, sub_zero]

/-- E4: the input `hE` of `fc_of_hausdorff_of_X_of_ideal` for one group `G`, from an abstract
push-forward `π : ℓ¹(G) → ℓ¹(Γ)` along a homomorphism `p : G →* Γ` (multiplicative and linear on
`ℓ¹` functions, `δ_x ↦ δ_{p x}`, killing every `j` whose `fcCentre`-coset sums all vanish) and an
element `k` with `p k ≠ 1`. -/
theorem exists_ideal_of_push {Γ : Type} [Group Γ] (π : (G → ℂ) → (Γ → ℂ)) (p : G →* Γ)
    (hπ1 : ∀ f : G → ℂ, InL1 f → InL1 (π f))
    (hπsub : ∀ f g : G → ℂ, InL1 f → InL1 g → π (f - g) = π f - π g)
    (hπsmul : ∀ (c : ℂ) (f : G → ℂ), InL1 f → π (c • f) = c • π f)
    (hπconv : ∀ f g : G → ℂ, InL1 f → InL1 g → π (conv f g) = conv (π f) (π g))
    (hπδ : ∀ x : G, π (delta x) = delta (p x))
    (hπJ : ∀ j : G → ℂ, InL1 j → (∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) → π j = 0)
    {k : G} (hk : p k ≠ 1) :
    ∃ (L₀ : Set (G → ℂ)) (t : G → ℂ), ProperLeft L₀ ∧ t ∈ L₀ ∧ t ∉ aug G ∧
      ∀ j : G → ℂ, InL1 j → (∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) →
        j ∈ quot L₀ := by
  have hh : InL1 (delta 1 - delta k : G → ℂ) := inL1_sub (inL1_delta 1) (inL1_delta k)
  have hhb : InL1 (delta 1 - delta (p k) : Γ → ℂ) := inL1_sub (inL1_delta 1) (inL1_delta _)
  have hb0 : (delta 1 - delta (p k) : Γ → ℂ) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    rw [Pi.sub_apply, delta_self, delta_of_ne (Ne.symm hk)] at h1
    simp at h1
  have hμ := opN_pos hhb hb0
  have hni := not_leftInv hhb hb0
  have htb : InL1 ((opN (delta 1 - delta (p k) : Γ → ℂ) : ℂ) • delta 1
      - conv (adj (delta 1 - delta (p k) : Γ → ℂ)) (delta 1 - delta (p k))) :=
    inL1_sub (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hhb) hhb)
  have hM := properLeft_principal htb hni
  have hπ1' : π (delta 1) = delta 1 := by rw [hπδ, map_one]
  have hπh : π (delta 1 - delta k) = delta 1 - delta (p k) := by
    rw [hπsub _ _ (inL1_delta 1) (inL1_delta k), hπδ, hπδ, map_one]
  have hπadj : π (adj (delta 1 - delta k)) = adj (delta 1 - delta (p k) : Γ → ℂ) := by
    rw [adj_sub, adj_sub, adj_delta, adj_delta, adj_delta, adj_delta,
      hπsub _ _ (inL1_delta _) (inL1_delta _), hπδ, hπδ, inv_one, inv_one, map_one, map_inv]
  have hπt : π ((opN (delta 1 - delta (p k) : Γ → ℂ) : ℂ) • delta 1
      - conv (adj (delta 1 - delta k)) (delta 1 - delta k))
      = (opN (delta 1 - delta (p k) : Γ → ℂ) : ℂ) • delta 1
      - conv (adj (delta 1 - delta (p k) : Γ → ℂ)) (delta 1 - delta (p k)) := by
    rw [hπsub _ _ (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hh) hh),
      hπsmul _ _ (inL1_delta 1), hπ1', hπconv _ _ (inL1_adj hh) hh, hπadj, hπh]
  refine ⟨{f | InL1 f ∧ π f ∈ principal ((opN (delta 1 - delta (p k) : Γ → ℂ) : ℂ) • delta 1
      - conv (adj (delta 1 - delta (p k) : Γ → ℂ)) (delta 1 - delta (p k)))},
    (opN (delta 1 - delta (p k) : Γ → ℂ) : ℂ) • delta 1
      - conv (adj (delta 1 - delta k)) (delta 1 - delta k), ?_, ?_, ?_, ?_⟩
  · exact
      { inside := fun f hf => hf.1
        zero := ⟨inL1_zero, by
          have h0 : π (0 : G → ℂ) = 0 := by
            have h00 := hπsub 0 0 inL1_zero inL1_zero
            rw [sub_self, sub_self] at h00
            exact h00
          rw [h0]
          exact hM.zero⟩
        sub := fun f hf g hg => ⟨inL1_sub hf.1 hg.1, by
          rw [hπsub f g hf.1 hg.1]
          exact hM.sub _ hf.2 _ hg.2⟩
        smul := fun c f hf => ⟨inL1_smul c hf.1, by
          rw [hπsmul c f hf.1]
          exact hM.smul c _ hf.2⟩
        absorb := fun a ha f hf => ⟨inL1_conv ha hf.1, by
          rw [hπconv a f ha hf.1]
          exact hM.absorb _ (hπ1 a ha) _ hf.2⟩
        proper := ⟨delta 1, inL1_delta 1, fun h => delta_one_notMem hM (by
          have h' := h.2
          rw [hπ1'] at h'
          exact h')⟩ }
  · refine ⟨inL1_sub (inL1_smul _ (inL1_delta 1)) (inL1_conv (inL1_adj hh) hh), ?_⟩
    rw [hπt]
    exact ⟨delta 1, inL1_delta 1, (conv_delta_one_left _).symm⟩
  · intro hta
    have h1 := hta.2
    rw [tsum_t _ hh (tsum_delta_sub k)] at h1
    exact hμ.ne' (Complex.ofReal_eq_zero.1 h1)
  · intro j hj hsum
    refine ⟨hj, fun g hg => ⟨inL1_conv hj hg, ?_⟩⟩
    rw [hπconv j g hj hg, hπJ j hj hsum, conv_zero_left]
    exact hM.zero

/-! ## Part E1 (start): the concrete push-forward to `G ⧸ fcCentre G` -/

/-- push-forward of a function to `G ⧸ fcCentre G` (sum over the coset of a representative) -/
noncomputable def push (f : G → ℂ) (q : G ⧸ fcCentre G) : ℂ :=
  ∑' n : fcCentre G, f (Quotient.out q * (n : G))

/-- `hπJ` for `push`: functions all of whose coset sums vanish are killed. -/
theorem push_eq_zero {j : G → ℂ} (h : ∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) :
    push j = 0 := by
  funext q
  exact h (Quotient.out q)

/-- coset sums only depend on the coset -/
theorem coset_sum_congr (g : G → ℂ) {a b : G} (h : a⁻¹ * b ∈ fcCentre G) :
    ∑' n : fcCentre G, g (b * (n : G)) = ∑' n : fcCentre G, g (a * (n : G)) := by
  have e : ∑' n : fcCentre G, g (a * (((⟨a⁻¹ * b, h⟩ : fcCentre G) * n : fcCentre G) : G))
      = ∑' n : fcCentre G, g (a * (n : G)) :=
    (Equiv.mulLeft (⟨a⁻¹ * b, h⟩ : fcCentre G)).tsum_eq (fun n : fcCentre G => g (a * (n : G)))
  rw [← e]
  refine tsum_congr (fun n => ?_)
  congr 1
  simp [mul_assoc]

/-- `hπsmul` for `push` -/
theorem push_smul (c : ℂ) (f : G → ℂ) : push (c • f) = c • push f := by
  funext q
  simp only [push, Pi.smul_apply, smul_eq_mul]
  rw [tsum_mul_left]

/-- `hπδ` for `push` -/
theorem push_delta (x : G) : push (delta x) = delta (QuotientGroup.mk x : G ⧸ fcCentre G) := by
  funext q
  by_cases hq : q = QuotientGroup.mk x
  · have hmem : (Quotient.out q)⁻¹ * x ∈ fcCentre G :=
      QuotientGroup.eq.1 ((QuotientGroup.out_eq' q).trans hq)
    have hr : delta (QuotientGroup.mk x : G ⧸ fcCentre G) q = 1 := by
      rw [hq]
      exact delta_self _
    rw [hr]
    unfold push
    rw [tsum_eq_single (⟨(Quotient.out q)⁻¹ * x, hmem⟩ : fcCentre G)]
    · have h1 : Quotient.out q * ((Quotient.out q)⁻¹ * x) = x := mul_inv_cancel_left _ _
      show delta x (Quotient.out q * ((Quotient.out q)⁻¹ * x)) = 1
      rw [h1]
      exact delta_self x
    · intro n hn
      refine delta_of_ne (fun h => hn (Subtype.ext ?_))
      show (n : G) = (Quotient.out q)⁻¹ * x
      rw [← h, inv_mul_cancel_left]
  · rw [delta_of_ne hq]
    unfold push
    refine (tsum_congr (fun n : fcCentre G => delta_of_ne (fun h => hq ?_))).trans tsum_zero
    refine (QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.2 ?_)
    rw [← h, inv_mul_cancel_left]
    exact n.2

/-- `(q, n) ↦ q.out * n` is a bijection `(G ⧸ N) × N ≃ G` (`N = fcCentre G`) -/
noncomputable def cosetEquiv (G : Type) [Group G] : (G ⧸ fcCentre G) × fcCentre G ≃ G where
  toFun a := Quotient.out a.1 * (a.2 : G)
  invFun x := ((QuotientGroup.mk x : G ⧸ fcCentre G),
    ⟨(Quotient.out (QuotientGroup.mk x : G ⧸ fcCentre G))⁻¹ * x,
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩)
  left_inv := by
    rintro ⟨q, n⟩
    have h1 : (QuotientGroup.mk (Quotient.out q * (n : G)) : G ⧸ fcCentre G) = q :=
      (QuotientGroup.eq.2 (by
        rw [mul_inv_rev, inv_mul_cancel_right]
        exact inv_mem n.2)).trans (QuotientGroup.out_eq' q)
    refine Prod.ext h1 (Subtype.ext ?_)
    show (Quotient.out (QuotientGroup.mk (Quotient.out q * (n : G)) : G ⧸ fcCentre G))⁻¹
      * (Quotient.out q * (n : G)) = (n : G)
    rw [h1, inv_mul_cancel_left]
  right_inv := fun x => mul_inv_cancel_left _ _

/-- decomposition of a sum over `G` into coset sums -/
theorem tsum_coset {F : G → ℂ} (hF : Summable F) :
    ∑' x, F x = ∑' q : G ⧸ fcCentre G, ∑' n : fcCentre G, F (Quotient.out q * (n : G)) := by
  have h1 : Summable (fun a : (G ⧸ fcCentre G) × fcCentre G =>
      F (Quotient.out a.1 * (a.2 : G))) := (cosetEquiv G).summable_iff.2 hF
  rw [← (cosetEquiv G).tsum_eq F]
  exact h1.tsum_prod

theorem summable_coset_norm {f : G → ℂ} (hf : InL1 f) :
    Summable (fun a : (G ⧸ fcCentre G) × fcCentre G =>
      ‖f (Quotient.out a.1 * (a.2 : G))‖) :=
  (cosetEquiv G).summable_iff.2 hf

theorem summable_coset {f : G → ℂ} (hf : InL1 f) (q : G ⧸ fcCentre G) :
    Summable (fun n : fcCentre G => f (Quotient.out q * (n : G))) :=
  Summable.of_norm ((summable_coset_norm hf).prod_factor q)

/-- `hπ1` for `push` -/
theorem inL1_push {f : G → ℂ} (hf : InL1 f) : InL1 (push f) := by
  have h1 := summable_coset_norm hf
  have h2 : Summable (fun q : G ⧸ fcCentre G =>
      ∑' n : fcCentre G, ‖f (Quotient.out q * (n : G))‖) := h1.prod
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) h2
  exact norm_tsum_le_tsum_norm (h1.prod_factor q)

/-- `hπsub` for `push` -/
theorem push_sub {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) : push (f - g) = push f - push g := by
  funext q
  show ∑' n : fcCentre G, (f (Quotient.out q * (n : G)) - g (Quotient.out q * (n : G)))
    = (∑' n : fcCentre G, f (Quotient.out q * (n : G)))
      - ∑' n : fcCentre G, g (Quotient.out q * (n : G))
  exact Summable.tsum_sub (summable_coset hf q) (summable_coset hg q)

/-! ## Part D : Lemma X (slice X; fully proved) -/

/-- finite sets carry almost all of the mass of a summable real family -/
theorem exists_finset_tail {u : G → ℝ} (hu : Summable u) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset G, ∑' y, u y - ε < ∑ y ∈ F, u y := by
  have h := hu.hasSum
  exact (Filter.Tendsto.eventually h (lt_mem_nhds (sub_lt_self _ hε))).exists

open Pointwise in
/-- (N) Neumann avoidance: the elements of a finite set outside the FC-centre can be conjugated
simultaneously off any finite set. -/
theorem exists_conj_avoid (K B : Finset G) :
    ∃ x : G, ∀ w ∈ K, w ∉ fcCentre G → x * w * x⁻¹ ∉ B := by
  classical
  by_contra hcon
  push_neg at hcon
  have hr : ∀ p : G × G, ∃ c : G, (∃ x : G, x * p.1 * x⁻¹ = p.2) → c * p.1 * c⁻¹ = p.2 := by
    intro p
    by_cases hp : ∃ x : G, x * p.1 * x⁻¹ = p.2
    · obtain ⟨x, hx⟩ := hp
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h' => absurd h' hp⟩
  choose r hr using hr
  have hcov : ⋃ i ∈ (K.filter (fun w => w ∉ fcCentre G)) ×ˢ B,
      r i • ((Subgroup.centralizer {i.1} : Subgroup G) : Set G) = Set.univ := by
    refine Set.eq_univ_of_forall (fun x => ?_)
    obtain ⟨w, hw, hwN, hb⟩ := hcon x
    have key2 : ∀ c : G, c * w * c⁻¹ = x * w * x⁻¹ →
        x ∈ c • ((Subgroup.centralizer {w} : Subgroup G) : Set G) := by
      intro c hc
      refine Set.mem_smul_set.2 ⟨c⁻¹ * x, ?_, ?_⟩
      · show c⁻¹ * x ∈ Subgroup.centralizer {w}
        rw [Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        rw [hh]
        have hw' : w = c⁻¹ * (x * w * x⁻¹) * c := by
          rw [← hc]
          group
        calc w * (c⁻¹ * x) = c⁻¹ * (x * w * x⁻¹) * c * (c⁻¹ * x) := by rw [← hw']
          _ = c⁻¹ * x * w := by group
      · show c * (c⁻¹ * x) = x
        rw [mul_inv_cancel_left]
    exact Set.mem_iUnion₂.2 ⟨(w, x * w * x⁻¹),
      Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hw, hwN⟩, hb⟩,
      key2 _ (hr (w, x * w * x⁻¹) ⟨x, rfl⟩)⟩
  obtain ⟨k, hk, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover
    (H := fun i : G × G => Subgroup.centralizer {i.1}) (g := r) hcov
  have hk1 := Finset.mem_filter.1 (Finset.mem_product.1 hk).1
  refine hk1.2 ?_
  rw [mem_fcCentre]
  have hfin' : (Subgroup.centralizer ({k.1} : Set G)).FiniteIndex := hfin
  have hsub : (Set.range fun y : G => y * k.1 * y⁻¹) ⊆
      Set.range (fun q : G ⧸ Subgroup.centralizer ({k.1} : Set G) => q.out * k.1 * q.out⁻¹) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨o, ho⟩ : ∃ o : G,
        o = (QuotientGroup.mk y : G ⧸ Subgroup.centralizer ({k.1} : Set G)).out := ⟨_, rfl⟩
    have hm : o⁻¹ * y ∈ Subgroup.centralizer ({k.1} : Set G) := by
      rw [ho]
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have hc := (Subgroup.mem_centralizer_iff.1 hm) k.1 (Set.mem_singleton _)
    refine ⟨(QuotientGroup.mk y : G ⧸ Subgroup.centralizer ({k.1} : Set G)), ?_⟩
    show (QuotientGroup.mk y : G ⧸ Subgroup.centralizer ({k.1} : Set G)).out * k.1 *
      ((QuotientGroup.mk y : G ⧸ Subgroup.centralizer ({k.1} : Set G)).out)⁻¹ = y * k.1 * y⁻¹
    rw [← ho]
    calc o * k.1 * o⁻¹ = o * (k.1 * (o⁻¹ * y)) * y⁻¹ := by group
      _ = o * (o⁻¹ * y * k.1) * y⁻¹ := by rw [hc]
      _ = y * k.1 * y⁻¹ := by group
  exact (Set.finite_range _).subset hsub

/-- a finite set has a finite conjugation-invariant hull inside the FC-centre -/
theorem exists_conjInvariant (K : Finset G) :
    ∃ T : Finset G, (∀ t ∈ T, t ∈ fcCentre G) ∧ (∀ t ∈ T, ∀ x : G, x * t * x⁻¹ ∈ T) ∧
      (∀ k ∈ K, k ∈ fcCentre G → k ∈ T) := by
  classical
  have hfin : (⋃ k ∈ {k : G | k ∈ K ∧ k ∈ fcCentre G},
      Set.range (fun y : G => y * k * y⁻¹)).Finite := by
    refine Set.Finite.biUnion (K.finite_toSet.subset (fun k hk => Finset.mem_coe.2 hk.1))
      (fun k hk => mem_fcCentre.1 hk.2)
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro t ht
    rw [Set.Finite.mem_toFinset] at ht
    obtain ⟨k, hk, y, rfl⟩ := Set.mem_iUnion₂.1 ht
    exact (fcCentre_normal (G := G)).conj_mem k hk.2 y
  · intro t ht x
    rw [Set.Finite.mem_toFinset] at ht ⊢
    obtain ⟨k, hk, y, rfl⟩ := Set.mem_iUnion₂.1 ht
    refine Set.mem_iUnion₂.2 ⟨k, hk, x * y, ?_⟩
    show x * y * k * (x * y)⁻¹ = x * (y * k * y⁻¹) * x⁻¹
    group
  · intro k hk hkN
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_iUnion₂.2 ⟨k, ⟨hk, hkN⟩, 1, by simp⟩

/-- **Lemma X**: if `f` annihilates all conjugates of `g`, then `(Σ f) · (Σ_{FC-centre} g) = 0`. -/
theorem lemmaX {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g)
    (h : ∀ x : G, conv f (fun y => g (x⁻¹ * y * x)) = 0) :
    (∑' y, f y) * (∑' y : fcCentre G, g y) = 0 := by
  classical
  have hf' : Summable (fun y => ‖f y‖) := hf
  have hg' : Summable (fun y => ‖g y‖) := hg
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑' y, ‖f y‖ := ⟨_, rfl⟩
  obtain ⟨Bg, hBg⟩ : ∃ Bg : ℝ, Bg = ∑' y, ‖g y‖ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  have hB0 : 0 ≤ Bg := by
    rw [hBg]
    exact tsum_nonneg (fun _ => norm_nonneg _)
  have hfA : HasSum (fun y => ‖f y‖) A := by
    rw [hA]
    exact hf'.hasSum
  have hgB : HasSum (fun y => ‖g y‖) Bg := by
    rw [hBg]
    exact hg'.hasSum
  have hsumle : ∀ D : Finset G, ∑ v ∈ D, ‖g v‖ ≤ Bg := by
    intro D
    rw [hBg]
    exact hg'.sum_le_tsum D (fun _ _ => norm_nonneg _)
  have key : ∀ ε : ℝ, 0 < ε →
      ‖(∑' y, f y) * (∑' y : fcCentre G, g y)‖ ≤ ε * (2 * A + 2 * Bg + 1) := by
    intro ε hε
    obtain ⟨F, hF⟩ : ∃ F : Finset G, A - ε < ∑ y ∈ F, ‖f y‖ := by
      rw [hA]
      exact exists_finset_tail hf' hε
    obtain ⟨K, hK⟩ : ∃ K : Finset G, Bg - ε < ∑ y ∈ K, ‖g y‖ := by
      rw [hBg]
      exact exists_finset_tail hg' hε
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_conjInvariant K
    obtain ⟨E, hE⟩ : ∃ E : Finset G, E = Finset.image (fun p : G × G => p.1 * p.2) (F ×ˢ T) :=
      ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := exists_conj_avoid K (Finset.image (fun p : G × G => p.1⁻¹ * p.2) (F ×ˢ E))
    have htail : ∀ D : Finset G, Disjoint D K → ∑ v ∈ D, ‖g v‖ ≤ ε := by
      intro D hD
      have h1 := hsumle (D ∪ K)
      rw [Finset.sum_union hD] at h1
      linarith
    obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ t ∈ T, g t := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : G → ℂ, ∀ y, c y = ∑ z ∈ E, g (x⁻¹ * (y⁻¹ * z) * x) :=
      ⟨_, fun _ => rfl⟩
    have hgx : InL1 (fun y => g (x⁻¹ * y * x)) := by
      show Summable (fun y => ‖g (x⁻¹ * y * x)‖)
      have e := (Equiv.summable_iff (f := fun y => ‖g y‖)
        ((Equiv.mulLeft x⁻¹).trans (Equiv.mulRight x))).2 hg'
      exact e
    have hinj : ∀ y a b : G, x⁻¹ * (y⁻¹ * a) * x = x⁻¹ * (y⁻¹ * b) * x → a = b := by
      intro y a b hab
      exact mul_left_cancel (mul_left_cancel (mul_right_cancel hab))
    have hcim : ∀ y, c y = ∑ v ∈ E.image (fun z => x⁻¹ * (y⁻¹ * z) * x), g v := by
      intro y
      rw [hc, Finset.sum_image (fun a _ b _ hab => hinj y a b hab)]
    have hcnorm : ∀ y, ‖c y‖ ≤ Bg := by
      intro y
      rw [hcim]
      exact (norm_sum_le _ _).trans (hsumle _)
    have hSnorm : ‖S‖ ≤ Bg := by
      rw [hS]
      exact (norm_sum_le _ _).trans (hsumle _)
    have hclose : ∀ y ∈ F, ‖S - c y‖ ≤ ε := by
      intro y hy
      have hsub : T ⊆ E.image (fun z => x⁻¹ * (y⁻¹ * z) * x) := by
        intro t ht
        refine Finset.mem_image.2 ⟨y * (x * t * x⁻¹), ?_, ?_⟩
        · rw [hE]
          exact Finset.mem_image.2 ⟨(y, x * t * x⁻¹), Finset.mem_product.2 ⟨hy, hT2 t ht x⟩, rfl⟩
        · show x⁻¹ * (y⁻¹ * (y * (x * t * x⁻¹))) * x = t
          group
      have hdisj : Disjoint (E.image (fun z => x⁻¹ * (y⁻¹ * z) * x) \ T) K := by
        refine Finset.disjoint_left.2 (fun v hv hvK => ?_)
        obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
        obtain ⟨z, hz, hzv⟩ := Finset.mem_image.1 hv1
        by_cases hvN : v ∈ fcCentre G
        · exact hv2 (hT3 v hvK hvN)
        · refine hx v hvK hvN ?_
          have e : x * v * x⁻¹ = y⁻¹ * z := by
            rw [← hzv]
            show x * (x⁻¹ * (y⁻¹ * z) * x) * x⁻¹ = y⁻¹ * z
            group
          rw [e]
          exact Finset.mem_image.2 ⟨(y, z), Finset.mem_product.2 ⟨hy, hz⟩, rfl⟩
      have e : c y - S = ∑ v ∈ E.image (fun z => x⁻¹ * (y⁻¹ * z) * x) \ T, g v := by
        rw [hcim, hS, ← Finset.sum_sdiff hsub]
        ring
      rw [norm_sub_rev, e]
      exact (norm_sum_le _ _).trans (htail _ hdisj)
    have h0 : ∑' y, f y * c y = 0 := by
      have e1 : ∀ y, f y * c y = ∑ z ∈ E, f y * g (x⁻¹ * (y⁻¹ * z) * x) := by
        intro y
        rw [hc, Finset.mul_sum]
      have e2 : ∑' y, ∑ z ∈ E, f y * g (x⁻¹ * (y⁻¹ * z) * x)
          = ∑ z ∈ E, ∑' y, f y * g (x⁻¹ * (y⁻¹ * z) * x) :=
        Summable.tsum_finsetSum (fun z _ => summable_fiber hf hgx z)
      rw [tsum_congr e1, e2]
      refine Finset.sum_eq_zero (fun z _ => ?_)
      exact congrFun (h x) z
    have hsumc : Summable (fun y => f y * c y) := by
      refine Summable.of_norm_bounded (hf'.mul_right Bg) (fun y => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcnorm y) (norm_nonneg _)
    have hfs : Summable f := Summable.of_norm hf'
    have e3 : (∑' y, f y) * S = ∑' y, f y * (S - c y) := by
      have e : ∑' y, f y * (S - c y) = ∑' y, (f y * S - f y * c y) :=
        tsum_congr (fun y => mul_sub _ _ _)
      rw [e, (hfs.mul_right S).tsum_sub hsumc, h0, sub_zero, tsum_mul_right]
    have hFsum : HasSum (fun y => if y ∈ F then ‖f y‖ else 0) (∑ b ∈ F, ‖f b‖) := by
      have h1 : HasSum (fun y => if y ∈ F then ‖f y‖ else 0)
          (∑ b ∈ F, (if b ∈ F then ‖f b‖ else 0)) :=
        hasSum_sum_of_ne_finset_zero (fun b hb => if_neg hb)
      have h2 : ∑ b ∈ F, (if b ∈ F then ‖f b‖ else 0) = ∑ b ∈ F, ‖f b‖ :=
        Finset.sum_congr rfl (fun b hb => if_pos hb)
      rw [h2] at h1
      exact h1
    have hu : HasSum (fun y => ε * ‖f y‖ + 2 * Bg * (‖f y‖ - (if y ∈ F then ‖f y‖ else 0)))
        (ε * A + 2 * Bg * (A - ∑ b ∈ F, ‖f b‖)) :=
      (hfA.mul_left ε).add ((hfA.sub hFsum).mul_left (2 * Bg))
    have hb1 : ‖(∑' y, f y) * S‖ ≤ ε * A + 2 * Bg * (A - ∑ b ∈ F, ‖f b‖) := by
      rw [e3]
      refine tsum_of_norm_bounded hu (fun y => ?_)
      show ‖f y * (S - c y)‖ ≤ ε * ‖f y‖ + 2 * Bg * (‖f y‖ - (if y ∈ F then ‖f y‖ else 0))
      rw [norm_mul]
      by_cases hy : y ∈ F
      · have e : (if y ∈ F then ‖f y‖ else 0) = ‖f y‖ := if_pos hy
        rw [e]
        have h2 := mul_le_mul_of_nonneg_left (hclose y hy) (norm_nonneg (f y))
        linarith
      · have e : (if y ∈ F then ‖f y‖ else 0) = 0 := if_neg hy
        rw [e]
        have h1 : ‖S - c y‖ ≤ 2 * Bg := by
          have h3 := norm_sub_le S (c y)
          have h4 := hcnorm y
          linarith
        have h2 : ‖f y‖ * ‖S - c y‖ ≤ ‖f y‖ * (2 * Bg) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        have h3 : 0 ≤ ε * ‖f y‖ := mul_nonneg hε.le (norm_nonneg _)
        linarith
    have hSN : ‖(∑' y : fcCentre G, g y) - S‖ ≤ ε := by
      have e1 : ∑' y : fcCentre G, g y = ∑' y, Set.indicator (fcCentre G : Set G) g y :=
        tsum_subtype (fcCentre G : Set G) g
      have e2 : S = ∑' y, (if y ∈ T then g y else 0) := by
        rw [hS, tsum_eq_sum (f := fun y => if y ∈ T then g y else 0) (s := T)
          (fun b hb => if_neg hb)]
        exact Finset.sum_congr rfl (fun b hb => (if_pos hb).symm)
      have s1 : Summable (fun y => Set.indicator (fcCentre G : Set G) g y) :=
        (Summable.of_norm hg').indicator _
      have s2 : Summable (fun y => if y ∈ T then g y else 0) :=
        summable_of_ne_finset_zero (s := T) (fun b hb => if_neg hb)
      have hKsum : HasSum (fun y => if y ∈ K then ‖g y‖ else 0) (∑ b ∈ K, ‖g b‖) := by
        have h1 : HasSum (fun y => if y ∈ K then ‖g y‖ else 0)
            (∑ b ∈ K, (if b ∈ K then ‖g b‖ else 0)) :=
          hasSum_sum_of_ne_finset_zero (fun b hb => if_neg hb)
        have h2 : ∑ b ∈ K, (if b ∈ K then ‖g b‖ else 0) = ∑ b ∈ K, ‖g b‖ :=
          Finset.sum_congr rfl (fun b hb => if_pos hb)
        rw [h2] at h1
        exact h1
      have hv := hgB.sub hKsum
      have e3' : (∑' y : fcCentre G, g y) - S
          = ∑' y, (Set.indicator (fcCentre G : Set G) g y - (if y ∈ T then g y else 0)) := by
        rw [e1, e2]
        exact (s1.tsum_sub s2).symm
      rw [e3']
      refine (tsum_of_norm_bounded hv (fun y => ?_)).trans (by linarith)
      show ‖Set.indicator (fcCentre G : Set G) g y - (if y ∈ T then g y else 0)‖
        ≤ ‖g y‖ - (if y ∈ K then ‖g y‖ else 0)
      have hnn : 0 ≤ ‖g y‖ - (if y ∈ K then ‖g y‖ else 0) := by
        split_ifs
        · simp
        · simp
      by_cases hyT : y ∈ T
      · have hyN : y ∈ (fcCentre G : Set G) := hT1 y hyT
        have e5 : Set.indicator (fcCentre G : Set G) g y = g y := Set.indicator_of_mem hyN g
        have e6 : (if y ∈ T then g y else 0) = g y := if_pos hyT
        rw [e5, e6, sub_self, norm_zero]
        exact hnn
      · have e6 : (if y ∈ T then g y else 0) = 0 := if_neg hyT
        by_cases hyN : y ∈ (fcCentre G : Set G)
        · have hyK : y ∉ K := fun hk => hyT (hT3 y hk hyN)
          have e5 : Set.indicator (fcCentre G : Set G) g y = g y := Set.indicator_of_mem hyN g
          have e7 : (if y ∈ K then ‖g y‖ else 0) = 0 := if_neg hyK
          rw [e5, e6, e7, sub_zero, sub_zero]
        · have e5 : Set.indicator (fcCentre G : Set G) g y = 0 := Set.indicator_of_notMem hyN g
          rw [e5, e6, sub_zero, norm_zero]
          exact hnn
    have hfnorm : ‖∑' y, f y‖ ≤ A := by
      rw [hA]
      exact norm_tsum_le_tsum_norm hf'
    have e4 : (∑' y, f y) * (∑' y : fcCentre G, g y)
        = (∑' y, f y) * S + (∑' y, f y) * ((∑' y : fcCentre G, g y) - S) := by ring
    rw [e4]
    have h5 : ‖(∑' y, f y) * ((∑' y : fcCentre G, g y) - S)‖ ≤ A * ε := by
      rw [norm_mul]
      exact mul_le_mul hfnorm hSN (norm_nonneg _) hA0
    have h6 := norm_add_le ((∑' y, f y) * S) ((∑' y, f y) * ((∑' y : fcCentre G, g y) - S))
    have h7 : 2 * Bg * (A - ∑ b ∈ F, ‖f b‖) ≤ 2 * Bg * ε :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [hε.le]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * A + 2 * Bg + 1 := ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    linarith
  rw [← hCdef] at key
  by_contra hne
  have hpos : 0 < ‖(∑' y, f y) * (∑' y : fcCentre G, g y)‖ := norm_pos_iff.2 hne
  have h1 := key (‖(∑' y, f y) * (∑' y : fcCentre G, g y)‖ / (2 * C))
    (div_pos hpos (by linarith))
  have h2 : ‖(∑' y, f y) * (∑' y : fcCentre G, g y)‖ / (2 * C) * C
      = ‖(∑' y, f y) * (∑' y : fcCentre G, g y)‖ / 2 := by
    have hC' : C ≠ 0 := hC.ne'
    field_simp
  rw [h2] at h1
  linarith

/-- Lemma X with explicit binders (the form requested for the glue). -/
theorem lemmaX' (G : Type) [Group G] (f g : G → ℂ) (hf : InL1 f) (hg : InL1 g)
    (h : ∀ x : G, conv f (fun y => g (x⁻¹ * y * x)) = 0) :
    (∑' y, f y) * (∑' y : fcCentre G, g y) = 0 :=
  lemmaX hf hg h

/-- Lemma X combined with `conv_conj_eq_zero` (the form needed in part E6): if `f * a * g = 0`
for all `a ∈ ℓ¹`, then `(Σ f) · (Σ_{y ∈ FC-centre} g (t * y)) = 0` for every `t`. -/
theorem lemmaX_of_conv_eq_zero {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g)
    (h : ∀ a : G → ℂ, InL1 a → conv (conv f a) g = 0) (t : G) :
    (∑' y, f y) * (∑' y : fcCentre G, g (t * y)) = 0 := by
  have hg' : Summable (fun y => ‖g y‖) := hg
  have hgt : InL1 (fun y => g (t * y)) := by
    show Summable (fun y => ‖g (t * y)‖)
    have e := (Equiv.summable_iff (f := fun y => ‖g y‖) (Equiv.mulLeft t)).2 hg'
    exact e
  refine lemmaX hf hgt (fun x => ?_)
  have e := conv_conj_eq_zero hf hg h t x
  have e2 : (fun y => g (t * (x⁻¹ * y * x))) = (fun y => g (t * x⁻¹ * y * x)) := by
    funext y
    congr 1
    group
  show conv f (fun y => g (t * (x⁻¹ * y * x))) = 0
  rw [e2]
  exact e

/-! ## Part E1 (end): `push` is multiplicative; assembly of Hausdorff ⇒ FC -/

/-- `hπconv` for `push` -/
theorem push_conv {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    push (conv f g) = conv (push f) (push g) := by
  funext q
  have hf' : Summable (fun y => ‖f y‖) := hf
  -- 1. exchange the coset sum with the convolution sum
  have hinj : Function.Injective
      (fun a : G × fcCentre G => ((a.1, Quotient.out q * (a.2 : G)) : G × G)) := by
    rintro ⟨y, n⟩ ⟨y', n'⟩ h
    have h1 : y = y' := congrArg Prod.fst h
    have h2 : Quotient.out q * (n : G) = Quotient.out q * (n' : G) := congrArg Prod.snd h
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel h2))
  have hS : Summable (Function.uncurry fun (y : G) (n : fcCentre G) =>
      f y * g (y⁻¹ * (Quotient.out q * (n : G)))) := by
    refine Summable.of_norm ?_
    have h := (summable_shear_norm hf hg).comp_injective hinj
    simpa only [Function.uncurry, norm_mul, Function.comp_def] using h
  have h1 : push (conv f g) q
      = ∑' y : G, ∑' n : fcCentre G, f y * g (y⁻¹ * (Quotient.out q * (n : G))) :=
    Summable.tsum_comm (f := fun (y : G) (n : fcCentre G) =>
      f y * g (y⁻¹ * (Quotient.out q * (n : G)))) hS
  -- 2. the inner sum is a coset sum of `g`
  have hmem : ∀ y : G, (Quotient.out ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q))⁻¹
      * (y⁻¹ * Quotient.out q) ∈ fcCentre G := by
    intro y
    refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq']
  have h2 : ∀ y : G, ∑' n : fcCentre G, f y * g (y⁻¹ * (Quotient.out q * (n : G)))
      = f y * push g ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q) := by
    intro y
    rw [tsum_mul_left]
    congr 1
    show ∑' n : fcCentre G, g (y⁻¹ * (Quotient.out q * (n : G)))
      = ∑' n : fcCentre G,
          g (Quotient.out ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q) * (n : G))
    rw [← coset_sum_congr g (hmem y)]
    exact tsum_congr (fun n => by simp only [mul_assoc])
  -- 3. decompose the sum over `y` into cosets
  have hF : Summable (fun y : G => f y * push g ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q)) := by
    refine Summable.of_norm_bounded (Summable.mul_right (∑' p, ‖push g p‖) hf') (fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm (inL1_push hg) _) (norm_nonneg _)
  have h3 : ∑' y : G, f y * push g ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q)
      = ∑' p : G ⧸ fcCentre G, push f p * push g (p⁻¹ * q) := by
    refine (tsum_coset hF).trans (tsum_congr (fun p => ?_))
    have hp : ∀ m : fcCentre G,
        (QuotientGroup.mk (Quotient.out p * (m : G)) : G ⧸ fcCentre G) = p := by
      intro m
      exact (QuotientGroup.eq.2 (by
        rw [mul_inv_rev, inv_mul_cancel_right]
        exact inv_mem m.2)).trans (QuotientGroup.out_eq' p)
    have e : ∀ m : fcCentre G, f (Quotient.out p * (m : G))
          * push g ((QuotientGroup.mk (Quotient.out p * (m : G)) : G ⧸ fcCentre G)⁻¹ * q)
        = f (Quotient.out p * (m : G)) * push g (p⁻¹ * q) := by
      intro m
      rw [hp m]
    show ∑' m : fcCentre G, f (Quotient.out p * (m : G))
          * push g ((QuotientGroup.mk (Quotient.out p * (m : G)) : G ⧸ fcCentre G)⁻¹ * q)
        = (∑' m : fcCentre G, f (Quotient.out p * (m : G))) * push g (p⁻¹ * q)
    exact (tsum_congr e).trans tsum_mul_right
  calc push (conv f g) q
      = ∑' y : G, ∑' n : fcCentre G, f y * g (y⁻¹ * (Quotient.out q * (n : G))) := h1
    _ = ∑' y : G, f y * push g ((QuotientGroup.mk y : G ⧸ fcCentre G)⁻¹ * q) := tsum_congr h2
    _ = ∑' p : G ⧸ fcCentre G, push f p * push g (p⁻¹ * q) := h3
    _ = conv (push f) (push g) q := rfl

/-- Part E1–E4 assembled: for a non-FC group, a proper left ideal `L₀` not contained in the
augmentation ideal whose quotient ideal contains the kernel of the push-forward to
`G ⧸ fcCentre G`. -/
theorem exists_ideal (hFC : ¬ ∀ x : G, (Set.range fun y : G => y * x * y⁻¹).Finite) :
    ∃ (L₀ : Set (G → ℂ)) (t : G → ℂ), ProperLeft L₀ ∧ t ∈ L₀ ∧ t ∉ aug G ∧
      ∀ j : G → ℂ, InL1 j → (∀ t₀ : G, ∑' y : fcCentre G, j (t₀ * (y : G)) = 0) →
        j ∈ quot L₀ := by
  obtain ⟨k, hk⟩ := exists_notMem_fcCentre hFC
  exact exists_ideal_of_push push (QuotientGroup.mk' (fcCentre G)) (fun f hf => inL1_push hf)
    (fun f g hf hg => push_sub hf hg) (fun c f _ => push_smul c f)
    (fun f g hf hg => push_conv hf hg) (fun x => push_delta x) (fun j _ h => push_eq_zero h)
    (k := k) (fun h => hk ((QuotientGroup.eq_one_iff k).1 h))

/-! ## Part F : Hausdorff ⇒ FC, unconditionally -/

/-- **Hausdorff ⇒ FC** (the forward direction of `OMA.S_mo_104559_c2.main`), unconditional. -/
theorem fc_of_hausdorff : ∀ (H : Type) [Group H] [Infinite H], T2Space (Prim H) →
    ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite :=
  fc_of_hausdorff_of_X_of_ideal lemmaX' (fun _ _ hFC => exists_ideal hFC)

/-- `fc_of_hausdorff` is exactly the forward implication of `main`: together with the converse
(stated with `main`'s binders) it gives `main`'s type verbatim. -/
example
    (hback : ∀ (H : Type) [Group H] [Infinite H],
      (∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite) → T2Space (Prim H)) :
    type_of% @OMA.S_mo_104559_c2.main :=
  fun H _ _ => ⟨fc_of_hausdorff H, hback H⟩

/-- and conversely the forward implication of `main`'s iff is `fc_of_hausdorff`'s statement -/
example (hmain : type_of% @OMA.S_mo_104559_c2.main) :
    ∀ (H : Type) [Group H] [Infinite H], T2Space (Prim H) →
      ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite :=
  fun H _ _ => (hmain H).1

/-
STATUS (slice FWD3): the direction Hausdorff ⇒ FC is complete in this file:
  `MO104559.fc_of_hausdorff` is proved unconditionally (no hypotheses besides those of `main`).
The comment block before "Part C" (parts C–F "to do") is kept only because lines 1–786 are the
verbatim common prefix of all slice files; everything listed there is now done.
-/

end MO104559

namespace OMA.S_mo_104559_c2
namespace Arch

variable {G : Type} [Group G]

/-- FC property exactly as in `main`. -/
def FC (G : Type) [Group G] : Prop := ∀ x : G, (Set.range fun y : G => y * x * y⁻¹).Finite

/-- l^1 class function = element of the centre Z of l^1(G). -/
def Central (z : G → ℂ) : Prop := InL1 z ∧ ∀ x y : G, z (y * x * y⁻¹) = z x

/-- element of the centraliser z_C of l^1(C) in l^1(G): l^1 and constant on C-conjugacy classes. -/
def CentralOn (C : Subgroup G) (a : G → ℂ) : Prop :=
  InL1 a ∧ ∀ c ∈ C, ∀ x : G, a (c * x * c⁻¹) = a x

/-- C-class averaging  f ↦ f^{#_C}:  f^{#_C}(x) = mean of f over {c x c⁻¹ | c ∈ C}. -/
noncomputable def avg (C : Subgroup G) (f : G → ℂ) (x : G) : ℂ :=
  (Nat.card (Set.range fun c : C => (c : G) * x * (c : G)⁻¹) : ℂ)⁻¹ *
    ∑ᶠ y ∈ Set.range (fun c : C => (c : G) * x * (c : G)⁻¹), f y

/-! ### top level hypotheses -/

/-- (P) primitive ideals are prime (Fact 1 of the plan; also needed by slice Fwd). -/
def HPrime (G : Type) [Group G] : Prop :=
  ∀ P : Set (G → ℂ), Primitive P → ∀ f g : G → ℂ, InL1 f → InL1 g → f ∉ P → g ∉ P →
    ∃ a : G → ℂ, InL1 a ∧ conv (conv f a) g ∉ P

/-- (A) trivial algebra: central z1, z2 with z1*z2 = 0 kill every middle factor. -/
def HZero (G : Type) [Group G] : Prop :=
  ∀ z1 z2 a : G → ℂ, Central z1 → Central z2 → InL1 a → conv z1 z2 = 0 →
    conv (conv z1 a) z2 = 0

/-- (A) 0 lies in every primitive ideal. -/
def HZeroMem (G : Type) [Group G] : Prop :=
  ∀ P : Set (G → ℂ), Primitive P → (0 : G → ℂ) ∈ P

/-- (r) regularity of the centre, in the only form (<=) needs. -/
def HSep (G : Type) [Group G] : Prop :=
  FC G → ∀ P Q : Set (G → ℂ), Primitive P → Primitive Q →
    (∃ z, Central z ∧ z ∈ P ∧ z ∉ Q) →
    ∃ z1 z2 : G → ℂ, Central z1 ∧ Central z2 ∧ z1 ∉ P ∧ z2 ∉ Q ∧ conv z1 z2 = 0

/-- (c) a primitive ideal is determined by its intersection with the centre. -/
def HC (G : Type) [Group G] : Prop :=
  FC G → ∀ P Q : Set (G → ℂ), Primitive P → Primitive Q →
    (∀ z, Central z → (z ∈ P ↔ z ∈ Q)) → P = Q

/-! ### hypotheses from which (c) is assembled -/

/-- (c1) closed two-sided ideals are stable under C-averaging. -/
def HAvgMem (G : Type) [Group G] : Prop :=
  FC G → ∀ P : Set (G → ℂ), Primitive P → ∀ (C : Subgroup G) (f : G → ℂ), f ∈ P → avg C f ∈ P

/-- (c2) the C-average is l^1 and C-central. -/
def HAvgCentral (G : Type) [Group G] : Prop :=
  FC G → ∀ (C : Subgroup G) (f : G → ℂ), InL1 f → CentralOn C (avg C f)

/-- (c3) P is closed and  avg C_n f → f  along centralisers of finite sets (which are normal of
finite index after taking cores). -/
def HAvgLim (G : Type) [Group G] : Prop :=
  FC G → ∀ P : Set (G → ℂ), Primitive P → ∀ f : G → ℂ, InL1 f →
    (∀ C : Subgroup G, C.Normal → C.FiniteIndex → avg C f ∈ P) → f ∈ P

/-- (c4) THE LOCAL THEOREM (Claim D): on the centraliser of a normal subgroup of finite index a
primitive ideal is determined by its central part. -/
def HLocal (G : Type) [Group G] : Prop :=
  FC G → ∀ P Q : Set (G → ℂ), Primitive P → Primitive Q →
    (∀ z, Central z → (z ∈ P ↔ z ∈ Q)) →
    ∀ C : Subgroup G, C.Normal → C.FiniteIndex → ∀ a : G → ℂ, CentralOn C a → a ∈ P → a ∈ Q

theorem mem_inL1 {P : Set (G → ℂ)} (hP : Primitive P) {f : G → ℂ} (hf : f ∈ P) : InL1 f := by
  obtain ⟨L, _, _, rfl⟩ := hP
  exact hf.1

/-- assembly of (c). -/
theorem hC_of (h1 : HAvgMem G) (h2 : HAvgCentral G) (h3 : HAvgLim G) (h4 : HLocal G) : HC G := by
  intro hfc P Q hP hQ hz
  have key : ∀ P Q : Set (G → ℂ), Primitive P → Primitive Q →
      (∀ z, Central z → (z ∈ P ↔ z ∈ Q)) → P ⊆ Q := by
    intro P Q hP hQ hz f hf
    have hf1 : InL1 f := mem_inL1 hP hf
    refine h3 hfc Q hQ f hf1 (fun C hCn hCf => ?_)
    exact h4 hfc P Q hP hQ hz C hCn hCf (avg C f) (h2 hfc C f hf1) (h1 hfc P hP C f hf)
  exact Set.Subset.antisymm (key P Q hP hQ hz) (key Q P hQ hP (fun z hzc => (hz z hzc).symm))

/-- FINAL ASSEMBLY of (<=). -/
theorem hausdorff_of_fc (hP : HPrime G) (hZ : HZero G) (h0 : HZeroMem G) (hS : HSep G)
    (hC : HC G) (hfc : FC G) : T2Space (Prim G) := by
  have key : ∀ P Q : Prim G, (∃ z, Central z ∧ z ∈ P.val ∧ z ∉ Q.val) →
      ∃ U V : Set (Prim G), IsOpen U ∧ IsOpen V ∧ P ∈ U ∧ Q ∈ V ∧ Disjoint U V := by
    intro P Q hex
    obtain ⟨z1, z2, hz1, hz2, h1, h2, h12⟩ := hS hfc P.val Q.val P.2 Q.2 hex
    refine ⟨{R : Prim G | z1 ∉ R.val}, {R : Prim G | z2 ∉ R.val}, ?_, ?_, h1, h2, ?_⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨z1, hz1.1, rfl⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨z2, hz2.1, rfl⟩
    · rw [Set.disjoint_left]
      intro R hR1 hR2
      obtain ⟨a, ha, hne⟩ := hP R.val R.2 z1 z2 hz1.1 hz2.1 hR1 hR2
      rw [hZ z1 z2 a hz1 hz2 ha h12] at hne
      exact hne (h0 R.val R.2)
  refine ⟨fun P Q hne => ?_⟩
  have hne' : P.val ≠ Q.val := fun h => hne (Subtype.ext h)
  have hnot : ¬ (∀ z, Central z → (z ∈ P.val ↔ z ∈ Q.val)) :=
    fun h => hne' (hC hfc P.val Q.val P.2 Q.2 h)
  obtain ⟨z, hz⟩ := not_forall.mp hnot
  obtain ⟨hzc, hziff⟩ := Classical.not_imp.mp hz
  by_cases hzP : z ∈ P.val
  · have hzQ : z ∉ Q.val := fun h => hziff ⟨fun _ => h, fun _ => hzP⟩
    exact key P Q ⟨z, hzc, hzP, hzQ⟩
  · have hzQ : z ∈ Q.val := by
      by_contra hzQ
      exact hziff ⟨fun h => absurd h hzP, fun h => absurd h hzQ⟩
    obtain ⟨U, V, hU, hV, hQU, hPV, hd⟩ := key Q P ⟨z, hzc, hzQ, hzP⟩
    exact ⟨V, U, hV, hU, hPV, hQU, hd.symm⟩

end Arch
end OMA.S_mo_104559_c2

/-! # SLICE S1 : averaging (step A1 of SLICE ARCH) and the easy interface hypotheses -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- interface hypothesis `HZeroMem`: `0` lies in every primitive ideal. -/
theorem hZeroMem : HZeroMem G := by
  intro P hP
  obtain ⟨L, hL, _, rfl⟩ := hP
  exact ⟨inL1_zero, fun g _ => by rw [conv_zero_left]; exact hL.zero⟩

/-- interface hypothesis `HPrime`: primitive ideals are prime. -/
theorem hPrime : HPrime G := by
  intro P hP f g hf hg hfP hgP
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  exact prime_quot hL hmax hf hg hfP hgP

/-- class functions are central for convolution (no summability needed). -/
theorem conv_central_comm {z : G → ℂ} (hz : Central z) (a : G → ℂ) : conv z a = conv a z := by
  funext x
  have h := ((Equiv.inv G).trans (Equiv.mulLeft x)).tsum_eq (fun y => z y * a (y⁻¹ * x))
  unfold conv
  rw [← h]
  refine tsum_congr (fun w => ?_)
  have h1 : z (w⁻¹ * x) = z (x * w⁻¹) := by
    have h2 := hz.2 (x * w⁻¹) w⁻¹
    rw [← h2]
    congr 1
    group
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  rw [h1, mul_comm]
  congr 2
  group

/-- interface hypothesis `HZero`. -/
theorem hZero : HZero G := by
  intro z1 z2 a hz1 hz2 ha h
  rw [conv_central_comm hz1 a, conv_assoc ha hz1.1 hz2.1, h, conv_zero_right]

/-- the `C`-conjugacy class of `x` (the set over which `avg C f x` averages) -/
def ccl (C : Subgroup G) (x : G) : Set G := Set.range fun c : C => (c : G) * x * (c : G)⁻¹

theorem avg_def (C : Subgroup G) (f : G → ℂ) (x : G) :
    avg C f x = (Nat.card (ccl C x) : ℂ)⁻¹ * ∑ᶠ y ∈ ccl C x, f y := rfl

theorem self_mem_ccl (C : Subgroup G) (x : G) : x ∈ ccl C x := ⟨1, by simp⟩

theorem ccl_conj (C : Subgroup G) {c : G} (hc : c ∈ C) (x : G) :
    ccl C (c * x * c⁻¹) = ccl C x := by
  ext y
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d * ⟨c, hc⟩, by simp [mul_assoc]⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d * ⟨c, hc⟩⁻¹, by simp [mul_assoc]⟩

theorem ccl_eq_of_mem (C : Subgroup G) {x y : G} (h : y ∈ ccl C x) : ccl C y = ccl C x := by
  obtain ⟨c, rfl⟩ := h
  exact ccl_conj C c.2 x

theorem ccl_finite (hfc : FC G) (C : Subgroup G) (x : G) : (ccl C x).Finite :=
  (hfc x).subset (by rintro _ ⟨c, rfl⟩; exact ⟨(c : G), rfl⟩)

/-- A1(a), centrality: the `C`-average is constant on `C`-classes. -/
theorem avg_conj (C : Subgroup G) (f : G → ℂ) {c : G} (hc : c ∈ C) (x : G) :
    avg C f (c * x * c⁻¹) = avg C f x := by
  rw [avg_def, avg_def, ccl_conj C hc x]

theorem avg_eq_sum (hfc : FC G) (C : Subgroup G) (f : G → ℂ) (x : G) :
    avg C f x = (((ccl_finite hfc C x).toFinset.card : ℕ) : ℂ)⁻¹ *
      ∑ y ∈ (ccl_finite hfc C x).toFinset, f y := by
  rw [avg_def, finsum_mem_eq_finite_toFinset_sum _ (ccl_finite hfc C x),
    Nat.card_eq_card_finite_toFinset (ccl_finite hfc C x)]

/-- double counting: the class average of a nonnegative summable function has at most the same
mass on every finite set. -/
theorem sum_avg_le (hfc : FC G) (C : Subgroup G) {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : Summable g) (s : Finset G) :
    ∑ x ∈ s, (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
      ∑ y ∈ (ccl_finite hfc C x).toFinset, g y ≤ ∑' y, g y := by
  classical
  set cl : G → Finset G := fun x => (ccl_finite hfc C x).toFinset with hcl
  have hmem : ∀ x y, y ∈ cl x ↔ y ∈ ccl C x := fun x y => by simp [hcl]
  set T : Finset G := s.biUnion cl with hT
  have hsT : s ⊆ T := fun x hx =>
    Finset.mem_biUnion.mpr ⟨x, hx, (hmem x x).mpr (self_mem_ccl C x)⟩
  have hsat : ∀ x ∈ T, ∀ y ∈ cl x, y ∈ T := by
    intro x hx y hy
    obtain ⟨x0, hx0, hxx0⟩ := Finset.mem_biUnion.mp hx
    refine Finset.mem_biUnion.mpr ⟨x0, hx0, ?_⟩
    rw [hmem] at hxx0 hy ⊢
    rw [← ccl_eq_of_mem C hxx0]
    exact hy
  have hsymm : ∀ x y, y ∈ cl x → x ∈ cl y := by
    intro x y hy
    rw [hmem] at hy ⊢
    rw [ccl_eq_of_mem C hy]
    exact self_mem_ccl C x
  have hcleq : ∀ x y, y ∈ cl x → cl y = cl x := by
    intro x y hy
    ext w
    rw [hmem, hmem, ccl_eq_of_mem C ((hmem x y).mp hy)]
  calc ∑ x ∈ s, ((cl x).card : ℝ)⁻¹ * ∑ y ∈ cl x, g y
      ≤ ∑ x ∈ T, ((cl x).card : ℝ)⁻¹ * ∑ y ∈ cl x, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsT (fun x _ _ =>
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun y _ => hg0 y)))
    _ = ∑ x ∈ T, ∑ y ∈ cl x, ((cl x).card : ℝ)⁻¹ * g y := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ y ∈ T, ∑ x ∈ cl y, ((cl x).card : ℝ)⁻¹ * g y :=
        Finset.sum_comm' (fun x y => ⟨fun h => ⟨hsymm x y h.2, hsat x h.1 y h.2⟩,
          fun h => ⟨hsat y h.2 x h.1, hsymm y x h.1⟩⟩)
    _ = ∑ y ∈ T, g y := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have h1 : ∀ x ∈ cl y, ((cl x).card : ℝ)⁻¹ * g y = ((cl y).card : ℝ)⁻¹ * g y :=
          fun x hx => by rw [hcleq y x hx]
        have h2 : y ∈ cl y := (hmem y y).mpr (self_mem_ccl C y)
        have h3 : ((cl y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem h2)
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ h3, one_mul]
    _ ≤ ∑' y, g y := hg.sum_le_tsum T (fun y _ => hg0 y)

theorem norm_avg_le (hfc : FC G) (C : Subgroup G) (f : G → ℂ) (x : G) :
    ‖avg C f x‖ ≤ (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
      ∑ y ∈ (ccl_finite hfc C x).toFinset, ‖f y‖ := by
  rw [avg_eq_sum hfc, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- A1(a): the `C`-average of an `ℓ¹` function is `ℓ¹`. -/
theorem inL1_avg (hfc : FC G) (C : Subgroup G) {f : G → ℂ} (hf : InL1 f) : InL1 (avg C f) :=
  summable_of_sum_le (fun x => norm_nonneg _) (c := ∑' y, ‖f y‖) (fun s =>
    le_trans (Finset.sum_le_sum (fun x _ => norm_avg_le hfc C f x))
      (sum_avg_le hfc C (fun x => norm_nonneg (f x)) hf s))

/-- A1(a): averaging is a contraction of `ℓ¹`. -/
theorem tsum_norm_avg_le (hfc : FC G) (C : Subgroup G) {f : G → ℂ} (hf : InL1 f) :
    ∑' x, ‖avg C f x‖ ≤ ∑' y, ‖f y‖ :=
  (inL1_avg hfc C hf).tsum_le_of_sum_le (fun s =>
    le_trans (Finset.sum_le_sum (fun x _ => norm_avg_le hfc C f x))
      (sum_avg_le hfc C (fun x => norm_nonneg (f x)) hf s))

/-- interface hypothesis `HAvgCentral` (A1(a)). -/
theorem hAvgCentral : HAvgCentral G :=
  fun hfc C f hf => ⟨inL1_avg hfc C hf, fun c hc x => avg_conj C f hc x⟩

end MO104559

/-! ## SLICE S1, part B : Neumann series in raw `ℓ¹(G)`; maximal left ideals are closed -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- submultiplicativity of the `ℓ¹` norm -/
theorem tsum_norm_conv_le {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    ∑' x, ‖conv f g x‖ ≤ (∑' y, ‖f y‖) * ∑' x, ‖g x‖ := by
  rw [← tsum_tsum_shear_norm hf hg]
  exact Summable.tsum_le_tsum (fun x => norm_conv_le hf hg x) (inL1_conv hf hg)
    ((summable_shear_norm hf hg).prod_symm.prod)

/-- convolution powers `u^{*n}` -/
noncomputable def cpow (u : G → ℂ) : ℕ → (G → ℂ)
  | 0 => delta 1
  | n + 1 => conv (cpow u n) u

theorem inL1_cpow {u : G → ℂ} (hu : InL1 u) (n : ℕ) : InL1 (cpow u n) := by
  induction n with
  | zero => exact inL1_delta 1
  | succ n ih => exact inL1_conv ih hu

theorem tsum_norm_delta_one : ∑' x, ‖delta (1 : G) x‖ = 1 := by
  rw [tsum_eq_single 1 (fun y hy => by simp [delta_of_ne hy])]
  simp [delta_self]

theorem tsum_norm_cpow_le {u : G → ℂ} (hu : InL1 u) (n : ℕ) :
    ∑' x, ‖cpow u n x‖ ≤ (∑' x, ‖u x‖) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_of_eq tsum_norm_delta_one
  | succ n ih =>
    refine le_trans (tsum_norm_conv_le (inL1_cpow hu n) hu) ?_
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ih (tsum_nonneg (fun _ => norm_nonneg _))

/-- Neumann series: `δ₁ - u` is left invertible in `ℓ¹(G)` when `‖u‖₁ < 1`. -/
theorem exists_leftInv_one_sub {u : G → ℂ} (hu : InL1 u) (h : ∑' x, ‖u x‖ < 1) :
    ∃ b : G → ℂ, InL1 b ∧ conv b (delta 1 - u) = delta 1 := by
  have hr0 : 0 ≤ ∑' x, ‖u x‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hS : Summable (fun p : ℕ × G => ‖cpow u p.1 p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => inL1_cpow hu n, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _))
      (fun n => tsum_norm_cpow_le hu n) (summable_geometric_of_lt_one hr0 h)
  have hS' : Summable (fun p : ℕ × G => cpow u p.1 p.2) := Summable.of_norm hS
  obtain ⟨b, hbdef⟩ : ∃ b : G → ℂ, ∀ x, b x = ∑' n, cpow u n x := ⟨_, fun _ => rfl⟩
  have hbx : ∀ x, Summable (fun n => cpow u n x) := fun x => hS'.prod_symm.prod_factor x
  have hb1 : InL1 b := by
    have h2 : Summable (fun x : G => ∑' n : ℕ, ‖cpow u n x‖) := hS.prod_symm.prod
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h2
    rw [hbdef]
    exact norm_tsum_le_tsum_norm (hS.prod_symm.prod_factor x)
  refine ⟨b, hb1, ?_⟩
  have hbu : conv b u = b - delta 1 := by
    funext x
    have hF : Summable (fun p : G × ℕ => cpow u p.2 p.1 * u (p.1⁻¹ * x)) := by
      refine Summable.of_norm_bounded (g := fun p : G × ℕ => ‖cpow u p.2 p.1‖ * ∑' x, ‖u x‖)
        (hS.prod_symm.mul_right _) (fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm hu _) (norm_nonneg _)
    have h1 : conv b u x = ∑' y, ∑' n, cpow u n y * u (y⁻¹ * x) := by
      unfold conv
      refine tsum_congr (fun y => ?_)
      rw [hbdef, tsum_mul_right]
    have h2 : ∑' y, ∑' n, cpow u n y * u (y⁻¹ * x) = ∑' n, ∑' y, cpow u n y * u (y⁻¹ * x) :=
      (Summable.tsum_comm (f := fun y n => cpow u n y * u (y⁻¹ * x)) hF).symm
    have h3 : ∑' n, ∑' y, cpow u n y * u (y⁻¹ * x) = ∑' n, cpow u (n + 1) x := rfl
    have h4 := (hbx x).tsum_eq_zero_add
    rw [h1, h2, h3, Pi.sub_apply, hbdef, h4]
    simp [cpow]
  rw [conv_sub_right hb1 (inL1_delta 1) hu, conv_delta_one_right, hbu]
  abel

/-- an element of `ℓ¹` at distance `< 1` from `δ₁` is left invertible. -/
theorem exists_leftInv_of_close {l : G → ℂ} (hl : InL1 l) (h : ∑' x, ‖(delta 1 - l : G → ℂ) x‖ < 1) :
    ∃ b : G → ℂ, InL1 b ∧ conv b l = delta 1 := by
  obtain ⟨b, hb, hbl⟩ := exists_leftInv_one_sub (inL1_sub (inL1_delta 1) hl) h
  refine ⟨b, hb, ?_⟩
  rwa [sub_sub_cancel] at hbl

end MO104559

/-! ## SLICE S1, part C : `ℓ¹`-closure; maximal left ideals and primitive ideals are closed -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

theorem tsum_norm_sub_le {a b : G → ℂ} (ha : InL1 a) (hb : InL1 b) :
    ∑' x, ‖(a - b : G → ℂ) x‖ ≤ ∑' x, ‖a x‖ + ∑' x, ‖b x‖ := by
  rw [← Summable.tsum_add ha hb]
  exact Summable.tsum_le_tsum (fun x => norm_sub_le _ _) (inL1_sub ha hb) (Summable.add ha hb)

theorem tsum_norm_smul (c : ℂ) (a : G → ℂ) :
    ∑' x, ‖(c • a : G → ℂ) x‖ = ‖c‖ * ∑' x, ‖a x‖ := by
  rw [← tsum_mul_left]
  exact tsum_congr (fun x => by simp)

theorem scale_lt {M t ε : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (h : t < ε / (M + 1)) : M * t < ε := by
  have hc : 0 < M + 1 := by linarith
  rw [lt_div_iff₀ hc] at h
  nlinarith

/-- the `ℓ¹`-norm closure (inside `ℓ¹`) of a set of functions -/
def cl1 (L : Set (G → ℂ)) : Set (G → ℂ) :=
  {f | InL1 f ∧ ∀ ε : ℝ, 0 < ε → ∃ l ∈ L, ∑' x, ‖(f - l : G → ℂ) x‖ < ε}

/-- the closure of a proper left ideal is a proper left ideal (Neumann series). -/
theorem properLeft_cl1 {L : Set (G → ℂ)} (hL : ProperLeft L) : ProperLeft (cl1 L) where
  inside := fun f hf => hf.1
  zero := ⟨inL1_zero, fun ε hε => ⟨0, hL.zero, by simpa using hε⟩⟩
  sub := fun f hf g hg => ⟨inL1_sub hf.1 hg.1, fun ε hε => by
    obtain ⟨l1, hl1, h1⟩ := hf.2 (ε / 2) (by positivity)
    obtain ⟨l2, hl2, h2⟩ := hg.2 (ε / 2) (by positivity)
    refine ⟨l1 - l2, hL.sub l1 hl1 l2 hl2, ?_⟩
    have e : (f - g) - (l1 - l2) = (f - l1) - (g - l2) := by abel
    rw [e]
    have h3 := tsum_norm_sub_le (inL1_sub hf.1 (hL.inside l1 hl1))
      (inL1_sub hg.1 (hL.inside l2 hl2))
    linarith⟩
  smul := fun c f hf => ⟨inL1_smul c hf.1, fun ε hε => by
    obtain ⟨l, hl, h1⟩ := hf.2 (ε / (‖c‖ + 1)) (div_pos hε (by positivity))
    refine ⟨c • l, hL.smul c l hl, ?_⟩
    rw [← smul_sub, tsum_norm_smul]
    exact scale_lt (norm_nonneg c) (tsum_nonneg (fun _ => norm_nonneg _)) h1⟩
  absorb := fun a ha g hg => ⟨inL1_conv ha hg.1, fun ε hε => by
    have hM : 0 ≤ ∑' x, ‖a x‖ := tsum_nonneg (fun _ => norm_nonneg _)
    obtain ⟨l, hl, h1⟩ := hg.2 (ε / (∑' x, ‖a x‖ + 1)) (div_pos hε (by linarith))
    have hl1 := hL.inside l hl
    refine ⟨conv a l, hL.absorb a ha l hl, ?_⟩
    rw [← conv_sub_right ha hg.1 hl1]
    exact lt_of_le_of_lt (tsum_norm_conv_le ha (inL1_sub hg.1 hl1))
      (scale_lt hM (tsum_nonneg (fun _ => norm_nonneg _)) h1)⟩
  proper := ⟨delta 1, inL1_delta 1, fun h => by
    obtain ⟨l, hl, hlt⟩ := h.2 1 one_pos
    obtain ⟨b, hb, hbl⟩ := exists_leftInv_of_close (hL.inside l hl) hlt
    exact delta_one_notMem hL (hbl ▸ hL.absorb b hb l hl)⟩

theorem cl1_eq_of_maximal {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) : cl1 L = L :=
  hmax _ (properLeft_cl1 hL)
    (fun f hf => ⟨hL.inside f hf, fun ε hε => ⟨f, hf, by simpa using hε⟩⟩)

/-- maximal left ideals of `ℓ¹(G)` are closed in the `ℓ¹` norm. -/
theorem maximal_closed {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {f : G → ℂ} (hf : InL1 f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ l ∈ L, ∑' x, ‖(f - l : G → ℂ) x‖ < ε) : f ∈ L := by
  rw [← cl1_eq_of_maximal hL hmax]
  exact ⟨hf, h⟩

/-- primitive ideals of `ℓ¹(G)` are closed in the `ℓ¹` norm. -/
theorem primitive_closed {P : Set (G → ℂ)} (hP : Primitive P) {f : G → ℂ} (hf : InL1 f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ p ∈ P, ∑' x, ‖(f - p : G → ℂ) x‖ < ε) : f ∈ P := by
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  refine ⟨hf, fun g hg => maximal_closed hL hmax (inL1_conv hf hg) (fun ε hε => ?_)⟩
  have hM : 0 ≤ ∑' x, ‖g x‖ := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨p, hp, h1⟩ := h (ε / (∑' x, ‖g x‖ + 1)) (div_pos hε (by linarith))
  refine ⟨conv p g, hp.2 g hg, ?_⟩
  rw [← conv_sub_left hf hp.1 hg]
  have h0 : 0 ≤ ∑' x, ‖(f - p : G → ℂ) x‖ := tsum_nonneg (fun _ => norm_nonneg _)
  calc ∑' x, ‖conv (f - p) g x‖
      ≤ (∑' x, ‖(f - p : G → ℂ) x‖) * ∑' x, ‖g x‖ := tsum_norm_conv_le (inL1_sub hf hp.1) hg
    _ = (∑' x, ‖g x‖) * ∑' x, ‖(f - p : G → ℂ) x‖ := mul_comm _ _
    _ < ε := scale_lt hM h0 h1

end MO104559

/-! ## SLICE S1, part D : reductions of `HAvgMem`, `HAvgLim` to approximation statements,
and the estimate `‖f - f^{#_C}‖₁ ≤ 2 ‖f 1_{Tᶜ}‖₁` when `C` centralises the finite set `T` (A1(c)) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- `HAvgLim` follows (primitive ideals are closed) from: `f^{#_C} → f` along normal subgroups
of finite index. -/
theorem hAvgLim_of
    (h : FC G → ∀ f : G → ℂ, InL1 f → ∀ ε : ℝ, 0 < ε →
      ∃ C : Subgroup G, C.Normal ∧ C.FiniteIndex ∧ ∑' x, ‖(f - avg C f : G → ℂ) x‖ < ε) :
    HAvgLim G := by
  intro hfc P hP f hf hall
  refine primitive_closed hP hf (fun ε hε => ?_)
  obtain ⟨C, hCn, hCf, hlt⟩ := h hfc f hf ε hε
  exact ⟨avg C f, hall C hCn hCf, hlt⟩

/-- `HAvgMem` follows (primitive ideals are closed) from: `p^{#_C}` is an `ℓ¹`-limit of elements
of `P` for `p ∈ P`. -/
theorem hAvgMem_of
    (h : FC G → ∀ P : Set (G → ℂ), Primitive P → ∀ (C : Subgroup G) (p : G → ℂ), p ∈ P →
      ∀ ε : ℝ, 0 < ε → ∃ q ∈ P, ∑' x, ‖(avg C p - q : G → ℂ) x‖ < ε) :
    HAvgMem G := by
  intro hfc P hP C f hf
  exact primitive_closed hP (inL1_avg hfc C (mem_inL1 hP hf)) (h hfc P hP C f hf)

theorem ccl_of_centralized (C : Subgroup G) {x : G} (h : ∀ c ∈ C, c * x * c⁻¹ = x) :
    ccl C x = {x} := by
  ext y
  constructor
  · rintro ⟨c, rfl⟩
    exact h c c.2
  · intro hy
    rw [Set.mem_singleton_iff.mp hy]
    exact self_mem_ccl C x

/-- the average does nothing at points centralised by `C`. -/
theorem avg_of_centralized (C : Subgroup G) (f : G → ℂ) {x : G} (h : ∀ c ∈ C, c * x * c⁻¹ = x) :
    avg C f x = f x := by
  rw [avg_def, ccl_of_centralized C h]
  simp

/-- A1(c), analytic half: if `C` centralises the finite set `T`, then
`‖f - f^{#_C}‖₁ ≤ 2 ‖f 1_{Tᶜ}‖₁ = 2 (‖f‖₁ - Σ_{x ∈ T} |f x|)`. -/
theorem tsum_norm_sub_avg_le (hfc : FC G) (C : Subgroup G) (T : Finset G)
    (hT : ∀ c ∈ C, ∀ t ∈ T, c * t * c⁻¹ = t) {f : G → ℂ} (hf : InL1 f) :
    ∑' x, ‖(f - avg C f : G → ℂ) x‖ ≤ 2 * (∑' x, ‖f x‖ - ∑ x ∈ T, ‖f x‖) := by
  classical
  set g : G → ℝ := fun x => if x ∈ T then 0 else ‖f x‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [hg]
    split_ifs <;> simp
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 (fun x => by
    simp only [hg]
    split_ifs <;> simp) hf
  have hd : InL1 (f - avg C f) := inL1_sub hf (inL1_avg hfc C hf)
  have hpt : ∀ x, ‖(f - avg C f : G → ℂ) x‖ ≤ g x +
      (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ (ccl_finite hfc C x).toFinset, g y := by
    intro x
    have hA : 0 ≤ (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ (ccl_finite hfc C x).toFinset, g y :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun y _ => hg0 y))
    by_cases hx : x ∈ T
    · rw [Pi.sub_apply, avg_of_centralized C f (fun c hc => hT c hc x hx), sub_self, norm_zero]
      exact add_nonneg (hg0 x) hA
    · have h1 : ∀ y ∈ (ccl_finite hfc C x).toFinset, g y = ‖f y‖ := by
        intro y hy
        have hy' : y ∈ ccl C x := by simpa using hy
        obtain ⟨c, rfl⟩ := hy'
        have hnot : (c : G) * x * (c : G)⁻¹ ∉ T := by
          intro hmem
          apply hx
          have h2 := hT (c : G)⁻¹ (C.inv_mem c.2) _ hmem
          have h3 : (c : G)⁻¹ * ((c : G) * x * (c : G)⁻¹) * ((c : G)⁻¹)⁻¹ = x := by group
          rw [h3] at h2
          rw [h2]
          exact hmem
        simp [hg, hnot]
      rw [Finset.sum_congr rfl h1]
      have hgx : g x = ‖f x‖ := by simp [hg, hx]
      rw [hgx, Pi.sub_apply]
      exact le_trans (norm_sub_le _ _) (add_le_add le_rfl (norm_avg_le hfc C f x))
  have hbound : ∀ s : Finset G, ∑ x ∈ s, ‖(f - avg C f : G → ℂ) x‖ ≤ 2 * ∑' x, g x := by
    intro s
    calc ∑ x ∈ s, ‖(f - avg C f : G → ℂ) x‖
        ≤ ∑ x ∈ s, (g x + (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
            ∑ y ∈ (ccl_finite hfc C x).toFinset, g y) := Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ x ∈ s, g x + ∑ x ∈ s, (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
            ∑ y ∈ (ccl_finite hfc C x).toFinset, g y := Finset.sum_add_distrib
      _ ≤ ∑' x, g x + ∑' x, g x :=
          add_le_add (hgs.sum_le_tsum s (fun y _ => hg0 y)) (sum_avg_le hfc C hg0 hgs s)
      _ = 2 * ∑' x, g x := by ring
  have htail : ∑' x, g x = ∑' x, ‖f x‖ - ∑ x ∈ T, ‖f x‖ := by
    have h1 : ∑' x, (if x ∈ T then ‖f x‖ else 0) = ∑ x ∈ T, ‖f x‖ := by
      rw [tsum_eq_sum (s := T) (fun x hx => by simp [hx])]
      exact Finset.sum_congr rfl (fun x hx => by simp [hx])
    have hs1 : Summable (fun x => if x ∈ T then ‖f x‖ else 0) :=
      summable_of_ne_finset_zero (s := T) (fun x hx => by simp [hx])
    rw [← h1, ← Summable.tsum_sub hf hs1]
    refine tsum_congr (fun x => ?_)
    simp only [hg]
    split_ifs <;> simp
  rw [← htail]
  exact Summable.tsum_le_of_sum_le hd hbound

end MO104559

/-! ## SLICE S1, part E : `HAvgLim` (A1(c)) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- conjugation on a finite conjugation-invariant set, as a homomorphism into its permutations;
its kernel is a normal subgroup of finite index centralising the set. -/
def conjPerm (T : Finset G) (hT : ∀ t ∈ T, ∀ x : G, x * t * x⁻¹ ∈ T) :
    G →* Equiv.Perm {t // t ∈ T} where
  toFun g :=
    { toFun := fun t => ⟨g * t.1 * g⁻¹, hT t.1 t.2 g⟩
      invFun := fun t => ⟨g⁻¹ * t.1 * g, by
        have h := hT t.1 t.2 g⁻¹
        rwa [inv_inv] at h⟩
      left_inv := fun t => Subtype.ext (by simp [mul_assoc])
      right_inv := fun t => Subtype.ext (by simp [mul_assoc]) }
  map_one' := by
    ext t
    simp
  map_mul' := fun g h => by
    ext t
    simp [mul_assoc]

/-- A1(c): `f^{#_C} → f` in `ℓ¹` along normal subgroups of finite index (FC groups). -/
theorem exists_avg_close (hfc : FC G) {f : G → ℂ} (hf : InL1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Subgroup G, C.Normal ∧ C.FiniteIndex ∧ ∑' x, ‖(f - avg C f : G → ℂ) x‖ < ε := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_tail (u := fun y => ‖f y‖) hf (half_pos hε)
  obtain ⟨T, -, hTinv, hTF⟩ := exists_conjInvariant F
  have hFT : F ⊆ T := fun k hk => hTF k hk (mem_fcCentre.mpr (hfc k))
  refine ⟨(conjPerm T hTinv).ker, inferInstance, inferInstance, ?_⟩
  have hcen : ∀ c ∈ (conjPerm T hTinv).ker, ∀ t ∈ T, c * t * c⁻¹ = t := by
    intro c hc t ht
    have h1 : conjPerm T hTinv c = 1 := MonoidHom.mem_ker.mp hc
    have h2 := congrArg (fun σ : Equiv.Perm {t // t ∈ T} => ((σ ⟨t, ht⟩ : {t // t ∈ T}) : G)) h1
    simpa [conjPerm] using h2
  refine lt_of_le_of_lt (tsum_norm_sub_avg_le hfc _ T hcen hf) ?_
  have h3 : ∑ y ∈ F, ‖f y‖ ≤ ∑ y ∈ T, ‖f y‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hFT (fun _ _ _ => norm_nonneg _)
  linarith

/-- interface hypothesis `HAvgLim` (A1(c)). -/
theorem hAvgLim : HAvgLim G :=
  hAvgLim_of (fun hfc _ hf _ hε => exists_avg_close hfc hf hε)

end MO104559

/-! ## SLICE S1, part F : algebraic closure properties of primitive ideals (for `HAvgMem`, S4) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

theorem primitive_sub {P : Set (G → ℂ)} (hP : Primitive P) {f g : G → ℂ} (hf : f ∈ P)
    (hg : g ∈ P) : f - g ∈ P := by
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  refine ⟨inL1_sub hf.1 hg.1, fun a ha => ?_⟩
  rw [conv_sub_left hf.1 hg.1 ha]
  exact hL.sub _ (hf.2 a ha) _ (hg.2 a ha)

theorem primitive_smul {P : Set (G → ℂ)} (hP : Primitive P) (c : ℂ) {f : G → ℂ} (hf : f ∈ P) :
    c • f ∈ P := by
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  refine ⟨inL1_smul c hf.1, fun a ha => ?_⟩
  rw [conv_smul_left]
  exact hL.smul c _ (hf.2 a ha)

theorem primitive_add {P : Set (G → ℂ)} (hP : Primitive P) {f g : G → ℂ} (hf : f ∈ P)
    (hg : g ∈ P) : f + g ∈ P := by
  have h := primitive_sub hP hf (primitive_smul hP (-1) hg)
  have e : f - (-1 : ℂ) • g = f + g := by rw [neg_one_smul, sub_neg_eq_add]
  rwa [e] at h

/-- primitive ideals are stable under conjugation `f ↦ u_c f u_c⁻¹`. -/
theorem primitive_conj {P : Set (G → ℂ)} (hP : Primitive P) (c : G) {f : G → ℂ} (hf : f ∈ P) :
    (fun x => f (c⁻¹ * x * c)) ∈ P := by
  have e : (fun x => f (c⁻¹ * x * c)) = conv (conv (delta c) f) (delta c⁻¹) := by
    funext x
    rw [conv_delta_right, conv_delta_left]
    congr 1
    group
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  rw [e]
  exact quot_conv_right (quot_conv_left hL (inL1_delta c) hf) (inL1_delta c⁻¹)

theorem primitive_sum {P : Set (G → ℂ)} (hP : Primitive P) {ι : Type} (s : Finset ι)
    (F : ι → G → ℂ) (h : ∀ i ∈ s, F i ∈ P) : (∑ i ∈ s, F i) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hZeroMem P hP
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact primitive_add hP (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end MO104559

/-! ## SLICE S1, part G : A1(d), the trace property `(f * g)^# = (g * f)^#` -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- reindexed convolution: `(f * g)(y) = Σ_w g(w) f(y w⁻¹)`. -/
theorem conv_eq_tsum_right (f g : G → ℂ) (y : G) : conv f g y = ∑' w, g w * f (y * w⁻¹) := by
  have h := ((Equiv.inv G).trans (Equiv.mulLeft y)).tsum_eq (fun z => f z * g (z⁻¹ * y))
  unfold conv
  rw [← h]
  refine tsum_congr (fun w => ?_)
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  rw [mul_comm]
  congr 2
  group

/-- A1(d): the `G`-average is a trace: `(f * g)^{#_G} = (g * f)^{#_G}`. -/
theorem avg_conv_comm (hfc : FC G) {f g : G → ℂ} (hf : InL1 f) (hg : InL1 g) :
    avg ⊤ (conv f g) = avg ⊤ (conv g f) := by
  classical
  funext x
  rw [avg_eq_sum hfc, avg_eq_sum hfc]
  congr 1
  set cl : Finset G := (ccl_finite hfc ⊤ x).toFinset with hcl
  have hmem : ∀ y, y ∈ cl ↔ y ∈ ccl ⊤ x := fun y => by simp [hcl]
  have hinv : ∀ (w y : G), y ∈ cl → w * y * w⁻¹ ∈ cl := by
    intro w y hy
    rw [hmem] at hy ⊢
    obtain ⟨c, rfl⟩ := hy
    exact ⟨⟨w, Subgroup.mem_top w⟩ * c, by simp [mul_assoc]⟩
  have hs2 : ∀ y : G, Summable (fun z => f z * g (y * z⁻¹)) := by
    intro y
    refine Summable.of_norm_bounded (g := fun z => ‖f z‖ * ∑' x, ‖g x‖)
      (Summable.mul_right _ hf) (fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_le_tsum_norm hg _) (norm_nonneg _)
  have e1 : ∑ y ∈ cl, conv f g y = ∑' z, ∑ y ∈ cl, f z * g (z⁻¹ * y) := by
    rw [Summable.tsum_finsetSum (f := fun y z => f z * g (z⁻¹ * y))
      (fun y _ => summable_fiber hf hg y)]
    rfl
  have e2 : ∑ y ∈ cl, conv g f y = ∑' z, ∑ y ∈ cl, f z * g (y * z⁻¹) := by
    rw [Summable.tsum_finsetSum (f := fun y z => f z * g (y * z⁻¹)) (fun y _ => hs2 y)]
    exact Finset.sum_congr rfl (fun y _ => conv_eq_tsum_right g f y)
  rw [e1, e2]
  refine tsum_congr (fun z => ?_)
  refine Finset.sum_nbij' (fun y => z⁻¹ * y * z) (fun y => z * y * z⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have h := hinv z⁻¹ y hy
    rwa [inv_inv] at h
  · intro y hy
    exact hinv z y hy
  · intro y _
    group
  · intro y _
    group
  · intro y _
    congr 2
    group

end MO104559

/-! ## SLICE S1b : `HAvgMem` (A1(b)) and the transversal conjugation-sum formula A1(e) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- conjugating the argument by an element of `C` does not change the `C`-average. -/
theorem avg_conj_arg (hfc : FC G) (C : Subgroup G) (f : G → ℂ) {c : G} (hc : c ∈ C) :
    avg C (fun x => f (c⁻¹ * x * c)) = avg C f := by
  classical
  funext x
  rw [avg_eq_sum hfc, avg_eq_sum hfc]
  congr 1
  set cl : Finset G := (ccl_finite hfc C x).toFinset with hcl
  have hmem : ∀ y, y ∈ cl ↔ y ∈ ccl C x := fun y => by simp [hcl]
  have hinv : ∀ w ∈ C, ∀ y ∈ cl, w * y * w⁻¹ ∈ cl := by
    intro w hw y hy
    rw [hmem] at hy ⊢
    obtain ⟨d, rfl⟩ := hy
    exact ⟨⟨w, hw⟩ * d, by simp [mul_assoc]⟩
  refine Finset.sum_nbij' (fun y => c⁻¹ * y * c) (fun y => c * y * c⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    have h := hinv c⁻¹ (C.inv_mem hc) y hy
    rwa [inv_inv] at h
  · intro y hy
    exact hinv c hc y hy
  · intro y _
    group
  · intro y _
    group
  · intro y _
    rfl

/-- the `C`-average is additive on finite sums. -/
theorem avg_finset_sum (hfc : FC G) (C : Subgroup G) {ι : Type} (s : Finset ι)
    (F : ι → G → ℂ) : avg C (∑ i ∈ s, F i) = ∑ i ∈ s, avg C (F i) := by
  funext x
  rw [Finset.sum_apply, avg_eq_sum hfc]
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => (avg_eq_sum hfc C (F i) x).symm)

/-- the `C`-average is homogeneous. -/
theorem avg_smul (hfc : FC G) (C : Subgroup G) (c : ℂ) (f : G → ℂ) :
    avg C (c • f) = c • avg C f := by
  funext x
  rw [Pi.smul_apply, avg_eq_sum hfc, avg_eq_sum hfc, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

/-- the `C`-average fixes the value at a point on whose `C`-class the function is constant. -/
theorem avg_eq_self_of_const (hfc : FC G) (C : Subgroup G) (f : G → ℂ) {x : G}
    (h : ∀ c ∈ C, f (c * x * c⁻¹) = f x) : avg C f x = f x := by
  classical
  rw [avg_eq_sum hfc]
  have h1 : ∀ y ∈ (ccl_finite hfc C x).toFinset, f y = f x := by
    intro y hy
    have hy' : y ∈ ccl C x := by simpa using hy
    obtain ⟨c, rfl⟩ := hy'
    exact h c c.2
  have h2 : x ∈ (ccl_finite hfc C x).toFinset := by simpa using self_mem_ccl C x
  have h3 : (((ccl_finite hfc C x).toFinset.card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem h2)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ h3, one_mul]

/-- A1(e): for `C` normal of finite index and `a` in the centraliser `z_C` of `ℓ¹(C)`, the sum of
the conjugates of `a` over a transversal of `G ⧸ C` is `[G : C]` times the `G`-average of `a`. -/
theorem sum_conj_transversal (hfc : FC G) (C : Subgroup G) [C.Normal] [Fintype (G ⧸ C)]
    {a : G → ℂ} (ha : CentralOn C a) (x : G) :
    ∑ q : G ⧸ C, a (q.out⁻¹ * x * q.out) = (C.index : ℂ) * avg ⊤ a x := by
  classical
  have hcos : ∀ (s t y : G), (s : G ⧸ C) = (t : G ⧸ C) →
      a (s⁻¹ * y * s) = a (t⁻¹ * y * t) := by
    intro s t y hst
    have hmem : s⁻¹ * t ∈ C := QuotientGroup.eq.mp hst
    have h := ha.2 (s⁻¹ * t) hmem (t⁻¹ * y * t)
    rw [← h]
    congr 1
    group
  obtain ⟨A, hA⟩ : ∃ A : G → ℂ, A = ∑ q : G ⧸ C, (fun y => a (q.out⁻¹ * y * q.out)) :=
    ⟨_, rfl⟩
  have hAx : ∀ y, A y = ∑ q : G ⧸ C, a (q.out⁻¹ * y * q.out) := fun y => by
    rw [hA, Finset.sum_apply]
  have hconst : ∀ c ∈ (⊤ : Subgroup G), A (c * x * c⁻¹) = A x := by
    intro c _
    rw [hAx, hAx]
    have hq : ∀ q : G ⧸ C, a (q.out⁻¹ * (c * x * c⁻¹) * q.out) =
        a ((((c⁻¹ : G) : G ⧸ C) * q).out⁻¹ * x * (((c⁻¹ : G) : G ⧸ C) * q).out) := by
      intro q
      have e : q.out⁻¹ * (c * x * c⁻¹) * q.out = (c⁻¹ * q.out)⁻¹ * x * (c⁻¹ * q.out) := by
        group
      rw [e]
      exact hcos _ _ x (by simp)
    exact Fintype.sum_equiv (Equiv.mulLeft ((c⁻¹ : G) : G ⧸ C)) _ _ hq
  have h1 := avg_eq_self_of_const hfc ⊤ A hconst
  have h2 : ∀ q : G ⧸ C, avg ⊤ (fun y => a (q.out⁻¹ * y * q.out)) x = avg ⊤ a x := fun q =>
    congrFun (avg_conj_arg hfc ⊤ a (Subgroup.mem_top q.out)) x
  rw [← hAx, ← h1, hA, avg_finset_sum hfc, Finset.sum_apply,
    Finset.sum_congr rfl (fun q _ => h2 q), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index, Nat.card_eq_fintype_card]

/-- interface hypothesis `HAvgMem` (A1(b)): primitive ideals are stable under `C`-averaging. -/
theorem hAvgMem : HAvgMem G := by
  refine hAvgMem_of (fun hfc P hP C p hp ε hε => ?_)
  classical
  have hp1 : InL1 p := mem_inL1 hP hp
  obtain ⟨F, hF⟩ := exists_finset_tail (u := fun y => ‖p y‖) hp1 (half_pos hε)
  obtain ⟨T, -, hTinv, hTF⟩ := exists_conjInvariant F
  have hFT : F ⊆ T := fun k hk => hTF k hk (mem_fcCentre.mpr (hfc k))
  obtain ⟨φ, hφ⟩ : ∃ φ : G →* Equiv.Perm {t // t ∈ T},
      ∀ (g : G) (t : {t // t ∈ T}), ((φ g t : {t // t ∈ T}) : G) = g * t.1 * g⁻¹ :=
    ⟨conjPerm T hTinv, fun g t => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Subgroup (Equiv.Perm {t // t ∈ T}),
      ∀ σ, σ ∈ Φ ↔ ∃ c ∈ C, φ c = σ := ⟨C.map φ, fun σ => Subgroup.mem_map⟩
  haveI : Fintype Φ := Fintype.ofFinite Φ
  have hex : ∀ σ : Φ, ∃ c : G, c ∈ C ∧ φ c = (σ : Equiv.Perm {t // t ∈ T}) := fun σ =>
    (hΦ _).mp σ.2
  choose rep hrepC hrep using hex
  -- conjugates of points of `T` only depend on the image in `Φ`
  have key : ∀ a b : G, φ a = φ b → ∀ x ∈ T, a⁻¹ * x * a = b⁻¹ * x * b := by
    intro a b hab x hx
    have h1 : φ a⁻¹ = φ b⁻¹ := by rw [map_inv, map_inv, hab]
    have h2 := hφ a⁻¹ ⟨x, hx⟩
    rw [h1, hφ b⁻¹ ⟨x, hx⟩] at h2
    simpa using h2.symm
  have hnotT : ∀ (x c : G), x ∉ T → c⁻¹ * x * c ∉ T := by
    intro x c hx hmem
    apply hx
    have h := hTinv _ hmem c
    have e : c * (c⁻¹ * x * c) * c⁻¹ = x := by group
    rwa [e] at h
  obtain ⟨q, hq⟩ : ∃ q : G → ℂ, q = ((Fintype.card Φ : ℂ)⁻¹) •
      ∑ σ : Φ, (fun x => p ((rep σ)⁻¹ * x * rep σ)) := ⟨_, rfl⟩
  have hcard : (Fintype.card Φ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqx : ∀ x, q x = (Fintype.card Φ : ℂ)⁻¹ * ∑ σ : Φ, p ((rep σ)⁻¹ * x * rep σ) :=
    fun x => by rw [hq, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hqP : q ∈ P := by
    rw [hq]
    exact primitive_smul hP _
      (primitive_sum hP Finset.univ _ (fun σ _ => primitive_conj hP (rep σ) hp))
  -- (a) `avg C q = avg C p`
  have hqa : avg C q = avg C p := by
    have h2 : ∀ σ : Φ, avg C (fun x => p ((rep σ)⁻¹ * x * rep σ)) = avg C p := fun σ =>
      avg_conj_arg hfc C p (hrepC σ)
    rw [hq, avg_smul hfc, avg_finset_sum hfc, Finset.sum_congr rfl (fun σ _ => h2 σ),
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  -- (b) `q` is constant on the `C`-classes of the points of `T`
  have hqconst : ∀ x ∈ T, ∀ d ∈ C, q (d * x * d⁻¹) = q x := by
    intro x hx d hd
    rw [hqx, hqx]
    congr 1
    have hδ : φ d ∈ Φ := (hΦ _).mpr ⟨d, hd, rfl⟩
    have hσ : ∀ σ : Φ, p ((rep σ)⁻¹ * (d * x * d⁻¹) * rep σ) =
        p ((rep ((⟨φ d, hδ⟩ : Φ)⁻¹ * σ))⁻¹ * x * rep ((⟨φ d, hδ⟩ : Φ)⁻¹ * σ)) := by
      intro σ
      have e : (rep σ)⁻¹ * (d * x * d⁻¹) * rep σ = (d⁻¹ * rep σ)⁻¹ * x * (d⁻¹ * rep σ) := by
        group
      have e1 : φ (d⁻¹ * rep σ) = (φ d)⁻¹ * (σ : Equiv.Perm {t // t ∈ T}) := by
        rw [map_mul, map_inv, hrep σ]
      rw [e, key (d⁻¹ * rep σ) (rep ((⟨φ d, hδ⟩ : Φ)⁻¹ * σ))
        (e1.trans (hrep ((⟨φ d, hδ⟩ : Φ)⁻¹ * σ)).symm) x hx]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨φ d, hδ⟩ : Φ)⁻¹) _ _ hσ
  -- hence `avg C p = q` on `T`
  have hT0 : ∀ x ∈ T, avg C p x = q x := by
    intro x hx
    rw [← hqa]
    exact avg_eq_self_of_const hfc C q (fun d hd => hqconst x hx d hd)
  -- the tail of `p` outside `T`
  obtain ⟨g, hg⟩ : ∃ g : G → ℝ, ∀ x, g x = if x ∈ T then 0 else ‖p x‖ := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg]
    split_ifs <;> simp
  have hgs : Summable g := Summable.of_nonneg_of_le hg0 (fun x => by
    rw [hg]
    split_ifs <;> simp) hp1
  have htail : ∑' x, g x = ∑' x, ‖p x‖ - ∑ x ∈ T, ‖p x‖ := by
    have h1 : ∑' x, (if x ∈ T then ‖p x‖ else 0) = ∑ x ∈ T, ‖p x‖ := by
      rw [tsum_eq_sum (s := T) (fun x hx => by simp [hx])]
      exact Finset.sum_congr rfl (fun x hx => by simp [hx])
    have hs1 : Summable (fun x => if x ∈ T then ‖p x‖ else 0) :=
      summable_of_ne_finset_zero (s := T) (fun x hx => by simp [hx])
    rw [← h1, ← Summable.tsum_sub hp1 hs1]
    refine tsum_congr (fun x => ?_)
    rw [hg]
    split_ifs <;> simp
  have hgT : ∀ x, x ∉ T → g x = ‖p x‖ := fun x hx => by rw [hg, if_neg hx]
  -- pointwise bound
  have hpt : ∀ x, ‖(avg C p - q : G → ℂ) x‖ ≤
      (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ (ccl_finite hfc C x).toFinset, g y +
      (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, g ((rep σ)⁻¹ * x * rep σ) := by
    intro x
    have hA : 0 ≤ (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
        ∑ y ∈ (ccl_finite hfc C x).toFinset, g y :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun y _ => hg0 y))
    have hB : 0 ≤ (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, g ((rep σ)⁻¹ * x * rep σ) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun σ _ => hg0 _))
    by_cases hx : x ∈ T
    · rw [Pi.sub_apply, hT0 x hx, sub_self, norm_zero]
      exact add_nonneg hA hB
    · have h1 : ∀ y ∈ (ccl_finite hfc C x).toFinset, g y = ‖p y‖ := by
        intro y hy
        have hy' : y ∈ ccl C x := by simpa using hy
        obtain ⟨c, rfl⟩ := hy'
        have h := hnotT x (c : G)⁻¹ hx
        rw [inv_inv] at h
        exact hgT _ h
      have h2 : ∀ σ : Φ, g ((rep σ)⁻¹ * x * rep σ) = ‖p ((rep σ)⁻¹ * x * rep σ)‖ := fun σ =>
        hgT _ (hnotT x (rep σ) hx)
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl (fun σ _ => h2 σ), Pi.sub_apply]
      refine le_trans (norm_sub_le _ _) (add_le_add (norm_avg_le hfc C p x) ?_)
      rw [hqx, norm_mul, norm_inv, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  -- a conjugated finite sum of the tail is at most the tail
  have hconjsum : ∀ (c : G) (s : Finset G), ∑ x ∈ s, g (c⁻¹ * x * c) ≤ ∑' x, g x := by
    intro c s
    have hinj : Function.Injective (fun x : G => c⁻¹ * x * c) := by
      intro x y hxy
      simpa using hxy
    have h1 := Finset.sum_image (s := s) (g := fun x : G => c⁻¹ * x * c) (f := g)
      (fun x _ y _ h => hinj h)
    exact le_trans (le_of_eq h1.symm) (hgs.sum_le_tsum _ (fun y _ => hg0 y))
  have hbound : ∀ s : Finset G, ∑ x ∈ s, ‖(avg C p - q : G → ℂ) x‖ ≤ 2 * ∑' x, g x := by
    intro s
    have hB : ∑ x ∈ s, (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, g ((rep σ)⁻¹ * x * rep σ) ≤
        ∑' x, g x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ σ : Φ, ∑ x ∈ s, g ((rep σ)⁻¹ * x * rep σ) ≤ ∑ σ : Φ, ∑' x, g x :=
        Finset.sum_le_sum (fun σ _ => hconjsum (rep σ) s)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have hc : (0 : ℝ) < (Fintype.card Φ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      calc (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, ∑ x ∈ s, g ((rep σ)⁻¹ * x * rep σ)
          ≤ (Fintype.card Φ : ℝ)⁻¹ * ((Fintype.card Φ : ℝ) * ∑' x, g x) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
        _ = ∑' x, g x := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    calc ∑ x ∈ s, ‖(avg C p - q : G → ℂ) x‖
        ≤ ∑ x ∈ s, ((((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
              ∑ y ∈ (ccl_finite hfc C x).toFinset, g y +
            (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, g ((rep σ)⁻¹ * x * rep σ)) :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ x ∈ s, (((ccl_finite hfc C x).toFinset.card : ℕ) : ℝ)⁻¹ *
              ∑ y ∈ (ccl_finite hfc C x).toFinset, g y +
            ∑ x ∈ s, (Fintype.card Φ : ℝ)⁻¹ * ∑ σ : Φ, g ((rep σ)⁻¹ * x * rep σ) :=
          Finset.sum_add_distrib
      _ ≤ ∑' x, g x + ∑' x, g x := add_le_add (sum_avg_le hfc C hg0 hgs s) hB
      _ = 2 * ∑' x, g x := by ring
  have hd : InL1 (avg C p - q) := inL1_sub (inL1_avg hfc C hp1) (mem_inL1 hP hqP)
  refine ⟨q, hqP, lt_of_le_of_lt (Summable.tsum_le_of_sum_le hd hbound) ?_⟩
  rw [htail]
  have h3 : ∑ y ∈ F, ‖p y‖ ≤ ∑ y ∈ T, ‖p y‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hFT (fun _ _ _ => norm_nonneg _)
  linarith

/-- the `C`-average is additive. -/
theorem avg_add (hfc : FC G) (C : Subgroup G) (f g : G → ℂ) :
    avg C (f + g) = avg C f + avg C g := by
  funext x
  simp only [Pi.add_apply, avg_eq_sum hfc, Finset.sum_add_distrib, mul_add]

/-- the `C`-average commutes with subtraction. -/
theorem avg_sub (hfc : FC G) (C : Subgroup G) (f g : G → ℂ) :
    avg C (f - g) = avg C f - avg C g := by
  funext x
  simp only [Pi.sub_apply, avg_eq_sum hfc, Finset.sum_sub_distrib, mul_sub]

/-- (c) is now reduced to the local theorem `HLocal` alone. -/
theorem hC_of_local (h4 : HLocal G) : HC G := hC_of hAvgMem hAvgCentral hAvgLim h4

/-- (<=) is now reduced to `HSep` and `HLocal` alone. -/
theorem hausdorff_of_fc_of (hS : HSep G) (hL : HLocal G) (hfc : FC G) : T2Space (Prim G) :=
  hausdorff_of_fc hPrime hZero hZeroMem hS (hC_of_local hL) hfc

end MO104559

/-! # MERGE M1: S2 + G2 (from mo-104559-c2.g2b.lean, lines 1740-2994; the duplicate iface defs FC/Central are dropped) -/

/-! ## SLICE S2a : the central character of a maximal left ideal (algebraic part) -/

namespace MO104559

open OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- central functions commute with everything under convolution (no summability needed). -/
theorem central_comm {z : G → ℂ} (hz : Central z) (f : G → ℂ) : conv z f = conv f z := by
  funext x
  unfold conv
  have h := ((Equiv.inv G).trans (Equiv.mulLeft x)).tsum_eq (fun y => z y * f (y⁻¹ * x))
  rw [← h]
  refine tsum_congr (fun w => ?_)
  show z (x * w⁻¹) * f ((x * w⁻¹)⁻¹ * x) = f w * z (w⁻¹ * x)
  have h1 : (x * w⁻¹)⁻¹ * x = w := by group
  have h2 : z (x * w⁻¹) = z (w⁻¹ * x) := by
    have h3 := hz.2 (x * w⁻¹) w⁻¹
    rw [← h3]
    congr 1
    group
  rw [h1, h2, mul_comm]

theorem central_delta_one : Central (delta (1 : G)) := by
  refine ⟨inL1_delta 1, fun x y => ?_⟩
  by_cases hx : x = 1
  · subst hx
    simp [delta]
  · have hy : y * x * y⁻¹ ≠ 1 := fun h => hx (conj_eq_one_iff.mp h)
    rw [delta_of_ne hx, delta_of_ne hy]

theorem central_smul (c : ℂ) {z : G → ℂ} (hz : Central z) : Central (c • z) :=
  ⟨inL1_smul c hz.1, fun x y => by simp only [Pi.smul_apply, hz.2 x y]⟩

theorem central_sub {z w : G → ℂ} (hz : Central z) (hw : Central w) : Central (z - w) :=
  ⟨inL1_sub hz.1 hw.1, fun x y => by simp only [Pi.sub_apply, hz.2 x y, hw.2 x y]⟩

theorem central_add {z w : G → ℂ} (hz : Central z) (hw : Central w) : Central (z + w) :=
  ⟨inL1_add hz.1 hw.1, fun x y => by simp only [Pi.add_apply, hz.2 x y, hw.2 x y]⟩

/-! ### `quot L` is a linear subspace -/

theorem zero_mem_quot {L : Set (G → ℂ)} (hL : ProperLeft L) : (0 : G → ℂ) ∈ quot L :=
  ⟨inL1_zero, fun g _ => by rw [conv_zero_left]; exact hL.zero⟩

theorem quot_sub {L : Set (G → ℂ)} (hL : ProperLeft L) {f g : G → ℂ} (hf : f ∈ quot L)
    (hg : g ∈ quot L) : f - g ∈ quot L :=
  ⟨inL1_sub hf.1 hg.1, fun h hh => by
    rw [conv_sub_left hf.1 hg.1 hh]
    exact hL.sub _ (hf.2 h hh) _ (hg.2 h hh)⟩

theorem quot_add {L : Set (G → ℂ)} (hL : ProperLeft L) {f g : G → ℂ} (hf : f ∈ quot L)
    (hg : g ∈ quot L) : f + g ∈ quot L :=
  ⟨inL1_add hf.1 hg.1, fun h hh => by
    rw [conv_add_left hf.1 hg.1 hh]
    exact mem_add hL (hf.2 h hh) (hg.2 h hh)⟩

theorem quot_smul {L : Set (G → ℂ)} (hL : ProperLeft L) (c : ℂ) {f : G → ℂ} (hf : f ∈ quot L) :
    c • f ∈ quot L :=
  ⟨inL1_smul c hf.1, fun h hh => by
    rw [conv_smul_left]
    exact hL.smul c _ (hf.2 h hh)⟩

/-! ### Schur's lemma for central elements (purely algebraic) -/

/-- a central element of a left ideal `L` lies in `(L : A)`. -/
theorem central_mem_quot {L : Set (G → ℂ)} (hL : ProperLeft L) {u : G → ℂ} (hu : Central u)
    (huL : u ∈ L) : u ∈ quot L :=
  ⟨hu.1, fun g hg => by
    rw [central_comm hu g]
    exact hL.absorb g hg u huL⟩

/-- Schur, surjectivity: a central `u ∉ (L : A)` is invertible modulo the maximal left ideal `L`. -/
theorem schur_surj {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {u : G → ℂ} (hu : Central u)
    (hun : u ∉ quot L) {c : G → ℂ} (hc : InL1 c) :
    ∃ a : G → ℂ, InL1 a ∧ ∃ l ∈ L, c = conv a u + l :=
  exists_decomp hL hmax hu.1 (fun h => hun (central_mem_quot hL hu h)) hc

/-- Schur, injectivity: for central `u ∉ (L : A)`, `u * f ∈ L` forces `f ∈ L`. -/
theorem schur_inj {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {u : G → ℂ} (hu : Central u)
    (hun : u ∉ quot L) {f : G → ℂ} (hf : InL1 f) (h : conv u f ∈ L) : f ∈ L := by
  by_contra hfL
  apply hun
  refine ⟨hu.1, fun c hc => ?_⟩
  obtain ⟨a, ha, l, hl, rfl⟩ := exists_decomp hL hmax hf hfL hc
  have hl1 : InL1 l := hL.inside l hl
  rw [conv_add_right hu.1 (inL1_conv ha hf) hl1]
  have e : conv u (conv a f) = conv a (conv u f) := by
    rw [← conv_assoc hu.1 ha hf, central_comm hu a, conv_assoc ha hu.1 hf]
  rw [e]
  exact mem_add hL (hL.absorb a ha _ h) (hL.absorb u hu.1 l hl)

/-! ### the character `chi L` -/

theorem char_unique {L : Set (G → ℂ)} (hL : ProperLeft L) {z : G → ℂ} {a b : ℂ}
    (ha : z - a • delta 1 ∈ quot L) (hb : z - b • delta 1 ∈ quot L) : a = b := by
  by_contra hab
  have h := quot_sub hL ha hb
  have e : (z - a • delta 1) - (z - b • delta 1) = (b - a) • delta 1 := by
    rw [sub_smul]; abel
  rw [e] at h
  have h2 := quot_smul hL (b - a)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hab)), one_smul] at h2
  exact delta_one_notMem_quot hL h2

open Classical in
/-- the scalar by which `z` acts on `A / L` (junk value `0` if `z` does not act as a scalar). -/
noncomputable def chi (L : Set (G → ℂ)) (z : G → ℂ) : ℂ :=
  if h : ∃ c : ℂ, z - c • delta 1 ∈ quot L then Classical.choose h else 0

theorem chi_spec {L : Set (G → ℂ)} {z : G → ℂ} (h : ∃ c : ℂ, z - c • delta 1 ∈ quot L) :
    z - chi L z • delta 1 ∈ quot L := by
  unfold chi
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem chi_eq {L : Set (G → ℂ)} (hL : ProperLeft L) {z : G → ℂ} {c : ℂ}
    (h : z - c • delta 1 ∈ quot L) : chi L z = c :=
  char_unique hL (chi_spec ⟨c, h⟩) h

theorem chi_delta_one {L : Set (G → ℂ)} (hL : ProperLeft L) : chi L (delta 1) = 1 :=
  chi_eq hL (by rw [one_smul, sub_self]; exact zero_mem_quot hL)

theorem chi_add {L : Set (G → ℂ)} (hL : ProperLeft L) {z w : G → ℂ}
    (hz : z - chi L z • delta 1 ∈ quot L) (hw : w - chi L w • delta 1 ∈ quot L) :
    chi L (z + w) = chi L z + chi L w := by
  refine chi_eq hL ?_
  have h := quot_add hL hz hw
  have e : (z - chi L z • delta 1) + (w - chi L w • delta 1)
      = z + w - (chi L z + chi L w) • delta 1 := by
    rw [add_smul]; abel
  rwa [e] at h

theorem chi_smul {L : Set (G → ℂ)} (hL : ProperLeft L) (c : ℂ) {z : G → ℂ}
    (hz : z - chi L z • delta 1 ∈ quot L) : chi L (c • z) = c * chi L z := by
  refine chi_eq hL ?_
  have h := quot_smul hL c hz
  rwa [smul_sub, smul_smul] at h

theorem chi_conv {L : Set (G → ℂ)} (hL : ProperLeft L) {z w : G → ℂ} (hz1 : InL1 z)
    (hw1 : InL1 w) (hz : z - chi L z • delta 1 ∈ quot L) (hw : w - chi L w • delta 1 ∈ quot L) :
    chi L (conv z w) = chi L z * chi L w := by
  refine chi_eq hL ?_
  have h := quot_add hL (quot_conv_right hz hw1) (quot_smul hL (chi L z) hw)
  have e : conv (z - chi L z • delta 1) w + chi L z • (w - chi L w • delta 1)
      = conv z w - (chi L z * chi L w) • delta 1 := by
    rw [conv_sub_left hz1 (inL1_smul _ (inL1_delta 1)) hw1, conv_smul_left,
      conv_delta_one_left, smul_sub, smul_smul]
    abel
  rwa [e] at h

theorem mem_quot_iff_chi {L : Set (G → ℂ)} (hL : ProperLeft L) {z : G → ℂ}
    (hz : z - chi L z • delta 1 ∈ quot L) : z ∈ quot L ↔ chi L z = 0 := by
  constructor
  · intro h
    exact chi_eq hL (by rwa [zero_smul, sub_zero])
  · intro h
    rw [h, zero_smul, sub_zero] at hz
    exact hz

/-! ### interface: the two analytic inputs and the assembly of `HChar` -/

/-- GELFAND–MAZUR CORE: every central element acts on `A / L` (L maximal) as a scalar. -/
def HSpec (G : Type) [Group G] : Prop :=
  ∀ L : Set (G → ℂ), ProperLeft L → (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) →
    ∀ z : G → ℂ, Central z → ∃ c : ℂ, z - c • delta 1 ∈ quot L

/-- NEUMANN SERIES: `δ₁ - x` is left invertible in `ℓ¹(G)` when `‖x‖₁ < 1`. -/
def HNeumann (G : Type) [Group G] : Prop :=
  ∀ x : G → ℂ, InL1 x → ∑' g, ‖x g‖ < 1 → ∃ c : G → ℂ, InL1 c ∧ conv c (delta 1 - x) = delta 1

/-- G0 of SLICE GAP (= A2 of SLICE ARCH): central characters of primitive ideals. -/
def HChar (G : Type) [Group G] : Prop :=
  ∀ P : Set (G → ℂ), Primitive P → ∃ φ : (G → ℂ) → ℂ, φ (delta 1) = 1 ∧
    (∀ z w, Central z → Central w → φ (z + w) = φ z + φ w ∧ φ (conv z w) = φ z * φ w) ∧
    (∀ (c : ℂ) z, Central z → φ (c • z) = c * φ z) ∧
    (∀ z, Central z → ‖φ z‖ ≤ ∑' x, ‖z x‖) ∧
    (∀ z, Central z → (z ∈ P ↔ φ z = 0))

/-- contractivity of the character (uses only the Neumann series). -/
theorem norm_chi_le (hN : HNeumann G) {L : Set (G → ℂ)} (hL : ProperLeft L) {z : G → ℂ}
    (hz1 : InL1 z) (hz : z - chi L z • delta 1 ∈ quot L) : ‖chi L z‖ ≤ ∑' x, ‖z x‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖chi L z‖ := lt_of_le_of_lt (tsum_nonneg (fun _ => norm_nonneg _)) hlt
  have hne : chi L z ≠ 0 := norm_pos_iff.mp hpos
  have hx1 : InL1 ((chi L z)⁻¹ • z) := inL1_smul _ hz1
  have hx2 : ∑' g, ‖((chi L z)⁻¹ • z) g‖ < 1 := by
    have e : (fun g => ‖((chi L z)⁻¹ • z) g‖) = fun g => ‖chi L z‖⁻¹ * ‖z g‖ := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    rw [e, tsum_mul_left, inv_mul_lt_iff₀ hpos, mul_one]
    exact hlt
  obtain ⟨c, hc, hce⟩ := hN _ hx1 hx2
  have hmem : delta 1 - (chi L z)⁻¹ • z ∈ L := by
    have h := hL.smul (-(chi L z)⁻¹) _ (quot_subset L hz)
    have e : (-(chi L z)⁻¹) • (z - chi L z • delta 1) = delta 1 - (chi L z)⁻¹ • z := by
      rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hne, neg_smul, neg_smul, one_smul]
      abel
    rwa [e] at h
  have h2 := hL.absorb c hc _ hmem
  rw [hce] at h2
  exact delta_one_notMem hL h2

/-- ASSEMBLY: `HChar` from the Gelfand–Mazur core and the Neumann series. -/
theorem hChar_of (hS : HSpec G) (hN : HNeumann G) : HChar G := by
  intro P hP
  obtain ⟨L, hL, hmax, hPe⟩ := hP
  have hPq : P = quot L := hPe
  subst hPq
  have key : ∀ z, Central z → z - chi L z • delta 1 ∈ quot L :=
    fun z hz => chi_spec (hS L hL hmax z hz)
  refine ⟨chi L, chi_delta_one hL, fun z w hz hw => ⟨chi_add hL (key z hz) (key w hw),
    chi_conv hL hz.1 hw.1 (key z hz) (key w hw)⟩, fun c z hz => chi_smul hL c (key z hz),
    fun z hz => norm_chi_le hN hL hz.1 (key z hz), fun z hz => mem_quot_iff_chi hL (key z hz)⟩

end MO104559

/-! ## SLICE S2a, analytic part 1 : transfer to Mathlib's `lp`, convolution operators, Neumann -/

namespace MO104559

open OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- `ℓ¹(G)` as a Mathlib Banach space. -/
abbrev E1 (G : Type) : Type := lp (fun _ : G => ℂ) 1

theorem memℓp_of_inL1 {f : G → ℂ} (hf : InL1 f) : Memℓp f 1 := by
  rw [memℓp_gen_iff (p := 1) (by norm_num)]
  have e : (fun i => ‖f i‖ ^ (1 : ENNReal).toReal) = fun i => ‖f i‖ := by
    funext i; simp
  rw [e]; exact hf

theorem inL1_coe (f : E1 G) : InL1 (⇑f : G → ℂ) := by
  have h := (memℓp_gen_iff (p := 1) (by norm_num)).mp (lp.memℓp f)
  have e : (fun i => ‖f i‖ ^ (1 : ENNReal).toReal) = fun i => ‖f i‖ := by
    funext i; simp
  rw [e] at h; exact h

/-- a raw `ℓ¹` function as an element of `lp`. -/
noncomputable def toE {f : G → ℂ} (hf : InL1 f) : E1 G := ⟨f, memℓp_of_inL1 hf⟩

theorem toE_coe {f : G → ℂ} (hf : InL1 f) : ⇑(toE hf) = f := rfl

theorem norm_E (f : E1 G) : ‖f‖ = ∑' x, ‖f x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) f]
  simp

/-- a bounded linear operator on `ℓ¹(G)` from a raw map. -/
noncomputable def mkOp (T : (G → ℂ) → (G → ℂ)) (C : ℝ) (h1 : ∀ f, InL1 f → InL1 (T f))
    (hadd : ∀ f g, InL1 f → InL1 g → T (f + g) = T f + T g)
    (hsmul : ∀ (c : ℂ) f, T (c • f) = c • T f)
    (hb : ∀ f, InL1 f → ∑' x, ‖T f x‖ ≤ C * ∑' x, ‖f x‖) : E1 G →L[ℂ] E1 G :=
  LinearMap.mkContinuous
    { toFun := fun f => toE (h1 _ (inL1_coe f))
      map_add' := fun f g => by
        apply lp.ext
        show T ⇑(f + g) = ⇑(toE (h1 _ (inL1_coe f)) + toE (h1 _ (inL1_coe g)))
        rw [lp.coeFn_add, lp.coeFn_add]
        exact hadd _ _ (inL1_coe f) (inL1_coe g)
      map_smul' := fun c f => by
        apply lp.ext
        show T ⇑(c • f) = ⇑(c • toE (h1 _ (inL1_coe f)))
        rw [lp.coeFn_smul, lp.coeFn_smul]
        exact hsmul c _ }
    C (fun f => by
      rw [norm_E, norm_E]
      exact hb _ (inL1_coe f))

/-- right convolution by `a` as a bounded operator on `ℓ¹(G)`. -/
noncomputable def convR {a : G → ℂ} (ha : InL1 a) : E1 G →L[ℂ] E1 G :=
  mkOp (fun f => conv f a) (∑' x, ‖a x‖) (fun _ hf => inL1_conv hf ha)
    (fun _ _ hf hg => conv_add_left hf hg ha) (fun c f => conv_smul_left c f a)
    (fun f hf => by rw [mul_comm]; exact tsum_norm_conv_le hf ha)

/-- left convolution by `a` as a bounded operator on `ℓ¹(G)`. -/
noncomputable def convL {a : G → ℂ} (ha : InL1 a) : E1 G →L[ℂ] E1 G :=
  mkOp (fun f => conv a f) (∑' x, ‖a x‖) (fun _ hf => inL1_conv ha hf)
    (fun _ _ hf hg => conv_add_right ha hf hg) (fun c f => conv_smul_right c a f)
    (fun f hf => tsum_norm_conv_le ha hf)

theorem convR_apply {a : G → ℂ} (ha : InL1 a) (f : E1 G) : ⇑(convR ha f) = conv ⇑f a := rfl

theorem convL_apply {a : G → ℂ} (ha : InL1 a) (f : E1 G) : ⇑(convL ha f) = conv a ⇑f := rfl

theorem norm_convR_le {a : G → ℂ} (ha : InL1 a) : ‖convR ha‖ ≤ ∑' x, ‖a x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => norm_nonneg _) (fun f => by
    rw [norm_E, norm_E, convR_apply, mul_comm]
    exact tsum_norm_conv_le (inL1_coe f) ha)

theorem norm_convL_le {a : G → ℂ} (ha : InL1 a) : ‖convL ha‖ ≤ ∑' x, ‖a x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun _ => norm_nonneg _) (fun f => by
    rw [norm_E, norm_E, convL_apply]
    exact tsum_norm_conv_le ha (inL1_coe f))

/-- NEUMANN SERIES in the raw algebra, via the Banach algebra of bounded operators on `ℓ¹(G)`. -/
theorem hNeumann : HNeumann G := by
  intro x hx hlt
  have hnorm : ‖convR hx‖ < 1 := lt_of_le_of_lt (norm_convR_le hx) hlt
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hnorm
  let d : E1 G := toE (inL1_delta (1 : G))
  let c : E1 G := (↑u⁻¹ : E1 G →L[ℂ] E1 G) d
  have h1 : (1 - convR hx) c = d := by
    have h := congrArg (fun T : E1 G →L[ℂ] E1 G => T d) u.mul_inv
    rw [hu] at h
    exact h
  refine ⟨⇑c, inL1_coe c, ?_⟩
  have h2 := congrArg (fun e : E1 G => (⇑e : G → ℂ)) h1
  rw [conv_sub_right (inL1_coe c) (inL1_delta 1) hx, conv_delta_one_right]
  have h3 : ⇑((1 - convR hx) c) = ⇑c - conv ⇑c x := by
    show ⇑(c - convR hx c) = ⇑c - conv ⇑c x
    rw [lp.coeFn_sub]
    rfl
  rw [← h3]
  exact h2

end MO104559

/-! ## SLICE S2a, analytic part 2 : maximal left ideals are closed in `ℓ¹(G)` -/

namespace MO104559

open OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the submodule of `lp` given by a left ideal. -/
def subE {L : Set (G → ℂ)} (hL : ProperLeft L) : Submodule ℂ (E1 G) where
  carrier := {f | ⇑f ∈ L}
  add_mem' := fun {f g} hf hg => by
    show ⇑(f + g) ∈ L
    rw [lp.coeFn_add]
    exact mem_add hL hf hg
  zero_mem' := by
    show ⇑(0 : E1 G) ∈ L
    rw [lp.coeFn_zero]
    exact hL.zero
  smul_mem' := fun c {f} hf => by
    show ⇑(c • f) ∈ L
    rw [lp.coeFn_smul]
    exact hL.smul c _ hf

/-- the raw `ℓ¹`-closure of a left ideal. -/
def clos {L : Set (G → ℂ)} (hL : ProperLeft L) : Set (G → ℂ) :=
  {f | ∃ h : InL1 f, toE h ∈ closure (subE hL : Set (E1 G))}

theorem toE_coe_self (f : E1 G) : toE (inL1_coe f) = f := lp.ext rfl

theorem subset_clos {L : Set (G → ℂ)} (hL : ProperLeft L) : L ⊆ clos hL :=
  fun f hf => ⟨hL.inside f hf, subset_closure (show ⇑(toE (hL.inside f hf)) ∈ L from hf)⟩

/-- the closure of a proper left ideal is a proper left ideal (Neumann series). -/
theorem properLeft_clos {L : Set (G → ℂ)} (hL : ProperLeft L) : ProperLeft (clos hL) where
  inside := fun f hf => hf.1
  zero := ⟨inL1_zero, subset_closure (show ⇑(toE (inL1_zero (G := G))) ∈ L from hL.zero)⟩
  sub := by
    rintro f ⟨hf, hfc⟩ g ⟨hg, hgc⟩
    refine ⟨inL1_sub hf hg, ?_⟩
    have e : toE (inL1_sub hf hg) = toE hf - toE hg := lp.ext rfl
    rw [e]
    exact (subE hL).topologicalClosure.sub_mem hfc hgc
  smul := by
    rintro c f ⟨hf, hfc⟩
    refine ⟨inL1_smul c hf, ?_⟩
    have e : toE (inL1_smul c hf) = c • toE hf := lp.ext rfl
    rw [e]
    exact (subE hL).topologicalClosure.smul_mem c hfc
  absorb := by
    rintro f hf g ⟨hg, hgc⟩
    refine ⟨inL1_conv hf hg, ?_⟩
    have e : toE (inL1_conv hf hg) = convL hf (toE hg) := lp.ext rfl
    rw [e]
    refine map_mem_closure (convL hf).continuous hgc (fun l hl => ?_)
    show conv f ⇑l ∈ L
    exact hL.absorb f hf _ hl
  proper := by
    refine ⟨delta 1, inL1_delta 1, ?_⟩
    rintro ⟨h, hc⟩
    obtain ⟨l, hl, hlt⟩ := Metric.mem_closure_iff.mp hc 1 one_pos
    rw [dist_eq_norm, norm_E] at hlt
    have hl1 : InL1 (⇑l : G → ℂ) := inL1_coe l
    have hx : InL1 (delta 1 - ⇑l : G → ℂ) := inL1_sub (inL1_delta 1) hl1
    have hlt' : ∑' g, ‖(delta 1 - ⇑l : G → ℂ) g‖ < 1 := by
      have e : (fun g => ‖(delta 1 - ⇑l : G → ℂ) g‖) = fun g => ‖(toE h - l) g‖ := by
        funext g
        rw [lp.coeFn_sub]
        rfl
      rw [e]
      exact hlt
    obtain ⟨c, hc1, hce⟩ := hNeumann _ hx hlt'
    rw [sub_sub_cancel] at hce
    have h2 := hL.absorb c hc1 _ hl
    rw [hce] at h2
    exact delta_one_notMem hL h2

/-- a maximal left ideal of `ℓ¹(G)` is closed. -/
theorem isClosed_subE {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) :
    IsClosed (subE hL : Set (E1 G)) := by
  have hML := hmax _ (properLeft_clos hL) (subset_clos hL)
  rw [← closure_subset_iff_isClosed]
  intro f hf
  have h : ⇑f ∈ clos hL := ⟨inL1_coe f, by rw [toE_coe_self]; exact hf⟩
  rw [hML] at h
  exact h

end MO104559

/-! ## SLICE S2a, analytic part 3 : Gelfand–Mazur on the Banach space `ℓ¹(G) / L` -/

namespace MO104559

open OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- GELFAND–MAZUR CORE: a central element acts as a scalar on `ℓ¹(G) / L`, `L` maximal. -/
theorem hSpec : HSpec G := by
  intro L hL hmax z hz
  by_contra hcon
  have hcon' : ∀ c : ℂ, z - c • delta 1 ∉ quot L := fun c hc => hcon ⟨c, hc⟩
  haveI : IsClosed (subE hL : Set (E1 G)) := isClosed_subE hL hmax
  let T : (E1 G ⧸ subE hL) →L[ℂ] (E1 G ⧸ subE hL) :=
    (subE hL).liftQL ((subE hL).mkQL.comp (convL hz.1)) (fun l hl => by
      show (subE hL).mkQL (convL hz.1 l) = 0
      exact (Submodule.Quotient.mk_eq_zero (subE hL)).mpr (hL.absorb z hz.1 _ hl))
  have hT : ∀ f : E1 G, T ((subE hL).mkQL f) = (subE hL).mkQL (convL hz.1 f) := fun f => rfl
  have hsurjq : Function.Surjective (subE hL).mkQL := (subE hL).mkQ_surjective
  have hd : (subE hL).mkQL (toE (inL1_delta (1 : G))) ≠ 0 := by
    intro h0
    exact delta_one_notMem hL ((Submodule.Quotient.mk_eq_zero (subE hL)).mp h0)
  haveI : Nontrivial (E1 G ⧸ subE hL) := ⟨⟨_, 0, hd⟩⟩
  obtain ⟨μ, hμ⟩ := spectrum.nonempty T
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have hu : Central (z - μ • delta 1) := central_sub hz (central_smul μ central_delta_one)
  have hun := hcon' μ
  have hval : ∀ f : E1 G,
      (algebraMap ℂ ((E1 G ⧸ subE hL) →L[ℂ] (E1 G ⧸ subE hL)) μ - T) ((subE hL).mkQL f)
        = (subE hL).mkQL (-convL hu.1 f) := by
    intro f
    have e1 : (algebraMap ℂ ((E1 G ⧸ subE hL) →L[ℂ] (E1 G ⧸ subE hL)) μ - T) ((subE hL).mkQL f)
        = μ • (subE hL).mkQL f - T ((subE hL).mkQL f) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [e1, hT, ← (subE hL).mkQL.map_smul μ f, ← (subE hL).mkQL.map_sub]
    congr 1
    apply lp.ext
    rw [lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_neg, convL_apply, convL_apply,
      conv_sub_left hz.1 (inL1_smul μ (inL1_delta 1)) (inL1_coe f), conv_smul_left,
      conv_delta_one_left, neg_sub]
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨f, rfl⟩ := hsurjq v
    rw [hval] at hv
    have h1 : -convL hu.1 f ∈ subE hL := (Submodule.Quotient.mk_eq_zero (subE hL)).mp hv
    have h2 : convL hu.1 f ∈ subE hL := by
      have h := (subE hL).neg_mem h1
      rwa [neg_neg] at h
    have h3 : ⇑f ∈ L := schur_inj hL hmax hu hun (inL1_coe f) h2
    exact (Submodule.Quotient.mk_eq_zero (subE hL)).mpr h3
  · intro w
    obtain ⟨c, rfl⟩ := hsurjq w
    obtain ⟨a, ha, l, hl, hcal⟩ := schur_surj hL hmax hu hun (inL1_coe c)
    refine ⟨(subE hL).mkQL (-(toE ha)), ?_⟩
    rw [hval, ← sub_eq_zero, ← (subE hL).mkQL.map_sub]
    refine (Submodule.Quotient.mk_eq_zero (subE hL)).mpr ?_
    show ⇑(-convL hu.1 (-toE ha) - c) ∈ L
    have e : ⇑(-convL hu.1 (-toE ha) - c) = (-1 : ℂ) • l := by
      rw [lp.coeFn_sub, lp.coeFn_neg, convL_apply, lp.coeFn_neg, hcal, conv_neg_right, toE_coe,
        central_comm hu a, neg_neg, neg_one_smul]
      abel
    rw [e]
    exact hL.smul _ l hl

/-- **SLICE S2a, main result**: central characters of primitive ideals exist, for every group. -/
theorem hChar : HChar G := hChar_of hSpec hNeumann

end MO104559

/-! ## SLICE S2a, convenience corollaries for the later slices -/

namespace MO104559

open OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- for maximal `L`, every central `z` acts on `ℓ¹(G) / L` as the scalar `chi L z`. -/
theorem chi_mem {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) {z : G → ℂ} (hz : Central z) :
    z - chi L z • delta 1 ∈ quot L := chi_spec (hSpec L hL hmax z hz)

/-- the primitive ideal `(L : A)` of a maximal left ideal is closed in `ℓ¹(G)`. -/
theorem isClosed_quot {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) :
    IsClosed {f : E1 G | ⇑f ∈ quot L} := by
  have e : {f : E1 G | ⇑f ∈ quot L}
      = ⋂ g : E1 G, (convR (inL1_coe g)) ⁻¹' (subE hL : Set (E1 G)) := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hf g
      exact hf.2 _ (inL1_coe g)
    · intro h
      refine ⟨inL1_coe f, fun g hg => ?_⟩
      exact h (toE hg)
  rw [e]
  exact isClosed_iInter (fun g => (isClosed_subE hL hmax).preimage (convR (inL1_coe g)).continuous)

end MO104559

/-! ## SLICE G2 : the one-parameter group `u h t = exp(i t h)` in raw `ℓ¹(G)` -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- `δ₁` as an element of `ℓ¹(G)` -/
noncomputable def dE (G : Type) [Group G] : E1 G := toE (inL1_delta (1 : G))

/-- the operator one-parameter group `exp(i t L_h)` on `ℓ¹(G)` (`L_h` = left convolution by `h`) -/
noncomputable def Uop {h : G → ℂ} (hh : InL1 h) (t : ℝ) : E1 G →L[ℂ] E1 G :=
  NormedSpace.exp (((t : ℂ) * Complex.I) • convL hh)

open Classical in
/-- `u h t = exp(i t h)` as a raw function on `G` (junk value `δ₁` when `h ∉ ℓ¹`) -/
noncomputable def u (h : G → ℂ) (t : ℝ) : G → ℂ :=
  if hh : InL1 h then ⇑(Uop hh t (dE G)) else delta 1

theorem u_eq {h : G → ℂ} (hh : InL1 h) (t : ℝ) : u h t = ⇑(Uop hh t (dE G)) := by
  unfold u
  rw [dif_pos hh]

theorem inL1_u (h : G → ℂ) (t : ℝ) : InL1 (u h t) := by
  by_cases hh : InL1 h
  · rw [u_eq hh]; exact inL1_coe _
  · unfold u
    rw [dif_neg hh]; exact inL1_delta 1

theorem Uop_zero {h : G → ℂ} (hh : InL1 h) : Uop hh 0 = 1 := by
  simp [Uop, NormedSpace.exp_zero]

theorem Uop_add {h : G → ℂ} (hh : InL1 h) (s t : ℝ) : Uop hh (s + t) = Uop hh s * Uop hh t := by
  letI : NormedAlgebra ℚ (E1 G →L[ℂ] E1 G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have e : (((s + t : ℝ) : ℂ) * Complex.I) • convL hh
      = ((s : ℂ) * Complex.I) • convL hh + ((t : ℂ) * Complex.I) • convL hh := by
    rw [← add_smul]; congr 1; push_cast; ring
  unfold Uop
  rw [e]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (convL hh)).smul_left _).smul_right _)

theorem u_zero (h : G → ℂ) : u h 0 = delta 1 := by
  by_cases hh : InL1 h
  · rw [u_eq hh, Uop_zero hh]; rfl
  · unfold u
    rw [dif_neg hh]

/-- `exp(i t L_h)` commutes with right convolutions -/
theorem Uop_convR {h : G → ℂ} (hh : InL1 h) (t : ℝ) {g : G → ℂ} (hg : InL1 g) (f : E1 G) :
    ⇑(Uop hh t (convR hg f)) = conv ⇑(Uop hh t f) g := by
  letI : NormedAlgebra ℚ (E1 G →L[ℂ] E1 G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hc : Commute (convR hg) (convL hh) := by
    refine ContinuousLinearMap.ext fun f' => lp.ext ?_
    show conv (conv h ⇑f') g = conv h (conv ⇑f' g)
    exact conv_assoc hh (inL1_coe f') hg
  have hc2 : Commute (convR hg) (Uop hh t) := (hc.smul_right _).exp_right
  have h2 : conv ⇑(Uop hh t f) g = ⇑(Uop hh t (convR hg f)) :=
    congrArg (fun T : E1 G →L[ℂ] E1 G => (⇑(T f) : G → ℂ)) hc2.eq
  exact h2.symm

/-- `exp(i t L_h)` is left convolution by `u h t` -/
theorem Uop_apply {h : G → ℂ} (hh : InL1 h) (t : ℝ) (g : E1 G) :
    ⇑(Uop hh t g) = conv (u h t) ⇑g := by
  have h1 := Uop_convR hh t (inL1_coe g) (dE G)
  have e : convR (inL1_coe g) (dE G) = g := lp.ext (conv_delta_one_left _)
  rw [e] at h1
  rw [u_eq hh]
  exact h1

/-- the group law -/
theorem u_add {h : G → ℂ} (hh : InL1 h) (s t : ℝ) : conv (u h s) (u h t) = u h (s + t) := by
  rw [u_eq hh (s + t), Uop_add hh s t]
  show _ = ⇑(Uop hh s (Uop hh t (dE G)))
  rw [Uop_apply hh s, u_eq hh t]

theorem central_u {h : G → ℂ} (hc : Central h) (t : ℝ) : Central (u h t) := by
  have hh := hc.1
  refine ⟨inL1_u h t, fun x y => ?_⟩
  letI : NormedAlgebra ℚ (E1 G →L[ℂ] E1 G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hcm : Commute (convL (inL1_delta y⁻¹)) (convL hh) := by
    refine ContinuousLinearMap.ext fun f' => lp.ext ?_
    show conv (delta y⁻¹) (conv h ⇑f') = conv h (conv (delta y⁻¹) ⇑f')
    rw [← conv_assoc (inL1_delta _) hh (inL1_coe f'), ← conv_assoc hh (inL1_delta _) (inL1_coe f'),
      central_comm hc (delta y⁻¹)]
  have hc2 : Commute (convL (inL1_delta y⁻¹)) (Uop hh t) := (hcm.smul_right _).exp_right
  have e : convL (inL1_delta y⁻¹) (dE G) = toE (inL1_delta y⁻¹) := lp.ext (conv_delta_one_right _)
  have h1 : conv (delta y⁻¹) (u h t) = conv (u h t) (delta y⁻¹) := by
    have h2 : conv (delta y⁻¹) ⇑(Uop hh t (dE G)) = ⇑(Uop hh t (convL (inL1_delta y⁻¹) (dE G))) :=
      congrArg (fun T : E1 G →L[ℂ] E1 G => (⇑(T (dE G)) : G → ℂ)) hc2.eq
    rw [e, Uop_apply hh t (toE (inL1_delta y⁻¹)), ← u_eq hh t] at h2
    exact h2
  have h3 := congrFun h1 (x * y⁻¹)
  rw [conv_delta_left, conv_delta_right] at h3
  simpa [mul_assoc] using h3

/-- evaluation at a point, as a continuous linear functional on `ℓ¹(G)` -/
noncomputable def evE (x : G) : E1 G →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1
    (fun f => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) f x)

/-- convolution powers `h^{*n}` -/
noncomputable def hpw {h : G → ℂ} (hh : InL1 h) (n : ℕ) : G → ℂ := ⇑((convL hh ^ n) (dE G))

theorem hpw_zero {h : G → ℂ} (hh : InL1 h) : hpw hh 0 = delta 1 := by
  rw [hpw, pow_zero]; rfl

theorem hpw_succ {h : G → ℂ} (hh : InL1 h) (n : ℕ) : hpw hh (n + 1) = conv h (hpw hh n) := by
  rw [hpw, pow_succ']; rfl

theorem inL1_hpw {h : G → ℂ} (hh : InL1 h) (n : ℕ) : InL1 (hpw hh n) := inL1_coe _

/-- the exponential series of `u h t`, pointwise -/
theorem hasSum_u {h : G → ℂ} (hh : InL1 h) (t : ℝ) (x : G) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) * hpw hh n x)
      (u h t x) := by
  letI : NormedAlgebra ℚ (E1 G →L[ℂ] E1 G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((t : ℂ) * Complex.I) • convL hh)
  have h2 := h1.map ((evE x).comp (ContinuousLinearMap.apply ℂ (E1 G) (dE G)))
    (ContinuousLinearMap.continuous _)
  have key : ∀ n : ℕ, ((evE x).comp (ContinuousLinearMap.apply ℂ (E1 G) (dE G)))
      (((n.factorial : ℂ)⁻¹) • (((t : ℂ) * Complex.I) • convL hh) ^ n)
      = ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) * hpw hh n x := by
    intro n
    rw [smul_pow, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    rfl
  have h3 : (⇑((evE x).comp (ContinuousLinearMap.apply ℂ (E1 G) (dE G))) ∘
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (((t : ℂ) * Complex.I) • convL hh) ^ n)
      = fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) * hpw hh n x :=
    funext key
  rw [h3] at h2
  rw [u_eq hh]
  exact h2

theorem adj_hpw {h : G → ℂ} (hc : Central h) (hsa : adj h = h) (n : ℕ) :
    adj (hpw hc.1 n) = hpw hc.1 n := by
  induction n with
  | zero => rw [hpw_zero, adj_delta, inv_one]
  | succ n ih => rw [hpw_succ, adj_conv, ih, hsa, central_comm hc]

theorem adj_u {h : G → ℂ} (hc : Central h) (hsa : adj h = h) (t : ℝ) :
    adj (u h t) = u h (-t) := by
  funext x
  have h1 := hasSum_u hc.1 t x⁻¹
  have h2 := hasSum_u hc.1 (-t) x
  have h3 := h1.map (starRingEnd ℂ) Complex.continuous_conj
  have h4 : (⇑(starRingEnd ℂ) ∘ fun n : ℕ =>
        ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) * hpw hc.1 n x⁻¹)
      = fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (((-t : ℝ) : ℂ) * Complex.I) ^ n) * hpw hc.1 n x := by
    funext n
    have e := congrFun (adj_hpw hc hsa n) x
    simp only [adj] at e
    simp only [Function.comp_apply, map_mul, map_pow, map_inv₀, map_natCast, Complex.conj_ofReal,
      Complex.conj_I, e]
    push_cast; ring
  rw [h4] at h3
  exact h3.unique h2

theorem conv_adj_u {h : G → ℂ} (hc : Central h) (hsa : adj h = h) (t : ℝ) :
    conv (adj (u h t)) (u h t) = delta 1 := by
  rw [adj_u hc hsa, u_add hc.1, neg_add_cancel, u_zero]

/-- the `ℓ²` norm of `exp(i t h)` is exactly `1` -/
theorem n2_u {h : G → ℂ} (hc : Central h) (hsa : adj h = h) (t : ℝ) : n2 (u h t) = 1 := by
  have h1 : ip (u h t) (u h t) = 1 := by
    rw [ip_eq_conv, conv_adj_u hc hsa, delta_self]
  rw [ip_self] at h1
  exact_mod_cast h1

end MO104559

/-! ## SLICE G2, part (c) ingredients : supports of convolution powers, Cauchy–Schwarz on a finite set -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

open scoped Pointwise

variable {G : Type} [Group G]

/-- support of a convolution: `supp (f * g) ⊆ supp f * supp g` (pointwise form) -/
theorem conv_eq_zero_of_support [DecidableEq G] {f g : G → ℂ} {A B : Finset G}
    (hf : ∀ x, x ∉ A → f x = 0) (hg : ∀ x, x ∉ B → g x = 0) (x : G) (hx : x ∉ A * B) :
    conv f g x = 0 := by
  unfold conv
  have h0 : ∀ y : G, f y * g (y⁻¹ * x) = 0 := by
    intro y
    by_cases hy : y ∈ A
    · have : y⁻¹ * x ∉ B := by
        intro hB
        apply hx
        have := Finset.mul_mem_mul hy hB
        simpa using this
      rw [hg _ this, mul_zero]
    · rw [hf _ hy, zero_mul]
  simp [h0]

/-- `h^{*n}` is supported in `S^n` -/
theorem hpw_eq_zero_of_support [DecidableEq G] {h : G → ℂ} (hh : InL1 h) {S : Finset G}
    (hS : ∀ x, x ∉ S → h x = 0) (n : ℕ) (x : G) (hx : x ∉ S ^ n) : hpw hh n x = 0 := by
  induction n generalizing x with
  | zero =>
    rw [hpw_zero]
    have : x ≠ 1 := by
      rintro rfl
      exact hx (by simp)
    exact delta_of_ne this
  | succ n ih =>
    rw [hpw_succ]
    exact conv_eq_zero_of_support hS (fun y hy => ih y hy) x (by rwa [pow_succ'] at hx)

/-- Cauchy–Schwarz on a finite set against the `ℓ²` norm -/
theorem sum_norm_sq_le (T : Finset G) {f : G → ℂ} (hf : InL1 f) :
    (∑ x ∈ T, ‖f x‖) ^ 2 ≤ (T.card : ℝ) * n2 f := by
  have h1 : (∑ x ∈ T, ‖f x‖) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, ‖f x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ T, ‖f x‖ ^ 2 ≤ n2 f :=
    (summable_sq hf).sum_le_tsum T (fun _ _ => by positivity)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

end MO104559

/-! ## SLICE G2, part (c) ingredients : `ℓ¹` series of `u h t`, norms of powers, Dixmier's split -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the exponential series of `u h t`, convergent in the norm of `ℓ¹(G)` -/
theorem hasSum_uE {h : G → ℂ} (hh : InL1 h) (t : ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G))
      (Uop hh t (dE G)) := by
  letI : NormedAlgebra ℚ (E1 G →L[ℂ] E1 G) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (((t : ℂ) * Complex.I) • convL hh)
  have h2 := h1.map (ContinuousLinearMap.apply ℂ (E1 G) (dE G)) (ContinuousLinearMap.continuous _)
  have h3 : (⇑(ContinuousLinearMap.apply ℂ (E1 G) (dE G)) ∘
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (((t : ℂ) * Complex.I) • convL hh) ^ n)
      = fun n : ℕ => ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G) := by
    funext n
    rw [Function.comp_apply, smul_pow, smul_smul]
    rfl
  rw [h3] at h2
  exact h2

/-- `‖h^{*n}‖₁ ≤ ‖h‖₁ ^ n` -/
theorem tsum_norm_hpw_le {h : G → ℂ} (hh : InL1 h) (n : ℕ) :
    ∑' x, ‖hpw hh n x‖ ≤ (∑' x, ‖h x‖) ^ n := by
  induction n with
  | zero =>
    rw [hpw_zero, pow_zero]
    have : ∑' x, ‖delta (1 : G) x‖ = 1 := by
      rw [tsum_eq_single (1 : G) (fun x hx => by simp [delta_of_ne hx])]
      simp [delta_self]
    exact this.le
  | succ n ih =>
    rw [hpw_succ, pow_succ']
    exact (tsum_norm_conv_le hh (inL1_hpw hh n)).trans
      (mul_le_mul_of_nonneg_left ih (tsum_nonneg fun _ => norm_nonneg _))

/-- DIXMIER'S SPLIT: if `f` agrees with `r` off the finite set `T`, then
`‖f‖₁ ≤ √(|T| · ‖f‖₂²) + ‖r‖₁`. -/
theorem split_bound (T : Finset G) {f r : G → ℂ} (hf : InL1 f) (hr : InL1 r)
    (hfr : ∀ x, x ∉ T → f x = r x) :
    ∑' x, ‖f x‖ ≤ Real.sqrt ((T.card : ℝ) * n2 f) + ∑' x, ‖r x‖ := by
  classical
  have hg : Summable (fun x => if x ∈ T then ‖f x‖ else 0) :=
    summable_of_ne_finset_zero (s := T) (fun x hx => by simp [hx])
  have e1 : ∑' x, (if x ∈ T then ‖f x‖ else 0) = ∑ x ∈ T, ‖f x‖ := by
    rw [tsum_eq_sum (s := T) (fun x hx => by simp [hx])]
    exact Finset.sum_congr rfl (fun x hx => by simp [hx])
  have h1 : ∑' x, ‖f x‖ ≤ ∑' x, ((if x ∈ T then ‖f x‖ else 0) + ‖r x‖) := by
    refine Summable.tsum_le_tsum (fun x => ?_) hf (hg.add hr)
    by_cases hx : x ∈ T
    · simp [hx]
    · simp [hx, hfr x hx]
  rw [Summable.tsum_add hg hr, e1] at h1
  have h2 : ∑ x ∈ T, ‖f x‖ ≤ Real.sqrt ((T.card : ℝ) * n2 f) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (sum_norm_sq_le T hf))
  linarith

/-- consequence for `u h t` (`‖u h t‖₂ = 1`): if `u h t` agrees with `r` off `T` then
`‖u h t‖₁ ≤ √|T| + ‖r‖₁`. -/
theorem u_split_bound {h : G → ℂ} (hc : Central h) (hsa : adj h = h) (t : ℝ) (T : Finset G)
    {r : G → ℂ} (hr : InL1 r) (hfr : ∀ x, x ∉ T → u h t x = r x) :
    ∑' x, ‖u h t x‖ ≤ Real.sqrt (T.card : ℝ) + ∑' x, ‖r x‖ := by
  have h1 := split_bound T (inL1_u h t) hr hfr
  rwa [n2_u hc hsa, mul_one] at h1

end MO104559

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

/-- remainder of a norm-dominated series -/
theorem norm_hasSum_sub_le {E : Type*} [NormedAddCommGroup E] {F : ℕ → E} {s : E}
    (hs : HasSum F s) {b : ℕ → ℝ} (hb : Summable b) (hF : ∀ n, ‖F n‖ ≤ b n) (N : ℕ) :
    ‖s - ∑ n ∈ Finset.range N, F n‖ ≤ ∑' k, b (k + N) := by
  have hnorm : Summable (fun n => ‖F n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hb
  have hn' : Summable (fun k => ‖F (k + N)‖) :=
    (summable_nat_add_iff (f := fun n => ‖F n‖) N).mpr hnorm
  have hb' : Summable (fun k => b (k + N)) := (summable_nat_add_iff (f := b) N).mpr hb
  have e : s = ∑ n ∈ Finset.range N, F n + ∑' k, F (k + N) := by
    rw [hs.summable.sum_add_tsum_nat_add N]; exact hs.tsum_eq.symm
  have e2 : s - ∑ n ∈ Finset.range N, F n = ∑' k, F (k + N) := by
    rw [e]; exact add_sub_cancel_left _ _
  rw [e2]
  exact (norm_tsum_le_tsum_norm hn').trans (Summable.tsum_le_tsum (fun k => hF (k + N)) hn' hb')

variable {G : Type} [Group G]

/-- norm of the `n`-th term of the exponential series of `u h t` -/
theorem norm_term_le {h : G → ℂ} (hh : InL1 h) (t : ℝ) (n : ℕ) :
    ‖((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G)‖
      ≤ (|t| * ∑' x, ‖h x‖) ^ n / (n.factorial : ℝ) := by
  have h1 : ‖(convL hh ^ n) (dE G)‖ ≤ (∑' x, ‖h x‖) ^ n := by
    rw [norm_E]; exact tsum_norm_hpw_le hh n
  have h3 : ‖((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n)‖ = ((n.factorial : ℝ))⁻¹ * |t| ^ n := by
    rw [norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [norm_smul, h3, mul_pow, div_eq_mul_inv]
  have h2 : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ * |t| ^ n := by positivity
  calc ((n.factorial : ℝ))⁻¹ * |t| ^ n * ‖(convL hh ^ n) (dE G)‖
      ≤ ((n.factorial : ℝ))⁻¹ * |t| ^ n * (∑' x, ‖h x‖) ^ n := mul_le_mul_of_nonneg_left h1 h2
    _ = |t| ^ n * (∑' x, ‖h x‖) ^ n * ((n.factorial : ℝ))⁻¹ := by ring

/-- the remainder of the exponential series of `u h t` after `N` terms, in `ℓ¹` norm -/
theorem norm_rem_le {h : G → ℂ} (hh : InL1 h) (t : ℝ) (N : ℕ) :
    ‖Uop hh t (dE G) - ∑ n ∈ Finset.range N,
        ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G)‖
      ≤ ∑' k : ℕ, (|t| * ∑' x, ‖h x‖) ^ (k + N) / ((k + N).factorial : ℝ) :=
  norm_hasSum_sub_le (hasSum_uE hh t)
    (b := fun n : ℕ => (|t| * ∑' x, ‖h x‖) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) (norm_term_le hh t) N

end MO104559

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

open scoped Pointwise

variable {G : Type} [Group G]

/-- G2(g) modulo the growth of `|S^N|` and the scalar tail of the exponential series:
`‖exp(ith)‖₁ ≤ √|S^N| + ∑_{k > N} (|t|‖h‖₁)^k / k!` whenever `supp h ⊆ S ∋ 1`. -/
theorem u_norm_le_of_support [DecidableEq G] {h : G → ℂ} (hc : Central h) (hsa : adj h = h)
    {S : Finset G} (hS : ∀ x, x ∉ S → h x = 0) (h1S : (1 : G) ∈ S) (t : ℝ) (N : ℕ) :
    ∑' x, ‖u h t x‖ ≤ Real.sqrt ((S ^ N).card : ℝ)
      + ∑' k : ℕ, (|t| * ∑' x, ‖h x‖) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) := by
  have hh := hc.1
  obtain ⟨R, hR⟩ : ∃ R : E1 G, R = Uop hh t (dE G) - ∑ n ∈ Finset.range (N + 1),
      ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G) := ⟨_, rfl⟩
  have hRn : ∑' x, ‖R x‖
      ≤ ∑' k : ℕ, (|t| * ∑' x, ‖h x‖) ^ (k + (N + 1)) / ((k + (N + 1)).factorial : ℝ) := by
    rw [← norm_E, hR]; exact norm_rem_le hh t (N + 1)
  have hoff : ∀ x, x ∉ S ^ N → u h t x = R x := by
    intro x hx
    have e1 : R x = evE x R := rfl
    rw [e1, hR, map_sub, map_sum, u_eq hh]
    have e2 : ∑ n ∈ Finset.range (N + 1), (evE x)
        (((n.factorial : ℂ)⁻¹ * ((t : ℂ) * Complex.I) ^ n) • (convL hh ^ n) (dE G)) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have hx' : x ∉ S ^ n := fun hxn => hx (Finset.pow_subset_pow_right h1S hn' hxn)
      have e3 : hpw hh n x = 0 := hpw_eq_zero_of_support hh hS n x hx'
      have e4 : (evE x) ((convL hh ^ n) (dE G)) = hpw hh n x := rfl
      rw [map_smul, smul_eq_mul, e4, e3, mul_zero]
    rw [e2, sub_zero]
    rfl
  have hfin := u_split_bound hc hsa t (S ^ N) (inL1_coe R) hoff
  linarith

end MO104559

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the operator group is left convolution by `u h t` -/
theorem Uop_eq_convL {h : G → ℂ} (hh : InL1 h) (t : ℝ) : Uop hh t = convL (inL1_u h t) :=
  ContinuousLinearMap.ext fun g => lp.ext (Uop_apply hh t g)

/-- operator norm of the one-parameter group is bounded by the `ℓ¹` norm of `u h t` -/
theorem norm_Uop_le {h : G → ℂ} (hh : InL1 h) (t : ℝ) : ‖Uop hh t‖ ≤ ∑' x, ‖u h t x‖ := by
  rw [Uop_eq_convL hh t]
  exact norm_convL_le _

end MO104559

namespace MO104559

/-- scalar tail of the exponential series: `∑_{k ≥ 2n} ρ^k / k! ≤ 1` as soon as `n ≥ max 1 (2ρ²)`. -/
theorem tail_le_one (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) (hn : 1 ≤ n) (h : 2 * ρ ^ 2 ≤ n) :
    ∑' k : ℕ, ρ ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ) ≤ 1 := by
  have hM1 : 2 * ρ ≤ ((2 * n : ℕ) : ℝ) + 1 := by
    push_cast; nlinarith [sq_nonneg (2 * ρ - 1)]
  have hb : ∀ k : ℕ, ρ ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ)
      ≤ ρ ^ (2 * n) / ((2 * n).factorial : ℝ) * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : k + 1 + 2 * n = (k + 2 * n) + 1 := by omega
      have hr : ρ / (((k + 2 * n + 1 : ℕ)) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        push_cast at hM1
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [e, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      calc ρ ^ (k + 2 * n) * ρ / (((k + 2 * n + 1 : ℕ) : ℝ) * ((k + 2 * n).factorial : ℝ))
          = ρ ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ) * (ρ / (((k + 2 * n + 1 : ℕ)) : ℝ)) := by
            field_simp
        _ ≤ ρ ^ (2 * n) / ((2 * n).factorial : ℝ) * (1 / 2) ^ k * (1 / 2) :=
            mul_le_mul ih hr (by positivity) (by positivity)
        _ = ρ ^ (2 * n) / ((2 * n).factorial : ℝ) * (1 / 2) ^ (k + 1) := by ring
  have hs1 : Summable (fun k : ℕ => ρ ^ (k + 2 * n) / ((k + 2 * n).factorial : ℝ)) :=
    (summable_nat_add_iff (f := fun m : ℕ => ρ ^ m / (m.factorial : ℝ)) (2 * n)).mpr
      (Real.summable_pow_div_factorial ρ)
  have hs2 : Summable (fun k : ℕ => ρ ^ (2 * n) / ((2 * n).factorial : ℝ) * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  have h1 := Summable.tsum_le_tsum hb hs1 hs2
  rw [tsum_mul_left, tsum_geometric_two] at h1
  have hfac : ((n : ℝ)) ^ n ≤ ((2 * n).factorial : ℝ) := by
    have h1 := Nat.factorial_mul_pow_sub_le_factorial (show n ≤ 2 * n by omega)
    have e : 2 * n - n = n := by omega
    rw [e] at h1
    have h2 : n ^ n ≤ (2 * n).factorial :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos n)) h1
    exact_mod_cast h2
  have hpw : ρ ^ (2 * n) ≤ ((n : ℝ) / 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h3 : 2 * ((n : ℝ) / 2) ^ n ≤ (n : ℝ) ^ n := by
    rw [div_pow]
    have h4 : (n : ℝ) ^ n / 2 ^ n ≤ (n : ℝ) ^ n / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2n
    linarith
  have h5 : ρ ^ (2 * n) / ((2 * n).factorial : ℝ) * 2 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  linarith

end MO104559

/-!
SLICE G2 -- NOT DONE (comments only; see plan file, section "SLICE G2"):
  (b) growth:  for `S` finite, conjugation invariant, `1 ∈ S`:  `((S ^ N).card : ℝ) ≤ C * (N + 1) ^ m`
      (plan G2(a)-(c): extraction of `a ^ (m!)`, normal form).
  (c) `dixmier_bound` = `u_norm_le_of_support` (with `N + 1 = 2 n`) + `tail_le_one` + (b).
-/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch
open scoped Pointwise

variable {G : Type} [Group G]

/-- growth of a finite set of pairwise commuting elements -/
theorem comm_pow_card [DecidableEq G] (C : Finset G) :
    (∀ a ∈ C, ∀ b ∈ C, a * b = b * a) → ∀ N : ℕ, (C ^ N).card ≤ (N + 1) ^ C.card := by
  induction C using Finset.induction_on with
  | empty =>
    intro _ N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.empty_pow (by omega)]; simp
  | insert c C' hc ih =>
    intro hcomm N
    have ih' := ih (fun a ha b hb =>
      hcomm a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
    have key : ∀ N : ℕ, (insert c C') ^ N ⊆ (Finset.range (N + 1)).biUnion
        (fun j => (C' ^ (N - j)).image (fun y => c ^ j * y)) := by
      intro N
      induction N with
      | zero =>
        intro x hx
        rw [pow_zero, Finset.mem_one] at hx
        subst hx
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨0, by omega, 1, by simp, by simp⟩
      | succ N ihN =>
        intro x hx
        rw [pow_succ', Finset.mem_mul] at hx
        obtain ⟨s, hs, y, hy, rfl⟩ := hx
        have hy' := ihN hy
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hy' ⊢
        obtain ⟨j, hj, y', hy', rfl⟩ := hy'
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · refine ⟨j + 1, by omega, y', ?_, ?_⟩
          · have e : N + 1 - (j + 1) = N - j := by omega
            rw [e]; exact hy'
          · rw [pow_succ', mul_assoc]
        · refine ⟨j, by omega, s * y', ?_, ?_⟩
          · have e : N + 1 - j = (N - j) + 1 := by omega
            rw [e, pow_succ']
            exact Finset.mul_mem_mul hs' hy'
          · have hsc : Commute s c :=
              hcomm s (Finset.mem_insert_of_mem hs') c (Finset.mem_insert_self _ _)
            have h2 : Commute s (c ^ j) := hsc.pow_right j
            rw [← mul_assoc, ← mul_assoc, h2.eq]
    calc ((insert c C') ^ N).card
        ≤ ((Finset.range (N + 1)).biUnion
            (fun j => (C' ^ (N - j)).image (fun y => c ^ j * y))).card :=
          Finset.card_le_card (key N)
      _ ≤ ∑ j ∈ Finset.range (N + 1), ((C' ^ (N - j)).image (fun y => c ^ j * y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range (N + 1), (N + 1) ^ C'.card := by
          apply Finset.sum_le_sum
          intro j hj
          calc ((C' ^ (N - j)).image (fun y => c ^ j * y)).card ≤ (C' ^ (N - j)).card :=
                Finset.card_image_le
            _ ≤ (N - j + 1) ^ C'.card := ih' (N - j)
            _ ≤ (N + 1) ^ C'.card := Nat.pow_le_pow_left (by omega) _
      _ = (N + 1) ^ (insert c C').card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.card_insert_of_notMem hc,
            pow_succ']

/-- polynomial growth of a finite set containing `1` and closed under conjugation by its own
elements (transversal argument: `S·R ⊆ C·R` with `R` finite, `C` finite and commuting). -/
theorem card_pow_le [DecidableEq G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hinv : ∀ a ∈ S, ∀ b ∈ S, a⁻¹ * b * a ∈ S) :
    ∃ (C : ℝ) (D : ℕ), ∀ N : ℕ, ((S ^ N).card : ℝ) ≤ C * ((N : ℝ) + 1) ^ D := by
  classical
  have hM : ∀ g ∈ Submonoid.closure (S : Set G), ∀ b ∈ S, g⁻¹ * b * g ∈ S := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem a ha => exact fun b hb => hinv a (Finset.mem_coe.mp ha) b hb
    | one => intro b hb; simpa using hb
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      intro b hb
      have h3 := ih₂ _ (ih₁ b hb)
      have e : (g₁ * g₂)⁻¹ * b * (g₁ * g₂) = g₂⁻¹ * (g₁⁻¹ * b * g₁) * g₂ := by group
      rw [e]; exact h3
  obtain ⟨τ, hτ⟩ : ∃ τ : ↥(Submonoid.closure (S : Set G)) → (↥S → ↥S),
      ∀ g b, ((τ g b : ↥S) : G) = (g : G)⁻¹ * (b : G) * (g : G) :=
    ⟨fun g b => ⟨(g : G)⁻¹ * (b : G) * (g : G), hM g g.2 b b.2⟩, fun _ _ => rfl⟩
  have hex : ∀ φ : ↥S → ↥S, ∃ t : ↥(Submonoid.closure (S : Set G)),
      ∀ g : ↥(Submonoid.closure (S : Set G)), τ g = φ → τ t = φ := by
    intro φ
    by_cases hφ : ∃ g : ↥(Submonoid.closure (S : Set G)), τ g = φ
    · obtain ⟨g, hg⟩ := hφ
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨1, fun g hg => absurd ⟨g, hg⟩ hφ⟩
  choose r hr using hex
  obtain ⟨R, hR⟩ : ∃ R : Finset G, R = Finset.univ.image (fun φ : ↥S → ↥S => ((r φ : G))) :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset G, C = ((S ×ˢ R ×ˢ R).image
      (fun q : G × G × G => q.1 * q.2.1 * q.2.2⁻¹)).filter (fun c => ∀ b ∈ S, c * b = b * c) :=
    ⟨_, rfl⟩
  have F1 : ∀ t ∈ R, t ∈ Submonoid.closure (S : Set G) := by
    intro t ht
    rw [hR, Finset.mem_image] at ht
    obtain ⟨φ, -, rfl⟩ := ht
    exact (r φ).2
  have F2 : ∀ x ∈ S, ∀ t ∈ R, ∃ c ∈ C, ∃ t' ∈ R, x * t = c * t' := by
    intro x hx t ht
    have htM := F1 t ht
    have hpM : x * t ∈ Submonoid.closure (S : Set G) :=
      mul_mem (Submonoid.subset_closure (Finset.mem_coe.mpr hx)) htM
    have heq := hr (τ ⟨x * t, hpM⟩) ⟨x * t, hpM⟩ rfl
    have ht'R : ((r (τ ⟨x * t, hpM⟩) : G)) ∈ R := by
      rw [hR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    refine ⟨x * t * ((r (τ ⟨x * t, hpM⟩) : G))⁻¹, ?_, _, ht'R, (inv_mul_cancel_right _ _).symm⟩
    rw [hC, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨(x, t, ((r (τ ⟨x * t, hpM⟩) : G))), ?_, rfl⟩, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hx, ht, ht'R⟩
    · intro b hb
      have e1 := hτ (r (τ ⟨x * t, hpM⟩)) ⟨b, hb⟩
      have e2 := hτ ⟨x * t, hpM⟩ ⟨b, hb⟩
      rw [heq] at e1
      have e3 : ((r (τ ⟨x * t, hpM⟩) : G))⁻¹ * b * ((r (τ ⟨x * t, hpM⟩) : G))
          = (x * t)⁻¹ * b * (x * t) := e1.symm.trans e2
      generalize ((r (τ ⟨x * t, hpM⟩) : G)) = t' at e3 ⊢
      calc x * t * t'⁻¹ * b = (x * t) * (t'⁻¹ * b * t') * t'⁻¹ := by group
        _ = (x * t) * ((x * t)⁻¹ * b * (x * t)) * t'⁻¹ := by rw [e3]
        _ = b * (x * t * t'⁻¹) := by group
  have F3 : ∀ c ∈ C, ∀ g ∈ Submonoid.closure (S : Set G), c * g = g * c := by
    intro c hc g hg
    rw [hC, Finset.mem_filter] at hc
    induction hg using Submonoid.closure_induction with
    | mem a ha => exact hc.2 a (Finset.mem_coe.mp ha)
    | one => simp
    | mul g₁ g₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, mul_assoc]
  have F4 : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := by
    intro a ha b hb
    have hb' := hb
    rw [hC, Finset.mem_filter, Finset.mem_image] at hb'
    obtain ⟨⟨⟨x, t, t'⟩, hq, rfl⟩, -⟩ := hb'
    simp only [Finset.mem_product] at hq
    have hA : Commute a (x * t) := F3 a ha _
      (mul_mem (Submonoid.subset_closure (Finset.mem_coe.mpr hq.1)) (F1 t hq.2.1))
    have hB : Commute a t'⁻¹ := (show Commute a t' from F3 a ha _ (F1 t' hq.2.2)).inv_right
    exact (hA.mul_right hB).eq
  have F5 : ∀ N : ℕ, ∀ y ∈ S ^ N, y ∈ Submonoid.closure (S : Set G) := by
    intro N
    induction N with
    | zero =>
      intro y hy
      rw [pow_zero, Finset.mem_one] at hy
      rw [hy]; exact one_mem _
    | succ N ih =>
      intro y hy
      rw [pow_succ, Finset.mem_mul] at hy
      obtain ⟨y₁, hy₁, x, hx, rfl⟩ := hy
      exact mul_mem (ih y₁ hy₁) (Submonoid.subset_closure (Finset.mem_coe.mpr hx))
  have F6 : ∀ N : ℕ, ∀ y ∈ S ^ N, ∀ t ∈ R, ∃ c ∈ C ^ N, ∃ t' ∈ R, y * t = c * t' := by
    intro N
    induction N with
    | zero =>
      intro y hy t ht
      rw [pow_zero, Finset.mem_one] at hy
      exact ⟨1, by simp, t, ht, by rw [hy]⟩
    | succ N ih =>
      intro y hy t ht
      rw [pow_succ, Finset.mem_mul] at hy
      obtain ⟨y₁, hy₁, x, hx, rfl⟩ := hy
      obtain ⟨c', hc', t₁, ht₁, e₁⟩ := F2 x hx t ht
      obtain ⟨c, hc, t₂, ht₂, e₂⟩ := ih y₁ hy₁ t₁ ht₁
      refine ⟨c' * c, ?_, t₂, ht₂, ?_⟩
      · rw [pow_succ']; exact Finset.mul_mem_mul hc' hc
      · calc y₁ * x * t = y₁ * (x * t) := mul_assoc _ _ _
          _ = y₁ * (c' * t₁) := by rw [e₁]
          _ = c' * (y₁ * t₁) := by
              rw [← mul_assoc, ← F3 c' hc' y₁ (F5 N y₁ hy₁), mul_assoc]
          _ = c' * (c * t₂) := by rw [e₂]
          _ = c' * c * t₂ := (mul_assoc _ _ _).symm
  have ht₀ : ((r id : G)) ∈ R := by
    rw [hR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine ⟨(R.card : ℝ), C.card, fun N => ?_⟩
  have hnat : (S ^ N).card ≤ (N + 1) ^ C.card * R.card := by
    calc (S ^ N).card ≤ (C ^ N * R).card := by
          refine Finset.card_le_card_of_injOn (fun y => y * (r id : G)) ?_ ?_
          · intro y hy
            obtain ⟨c, hc, t', ht', e⟩ := F6 N y hy _ ht₀
            show y * (r id : G) ∈ C ^ N * R
            rw [e]; exact Finset.mul_mem_mul hc ht'
          · intro a _ b _ hab
            exact mul_right_cancel hab
      _ ≤ (C ^ N).card * R.card := Finset.card_mul_le
      _ ≤ (N + 1) ^ C.card * R.card := Nat.mul_le_mul_right _ (comm_pow_card C F4 N)
  calc ((S ^ N).card : ℝ) ≤ (((N + 1) ^ C.card * R.card : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (R.card : ℝ) * ((N : ℝ) + 1) ^ C.card := by push_cast; ring

/-- Dixmier bound from a polynomial growth bound for `S ^ N` -/
theorem dixmier_bound_of_growth [DecidableEq G] {h : G → ℂ} (hc : Central h) (hsa : adj h = h)
    {S : Finset G} (hS : ∀ x, x ∉ S → h x = 0) (h1S : (1 : G) ∈ S) {C : ℝ} {m : ℕ}
    (hgr : ∀ N : ℕ, ((S ^ N).card : ℝ) ≤ C * ((N : ℝ) + 1) ^ m) :
    ∃ (C' : ℝ) (D : ℕ), ∀ t : ℝ, ∑' x, ‖u h t x‖ ≤ C' * (1 + |t|) ^ D := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑' x, ‖h x‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact tsum_nonneg (fun x => norm_nonneg _)
  refine ⟨|C| * (4 * a ^ 2 + 4) ^ m + 2, 2 * m, fun t => ?_⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = |t| * a := ⟨_, rfl⟩
  have hs0 : 0 ≤ |t| := abs_nonneg t
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact mul_nonneg hs0 ha0
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈2 * ρ ^ 2⌉₊ := ⟨_, rfl⟩
  have hK1 : 2 * ρ ^ 2 ≤ (K : ℝ) := by rw [hK]; exact Nat.le_ceil _
  have hK2 : (K : ℝ) < 2 * ρ ^ 2 + 1 := by rw [hK]; exact Nat.ceil_lt_add_one (by positivity)
  have hb := u_norm_le_of_support hc hsa hS h1S t (2 * K + 1)
  rw [← ha, ← hρ] at hb
  have e : 2 * K + 1 + 1 = 2 * (K + 1) := by ring
  rw [e] at hb
  have ht := tail_le_one ρ hρ0 (K + 1) (by omega) (by push_cast; linarith)
  have hg := hgr (2 * K + 1)
  have hy0 : (0 : ℝ) ≤ ((S ^ (2 * K + 1)).card : ℝ) := Nat.cast_nonneg _
  have hsq : Real.sqrt ((S ^ (2 * K + 1)).card : ℝ) ≤ ((S ^ (2 * K + 1)).card : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hX0 : (0 : ℝ) ≤ 2 * (K : ℝ) + 2 := by positivity
  have hX : 2 * (K : ℝ) + 2 ≤ (4 * a ^ 2 + 4) * (1 + |t|) ^ 2 := by
    have h1 : ρ ^ 2 = |t| ^ 2 * a ^ 2 := by rw [hρ]; ring
    nlinarith [mul_nonneg (sq_nonneg a) hs0, sq_nonneg a, sq_nonneg (|t|),
      mul_nonneg (sq_nonneg a) (sq_nonneg (|t|))]
  have hXm : (2 * (K : ℝ) + 2) ^ m ≤ (4 * a ^ 2 + 4) ^ m * (1 + |t|) ^ (2 * m) := by
    calc (2 * (K : ℝ) + 2) ^ m ≤ ((4 * a ^ 2 + 4) * (1 + |t|) ^ 2) ^ m :=
          pow_le_pow_left₀ hX0 hX m
      _ = (4 * a ^ 2 + 4) ^ m * (1 + |t|) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
  have hone : (1 : ℝ) ≤ (1 + |t|) ^ (2 * m) := one_le_pow₀ (by linarith)
  have hcast : ((2 * K + 1 : ℕ) : ℝ) + 1 = 2 * (K : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hg
  have hC : C * (2 * (K : ℝ) + 2) ^ m
      ≤ |C| * ((4 * a ^ 2 + 4) ^ m * (1 + |t|) ^ (2 * m)) := by
    calc C * (2 * (K : ℝ) + 2) ^ m ≤ |C| * (2 * (K : ℝ) + 2) ^ m :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ |C| * ((4 * a ^ 2 + 4) ^ m * (1 + |t|) ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left hXm (abs_nonneg C)
  have hfinal : (|C| * (4 * a ^ 2 + 4) ^ m + 2) * (1 + |t|) ^ (2 * m)
      = |C| * ((4 * a ^ 2 + 4) ^ m * (1 + |t|) ^ (2 * m)) + 2 * (1 + |t|) ^ (2 * m) := by ring
  rw [hfinal]
  linarith

/-- the Dixmier bound: `exp(ith)` is polynomially bounded in `ℓ¹` for a finitely supported,
self-adjoint central `h`. -/
theorem dixmier_bound (h : G → ℂ) (hfin : (Function.support h).Finite) (hc : Central h)
    (hsa : adj h = h) :
    ∃ (C : ℝ) (D : ℕ), ∀ t : ℝ, ∑' x, ‖u h t x‖ ≤ C * (1 + |t|) ^ D := by
  classical
  have h1S : (1 : G) ∈ insert (1 : G) hfin.toFinset := Finset.mem_insert_self _ _
  have hS : ∀ x, x ∉ insert (1 : G) hfin.toFinset → h x = 0 := by
    intro x hx
    by_contra hne
    exact hx (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hne))
  have hinv : ∀ a ∈ insert (1 : G) hfin.toFinset, ∀ b ∈ insert (1 : G) hfin.toFinset,
      a⁻¹ * b * a ∈ insert (1 : G) hfin.toFinset := by
    intro a _ b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · simp
    · refine Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr ?_)
      have h2 := hc.2 b a⁻¹
      rw [inv_inv] at h2
      have h3 : h b ≠ 0 := hfin.mem_toFinset.mp hb'
      show h (a⁻¹ * b * a) ≠ 0
      rw [h2]; exact h3
  obtain ⟨C, D, hgr⟩ := card_pow_le (insert (1 : G) hfin.toFinset) h1S hinv
  exact dixmier_bound_of_growth hc hsa hS h1S hgr

end MO104559

/-! # MERGE M1: S5a (from mo-104559-c2.s5a.lean, without its import line) -/


/-!
Slice S5a of mo-104559-c2: the generic Banach-algebra lemma G3 (no groups).
`bet a k = (-1)^k * choose a k` are the coefficients of `(1 - X)^a`.
-/

namespace MO104559G

open Finset

/-- coefficients of `(1 - X)^a`: `bet a k = (-1)^k * choose a k`. -/
noncomputable def bet (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | (k+1) => bet a k * ((k:ℝ) - a) / ((k:ℝ) + 1)

lemma bet_zero (a : ℝ) : bet a 0 = 1 := rfl

lemma bet_succ (a : ℝ) (k : ℕ) : bet a (k+1) = bet a k * ((k:ℝ) - a) / ((k:ℝ) + 1) := rfl

lemma bet_succ_mul (a : ℝ) (k : ℕ) : ((k:ℝ) + 1) * bet a (k+1) = ((k:ℝ) - a) * bet a k := by
  rw [bet_succ]
  have : ((k:ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- Chu-Vandermonde for the coefficients of `(1 - X)^a`. -/
lemma bet_conv (a b : ℝ) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, bet a ij.1 * bet b ij.2 = bet (a + b) n := by
  induction n with
  | zero => simp [bet_zero]
  | succ n ih =>
    have h1 : ((n:ℝ) + 1) * ∑ ij ∈ antidiagonal (n+1), bet a ij.1 * bet b ij.2
        = ((n:ℝ) - (a + b)) * ∑ ij ∈ antidiagonal n, bet a ij.1 * bet b ij.2 := by
      have e1 : ((n:ℝ) + 1) * ∑ ij ∈ antidiagonal (n+1), bet a ij.1 * bet b ij.2
          = ∑ ij ∈ antidiagonal (n+1), (((ij.1:ℕ):ℝ) * bet a ij.1) * bet b ij.2
            + ∑ ij ∈ antidiagonal (n+1), bet a ij.1 * (((ij.2:ℕ):ℝ) * bet b ij.2) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro ij hij
        have h : ((ij.1:ℕ):ℝ) + ((ij.2:ℕ):ℝ) = (n:ℝ) + 1 := by
          have := mem_antidiagonal.1 hij
          exact_mod_cast this
        rw [← h]; ring
      rw [e1, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
        bet_succ_mul]
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro ij hij
      have h : ((ij.1:ℕ):ℝ) + ((ij.2:ℕ):ℝ) = (n:ℝ) := by
        have := mem_antidiagonal.1 hij
        exact_mod_cast this
      rw [← h]; ring
    rw [ih] at h1
    have h2 := bet_succ_mul (a + b) n
    have hn : ((n:ℝ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ hn (h1.trans h2.symm)

lemma bet_nat (N n : ℕ) : bet (N:ℝ) n = (-1) ^ n * (N.choose n : ℝ) := by
  induction n with
  | zero => simp [bet_zero]
  | succ n ih =>
    rw [bet_succ, ih]
    have hn : ((n:ℝ) + 1) ≠ 0 := by positivity
    rw [div_eq_iff hn]
    have h := Nat.choose_succ_right_eq N n
    rcases le_or_gt n N with hle | hgt
    · have h' : ((N.choose (n+1) : ℕ) : ℝ) * ((n:ℝ) + 1) = (N.choose n : ℝ) * ((N:ℝ) - n) := by
        have := congrArg (Nat.cast : ℕ → ℝ) h
        push_cast [Nat.cast_sub hle] at this
        exact this
      rw [pow_succ]
      linear_combination ((-1:ℝ)^n) * h'
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hgt)]
      simp

/-- Bernoulli-type inequality: `(k - m) * (k+1)^m ≤ k^(m+1)`. -/
lemma decay_step (m k : ℕ) : ((k:ℝ) - m) * ((k:ℝ)+1)^m ≤ (k:ℝ)^(m+1) := by
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hB := one_add_mul_le_pow (a := -1 / ((k:ℝ)+1)) (by
    rw [le_div_iff₀ hk]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (m+1)
  have e1 : 1 + -1 / ((k:ℝ)+1) = (k:ℝ) / ((k:ℝ)+1) := by field_simp; ring
  rw [e1, div_pow] at hB
  have e2 : (1:ℝ) + ((m+1 : ℕ):ℝ) * (-1 / ((k:ℝ)+1)) = ((k:ℝ) - m) / ((k:ℝ)+1) := by
    push_cast; field_simp; ring
  rw [e2, div_le_div_iff₀ hk (by positivity)] at hB
  have h3 : ((k:ℝ) - m) * ((k:ℝ)+1)^m * ((k:ℝ)+1) ≤ (k:ℝ)^(m+1) * ((k:ℝ)+1) := by
    calc ((k:ℝ) - m) * ((k:ℝ)+1)^m * ((k:ℝ)+1) = ((k:ℝ) - m) * ((k:ℝ)+1)^(m+1) := by ring
      _ ≤ _ := hB
  exact le_of_mul_le_mul_right h3 hk

lemma bet_decay_step (m k : ℕ) (hk : m + 1 ≤ k) :
    |bet ((m:ℝ) + 1/2) (k+1)| * ((k:ℝ)+1)^(m+1) ≤ |bet ((m:ℝ) + 1/2) k| * (k:ℝ)^(m+1) := by
  have hk' : (m:ℝ) + 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpos : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [bet_succ, abs_div, abs_mul, abs_of_pos hpos,
    abs_of_nonneg (by linarith : (0:ℝ) ≤ (k:ℝ) - ((m:ℝ) + 1/2))]
  have h1 := decay_step m k
  have h2 : ((k:ℝ) - ((m:ℝ) + 1/2)) * ((k:ℝ)+1)^m ≤ (k:ℝ)^(m+1) := by
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc |bet ((m:ℝ) + 1/2) k| * ((k:ℝ) - ((m:ℝ) + 1/2)) / ((k:ℝ)+1) * ((k:ℝ)+1)^(m+1)
      = |bet ((m:ℝ) + 1/2) k| * (((k:ℝ) - ((m:ℝ) + 1/2)) * ((k:ℝ)+1)^m) := by
        field_simp; ring
    _ ≤ |bet ((m:ℝ) + 1/2) k| * (k:ℝ)^(m+1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

lemma bet_decay (m k : ℕ) (hk : m + 1 ≤ k) :
    |bet ((m:ℝ) + 1/2) k| * (k:ℝ)^(m+1)
      ≤ |bet ((m:ℝ) + 1/2) (m+1)| * ((m+1 : ℕ):ℝ)^(m+1) := by
  induction k, hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have := bet_decay_step m k hk
    push_cast
    exact this

lemma bet_summable (D : ℕ) :
    Summable (fun k : ℕ => |bet (((D+1 : ℕ):ℝ) + 1/2) k| * ((k:ℝ)+1)^D) := by
  set a : ℝ := ((D+1 : ℕ):ℝ) + 1/2 with ha
  set B : ℝ := |bet a (D+1+1)| * ((D+1+1 : ℕ):ℝ)^(D+1+1) with hB
  have hs : Summable (fun k : ℕ => B * 2^D * (1 / (k:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.2 (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [Filter.eventually_ge_atTop (D+1+1)] with k hk
  have hk0 : (0:ℝ) < (k:ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hdec := bet_decay (D+1) k hk
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((k:ℝ)+1)^D)]
  have h1 : ((k:ℝ)+1)^D ≤ 2^D * (k:ℝ)^D := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  have h2 : |bet a k| ≤ B / (k:ℝ)^(D+1+1) := by
    rw [le_div_iff₀ (by positivity)]
    exact hdec
  calc |bet a k| * ((k:ℝ)+1)^D ≤ (B / (k:ℝ)^(D+1+1)) * (2^D * (k:ℝ)^D) :=
        mul_le_mul h2 h1 (by positivity) (le_trans (abs_nonneg _) h2)
    _ = B * 2^D * (1 / (k:ℝ)^2) := by
        field_simp
        ring

section Banach

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- `Eser D s = (1 - s)^(D + 3/2)` as a power series in `s`. -/
noncomputable def Eser (D : ℕ) (s : B) : B :=
  ∑' k, ((bet (((D+1 : ℕ):ℝ) + 1/2) k : ℝ) : ℂ) • s ^ k

lemma Eser_term_summable (D : ℕ) (K : ℝ) (s : B) (hsk : ∀ k : ℕ, ‖s ^ k‖ ≤ K * ((k:ℝ)+1)^D) :
    Summable (fun k : ℕ => ‖((bet (((D+1 : ℕ):ℝ) + 1/2) k : ℝ) : ℂ) • s ^ k‖) := by
  have h := (bet_summable D).mul_left K
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) h
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc |bet (((D+1 : ℕ):ℝ) + 1/2) k| * ‖s ^ k‖
      ≤ |bet (((D+1 : ℕ):ℝ) + 1/2) k| * (K * ((k:ℝ)+1)^D) :=
        mul_le_mul_of_nonneg_left (hsk k) (abs_nonneg _)
    _ = K * (|bet (((D+1 : ℕ):ℝ) + 1/2) k| * ((k:ℝ)+1)^D) := by ring

/-- the square of the series is the polynomial `(1 - s)^(2D+3)`. -/
theorem Eser_mul_self (D : ℕ) (K : ℝ) (s : B) (hsk : ∀ k : ℕ, ‖s ^ k‖ ≤ K * ((k:ℝ)+1)^D) :
    Eser D s * Eser D s = (1 - s) ^ (2 * D + 3) := by
  have hs := Eser_term_summable D K s hsk
  unfold Eser
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  have haa : (((D+1 : ℕ):ℝ) + 1/2) + (((D+1 : ℕ):ℝ) + 1/2) = ((2 * D + 3 : ℕ) : ℝ) := by
    push_cast; ring
  have hterm : ∀ n, ∑ kl ∈ antidiagonal n,
      (((bet (((D+1 : ℕ):ℝ) + 1/2) kl.1 : ℝ) : ℂ) • s ^ kl.1) *
        (((bet (((D+1 : ℕ):ℝ) + 1/2) kl.2 : ℝ) : ℂ) • s ^ kl.2)
      = ((-1:ℂ) ^ n * ((2 * D + 3).choose n : ℂ)) • s ^ n := by
    intro n
    have h1 : ∀ kl ∈ antidiagonal n,
        (((bet (((D+1 : ℕ):ℝ) + 1/2) kl.1 : ℝ) : ℂ) • s ^ kl.1) *
          (((bet (((D+1 : ℕ):ℝ) + 1/2) kl.2 : ℝ) : ℂ) • s ^ kl.2)
        = (((bet (((D+1 : ℕ):ℝ) + 1/2) kl.1 * bet (((D+1 : ℕ):ℝ) + 1/2) kl.2 : ℝ)) : ℂ) • s ^ n := by
      intro kl hkl
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [smul_mul_smul_comm, ← pow_add, hkl, Complex.ofReal_mul]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, ← Complex.ofReal_sum, bet_conv, haa, bet_nat]
    push_cast
    rfl
  rw [tsum_congr hterm]
  have hfin : ∑' n : ℕ, ((-1:ℂ) ^ n * ((2 * D + 3).choose n : ℂ)) • s ^ n
      = ∑ n ∈ range (2 * D + 3 + 1), ((-1:ℂ) ^ n * ((2 * D + 3).choose n : ℂ)) • s ^ n := by
    apply tsum_eq_sum
    intro n hn
    have hlt : 2 * D + 3 < n := by
      rw [Finset.mem_range] at hn
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hfin, sub_eq_neg_add, add_pow]
  apply sum_congr rfl
  intro m _
  rw [neg_pow s m, one_pow, mul_one, Algebra.smul_def]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem Eser_char (D : ℕ) (K : ℝ) (s : B) (hsk : ∀ k : ℕ, ‖s ^ k‖ ≤ K * ((k:ℝ)+1)^D)
    (χ : B →ₐ[ℂ] ℂ) (hχ : χ s = 0) : χ (Eser D s) = 1 := by
  have hs := Summable.of_norm (Eser_term_summable D K s hsk)
  unfold Eser
  have hc : Continuous χ := map_continuous χ
  rw [hs.map_tsum χ hc, tsum_eq_single 0]
  · simp [bet_zero]
  · intro k hk
    rw [map_smul, map_pow, hχ, zero_pow hk, smul_zero]

/-- core of G3: from a "cosine" `c` with polynomially bounded powers of `1 - c^2`. -/
theorem core (D : ℕ) (K : ℝ) (c : B) (hsk : ∀ k : ℕ, ‖(1 - c * c) ^ k‖ ≤ K * ((k:ℝ)+1)^D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (h1 : χ₁ c = 1) (h2 : χ₂ c = -1) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  have hEE : Eser D (1 - c * c) * Eser D (1 - c * c) = (1 - (1 - c * c)) ^ (2 * D + 3) :=
    Eser_mul_self D K _ hsk
  have hcc : (1 - (1 - c * c)) = c * c := by ring
  have hs1 : χ₁ (1 - c * c) = 0 := by simp [h1]
  have hs2 : χ₂ (1 - c * c) = 0 := by simp [h2]
  have hE1 : χ₁ (Eser D (1 - c * c)) = 1 := Eser_char D K _ hsk χ₁ hs1
  have hE2 : χ₂ (Eser D (1 - c * c)) = 1 := Eser_char D K _ hsk χ₂ hs2
  refine ⟨(1/2 : ℂ) • (Eser D (1 - c * c) + c ^ (2 * D + 3)),
    (1/2 : ℂ) • (Eser D (1 - c * c) - c ^ (2 * D + 3)), ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm]
    have h0 : (Eser D (1 - c * c) + c ^ (2 * D + 3)) * (Eser D (1 - c * c) - c ^ (2 * D + 3))
        = Eser D (1 - c * c) * Eser D (1 - c * c) - (c * c) ^ (2 * D + 3) := by ring
    rw [h0, hEE, hcc, sub_self, smul_zero]
  · rw [map_smul, map_add, map_pow, hE1, h1, one_pow, smul_eq_mul]; norm_num
  · rw [map_smul, map_sub, map_pow, hE2, h2, Odd.neg_one_pow ⟨D+1, by ring⟩, smul_eq_mul]
    norm_num

lemma norm_sub_pow_le (u v : B) (n : ℕ) (M : ℝ)
    (hM : ∀ a b : ℕ, a + b = n → ‖u ^ a * v ^ b‖ ≤ M) : ‖(u - v) ^ n‖ ≤ 2 ^ n * M := by
  rw [sub_eq_add_neg, add_pow]
  have hterm : ∀ j ∈ range (n + 1),
      ‖u ^ j * (-v) ^ (n - j) * ((n.choose j : ℕ) : B)‖ ≤ (n.choose j : ℝ) * M := by
    intro j hj
    have hj' : j + (n - j) = n := by
      rw [Finset.mem_range] at hj; omega
    have e : u ^ j * (-v) ^ (n - j) * ((n.choose j : ℕ) : B)
        = (((-1:ℂ)) ^ (n - j) * ((n.choose j : ℕ) : ℂ)) • (u ^ j * v ^ (n - j)) := by
      rw [neg_pow v, Algebra.smul_def]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [e, norm_smul]
    have e2 : ‖((-1:ℂ)) ^ (n - j) * ((n.choose j : ℕ) : ℂ)‖ = (n.choose j : ℝ) := by
      simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (hM j (n - j) hj') (Nat.cast_nonneg _)
  calc ‖∑ j ∈ range (n + 1), u ^ j * (-v) ^ (n - j) * ((n.choose j : ℕ) : B)‖
      ≤ ∑ j ∈ range (n + 1), ‖u ^ j * (-v) ^ (n - j) * ((n.choose j : ℕ) : B)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * M := Finset.sum_le_sum hterm
    _ = 2 ^ n * M := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

/-- G3 from a unit `u` (inverse `v`) with polynomially bounded mixed powers, `χ₁ u = 1`,
`χ₂ u = -1`. -/
theorem g3_of_unit (u v : B) (huv : u * v = 1) (K : ℝ) (D : ℕ)
    (hpow : ∀ a b : ℕ, ‖u ^ a * v ^ b‖ ≤ K * ((a:ℝ) + b + 1) ^ D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (h1 : χ₁ u = 1) (h2 : χ₂ u = -1) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  have hK : 0 ≤ K := by
    have h := hpow 0 0
    simp only [pow_zero, mul_one, Nat.cast_zero, add_zero, zero_add, one_pow] at h
    exact le_trans (norm_nonneg _) h
  have h1v : χ₁ v = 1 := by
    have h := congrArg χ₁ huv
    rw [map_mul, h1, one_mul, map_one] at h
    exact h
  have h2v : χ₂ v = -1 := by
    have h := congrArg χ₂ huv
    rw [map_mul, h2, map_one] at h
    linear_combination -h
  have hr : algebraMap ℂ B (1/2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul]
    norm_num
  have hs : 1 - (algebraMap ℂ B (1/2) * (u + v)) * (algebraMap ℂ B (1/2) * (u + v))
      = (-(1/4) : ℂ) • ((u - v) ^ 2) := by
    have hq : (-(1/4) : ℂ) • ((u - v) ^ 2)
        = -(algebraMap ℂ B (1/2) * algebraMap ℂ B (1/2)) * (u - v) ^ 2 := by
      rw [Algebra.smul_def, ← map_mul, ← map_neg]
      norm_num
    rw [hq]
    linear_combination (-(1 + 2 * algebraMap ℂ B (1/2))) * hr
      - (4 * algebraMap ℂ B (1/2) ^ 2) * huv
  refine core D (K * 2 ^ D) (algebraMap ℂ B (1/2) * (u + v)) (fun k => ?_) χ₁ χ₂ ?_ ?_
  · rw [hs, smul_pow, ← pow_mul, norm_smul]
    have hn : ‖(u - v) ^ (2 * k)‖ ≤ 2 ^ (2 * k) * (K * (((2 * k : ℕ) : ℝ) + 1) ^ D) := by
      apply norm_sub_pow_le
      intro a b hab
      have h := hpow a b
      have e : (a:ℝ) + b = ((2 * k : ℕ) : ℝ) := by exact_mod_cast hab
      rw [e] at h
      exact h
    have hc : ‖(-(1/4) : ℂ) ^ k‖ = (1/4 : ℝ) ^ k := by
      rw [norm_pow, norm_neg]
      congr 1
      rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    rw [hc]
    have h2k : (((2 * k : ℕ) : ℝ) + 1) ^ D ≤ 2 ^ D * ((k:ℝ) + 1) ^ D := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    have e4 : (1/4 : ℝ) ^ k * 2 ^ (2 * k) = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    calc (1/4 : ℝ) ^ k * ‖(u - v) ^ (2 * k)‖
        ≤ (1/4 : ℝ) ^ k * (2 ^ (2 * k) * (K * (((2 * k : ℕ) : ℝ) + 1) ^ D)) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ = ((1/4 : ℝ) ^ k * 2 ^ (2 * k)) * (K * (((2 * k : ℕ) : ℝ) + 1) ^ D) := by ring
      _ = K * (((2 * k : ℕ) : ℝ) + 1) ^ D := by rw [e4, one_mul]
      _ ≤ K * (2 ^ D * ((k:ℝ) + 1) ^ D) := mul_le_mul_of_nonneg_left h2k hK
      _ = K * 2 ^ D * ((k:ℝ) + 1) ^ D := by ring
  · rw [map_mul, map_add, h1, h1v, AlgHom.commutes]
    simp
    try norm_num
  · rw [map_mul, map_add, h2, h2v, AlgHom.commutes]
    simp
    try norm_num

/-- G3 for a polynomially bounded one-parameter group `U` (apply with `U t = exp (i t h)`),
when the two character values `l₁ ≠ l₂` are real. -/
theorem g3_of_group_real (U : ℝ → B) (hU0 : U 0 = 1)
    (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (C : ℝ) (D : ℕ) (hg : ∀ t : ℝ, ‖U t‖ ≤ C * (1 + |t|) ^ D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (l₁ l₂ : ℝ)
    (h1 : ∀ t : ℝ, χ₁ (U t) = Complex.exp (((t * l₁ : ℝ) : ℂ) * Complex.I))
    (h2 : ∀ t : ℝ, χ₂ (U t) = Complex.exp (((t * l₂ : ℝ) : ℂ) * Complex.I)) (hne : l₁ ≠ l₂) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  have hd : l₂ - l₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hC : 0 ≤ C := by
    have h := hg 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ * (l₂ - l₁) = Real.pi :=
    ⟨Real.pi / (l₂ - l₁), by field_simp⟩
  have hUn : ∀ (n : ℕ) (t : ℝ), U t ^ n = U (n * t) := by
    intro n t
    induction n with
    | zero => simp [hU0]
    | succ n ih => rw [pow_succ, ih, ← hUadd]; congr 1; push_cast; ring
  set ζ : ℂ := Complex.exp (((-(t₀ * l₁) : ℝ) : ℂ) * Complex.I) with hζ
  set ζ' : ℂ := Complex.exp (((t₀ * l₁ : ℝ) : ℂ) * Complex.I) with hζ'
  have hζζ' : ζ * ζ' = 1 := by
    rw [hζ, hζ', ← Complex.exp_add]
    rw [show ((-(t₀ * l₁) : ℝ) : ℂ) * Complex.I + ((t₀ * l₁ : ℝ) : ℂ) * Complex.I = 0 by
      push_cast; ring]
    exact Complex.exp_zero
  have hnζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnζ' : ‖ζ'‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huv : (algebraMap ℂ B ζ * U t₀) * (algebraMap ℂ B ζ' * U (-t₀)) = 1 := by
    have e : (algebraMap ℂ B ζ * U t₀) * (algebraMap ℂ B ζ' * U (-t₀))
        = algebraMap ℂ B (ζ * ζ') * (U t₀ * U (-t₀)) := by rw [map_mul]; ring
    rw [e, hζζ', ← hUadd, add_neg_cancel, hU0, map_one, one_mul]
  have hpow : ∀ a b : ℕ,
      ‖(algebraMap ℂ B ζ * U t₀) ^ a * (algebraMap ℂ B ζ' * U (-t₀)) ^ b‖
        ≤ (C * (1 + |t₀|) ^ D) * ((a:ℝ) + b + 1) ^ D := by
    intro a b
    have e : (algebraMap ℂ B ζ * U t₀) ^ a * (algebraMap ℂ B ζ' * U (-t₀)) ^ b
        = (ζ ^ a * ζ' ^ b) • U ((a:ℝ) * t₀ + (b:ℝ) * (-t₀)) := by
      rw [mul_pow, mul_pow, hUn, hUn, hUadd, Algebra.smul_def, map_mul, map_pow, map_pow]
      ring
    rw [e, norm_smul, norm_mul, norm_pow, norm_pow, hnζ, hnζ', one_pow, one_pow, one_mul,
      one_mul]
    refine (hg _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine pow_le_pow_left₀ (by positivity) ?_ D
    have h3 : |(a:ℝ) * t₀ + (b:ℝ) * (-t₀)| ≤ ((a:ℝ) + b) * |t₀| := by
      have e3 : (a:ℝ) * t₀ + (b:ℝ) * (-t₀) = ((a:ℝ) - b) * t₀ := by ring
      rw [e3, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    have e4 : (1 + |t₀|) * ((a:ℝ) + b + 1) = 1 + ((a:ℝ) + b) * |t₀| + ((a:ℝ) + b + |t₀|) := by
      ring
    rw [e4]
    linarith [abs_nonneg t₀, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  refine g3_of_unit _ _ huv _ D hpow χ₁ χ₂ ?_ ?_
  · rw [map_mul, AlgHom.commutes, h1 t₀]
    exact hζζ'
  · rw [map_mul, AlgHom.commutes, h2 t₀]
    have h4 : ζ * Complex.exp (((t₀ * l₂ : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [hζ, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      rw [← ht₀]; push_cast; ring
    exact h4

end Banach

/-- exponential growth is not polynomially bounded. -/
lemma real_of_growth (μ C' : ℝ) (D : ℕ)
    (h : ∀ t : ℝ, Real.exp (-(t * μ)) ≤ C' * (1 + |t|) ^ D) : μ = 0 := by
  by_contra hμ
  have hμ0 : μ ≠ 0 := hμ
  have hμ' : 0 < |μ| := abs_pos.2 hμ0
  set A : ℝ := max 1 (((D:ℝ) + 1) / |μ|) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA2 : ((D:ℝ) + 1) / |μ| ≤ A := le_max_right _ _
  set y : ℝ := max 1 (C' * A ^ D + 1) with hy
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy2 : C' * A ^ D + 1 ≤ y := le_max_right _ _
  have hx : 0 ≤ ((D:ℝ) + 1) * (y - 1) := mul_nonneg (by positivity) (by linarith)
  have key := h (-(((D:ℝ) + 1) * (y - 1)) / μ)
  have e1 : -(-(((D:ℝ) + 1) * (y - 1)) / μ * μ) = ((D:ℝ) + 1) * (y - 1) := by
    field_simp
  rw [e1] at key
  have e2 : |-(((D:ℝ) + 1) * (y - 1)) / μ| = ((D:ℝ) + 1) * (y - 1) / |μ| := by
    rw [abs_div, abs_neg, abs_of_nonneg hx]
  rw [e2] at key
  have hlow : y ^ (D + 1) ≤ Real.exp (((D:ℝ) + 1) * (y - 1)) := by
    have h1 : y ≤ Real.exp (y - 1) := by
      have := Real.add_one_le_exp (y - 1)
      linarith
    calc y ^ (D + 1) ≤ (Real.exp (y - 1)) ^ (D + 1) := pow_le_pow_left₀ (by linarith) h1 _
      _ = Real.exp (((D:ℝ) + 1) * (y - 1)) := by
        rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
  have hup : 1 + ((D:ℝ) + 1) * (y - 1) / |μ| ≤ A * y := by
    have e3 : ((D:ℝ) + 1) * (y - 1) / |μ| = (((D:ℝ) + 1) / |μ|) * (y - 1) := by ring
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_right hA2 (by linarith : (0:ℝ) ≤ y - 1)]
  have hC' : 0 ≤ C' := by
    have h0 := h 0
    simp only [zero_mul, neg_zero, Real.exp_zero, abs_zero, add_zero, one_pow, mul_one] at h0
    linarith
  have hfin : y ^ (D + 1) ≤ C' * A ^ D * y ^ D := by
    calc y ^ (D + 1) ≤ Real.exp (((D:ℝ) + 1) * (y - 1)) := hlow
      _ ≤ C' * (1 + ((D:ℝ) + 1) * (y - 1) / |μ|) ^ D := key
      _ ≤ C' * (A * y) ^ D := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hup D) hC'
          have : 0 ≤ ((D:ℝ) + 1) * (y - 1) / |μ| := div_nonneg hx hμ'.le
          linarith
      _ = C' * A ^ D * y ^ D := by rw [mul_pow]; ring
  have hyD : 0 < y ^ D := pow_pos (by linarith) D
  have hle : y ≤ C' * A ^ D := by
    rw [pow_succ] at hfin
    exact le_of_mul_le_mul_left (by linarith [hfin]) hyD
  linarith

section Banach2

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- **G3** for a polynomially bounded one-parameter group `U` (apply with `U t = exp (i t h)`,
`l_j = χ_j h`): reality of the `l_j` is proved, not assumed. -/
theorem g3_of_group (U : ℝ → B) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (C : ℝ) (D : ℕ) (hg : ∀ t : ℝ, ‖U t‖ ≤ C * (1 + |t|) ^ D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (l₁ l₂ : ℂ)
    (h1 : ∀ t : ℝ, χ₁ (U t) = Complex.exp ((t : ℂ) * l₁ * Complex.I))
    (h2 : ∀ t : ℝ, χ₂ (U t) = Complex.exp ((t : ℂ) * l₂ * Complex.I)) (hne : l₁ ≠ l₂) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  have him : ∀ (χ : B →ₐ[ℂ] ℂ) (l : ℂ),
      (∀ t : ℝ, χ (U t) = Complex.exp ((t : ℂ) * l * Complex.I)) → l.im = 0 := by
    intro χ l hχ
    apply real_of_growth l.im (C * ‖(1:B)‖) D
    intro t
    have hb := AlgHom.norm_apply_le_self_mul_norm_one χ (U t)
    rw [hχ t, Complex.norm_exp] at hb
    have e : ((t : ℂ) * l * Complex.I).re = -(t * l.im) := by simp
    rw [e] at hb
    calc Real.exp (-(t * l.im)) ≤ ‖U t‖ * ‖(1:B)‖ := hb
      _ ≤ C * (1 + |t|) ^ D * ‖(1:B)‖ := mul_le_mul_of_nonneg_right (hg t) (norm_nonneg _)
      _ = C * ‖(1:B)‖ * (1 + |t|) ^ D := by ring
  have hl1 : l₁ = ((l₁.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him χ₁ l₁ h1]
  have hl2 : l₂ = ((l₂.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him χ₂ l₂ h2]
  refine g3_of_group_real U hU0 hUadd C D hg χ₁ χ₂ l₁.re l₂.re ?_ ?_ ?_
  · intro t
    rw [h1 t, Complex.ofReal_mul, ← hl1]
  · intro t
    rw [h2 t, Complex.ofReal_mul, ← hl2]
  · intro h
    apply hne
    rw [hl1, hl2, h]

/-- **G3** in exponential form.  `NormedSpace.exp` needs a `ℚ`-algebra structure for its API in
this Mathlib; any `NormedAlgebra ℚ B` instance works (e.g. obtained by restriction of scalars). -/
theorem g3_exp [NormedAlgebra ℚ B] (h : B) (C : ℝ) (D : ℕ)
    (hg : ∀ t : ℝ, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • h)‖ ≤ C * (1 + |t|) ^ D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (hne : χ₁ h ≠ χ₂ h) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  have hχ : ∀ (χ : B →ₐ[ℂ] ℂ) (t : ℝ), χ (NormedSpace.exp (((t : ℂ) * Complex.I) • h))
      = Complex.exp ((t : ℂ) * χ h * Complex.I) := by
    intro χ t
    rw [NormedSpace.map_exp χ (map_continuous χ), map_smul, smul_eq_mul, Complex.exp_eq_exp_ℂ]
    congr 1
    ring
  refine g3_of_group (fun t : ℝ => NormedSpace.exp (((t : ℂ) * Complex.I) • h)) ?_ ?_ C D hg
    χ₁ χ₂ (χ₁ h) (χ₂ h) (hχ χ₁) (hχ χ₂) hne
  · simp [NormedSpace.exp_zero]
  · intro s t
    rw [← NormedSpace.exp_add, ← add_smul]
    congr 2
    push_cast; ring

/-- **G3**, exponential form, with no `ℚ`-instance in the statement. -/
theorem g3_exp' (h : B) (C : ℝ) (D : ℕ)
    (hg : ∀ t : ℝ, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • h)‖ ≤ C * (1 + |t|) ^ D)
    (χ₁ χ₂ : B →ₐ[ℂ] ℂ) (hne : χ₁ h ≠ χ₂ h) :
    ∃ p n : B, p * n = 0 ∧ χ₁ p = 1 ∧ χ₂ n = 1 := by
  letI : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  exact g3_exp h C D hg χ₁ χ₂ hne

end Banach2

section Sub

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **G3** relative to a closed commutative subalgebra `Z` of a (possibly noncommutative)
Banach algebra `A` (apply with `Z` = the centre): the one-parameter group lies in `Z`, the
characters live on `Z`, and `p`, `n` are found in `Z`. -/
theorem g3_sub (Z : Subalgebra ℂ A) (hZc : IsClosed (Z : Set A))
    (hcomm : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (U : ℝ → A) (hUZ : ∀ t, U t ∈ Z) (hU0 : U 0 = 1) (hUadd : ∀ s t : ℝ, U (s + t) = U s * U t)
    (C : ℝ) (D : ℕ) (hg : ∀ t : ℝ, ‖U t‖ ≤ C * (1 + |t|) ^ D)
    (φ₁ φ₂ : Z →ₐ[ℂ] ℂ) (l₁ l₂ : ℂ)
    (h1 : ∀ t : ℝ, φ₁ ⟨U t, hUZ t⟩ = Complex.exp ((t : ℂ) * l₁ * Complex.I))
    (h2 : ∀ t : ℝ, φ₂ ⟨U t, hUZ t⟩ = Complex.exp ((t : ℂ) * l₂ * Complex.I)) (hne : l₁ ≠ l₂) :
    ∃ p n : Z, (p : A) * (n : A) = 0 ∧ φ₁ p = 1 ∧ φ₂ n = 1 := by
  letI : NormedCommRing Z :=
    { (inferInstance : NormedRing Z) with
      mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  obtain ⟨p, n, hpn, hp, hn⟩ := g3_of_group (B := Z) (fun t => ⟨U t, hUZ t⟩)
    (Subtype.ext hU0) (fun s t => Subtype.ext (hUadd s t)) C D hg φ₁ φ₂ l₁ l₂ h1 h2 hne
  exact ⟨p, n, by simpa using congrArg Subtype.val hpn, hp, hn⟩

end Sub

end MO104559G

/-! # MERGE M1: S3b (from mo-104559-c2.s3b.lean, without its import line) -/


/-!
SLICE S3 of mo-104559-c2: group-free linear algebra for the local theorem (A4).
Namespace MO104559L.  Every statement in this file is fully proved.
-/

namespace MO104559L

/-- auxiliary form of the null vector lemma (induction on the dimension of the invariant subspace). -/
theorem null_aux {W : Type*} [AddCommGroup W] [Module ℂ W] (N : Submodule ℂ (Module.End ℂ W))
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (hnil : ∀ x ∈ N, IsNilpotent x) :
    ∀ d : ℕ, ∀ Y : Submodule ℂ W, FiniteDimensional ℂ Y → Module.finrank ℂ Y = d → Y ≠ ⊥ →
      (∀ x ∈ N, ∀ w ∈ Y, x w ∈ Y) → ∃ w ∈ Y, w ≠ 0 ∧ ∀ x ∈ N, x w = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro Y hfin hd hY hinv
    obtain ⟨w0, hw0Y, hw0⟩ := (Submodule.ne_bot_iff Y).1 hY
    by_cases hall : ∀ x ∈ N, x w0 = 0
    · exact ⟨w0, hw0Y, hw0, hall⟩
    · obtain ⟨x0, hx0⟩ := not_forall.1 hall
      obtain ⟨hx0N, hx0⟩ := Classical.not_imp.1 hx0
      let ev : Module.End ℂ W →ₗ[ℂ] W := LinearMap.applyₗ w0
      have hev : ∀ x : Module.End ℂ W, ev x = x w0 := fun x => rfl
      let Y' : Submodule ℂ W := N.map ev
      have hY'Y : Y' ≤ Y := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hv
        rw [hev]
        exact hinv x hx w0 hw0Y
      have hw0Y' : w0 ∉ Y' := by
        intro hv
        obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hv
        have hxw : x w0 = w0 := by rw [← hev]; exact hxe
        obtain ⟨k, hk⟩ := hnil x hx
        have hpow : ∀ j : ℕ, (x ^ j) w0 = w0 := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ]
            show (x ^ j) (x w0) = w0
            rw [hxw, ihj]
        have h0 := hpow k
        rw [hk] at h0
        exact hw0 (by simpa using h0.symm)
      have hlt : Y' < Y := lt_of_le_of_ne hY'Y (fun h => hw0Y' (h ▸ hw0Y))
      have hY'ne : Y' ≠ ⊥ := by
        intro h
        have hmem : x0 w0 ∈ Y' := Submodule.mem_map.2 ⟨x0, hx0N, rfl⟩
        rw [h] at hmem
        exact hx0 ((Submodule.mem_bot ℂ).1 hmem)
      have := hfin
      have hfin' : FiniteDimensional ℂ Y' := Submodule.finiteDimensional_of_le hY'Y
      have hd' : Module.finrank ℂ Y' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨w, hwY', hw, hwN⟩ := ih _ hd' Y' hfin' rfl hY'ne (by
        intro y hy v hv
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hv
        exact Submodule.mem_map.2 ⟨y * x, hmul y hy x hx, rfl⟩)
      exact ⟨w, hY'Y hwY', hw, hwN⟩

/-- S3.2 NULL VECTOR LEMMA: a linear space of nilpotent operators closed under composition kills a
nonzero vector of every nonzero finite-dimensional invariant subspace. -/
theorem exists_null_vector {W : Type*} [AddCommGroup W] [Module ℂ W]
    (N : Submodule ℂ (Module.End ℂ W))
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (hnil : ∀ x ∈ N, IsNilpotent x) (Y : Submodule ℂ W)
    [hfin : FiniteDimensional ℂ Y] (hY : Y ≠ ⊥) (hinv : ∀ x ∈ N, ∀ w ∈ Y, x w ∈ Y) :
    ∃ w ∈ Y, w ≠ 0 ∧ ∀ x ∈ N, x w = 0 :=
  null_aux N hmul hnil _ Y hfin rfl hY hinv

/-- S3.1: an endomorphism of a finite-dimensional complex space all of whose positive powers have
trace zero is nilpotent (minimal polynomial `X^k q`, `q(0) ≠ 0`; the spectral projection onto
`ker q(f)` is a polynomial in `f` without constant term, so its trace, which is its rank, is 0). -/
theorem isNilpotent_of_trace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (h : ∀ m : ℕ, 1 ≤ m → LinearMap.trace ℂ V (f ^ m) = 0) : IsNilpotent f := by
  classical
  rcases subsingleton_or_nontrivial (Module.End ℂ V) with hsub | hnt
  · exact ⟨1, Subsingleton.elim _ _⟩
  have key : ∀ g : Polynomial ℂ,
      LinearMap.trace ℂ V (Polynomial.aeval f (g * Polynomial.X)) = 0 := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      have h1 : Polynomial.aeval f (Polynomial.monomial n a * Polynomial.X) = a • f ^ (n + 1) := by
        rw [Polynomial.monomial_mul_X, Polynomial.aeval_monomial, Algebra.smul_def]
      rw [h1, map_smul, h (n + 1) (Nat.le_add_left 1 n), smul_zero]
  have hp0 : minpoly ℂ f ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℂ f)
  obtain ⟨q, hq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly ℂ f) hp0 0
  rw [Polynomial.C_0, sub_zero] at hq hndvd
  generalize Polynomial.rootMultiplicity 0 (minpoly ℂ f) = k at hq
  have hcop : IsCoprime (Polynomial.X ^ (k + 1) : Polynomial ℂ) q :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hndvd).pow_left
  obtain ⟨a, b, hab⟩ := hcop
  have hXp : Polynomial.aeval f (Polynomial.X ^ (k + 1) * q) = 0 := by
    have e : (Polynomial.X ^ (k + 1) * q : Polynomial ℂ) = Polynomial.X * minpoly ℂ f := by
      rw [hq]; ring
    rw [e, map_mul, minpoly.aeval, mul_zero]
  obtain ⟨P, hPdef⟩ : ∃ P : Module.End ℂ V, P = Polynomial.aeval f (a * Polynomial.X ^ (k + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P' : Module.End ℂ V, P' = Polynomial.aeval f (b * q) := ⟨_, rfl⟩
  have hsum : P + P' = 1 := by rw [hPdef, hP'def, ← map_add, hab, map_one]
  have hPP' : P * P' = 0 := by
    rw [hPdef, hP'def, ← map_mul]
    have e : (a * Polynomial.X ^ (k + 1) * (b * q) : Polynomial ℂ)
        = a * b * (Polynomial.X ^ (k + 1) * q) := by ring
    rw [e, map_mul, hXp, mul_zero]
  have hidem : P * P = P := by
    calc P * P = P * (P + P') - P * P' := by rw [mul_add]; abel
      _ = P := by rw [hsum, hPP', mul_one, sub_zero]
  have htr : LinearMap.trace ℂ V P = 0 := by
    have e : (a * Polynomial.X ^ (k + 1) : Polynomial ℂ) = (a * Polynomial.X ^ k) * Polynomial.X := by
      ring
    rw [hPdef, e]
    exact key _
  have hproj : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun x => LinearMap.mem_range_self P x, by
      rintro x ⟨y, rfl⟩
      show (P * P) y = P y
      rw [hidem]⟩
  have hfr : (Module.finrank ℂ (LinearMap.range P) : ℂ) = 0 := by rw [← hproj.trace, htr]
  have hP0 : P = 0 := by
    have h0 : Module.finrank ℂ (LinearMap.range P) = 0 := by exact_mod_cast hfr
    have hbot : LinearMap.range P = ⊥ :=
      (Submodule.finrank_eq_zero (R := ℂ) (S := LinearMap.range P)).1 h0
    apply LinearMap.ext
    intro x
    have hx : P x ∈ LinearMap.range P := LinearMap.mem_range_self P x
    rw [hbot] at hx
    exact (Submodule.mem_bot ℂ).1 hx
  have hP'1 : P' = 1 := by rw [hP0, zero_add] at hsum; exact hsum
  refine ⟨k + 1, ?_⟩
  have e1 : f ^ (k + 1) = Polynomial.aeval f (Polynomial.X ^ (k + 1) : Polynomial ℂ) * P' := by
    rw [hP'1, mul_one, map_pow, Polynomial.aeval_X]
  rw [e1, hP'def, ← map_mul]
  have e : (Polynomial.X ^ (k + 1) * (b * q) : Polynomial ℂ)
      = b * (Polynomial.X ^ (k + 1) * q) := by ring
  rw [e, map_mul, hXp, mul_zero]

/-! ### SLICE S3b: the abstract local theorem (steps (T), (V), (K)) -/

/-- left multiplication by `x ∈ N` as an endomorphism of the multiplicatively closed space `N`. -/
noncomputable def lmulN {W : Type*} [AddCommGroup W] [Module ℂ W] (N : Submodule ℂ (Module.End ℂ W))
    (hmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) (x : Module.End ℂ W) (hx : x ∈ N) : N →ₗ[ℂ] N where
  toFun y := ⟨x * y.1, hmul x hx y.1 y.2⟩
  map_add' y z := Subtype.ext (mul_add x y.1 z.1)
  map_smul' c y := Subtype.ext (mul_smul_comm c x y.1)

/-- the map `y ↦ u * y * u'` as an endomorphism of `N`. -/
noncomputable def conjN {W : Type*} [AddCommGroup W] [Module ℂ W] (N : Submodule ℂ (Module.End ℂ W))
    (u u' : Module.End ℂ W) (h : ∀ x ∈ N, u * x * u' ∈ N) : N →ₗ[ℂ] N where
  toFun y := ⟨u * y.1 * u', h y.1 y.2⟩
  map_add' y z := Subtype.ext (by
    show u * (y.1 + z.1) * u' = u * y.1 * u' + u * z.1 * u'
    rw [mul_add, add_mul])
  map_smul' c y := Subtype.ext (by
    show u * (c • y.1) * u' = c • (u * y.1 * u')
    rw [mul_smul_comm, smul_mul_assoc])

/-- S3.3 THE ABSTRACT LOCAL THEOREM (steps (T), (V), (K)).  `N` is a finite-dimensional space of
operators closed under composition and under the conjugations by finitely many invertible `U i`,
on which the "transfer" `x ↦ ∑ i, U i * x * U' i` vanishes; if the common kernel of `N` is stable
under an irreducible set `A` of operators, then `N = 0`. -/
theorem local_abstract {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} [Fintype ι]
    [Nonempty ι] (A : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (N : Submodule ℂ (Module.End ℂ W)) [FiniteDimensional ℂ N]
    (hNmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hNc : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hN0 : ∀ x ∈ N, ∑ i, U i * x * U' i = 0)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hK : ∀ a ∈ A, ∀ w : W, (∀ x ∈ N, x w = 0) → ∀ x ∈ N, x (a w) = 0) : ∀ x ∈ N, x = 0 := by
  classical
  -- (T) the trace of left multiplication on `N` vanishes
  have hconj : ∀ i, ∀ x (hx : x ∈ N),
      lmulN N hNmul (U i * x * U' i) (hNc i x hx)
        = conjN N (U i) (U' i) (hNc i)
            * (lmulN N hNmul x hx * conjN N (U' i) (U i) (hNc' i)) := by
    intro i x hx
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    show U i * x * U' i * y.1 = U i * (x * (U' i * y.1 * U i)) * U' i
    calc U i * x * U' i * y.1 = U i * x * U' i * y.1 * (U i * U' i) := by rw [hU i, mul_one]
      _ = U i * (x * (U' i * y.1 * U i)) * U' i := by simp only [mul_assoc]
  have hcc : ∀ i, conjN N (U' i) (U i) (hNc' i) * conjN N (U i) (U' i) (hNc i) = 1 := by
    intro i
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    show U' i * (U i * y.1 * U' i) * U i = y.1
    calc U' i * (U i * y.1 * U' i) * U i = (U' i * U i) * y.1 * (U' i * U i) := by
          simp only [mul_assoc]
      _ = y.1 := by rw [hU' i, one_mul, mul_one]
  have htr_conj : ∀ i, ∀ x (hx : x ∈ N),
      LinearMap.trace ℂ N (lmulN N hNmul (U i * x * U' i) (hNc i x hx))
        = LinearMap.trace ℂ N (lmulN N hNmul x hx) := by
    intro i x hx
    rw [hconj i x hx, LinearMap.trace_mul_comm ℂ, mul_assoc, hcc i, mul_one]
  have hsum : ∀ x (hx : x ∈ N),
      (∑ i, lmulN N hNmul (U i * x * U' i) (hNc i x hx)) = 0 := by
    intro x hx
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [LinearMap.sum_apply, Submodule.coe_sum]
    show ∑ i, U i * x * U' i * y.1 = 0
    rw [← Finset.sum_mul, hN0 x hx, zero_mul]
  have htr0 : ∀ x (hx : x ∈ N), LinearMap.trace ℂ N (lmulN N hNmul x hx) = 0 := by
    intro x hx
    have h3 : LinearMap.trace ℂ N (∑ i : ι, lmulN N hNmul (U i * x * U' i) (hNc i x hx)) = 0 := by
      rw [hsum x hx, map_zero]
    rw [map_sum, Finset.sum_congr rfl (fun i _ => htr_conj i x hx), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (Nat.cast_eq_zero.1 h) Fintype.card_ne_zero
    · exact h
  have hpow : ∀ x (_ : x ∈ N) (m : ℕ), x ^ (m + 1) ∈ N := by
    intro x hx m
    induction m with
    | zero => rw [zero_add, pow_one]; exact hx
    | succ m ih => rw [pow_succ]; exact hNmul _ ih x hx
  have hval : ∀ x (hx : x ∈ N) (m : ℕ) (y : N),
      ((lmulN N hNmul x hx ^ m) y).1 = x ^ m * y.1 := by
    intro x hx m
    induction m with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      rw [pow_succ]
      show ((lmulN N hNmul x hx ^ m) ((lmulN N hNmul x hx) y)).1 = x ^ (m + 1) * y.1
      rw [ih, pow_succ, mul_assoc]
      rfl
  have hnil : ∀ x ∈ N, IsNilpotent x := by
    intro x hx
    have hL : IsNilpotent (lmulN N hNmul x hx) := by
      apply isNilpotent_of_trace_pow
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e : lmulN N hNmul x hx ^ (k + 1) = lmulN N hNmul (x ^ (k + 1)) (hpow x hx k) := by
        apply LinearMap.ext
        intro y
        apply Subtype.ext
        rw [hval x hx (k + 1) y]
        rfl
      rw [e]
      exact htr0 _ _
    obtain ⟨k, hk⟩ := hL
    refine ⟨k + 1, ?_⟩
    have h1 := hval x hx k ⟨x, hx⟩
    rw [hk] at h1
    rw [pow_succ]
    exact h1.symm
  -- (V) a common null vector, (K) its span under `A` is everything
  intro x hx
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · apply LinearMap.ext
    intro w
    exact Subsingleton.elim _ _
  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
  let ev : Module.End ℂ W →ₗ[ℂ] W := LinearMap.applyₗ w0
  have hYne : (N.map ev ⊔ Submodule.span ℂ ({w0} : Set W)) ≠ ⊥ := by
    intro h
    have hmem : w0 ∈ N.map ev ⊔ Submodule.span ℂ ({w0} : Set W) :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self w0)
    rw [h] at hmem
    exact hw0 ((Submodule.mem_bot ℂ).1 hmem)
  have hYinv : ∀ y ∈ N, ∀ w ∈ N.map ev ⊔ Submodule.span ℂ ({w0} : Set W),
      y w ∈ N.map ev ⊔ Submodule.span ℂ ({w0} : Set W) := by
    intro y hy w hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
    apply Submodule.mem_sup_left
    rw [map_add, map_smul]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.mem_map.2 ⟨y * z, hNmul y hy z hz, rfl⟩
    · exact Submodule.smul_mem _ c (Submodule.mem_map.2 ⟨y, hy, rfl⟩)
  obtain ⟨w, -, hw, hwN⟩ := exists_null_vector N hNmul hnil
    (N.map ev ⊔ Submodule.span ℂ ({w0} : Set W)) hYne hYinv
  let K : Submodule ℂ W :=
    { carrier := {v | ∀ y ∈ N, y v = 0}
      add_mem' := fun {a b} ha hb y hy => by rw [map_add, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => map_zero y
      smul_mem' := fun c a ha y hy => by rw [map_smul, ha y hy, smul_zero] }
  have hKA : ∀ a ∈ A, ∀ v ∈ K, a v ∈ K := fun a ha v hv => hK a ha v hv
  rcases hirr K hKA with hbot | htop
  · have hwK : w ∈ K := hwN
    rw [hbot] at hwK
    exact absurd ((Submodule.mem_bot ℂ).1 hwK) hw
  · apply LinearMap.ext
    intro v
    have hv : v ∈ K := by rw [htop]; exact Submodule.mem_top
    exact hv x hx

/-! ### SLICE S3b, part 2: abstract pieces of F4' (finite-dimensionality of `N`) -/

/-- S3.4a (Schur): the space of intertwiners between two irreducible families of operators, the
second one with scalar commutant, is finite-dimensional (it is at most one-dimensional). -/
theorem finiteDimensional_intertwiner {S V : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup V] [Module ℂ V] (R : Set (Module.End ℂ S × Module.End ℂ V))
    (hS : ∀ S' : Submodule ℂ S, (∀ p ∈ R, ∀ s ∈ S', p.1 s ∈ S') → S' = ⊥ ∨ S' = ⊤)
    (hV : ∀ V' : Submodule ℂ V, (∀ p ∈ R, ∀ v ∈ V', p.2 v ∈ V') → V' = ⊥ ∨ V' = ⊤)
    (hsch : ∀ T : Module.End ℂ V, (∀ p ∈ R, T * p.2 = p.2 * T) → ∃ c : ℂ, T = c • 1)
    (I : Submodule ℂ (S →ₗ[ℂ] V)) (hI : ∀ φ ∈ I, ∀ p ∈ R, ∀ s : S, φ (p.1 s) = p.2 (φ s)) :
    FiniteDimensional ℂ I := by
  classical
  by_cases hbot : I = ⊥
  · rw [hbot]
    infer_instance
  obtain ⟨φ0, hφ0I, hφ0⟩ := (Submodule.ne_bot_iff I).1 hbot
  have hker : LinearMap.ker φ0 = ⊥ := by
    rcases hS (LinearMap.ker φ0) (fun p hp s hs => by
      rw [LinearMap.mem_ker] at hs ⊢
      rw [hI φ0 hφ0I p hp s, hs, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hφ0
  have hrange : LinearMap.range φ0 = ⊤ := by
    rcases hV (LinearMap.range φ0) (fun p hp v hv => by
      obtain ⟨s, rfl⟩ := hv
      exact ⟨p.1 s, hI φ0 hφ0I p hp s⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) hφ0
    · exact h
  let e : S ≃ₗ[ℂ] V := LinearEquiv.ofBijective φ0
    ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩
  have he : ∀ s, e s = φ0 s := fun s => rfl
  have hle : I ≤ Submodule.span ℂ {φ0} := by
    intro φ hφ
    obtain ⟨c, hc⟩ := hsch (φ ∘ₗ (e.symm : V →ₗ[ℂ] S)) (by
      intro p hp
      apply LinearMap.ext
      intro v
      obtain ⟨s, rfl⟩ := e.surjective v
      show φ (e.symm (p.2 (e s))) = p.2 (φ (e.symm (e s)))
      rw [e.symm_apply_apply, he s, ← hI φ0 hφ0I p hp s, ← he (p.1 s), e.symm_apply_apply,
        hI φ hφ p hp s])
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro s
    have h1 : φ (e.symm (e s)) = c • e s := LinearMap.congr_fun hc (e s)
    rw [e.symm_apply_apply] at h1
    rw [h1]
    rfl
  exact Submodule.finiteDimensional_of_le hle

/-- S3.4b: a space of operators that embeds (jointly) into finitely many finite-dimensional
spaces is finite-dimensional. -/
theorem finite_of_injective_family {W : Type*} [AddCommGroup W] [Module ℂ W]
    (N : Submodule ℂ (Module.End ℂ W)) {κ : Type*} [Finite κ] {V : κ → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] (F : ∀ k, Module.End ℂ W →ₗ[ℂ] V k)
    (H : ∀ k, Submodule ℂ (V k)) [∀ k, FiniteDimensional ℂ (H k)]
    (hF : ∀ k, ∀ x ∈ N, F k x ∈ H k) (hinj : ∀ x ∈ N, (∀ k, F k x = 0) → x = 0) :
    FiniteDimensional ℂ N := by
  let Φ : N →ₗ[ℂ] (∀ k, H k) :=
    LinearMap.pi (fun k =>
      LinearMap.codRestrict (H k) ((F k).comp N.subtype) (fun x => hF k x.1 x.2))
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 : x.1 = 0 :=
      hinj x.1 x.2 (fun k => congrArg (fun f : ∀ k, H k => (f k).1) hx)
    exact Subtype.ext h0
  exact Module.Finite.of_injective Φ hΦ

/-- S3.4c: finitely many maximal invariant subspaces with zero intersection produce a simple
invariant subspace (an intersection with the maximal number of factors that is still nonzero). -/
theorem exists_simple_sub {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W] {ι : Type*}
    [Finite ι] (B : Set (Module.End ℂ W)) (Mf : ι → Submodule ℂ W)
    (hinv : ∀ i, ∀ b ∈ B, ∀ w ∈ Mf i, b w ∈ Mf i)
    (hmax : ∀ i, ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → Mf i ≤ M' →
      M' = Mf i ∨ M' = ⊤)
    (hinf : ∀ w : W, (∀ i, w ∈ Mf i) → w = 0) :
    ∃ S : Submodule ℂ W, S ≠ ⊥ ∧ (∀ b ∈ B, ∀ w ∈ S, b w ∈ S) ∧
      ∀ S' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ S', b w ∈ S') → S' ≤ S → S' = ⊥ ∨ S' = S := by
  classical
  have := Fintype.ofFinite ι
  have hmemS : ∀ (I : Finset ι) (w : W), w ∈ (⨅ i ∈ I, Mf i) ↔ ∀ i ∈ I, w ∈ Mf i := by
    intro I w
    simp only [Submodule.mem_iInf]
  have hP0 : (⨅ i ∈ (∅ : Finset ι), Mf i) ≠ ⊥ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro h
    have hmem : w ∈ (⨅ i ∈ (∅ : Finset ι), Mf i) :=
      (hmemS ∅ w).2 (fun i hi => by simp at hi)
    rw [h] at hmem
    exact hw ((Submodule.mem_bot ℂ).1 hmem)
  obtain ⟨I, hI, hmaxI⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun I : Finset ι => (⨅ i ∈ I, Mf i) ≠ ⊥)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have hIne : (⨅ i ∈ I, Mf i) ≠ ⊥ := (Finset.mem_filter.1 hI).2
  have hex : ∃ j, j ∉ I := by
    by_contra hall
    have hall' : ∀ i, i ∈ I := fun i => Classical.byContradiction (fun hi => hall ⟨i, hi⟩)
    obtain ⟨w, hwS, hw⟩ := (Submodule.ne_bot_iff _).1 hIne
    exact hw (hinf w (fun i => (hmemS I w).1 hwS i (hall' i)))
  obtain ⟨j, hj⟩ := hex
  have hSj : ∀ w, w ∈ (⨅ i ∈ I, Mf i) → w ∈ Mf j → w = 0 := by
    intro w hwS hwj
    by_contra hw
    have hne : (⨅ i ∈ insert j I, Mf i) ≠ ⊥ := by
      intro h
      have hmem : w ∈ (⨅ i ∈ insert j I, Mf i) := (hmemS _ w).2 (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hwj
        · exact (hmemS I w).1 hwS i hi)
      rw [h] at hmem
      exact hw ((Submodule.mem_bot ℂ).1 hmem)
    have hle := hmaxI (insert j I) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    have hcard : (insert j I).card = I.card + 1 := by simp [hj]
    omega
  refine ⟨⨅ i ∈ I, Mf i, hIne, ?_, ?_⟩
  · intro b hb w hw
    exact (hmemS I _).2 (fun i hi => hinv i b hb w ((hmemS I w).1 hw i hi))
  · intro S' hS'B hS'le
    by_cases hS'bot : S' = ⊥
    · exact Or.inl hS'bot
    right
    apply le_antisymm hS'le
    have hsupinv : ∀ b ∈ B, ∀ w ∈ S' ⊔ Mf j, b w ∈ S' ⊔ Mf j := by
      intro b hb w hw
      obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hS'B b hb a ha))
        (Submodule.mem_sup_right (hinv j b hb m hm))
    rcases hmax j (S' ⊔ Mf j) hsupinv le_sup_right with h | h
    · exfalso
      obtain ⟨w, hwS', hw⟩ := (Submodule.ne_bot_iff _).1 hS'bot
      have hwj : w ∈ S' ⊔ Mf j := Submodule.mem_sup_left hwS'
      rw [h] at hwj
      exact hw (hSj w (hS'le hwS') hwj)
    · intro s hs
      have hs' : s ∈ S' ⊔ Mf j := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, ha, m, hm, rfl⟩ := Submodule.mem_sup.1 hs'
      have hmS : m ∈ (⨅ i ∈ I, Mf i) := by
        have h2 := Submodule.sub_mem _ hs (hS'le ha)
        rwa [add_sub_cancel_left] at h2
      rw [hSj m hmS hm, add_zero]
      exact ha

end MO104559L

/-! # SLICE S5d : G4 = assembly of `HSep` (and G1 = reduction to a good `h`) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the closed commutative subalgebra of central multipliers of `ℓ¹(G)`: the operators commuting
with all right convolutions and with all left translations. -/
noncomputable def Zc (G : Type) [Group G] : Subalgebra ℂ (E1 G →L[ℂ] E1 G) :=
  Subalgebra.centralizer ℂ
    ({T | ∃ g : G → ℂ, ∃ hg : InL1 g, T = convR hg} ∪ {T | ∃ y : G, T = convL (inL1_delta y)})

theorem mem_Zc_iff {T : E1 G →L[ℂ] E1 G} : T ∈ Zc G ↔
    (∀ (g : G → ℂ) (hg : InL1 g), convR hg * T = T * convR hg) ∧
      (∀ y : G, convL (inL1_delta y) * T = T * convL (inL1_delta y)) := by
  unfold Zc
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨fun g hg => h _ (Or.inl ⟨g, hg, rfl⟩), fun y => h _ (Or.inr ⟨y, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ S (⟨g, hg, rfl⟩ | ⟨y, rfl⟩)
    · exact h1 g hg
    · exact h2 y

theorem Zc_apply {T : E1 G →L[ℂ] E1 G} (hT : T ∈ Zc G) (f : E1 G) :
    ⇑(T f) = conv ⇑(T (dE G)) ⇑f := by
  have h1 := (mem_Zc_iff.1 hT).1 ⇑f (inL1_coe f)
  have h2 : convR (inL1_coe f) (dE G) = f := lp.ext (conv_delta_one_left ⇑f)
  have h3 : ⇑(convR (inL1_coe f) (T (dE G))) = ⇑(T (convR (inL1_coe f) (dE G))) :=
    congrArg (fun S : E1 G →L[ℂ] E1 G => (⇑(S (dE G)) : G → ℂ)) h1
  rw [h2] at h3
  exact h3.symm

theorem Zc_central {T : E1 G →L[ℂ] E1 G} (hT : T ∈ Zc G) : Central ⇑(T (dE G)) := by
  refine ⟨inL1_coe _, fun x y => ?_⟩
  have h1 := (mem_Zc_iff.1 hT).2 y⁻¹
  have h3 : conv (delta y⁻¹) ⇑(T (dE G)) = ⇑(T (convL (inL1_delta y⁻¹) (dE G))) :=
    congrArg (fun S : E1 G →L[ℂ] E1 G => (⇑(S (dE G)) : G → ℂ)) h1
  have h6 : ⇑(T (convL (inL1_delta y⁻¹) (dE G))) = conv ⇑(T (dE G)) (delta y⁻¹) :=
    (Zc_apply hT _).trans (congrArg (conv ⇑(T (dE G))) (conv_delta_one_right (delta y⁻¹)))
  have h4 := congrFun (h3.trans h6) (x * y⁻¹)
  rw [conv_delta_left, conv_delta_right] at h4
  have e1 : y⁻¹⁻¹ * (x * y⁻¹) = y * x * y⁻¹ := by group
  have e2 : x * y⁻¹ * y⁻¹⁻¹ = x := by group
  rw [e1, e2] at h4
  exact h4

theorem Zc_eq_convR {T : E1 G →L[ℂ] E1 G} (hT : T ∈ Zc G) : T = convR (Zc_central hT).1 := by
  refine ContinuousLinearMap.ext fun f => lp.ext ?_
  rw [Zc_apply hT f]
  exact central_comm (Zc_central hT) ⇑f

theorem Zc_comm : ∀ x ∈ Zc G, ∀ y ∈ Zc G, x * y = y * x := by
  intro x hx y hy
  have h := (mem_Zc_iff.1 hy).1 _ (Zc_central hx).1
  rw [← Zc_eq_convR hx] at h
  exact h

theorem convL_mem_Zc {z : G → ℂ} (hz : Central z) : convL hz.1 ∈ Zc G := by
  rw [mem_Zc_iff]
  constructor
  · intro g hg
    refine ContinuousLinearMap.ext fun f => lp.ext ?_
    show conv (conv z ⇑f) g = conv z (conv ⇑f g)
    exact conv_assoc hz.1 (inL1_coe f) hg
  · intro y
    refine ContinuousLinearMap.ext fun f => lp.ext ?_
    show conv (delta y) (conv z ⇑f) = conv z (conv (delta y) ⇑f)
    rw [← conv_assoc (inL1_delta y) hz.1 (inL1_coe f), ← central_comm hz (delta y),
      conv_assoc hz.1 (inL1_delta y) (inL1_coe f)]

theorem isClosed_Zc : IsClosed (Zc G : Set (E1 G →L[ℂ] E1 G)) :=
  Set.isClosed_centralizer _

/-- a raw central character (as in `HChar`) as an algebra homomorphism on `Zc G`. -/
noncomputable def charZ (φ : (G → ℂ) → ℂ) (h1 : φ (delta 1) = 1)
    (hmul : ∀ z w, Central z → Central w → φ (z + w) = φ z + φ w ∧ φ (conv z w) = φ z * φ w)
    (hsm : ∀ (c : ℂ) z, Central z → φ (c • z) = c * φ z) : Zc G →ₐ[ℂ] ℂ where
  toFun T := φ ⇑(T.1 (dE G))
  map_one' := h1
  map_mul' T S := by
    show φ ⇑(T.1 (S.1 (dE G))) = _
    rw [Zc_apply T.2]
    exact (hmul _ _ (Zc_central T.2) (Zc_central S.2)).2
  map_zero' := by
    show φ (0 : G → ℂ) = 0
    have := hsm 0 (delta 1) central_delta_one
    rwa [zero_smul, zero_mul] at this
  map_add' T S := (hmul _ _ (Zc_central T.2) (Zc_central S.2)).1
  commutes' c := by
    show φ (c • delta 1) = c
    rw [hsm c _ central_delta_one, h1, mul_one]

theorem charZ_apply (φ : (G → ℂ) → ℂ) (h1 : φ (delta 1) = 1)
    (hmul : ∀ z w, Central z → Central w → φ (z + w) = φ z + φ w ∧ φ (conv z w) = φ z * φ w)
    (hsm : ∀ (c : ℂ) z, Central z → φ (c • z) = c * φ z) (T : Zc G) :
    charZ φ h1 hmul hsm T = φ ⇑(T.1 (dE G)) := rfl

/-- characters of `Zc G` on the one-parameter group `exp(i t L_h)`. -/
theorem char_Uop {h : G → ℂ} (hc : Central h) (hUZ : ∀ t, Uop hc.1 t ∈ Zc G)
    (χ : Zc G →ₐ[ℂ] ℂ) (t : ℝ) :
    χ ⟨Uop hc.1 t, hUZ t⟩
      = Complex.exp ((t : ℂ) * χ ⟨convL hc.1, convL_mem_Zc hc⟩ * Complex.I) := by
  have : CompleteSpace (Zc G) := isClosed_Zc.completeSpace_coe
  have e1 : (⟨Uop hc.1 t, hUZ t⟩ : Zc G)
      = NormedSpace.exp (((t : ℂ) * Complex.I) • (⟨convL hc.1, convL_mem_Zc hc⟩ : Zc G)) := by
    apply Subtype.ext
    exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (Zc G).val continuous_subtype_val
      (((t : ℂ) * Complex.I) • (⟨convL hc.1, convL_mem_Zc hc⟩ : Zc G))
      ((NormedSpace.expSeries_radius_eq_top ℂ (Zc G)).symm ▸ edist_lt_top _ _)).symm
  rw [e1, NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) χ (map_continuous χ) _
    ((NormedSpace.expSeries_radius_eq_top ℂ (Zc G)).symm ▸ edist_lt_top _ _),
    map_smul, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  congr 1
  ring

/-- **G4**: separation of two primitive ideals whose central characters differ on a
finitely supported self-adjoint central element. -/
theorem hSep_good {P Q : Set (G → ℂ)} {φ ψ : (G → ℂ) → ℂ}
    (hφ1 : φ (delta 1) = 1)
    (hφm : ∀ z w, Central z → Central w → φ (z + w) = φ z + φ w ∧ φ (conv z w) = φ z * φ w)
    (hφs : ∀ (c : ℂ) z, Central z → φ (c • z) = c * φ z)
    (hφP : ∀ z, Central z → (z ∈ P ↔ φ z = 0))
    (hψ1 : ψ (delta 1) = 1)
    (hψm : ∀ z w, Central z → Central w → ψ (z + w) = ψ z + ψ w ∧ ψ (conv z w) = ψ z * ψ w)
    (hψs : ∀ (c : ℂ) z, Central z → ψ (c • z) = c * ψ z)
    (hψQ : ∀ z, Central z → (z ∈ Q ↔ ψ z = 0))
    {h : G → ℂ} (hfin : (Function.support h).Finite) (hc : Central h) (hsa : adj h = h)
    (hne : φ h ≠ ψ h) :
    ∃ z1 z2 : G → ℂ, Central z1 ∧ Central z2 ∧ z1 ∉ P ∧ z2 ∉ Q ∧ conv z1 z2 = 0 := by
  obtain ⟨C, D, hCD⟩ := dixmier_bound h hfin hc hsa
  have hUZ : ∀ t, Uop hc.1 t ∈ Zc G := fun t => by
    rw [Uop_eq_convL]; exact convL_mem_Zc (central_u hc t)
  have hval : ∀ (χ : (G → ℂ) → ℂ) (h1 : χ (delta 1) = 1)
      (hm : ∀ z w, Central z → Central w → χ (z + w) = χ z + χ w ∧ χ (conv z w) = χ z * χ w)
      (hs : ∀ (c : ℂ) z, Central z → χ (c • z) = c * χ z),
      charZ χ h1 hm hs ⟨convL hc.1, convL_mem_Zc hc⟩ = χ h := by
    intro χ h1 hm hs
    rw [charZ_apply]
    exact congrArg χ (conv_delta_one_right h)
  obtain ⟨p, n, hpn, hp, hn⟩ := MO104559G.g3_sub (Zc G) isClosed_Zc Zc_comm
    (fun t => Uop hc.1 t) hUZ (Uop_zero hc.1) (Uop_add hc.1) C D
    (fun t => (norm_Uop_le hc.1 t).trans (hCD t))
    (charZ φ hφ1 hφm hφs) (charZ ψ hψ1 hψm hψs) (φ h) (ψ h)
    (fun t => by rw [char_Uop hc hUZ, hval])
    (fun t => by rw [char_Uop hc hUZ, hval]) hne
  refine ⟨⇑(p.1 (dE G)), ⇑(n.1 (dE G)), Zc_central p.2, Zc_central n.2, ?_, ?_, ?_⟩
  · rw [hφP _ (Zc_central p.2)]
    intro h0
    rw [charZ_apply, h0] at hp
    exact zero_ne_one hp
  · rw [hψQ _ (Zc_central n.2)]
    intro h0
    rw [charZ_apply, h0] at hn
    exact zero_ne_one hn
  · have h3 : ⇑(p.1 (n.1 (dE G))) = (0 : G → ℂ) :=
      congrArg (fun S : E1 G →L[ℂ] E1 G => (⇑(S (dE G)) : G → ℂ)) hpn
    rw [← Zc_apply p.2]
    exact h3

/-! ### G1 : reduction to a finitely supported self-adjoint central element -/

theorem central_adj {z : G → ℂ} (hz : Central z) : Central (adj z) := by
  refine ⟨inL1_adj hz.1, fun x y => ?_⟩
  show (starRingEnd ℂ) (z (y * x * y⁻¹)⁻¹) = (starRingEnd ℂ) (z x⁻¹)
  rw [show (y * x * y⁻¹)⁻¹ = y * x⁻¹ * y⁻¹ by group, hz.2]

/-- G1(a): finitely supported central elements are dense in the centre (FC groups). -/
theorem exists_trunc (hfc : FC G) {z : G → ℂ} (hz : Central z) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : G → ℂ, Central z' ∧ (Function.support z').Finite ∧ ∑' x, ‖(z - z') x‖ < ε := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_tail (u := fun y => ‖z y‖) hz.1 hε
  obtain ⟨T, -, hTinv, hTF⟩ := exists_conjInvariant F
  have hFT : F ⊆ T := fun k hk => hTF k hk (mem_fcCentre.mpr (hfc k))
  have hz'0 : ∀ x, ‖(if x ∈ T then z x else 0 : ℂ)‖ ≤ ‖z x‖ := by
    intro x
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hz'1 : Summable (fun x => ‖(if x ∈ T then z x else 0 : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun x => norm_nonneg _) hz'0 hz.1
  refine ⟨fun x => if x ∈ T then z x else 0, ⟨hz'1, fun x y => ?_⟩, ?_, ?_⟩
  · by_cases hx : x ∈ T
    · have hy : y * x * y⁻¹ ∈ T := hTinv x hx y
      show (if y * x * y⁻¹ ∈ T then z (y * x * y⁻¹) else 0) = (if x ∈ T then z x else 0)
      rw [if_pos hx, if_pos hy]
      exact hz.2 x y
    · have hy : y * x * y⁻¹ ∉ T := by
        intro hy
        have h := hTinv _ hy y⁻¹
        rw [show y⁻¹ * (y * x * y⁻¹) * y⁻¹⁻¹ = x by group] at h
        exact hx h
      show (if y * x * y⁻¹ ∈ T then z (y * x * y⁻¹) else 0) = (if x ∈ T then z x else 0)
      rw [if_neg hx, if_neg hy]
  · refine T.finite_toSet.subset (fun x hx => ?_)
    by_contra hxT
    exact hx (if_neg hxT)
  · have e : ∀ x, ‖(z - fun x => if x ∈ T then z x else 0) x‖
        = ‖z x‖ - ‖(if x ∈ T then z x else 0 : ℂ)‖ := by
      intro x
      rw [Pi.sub_apply]
      by_cases hx : x ∈ T
      · simp [hx]
      · simp [hx]
    have h2 : ∑' x, ‖(if x ∈ T then z x else 0 : ℂ)‖ = ∑ x ∈ T, ‖z x‖ := by
      rw [tsum_eq_sum (s := T) (fun x hx => by rw [if_neg hx, norm_zero])]
      exact Finset.sum_congr rfl (fun x hx => by rw [if_pos hx])
    have h3 : ∑ y ∈ F, ‖z y‖ ≤ ∑ y ∈ T, ‖z y‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hFT (fun _ _ _ => norm_nonneg _)
    have h4 : ∑' x, ‖(z - fun x => if x ∈ T then z x else 0) x‖
        = ∑' x, ‖z x‖ - ∑ x ∈ T, ‖z x‖ := by
      rw [tsum_congr e, ← h2]
      exact Summable.tsum_sub hz.1 hz'1
    rw [h4]
    linarith

theorem adj_sa_add (z : G → ℂ) :
    adj ((1/2 : ℂ) • (z + adj z)) = (1/2 : ℂ) • (z + adj z) := by
  funext x
  show (starRingEnd ℂ) ((1/2 : ℂ) * (z x⁻¹ + (starRingEnd ℂ) (z x⁻¹⁻¹)))
    = (1/2 : ℂ) * (z x + (starRingEnd ℂ) (z x⁻¹))
  rw [inv_inv, map_mul, map_add, Complex.conj_conj]
  have h : (starRingEnd ℂ) (1/2 : ℂ) = 1/2 := by
    rw [Complex.conj_eq_iff_real]; exact ⟨1/2, by norm_num⟩
  rw [h]; ring

theorem adj_sa_sub (z : G → ℂ) :
    adj ((-(1/2) * Complex.I : ℂ) • (z - adj z)) = (-(1/2) * Complex.I : ℂ) • (z - adj z) := by
  funext x
  show (starRingEnd ℂ) ((-(1/2) * Complex.I : ℂ) * (z x⁻¹ - (starRingEnd ℂ) (z x⁻¹⁻¹)))
    = (-(1/2) * Complex.I : ℂ) * (z x - (starRingEnd ℂ) (z x⁻¹))
  rw [inv_inv, map_mul, map_sub, Complex.conj_conj]
  have h : (starRingEnd ℂ) (-(1/2) * Complex.I : ℂ) = (1/2) * Complex.I := by
    rw [map_mul, Complex.conj_I, map_neg]
    have h' : (starRingEnd ℂ) (1/2 : ℂ) = 1/2 := by
      rw [Complex.conj_eq_iff_real]; exact ⟨1/2, by norm_num⟩
    rw [h']; ring
  rw [h]; ring

theorem sa_decomp (z : G → ℂ) :
    z = (1/2 : ℂ) • (z + adj z) + Complex.I • ((-(1/2) * Complex.I : ℂ) • (z - adj z)) := by
  funext x
  show z x = (1/2 : ℂ) * (z x + adj z x)
    + Complex.I * ((-(1/2) * Complex.I : ℂ) * (z x - adj z x))
  linear_combination ((1/2 : ℂ) * (z x - adj z x)) * Complex.I_mul_I

theorem support_finite_of {z f : G → ℂ} (hfin : (Function.support z).Finite)
    (h : ∀ x, z x = 0 → z x⁻¹ = 0 → f x = 0) : (Function.support f).Finite := by
  refine (hfin.union (hfin.image (fun x => x⁻¹))).subset (fun x hx => ?_)
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  refine hx (h x ?_ ?_)
  · by_contra h0; exact hcon.1 h0
  · by_contra h0; exact hcon.2 ⟨x⁻¹, h0, inv_inv x⟩

/-- G1(b): a finitely supported central element on which two central characters differ can be
replaced by a self-adjoint one. -/
theorem exists_sa {φ ψ : (G → ℂ) → ℂ}
    (hφm : ∀ z w, Central z → Central w → φ (z + w) = φ z + φ w ∧ φ (conv z w) = φ z * φ w)
    (hφs : ∀ (c : ℂ) z, Central z → φ (c • z) = c * φ z)
    (hψm : ∀ z w, Central z → Central w → ψ (z + w) = ψ z + ψ w ∧ ψ (conv z w) = ψ z * ψ w)
    (hψs : ∀ (c : ℂ) z, Central z → ψ (c • z) = c * ψ z)
    {z : G → ℂ} (hz : Central z) (hfin : (Function.support z).Finite) (hne : φ z ≠ ψ z) :
    ∃ h : G → ℂ, (Function.support h).Finite ∧ Central h ∧ adj h = h ∧ φ h ≠ ψ h := by
  have ha : Central (adj z) := central_adj hz
  have c1 : Central ((1/2 : ℂ) • (z + adj z)) := central_smul _ (central_add hz ha)
  have c2 : Central ((-(1/2) * Complex.I : ℂ) • (z - adj z)) := central_smul _ (central_sub hz ha)
  have f1 : (Function.support ((1/2 : ℂ) • (z + adj z))).Finite :=
    support_finite_of hfin (fun x e1 e2 => by
      show (1/2 : ℂ) * (z x + (starRingEnd ℂ) (z x⁻¹)) = 0
      rw [e1, e2, map_zero, add_zero, mul_zero])
  have f2 : (Function.support ((-(1/2) * Complex.I : ℂ) • (z - adj z))).Finite :=
    support_finite_of hfin (fun x e1 e2 => by
      show (-(1/2) * Complex.I : ℂ) * (z x - (starRingEnd ℂ) (z x⁻¹)) = 0
      rw [e1, e2, map_zero, sub_zero, mul_zero])
  have eχ : ∀ χ : (G → ℂ) → ℂ,
      (∀ z w, Central z → Central w → χ (z + w) = χ z + χ w ∧ χ (conv z w) = χ z * χ w) →
      (∀ (c : ℂ) z, Central z → χ (c • z) = c * χ z) →
      χ z = χ ((1/2 : ℂ) • (z + adj z))
        + Complex.I * χ ((-(1/2) * Complex.I : ℂ) • (z - adj z)) := by
    intro χ hm hs
    have h := (hm _ _ c1 (central_smul Complex.I c2)).1
    rw [← sa_decomp z, hs _ _ c2] at h
    exact h
  by_cases e1 : φ ((1/2 : ℂ) • (z + adj z)) = ψ ((1/2 : ℂ) • (z + adj z))
  · refine ⟨_, f2, c2, adj_sa_sub z, fun e2 => hne ?_⟩
    rw [eχ φ hφm hφs, eχ ψ hψm hψs, e1, e2]
  · exact ⟨_, f1, c1, adj_sa_add z, e1⟩

/-- **G1 + G4**: `HSep` from the central characters. -/
theorem hSep_of (hCh : HChar G) : HSep G := by
  intro hfc P Q hP hQ hex
  obtain ⟨z, hzc, hzP, hzQ⟩ := hex
  obtain ⟨φ, hφ1, hφm, hφs, hφn, hφP⟩ := hCh P hP
  obtain ⟨ψ, hψ1, hψm, hψs, hψn, hψQ⟩ := hCh Q hQ
  have h0 : φ z = 0 := (hφP z hzc).1 hzP
  have h1 : ψ z ≠ 0 := fun h => hzQ ((hψQ z hzc).2 h)
  have hε : 0 < ‖ψ z‖ / 2 := half_pos (norm_pos_iff.2 h1)
  obtain ⟨z', hz'c, hz'fin, hz'ε⟩ := exists_trunc hfc hzc hε
  have hr : Central (z - z') := central_sub hzc hz'c
  have hφr : ‖φ (z - z')‖ < ‖ψ z‖ / 2 := lt_of_le_of_lt (hφn _ hr) hz'ε
  have hψr : ‖ψ (z - z')‖ < ‖ψ z‖ / 2 := lt_of_le_of_lt (hψn _ hr) hz'ε
  have ez : z = z' + (z - z') := by abel
  have eφ : φ z = φ z' + φ (z - z') := by
    have h := (hφm z' (z - z') hz'c hr).1
    rwa [← ez] at h
  have eψ : ψ z = ψ z' + ψ (z - z') := by
    have h := (hψm z' (z - z') hz'c hr).1
    rwa [← ez] at h
  have hne : φ z' ≠ ψ z' := by
    intro heq
    have e2 : φ z' = - φ (z - z') := by
      rw [h0] at eφ
      exact eq_neg_of_add_eq_zero_left eφ.symm
    have e3 : ψ z = ψ (z - z') - φ (z - z') := by
      rw [eψ, ← heq, e2]; ring
    have h4 := norm_sub_le (ψ (z - z')) (φ (z - z'))
    rw [← e3] at h4
    linarith
  obtain ⟨h, hfin, hc, hsa, hne'⟩ := exists_sa hφm hφs hψm hψs hz'c hz'fin hne
  exact hSep_good hφ1 hφm hφs hφP hψ1 hψm hψs hψQ hfin hc hsa hne'

/-- **(r)**: the interface hypothesis `HSep` holds for every group. -/
theorem hSep : HSep G := hSep_of hChar

end MO104559

/-! # MERGE M3: S4a new part (from mo-104559-c2.s4a.lean lines 4957-end) -/


/-! ## SLICE S4a : group side set-up for `HLocal` (the simple module `Wq`, the representation `rho`,
irreducibility, the `z_C` calculus and `hN0`) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the simple module `ℓ¹(G) / L`. -/
abbrev Wq {L : Set (G → ℂ)} (hL : ProperLeft L) : Type := E1 G ⧸ subE hL

theorem convL_subE {L : Set (G → ℂ)} (hL : ProperLeft L) {a : G → ℂ} (ha : InL1 a) :
    subE hL ≤ (subE hL).comap (convL ha).toLinearMap := by
  intro f hf
  show ⇑(convL ha f) ∈ L
  rw [convL_apply]
  exact hL.absorb a ha _ hf

/-- left convolution by `a` on the simple module. -/
noncomputable def rho {L : Set (G → ℂ)} (hL : ProperLeft L) {a : G → ℂ} (ha : InL1 a) :
    Module.End ℂ (Wq hL) :=
  (subE hL).mapQ (subE hL) (convL ha).toLinearMap (convL_subE hL ha)

theorem rho_mk {L : Set (G → ℂ)} (hL : ProperLeft L) {a : G → ℂ} (ha : InL1 a) (f : E1 G) :
    rho hL ha (Submodule.Quotient.mk f) = (Submodule.Quotient.mk (convL ha f) : Wq hL) := rfl

theorem rho_congr {L : Set (G → ℂ)} (hL : ProperLeft L) {a b : G → ℂ} (ha : InL1 a)
    (hb : InL1 b) (h : a = b) : rho hL ha = rho hL hb := by
  subst h; rfl

theorem rho_ext {L : Set (G → ℂ)} (hL : ProperLeft L) {S T : Module.End ℂ (Wq hL)}
    (h : ∀ f : E1 G, S (Submodule.Quotient.mk f) = T (Submodule.Quotient.mk f)) : S = T := by
  refine LinearMap.ext (fun w => ?_)
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (subE hL) w
  exact h f

theorem mk_congr {L : Set (G → ℂ)} (hL : ProperLeft L) {f g : E1 G}
    (h : (⇑f : G → ℂ) = ⇑g) :
    (Submodule.Quotient.mk f : Wq hL) = Submodule.Quotient.mk g := by
  rw [lp.ext h]

theorem rho_mul {L : Set (G → ℂ)} (hL : ProperLeft L) {a b : G → ℂ} (ha : InL1 a)
    (hb : InL1 b) : rho hL (inL1_conv ha hb) = rho hL ha * rho hL hb := by
  refine rho_ext hL (fun f => ?_)
  show (Submodule.Quotient.mk (convL (inL1_conv ha hb) f) : Wq hL)
    = Submodule.Quotient.mk (convL ha (convL hb f))
  exact mk_congr hL (conv_assoc ha hb (inL1_coe f))

theorem rho_add {L : Set (G → ℂ)} (hL : ProperLeft L) {a b : G → ℂ} (ha : InL1 a)
    (hb : InL1 b) : rho hL (inL1_add ha hb) = rho hL ha + rho hL hb := by
  refine rho_ext hL (fun f => ?_)
  show (Submodule.Quotient.mk (convL (inL1_add ha hb) f) : Wq hL)
    = Submodule.Quotient.mk (convL ha f + convL hb f)
  refine mk_congr hL ?_
  rw [lp.coeFn_add]
  exact conv_add_left ha hb (inL1_coe f)

theorem rho_smul {L : Set (G → ℂ)} (hL : ProperLeft L) (c : ℂ) {a : G → ℂ} (ha : InL1 a) :
    rho hL (inL1_smul c ha) = c • rho hL ha := by
  refine rho_ext hL (fun f => ?_)
  show (Submodule.Quotient.mk (convL (inL1_smul c ha) f) : Wq hL)
    = Submodule.Quotient.mk (c • convL ha f)
  refine mk_congr hL ?_
  rw [lp.coeFn_smul]
  exact conv_smul_left c a ⇑f

theorem rho_zero {L : Set (G → ℂ)} (hL : ProperLeft L) :
    rho hL (inL1_zero : InL1 (0 : G → ℂ)) = 0 := by
  refine rho_ext hL (fun f => ?_)
  show (Submodule.Quotient.mk (convL (inL1_zero : InL1 (0 : G → ℂ)) f) : Wq hL)
    = Submodule.Quotient.mk 0
  refine mk_congr hL ?_
  rw [lp.coeFn_zero]
  exact conv_zero_left _

theorem rho_delta_one {L : Set (G → ℂ)} (hL : ProperLeft L) :
    rho hL (inL1_delta (1 : G)) = 1 := by
  refine rho_ext hL (fun f => ?_)
  show (Submodule.Quotient.mk (convL (inL1_delta (1 : G)) f) : Wq hL) = Submodule.Quotient.mk f
  exact mk_congr hL (conv_delta_one_left _)

/-- the kernel of the simple module is the primitive ideal. -/
theorem rho_eq_zero_iff {L : Set (G → ℂ)} (hL : ProperLeft L) {a : G → ℂ} (ha : InL1 a) :
    rho hL ha = 0 ↔ a ∈ quot L := by
  constructor
  · intro h
    refine ⟨ha, fun g hg => ?_⟩
    have h1 : rho hL ha (Submodule.Quotient.mk (toE hg)) = 0 := by rw [h]; rfl
    rw [rho_mk, Submodule.Quotient.mk_eq_zero] at h1
    exact h1
  · intro h
    refine rho_ext hL (fun f => ?_)
    show (Submodule.Quotient.mk (convL ha f) : Wq hL) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact h.2 _ (inL1_coe f)

/-- the set of all `rho a`, `a ∈ ℓ¹(G)`. -/
def Aset {L : Set (G → ℂ)} (hL : ProperLeft L) : Set (Module.End ℂ (Wq hL)) :=
  {T | ∃ (a : G → ℂ) (ha : InL1 a), T = rho hL ha}

/-- irreducibility of `Wq` (from maximality of `L`). -/
theorem rho_irr {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) (S : Submodule ℂ (Wq hL))
    (hS : ∀ T ∈ Aset hL, ∀ w ∈ S, T w ∈ S) : S = ⊥ ∨ S = ⊤ := by
  classical
  let M : Set (G → ℂ) := {f | ∃ h : InL1 f, (Submodule.Quotient.mk (toE h) : Wq hL) ∈ S}
  have hLM : L ⊆ M := fun f hf => ⟨hL.inside f hf, by
    have h0 : (Submodule.Quotient.mk (toE (hL.inside f hf)) : Wq hL) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hf
    rw [h0]; exact S.zero_mem⟩
  by_cases hp : ∃ f : G → ℂ, InL1 f ∧ f ∉ M
  · left
    have hM : ProperLeft M :=
      { inside := fun f hf => by
          obtain ⟨h1, -⟩ := hf
          exact h1
        zero := hLM hL.zero
        sub := fun f hf g hg => by
          obtain ⟨h1, h1S⟩ := hf
          obtain ⟨h2, h2S⟩ := hg
          refine ⟨inL1_sub h1 h2, ?_⟩
          have e : toE (inL1_sub h1 h2) = toE h1 - toE h2 := lp.ext rfl
          rw [e, Submodule.Quotient.mk_sub]
          exact S.sub_mem h1S h2S
        smul := fun c f hf => by
          obtain ⟨h1, h1S⟩ := hf
          refine ⟨inL1_smul c h1, ?_⟩
          have e : toE (inL1_smul c h1) = c • toE h1 := lp.ext rfl
          rw [e, Submodule.Quotient.mk_smul]
          exact S.smul_mem c h1S
        absorb := fun f hf g hg => by
          obtain ⟨h2, h2S⟩ := hg
          refine ⟨inL1_conv hf h2, ?_⟩
          have h3 := hS (rho hL hf) ⟨f, hf, rfl⟩ _ h2S
          rw [rho_mk] at h3
          have e : convL hf (toE h2) = toE (inL1_conv hf h2) := lp.ext rfl
          rw [e] at h3
          exact h3
        proper := hp }
    have hML := hmax M hM hLM
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (subE hL) w
    have hfM : (⇑f : G → ℂ) ∈ M := ⟨inL1_coe f, by
      have e : toE (inL1_coe f) = f := lp.ext rfl
      rw [e]; exact hw⟩
    rw [hML] at hfM
    exact (Submodule.Quotient.mk_eq_zero _).2 hfM
  · right
    have hp' : ∀ f : G → ℂ, InL1 f → f ∈ M := fun f hf => by
      by_contra hfM
      exact hp ⟨f, hf, hfM⟩
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (subE hL) w
    obtain ⟨h, hS'⟩ := hp' _ (inL1_coe f)
    have e : toE h = f := lp.ext rfl
    rw [e] at hS'
    exact hS'

/-! ### the unitaries `rho (delta t)` -/

theorem conv_delta_delta (x y : G) : conv (delta x) (delta y) = delta (x * y) := by
  funext z
  rw [conv_delta_left]
  by_cases h : z = x * y
  · subst h
    have e : x⁻¹ * (x * y) = y := by group
    rw [e, delta_self, delta_self]
  · have h' : x⁻¹ * z ≠ y := fun h2 => h (by rw [← h2]; group)
    rw [delta_of_ne h, delta_of_ne h']

theorem rho_delta_mul {L : Set (G → ℂ)} (hL : ProperLeft L) (x y : G) :
    rho hL (inL1_delta x) * rho hL (inL1_delta y) = rho hL (inL1_delta (x * y)) :=
  (rho_mul hL (inL1_delta x) (inL1_delta y)).symm.trans
    (rho_congr hL _ _ (conv_delta_delta x y))

/-- `U q * U' q = 1`. -/
theorem rho_delta_inv {L : Set (G → ℂ)} (hL : ProperLeft L) (x : G) :
    rho hL (inL1_delta x) * rho hL (inL1_delta x⁻¹) = 1 := by
  rw [rho_delta_mul]
  exact (rho_congr hL _ _ (by rw [mul_inv_cancel])).trans (rho_delta_one hL)

/-- `U' q * U q = 1`. -/
theorem rho_delta_inv' {L : Set (G → ℂ)} (hL : ProperLeft L) (x : G) :
    rho hL (inL1_delta x⁻¹) * rho hL (inL1_delta x) = 1 := by
  rw [rho_delta_mul]
  exact (rho_congr hL _ _ (by rw [inv_mul_cancel])).trans (rho_delta_one hL)

/-! ### conjugation and the `z_C` calculus -/

/-- conjugation `a ↦ u_t a u_t⁻¹`. -/
def cj (t : G) (a : G → ℂ) : G → ℂ := fun x => a (t⁻¹ * x * t)

theorem cj_eq (t : G) (a : G → ℂ) : cj t a = conv (conv (delta t) a) (delta t⁻¹) := by
  funext x
  rw [conv_delta_right, conv_delta_left]
  show a (t⁻¹ * x * t) = a (t⁻¹ * (x * t⁻¹⁻¹))
  congr 1
  group

theorem inL1_cj (t : G) {a : G → ℂ} (ha : InL1 a) : InL1 (cj t a) := by
  rw [cj_eq]
  exact inL1_conv (inL1_conv (inL1_delta t) ha) (inL1_delta t⁻¹)

/-- `U * rho a * U' = rho (a conjugated)`. -/
theorem rho_cj {L : Set (G → ℂ)} (hL : ProperLeft L) (t : G) {a : G → ℂ} (ha : InL1 a) :
    rho hL (inL1_delta t) * rho hL ha * rho hL (inL1_delta t⁻¹) = rho hL (inL1_cj t ha) := by
  rw [← rho_mul, ← rho_mul]
  exact rho_congr hL _ _ (cj_eq t a).symm

theorem centralOn_cj {C : Subgroup G} (hn : C.Normal) (t : G) {a : G → ℂ}
    (ha : CentralOn C a) : CentralOn C (cj t a) := by
  refine ⟨inL1_cj t ha.1, fun c hc x => ?_⟩
  show a (t⁻¹ * (c * x * c⁻¹) * t) = a (t⁻¹ * x * t)
  have h1 : t⁻¹ * c * t ∈ C := by
    have h := hn.conj_mem c hc t⁻¹
    rwa [inv_inv] at h
  have h2 := ha.2 _ h1 (t⁻¹ * x * t)
  refine Eq.trans (congrArg a ?_) h2
  group

theorem cj_mem {P : Set (G → ℂ)} (hP : Primitive P) (t : G) {a : G → ℂ} (ha : a ∈ P) :
    cj t a ∈ P := primitive_conj hP t ha

/-- `z_C` commutes with functions supported in `C`. -/
theorem centralOn_comm {C : Subgroup G} {a b : G → ℂ} (ha : CentralOn C a)
    (hb : ∀ x, x ∉ C → b x = 0) : conv a b = conv b a := by
  funext x
  unfold conv
  have h := ((Equiv.inv G).trans (Equiv.mulLeft x)).tsum_eq (fun y => a y * b (y⁻¹ * x))
  rw [← h]
  refine tsum_congr (fun w => ?_)
  show a (x * w⁻¹) * b ((x * w⁻¹)⁻¹ * x) = b w * a (w⁻¹ * x)
  have h1 : (x * w⁻¹)⁻¹ * x = w := by group
  rw [h1]
  by_cases hw : w ∈ C
  · have h2 : a (x * w⁻¹) = a (w⁻¹ * x) := by
      have h3 := ha.2 w⁻¹ (C.inv_mem hw) (x * w⁻¹)
      rw [← h3]
      congr 1
      group
    rw [h2, mul_comm]
  · rw [hb w hw]; ring

/-- `rho a` (`a ∈ z_C`) commutes with `rho b` (`b` supported in `C`). -/
theorem rho_comm {L : Set (G → ℂ)} (hL : ProperLeft L) {C : Subgroup G} {a b : G → ℂ}
    (ha : CentralOn C a) (hb : InL1 b) (hbC : ∀ x, x ∉ C → b x = 0) :
    rho hL ha.1 * rho hL hb = rho hL hb * rho hL ha.1 := by
  rw [← rho_mul, ← rho_mul]
  exact rho_congr hL _ _ (centralOn_comm ha hbC)

/-! ### finite sums and `hN0` -/

theorem inL1_finset_sum {ι : Type} (s : Finset ι) (F : ι → G → ℂ) (hF : ∀ i, InL1 (F i)) :
    InL1 (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact inL1_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact inL1_add (hF a) ih

theorem rho_finset_sum {L : Set (G → ℂ)} (hL : ProperLeft L) {ι : Type} (s : Finset ι)
    (F : ι → G → ℂ) (hF : ∀ i, InL1 (F i)) :
    rho hL (inL1_finset_sum s F hF) = ∑ i ∈ s, rho hL (hF i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Eq.trans (rho_congr hL _ inL1_zero Finset.sum_empty) ?_
    rw [rho_zero, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert (f := fun i => rho hL (hF i)) ha, ← ih, ← rho_add]
    exact rho_congr hL _ _ (Finset.sum_insert ha)

/-- `hN0` of `local_abstract`: for `a ∈ P ∩ z_C` the transversal sum of conjugates acts as `0`
on the simple module of `Q = quot L` (only "central and in `P` ⇒ in `Q`" is used). -/
theorem hN0 (hfc : FC G) {L : Set (G → ℂ)} (hL : ProperLeft L) {P : Set (G → ℂ)}
    (hP : Primitive P) (hz : ∀ z, Central z → z ∈ P → z ∈ quot L) (C : Subgroup G) [C.Normal]
    [Fintype (G ⧸ C)] {a : G → ℂ} (ha : CentralOn C a) (haP : a ∈ P) :
    ∑ q : G ⧸ C, rho hL (inL1_delta q.out) * rho hL ha.1 * rho hL (inL1_delta q.out⁻¹) = 0 := by
  have h2 : ∑ q : G ⧸ C, rho hL (inL1_delta q.out) * rho hL ha.1 * rho hL (inL1_delta q.out⁻¹)
      = ∑ q : G ⧸ C, rho hL (inL1_cj q.out ha.1) :=
    Finset.sum_congr rfl (fun q _ => rho_cj hL q.out ha.1)
  have hS1 : InL1 (∑ q : G ⧸ C, cj q.out a) :=
    inL1_finset_sum _ _ (fun q => inL1_cj q.out ha.1)
  have h3 : rho hL hS1 = ∑ q : G ⧸ C, rho hL (inL1_cj q.out ha.1) :=
    rho_finset_sum hL Finset.univ (fun q : G ⧸ C => cj q.out a) (fun q => inL1_cj q.out ha.1)
  have key : ∀ x : G, (∑ q : G ⧸ C, cj q.out a) x = (C.index : ℂ) * avg ⊤ a x := by
    intro x
    rw [Finset.sum_apply]
    exact sum_conj_transversal hfc C ha x
  have hcent : Central (∑ q : G ⧸ C, cj q.out a) := by
    refine ⟨hS1, fun x y => ?_⟩
    rw [key, key, (hAvgCentral hfc ⊤ a ha.1).2 y (Subgroup.mem_top y) x]
  have hmem : (∑ q : G ⧸ C, cj q.out a) ∈ P :=
    primitive_sum hP _ _ (fun q _ => primitive_conj hP q.out haP)
  rw [h2, ← h3]
  exact (rho_eq_zero_iff hL hS1).2 (hz _ hcent hmem)

end MO104559

/-! ## SLICE S4a, part 2 : the submodule `N = rho(P ∩ z_C)`, the coset decomposition and `hK` -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

theorem rho_cj' {L : Set (G → ℂ)} (hL : ProperLeft L) (t : G) {a : G → ℂ} (ha : InL1 a) :
    rho hL (inL1_delta t⁻¹) * rho hL ha * rho hL (inL1_delta t) = rho hL (inL1_cj t⁻¹ ha) := by
  have h := rho_cj hL t⁻¹ ha
  have e : rho hL (inL1_delta t⁻¹⁻¹) = rho hL (inL1_delta t) :=
    rho_congr hL _ _ (by rw [inv_inv])
  rw [e] at h
  exact h

theorem centralOn_add {C : Subgroup G} {a b : G → ℂ} (ha : CentralOn C a) (hb : CentralOn C b) :
    CentralOn C (a + b) :=
  ⟨inL1_add ha.1 hb.1, fun c hc x => by
    show a (c * x * c⁻¹) + b (c * x * c⁻¹) = a x + b x
    rw [ha.2 c hc x, hb.2 c hc x]⟩

theorem centralOn_smul {C : Subgroup G} (k : ℂ) {a : G → ℂ} (ha : CentralOn C a) :
    CentralOn C (k • a) :=
  ⟨inL1_smul k ha.1, fun c hc x => by
    show k • a (c * x * c⁻¹) = k • a x
    rw [ha.2 c hc x]⟩

theorem centralOn_zero (C : Subgroup G) : CentralOn C (0 : G → ℂ) :=
  ⟨inL1_zero, fun _ _ _ => rfl⟩

/-- `z_C` is closed under convolution. -/
theorem centralOn_conv {C : Subgroup G} {a b : G → ℂ} (ha : CentralOn C a)
    (hb : CentralOn C b) : CentralOn C (conv a b) := by
  refine ⟨inL1_conv ha.1 hb.1, fun c hc x => ?_⟩
  unfold conv
  have h := (MulAut.conj c).toEquiv.tsum_eq (fun y => a y * b (y⁻¹ * (c * x * c⁻¹)))
  rw [← h]
  refine tsum_congr (fun w => ?_)
  show a (c * w * c⁻¹) * b ((c * w * c⁻¹)⁻¹ * (c * x * c⁻¹)) = a w * b (w⁻¹ * x)
  have h1 : (c * w * c⁻¹)⁻¹ * (c * x * c⁻¹) = c * (w⁻¹ * x) * c⁻¹ := by group
  rw [h1, ha.2 c hc w, hb.2 c hc (w⁻¹ * x)]

/-- `N := rho (P ∩ z_C)` as a submodule of `End (Wq)`. -/
def Nsub {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) {P : Set (G → ℂ)}
    (hP : Primitive P) : Submodule ℂ (Module.End ℂ (Wq hL)) where
  carrier := {T | ∃ (a : G → ℂ) (ha : CentralOn C a), a ∈ P ∧ T = rho hL ha.1}
  add_mem' := by
    rintro _ _ ⟨a, ha, haP, rfl⟩ ⟨b, hb, hbP, rfl⟩
    exact ⟨a + b, centralOn_add ha hb, primitive_add hP haP hbP, (rho_add hL ha.1 hb.1).symm⟩
  zero_mem' := ⟨0, centralOn_zero C, hZeroMem P hP, (rho_zero hL).symm⟩
  smul_mem' := by
    rintro k _ ⟨a, ha, haP, rfl⟩
    exact ⟨k • a, centralOn_smul k ha, primitive_smul hP k haP, (rho_smul hL k ha.1).symm⟩

theorem mem_Nsub {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) {P : Set (G → ℂ)}
    (hP : Primitive P) (T : Module.End ℂ (Wq hL)) :
    T ∈ Nsub hL C hP ↔ ∃ (a : G → ℂ) (ha : CentralOn C a), a ∈ P ∧ T = rho hL ha.1 := Iff.rfl

theorem primitive_conv_right {P : Set (G → ℂ)} (hP : Primitive P) {a b : G → ℂ} (ha : a ∈ P)
    (hb : InL1 b) : conv a b ∈ P := by
  obtain ⟨L, hL, hmax, rfl⟩ := hP
  exact quot_conv_right ha hb

/-- `hNmul` of `local_abstract`. -/
theorem Nsub_mul {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) {P : Set (G → ℂ)}
    (hP : Primitive P) : ∀ x ∈ Nsub hL C hP, ∀ y ∈ Nsub hL C hP, x * y ∈ Nsub hL C hP := by
  intro x hx y hy
  obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
  obtain ⟨b, hb, hbP, rfl⟩ := (mem_Nsub hL C hP y).1 hy
  exact (mem_Nsub hL C hP _).2 ⟨conv a b, centralOn_conv ha hb,
    primitive_conv_right hP haP hb.1, (rho_mul hL ha.1 hb.1).symm⟩

/-- `hNc` of `local_abstract`. -/
theorem Nsub_conj {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (hn : C.Normal)
    {P : Set (G → ℂ)} (hP : Primitive P) (t : G) : ∀ x ∈ Nsub hL C hP,
    rho hL (inL1_delta t) * x * rho hL (inL1_delta t⁻¹) ∈ Nsub hL C hP := by
  intro x hx
  obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
  exact (mem_Nsub hL C hP _).2 ⟨cj t a, centralOn_cj hn t ha, cj_mem hP t haP, rho_cj hL t ha.1⟩

/-- `hNc'` of `local_abstract`. -/
theorem Nsub_conj' {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (hn : C.Normal)
    {P : Set (G → ℂ)} (hP : Primitive P) (t : G) : ∀ x ∈ Nsub hL C hP,
    rho hL (inL1_delta t⁻¹) * x * rho hL (inL1_delta t) ∈ Nsub hL C hP := by
  intro x hx
  obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
  exact (mem_Nsub hL C hP _).2 ⟨cj t⁻¹ a, centralOn_cj hn t⁻¹ ha, cj_mem hP t⁻¹ haP,
    rho_cj' hL t ha.1⟩

/-! ### coset decomposition -/

open Classical in
/-- the `C`-supported piece of `f` on the coset `t C`. -/
noncomputable def piece (C : Subgroup G) (t : G) (f : G → ℂ) : G → ℂ :=
  fun x => if x ∈ C then f (t * x) else 0

theorem piece_of_mem (C : Subgroup G) (t : G) (f : G → ℂ) {x : G} (hx : x ∈ C) :
    piece C t f x = f (t * x) := if_pos hx

theorem piece_supp (C : Subgroup G) (t : G) (f : G → ℂ) : ∀ x, x ∉ C → piece C t f x = 0 :=
  fun _ hx => if_neg hx

theorem inL1_piece (C : Subgroup G) (t : G) {f : G → ℂ} (hf : InL1 f) : InL1 (piece C t f) := by
  have hf' : Summable (fun x => ‖f x‖) := hf
  have h := (Equiv.summable_iff (Equiv.mulLeft t)).2 hf'
  show Summable (fun x => ‖piece C t f x‖)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h
  show ‖piece C t f x‖ ≤ ‖f (t * x)‖
  by_cases hx : x ∈ C
  · rw [piece_of_mem C t f hx]
  · rw [piece_supp C t f x hx, norm_zero]; exact norm_nonneg _

/-- every `f` is `∑_q δ_{t_q} * l_q` with `l_q` supported in `C`. -/
theorem decomp (C : Subgroup G) [Fintype (G ⧸ C)] (f : G → ℂ) :
    f = ∑ q : G ⧸ C, conv (delta q.out) (piece C q.out f) := by
  classical
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single (QuotientGroup.mk x : G ⧸ C)]
  · rw [conv_delta_left]
    have hx : (QuotientGroup.mk x : G ⧸ C).out⁻¹ * x ∈ C := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [piece_of_mem C _ f hx]
    congr 1
    group
  · intro q _ hq
    rw [conv_delta_left]
    refine piece_supp C _ f _ (fun hx => hq ?_)
    rw [← QuotientGroup.eq, QuotientGroup.out_eq'] at hx
    exact hx
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `rho f = ∑_q U q * rho (l_q)`. -/
theorem rho_decomp {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) [Fintype (G ⧸ C)]
    {f : G → ℂ} (hf : InL1 f) :
    rho hL hf = ∑ q : G ⧸ C, rho hL (inL1_delta q.out) * rho hL (inL1_piece C q.out hf) := by
  have h1 := rho_finset_sum hL Finset.univ
    (fun q : G ⧸ C => conv (delta q.out) (piece C q.out f))
    (fun q => inL1_conv (inL1_delta q.out) (inL1_piece C q.out hf))
  refine Eq.trans (rho_congr hL hf _ (decomp C f)) (h1.trans ?_)
  exact Finset.sum_congr rfl (fun q _ => rho_mul hL _ _)

/-- `hK` of `local_abstract`: the common kernel of `N` is stable under all `rho f`. -/
theorem hK {L : Set (G → ℂ)} (hL : ProperLeft L) {P : Set (G → ℂ)} (hP : Primitive P)
    (C : Subgroup G) (hn : C.Normal) [Fintype (G ⧸ C)] :
    ∀ T ∈ Aset hL, ∀ w : Wq hL, (∀ x ∈ Nsub hL C hP, x w = 0) →
      ∀ x ∈ Nsub hL C hP, x (T w) = 0 := by
  intro T hT w hw x hx
  obtain ⟨f, hf, rfl⟩ := hT
  obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
  rw [rho_decomp hL C hf, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  have ha' : CentralOn C (cj q.out⁻¹ a) := centralOn_cj hn q.out⁻¹ ha
  have h1 : rho hL ha.1 * rho hL (inL1_delta q.out)
      = rho hL (inL1_delta q.out) * rho hL ha'.1 := by
    have e := rho_cj' hL q.out ha.1
    have e2 : rho hL (inL1_delta q.out) * (rho hL (inL1_delta q.out⁻¹) * rho hL ha.1
        * rho hL (inL1_delta q.out)) = rho hL ha.1 * rho hL (inL1_delta q.out) := by
      rw [← mul_assoc, ← mul_assoc, rho_delta_inv, one_mul]
    rw [← e2, e]
  have h2 := rho_comm hL ha' (inL1_piece C q.out hf) (piece_supp C q.out f)
  have h3 : rho hL ha'.1 w = 0 :=
    hw _ ((mem_Nsub hL C hP _).2 ⟨_, ha', cj_mem hP _ haP, rfl⟩)
  calc rho hL ha.1 ((rho hL (inL1_delta q.out) * rho hL (inL1_piece C q.out hf)) w)
      = (rho hL ha.1 * rho hL (inL1_delta q.out)) (rho hL (inL1_piece C q.out hf) w) := rfl
    _ = (rho hL (inL1_delta q.out) * rho hL ha'.1) (rho hL (inL1_piece C q.out hf) w) := by
        rw [h1]
    _ = rho hL (inL1_delta q.out) ((rho hL ha'.1 * rho hL (inL1_piece C q.out hf)) w) := rfl
    _ = rho hL (inL1_delta q.out) ((rho hL (inL1_piece C q.out hf) * rho hL ha'.1) w) := by
        rw [h2]
    _ = rho hL (inL1_delta q.out) (rho hL (inL1_piece C q.out hf) (rho hL ha'.1 w)) := rfl
    _ = 0 := by rw [h3, map_zero, map_zero]

end MO104559

/-! ## SLICE S4a, part 3 : the set `B = rho (ℓ¹(C))`, and the reduction of `HLocal` to `N = 0` -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- `B := rho (ℓ¹ functions supported in C)`. -/
def Bset {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) :
    Set (Module.End ℂ (Wq hL)) :=
  {T | ∃ (b : G → ℂ) (hb : InL1 b), (∀ x, x ∉ C → b x = 0) ∧ T = rho hL hb}

theorem cj_supp {C : Subgroup G} (hn : C.Normal) (t : G) {b : G → ℂ}
    (hb : ∀ x, x ∉ C → b x = 0) : ∀ x, x ∉ C → cj t b x = 0 := by
  intro x hx
  refine hb _ (fun h => hx ?_)
  have h2 := hn.conj_mem _ h t
  have e : t * (t⁻¹ * x * t) * t⁻¹ = x := by group
  rwa [e] at h2

/-- `hBU`: `U * b * U' ∈ B`. -/
theorem Bset_conj {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (hn : C.Normal)
    (t : G) : ∀ b ∈ Bset hL C,
    rho hL (inL1_delta t) * b * rho hL (inL1_delta t⁻¹) ∈ Bset hL C := by
  rintro _ ⟨b, hb, hbC, rfl⟩
  exact ⟨cj t b, inL1_cj t hb, cj_supp hn t hbC, rho_cj hL t hb⟩

/-- `hBU'`: `U' * b * U ∈ B`. -/
theorem Bset_conj' {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (hn : C.Normal)
    (t : G) : ∀ b ∈ Bset hL C,
    rho hL (inL1_delta t⁻¹) * b * rho hL (inL1_delta t) ∈ Bset hL C := by
  rintro _ ⟨b, hb, hbC, rfl⟩
  exact ⟨cj t⁻¹ b, inL1_cj t⁻¹ hb, cj_supp hn t⁻¹ hbC, rho_cj' hL t hb⟩

/-- `N` commutes with `B`. -/
theorem Nsub_comm_Bset {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G)
    {P : Set (G → ℂ)} (hP : Primitive P) :
    ∀ x ∈ Nsub hL C hP, ∀ b ∈ Bset hL C, x * b = b * x := by
  intro x hx b hb
  obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
  obtain ⟨b, hb1, hbC, rfl⟩ := hb
  exact rho_comm hL ha hb1 hbC

theorem Bset_subset_Aset {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) :
    Bset hL C ⊆ Aset hL := by
  rintro _ ⟨b, hb, -, rfl⟩
  exact ⟨b, hb, rfl⟩

theorem delta_mem_Aset {L : Set (G → ℂ)} (hL : ProperLeft L) (t : G) :
    rho hL (inL1_delta t) ∈ Aset hL := ⟨_, inL1_delta t, rfl⟩

/-- `A = ∑_q U q * B`. -/
theorem Aset_decomp {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) [Fintype (G ⧸ C)] :
    ∀ T ∈ Aset hL, ∃ b : G ⧸ C → Module.End ℂ (Wq hL), (∀ q, b q ∈ Bset hL C) ∧
      T = ∑ q : G ⧸ C, rho hL (inL1_delta q.out) * b q := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨fun q => rho hL (inL1_piece C q.out hf),
    fun q => ⟨_, inL1_piece C q.out hf, piece_supp C q.out f, rfl⟩, rho_decomp hL C hf⟩

/-- reduction of `HLocal` to "`N = rho_Q (P ∩ z_C)` is zero" (to be supplied by `local_abstract`). -/
theorem hLocal_of_Nsub
    (H : FC G → ∀ (L : Set (G → ℂ)) (hL : ProperLeft L),
      (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) →
      ∀ (P : Set (G → ℂ)) (hP : Primitive P), (∀ z, Central z → z ∈ P → z ∈ quot L) →
      ∀ C : Subgroup G, C.Normal → C.FiniteIndex → ∀ x ∈ Nsub hL C hP, x = 0) : HLocal G := by
  intro hfc P Q hP hQ hz C hCn hCf a ha haP
  obtain ⟨L, hL, hmax, rfl⟩ := hQ
  have h0 := H hfc L hL hmax P hP (fun z hzc hzP => (hz z hzc).1 hzP) C hCn hCf (rho hL ha.1)
    ((mem_Nsub hL C hP _).2 ⟨a, ha, haP, rfl⟩)
  exact (rho_eq_zero_iff hL ha.1).1 h0

end MO104559

/-! ## SLICE S4a, part 4 : `HLocal` from `local_abstract` (passed as the hypothesis `LA`, whose text is
the statement of `MO104559L.local_abstract` of s3b.lean at `Type`) and finite-dimensionality of `N` -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

theorem hLocal_of_finite
    (LA : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] {ι : Type} [Fintype ι] [Nonempty ι]
      (A : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
      (_ : ∀ i, U i * U' i = 1) (_ : ∀ i, U' i * U i = 1)
      (N : Submodule ℂ (Module.End ℂ W)) [FiniteDimensional ℂ N]
      (_ : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
      (_ : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (_ : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
      (_ : ∀ x ∈ N, ∑ i, U i * x * U' i = 0)
      (_ : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
      (_ : ∀ a ∈ A, ∀ w : W, (∀ x ∈ N, x w = 0) → ∀ x ∈ N, x (a w) = 0), ∀ x ∈ N, x = 0)
    (hfin : FC G → ∀ (L : Set (G → ℂ)) (hL : ProperLeft L),
      (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) →
      ∀ (P : Set (G → ℂ)) (hP : Primitive P), (∀ z, Central z → z ∈ P → z ∈ quot L) →
      ∀ C : Subgroup G, C.Normal → C.FiniteIndex → FiniteDimensional ℂ (Nsub hL C hP)) :
    HLocal G := by
  refine hLocal_of_Nsub (fun hfc L hL hmax P hP hz C hCn hCf => ?_)
  haveI := hCn
  haveI := hCf
  letI : Fintype (G ⧸ C) := Fintype.ofFinite (G ⧸ C)
  haveI : Nonempty (G ⧸ C) := ⟨QuotientGroup.mk 1⟩
  haveI := hfin hfc L hL hmax P hP hz C hCn hCf
  exact LA (Aset hL) (fun q : G ⧸ C => rho hL (inL1_delta q.out))
    (fun q : G ⧸ C => rho hL (inL1_delta q.out⁻¹))
    (fun q => rho_delta_inv hL q.out) (fun q => rho_delta_inv' hL q.out) (Nsub hL C hP)
    (Nsub_mul hL C hP) (fun q => Nsub_conj hL C hCn hP q.out)
    (fun q => Nsub_conj' hL C hCn hP q.out)
    (fun x hx => by
      obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
      exact hN0 hfc hL hP hz C ha haP)
    (rho_irr hL hmax) (hK hL hP C hCn)

end MO104559

/-! ## SLICE S4a, part 5 : `hAU`, and `HLocal` from finite-dimensionality of `N` alone -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- `hAU` of `local_abstract_clifford`. -/
theorem Aset_mul_delta {L : Set (G → ℂ)} (hL : ProperLeft L) (t : G) :
    ∀ T ∈ Aset hL, T * rho hL (inL1_delta t) ∈ Aset hL := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨conv f (delta t), inL1_conv hf (inL1_delta t), (rho_mul hL hf (inL1_delta t)).symm⟩

/-- `HLocal` follows from finite-dimensionality of `N = rho_Q (P ∩ z_C)` (via `local_abstract`). -/
theorem hLocal_of_finite'
    (hfin : FC G → ∀ (L : Set (G → ℂ)) (hL : ProperLeft L),
      (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) →
      ∀ (P : Set (G → ℂ)) (hP : Primitive P), (∀ z, Central z → z ∈ P → z ∈ quot L) →
      ∀ C : Subgroup G, C.Normal → C.FiniteIndex → FiniteDimensional ℂ (Nsub hL C hP)) :
    HLocal G :=
  hLocal_of_finite
    (fun A U U' hU hU' N inst hNmul hNc hNc' hN0 hirr hK =>
      @MO104559L.local_abstract _ _ _ _ _ _ A U U' hU hU' N inst hNmul hNc hNc' hN0 hirr hK) hfin

end MO104559

/-! ## SLICE S4a, part 6 : right-handed coset decomposition and `hcap` (F3) -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

open Classical in
/-- the `C`-supported piece of `f` on the right coset `C t`. -/
noncomputable def pieceR (C : Subgroup G) (t : G) (f : G → ℂ) : G → ℂ :=
  fun x => if x ∈ C then f (x * t) else 0

theorem pieceR_of_mem (C : Subgroup G) (t : G) (f : G → ℂ) {x : G} (hx : x ∈ C) :
    pieceR C t f x = f (x * t) := if_pos hx

theorem pieceR_supp (C : Subgroup G) (t : G) (f : G → ℂ) : ∀ x, x ∉ C → pieceR C t f x = 0 :=
  fun _ hx => if_neg hx

theorem inL1_pieceR (C : Subgroup G) (t : G) {f : G → ℂ} (hf : InL1 f) :
    InL1 (pieceR C t f) := by
  have hf' : Summable (fun x => ‖f x‖) := hf
  have h := (Equiv.summable_iff (Equiv.mulRight t)).2 hf'
  show Summable (fun x => ‖pieceR C t f x‖)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) h
  show ‖pieceR C t f x‖ ≤ ‖f (x * t)‖
  by_cases hx : x ∈ C
  · rw [pieceR_of_mem C t f hx]
  · rw [pieceR_supp C t f x hx, norm_zero]; exact norm_nonneg _

theorem conv_pieceR_of_mem (C : Subgroup G) (t : G) (f : G → ℂ) {x : G} (h : x * t⁻¹ ∈ C) :
    conv (pieceR C t f) (delta t) x = f x := by
  rw [conv_delta_right, pieceR_of_mem C t f h]
  congr 1
  group

theorem conv_pieceR_of_notMem (C : Subgroup G) (t : G) (f : G → ℂ) {x : G}
    (h : x * t⁻¹ ∉ C) : conv (pieceR C t f) (delta t) x = 0 := by
  rw [conv_delta_right, pieceR_supp C t f _ h]

/-- every `f` is `∑_q l_q * δ_{t_q⁻¹}` with `l_q` supported in `C`. -/
theorem decompR (C : Subgroup G) [Fintype (G ⧸ C)] (f : G → ℂ) :
    f = ∑ q : G ⧸ C, conv (pieceR C q.out⁻¹ f) (delta q.out⁻¹) := by
  classical
  funext x
  have key : ∀ q : G ⧸ C, x * (q.out⁻¹)⁻¹ ∈ C ↔ q = (QuotientGroup.mk x⁻¹ : G ⧸ C) := by
    intro q
    rw [inv_inv]
    constructor
    · intro h
      have h2 : (QuotientGroup.mk x⁻¹ : G ⧸ C) = QuotientGroup.mk q.out := by
        rw [QuotientGroup.eq, inv_inv]; exact h
      rw [h2, QuotientGroup.out_eq']
    · intro h
      have h2 : (QuotientGroup.mk x⁻¹ : G ⧸ C) = QuotientGroup.mk q.out := by
        rw [QuotientGroup.out_eq']; exact h.symm
      rw [QuotientGroup.eq, inv_inv] at h2
      exact h2
  rw [Finset.sum_apply, Finset.sum_eq_single (QuotientGroup.mk x⁻¹ : G ⧸ C)]
  · exact (conv_pieceR_of_mem C _ f ((key _).2 rfl)).symm
  · intro q _ hq
    exact conv_pieceR_of_notMem C _ f (fun h => hq ((key q).1 h))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `A = ∑_q B * U' q`. -/
theorem Aset_decompR {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G)
    [Fintype (G ⧸ C)] :
    ∀ T ∈ Aset hL, ∃ b : G ⧸ C → Module.End ℂ (Wq hL), (∀ q, b q ∈ Bset hL C) ∧
      T = ∑ q : G ⧸ C, b q * rho hL (inL1_delta q.out⁻¹) := by
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨fun q => rho hL (inL1_pieceR C q.out⁻¹ hf),
    fun q => ⟨_, inL1_pieceR C q.out⁻¹ hf, pieceR_supp C q.out⁻¹ f, rfl⟩, ?_⟩
  have h1 := rho_finset_sum hL Finset.univ
    (fun q : G ⧸ C => conv (pieceR C q.out⁻¹ f) (delta q.out⁻¹))
    (fun q => inL1_conv (inL1_pieceR C q.out⁻¹ hf) (inL1_delta q.out⁻¹))
  refine Eq.trans (rho_congr hL hf _ (decompR C f)) (h1.trans ?_)
  exact Finset.sum_congr rfl (fun q _ => rho_mul hL _ _)

/-- `hcap` (F3): for a proper `B`-invariant `M`, `⋂_q U_q M = 0`. -/
theorem hcap {L : Set (G → ℂ)} (hL : ProperLeft L)
    (hmax : ∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) (C : Subgroup G)
    [Fintype (G ⧸ C)] (M : Submodule ℂ (Wq hL))
    (hMinv : ∀ b ∈ Bset hL C, ∀ w ∈ M, b w ∈ M) (hM : M ≠ ⊤) :
    ∀ w : Wq hL, (∀ q : G ⧸ C, rho hL (inL1_delta q.out⁻¹) w ∈ M) → w = 0 := by
  obtain ⟨K, hKmem⟩ : ∃ K : Submodule ℂ (Wq hL),
      ∀ w, w ∈ K ↔ ∀ q : G ⧸ C, rho hL (inL1_delta q.out⁻¹) w ∈ M :=
    ⟨⨅ q : G ⧸ C, M.comap (rho hL (inL1_delta q.out⁻¹)), fun w => by
      simp only [Submodule.mem_iInf, Submodule.mem_comap]⟩
  have hKinv : ∀ T ∈ Aset hL, ∀ w ∈ K, T w ∈ K := by
    rintro _ ⟨f, hf, rfl⟩ w hw
    rw [hKmem] at hw ⊢
    intro j
    obtain ⟨b, hb, hsum⟩ := Aset_decompR hL C
      (rho hL (inL1_delta j.out⁻¹) * rho hL hf)
      ⟨_, inL1_conv (inL1_delta j.out⁻¹) hf, (rho_mul hL _ _).symm⟩
    have e : rho hL (inL1_delta j.out⁻¹) (rho hL hf w)
        = (rho hL (inL1_delta j.out⁻¹) * rho hL hf) w := rfl
    rw [e, hsum, LinearMap.sum_apply]
    exact M.sum_mem (fun q _ => hMinv _ (hb q) _ (hw q))
  intro w hw
  rcases rho_irr hL hmax K hKinv with h | h
  · have hwK : w ∈ K := (hKmem w).2 hw
    rw [h] at hwK
    exact (Submodule.mem_bot ℂ).1 hwK
  · exfalso
    apply hM
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨q0⟩ : Nonempty (G ⧸ C) := ⟨QuotientGroup.mk 1⟩
    have hv : rho hL (inL1_delta q0.out) v ∈ K := by rw [h]; exact Submodule.mem_top
    have h2 := (hKmem _).1 hv q0
    have e : rho hL (inL1_delta q0.out⁻¹) (rho hL (inL1_delta q0.out) v) = v :=
      LinearMap.congr_fun (rho_delta_inv' hL q0.out) v
    rw [e] at h2
    exact h2

end MO104559

/-! # MERGE M3: S3c new part (from mo-104559-c2.s3c.lean lines 443-end) -/

namespace MO104559L


/-! ### SLICE S3c: assembly of F4' (`finite_of_clifford`) and the combined abstract theorem -/

/-- the space of intertwiners for a set of pairs of operators. -/
def intertwiners {S V : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup V] [Module ℂ V]
    (R : Set (Module.End ℂ S × Module.End ℂ V)) : Submodule ℂ (S →ₗ[ℂ] V) where
  carrier := {ψ | ∀ p ∈ R, ∀ s : S, ψ (p.1 s) = p.2 (ψ s)}
  add_mem' := by
    intro ψ φ hψ hφ p hp s
    show ψ (p.1 s) + φ (p.1 s) = p.2 (ψ s + φ s)
    rw [hψ p hp s, hφ p hp s, map_add]
  zero_mem' := by
    intro p hp s
    show (0 : V) = p.2 0
    rw [map_zero]
  smul_mem' := by
    intro c ψ hψ p hp s
    show c • ψ (p.1 s) = p.2 (c • ψ s)
    rw [hψ p hp s, map_smul]

theorem mem_intertwiners {S V : Type*} [AddCommGroup S] [Module ℂ S] [AddCommGroup V]
    [Module ℂ V] (R : Set (Module.End ℂ S × Module.End ℂ V)) (ψ : S →ₗ[ℂ] V) :
    ψ ∈ intertwiners R ↔ ∀ p ∈ R, ∀ s : S, ψ (p.1 s) = p.2 (ψ s) := Iff.rfl

/-- the pairs (`b` restricted to `S`, the action induced on `W ⧸ M` by `u' * b * u`), `b ∈ B`. -/
def twistedPairs {W : Type*} [AddCommGroup W] [Module ℂ W] (B : Set (Module.End ℂ W))
    (S M : Submodule ℂ W) (u u' : Module.End ℂ W) :
    Set (Module.End ℂ S × Module.End ℂ (W ⧸ M)) :=
  {p | ∃ b ∈ B, (∀ s : S, ((p.1 s : S) : W) = b (s : W)) ∧
      ∀ w : W, p.2 (M.mkQ w) = M.mkQ (u' (b (u w)))}

/-- `x ↦ mkQ ∘ u' ∘ (v' * x * v)|_S`, linear in `x`. -/
noncomputable def cliffF {W : Type*} [AddCommGroup W] [Module ℂ W] (S M : Submodule ℂ W)
    (u' v v' : Module.End ℂ W) : Module.End ℂ W →ₗ[ℂ] (S →ₗ[ℂ] W ⧸ M) where
  toFun x := M.mkQ ∘ₗ u' ∘ₗ (v' * x * v) ∘ₗ S.subtype
  map_add' x y := by
    apply LinearMap.ext
    intro s
    show M.mkQ (u' (v' ((x + y) (v (s : W))))) =
      M.mkQ (u' (v' (x (v (s : W))))) + M.mkQ (u' (v' (y (v (s : W)))))
    rw [LinearMap.add_apply, map_add, map_add, map_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro s
    show M.mkQ (u' (v' ((c • x) (v (s : W))))) = c • M.mkQ (u' (v' (x (v (s : W)))))
    rw [LinearMap.smul_apply, map_smul, map_smul, map_smul]

theorem cliffF_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (S M : Submodule ℂ W)
    (u' v v' : Module.End ℂ W) (x : Module.End ℂ W) (s : S) :
    cliffF S M u' v v' x s = M.mkQ (u' (v' (x (v (s : W))))) := rfl

/-- S3.4 (F4', Clifford): `N` commutes with `B`, is stable under `x ↦ U' i * x * U i`, the
translates `U i M` of ONE maximal `B`-invariant subspace `M` have zero intersection, `W ⧸ M` has
only scalar `B`-endomorphisms, and an element of `N` vanishing on all `U i S` (`S` a nonzero
`B`-invariant subspace) is zero.  Then `N` is finite-dimensional. -/
theorem finite_of_clifford {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W] {ι : Type*}
    [Finite ι] (B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B) (hBU' : ∀ j, ∀ b ∈ B, U j * b * U' j ∈ B)
    (M : Submodule ℂ W) (hMinv : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M)
    (hMmax : ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤)
    (hcap : ∀ w : W, (∀ i, U' i w ∈ M) → w = 0)
    (hsch : ∀ T : Module.End ℂ (W ⧸ M),
      (∀ b ∈ B, ∀ w v : W, T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) →
        ∃ c : ℂ, T = c • 1)
    (N : Submodule ℂ (Module.End ℂ W)) (hNB : ∀ x ∈ N, ∀ b ∈ B, x * b = b * x)
    (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hgen : ∀ S : Submodule ℂ W, S ≠ ⊥ → (∀ b ∈ B, ∀ w ∈ S, b w ∈ S) →
      ∀ x ∈ N, (∀ i, ∀ s ∈ S, x (U i s) = 0) → x = 0) :
    FiniteDimensional ℂ N := by
  classical
  have hUa : ∀ i w, U i (U' i w) = w := fun i w => by
    have h := LinearMap.congr_fun (hU i) w
    exact h
  have hU'a : ∀ i w, U' i (U i w) = w := fun i w => by
    have h := LinearMap.congr_fun (hU' i) w
    exact h
  -- the simple `B`-submodule `S`
  obtain ⟨S, hSne, hSinv, hSsimple⟩ := exists_simple_sub B (fun i => M.comap (U' i))
    (by
      intro i b hb w hw
      show U' i (b w) ∈ M
      have h1 : U' i (b w) = (U' i * b * U i) (U' i w) := by
        show U' i (b w) = U' i (b (U i (U' i w)))
        rw [hUa]
      rw [h1]
      exact hMinv _ (hBU i b hb) _ hw)
    (by
      intro i M' hM' hle
      have hinv'' : ∀ b ∈ B, ∀ w ∈ M'.comap (U i), b w ∈ M'.comap (U i) := by
        intro b hb w hw
        show U i (b w) ∈ M'
        have h1 : U i (b w) = (U i * b * U' i) (U i w) := by
          show U i (b w) = U i (b (U' i (U i w)))
          rw [hU'a]
        rw [h1]
        exact hM' _ (hBU' i b hb) _ hw
      have hle'' : M ≤ M'.comap (U i) := by
        intro m hm
        show U i m ∈ M'
        apply hle
        show U' i (U i m) ∈ M
        rw [hU'a]
        exact hm
      rcases hMmax _ hinv'' hle'' with h | h
      · left
        apply le_antisymm
        · intro w hw
          show U' i w ∈ M
          rw [← h]
          show U i (U' i w) ∈ M'
          rw [hUa]
          exact hw
        · exact hle
      · right
        rw [eq_top_iff]
        intro w _
        have h2 : U' i w ∈ M'.comap (U i) := by rw [h]; exact Submodule.mem_top
        have h3 : U i (U' i w) ∈ M' := h2
        rwa [hUa] at h3)
    (fun w hw => hcap w hw)
  -- elements of the twisted pair sets
  have hRmk : ∀ j, ∀ b ∈ B, ∃ p ∈ twistedPairs B S M (U j) (U' j),
      (∀ s : S, ((p.1 s : S) : W) = b (s : W)) ∧
        ∀ w : W, p.2 (M.mkQ w) = M.mkQ (U' j (b (U j w))) := by
    intro j b hb
    have hle : M ≤ M.comap (U' j * b * U j) := fun m hm => hMinv _ (hBU j b hb) m hm
    refine ⟨(b.restrict (hSinv b hb), M.mapQ M (U' j * b * U j) hle), ⟨b, hb, ?_, ?_⟩, ?_, ?_⟩
    · intro s; rfl
    · intro w; rfl
    · intro s; rfl
    · intro w; rfl
  -- the twisted intertwiner spaces are finite-dimensional (Schur)
  have hfin : ∀ j, FiniteDimensional ℂ (intertwiners (twistedPairs B S M (U j) (U' j))) := by
    intro j
    have hS : ∀ S' : Submodule ℂ S,
        (∀ p ∈ twistedPairs B S M (U j) (U' j), ∀ s ∈ S', p.1 s ∈ S') → S' = ⊥ ∨ S' = ⊤ := by
      intro S' hS'
      have hinv : ∀ b ∈ B, ∀ w ∈ S'.map S.subtype, b w ∈ S'.map S.subtype := by
        intro b hb w hw
        obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.1 hw
        obtain ⟨p, hp, hp1, -⟩ := hRmk j b hb
        exact Submodule.mem_map.2 ⟨p.1 s, hS' p hp s hs, hp1 s⟩
      have hle : S'.map S.subtype ≤ S := by
        intro w hw
        obtain ⟨s, -, rfl⟩ := Submodule.mem_map.1 hw
        exact s.2
      rcases hSsimple _ hinv hle with h | h
      · left
        rw [eq_bot_iff]
        intro s hs
        have h1 : (s : W) ∈ S'.map S.subtype := Submodule.mem_map.2 ⟨s, hs, rfl⟩
        rw [h] at h1
        rw [Submodule.mem_bot]
        exact Subtype.ext ((Submodule.mem_bot ℂ).1 h1)
      · right
        rw [eq_top_iff]
        intro s _
        have h1 : (s : W) ∈ S'.map S.subtype := by rw [h]; exact s.2
        obtain ⟨s', hs', hss⟩ := Submodule.mem_map.1 h1
        have h2 : s' = s := Subtype.ext hss
        rw [← h2]
        exact hs'
    have hV : ∀ V' : Submodule ℂ (W ⧸ M),
        (∀ p ∈ twistedPairs B S M (U j) (U' j), ∀ v ∈ V', p.2 v ∈ V') → V' = ⊥ ∨ V' = ⊤ := by
      intro V' hV'
      have hinv : ∀ b ∈ B, ∀ w ∈ V'.comap M.mkQ, b w ∈ V'.comap M.mkQ := by
        intro b hb w hw
        obtain ⟨p, hp, -, hp2⟩ := hRmk j (U j * b * U' j) (hBU' j b hb)
        have h1 : p.2 (M.mkQ w) ∈ V' := hV' p hp (M.mkQ w) hw
        rw [hp2 w] at h1
        have h2 : U' j ((U j * b * U' j) (U j w)) = b w := by
          show U' j (U j (b (U' j (U j w)))) = b w
          rw [hU'a, hU'a]
        rw [h2] at h1
        exact h1
      have hle : M ≤ V'.comap M.mkQ := by
        intro m hm
        show M.mkQ m ∈ V'
        have h0 : M.mkQ m = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hm
        rw [h0]
        exact V'.zero_mem
      rcases hMmax _ hinv hle with h | h
      · left
        rw [eq_bot_iff]
        intro v hv
        obtain ⟨w, rfl⟩ := M.mkQ_surjective v
        have hw : w ∈ V'.comap M.mkQ := hv
        rw [h] at hw
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hw
      · right
        rw [eq_top_iff]
        intro v _
        obtain ⟨w, rfl⟩ := M.mkQ_surjective v
        have hw : w ∈ V'.comap M.mkQ := by rw [h]; exact Submodule.mem_top
        exact hw
    have hsch' : ∀ T : Module.End ℂ (W ⧸ M),
        (∀ p ∈ twistedPairs B S M (U j) (U' j), T * p.2 = p.2 * T) → ∃ c : ℂ, T = c • 1 := by
      intro T hT
      apply hsch T
      intro b hb w v hwv
      obtain ⟨p, hp, -, hp2⟩ := hRmk j (U j * b * U' j) (hBU' j b hb)
      have key : ∀ u : W, p.2 (M.mkQ u) = M.mkQ (b u) := by
        intro u
        rw [hp2 u]
        show M.mkQ (U' j (U j (b (U' j (U j u))))) = M.mkQ (b u)
        rw [hU'a, hU'a]
      have h1 : T (p.2 (M.mkQ w)) = p.2 (T (M.mkQ w)) :=
        LinearMap.congr_fun (hT p hp) (M.mkQ w)
      rw [key w, hwv, key v] at h1
      exact h1
    exact finiteDimensional_intertwiner (twistedPairs B S M (U j) (U' j)) hS hV hsch'
      (intertwiners (twistedPairs B S M (U j) (U' j))) (fun φ hφ p hp s => hφ p hp s)
  -- the components land in the intertwiner spaces
  have hF : ∀ k : ι × ι, ∀ x ∈ N, cliffF S M (U' k.2) (U k.1) (U' k.1) x
      ∈ intertwiners (twistedPairs B S M (U k.2) (U' k.2)) := by
    intro k x hx
    refine (mem_intertwiners _ _).2 ?_
    intro p hp s
    obtain ⟨b, hb, hp1, hp2⟩ := hp
    have hcomm : U' k.1 (x (U k.1 (b (s : W)))) = b (U' k.1 (x (U k.1 (s : W)))) :=
      LinearMap.congr_fun (hNB _ (hNc' k.1 x hx) b hb) (s : W)
    calc cliffF S M (U' k.2) (U k.1) (U' k.1) x (p.1 s)
        = M.mkQ (U' k.2 (U' k.1 (x (U k.1 ((p.1 s : S) : W))))) := rfl
      _ = M.mkQ (U' k.2 (b (U k.2 (U' k.2 (U' k.1 (x (U k.1 (s : W)))))))) := by
          rw [hp1 s, hcomm, hUa]
      _ = p.2 (M.mkQ (U' k.2 (U' k.1 (x (U k.1 (s : W)))))) := (hp2 _).symm
      _ = p.2 (cliffF S M (U' k.2) (U k.1) (U' k.1) x s) := rfl
  -- joint injectivity
  have hinj : ∀ x ∈ N, (∀ k : ι × ι, cliffF S M (U' k.2) (U k.1) (U' k.1) x = 0) → x = 0 := by
    intro x hx h0
    apply hgen S hSne hSinv x hx
    intro i s hs
    have h1 : U' i (x (U i s)) = 0 := by
      apply hcap
      intro j
      have h2 := LinearMap.congr_fun (h0 (i, j)) ⟨s, hs⟩
      have h3 : M.mkQ (U' j (U' i (x (U i s)))) = 0 := h2
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
      exact h3
    have h4 : U i (U' i (x (U i s))) = 0 := by rw [h1, map_zero]
    rwa [hUa] at h4
  have : ∀ k : ι × ι, FiniteDimensional ℂ
      (intertwiners (twistedPairs B S M (U k.2) (U' k.2))) := fun k => hfin k.2
  exact finite_of_injective_family N (κ := ι × ι) (V := fun _ => S →ₗ[ℂ] W ⧸ M)
    (fun k : ι × ι => cliffF S M (U' k.2) (U k.1) (U' k.1))
    (fun k : ι × ι => intertwiners (twistedPairs B S M (U k.2) (U' k.2))) hF hinj

/-- spanning: if `A` is irreducible, every `a ∈ A` is `∑ q, U q * b q` with `b q ∈ B`, and
`A * U i ⊆ A`, then an operator vanishing on all `U i S` (`S ≠ 0` a `B`-invariant subspace) is 0. -/
theorem gen_of_irr {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} [Fintype ι]
    [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU' : ∀ i, U' i * U i = 1)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ q, b q ∈ B) ∧ a = ∑ q, U q * b q)
    (hAU : ∀ a ∈ A, ∀ i, a * U i ∈ A)
    (S : Submodule ℂ W) (hSne : S ≠ ⊥) (hSinv : ∀ b ∈ B, ∀ w ∈ S, b w ∈ S)
    (x : Module.End ℂ W) (hx : ∀ i, ∀ s ∈ S, x (U i s) = 0) : x = 0 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Submodule ℂ W,
      T = Submodule.span ℂ {w | ∃ i, ∃ s ∈ S, w = U i s} := ⟨_, rfl⟩
  have hgenT : ∀ i, ∀ s ∈ S, U i s ∈ T := fun i s hs => by
    rw [hT]
    exact Submodule.subset_span ⟨i, s, hs, rfl⟩
  have hTle : ∀ P : Submodule ℂ W, (∀ i, ∀ s ∈ S, U i s ∈ P) → T ≤ P := by
    intro P hP
    rw [hT]
    apply Submodule.span_le.2
    rintro w ⟨i, s, hs, rfl⟩
    exact hP i s hs
  have hTinv : ∀ a ∈ A, ∀ w ∈ T, a w ∈ T := by
    intro a ha w hw
    have hle : T ≤ T.comap a := by
      apply hTle
      intro i s hs
      show a (U i s) ∈ T
      obtain ⟨b, hb, hab⟩ := hAdec (a * U i) (hAU a ha i)
      have h1 : a (U i s) = ∑ q, U q (b q s) := by
        have h := LinearMap.congr_fun hab s
        rw [LinearMap.sum_apply] at h
        exact h
      rw [h1]
      exact Submodule.sum_mem _ (fun q _ => hgenT q (b q s) (hSinv _ (hb q) s hs))
    exact hle hw
  have hTker : T ≤ LinearMap.ker x :=
    hTle _ (fun i s hs => LinearMap.mem_ker.2 (hx i s hs))
  rcases hirr T hTinv with h | h
  · exfalso
    obtain ⟨s0, hs0S, hs0⟩ := (Submodule.ne_bot_iff S).1 hSne
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hmem : U i s0 ∈ T := hgenT i s0 hs0S
    rw [h] at hmem
    have h0 : U i s0 = 0 := (Submodule.mem_bot ℂ).1 hmem
    have h1 : U' i (U i s0) = s0 := LinearMap.congr_fun (hU' i) s0
    rw [h0, map_zero] at h1
    exact hs0 h1.symm
  · apply LinearMap.ext
    intro w
    have hw : w ∈ T := by rw [h]; exact Submodule.mem_top
    exact LinearMap.mem_ker.1 (hTker hw)

/-- S3.5a COMBINED ABSTRACT THEOREM, weak form: the hypotheses of `finite_of_clifford` plus those
of `local_abstract` (without finite-dimensionality of `N`). -/
theorem local_abstract_clifford' {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
    [Fintype ι] [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B) (hBU' : ∀ j, ∀ b ∈ B, U j * b * U' j ∈ B)
    (M : Submodule ℂ W) (hMinv : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M)
    (hMmax : ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤)
    (hcap : ∀ w : W, (∀ i, U' i w ∈ M) → w = 0)
    (hsch : ∀ T : Module.End ℂ (W ⧸ M),
      (∀ b ∈ B, ∀ w v : W, T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) →
        ∃ c : ℂ, T = c • 1)
    (N : Submodule ℂ (Module.End ℂ W)) (hNB : ∀ x ∈ N, ∀ b ∈ B, x * b = b * x)
    (hNmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hNc : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hN0 : ∀ x ∈ N, ∑ i, U i * x * U' i = 0)
    (hgen : ∀ S : Submodule ℂ W, S ≠ ⊥ → (∀ b ∈ B, ∀ w ∈ S, b w ∈ S) →
      ∀ x ∈ N, (∀ i, ∀ s ∈ S, x (U i s) = 0) → x = 0)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hK : ∀ a ∈ A, ∀ w : W, (∀ x ∈ N, x w = 0) → ∀ x ∈ N, x (a w) = 0) : ∀ x ∈ N, x = 0 := by
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · intro x _
    apply LinearMap.ext
    intro w
    exact Subsingleton.elim _ _
  · have : FiniteDimensional ℂ N :=
      finite_of_clifford B U U' hU hU' hBU hBU' M hMinv hMmax hcap hsch N hNB hNc' hgen
    exact local_abstract A U U' hU hU' N hNmul hNc hNc' hN0 hirr hK

/-- S3.5 COMBINED ABSTRACT THEOREM (the form the group side applies): `A` irreducible on `W`,
every `a ∈ A` is `∑ q, U q * b q` with `b q ∈ B`, `A * U i ⊆ A`, `B` stable under the conjugations
by the `U i`; `M` a maximal `B`-invariant subspace whose translates have zero intersection and
with scalar `B`-endomorphisms of `W ⧸ M`; `N` a space of operators commuting with `B`, closed
under composition and the conjugations, with vanishing transfer.  Then `N = 0`. -/
theorem local_abstract_clifford {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
    [Fintype ι] [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B) (hBU' : ∀ j, ∀ b ∈ B, U j * b * U' j ∈ B)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ q, b q ∈ B) ∧ a = ∑ q, U q * b q)
    (hAU : ∀ a ∈ A, ∀ i, a * U i ∈ A)
    (M : Submodule ℂ W) (hMinv : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M)
    (hMmax : ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤)
    (hcap : ∀ w : W, (∀ i, U' i w ∈ M) → w = 0)
    (hsch : ∀ T : Module.End ℂ (W ⧸ M),
      (∀ b ∈ B, ∀ w v : W, T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) →
        ∃ c : ℂ, T = c • 1)
    (N : Submodule ℂ (Module.End ℂ W)) (hNB : ∀ x ∈ N, ∀ b ∈ B, x * b = b * x)
    (hNmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hNc : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hN0 : ∀ x ∈ N, ∑ i, U i * x * U' i = 0) : ∀ x ∈ N, x = 0 := by
  have hUa : ∀ i w, U i (U' i w) = w := fun i w => LinearMap.congr_fun (hU i) w
  have hK : ∀ a ∈ A, ∀ w : W, (∀ x ∈ N, x w = 0) → ∀ x ∈ N, x (a w) = 0 := by
    intro a ha w hw x hx
    obtain ⟨b, hb, hab⟩ := hAdec a ha
    have h1 : a w = ∑ q, U q (b q w) := by
      have h := LinearMap.congr_fun hab w
      rw [LinearMap.sum_apply] at h
      exact h
    rw [h1, map_sum]
    apply Finset.sum_eq_zero
    intro q _
    have hy := hNc' q x hx
    have hcomm : (U' q * x * U q) (b q w) = b q ((U' q * x * U q) w) :=
      LinearMap.congr_fun (hNB _ hy (b q) (hb q)) w
    have h2 : U' q (x (U q (b q w))) = 0 := by
      have h3 : (U' q * x * U q) (b q w) = 0 := by rw [hcomm, hw _ hy, map_zero]
      exact h3
    have h4 : U q (U' q (x (U q (b q w)))) = 0 := by rw [h2, map_zero]
    rwa [hUa] at h4
  exact local_abstract_clifford' A B U U' hU hU' hBU hBU' M hMinv hMmax hcap hsch N hNB hNmul
    hNc hNc' hN0
    (fun S hSne hSinv x _ hx => gen_of_irr A B U U' hU' hirr hAdec hAU S hSne hSinv x hx)
    hirr hK

/-- S3.6 (F3, abstract): the intersection of the translates `U i M` of a proper `B`-invariant
subspace `M` is `A`-invariant and proper, hence zero. -/
theorem cap_of_irr {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} [Fintype ι]
    [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ q, b q ∈ B) ∧ a = ∑ q, U q * b q)
    (hAUl : ∀ a ∈ A, ∀ i, U' i * a ∈ A)
    (hUinv : ∀ q, ∃ k, U q * U k ∈ B)
    (M : Submodule ℂ W) (hMinv : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M) (hMne : M ≠ ⊤) :
    ∀ w : W, (∀ i, U' i w ∈ M) → w = 0 := by
  classical
  have hUa : ∀ i w, U i (U' i w) = w := fun i w => LinearMap.congr_fun (hU i) w
  have hU'a : ∀ i w, U' i (U i w) = w := fun i w => LinearMap.congr_fun (hU' i) w
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ W, ∀ w, w ∈ K ↔ ∀ i, U' i w ∈ M :=
    ⟨⨅ i, M.comap (U' i), fun w => by simp only [Submodule.mem_iInf, Submodule.mem_comap]⟩
  have hKinv : ∀ a ∈ A, ∀ w ∈ K, a w ∈ K := by
    intro a ha w hw
    rw [hK] at hw ⊢
    intro i
    obtain ⟨b, hb, hab⟩ := hAdec (U' i * a) (hAUl a ha i)
    have h1 : U' i (a w) = ∑ q, U q (b q w) := by
      have h := LinearMap.congr_fun hab w
      rw [LinearMap.sum_apply] at h
      exact h
    rw [h1]
    refine Submodule.sum_mem _ (fun q _ => ?_)
    obtain ⟨k, hk⟩ := hUinv q
    have h2 : U q (b q w) = (U q * U k) ((U' k * b q * U k) (U' k w)) := by
      show U q (b q w) = U q (U k (U' k (b q (U k (U' k w)))))
      rw [hUa, hUa]
    rw [h2]
    exact hMinv _ hk _ (hMinv _ (hBU k _ (hb q)) _ (hw k))
  intro w hw
  rcases hirr K hKinv with h | h
  · have hwK : w ∈ K := (hK w).2 hw
    rw [h] at hwK
    exact (Submodule.mem_bot ℂ).1 hwK
  · exfalso
    apply hMne
    rw [eq_top_iff]
    intro m _
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hmem : U i m ∈ K := by rw [h]; exact Submodule.mem_top
    have h3 := (hK (U i m)).1 hmem i
    rwa [hU'a] at h3

/-- S3.5b: `local_abstract_clifford` with `hcap` derived by `cap_of_irr` from properness of `M`
(`hMne`), `U' i * A ⊆ A` (`hAUl`) and `∀ q, ∃ k, U q * U k ∈ B` (`hUinv`). -/
theorem local_abstract_clifford2 {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
    [Fintype ι] [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B) (hBU' : ∀ j, ∀ b ∈ B, U j * b * U' j ∈ B)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ q, b q ∈ B) ∧ a = ∑ q, U q * b q)
    (hAU : ∀ a ∈ A, ∀ i, a * U i ∈ A) (hAUl : ∀ a ∈ A, ∀ i, U' i * a ∈ A)
    (hUinv : ∀ q, ∃ k, U q * U k ∈ B)
    (M : Submodule ℂ W) (hMinv : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M) (hMne : M ≠ ⊤)
    (hMmax : ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤)
    (hsch : ∀ T : Module.End ℂ (W ⧸ M),
      (∀ b ∈ B, ∀ w v : W, T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) →
        ∃ c : ℂ, T = c • 1)
    (N : Submodule ℂ (Module.End ℂ W)) (hNB : ∀ x ∈ N, ∀ b ∈ B, x * b = b * x)
    (hNmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hNc : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hN0 : ∀ x ∈ N, ∑ i, U i * x * U' i = 0) : ∀ x ∈ N, x = 0 :=
  local_abstract_clifford A B U U' hU hU' hBU hBU' hirr hAdec hAU M hMinv hMmax
    (cap_of_irr A B U U' hU hU' hBU hirr hAdec hAUl hUinv M hMinv hMne) hsch N hNB hNmul hNc
    hNc' hN0

/-- S3.7 (F2, abstract, Zorn): if finitely many vectors generate `W` as a `B`-module and `W ≠ 0`,
there is a maximal proper `B`-invariant subspace. -/
theorem exists_maximal_invariant {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (B : Set (Module.End ℂ W)) (g : Finset W)
    (hg : ∀ S : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ S, b w ∈ S) → (∀ v ∈ g, v ∈ S) → S = ⊤) :
    ∃ M : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧ M ≠ ⊤ ∧
      ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤ := by
  classical
  have hbt : (⊥ : Submodule ℂ W) ≠ ⊤ := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro h
    have hmem : w ∈ (⊥ : Submodule ℂ W) := by rw [h]; exact Submodule.mem_top
    exact hw ((Submodule.mem_bot ℂ).1 hmem)
  obtain ⟨M, hM⟩ := zorn_le₀ {M : Submodule ℂ W | (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧ M ≠ ⊤} (by
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with hce | hcne
    · refine ⟨⊥, ⟨fun b _ w hw => ?_, hbt⟩, fun z hz => ?_⟩
      · rw [Submodule.mem_bot] at hw ⊢
        rw [hw, map_zero]
      · rw [hce] at hz
        exact absurd hz (by simp)
    · have hmem : ∀ w, w ∈ sSup c ↔ ∃ S ∈ c, w ∈ S := fun w =>
        Submodule.mem_sSup_of_directed hcne hchain.directedOn
      refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
      · intro b hb w hw
        obtain ⟨S, hS, hwS⟩ := (hmem w).1 hw
        exact (hmem _).2 ⟨S, hS, (hc hS).1 b hb w hwS⟩
      · intro htop
        have hall : ∀ t : Finset W, (∀ v ∈ t, ∃ S ∈ c, v ∈ S) → ∃ S ∈ c, ∀ v ∈ t, v ∈ S := by
          intro t
          refine Finset.induction_on t ?_ ?_
          · intro _
            obtain ⟨S, hS⟩ := hcne
            exact ⟨S, hS, fun v hv => absurd hv (by simp)⟩
          · intro a t _ ih h
            obtain ⟨S1, hS1, h1⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
            obtain ⟨S2, hS2, h2⟩ := h a (Finset.mem_insert_self a t)
            rcases hchain.total hS1 hS2 with hle | hle
            · refine ⟨S2, hS2, fun v hv => ?_⟩
              rcases Finset.mem_insert.1 hv with hva | hvt
              · rw [hva]; exact h2
              · exact hle (h1 v hvt)
            · refine ⟨S1, hS1, fun v hv => ?_⟩
              rcases Finset.mem_insert.1 hv with hva | hvt
              · rw [hva]; exact hle h2
              · exact h1 v hvt
        obtain ⟨S, hS, hSg⟩ := hall g (fun v _ => (hmem v).1 (by rw [htop]; exact Submodule.mem_top))
        exact (hc hS).2 (hg S (hc hS).1 hSg))
  refine ⟨M, hM.1.1, hM.1.2, ?_⟩
  intro M' hM' hle
  by_cases htop : M' = ⊤
  · exact Or.inr htop
  · exact Or.inl (le_antisymm (hM.2
      (show M' ∈ {M : Submodule ℂ W | (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧ M ≠ ⊤} from ⟨hM', htop⟩)
      hle) hle)

/-- S3.5c COMBINED ABSTRACT THEOREM, strongest form: `M` (F2), `hcap` (F3), `hK`, spanning and
finite-dimensionality are all produced inside; only Schur (`hsch`, for every maximal proper
`B`-invariant `M`) and the operator calculus remain as hypotheses. -/
theorem local_abstract_clifford3 {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*}
    [Fintype ι] [Nonempty ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W)
    (hU : ∀ i, U i * U' i = 1) (hU' : ∀ i, U' i * U i = 1)
    (hBU : ∀ j, ∀ b ∈ B, U' j * b * U j ∈ B) (hBU' : ∀ j, ∀ b ∈ B, U j * b * U' j ∈ B)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ q, b q ∈ B) ∧ a = ∑ q, U q * b q)
    (hA1 : (1 : Module.End ℂ W) ∈ A) (hAmul : ∀ a ∈ A, ∀ a' ∈ A, a * a' ∈ A)
    (hUA : ∀ i, U i ∈ A) (hU'A : ∀ i, U' i ∈ A)
    (hUinv : ∀ q, ∃ k, U q * U k ∈ B)
    (hsch : ∀ M : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) → M ≠ ⊤ →
      (∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤) →
      ∀ T : Module.End ℂ (W ⧸ M),
        (∀ b ∈ B, ∀ w v : W, T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) →
          ∃ c : ℂ, T = c • 1)
    (N : Submodule ℂ (Module.End ℂ W)) (hNB : ∀ x ∈ N, ∀ b ∈ B, x * b = b * x)
    (hNmul : ∀ x ∈ N, ∀ y ∈ N, x * y ∈ N)
    (hNc : ∀ i, ∀ x ∈ N, U i * x * U' i ∈ N) (hNc' : ∀ i, ∀ x ∈ N, U' i * x * U i ∈ N)
    (hN0 : ∀ x ∈ N, ∑ i, U i * x * U' i = 0) : ∀ x ∈ N, x = 0 := by
  classical
  rcases subsingleton_or_nontrivial W with hsub | hnt
  · intro x _
    apply LinearMap.ext
    intro w
    exact Subsingleton.elim _ _
  have hU'a : ∀ i w, U' i (U i w) = w := fun i w => LinearMap.congr_fun (hU' i) w
  obtain ⟨w0, hw0⟩ := exists_ne (0 : W)
  obtain ⟨M, hMinv, hMne, hMmax⟩ := exists_maximal_invariant B
    (Finset.univ.image (fun q => U q w0)) (by
    intro S hSinv hSg
    have hUw : ∀ q, U q w0 ∈ S := fun q =>
      hSg _ (Finset.mem_image.2 ⟨q, Finset.mem_univ q, rfl⟩)
    obtain ⟨T, hT⟩ : ∃ T : Submodule ℂ W, ∀ w, w ∈ T ↔ ∀ a ∈ A, a w ∈ S :=
      ⟨{ carrier := {w | ∀ a ∈ A, a w ∈ S}
         add_mem' := fun {x y} hx hy a ha => by
           rw [map_add]; exact S.add_mem (hx a ha) (hy a ha)
         zero_mem' := fun a _ => by rw [map_zero]; exact S.zero_mem
         smul_mem' := fun c x hx a ha => by
           rw [map_smul]; exact S.smul_mem c (hx a ha) }, fun w => Iff.rfl⟩
    have hTinv : ∀ a ∈ A, ∀ w ∈ T, a w ∈ T := by
      intro a ha w hw
      rw [hT] at hw ⊢
      intro a' ha'
      exact hw (a' * a) (hAmul a' ha' a ha)
    have hw0T : w0 ∈ T := by
      rw [hT]
      intro a ha
      obtain ⟨b, hb, hab⟩ := hAdec a ha
      have h1 : a w0 = ∑ q, U q (b q w0) := by
        have h := LinearMap.congr_fun hab w0
        rw [LinearMap.sum_apply] at h
        exact h
      rw [h1]
      refine Submodule.sum_mem _ (fun q _ => ?_)
      have h2 : U q (b q w0) = (U q * b q * U' q) (U q w0) := by
        show U q (b q w0) = U q (b q (U' q (U q w0)))
        rw [hU'a]
      rw [h2]
      exact hSinv _ (hBU' q _ (hb q)) _ (hUw q)
    rcases hirr T hTinv with h | h
    · exfalso
      rw [h] at hw0T
      exact hw0 ((Submodule.mem_bot ℂ).1 hw0T)
    · rw [eq_top_iff]
      intro w _
      have hw : w ∈ T := by rw [h]; exact Submodule.mem_top
      have h3 : (1 : Module.End ℂ W) w ∈ S := (hT w).1 hw 1 hA1
      exact h3)
  exact local_abstract_clifford2 A B U U' hU hU' hBU hBU' hirr hAdec
    (fun a ha i => hAmul a ha _ (hUA i)) (fun a ha i => hAmul _ (hU'A i) a ha) hUinv M hMinv
    hMne hMmax (hsch M hMinv hMne hMmax) N hNB hNmul hNc hNc' hN0

end MO104559L

/-! # MERGE M3: S4b new part (from mo-104559-c2.s4b.lean lines 2995-end; two names renamed) -/


/-! # SLICE S4b: group-free part (identical to mo-104559-c2.s4b0.lean) -/

/-!
# SLICE S4b (= S4.5), group-free part: F1 (Schur + Gelfand–Mazur), F2 (Zorn), F3 (intersection)

All statements are about a complex vector space with a set of operators; no group appears.
See "SLICE S4b PLAN" / "SLICE S4b" in the plan file for how the concrete slice instantiates them.
-/

namespace MO104559L

/-- Schur: an operator commuting with an irreducible set of operators is `0` or bijective. -/
theorem schur_zero_or_bijective {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Bs : Set (Module.End ℂ V))
    (hirr : ∀ S : Submodule ℂ V, (∀ b ∈ Bs, ∀ v ∈ S, b v ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : Module.End ℂ V) (hT : ∀ b ∈ Bs, T * b = b * T) : T = 0 ∨ Function.Bijective T := by
  have hk : ∀ b ∈ Bs, ∀ v ∈ LinearMap.ker T, b v ∈ LinearMap.ker T := by
    intro b hb v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h : T (b v) = b (T v) := LinearMap.congr_fun (hT b hb) v
    rw [h, hv, map_zero]
  have hr : ∀ b ∈ Bs, ∀ v ∈ LinearMap.range T, b v ∈ LinearMap.range T := by
    rintro b hb _ ⟨u, rfl⟩
    have h : T (b u) = b (T u) := LinearMap.congr_fun (hT b hb) u
    exact ⟨b u, h⟩
  rcases hirr _ hk with h1 | h1
  · rcases hirr _ hr with h2 | h2
    · left
      exact LinearMap.range_eq_bot.mp h2
    · right
      exact ⟨LinearMap.ker_eq_bot.mp h1, LinearMap.range_eq_top.mp h2⟩
  · left
    exact LinearMap.ker_eq_top.mp h1

/-- **F1, abstract form** (Gelfand–Mazur for a simple cyclic module of a Banach space of operators).
`Λ` is a Banach space acting on `V` through the linear map `β`; `Lm a`, `Rm b` are the bounded left and
right multiplications; `e` is the unit; `hneu` is the Neumann series ("`l` close to `e` is left
invertible").  Then every endomorphism of the simple module `V` commuting with `β` is a scalar. -/
theorem scalar_of_banach_cyclic {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    [CompleteSpace Λ] {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (β : Λ →ₗ[ℂ] Module.End ℂ V) (e : Λ) (he : β e = 1)
    (Lm Rm : Λ → (Λ →L[ℂ] Λ))
    (hLm : ∀ a l, β (Lm a l) = β a * β l) (hRm : ∀ b l, β (Rm b l) = β l * β b)
    (hirr : ∀ S : Submodule ℂ V, (∀ l, ∀ v ∈ S, β l v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hneu : ∀ l : Λ, ‖e - l‖ < 1 → ∃ c : Λ, β c * β l = 1)
    (T : Module.End ℂ V) (hT : ∀ l, T * β l = β l * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ V) := by
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Λ →ₗ[ℂ] V, ∀ l, Ψ l = β l v0 :=
    ⟨(LinearMap.applyₗ v0).comp β, fun l => rfl⟩
  have hΨe : Ψ e = v0 := by rw [hΨ, he]; rfl
  have hΨL : ∀ a l, Ψ (Lm a l) = β a (Ψ l) := by
    intro a l
    rw [hΨ, hΨ, hLm]
    rfl
  have hΨR : ∀ b l, Ψ (Rm b l) = β l (Ψ b) := by
    intro b l
    rw [hΨ, hΨ, hRm]
    rfl
  -- (F1a) `Ψ` is onto
  have hsurj : Function.Surjective Ψ := by
    have hinv : ∀ l, ∀ v ∈ LinearMap.range Ψ, β l v ∈ LinearMap.range Ψ := by
      rintro a _ ⟨l, rfl⟩
      exact ⟨Lm a l, hΨL a l⟩
    rcases hirr _ hinv with h | h
    · exfalso
      have hmem : v0 ∈ LinearMap.range Ψ := ⟨e, hΨe⟩
      rw [h, Submodule.mem_bot] at hmem
      exact hv0 hmem
    · exact LinearMap.range_eq_top.mp h
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ Λ, K = LinearMap.ker Ψ := ⟨_, rfl⟩
  have hmemK : ∀ x, x ∈ K ↔ Ψ x = 0 := by
    intro x
    rw [hK]
    exact LinearMap.mem_ker
  -- (F1b) the kernel is closed
  have hclosed : IsClosed (K : Set Λ) := by
    have hinv : ∀ l, ∀ v ∈ K.topologicalClosure.map Ψ, β l v ∈ K.topologicalClosure.map Ψ := by
      rintro a _ ⟨k, hk, rfl⟩
      have hk' : k ∈ closure (K : Set Λ) := hk
      have h2 : Lm a k ∈ closure (K : Set Λ) :=
        map_mem_closure (Lm a).continuous hk' (fun l hl => by
          show Lm a l ∈ K
          rw [hmemK, hΨL, (hmemK l).mp hl, map_zero])
      exact ⟨Lm a k, h2, hΨL a k⟩
    rcases hirr _ hinv with h | h
    · have hle : K.topologicalClosure ≤ K := by
        intro k hk
        have hmem : Ψ k ∈ K.topologicalClosure.map Ψ := ⟨k, hk, rfl⟩
        rw [h, Submodule.mem_bot] at hmem
        exact (hmemK k).mpr hmem
      have heq : K.topologicalClosure = K := le_antisymm hle K.le_topologicalClosure
      rw [← heq]
      exact K.isClosed_topologicalClosure
    · exfalso
      have hv : v0 ∈ K.topologicalClosure.map Ψ := by rw [h]; trivial
      obtain ⟨k, hk, hkv⟩ := hv
      have hek : e - k ∈ K := by
        rw [hmemK, map_sub, hΨe, hkv, sub_self]
      have he' : e ∈ K.topologicalClosure := by
        have h3 := K.topologicalClosure.add_mem (K.le_topologicalClosure hek) hk
        rwa [sub_add_cancel] at h3
      have he'' : e ∈ closure (K : Set Λ) := he'
      obtain ⟨l, hl, hlt⟩ := Metric.mem_closure_iff.mp he'' 1 one_pos
      rw [dist_eq_norm] at hlt
      obtain ⟨c, hc⟩ := hneu l hlt
      apply hv0
      have h1 : β c (β l v0) = v0 := by
        have h4 : (β c * β l) v0 = v0 := by rw [hc]; rfl
        exact h4
      rw [← h1, ← hΨ, (hmemK l).mp hl, map_zero]
  -- (F1c) Gelfand–Mazur on the Banach space `Λ ⧸ K`
  obtain ⟨b0, hb0⟩ := hsurj (T v0)
  have hTΨ : ∀ l, Ψ (Rm b0 l) = T (Ψ l) := by
    intro l
    rw [hΨR, hb0, hΨ]
    have h : T (β l v0) = β l (T v0) := LinearMap.congr_fun (hT l) v0
    exact h.symm
  by_contra hcon
  have hcon' : ∀ c : ℂ, T ≠ c • (1 : Module.End ℂ V) := fun c hc => hcon ⟨c, hc⟩
  have : IsClosed (K : Set Λ) := hclosed
  let T' : (Λ ⧸ K) →L[ℂ] (Λ ⧸ K) :=
    K.liftQL (K.mkQL.comp (Rm b0)) (fun l hl => by
      show K.mkQL (Rm b0 l) = 0
      refine (Submodule.Quotient.mk_eq_zero K).mpr ?_
      rw [hmemK, hTΨ, (hmemK l).mp hl, map_zero])
  have hT' : ∀ f : Λ, T' (K.mkQL f) = K.mkQL (Rm b0 f) := fun f => rfl
  have hsurjq : Function.Surjective K.mkQL := K.mkQ_surjective
  have hd : K.mkQL e ≠ 0 := by
    intro h0
    have h5 := (Submodule.Quotient.mk_eq_zero K).mp h0
    rw [hmemK, hΨe] at h5
    exact hv0 h5
  have : Nontrivial (Λ ⧸ K) := ⟨⟨_, 0, hd⟩⟩
  obtain ⟨μ, hμ⟩ := spectrum.nonempty T'
  rw [spectrum.mem_iff] at hμ
  apply hμ
  have hD : Function.Bijective (μ • (1 : Module.End ℂ V) - T) := by
    rcases schur_zero_or_bijective (Set.range β)
      (fun S hS => hirr S (fun l v hv => hS _ ⟨l, rfl⟩ v hv))
      (μ • (1 : Module.End ℂ V) - T) (by
        rintro _ ⟨l, rfl⟩
        rw [sub_mul, mul_sub, hT l, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]) with h | h
    · exact absurd (sub_eq_zero.mp h).symm (hcon' μ)
    · exact h
  have hval : ∀ f : Λ, (algebraMap ℂ ((Λ ⧸ K) →L[ℂ] (Λ ⧸ K)) μ - T') (K.mkQL f)
      = K.mkQL (μ • f - Rm b0 f) := by
    intro f
    have e1 : (algebraMap ℂ ((Λ ⧸ K) →L[ℂ] (Λ ⧸ K)) μ - T') (K.mkQL f)
        = μ • K.mkQL f - T' (K.mkQL f) := by
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [e1, hT', ← K.mkQL.map_smul μ f, ← K.mkQL.map_sub]
  have hΨD : ∀ f : Λ, Ψ (μ • f - Rm b0 f) = (μ • (1 : Module.End ℂ V) - T) (Ψ f) := by
    intro f
    rw [map_sub, map_smul, hTΨ]
    rfl
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨f, rfl⟩ := hsurjq v
    rw [hval] at hv
    have h1 : μ • f - Rm b0 f ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hv
    rw [hmemK, hΨD] at h1
    have h2 : Ψ f = 0 := hD.1 (by rw [h1, map_zero])
    exact (Submodule.Quotient.mk_eq_zero K).mpr ((hmemK f).mpr h2)
  · intro w
    obtain ⟨g, rfl⟩ := hsurjq w
    obtain ⟨v, hv⟩ := hD.2 (Ψ g)
    obtain ⟨f, rfl⟩ := hsurj v
    refine ⟨K.mkQL f, ?_⟩
    rw [hval, ← sub_eq_zero, ← K.mkQL.map_sub]
    refine (Submodule.Quotient.mk_eq_zero K).mpr ?_
    rw [hmemK, map_sub, hΨD, hv, sub_self]

/-- **F2, abstract form** (Zorn): a nonzero space which is generated, as a `B`-invariant subspace, by
finitely many vectors has a maximal proper `B`-invariant subspace. -/
theorem exists_maximal_invariantB {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (B : Set (Module.End ℂ W)) (gen : Finset W)
    (hgen : ∀ S : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ S, b w ∈ S) → (∀ g ∈ gen, g ∈ S) → S = ⊤) :
    ∃ M : Submodule ℂ W, M ≠ ⊤ ∧ (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧
      ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤ := by
  classical
  have hz : ∃ m, Maximal (· ∈ {S : Submodule ℂ W | S ≠ ⊤ ∧ ∀ b ∈ B, ∀ w ∈ S, b w ∈ S}) m := by
    apply zorn_le₀
    intro c hc hchain
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⊥, ⟨bot_ne_top, fun b _ w hw => ?_⟩, fun z hz => by simp at hz⟩
      rw [Submodule.mem_bot] at hw ⊢
      rw [hw, map_zero]
    · have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
      refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
      · intro htop
        have key : ∀ t : Finset W, (∀ g ∈ t, g ∈ sSup c) → ∃ S ∈ c, ∀ g ∈ t, g ∈ S := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            intro _
            obtain ⟨S, hS⟩ := hne
            exact ⟨S, hS, fun g hg => by simp at hg⟩
          | insert a t ha ih =>
            intro h
            obtain ⟨S1, hS1, h1⟩ := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
            obtain ⟨S2, hS2, h2⟩ :=
              (Submodule.mem_sSup_of_directed hne hdir).mp (h a (Finset.mem_insert_self a t))
            rcases hchain.total hS1 hS2 with h12 | h21
            · refine ⟨S2, hS2, fun g hg => ?_⟩
              rcases Finset.mem_insert.mp hg with rfl | hg
              · exact h2
              · exact h12 (h1 g hg)
            · refine ⟨S1, hS1, fun g hg => ?_⟩
              rcases Finset.mem_insert.mp hg with rfl | hg
              · exact h21 h2
              · exact h1 g hg
        obtain ⟨S, hS, hgS⟩ := key gen (fun g _ => by rw [htop]; trivial)
        exact (hc hS).1 (hgen S (hc hS).2 hgS)
      · intro b hb w hw
        obtain ⟨S, hS, hwS⟩ := (Submodule.mem_sSup_of_directed hne hdir).mp hw
        exact (Submodule.mem_sSup_of_directed hne hdir).mpr ⟨S, hS, (hc hS).2 b hb w hwS⟩
  obtain ⟨M, hM⟩ := hz
  refine ⟨M, hM.1.1, hM.1.2, fun M' hM' hle => ?_⟩
  by_cases htop : M' = ⊤
  · exact Or.inr htop
  · left
    exact le_antisymm (hM.2 ⟨htop, hM'⟩ hle) hle

/-- **F3, abstract form**: if `M` is a proper `B`-invariant subspace, `A` acts irreducibly, and every
`U' q * a` (`a ∈ A`) is a sum of terms `b * U' r` with `b ∈ B`, then `⋂_q (U' q)⁻¹ M = 0`. -/
theorem cap_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W] {ι : Type*} [Fintype ι]
    (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W) (i0 : ι) (hU' : U' i0 * U i0 = 1)
    (M : Submodule ℂ W) (hMtop : M ≠ ⊤) (hM : ∀ b ∈ B, ∀ w ∈ M, b w ∈ M)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdec : ∀ a ∈ A, ∀ q : ι, ∃ (b : ι → Module.End ℂ W) (σ : ι → ι), (∀ r, b r ∈ B) ∧
      U' q * a = ∑ r, b r * U' (σ r)) :
    ∀ w : W, (∀ q, U' q w ∈ M) → w = 0 := by
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ W, ∀ w, w ∈ K ↔ ∀ q, U' q w ∈ M :=
    ⟨⨅ q, M.comap (U' q), fun w => by simp only [Submodule.mem_iInf, Submodule.mem_comap]⟩
  have hinv : ∀ a ∈ A, ∀ w ∈ K, a w ∈ K := by
    intro a ha w hw
    rw [hK] at hw ⊢
    intro q
    obtain ⟨b, σ, hb, hq⟩ := hdec a ha q
    have h : U' q (a w) = (∑ r, b r * U' (σ r)) w := LinearMap.congr_fun hq w
    rw [h, LinearMap.sum_apply]
    exact M.sum_mem (fun r _ => hM _ (hb r) _ (hw (σ r)))
  intro w hw
  rcases hirr K hinv with h | h
  · have hmem : w ∈ K := (hK w).mpr hw
    rw [h, Submodule.mem_bot] at hmem
    exact hmem
  · exfalso
    apply hMtop
    rw [eq_top_iff]
    intro v _
    have hv : U i0 v ∈ K := by rw [h]; trivial
    have h2 := (hK _).mp hv i0
    have h3 : U' i0 (U i0 v) = v := LinearMap.congr_fun hU' v
    rwa [h3] at h2

/-- **F2, sum form**: if `w0` is cyclic for `A` and every `a ∈ A` is a sum `∑ r, b r * U r` with
`b r ∈ B` (finitely many `U r`), then there is a maximal proper `B`-invariant subspace. -/
theorem exists_maximal_of_dec {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    {ι : Type*} [Fintype ι] (A B : Set (Module.End ℂ W)) (U : ι → Module.End ℂ W) (w0 : W)
    (hcyc : ∀ w : W, ∃ a ∈ A, a w0 = w)
    (hdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ r, b r ∈ B) ∧ a = ∑ r, b r * U r) :
    ∃ M : Submodule ℂ W, M ≠ ⊤ ∧ (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧
      ∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤ := by
  classical
  refine exists_maximal_invariantB B (Finset.univ.image (fun r => U r w0)) (fun S hS hg => ?_)
  rw [eq_top_iff]
  intro w _
  obtain ⟨a, ha, rfl⟩ := hcyc w
  obtain ⟨b, hb, hab⟩ := hdec a ha
  rw [hab, LinearMap.sum_apply]
  exact S.sum_mem (fun r _ => hS _ (hb r) _ (hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))))

/-- **F2 + F3 in one call** (sum form): `A` irreducible with cyclic vector `w0`, closed under left
multiplication by the `U' q`, and every `a ∈ A` a sum `∑ r, b r * U' r` with `b r ∈ B`.  Then there is
a maximal proper `B`-invariant subspace `M` with `⋂_q (U' q)⁻¹ M = 0`. -/
theorem exists_maximal_cap {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    {ι : Type*} [Fintype ι] (A B : Set (Module.End ℂ W)) (U U' : ι → Module.End ℂ W) (i0 : ι)
    (hU' : U' i0 * U i0 = 1) (w0 : W) (hcyc : ∀ w : W, ∃ a ∈ A, a w0 = w)
    (hirr : ∀ S : Submodule ℂ W, (∀ a ∈ A, ∀ w ∈ S, a w ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdec : ∀ a ∈ A, ∃ b : ι → Module.End ℂ W, (∀ r, b r ∈ B) ∧ a = ∑ r, b r * U' r)
    (hA : ∀ a ∈ A, ∀ q, U' q * a ∈ A) :
    ∃ M : Submodule ℂ W, M ≠ ⊤ ∧ (∀ b ∈ B, ∀ w ∈ M, b w ∈ M) ∧
      (∀ M' : Submodule ℂ W, (∀ b ∈ B, ∀ w ∈ M', b w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤) ∧
      ∀ w : W, (∀ q, U' q w ∈ M) → w = 0 := by
  obtain ⟨M, hMtop, hM, hmax⟩ := exists_maximal_of_dec A B U' w0 hcyc hdec
  refine ⟨M, hMtop, hM, hmax, ?_⟩
  refine cap_eq_zero A B U U' i0 hU' M hMtop hM hirr (fun a ha q => ?_)
  obtain ⟨b, hb, e⟩ := hdec (U' q * a) (hA a ha q)
  exact ⟨b, id, hb, e⟩

end MO104559L

/-! ## SLICE S4b (= S4.5), concrete inputs of F1 for `Λ = ℓ¹_C(G)` inside `E1 G`

The Banach space `supC C` (functions supported in the subgroup `C`), its left/right multiplications,
its unit and the Neumann series INSIDE `supC C` (no transfer to the group `C` is needed).  These are
the inputs `Λ`, `Lm`, `Rm`, `e`, `hneu` of `MO104559L.scalar_of_banach_cyclic`
(file mo-104559-c2.s4b0.lean). -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

open Classical in
/-- restriction of a function to a subgroup. -/
noncomputable def restr (C : Subgroup G) (c : G → ℂ) : G → ℂ := fun x => if x ∈ C then c x else 0

theorem restr_of_mem (C : Subgroup G) (c : G → ℂ) {x : G} (hx : x ∈ C) : restr C c x = c x := by
  simp [restr, hx]

theorem restr_of_notMem (C : Subgroup G) (c : G → ℂ) {x : G} (hx : x ∉ C) : restr C c x = 0 := by
  simp [restr, hx]

theorem inL1_restr (C : Subgroup G) {c : G → ℂ} (hc : InL1 c) : InL1 (restr C c) := by
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) hc
  by_cases hx : x ∈ C
  · rw [restr_of_mem C c hx]
  · rw [restr_of_notMem C c hx, norm_zero]
    exact norm_nonneg _

/-- `(c 1_C) * l = (c * l) 1_C` for `l` supported in the subgroup `C`. -/
theorem conv_restr (C : Subgroup G) (c : G → ℂ) {l : G → ℂ} (hl : ∀ x, x ∉ C → l x = 0) :
    conv (restr C c) l = restr C (conv c l) := by
  funext x
  by_cases hx : x ∈ C
  · rw [restr_of_mem C _ hx]
    show ∑' y, restr C c y * l (y⁻¹ * x) = ∑' y, c y * l (y⁻¹ * x)
    refine tsum_congr (fun y => ?_)
    by_cases hy : y ∈ C
    · rw [restr_of_mem C c hy]
    · have hn : y⁻¹ * x ∉ C := fun h => hy (by
        have h2 := C.mul_mem hx (C.inv_mem h)
        simpa using h2)
      rw [hl _ hn, mul_zero, mul_zero]
  · rw [restr_of_notMem C _ hx]
    show ∑' y, restr C c y * l (y⁻¹ * x) = 0
    have h0 : ∀ y, restr C c y * l (y⁻¹ * x) = 0 := by
      intro y
      by_cases hy : y ∈ C
      · have hn : y⁻¹ * x ∉ C := fun h => hx (by
          have h2 := C.mul_mem hy h
          simpa using h2)
        rw [hl _ hn, mul_zero]
      · rw [restr_of_notMem C c hy, zero_mul]
    simp [h0]

/-- the convolution of two functions supported in the subgroup `C` is supported in `C`. -/
theorem conv_supp (C : Subgroup G) {a l : G → ℂ} (ha : ∀ x, x ∉ C → a x = 0)
    (hl : ∀ x, x ∉ C → l x = 0) : ∀ x, x ∉ C → conv a l x = 0 := by
  intro x hx
  show ∑' y, a y * l (y⁻¹ * x) = 0
  have h0 : ∀ y, a y * l (y⁻¹ * x) = 0 := by
    intro y
    by_cases hy : y ∈ C
    · have hn : y⁻¹ * x ∉ C := fun h => hx (by
        have h2 := C.mul_mem hy h
        simpa using h2)
      rw [hl _ hn, mul_zero]
    · rw [ha y hy, zero_mul]
  simp [h0]

theorem delta_one_supp (C : Subgroup G) : ∀ x, x ∉ C → delta (1 : G) x = 0 := by
  intro x hx
  have hne : x ≠ 1 := fun h => hx (h ▸ C.one_mem)
  exact delta_of_ne hne

/-- Neumann series inside `ℓ¹_C(G)`: an `l` supported in `C` with `‖δ₁ - l‖₁ < 1` has a left
inverse supported in `C`. -/
theorem neumann_restr (C : Subgroup G) {l : G → ℂ} (hl1 : InL1 l) (hl : ∀ x, x ∉ C → l x = 0)
    (hlt : ∑' g, ‖(delta 1 - l : G → ℂ) g‖ < 1) :
    ∃ c : G → ℂ, InL1 c ∧ (∀ x, x ∉ C → c x = 0) ∧ conv c l = delta 1 := by
  obtain ⟨c, hc, hce⟩ := hNeumann _ (inL1_sub (inL1_delta 1) hl1) hlt
  rw [sub_sub_cancel] at hce
  refine ⟨restr C c, inL1_restr C hc, fun x hx => restr_of_notMem C c hx, ?_⟩
  rw [conv_restr C c hl, hce]
  funext x
  by_cases hx : x ∈ C
  · rw [restr_of_mem C _ hx]
  · rw [restr_of_notMem C _ hx, delta_one_supp C x hx]

/-- the subspace `ℓ¹_C(G)` of `ℓ¹(G)` of functions supported in the subgroup `C`. -/
def supC (C : Subgroup G) : Submodule ℂ (E1 G) where
  carrier := {f | ∀ x, x ∉ C → f x = 0}
  add_mem' := fun {f g} hf hg x hx => by
    rw [lp.coeFn_add, Pi.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' := fun x _ => by
    rw [lp.coeFn_zero]
    rfl
  smul_mem' := fun c {f} hf x hx => by
    rw [lp.coeFn_smul, Pi.smul_apply, hf x hx, smul_zero]

theorem mem_supC (C : Subgroup G) (f : E1 G) : f ∈ supC C ↔ ∀ x, x ∉ C → f x = 0 := Iff.rfl

theorem isClosed_supC (C : Subgroup G) : IsClosed (supC C : Set (E1 G)) := by
  have e : (supC C : Set (E1 G)) = ⋂ x ∈ {x : G | x ∉ C}, (evE x) ⁻¹' {0} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact Iff.rfl
  rw [e]
  exact isClosed_biInter (fun x _ => isClosed_singleton.preimage (evE x).continuous)

instance completeSpace_supC (C : Subgroup G) : CompleteSpace (supC C) :=
  (isClosed_supC C).completeSpace_coe

/-- the unit `δ₁` of `ℓ¹_C(G)`. -/
noncomputable def eC (C : Subgroup G) : supC C := ⟨toE (inL1_delta (1 : G)), delta_one_supp C⟩

/-- left multiplication on `ℓ¹_C(G)`. -/
noncomputable def LmC (C : Subgroup G) (a : supC C) : supC C →L[ℂ] supC C :=
  ((convL (inL1_coe a.1)).comp (supC C).subtypeL).codRestrict (supC C)
    (fun l => conv_supp C a.2 l.2)

/-- right multiplication on `ℓ¹_C(G)`. -/
noncomputable def RmC (C : Subgroup G) (b : supC C) : supC C →L[ℂ] supC C :=
  ((convR (inL1_coe b.1)).comp (supC C).subtypeL).codRestrict (supC C)
    (fun l => conv_supp C l.2 b.2)

theorem LmC_coe (C : Subgroup G) (a l : supC C) : ⇑(LmC C a l).1 = conv ⇑a.1 ⇑l.1 := rfl

theorem RmC_coe (C : Subgroup G) (b l : supC C) : ⇑(RmC C b l).1 = conv ⇑l.1 ⇑b.1 := rfl

/-- Neumann series in the Banach space `supC C` (the input `hneu` of `scalar_of_banach_cyclic`). -/
theorem neumann_supC (C : Subgroup G) (l : supC C) (hlt : ‖eC C - l‖ < 1) :
    ∃ c : supC C, conv ⇑c.1 ⇑l.1 = delta 1 := by
  have h2 : ‖((eC C).1 - l.1 : E1 G)‖ < 1 := hlt
  have h1 : ∑' g, ‖(delta 1 - ⇑l.1 : G → ℂ) g‖ < 1 := by
    have e : (fun g => ‖(delta 1 - ⇑l.1 : G → ℂ) g‖) = fun g => ‖((eC C).1 - l.1 : E1 G) g‖ := by
      funext g
      rw [lp.coeFn_sub]
      rfl
    rw [e, ← norm_E]
    exact h2
  obtain ⟨c, hc, hcC, hce⟩ := neumann_restr C (inL1_coe l.1) l.2 h1
  exact ⟨⟨toE hc, hcC⟩, hce⟩

/-- **F1 for `ℓ¹_C(G)`** (route (iii): Gelfand–Mazur inside `E1 G`, no transfer to the group `C`):
every endomorphism commuting with an irreducible unital multiplicative linear action `β` of
`ℓ¹_C(G) = supC C` on a complex vector space `V` is a scalar. -/
theorem schur_supC (C : Subgroup G) {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (β : supC C →ₗ[ℂ] Module.End ℂ V) (hβ1 : β (eC C) = 1)
    (hβmul : ∀ a l : supC C, β (LmC C a l) = β a * β l)
    (hirr : ∀ S : Submodule ℂ V, (∀ l, ∀ v ∈ S, β l v ∈ S) → S = ⊥ ∨ S = ⊤)
    (T : Module.End ℂ V) (hT : ∀ l, T * β l = β l * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ V) := by
  refine MO104559L.scalar_of_banach_cyclic β (eC C) hβ1 (LmC C) (RmC C) hβmul ?_ hirr ?_ T hT
  · intro b l
    have e : RmC C b l = LmC C l b := Subtype.ext (lp.ext rfl)
    rw [e, hβmul]
  · intro l hlt
    obtain ⟨c, hc⟩ := neumann_supC C l hlt
    refine ⟨c, ?_⟩
    have e : LmC C c l = eC C := Subtype.ext (lp.ext hc)
    rw [← hβmul, e, hβ1]

/-- **`hsch` in the form used by the Clifford assembly** (`finite_of_clifford`, SLICE S3b): for a
unital multiplicative linear action `ρ` of `ℓ¹_C(G) = supC C` on `W` and a maximal proper `ρ`-invariant
subspace `M`, every endomorphism of `W ⧸ M` commuting with the induced action is a scalar. -/
theorem hsch_supC (C : Subgroup G) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : supC C →ₗ[ℂ] Module.End ℂ W) (hρ1 : ρ (eC C) = 1)
    (hρmul : ∀ a l : supC C, ρ (LmC C a l) = ρ a * ρ l)
    (M : Submodule ℂ W) (hMtop : M ≠ ⊤) (hM : ∀ l, M ≤ M.comap (ρ l))
    (hmax : ∀ M' : Submodule ℂ W, (∀ l, ∀ w ∈ M', ρ l w ∈ M') → M ≤ M' → M' = M ∨ M' = ⊤)
    (T : Module.End ℂ (W ⧸ M))
    (hT : ∀ l, T * M.mapQ M (ρ l) (hM l) = M.mapQ M (ρ l) (hM l) * T) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ (W ⧸ M)) := by
  have hnt : Nontrivial (W ⧸ M) := by
    have hex : ∃ w : W, w ∉ M := by
      by_contra hcon
      apply hMtop
      rw [eq_top_iff]
      intro w _
      by_contra hw
      exact hcon ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hex
    exact ⟨⟨M.mkQ w, 0, fun h0 => hw ((Submodule.Quotient.mk_eq_zero M).mp h0)⟩⟩
  have hmk : ∀ (l : supC C) (w : W), M.mapQ M (ρ l) (hM l) (M.mkQ w) = M.mkQ (ρ l w) :=
    fun l w => rfl
  let β : supC C →ₗ[ℂ] Module.End ℂ (W ⧸ M) :=
    { toFun := fun l => M.mapQ M (ρ l) (hM l)
      map_add' := fun a b => by
        apply LinearMap.ext
        intro x
        obtain ⟨w, rfl⟩ := M.mkQ_surjective x
        show M.mapQ M (ρ (a + b)) (hM (a + b)) (M.mkQ w)
          = (M.mapQ M (ρ a) (hM a) + M.mapQ M (ρ b) (hM b)) (M.mkQ w)
        rw [LinearMap.add_apply, hmk, hmk, hmk, map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c a => by
        apply LinearMap.ext
        intro x
        obtain ⟨w, rfl⟩ := M.mkQ_surjective x
        show M.mapQ M (ρ (c • a)) (hM (c • a)) (M.mkQ w)
          = (c • M.mapQ M (ρ a) (hM a)) (M.mkQ w)
        rw [LinearMap.smul_apply, hmk, hmk, map_smul, LinearMap.smul_apply, map_smul] }
  have hβ : ∀ l, β l = M.mapQ M (ρ l) (hM l) := fun l => rfl
  refine schur_supC C β ?_ ?_ ?_ T (fun l => by rw [hβ]; exact hT l)
  · apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := M.mkQ_surjective x
    rw [hβ, hmk, hρ1]
    rfl
  · intro a l
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := M.mkQ_surjective x
    rw [hβ, hβ, hβ, hmk, hρmul]
    rfl
  · intro S hS
    have hinv : ∀ l, ∀ w ∈ S.comap M.mkQ, ρ l w ∈ S.comap M.mkQ := by
      intro l w hw
      rw [Submodule.mem_comap] at hw ⊢
      rw [← hmk]
      exact hS l _ hw
    have hle : M ≤ S.comap M.mkQ := by
      intro w hw
      have h0 : M.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero M).mpr hw
      rw [Submodule.mem_comap, h0]
      exact S.zero_mem
    rcases hmax _ hinv hle with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨w, rfl⟩ := M.mkQ_surjective x
      have hw : w ∈ S.comap M.mkQ := hx
      rw [h] at hw
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero M).mpr hw
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨w, rfl⟩ := M.mkQ_surjective x
      have hw : w ∈ S.comap M.mkQ := by rw [h]; trivial
      exact hw

open Classical in
/-- the `C`-supported coefficient of `f` on the right coset `C * s`. -/
noncomputable def rcoef (C : Subgroup G) (f : G → ℂ) (s : G) : G → ℂ :=
  fun c => if c ∈ C then f (c * s) else 0

theorem rcoef_supp (C : Subgroup G) (f : G → ℂ) (s : G) : ∀ x, x ∉ C → rcoef C f s x = 0 := by
  intro x hx
  simp [rcoef, hx]

theorem inL1_rcoef (C : Subgroup G) {f : G → ℂ} (hf : InL1 f) (s : G) : InL1 (rcoef C f s) := by
  have h : Summable (fun x => ‖f (x * s)‖) := (Equiv.mulRight s).summable_iff.mpr hf
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) h
  by_cases hx : x ∈ C
  · simp [rcoef, hx]
  · simp [rcoef, hx]

/-- right coset decomposition `f = ∑_r l_r * δ_{s_r}` along the right transversal `s_r = r.out⁻¹`,
with `l_r = rcoef C f s_r` supported in `C` (no normality needed). -/
theorem coset_dec (C : Subgroup G) [Fintype (G ⧸ C)] (f : G → ℂ) :
    f = ∑ r : G ⧸ C, conv (rcoef C f r.out⁻¹) (delta r.out⁻¹) := by
  classical
  funext x
  rw [Finset.sum_apply]
  have hterm : ∀ r : G ⧸ C, conv (rcoef C f r.out⁻¹) (delta r.out⁻¹) x
      = if r = QuotientGroup.mk x⁻¹ then f x else 0 := by
    intro r
    rw [conv_delta_right, inv_inv]
    by_cases hr : r = QuotientGroup.mk x⁻¹
    · rw [if_pos hr]
      have hmem : x * r.out ∈ C := by
        have h1 : (QuotientGroup.mk r.out : G ⧸ C) = QuotientGroup.mk x⁻¹ := by
          rw [QuotientGroup.out_eq']
          exact hr
        have h2 := QuotientGroup.eq.mp h1.symm
        simpa using h2
      simp [rcoef, hmem]
    · rw [if_neg hr]
      have hmem : x * r.out ∉ C := by
        intro h
        apply hr
        have h1 : (QuotientGroup.mk x⁻¹ : G ⧸ C) = QuotientGroup.mk r.out :=
          QuotientGroup.eq.mpr (by simpa using h)
        rw [h1, QuotientGroup.out_eq']
      simp [rcoef, hmem]
  simp_rw [hterm]
  simp

theorem inL1_finset_sumB {ι : Type*} (s : Finset ι) (a : ι → G → ℂ) (ha : ∀ i ∈ s, InL1 (a i)) :
    InL1 (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact inL1_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact inL1_add (ha i (Finset.mem_insert_self i s))
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

theorem conv_finset_sum_left {ι : Type*} (s : Finset ι) (a : ι → G → ℂ)
    (ha : ∀ i ∈ s, InL1 (a i)) {g : G → ℂ} (hg : InL1 g) :
    conv (∑ i ∈ s, a i) g = ∑ i ∈ s, conv (a i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, conv_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      conv_add_left (ha i (Finset.mem_insert_self i s))
        (inL1_finset_sumB s a (fun j hj => ha j (Finset.mem_insert_of_mem hj))) hg,
      ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))]

/-- function-level form of the decomposition `rho f = ∑ r, rho (l_r) * rho (δ_{s_r})`
(`hdec` of `MO104559L.exists_maximal_cap`). -/
theorem conv_coset_dec (C : Subgroup G) [Fintype (G ⧸ C)] {f g : G → ℂ} (hf : InL1 f)
    (hg : InL1 g) :
    conv f g = ∑ r : G ⧸ C, conv (rcoef C f r.out⁻¹) (conv (delta r.out⁻¹) g) := by
  have h1 : ∀ r : G ⧸ C, InL1 (conv (rcoef C f r.out⁻¹) (delta r.out⁻¹)) :=
    fun r => inL1_conv (inL1_rcoef C hf _) (inL1_delta _)
  have e1 : conv f g = conv (∑ r : G ⧸ C, conv (rcoef C f r.out⁻¹) (delta r.out⁻¹)) g :=
    congrArg (fun a => conv a g) (coset_dec C f)
  rw [e1, conv_finset_sum_left Finset.univ _ (fun r _ => h1 r) hg]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact conv_assoc (inL1_rcoef C hf _) (inL1_delta _) hg

end MO104559


/-! # SLICE FINAL: the restricted representation `rhoC`, the Schur input `hsch`, `hLocal`, and the final theorem -/

namespace MO104559

open OMA.S_mo_104559_c2 OMA.S_mo_104559_c2.Arch

variable {G : Type} [Group G]

/-- the representation `rho` restricted to `ℓ¹_C(G) = supC C`, as a linear map. -/
noncomputable def rhoC {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) :
    supC C →ₗ[ℂ] Module.End ℂ (Wq hL) where
  toFun := fun l => rho hL (inL1_coe l.1)
  map_add' := fun a b =>
    (rho_congr hL (inL1_coe (a + b).1) (inL1_add (inL1_coe a.1) (inL1_coe b.1)) rfl).trans
      (rho_add hL (inL1_coe a.1) (inL1_coe b.1))
  map_smul' := fun c a =>
    (rho_congr hL (inL1_coe (c • a).1) (inL1_smul c (inL1_coe a.1)) rfl).trans
      (rho_smul hL c (inL1_coe a.1))

theorem rhoC_apply {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (l : supC C) :
    rhoC hL C l = rho hL (inL1_coe l.1) := rfl

theorem rhoC_one {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) :
    rhoC hL C (eC C) = 1 :=
  (rho_congr hL (inL1_coe (eC C).1) (inL1_delta (1 : G)) rfl).trans (rho_delta_one hL)

theorem rhoC_mul {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (a l : supC C) :
    rhoC hL C (LmC C a l) = rhoC hL C a * rhoC hL C l :=
  (rho_congr hL (inL1_coe (LmC C a l).1) (inL1_conv (inL1_coe a.1) (inL1_coe l.1))
    (LmC_coe C a l)).trans (rho_mul hL (inL1_coe a.1) (inL1_coe l.1))

theorem rhoC_mem_Bset {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) (l : supC C) :
    rhoC hL C l ∈ Bset hL C := ⟨⇑l.1, inL1_coe l.1, l.2, rfl⟩

theorem Bset_eq_rhoC {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G) :
    ∀ b ∈ Bset hL C, ∃ l : supC C, b = rhoC hL C l := by
  rintro _ ⟨b, hb, hbC, rfl⟩
  exact ⟨⟨toE hb, hbC⟩, rfl⟩

/-- F1 (Schur / Gelfand–Mazur) in the mapQ-free form wanted by `local_abstract_clifford3`. -/
theorem hsch_Bset {L : Set (G → ℂ)} (hL : ProperLeft L) (C : Subgroup G)
    (M : Submodule ℂ (Wq hL)) (hMinv : ∀ b ∈ Bset hL C, ∀ w ∈ M, b w ∈ M) (hMtop : M ≠ ⊤)
    (hMmax : ∀ M' : Submodule ℂ (Wq hL), (∀ b ∈ Bset hL C, ∀ w ∈ M', b w ∈ M') → M ≤ M' →
      M' = M ∨ M' = ⊤)
    (T : Module.End ℂ (Wq hL ⧸ M))
    (hT : ∀ b ∈ Bset hL C, ∀ w v : Wq hL,
      T (M.mkQ w) = M.mkQ v → T (M.mkQ (b w)) = M.mkQ (b v)) :
    ∃ c : ℂ, T = c • (1 : Module.End ℂ (Wq hL ⧸ M)) := by
  have hM : ∀ l : supC C, M ≤ M.comap (rhoC hL C l) :=
    fun l w hw => hMinv _ (rhoC_mem_Bset hL C l) w hw
  refine hsch_supC C (rhoC hL C) (rhoC_one hL C) (rhoC_mul hL C) M hMtop hM ?_ T ?_
  · intro M' hM' hle
    refine hMmax M' ?_ hle
    intro b hb w hw
    obtain ⟨l, rfl⟩ := Bset_eq_rhoC hL C b hb
    exact hM' l w hw
  · intro l
    refine LinearMap.ext (fun x => ?_)
    obtain ⟨w, rfl⟩ := M.mkQ_surjective x
    obtain ⟨v, hv⟩ := M.mkQ_surjective (T (M.mkQ w))
    have h1 := hT _ (rhoC_mem_Bset hL C l) w v hv.symm
    show T (M.mapQ M (rhoC hL C l) (hM l) (M.mkQ w))
      = M.mapQ M (rhoC hL C l) (hM l) (T (M.mkQ w))
    rw [← hv]
    exact h1

/-- the delta function at a point of `C` is supported in `C`. -/
theorem delta_supp_of_mem (C : Subgroup G) {c : G} (hc : c ∈ C) :
    ∀ x, x ∉ C → delta c x = 0 := by
  intro x hx
  have hne : x ≠ c := fun h => hx (h ▸ hc)
  exact delta_of_ne hne

/-- (c4) THE LOCAL THEOREM, unconditionally. -/
theorem hLocal : HLocal G := by
  refine hLocal_of_Nsub (fun hfc L hL hmax P hP hz C hCn hCf => ?_)
  haveI := hCn
  haveI := hCf
  letI : Fintype (G ⧸ C) := Fintype.ofFinite (G ⧸ C)
  haveI : Nonempty (G ⧸ C) := ⟨QuotientGroup.mk 1⟩
  exact MO104559L.local_abstract_clifford3 (Aset hL) (Bset hL C)
    (fun q : G ⧸ C => rho hL (inL1_delta q.out))
    (fun q : G ⧸ C => rho hL (inL1_delta q.out⁻¹))
    (fun q => rho_delta_inv hL q.out) (fun q => rho_delta_inv' hL q.out)
    (fun q => Bset_conj' hL C hCn q.out) (fun q => Bset_conj hL C hCn q.out)
    (rho_irr hL hmax) (Aset_decomp hL C)
    ⟨_, inL1_delta (1 : G), (rho_delta_one hL).symm⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
      exact ⟨conv a a', inL1_conv ha ha', (rho_mul hL ha ha').symm⟩)
    (fun q => delta_mem_Aset hL q.out) (fun q => delta_mem_Aset hL q.out⁻¹)
    (fun q => by
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul C (q.out⁻¹)
      refine ⟨(QuotientGroup.mk (q.out⁻¹) : G ⧸ C), ?_⟩
      have h2 : rho hL (inL1_delta q.out)
          * rho hL (inL1_delta ((QuotientGroup.mk (q.out⁻¹) : G ⧸ C).out))
          = rho hL (inL1_delta (c : G)) := by
        rw [rho_delta_mul]
        exact rho_congr hL _ _ (by rw [hc, mul_inv_cancel_left])
      show rho hL (inL1_delta q.out)
          * rho hL (inL1_delta ((QuotientGroup.mk (q.out⁻¹) : G ⧸ C).out)) ∈ Bset hL C
      rw [h2]
      exact ⟨_, inL1_delta (c : G), delta_supp_of_mem C c.2, rfl⟩)
    (fun M hMinv hMtop hMmax T hT => hsch_Bset hL C M hMinv hMtop hMmax T hT)
    (Nsub hL C hP) (Nsub_comm_Bset hL C hP) (Nsub_mul hL C hP)
    (fun q => Nsub_conj hL C hCn hP q.out) (fun q => Nsub_conj' hL C hCn hP q.out)
    (fun x hx => by
      obtain ⟨a, ha, haP, rfl⟩ := (mem_Nsub hL C hP x).1 hx
      exact hN0 hfc hL hP hz C ha haP)

end MO104559

theorem OMA.solution : type_of% @OMA.S_mo_104559_c2.main :=
  fun H _ _ => ⟨MO104559.fc_of_hausdorff H,
    fun hfc => MO104559.hausdorff_of_fc_of MO104559.hSep MO104559.hLocal hfc⟩

