import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2
import Mathlib
/-! 终端计数。依据 Liam Price 的 Lean 形式化选取相关引理并展开估计用的策略。
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
-/
noncomputable section
section
open Filter Finset Asymptotics
open scoped Classical
namespace Erdos89
-- Basic
abbrev Plane := EuclideanSpace ℝ (Fin 2)
section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem mem_distanceSet {P : Finset X} {r : ℝ} :
    r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
    obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
    exact ⟨x,hx,y,hy,h,e⟩
  · rintro ⟨x,hx,y,hy,h,rfl⟩
    exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩
end
end Erdos89
end
section
open Finset
open scoped Classical
namespace Erdos89
section
variable {α β : Type*} [DecidableEq β]
-- Comparisons
def comparisons (S : Finset α) (f : α → β) : Finset (α × α) :=
  (S ×ˢ S).filter fun z => f z.1 = f z.2
theorem mem_comparisons {S : Finset α} {f : α → β} {z : α × α} :
    z ∈ comparisons S f ↔ z.1 ∈ S ∧ z.2 ∈ S ∧ f z.1 = f z.2 := by
  simp only [comparisons, mem_filter, mem_product, and_assoc]
theorem comparisons_fiber (S : Finset α) (f : α → β) (b : β) :
    ((comparisons S f).filter fun z => f z.1 = b) =
      (S.filter (fun x => f x = b)) ×ˢ (S.filter (fun x => f x = b)) := by
  ext z
  simp only [mem_filter,mem_comparisons,mem_product]
  exact ⟨fun ⟨⟨hx,hy,e⟩,h⟩ => ⟨⟨hx,h⟩,hy,e.symm.trans h⟩,
    fun ⟨⟨hx,h⟩,hy,h'⟩ => ⟨⟨hx,hy,h.trans h'.symm⟩,h⟩⟩
theorem comparisons_card {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    (comparisons S f).card = ∑ b ∈ B, (S.filter fun x => f x = b).card ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := B)
    (s := comparisons S f) (fun z hz => h z.1 (mem_comparisons.mp hz).1)]
  exact sum_congr rfl fun b _ => by rw [comparisons_fiber, card_product, sq]
theorem comparisons_cs {S : Finset α} {f : α → β} {B : Finset β}
    (h : ∀ x ∈ S, f x ∈ B) :
    S.card ^ 2 ≤ B.card * (comparisons S f).card := by
  rw [comparisons_card h, card_eq_sum_card_fiberwise (f := f) (s := S) (t := B) h]
  exact sq_sum_le_card_mul_sum_sq
section Distances
section
variable {X : Type*} [MetricSpace X]
def lengthOf (p : X × X) : ℝ := dist p.1 p.2
end
end Distances
end
end Erdos89
end
section
open Finset
open scoped Classical ComplexConjugate
namespace Erdos89
-- Motions
abbrev Segment := ℂ × ℂ
abbrev Comparison := Segment × Segment
def vec (p : Segment) : ℂ := p.2 - p.1
@[simp] theorem norm_vec (p : Segment) : ‖vec p‖ = lengthOf p :=
  (dist_eq_norm p.2 p.1).symm.trans (dist_comm _ _)
theorem vec_ne_zero {P : Finset ℂ} {p : Segment} (hp : p ∈ P.offDiag) : vec p ≠ 0 :=
  sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
structure Motion where
  u : ℂ
  v : ℂ
  deriving DecidableEq
namespace Motion
def act (g : Motion) (z : ℂ) : ℂ := g.u * z + g.v
def domain (P : Finset ℂ) (g : Motion) : Finset ℂ :=
  P.filter fun z => g.act z ∈ P
def k (P : Finset ℂ) (g : Motion) : ℕ := (domain P g).card
theorem mem_domain {P : Finset ℂ} {g : Motion} {z : ℂ} :
    z ∈ domain P g ↔ z ∈ P ∧ g.act z ∈ P := mem_filter
theorem k_le (P : Finset ℂ) (g : Motion) : k P g ≤ P.card :=
  card_le_card (filter_subset ..)
theorem eq_of_agree {g h : Motion} {x y : ℂ} (hxy : x ≠ y)
    (hx : g.act x = h.act x) (hy : g.act y = h.act y) : g = h := by
  have du : g.u = h.u := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [mul_sub,mul_sub]
    unfold act at hx hy
    linear_combination hx - hy
  have dv : g.v = h.v := by
    unfold act at hx
    rw [du] at hx
    exact add_left_cancel hx
  cases g
  cases h
  exact Motion.mk.injEq _ _ _ _ |>.mpr ⟨du,dv⟩
def ofPair (z : Comparison) : Motion :=
  ⟨vec z.2 / vec z.1, z.2.1 - (vec z.2 / vec z.1) * z.1.1⟩
theorem first (z : Comparison) : (ofPair z).act z.1.1 = z.2.1 := by
  unfold act ofPair
  simp
theorem second {z : Comparison} (h : vec z.1 ≠ 0) : (ofPair z).act z.1.2 = z.2.2 := by
  have he := div_mul_cancel₀ (vec z.2) h
  change vec z.2 / vec z.1 * z.1.2 + (z.2.1 - vec z.2 / vec z.1 * z.1.1) = _
  unfold vec at he ⊢
  linear_combination he
theorem unit {P : Finset ℂ} {z : Comparison} (h : z ∈ comparisons P.offDiag lengthOf) :
    ‖(ofPair z).u‖ = 1 := by
  obtain ⟨h₁,h₂,e⟩ := mem_comparisons.mp h
  have hp : lengthOf z.1 ≠ 0 := by rw [← norm_vec]; exact norm_ne_zero_iff.mpr (vec_ne_zero h₁)
  change ‖vec z.2 / vec z.1‖ = 1
  rw [norm_div, norm_vec, norm_vec, ← e, div_self hp]
theorem first_moment (P : Finset ℂ) (G : Finset Motion) (u : ℂ)
    (hu : ∀ g ∈ G, g.u = u) : ∑ g ∈ G, k P g ≤ P.card ^ 2 := by
  unfold k
  rw [← card_sigma, sq, ← card_product]
  apply card_le_card_of_injOn (fun x : Σ _g : Motion, ℂ => (x.2,x.1.act x.2))
  · intro x hx
    exact mem_product.mpr (mem_domain.mp (mem_sigma.mp hx).2)
  · rintro ⟨g,x⟩ hx ⟨h,y⟩ hy e
    change (x,g.act x) = (y,h.act y) at e
    obtain ⟨rfl,ev⟩ := Prod.mk.inj e
    have eu := (hu g (mem_sigma.mp hx).1).trans (hu h (mem_sigma.mp hy).1).symm
    unfold act at ev
    rw [eu] at ev
    have egh : g = h := by
      cases g
      cases h
      exact (Motion.mk.injEq _ _ _ _).mpr ⟨eu,add_left_cancel ev⟩
    subst h
    rfl
end Motion
end Erdos89
end
section
open Finset
open scoped Classical
namespace Erdos89.Motion
-- Sparse
def matchesOf (E : Finset Segment) (g : Motion) := E.filter fun a => g.act a.1 = a.2
def pop (E : Finset Segment) (g : Motion) : ℝ := (matchesOf E g).card
def mass (P : Finset ℂ) (g : Motion) : ℝ := k P g
@[simp] theorem mem_matchesOf {E : Finset Segment} {g : Motion} {a : Segment} :
    a ∈ matchesOf E g ↔ a ∈ E ∧ g.act a.1 = a.2 := mem_filter
theorem mass_le (P : Finset ℂ) (g : Motion) : mass P g ≤ (P.card:ℝ) := Nat.cast_le.mpr (k_le ..)
theorem pop_full (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = mass P g := by
  have he : matchesOf (P ×ˢ P) g = (domain P g).image (fun x => (x,g.act x)) := by
    ext a
    simp only [mem_matchesOf,mem_product,mem_image,mem_domain]
    constructor
    · rintro ⟨⟨hx,hy⟩,ha⟩
      exact ⟨a.1,⟨hx,ha.symm ▸ hy⟩,Prod.ext rfl ha⟩
    · rintro ⟨x,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨hx,hy⟩,rfl⟩
  unfold pop
  rw [he,card_image_of_injective _ (fun x y h => congrArg Prod.fst h)]
  rfl
def SparseCount (C : ℝ) : Prop :=
  ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P, ∀ (G : Finset Motion) (t N : ℝ),
    2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.u‖ = 1) → (∀ g ∈ G, t ≤ pop E g) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card

theorem sparse_of_pairs (h : 
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro P E hE G t N ht hn hp he hu hg
  let f (g : Motion) := (g.u,g.v)
  have inj : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    cases (Prod.mk.inj e).1
    cases (Prod.mk.inj e).2
    rfl
  rw [← card_image_of_injective G inj]
  apply h P E hE _ t N ht hn hp he
  · intro g hmem
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
    exact hu a ha
  intro g hmem
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hmem
  exact hg a ha
end Erdos89.Motion
end
section
open Filter Finset Real NumberField
open scoped Classical ComplexConjugate nonZeroDivisors
namespace Erdos89
-- Boxes
def L (n : ℕ) : ℝ := Real.log (2 * (n : ℝ))
def W (n : ℕ) : ℝ := Real.log (L n)
def ratio (P : Finset ℂ) : ℝ :=
  (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
structure StableField where
  K : Subfield ℂ
  [nf : NumberField K]
  stable : ∀ z ∈ K, conj z ∈ K
instance (F : StableField) : NumberField F.K := F.nf
def StableField.degree (F : StableField) : ℕ := Module.finrank ℚ F.K
structure Realization (P : Finset ℂ) (F : StableField) where
  u : ℂ
  v : ℂ
  hu : u ≠ 0
  image : ∀ z ∈ P, u * z + v ∈ F.K
structure BoxData (P : Finset ℂ) (F : StableField) (T : ℝ) extends Realization P F where
  lattice : FractionalIdeal (𝓞 F.K)⁰ F.K
  nonzero : lattice ≠ 0
  R : (F.K →+* ℂ) → ℝ
  pos : ∀ σ, 0 < R σ
  paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ
  discr : Real.log |(NumberField.discr F.K : ℝ)| ≤ T
  volume : (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm lattice : ℝ)
  bounded : ∀ z (hz : z ∈ P) (σ : F.K →+* ℂ), ‖σ ⟨u*z+v, image z hz⟩‖ ≤ R σ
  clears : ∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
    (m : F.K) * (⟨u*z+v, image z hz⟩ : F.K) ∈ lattice
def InBox (P : Finset ℂ) (T d : ℝ) : Prop :=
  ∃ F : StableField, (F.degree : ℝ) ≤ d ∧ Nonempty (BoxData P F T)
def Admissible (P : Finset ℂ) (δ₀ t : ℝ) : Prop :=
  2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ InBox P (Real.exp t) (t ^ 3)
def Terminal (δ₀ : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t →
    Real.exp (-(Real.exp t) ^ 110) ≤ ratio P
end Erdos89
end
section
open Finset
open scoped Classical
namespace Erdos89.Motion
section Sum
section
variable {α : Type*} {G : Finset α} {f : α → ℝ} {A l u : ℝ}
-- Dyadic
set_option maxHeartbeats 1400000 in
theorem dyadic_aux (ha : 0 ≤ A) (hl : 0 < l)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (m : ℕ) (hg : ∀ g ∈ G, l ≤ f g ∧ f g < l*2^m) :
    (∑ g ∈ G, f g ^ 2) ≤ 4*A*m ∧ (∑ g ∈ G, f g)*l ≤ 4*A := by
  induction m generalizing G l with
  | zero =>
    have : G = ∅ := eq_empty_iff_forall_notMem.mpr fun g h => by
      have he := hg g h
      simp only [pow_zero,mul_one] at he
      exact he.2.not_ge he.1
    simp [this,ha]
  | succ m ih =>
    let H := G.filter fun g => f g < l*2
    let J := G.filter fun g => ¬f g < l*2
    have hl' : l ≤ l*2 := by linarith
    have hn := h H (filter_subset _ _) l le_rfl (fun g h => (hg g (mem_filter.mp h).1).1)
    have hm (g) (hh : g ∈ H) := (mem_filter.mp hh).2.le
    have hp := sum_le_card_nsmul H (fun g => f g ^ 2) ((l*2)^2)
      (fun g hh => pow_le_pow_left₀ (hl.le.trans (hg g (mem_filter.mp hh).1).1) (hm g hh) 2)
    have hq := sum_le_card_nsmul H f (l*2) hm
    rw [nsmul_eq_mul] at hp hq
    have hsub : J ⊆ G := filter_subset ..
    obtain ⟨h₁,h₂⟩ := ih (G:=J) (l:=l*2) (hl.trans_le hl')
      (fun K hK t ht => h _ (hK.trans hsub) t (hl'.trans ht)) (by
        intro g hj
        refine ⟨le_of_not_gt (mem_filter.mp hj).2,?_⟩
        apply (hg g (hsub hj)).2.trans_eq
        rw [pow_succ]
        ring)
    have he (v : α → ℝ) : ∑ g ∈ G, v g = ∑ g ∈ H, v g + ∑ g ∈ J, v g :=
      (sum_filter_add_sum_filter_not ..).symm
    constructor
    · rw [he,Nat.cast_succ]
      linarith only [hp,h₁,hn]
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_right hq hl.le,h₂,hn]
set_option maxHeartbeats 1400000 in
theorem dyadic (ha : 0 ≤ A) (hl : 0 < l) (hu : l ≤ u)
    (h : ∀ H ⊆ G, ∀ t, l ≤ t → t ≤ u → (∀ g ∈ H, t ≤ f g) → (H.card:ℝ)*t^2 ≤ A)
    (hg : ∀ g ∈ G, l ≤ f g ∧ f g ≤ u) :
    (∑ g ∈ G, f g ^ 2) ≤ 8*A*(1 + Real.log u - Real.log l) ∧
    (∑ g ∈ G, f g)*l ≤ 4*A := by
  have h₂ := Real.log_two_gt_d9
  have hu' := hl.trans_le hu
  let m := ⌊(Real.log u - Real.log l)/Real.log 2⌋₊ + 1
  have hlog := Real.log_le_log hl hu
  have hm : (m:ℝ) ≤ 2*(1+Real.log u-Real.log l) := by
    have hfloor := Nat.floor_le (show 0 ≤ (Real.log u - Real.log l)/Real.log 2 from
      div_nonneg (sub_nonneg.mpr hlog) (by linarith))
    have he : (Real.log u - Real.log l)/Real.log 2 ≤ 2*(Real.log u-Real.log l) := by
      rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
      nlinarith
    unfold m
    push_cast
    linarith
  have hmu : u < l*2^m := by
    rw [← Real.log_lt_log_iff hu' (by positivity),Real.log_mul hl.ne' (by positivity),
      Real.log_pow]
    have he : (Real.log u-Real.log l)/Real.log 2 < (m:ℝ) := by
      unfold m
      push_cast
      exact Nat.lt_floor_add_one _
    linarith [(div_lt_iff₀ (by linarith : 0 < Real.log 2)).mp he]
  have h' (H) (hh : H ⊆ G) (t) (ht : l ≤ t) (ht' : ∀ g ∈ H, t ≤ f g) :
      (H.card:ℝ)*t^2 ≤ A := by
    obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
    · simpa [he] using ha
    exact h H hh t ht ((ht' g hg').trans (hg g (hh hg')).2) ht'
  obtain ⟨h₁,h₂⟩ := dyadic_aux ha hl h' m
    (fun g hh => ⟨(hg g hh).1,(hg g hh).2.trans_lt hmu⟩)
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*A)).trans_eq
    (by ring)),h₂⟩
end
end Sum
section
variable {C : ℝ} {G : Finset Motion} {P : Finset ℂ} {E : Finset Segment}
    {l u : ℝ}
theorem SparseCount.full_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hu : ∀ g ∈ G, ‖g.u‖ = 1) (hl : 2 ≤ l) (hlu : l ≤ u)
    (hg : ∀ g ∈ G, l ≤ mass P g ∧ mass P g ≤ u) :
    (∑ g ∈ G, mass P g ^ 2) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) ∧
      (∑ g ∈ G, mass P g)*l ≤ 4*(C*P.card^3) := by
  apply dyadic (by positivity) (by linarith : 0 < l) hlu _ hg
  intro H hH t ht _ hG
  obtain he|⟨g,hg'⟩ := H.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have ht' : 1 ≤ t := by linarith
  have hh := hC P (P ×ˢ P) (Subset.refl _) H t P.card (hl.trans ht)
    ((hG g hg').trans (mass_le ..)) (le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
    (by rw [card_product,Nat.cast_mul,sq]) (fun _ h => hu _ (hH h))
    (fun g h => (hG g h).trans_eq (pop_full P g).symm)
  rw [card_product,Nat.cast_mul] at hh
  exact hh.trans_eq (by ring)
end
-- MotionCosts
abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf
def left (z : Comparison) := (z.1.1,z.2.1)
def right (z : Comparison) := (z.1.2,z.2.2)
section
variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}
theorem left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩
theorem right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩
end
end Erdos89.Motion
end
section
open Filter Finset Asymptotics
open scoped Topology Classical
namespace Erdos89
-- Asymptotics
theorem log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
  exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
  apply Real.log_pos
  have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  linarith
theorem L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
  unfold L
  apply Real.log_le_log (by positivity)
  gcongr
theorem tendsto_L : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))
theorem ratio_le_iff {P : Finset ℂ} (hp : 1 ≤ P.card) (b : ℝ) :
    ratio P ≤ b ↔ (distinctDistances P : ℝ) ≤ b * P.card / Real.sqrt (L P.card) := by
  unfold ratio
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (Real.sqrt_pos.2 (L_pos hp))]
end Erdos89
end
section
open Finset Real
open scoped Classical ComplexConjugate
namespace Erdos89.Spatial
section
open Motion
variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}
namespace Beat
section
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {α β : Type*} {A : Finset α} {T : Finset β}
-- RoundTone
theorem norm_sum_sq (A : Finset α) (f : α → ℂ) :
    ((‖∑ x ∈ A, f x‖^2:ℝ):ℂ) = ∑ x ∈ A, ∑ y ∈ A, f x * conj (f y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
theorem gram_sum (A : Finset α) (T : Finset β) (f : β → α → ℂ) (d : α → ℂ) :
    ((∑ i ∈ T, ‖∑ x ∈ A, d x * f i x‖^2:ℝ):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, d x * conj (d y) * (∑ i ∈ T, f i x * conj (f i y)) := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [map_mul]; ring
end
end Beat
section Image
section
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {T : Finset α} {f : α → β} {b c : ℝ}
-- MotionMean
theorem occupancy (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (h : ∀ x ∈ T, ((T.filter fun y => f y = f x).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  have he := card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
    (fun x hx => mem_image_of_mem _ hx)
  rw [he,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx
end
end Image
end
section
open Motion
variable {P E : Finset ℂ} {u r s F w a v C : ℝ} {x y : ℂ} {n : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}
variable {b : ℕ} {S : Finset Segment} {M : ℝ}
variable {m : ℝ} {l : Label}
variable {j t : Bool} {w : ℂ} {D : Finset Comparison} {z' : Comparison}
variable {e : Bool}
section Generic
section
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
  {T : Finset α} {f : α → β} {d M : ℝ}
-- RegularStamps
theorem count_by {I : Finset β} (h : ∀ x ∈ T, f x ∈ I) (hi : (I.card:ℝ) ≤ d)
    (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → (B.card:ℝ) ≤ M) :
    (T.card:ℝ) ≤ d*M := by
  have he : T.image f ⊆ I := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact h x hx
  exact occupancy ((Nat.cast_le.mpr (card_le_card he)).trans hi) hm fun x _ =>
    ht _ (filter_subset ..) (fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
theorem image_by (g : α → γ) (h : ((T.image f).card:ℝ) ≤ d) (hm : 0 ≤ M)
    (ht : ∀ B ⊆ T, (∀ x ∈ B, ∀ y ∈ B, f x = f y) → ((B.image g).card:ℝ) ≤ M) :
    ((T.image g).card:ℝ) ≤ d*M := by
  obtain ⟨U,hu,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f:=g) (T : Set α) (T.image g)
    (fun _ h => by simpa using h)
  rw [← he,card_image_iff.mpr hi]
  refine count_by (f:=f) (fun x hx => mem_image_of_mem _ (hu hx)) h hm fun B hb hs => ?_
  rw [← card_image_iff.mpr (hi.mono hb)]
  exact ht _ (fun _ h => hu (hb h)) hs
end
end Generic
end
end Erdos89.Spatial
end
section
open Real
namespace Erdos89
-- Cap
structure Cap (x a : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ exp a
namespace Cap
section
variable {x y a b c : ℝ}
theorem mono (h : Cap x a) (ha : a ≤ b) : Cap x b := ⟨h.nonneg,h.le.trans (exp_le_exp.mpr ha)⟩
theorem lt (h : Cap x a) (ha : a < b) : x < exp b := h.le.trans_lt (exp_lt_exp.mpr ha)
theorem out (h : Cap x a) (ha : a ≤ b) : x ≤ exp b := (h.mono ha).le
theorem unit (x : ℝ) : Cap (exp x) x := ⟨(exp_pos x).le,le_rfl⟩
theorem one : Cap 1 0 := ⟨zero_le_one,by simp⟩
theorem small (hx : 0 ≤ x) (hx' : x ≤ 10^24) : Cap x 100 := by
  refine ⟨hx,hx'.trans ?_⟩
  calc
    (10:ℝ)^24 ≤ 2^100 := by norm_num
    _ ≤ exp 1 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9]) _
    _ = exp 100 := by rw [← Real.exp_nat_mul];norm_num
theorem mul (hx : Cap x a) (hy : Cap y b) : Cap (x*y) (a+b) :=
  ⟨mul_nonneg hx.nonneg hy.nonneg, (mul_le_mul hx.le hy.le hy.nonneg (exp_pos _).le).trans_eq
    (exp_add _ _).symm⟩
theorem pow (hx : Cap x a) (n : ℕ) : Cap (x^n) (n*a) :=
  ⟨pow_nonneg hx.nonneg _, (pow_le_pow_left₀ hx.nonneg hx.le n).trans_eq (exp_nat_mul _ _).symm⟩
theorem neg (a : ℝ) : Cap (exp a)⁻¹ (-a) := by rw [← exp_neg];exact unit _
theorem div (hx : Cap x a) (b : ℝ) : Cap (x / exp b) (a-b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact hx.mul (neg b)
theorem div_pow (hx : Cap x a) (b : ℝ) (n : ℕ) : Cap (x / exp b ^ n) (a-n*b) := by
  rw [← Real.exp_nat_mul]
  exact hx.div _
theorem sqrt (hx : Cap x a) : Cap (√x) (a/2) :=
  ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hx.le).trans_eq (Real.exp_half _).symm⟩
theorem add (hx : Cap x a) (hy : Cap y b) : Cap (x+y) (max a b+1) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  apply (add_le_add (hx.mono (le_max_left a b)).le (hy.mono (le_max_right a b)).le).trans
  rw [← mul_two,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_gt_d9]) (exp_pos _).le
theorem ceil (hx : Cap x a) (ha : 0 ≤ a) : Cap (⌈x⌉₊:ℝ) (a+1) := by
  have h := hx.add one
  rw [max_eq_left ha] at h
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one hx.nonneg).le.trans h.le⟩
end
end Cap
end Erdos89
end
section
open Finset
open scoped Classical Pointwise
namespace Erdos89.Additive
section
open Module
variable {G V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {A : Finset G} {f : G → V}
variable [AddCommGroup G] [DecidableEq G]
-- Progression
def interval (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
@[simp] theorem interval_card (m : ℕ) : (interval m).card = 2*m+1 := by
  rw [interval,Int.card_Icc]
  omega
end
end Erdos89.Additive
end
section
open Finset NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors ComplexConjugate NNReal ENNReal
namespace Erdos89
-- Balancing
theorem StableField.degree_pos (F : StableField) : 0 < F.degree := Module.finrank_pos
def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((d : ℝ)⁻¹)
theorem scale_pow {d : ℕ} (hd : 0 < d) (n : ℕ) : scale d n ^ d = (n : ℝ) :=
  Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hd.ne'
theorem scale_pos (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < scale d n :=
  Real.rpow_pos_of_pos (by positivity) _
def geomFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  (minkowskiBound K 1).toReal
theorem geomFactor_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ geomFactor K :=
  ENNReal.toReal_nonneg
section
section
variable {K : Type} [Field K] [NumberField K]
theorem bound_toReal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    (minkowskiBound K I).toReal =
      (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * geomFactor K := by
  have h : 0 ≤ (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg _
  unfold geomFactor minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one, map_one,
    Rat.cast_one, ENNReal.ofReal_one,one_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h, ENNReal.toReal_mul, mul_assoc]
theorem radius_product (R : (K →+* ℂ) → ℝ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) :
    ∏ w : InfinitePlace K, R w.embedding ^ w.mult = ∏ σ, R σ := by
  have he (σ : K →+* ℂ) : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with h|h
    · rw [h]
    · exact paired _ _ fun z => congrArg (fun f => f z) h.symm
  have hm : ∀ σ ∈ (univ : Finset (K →+* ℂ)), InfinitePlace.mk σ ∈ univ :=
    fun _ _ => mem_univ _
  simpa only [prod_const,InfinitePlace.card_filter_mk_eq,he] using
    prod_fiberwise_of_maps_to' hm (fun w => R w.embedding)
theorem body_lower (f : InfinitePlace K → ℝ≥0) :
    (∏ w, (f w : ℝ) ^ w.mult) ≤
      (MeasureTheory.volume (convexBodyLT K f)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp only [NNReal.coe_pow]
  exact le_mul_of_one_le_left (by positivity) (NNReal.coe_le_coe.mpr
    (one_le_convexBodyLTFactor K))
set_option maxHeartbeats 1400000 in
theorem exists_small_multiplier (I : FractionalIdeal (𝓞 K)⁰ K) (hi : I ≠ 0)
    (R : (K →+* ℂ) → ℝ) (pos : ∀ σ, 0 < R σ)
    (paired : ∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ)
    {B : ℝ} (hb : 0 < B)
    (vol : geomFactor K * (∏ σ, R σ) <
      B ^ Module.finrank ℚ K * (FractionalIdeal.absNorm I : ℝ)) :
    ∃ a ∈ I⁻¹, a ≠ 0 ∧ ∀ σ : K →+* ℂ, ‖σ a‖ * R σ < B := by
  let J := Units.mk0 I⁻¹ (inv_ne_zero hi)
  let f : InfinitePlace K → ℝ≥0 :=
    fun w => ⟨B / R w.embedding, (div_pos hb (pos _)).le⟩
  have eq : (∏ w, (f w : ℝ) ^ w.mult) =
      B ^ Module.finrank ℚ K / (∏ σ, R σ) := by
    change (∏ w : InfinitePlace K, (B / R w.embedding) ^ w.mult) = _
    simp_rw [div_pow]
    rw [prod_div_distrib, prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, radius_product R paired]
  have hn : 0 < (FractionalIdeal.absNorm I : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp hi))
  have lt : (minkowskiBound K J).toReal < (∏ w, (f w : ℝ) ^ w.mult) := by
    rw [eq, bound_toReal, show (↑J : FractionalIdeal (𝓞 K)⁰ K) = I⁻¹ from rfl, map_inv₀,
      Rat.cast_inv, inv_mul_eq_div]
    exact (div_lt_div_iff₀ hn (prod_pos fun σ _ => pos σ)).mpr vol
  have htop : MeasureTheory.volume (convexBodyLT K f) ≠ ⊤ := by
    rw [convexBodyLT_volume]
    finiteness
  have hm := (ENNReal.toReal_lt_toReal (minkowskiBound_lt_top K J).ne htop).mp
    (lt.trans_le (body_lower f))
  obtain ⟨a,ha,h0,h⟩ := exists_ne_zero_mem_ideal_lt K J hm
  refine ⟨a,ha,h0,fun σ => ?_⟩
  have hR : R (InfinitePlace.mk σ).embedding = R σ := by
    rcases InfinitePlace.mk_eq_iff.mp (InfinitePlace.mk_embedding (InfinitePlace.mk σ))
        with e|e
    · rw [e]
    · exact paired _ _ fun z => congrArg (fun g => g z) e.symm
  have ha' := h (InfinitePlace.mk σ)
  change ‖σ a‖ < B / R (InfinitePlace.mk σ).embedding at ha'
  rw [hR] at ha'
  exact (lt_div_iff₀ (pos _)).mp ha'
end
end
end Erdos89
end
section
open Finset Filter NumberField
open scoped Classical nonZeroDivisors
namespace Erdos89
-- Integral
def StableField.evalC (F : StableField) : 𝓞 F.K →+* ℂ :=
  F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
theorem StableField.evalC_injective (F : StableField) : Function.Injective F.evalC :=
  F.K.subtype.injective.comp NumberField.RingOfIntegers.coe_injective
def direct (u v : ℂ) (x : ℂ) := u*x + v
theorem direct_injective {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Function.Injective (direct u v) :=
  fun _ _ e => mul_left_cancel₀ hu (add_right_cancel e)
theorem dist_direct (u v x y : ℂ) :
    dist (direct u v x) (direct u v y) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,direct,direct,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem distanceSet_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distanceSet (P.image (direct u v)) = (distanceSet P).image (‖u‖ * ·) := by
  ext d
  constructor
  · intro h
    obtain ⟨z,hz,w,hw,hne,rfl⟩ := mem_distanceSet.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨dist x y,
      mem_distanceSet.mpr ⟨x,hx,y,hy,fun e => hne (congrArg _ e),rfl⟩,
      (dist_direct u v x y).symm⟩
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hr
    exact mem_distanceSet.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,
      (direct_injective hu v).ne hne,dist_direct u v x y⟩
theorem distinctDistances_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    distinctDistances (P.image (direct u v)) = distinctDistances P := by
  unfold distinctDistances
  rw [distanceSet_direct hu]
  exact card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) h)
theorem ratio_direct {u : ℂ} (hu : u ≠ 0) (v : ℂ) (P : Finset ℂ) :
    ratio (P.image (direct u v)) = ratio P := by
  unfold ratio
  rw [distinctDistances_direct hu,card_image_of_injective _ (direct_injective hu v)]
section
section
variable {F : StableField} {P : Finset ℂ} {T : ℝ}
def balancingCost (F : StableField) (T : ℝ) := geomFactor F.K * Real.exp T + 1
theorem balancingCost_one_le (F : StableField) (T : ℝ) : 1 ≤ balancingCost F T :=
  le_add_of_nonneg_left (mul_nonneg (geomFactor_nonneg _) (Real.exp_pos _).le)
set_option maxHeartbeats 1400000 in
theorem BoxData.multiplier (b : BoxData P F T) (hp : 0 < P.card) :
    ∃ a ∈ b.lattice⁻¹, a ≠ 0 ∧ ∀ σ : F.K →+* ℂ,
      ‖σ a‖ * b.R σ < balancingCost F T * scale F.degree P.card := by
  have hC := balancingCost_one_le F T
  have hn : 0 < (FractionalIdeal.absNorm b.lattice : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg b.lattice)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp b.nonzero))
  have hscale := scale_pos F.degree hp
  have hC' : 0 < balancingCost F T := zero_lt_one.trans_le hC
  refine exists_small_multiplier b.lattice b.nonzero b.R b.pos b.paired
    (mul_pos hC' hscale) ?_
  change _ < _ ^ F.degree * _
  rw [mul_pow,scale_pow F.degree_pos]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b.volume (geomFactor_nonneg F.K))
  calc
    _ = geomFactor F.K * Real.exp T * P.card * (FractionalIdeal.absNorm b.lattice : ℝ) := by ring
    _ < _ := by
      apply mul_lt_mul_of_pos_right _ hn
      apply mul_lt_mul_of_pos_right _ (Nat.cast_pos.mpr hp)
      exact lt_of_lt_of_le (lt_add_one _) (le_self_pow₀ hC F.degree_pos.ne')
end
end
end Erdos89
end
section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
section
variable {K : Type} [Field K] [NumberField K]
-- Packing
def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ := σ.comp (algebraMap (𝓞 K) K)
theorem finite_box (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {x : 𝓞 K | ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R}.Finite := by
  refine Set.Finite.of_injOn (f := algebraMap (𝓞 K) K) ?_
    RingOfIntegers.coe_injective.injOn (Embeddings.finite_of_norm_le K ℂ R)
  exact fun x hx => ⟨RingOfIntegers.isIntegral_coe x,hx⟩
def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  (finite_box K R).toFinset
@[simp] theorem mem_box {R : ℝ} {x : 𝓞 K} :
    x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖emb σ x‖ ≤ R :=
  Set.Finite.mem_toFinset _
theorem sub_box {x y : 𝓞 K} {R S : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K S) :
    x-y ∈ box K (R+S) := by
  refine mem_box.mpr fun σ => ?_
  rw [map_sub]
  exact (norm_sub_le ..).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))
theorem reduction_injective {A : Finset (𝓞 K)} {R : ℝ} (h : A ⊆ box K R)
    {m : ℕ} (hm : 2*R < (m : ℝ)) :
    Set.InjOn (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)})) (A : Set (𝓞 K)) := by
  intro x hx y hy e
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e)
  by_cases h0 : v = 0
  · exact sub_eq_zero.mp (by simpa [h0] using hv)
  obtain ⟨σ,hσ⟩ : ∃ σ : K →+* ℂ, 1 ≤ ‖emb σ v‖ := exists_conjugate_one_le_norm h0
  have hxy := mem_box.mp (sub_box (h hx) (h hy)) σ
  rw [hv,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at hxy
  have := le_mul_of_one_le_right (Nat.cast_nonneg m : (0:ℝ) ≤ m) hσ
  linarith
theorem card_box_nat {R : ℝ} (K : Type) [Field K] [NumberField K]
    {m : ℕ} (hm : 2*R < (m : ℝ)) (hpos : m ≠ 0) :
    (box K R).card ≤ m ^ Module.finrank ℚ K := by
  let I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)}
  have hc : Nat.card (𝓞 K ⧸ I) = m ^ Module.finrank ℚ K := by
    change Ideal.absNorm I = _
    unfold I
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (hc.symm ▸ pow_ne_zero _ hpos)
  have hi := reduction_injective (K := K) (A := box K R) (Subset.refl _) hm
  have hcard := Nat.card_le_card_of_injective
    (fun x : ↥(box K R) => Ideal.Quotient.mk I x) (fun x y he =>
      Subtype.ext (hi x.property y.property he))
  rw [hc,Nat.card_eq_fintype_card,Fintype.card_coe] at hcard
  exact hcard
theorem card_box (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
    ((box K R).card : ℝ) ≤ (2*R+1)^Module.finrank ℚ K := by
  have hm : 2*R < (↑(⌊2*R⌋₊ + 1) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
  apply le_trans (Nat.cast_le.mpr (card_box_nat K hm (Nat.succ_ne_zero _)))
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (show 0 ≤ 2*R by positivity)]) _
end
end Erdos89.Lattice
end
section
open Finset NumberField IsDedekindDomain
open scoped Classical
namespace Erdos89.Lattice
section
variable {K : Type} [Field K] [NumberField K]
-- SmallReps
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
end
end Erdos89.Lattice
end
section
open Finset NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors Topology
namespace Erdos89.Lattice
-- IdealCount
abbrev NZ (K : Type) [Field K] [NumberField K] := ↥(Ideal (𝓞 K))⁰
section
variable {K : Type} [Field K] [NumberField K]
def sizeI (I : NZ K) : ℝ := Ideal.absNorm (I : Ideal (𝓞 K))
theorem one_le_sizeI (I : NZ K) : 1 ≤ sizeI I := by
  unfold sizeI
  exact_mod_cast (show 1 ≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)
theorem sizeI_pos (I : NZ K) : 0 < sizeI I := one_pos.trans_le (one_le_sizeI I)
@[simp] theorem sizeI_one (K : Type) [Field K] [NumberField K] :
    sizeI (1 : NZ K) = 1 := by simp [sizeI]
theorem sizeI_mul (I J : NZ K) : sizeI (I*J) = sizeI I * sizeI J := by
  simp only [sizeI,Submonoid.coe_mul,map_mul,Nat.cast_mul]
theorem finite_ideals (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {I : NZ K | sizeI I ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌈X⌉₊).subset
  intro I hI
  exact Nat.cast_le (α := ℝ) |>.mp ((show sizeI I ≤ X from hI).trans (Nat.le_ceil _))
def primeSize (p : Place K) : ℝ := Ideal.absNorm p.asIdeal
theorem one_lt_primeSize (p : Place K) : 1 < primeSize p := by
  unfold primeSize
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p
theorem two_le_primeSize (p : Place K) : 2 ≤ primeSize p := by
  unfold primeSize
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm p)
theorem primeSize_pos (p : Place K) : 0 < primeSize p := one_pos.trans (one_lt_primeSize p)
def primeNZ (p : Place K) : NZ K := ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩
end
end Erdos89.Lattice
end
section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
section
variable {K : Type} [Field K] [NumberField K]
-- PrimeLog
theorem primeNZ_inj : Function.Injective (@primeNZ K _ _) := by
  intro p q h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)
theorem finite_places (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {p : Place K | primeSize p ≤ X}.Finite :=
  (finite_ideals K X).preimage primeNZ_inj.injOn
def places (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_places K X).toFinset
@[simp] theorem mem_places {X : ℝ} {p : Place K} : p ∈ places K X ↔ primeSize p ≤ X :=
  Set.Finite.mem_toFinset _
theorem sum_log_primes_dvd (I : NZ K) (B : Finset (Place K)) :
    (∑ p ∈ B with p.asIdeal ∣ I.val, Real.log (primeSize p)) ≤ Real.log (sizeI I) := by
  let S := B.filter (fun p => p.asIdeal ∣ I.val)
  have hd : (∏ p ∈ S, p.asIdeal) ∣ I.val :=
    prod_dvd_of_coprime (fun p _ q _ hpq => p.isCoprime_of_ne q hpq)
      (fun _ h => (mem_filter.mp h).2)
  have he := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
  have hh : (∏ p ∈ S, primeSize p) ≤ sizeI I := by
    rw [map_prod] at he
    unfold primeSize sizeI
    exact_mod_cast he
  rw [← Real.log_prod (fun p _ => (primeSize_pos p).ne')]
  exact Real.log_le_log (prod_pos fun p _ => primeSize_pos p) hh
-- Exchange
structure Exchange (K : Type) [Field K] [NumberField K] where
  act : Place K → Place K
  inv : Function.Involutive act
  size : ∀ p, primeSize (act p) = primeSize p
end
section
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
-- Principal
def principal (v : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {v}
omit [NumberField K] in
@[simp] theorem principal_ne {v : 𝓞 K} : principal v ≠ 0 ↔ v ≠ 0 :=
  not_congr Ideal.span_singleton_eq_bot
theorem integral_norm (v : 𝓞 K) :
    (Ideal.absNorm (principal v) : ℝ) = ∏ σ : K →+* ℂ, ‖emb σ v‖ := by
  have he : (Algebra.norm ℚ) (v:K) = algebraMap ℤ ℚ ((Algebra.norm ℤ) v) :=
    Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ ℤ⁰ v
  rw [principal,Ideal.absNorm_span_singleton,← radius_product]
  · have h : ∀ w : InfinitePlace K, ‖emb w.embedding v‖ = w v :=
      fun w => InfinitePlace.norm_embedding_eq w _
    simp_rw [h]
    rw [InfinitePlace.prod_eq_abs_norm,he]
    simp
  · intro σ τ h
    change ‖σ v‖ = ‖τ v‖
    rw [h]
    simp
theorem principal_bound {R : ℝ} {v : 𝓞 K} (h : v ∈ box K R) :
    (Ideal.absNorm (principal v) : ℝ) ≤ R ^ Module.finrank ℚ K := by
  rw [integral_norm]
  apply (prod_le_prod (fun σ _ => norm_nonneg _) (fun σ _ => mem_box.mp h σ)).trans_eq
  rw [prod_const,card_univ,Embeddings.card]
end
section
variable {K : Type} [Field K] [NumberField K]
-- Conjugation
theorem map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map f I) = Ideal.absNorm I :=
  Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv
def mapped (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) : Place K where
  asIdeal := Ideal.map f p.asIdeal
  isPrime := by
    have := p.isPrime
    exact Ideal.map_isPrime_of_equiv f
  ne_bot := fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)
theorem mapped_twice {f : 𝓞 K ≃+* 𝓞 K} (hf : Function.Involutive f) :
    Function.Involutive (mapped f) := by
  have h : f.toRingHom.comp f.toRingHom = RingHom.id _ := RingHom.ext fun x => hf x
  intro p
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal) = _
  rw [Ideal.map_map,h,Ideal.map_id]
def ord (p : Place K) (I : Ideal (𝓞 K)) := multiplicity p.asIdeal I
theorem ord_ge (p : Place K) {I : Ideal (𝓞 K)} (hi : I ≠ 0) {m : ℕ} :
    m ≤ ord p I ↔ p.asIdeal ^ m ∣ I :=
  (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm
theorem ord_mul (p : Place K) {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ord p (I*J) = ord p I + ord p J :=
  multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))
theorem ord_span_map (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) {v : 𝓞 K} (hv : v ≠ 0) :
    ord (mapped f p) (principal (f v)) = ord p (principal v) := by
  have hfv := f.map_ne_zero_iff.mpr hv
  have h (m : ℕ) : m ≤ ord (mapped f p) (principal (f v)) ↔ m ≤ ord p (principal v) := by
    rw [ord_ge _ (principal_ne.mpr hfv),ord_ge _ (principal_ne.mpr hv),
      principal,principal,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
    change f v ∈ Ideal.map f p.asIdeal ^ m ↔ _
    rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
    simp only [f.injective.eq_iff,exists_eq_right]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)
end
end Erdos89.Lattice
end
section
open Finset NumberField
open scoped Classical
open Erdos89.Lattice
namespace Erdos89.StableField
section
variable (F : StableField)
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)
theorem conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))
def flip : 𝓞 F.K ≃+* 𝓞 F.K := RingOfIntegers.mapRingEquiv
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)
@[simp] theorem eval_flip (v : 𝓞 F.K) : F.evalC (F.flip v) = starRingEnd ℂ (F.evalC v) := rfl
theorem flip_inv : Function.Involutive F.flip := by
  intro v
  apply F.evalC_injective
  rw [eval_flip,eval_flip,Complex.conj_conj]
def mirror : Exchange F.K where
  act := mapped F.flip
  inv := mapped_twice F.flip_inv
  size p := congrArg Nat.cast (map_size F.flip p.asIdeal)
end
end Erdos89.StableField
end
section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.FinitePlace
section
open Erdos89.Lattice Motion
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}
-- LocalDigits
abbrev val (v : Place 𝕜) := v.valuation 𝕜
abbrev O (v : Place 𝕜) := (val v).valuationSubring
abbrev Res (v : Place 𝕜) := IsLocalRing.ResidueField (O v)
theorem integer (v : Place 𝕜) (x : 𝓞 𝕜) : val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)
def inc (v : Place 𝕜) : 𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)
theorem residue_eq {a b : O v} :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  rfl
def reduce (v : Place 𝕜) : (𝓞 𝕜 ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
    intro a ha
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
    exact (v.valuation_lt_one_iff_mem a).mpr ha)
theorem onto (v : Place 𝕜) : Function.Surjective (reduce v) := by
  intro r
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have ha : val v a ≤ 1 := a.property
  obtain ⟨x,hx⟩ := v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx
theorem card_res (v : Place 𝕜) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm
instance resFinite (v : Place 𝕜) : Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)
abbrev prime (v : Place 𝕜) := ringChar (Res v)
theorem natPrime (v : Place 𝕜) : Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _
end
end Erdos89.FinitePlace
end
section
open Finset Real
open scoped Classical
namespace Erdos89.Classes
section
variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}
-- Agreements
lemma logs_divisors (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S with p ∣ n+1, log (p:ℝ) ≤ log ((n:ℝ)+1) := by
  have hs : S.filter (fun p => p ∣ n+1) ⊆ (n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨h _ hp,hd,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · exact fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
  · have h' : ∀ p ∈ (n+1).primeFactors, 0 < (p:ℝ) :=
      fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    rw [← log_prod (fun p hp => (h' p hp).ne')]
    apply log_le_log (prod_pos h')
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (n+1))
lemma count_logs (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ S, (↑(n/p):ℝ) * log p ≤ (n:ℝ)*log n := by
  calc
    _ = ∑ p ∈ S, ∑ a ∈ range n, if p ∣ a+1 then log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    _ ≤ ∑ _ ∈ range n, log (n:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun a ha => ?_
      rw [← sum_filter]
      exact (logs_divisors h a).trans (log_le_log (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ha)))
    _ = _ := by simp
lemma division_half (hp : 0 < p) (hn : p ≤ n) :
    (n:ℝ)*(p:ℝ)⁻¹ ≤ 2*(↑(n/p):ℝ) := by
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hp' := Nat.div_pos hn hp
  have hh : n < p*(n/p)+p := by
    have hv := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    omega
  have hu : p ≤ p*(n/p) := Nat.le_mul_of_pos_right p hp'
  have h : n ≤ 2*(n/p)*p := by rw [mul_assoc,mul_comm (n/p)]; omega
  exact_mod_cast h
set_option maxHeartbeats 1400000 in
theorem interval_reciprocal (h : ∀ p ∈ S, Nat.Prime p) (ht : 1 ≤ t)
    (hs : ∀ p ∈ S, t ≤ (p:ℝ) ∧ (p:ℝ) ≤ t^2) :
    ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 4 := by
  rcases S.eq_empty_or_nonempty with h0|⟨p,hp⟩
  · simp [h0]
  have hp' := h p hp
  have ht' : 1 < t := by
    by_contra! h'
    have hh := le_antisymm h' ht
    have hq := (hs p hp).2
    rw [hh,one_pow] at hq
    exact hp'.one_lt.not_ge (by exact_mod_cast hq)
  let n := ⌊t^2⌋₊
  have hn (q) (hq : q ∈ S) : q ≤ n := Nat.le_floor (hs q hq).2
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (hp'.pos.trans_le (hn p hp))
  have hl := Real.log_pos ht'
  apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
  rw [mul_sum]
  have hu (p) (hp : p ∈ S) :
      n*log t*(p:ℝ)⁻¹ ≤ 2*((↑(n/p):ℝ)*log p) := by
    rw [mul_right_comm,← mul_assoc]
    exact mul_le_mul (division_half (h p hp).pos (hn _ hp))
      (log_le_log (by positivity) (hs p hp).1) hl.le (by positivity)
  refine (sum_le_sum hu).trans ?_
  rw [← mul_sum]
  have hu := log_le_log hn' (Nat.floor_le (sq_nonneg t))
  rw [log_pow] at hu
  push_cast at hu
  linarith [count_logs h n,mul_le_mul_of_nonneg_left hu hn'.le]
end
section
variable {d t N r R W X : ℝ} {m n p k : ℕ} {S : Finset ℕ}
variable {ι α : Type*} [DecidableEq ι] {I J : Finset ι} {A : Finset α}
    {f : ι → ℕ} {w : ι → ℝ} {q : α → ι → Prop}
def Multiplicity (I : Finset ι) (f : ι → ℕ) (d : ℝ) :=
  ∀ p, ((I.filter fun i => f i = p).card:ℝ) ≤ d
lemma Multiplicity.weight (hm : Multiplicity I f d) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (hf : ∀ i ∈ I, Nat.Prime (f i))
    (h : ∀ i ∈ I, t ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ t^2) :
    ∑ i ∈ I, (f i:ℝ)⁻¹ ≤ 4*d := by
  have hq : ∑ p ∈ I.image f, (p:ℝ)⁻¹ ≤ 4 := by
    apply interval_reciprocal _ ht
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact h i hi
    · rintro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact hf i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq hd)
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi),sum_mul]
  refine sum_le_sum fun p _ => ?_
  calc
    _ = (I.filter fun i => f i = p).card*(p:ℝ)⁻¹ := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm p) (by positivity)
end
section
open Motion
open scoped ComplexConjugate
variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}
open FinitePlace Erdos89.Lattice
variable {F : StableField} {p : Place F.K}
    {b : Bool} {x y : ℂ}
variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}
variable {s z : Segment} {D B' : Finset Segment} {d X : ℝ} {k l : ℕ} {v : ℝ}
variable {live : Finset ℝ}
variable {C₀ F₀ : ℝ} {cap : ℕ} {A₀ : Finset Comparison}
variable {S T₀ : Finset Segment} {ρ : Type*} [DecidableEq ρ] {f : Segment → ρ}
-- LargeOrders
lemma image_refine {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {D : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) :
    (D.image g).card ≤ (D.image f).card := by
  have hs : Set.SurjOn g ↑D ↑(D.image g) := by rw [coe_image]; exact Set.surjOn_image ..
  obtain ⟨B,hb,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  have hj : Set.InjOn f ↑B := fun _ hx _ hy hh => hi hx hy (h _ (hb hx) _ (hb hy) hh)
  rw [← he,card_image_of_injOn hi,← card_image_of_injOn hj]
  exact card_le_card (image_subset_image hb)
end
end Erdos89.Classes
end
section
open Finset Real
open scoped Classical ComplexConjugate Pointwise
namespace Erdos89.Levels
section
open Erdos89.Lattice Motion FinitePlace
variable {P U V W : Finset ℂ} {D E S : Finset Segment} {A : Finset Comparison}
    {s p : Segment} {z : Comparison} {x y a : ℂ} {j k r : ℤ} {g : Motion}
    {C H R B M T Z u v d : ℝ} {ι : Type} [DecidableEq ι] {I O : Finset ι}
    {i : ι} {F : StableField} {b : Bool}
open NumberField IsDedekindDomain
variable {ps : ι → Place F.K}
variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
-- OrderLayers
theorem prime_le_norm (p : Place 𝕜) : prime p ≤ Ideal.absNorm p.asIdeal := by
  let _ : Fact (prime p).Prime := ⟨natPrime p⟩
  let f := ZMod.castHom (dvd_refl (prime p)) (Res p)
  have h := Nat.card_le_card_of_injective f f.injective
  rwa [FinitePlace.card_res, Nat.card_eq_fintype_card, ZMod.card] at h
theorem dvd_char (p : Place 𝕜) :
    p.asIdeal ∣ Ideal.span {(prime p : 𝓞 𝕜)} := by
  let _ : p.asIdeal.IsMaximal := p.isMaximal
  let _ := Ideal.Quotient.field p.asIdeal
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
  apply (reduce p).injective
  rw [map_natCast, map_natCast, map_zero, CharP.cast_eq_zero (Res p)]
theorem norm_le_prime_pow (p : Place 𝕜) :
    Ideal.absNorm p.asIdeal ≤ prime p ^ Module.finrank ℚ 𝕜 := by
  have h := map_dvd Ideal.absNorm (dvd_char p)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
  exact Nat.le_of_dvd (pow_pos (natPrime p).pos _) h
theorem multiplicity (I : Finset (Place 𝕜)) :
    Classes.Multiplicity I prime (Module.finrank ℚ 𝕜) := by
  intro l
  let O := I.filter fun p => prime p = l
  change (O.card : ℝ) ≤ _
  rw [Nat.cast_le]
  by_cases h : O.Nonempty
  · obtain ⟨p,hp⟩ := h
    have hl : Nat.Prime l := (mem_filter.mp hp).2 ▸ natPrime p
    have hd : (∏ q ∈ O, q.asIdeal) ∣ Ideal.span {(l : 𝓞 𝕜)} :=
      prod_dvd_of_coprime (fun q _ r _ hqr => q.isCoprime_of_ne r hqr)
        (fun q hq => by rw [← (mem_filter.mp hq).2]; exact dvd_char q)
    have he := map_dvd Ideal.absNorm hd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at he
    apply (Nat.pow_le_pow_iff_right hl.one_lt).mp
    apply le_trans _ (Nat.le_of_dvd (pow_pos hl.pos _) he)
    rw [← prod_const]
    exact prod_le_prod' fun q hq => (mem_filter.mp hq).2 ▸ prime_le_norm q
  · simp [not_nonempty_iff_eq_empty.mp h]
end
end Erdos89.Levels
end
section
open Finset Real Filter
open scoped Classical
namespace Erdos89.Growth
section
variable {f g : ℝ → ℝ} {a b c d : ℝ}
-- UniformPlaces
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)
end
end Erdos89.Growth
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Progress
section
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- FractionalModel
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)
theorem card_sides (M : ι → ℕ) : (sides M).card = ∏ i, (2*M i+1) := by
  simp [sides,Fintype.card_piFinset]
end
section
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open scoped Topology
namespace Model
section
variable  {y₀ : ℂ → ℂ} {v w u : ι → ℂ} {I : Finset ι}
-- LocalCountable
def Preserves (Q : Finset ℂ) (f : ℂ → ℂ) :=
  ∀ c ∈ Motion.all Q, dist (f c.1.1) (f c.1.2) = dist (f c.2.1) (f c.2.2)
set_option maxHeartbeats 1400000 in
theorem not_more (he : Preserves Q y₀) :
    distinctDistances (Q.image y₀) ≤ distinctDistances Q := by
  let f := fun s : Segment => dist (y₀ s.1) (y₀ s.2)
  have h : distanceSet (Q.image y₀) ⊆ Q.offDiag.image f := by
    intro t ht
    obtain ⟨⟨z,w⟩,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hz,hw,hne⟩ := mem_offDiag.mp hs
    obtain ⟨x,hx,hz⟩ := mem_image.mp hz
    obtain ⟨y,hy,hw⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,fun h => hne
      (hz.symm.trans ((congrArg _ h).trans hw))⟩,by simp [f,hz,hw]⟩
  apply le_trans (card_le_card h)
  have hs (s) (hs : s ∈ Q.offDiag.image f) : ∃ p ∈ Q.offDiag, f p = s := mem_image.mp hs
  choose! g hg hf using hs
  apply card_le_card_of_injOn (fun s => lengthOf (g s))
  · exact fun s h => mem_image.mpr ⟨_,hg s h,rfl⟩
  · intro x hx y hy he'
    have e : (g x,g y) ∈ Motion.all Q := mem_comparisons.mpr ⟨hg _ hx,hg _ hy,he'⟩
    exact (hf x hx).symm.trans ((he _ e).trans (hf y hy))
end
end Model
end
section
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Polynomial
variable {a : ℝ} {P₀ : ℤ[X]}
-- ScaleTuple
def Capped (F : StableField) (x : ℂ) (H : ℝ) :=
  ∃ z : F.K, (z:ℂ) = x ∧ ∀ σ : F.K →+* ℂ, ‖σ z‖ ≤ H
theorem Capped.mem (h : Capped F x H) : x ∈ F.K := by
  obtain ⟨z,rfl,_⟩ := h
  exact z.property
theorem Capped.scale (h : Capped F x H) (n : ℕ) :
    Capped F ((n:ℂ)*x) (n*H) := by
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(n:F.K)*z,by simp,fun σ => ?_⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hz σ) (by positivity)
theorem Capped.mono (h : Capped F x H) (he : H ≤ J) : Capped F x J := by
  obtain ⟨z,rfl,hz⟩ := h
  exact ⟨_,rfl,fun σ => (hz σ).trans he⟩
end
section
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
-- IntegralImage
theorem Capped.add (h : Capped F x H) (k : Capped F y J) : Capped F (x+y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b,rfl,fun σ => ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (ha σ) (hb σ))
theorem Capped.sub (h : Capped F x H) (k : Capped F y J) : Capped F (x-y) (H+J) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a-b,rfl,fun σ => ?_⟩
  rw [map_sub]
  exact (norm_sub_le _ _).trans (add_le_add (ha σ) (hb σ))
def Whole (F : StableField) (x : ℂ) (H : ℝ) : Prop :=
  IsIntegral ℤ x ∧ Capped F x H
theorem Whole.sub (h : Whole F x H) (k : Whole F y J) : Whole F (x-y) (H+J) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
theorem Whole.mono (h : Whole F x H) (he : H ≤ J) : Whole F x J :=
  ⟨h.1,h.2.mono he⟩
theorem affine_dist (u v x y : ℂ) : dist (u*x+v) (u*y+v) = ‖u‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub,← mul_sub,norm_mul]
theorem affine_preserves (u v : ℂ) : Model.Preserves P (fun x => u*x + v) := by
  intro c hc
  rw [affine_dist,affine_dist,show dist c.1.1 c.1.2 = dist c.2.1 c.2.2 from
    (mem_comparisons.mp hc).2.2]
theorem affine_inj (h : x ≠ 0) (v : ℂ) : Function.Injective (fun p => x*p+v) := by
  exact fun _ _ he => mul_left_cancel₀ h (add_right_cancel he)
theorem scaled_ratio (P : Finset ℂ) {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ratio (P.image fun x => u*x + v) ≤ ratio P := by
  rw [ratio,ratio,card_image_of_injective _ (affine_inj hu v)]
  gcongr
  exact Model.not_more (affine_preserves _ _)
end
section
open Motion Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
open Growth
variable {a b c d δ ρ W₀ Z : ℝ} {l : ℕ}
-- WideField
theorem Whole.add (h : Whole F x H) (h' : Whole F y J) : Whole F (x+y) (H+J) :=
  ⟨h.1.add h'.1,h.2.add h'.2⟩
theorem Whole.nsmul (h : ∀ x ∈ P, Whole F x H) (hy : y ∈ n • P) :
    Whole F y (n*H) := by
  induction n generalizing y with
  | zero =>
    rw [zero_smul,Finset.mem_zero] at hy
    subst y
    exact ⟨isIntegral_zero,0,by simp,fun σ => by simp⟩
  | succ n ih =>
    rw [succ_nsmul] at hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih ha).add (h b hb)
def copy (P : Finset ℂ) (u v : ℂ) := P.image fun x => u*x+v
theorem copy_card (P : Finset ℂ) (hu : x ≠ 0) (y : ℂ) : (copy P x y).card = P.card :=
  card_image_of_injective _ (affine_inj hu y)
end
end Erdos89.Progress
namespace Erdos89.Rotation
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
-- OrderEstimate
def inc (F : StableField) : 𝓞 F.K →+* ℂ := F.K.subtype.comp (algebraMap (𝓞 F.K) F.K)
theorem whole_box (F : StableField) (u : ℂ) (H : ℝ) :
    Whole F u H ↔ ∃ v ∈ Lattice.box F.K H, inc F v = u := by
  have he (x : F.K) : IsIntegral ℤ (x:ℂ) ↔ IsIntegral ℤ x :=
    isIntegral_algHom_iff F.K.subtype.toIntAlgHom F.K.subtype.injective
  constructor
  · rintro ⟨hi,x,rfl,hx⟩
    exact ⟨⟨x,(he x).mp hi⟩,Lattice.mem_box.mpr hx,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨(he _).mpr v.property,v,rfl,Lattice.mem_box.mp hv⟩
def pick (F : StableField) (x : ℂ) : F.K := if hx : x ∈ F.K then ⟨x,hx⟩ else 0
theorem pick_spec (hx : x ∈ F.K) : (pick F x:ℂ) = x := by simp [pick,hx]
@[simp] theorem pick_coe (x : F.K) : pick F (x:ℂ) = x := by simp [pick,x.property]
theorem pick_sub (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x-y) = pick F x - pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.sub_mem hx hy),Subfield.coe_sub,pick_spec hx,pick_spec hy]
theorem pick_mul (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x*y) = pick F x * pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.mul_mem hx hy),Subfield.coe_mul,pick_spec hx,pick_spec hy]
theorem pick_div (hx : x ∈ F.K) (hy : y ∈ F.K) : pick F (x/y) = pick F x / pick F y := by
  apply Subtype.ext
  rw [pick_spec (F.K.div_mem hx hy),Subfield.coe_div,pick_spec hx,pick_spec hy]
theorem pick_ne (hx : x ∈ F.K) (hz : x ≠ 0) : pick F x ≠ 0 := by
  intro he
  exact hz ((pick_spec hx).symm.trans (by rw [he]; rfl))
theorem picked (h : Capped F x H) (σ : F.K →+* ℂ) : ‖σ (pick F x)‖ ≤ H := by
  obtain ⟨z,rfl,hz⟩ := h
  simpa using hz σ
theorem norm_pos {x : 𝓞 L₀} (hx : x ≠ 0) : 0 < Ideal.absNorm (principal x) :=
  Nat.pos_of_ne_zero fun h => (principal_ne.mpr hx) (Ideal.absNorm_eq_zero_iff.mp h)
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
open IsDedekindDomain FinitePlace
def rates (F : StableField) (x : ℂ) (p : Place F.K) := val p (pick F x)
def logs (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := log ‖σ (pick F x)‖
def flags (F : StableField) (x : ℂ) (σ : F.K →+* ℂ) := ⌊logs F x σ⌋
theorem log_ratio (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0)
    (he : flags F u = flags F v) (σ : F.K →+* ℂ) :
    ‖σ (pick F u / pick F v)‖ ≤ exp 1 := by
  have ht := congrFun he σ
  have h : logs F u σ ≤ 1 + logs F v σ := by
    unfold flags at ht
    linarith [Int.floor_le (logs F v σ),Int.lt_floor_add_one (logs F u σ),congrArg (Int.cast (R:=ℝ)) ht]
  have hp : 0 < ‖σ (pick F u)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hu hu'))
  have hq : 0 < ‖σ (pick F v)‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne hv hv'))
  rw [map_div₀,norm_div,div_le_iff₀ hq,← log_le_log_iff hp (by positivity),log_mul (by positivity) hq.ne',log_exp]
  exact h
set_option maxHeartbeats 1400000 in
theorem order_flag_size (hh : ∀ u ∈ U, u ∈ F.K ∧ u ≠ 0)
    (hr : ∀ u ∈ U, ∀ v ∈ U, rates F u = rates F v)
    (hf : ∀ u ∈ U, ∀ v ∈ U, flags F u = flags F v) :
    (U.card:ℝ) ≤ (2*exp 1+1)^F.degree := by
  obtain rfl|⟨v,hv⟩ := U.eq_empty_or_nonempty
  · simp only [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hm,hz⟩ := hh _ hv
  have hs : U ⊆ (Lattice.box F.K (exp 1)).image (fun x => inc F x * v) := by
    intro u hu
    obtain ⟨hn,hq⟩ := hh _ hu
    have ht (p : Place F.K) : val p (pick F u / pick F v) ≤ 1 := by
      have he : val p (pick F u) = val p (pick F v) := congrFun (hr _ hu _ hv) p
      rw [map_div₀,he,div_self (show val p (pick F v) ≠ 0 by
        exact (map_ne_zero _).mpr (pick_ne hm hz))]
    obtain ⟨x,hx⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R:=𝓞 F.K) _ _ ht
    refine mem_image.mpr ⟨x,Lattice.mem_box.mpr fun σ => ?_,?_⟩
    · change ‖σ (algebraMap _ F.K x)‖ ≤ _
      rw [hx]
      exact log_ratio hn hm hq hz (hf _ hu _ hv) σ
    change (↑(algebraMap _ F.K x):ℂ)*v = u
    rw [hx,Subfield.coe_div,pick_spec hn,pick_spec hm,div_mul_cancel₀ _ hz]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans (Lattice.card_box _ (exp_pos _).le)
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
-- GeneratedField
abbrev Idx (F : StableField) := Fin F.degree
structure Frame (F : StableField) (a : ℝ) where
  v : Idx F → 𝓞 F.K
  basis : Module.Basis (Idx F) ℚ F.K
  agrees : ∀ i, (v i:F.K) = basis i
  size : ∀ i, v i ∈ Lattice.box F.K (exp a)
theorem trace_cast (x : 𝓞 L₀) : (Algebra.trace ℤ (𝓞 L₀) x:ℚ) = Algebra.trace ℚ L₀ (x:L₀) :=
  (Algebra.trace_localization (Rₘ := ℚ) (Sₘ := L₀) ℤ ℤ⁰ x).symm
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
open Erdos89.FinitePlace
namespace PrimeCount
section
variable {p₀ : Place L₀} {I₀ : Finset (Place L₀)} {x₀ : 𝓞 L₀} {e₀ : L₀}
-- RosterPayment
theorem support_product {I : Ideal (𝓞 L₀)}
    (h : ∀ p ∈ I₀, p.asIdeal ∣ I) :
    ∏ p ∈ I₀, Ideal.absNorm p.asIdeal ∣ Ideal.absNorm I := by
  rw [← map_prod]
  apply map_dvd
  exact prod_dvd_of_coprime (fun p _ q _ he => p.isCoprime_of_ne q he) h
end
end PrimeCount
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
open Erdos89.FinitePlace PrimeCount
variable {p₀ : Place F.K}
theorem nz_of_unit (h : ‖u‖ = 1) : u ≠ 0 := fun e => by simp [e] at h
theorem rates_ne (h : u ∈ F.K) (hu : u ≠ 0) (p : Place F.K) :
    rates F u p ≠ 0 := (val p).ne_zero_iff.mpr (pick_ne h hu)
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
namespace Passing
section
variable {ω ε C₀ c₀ ξ : ℝ} {α : Type} [DecidableEq α]
    {f : ℂ → α} {R₀ : α → ℂ → Prop} {I₀ : Finset α}
variable {S₁ S₂ : Finset Segment}
-- GraphCoverage
def hits (D E : Finset Segment) : ℝ := (D ∩ E).card
end
end Passing
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open Passing
variable {ω ε C₀ c₀ ξ : ℝ} {Γ : Finset Motion} {V₀ : Motion → Finset Segment}
-- SignificantSet
theorem linear_count (P : Finset ℂ) (hh : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, mass P g ≤ (U.card:ℝ)*(P.card:ℝ)^2 := by
  have he : ∑ g ∈ Γ, Motion.k P g ≤ U.card*P.card^2 := by
    rw [← sum_fiberwise_of_maps_to (g := Motion.u) hh]
    refine (sum_le_sum (g := fun _ => P.card^2) ?_).trans ?_
    · intro u _
      exact first_moment _ _ u fun g h => (mem_filter.mp h).2
    rw [sum_const,smul_eq_mul]
  unfold mass
  exact_mod_cast he
theorem domain_sub (P : Finset ℂ) (g : Motion) : domain P g ⊆ P := filter_subset ..
theorem act_first (h : c ∈ Motion.all P) : c.1.1 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.1 = c.2.1 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (left_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
theorem act_second (h : c ∈ Motion.all P) : c.1.2 ∈ domain P (ofPair c) ∧
    (ofPair c).act c.1.2 = c.2.2 := by
  obtain ⟨he,hh⟩ := mem_matchesOf.mp (right_mem h)
  obtain ⟨hl,hr⟩ := mem_product.mp he
  exact ⟨mem_domain.mpr ⟨hl,hh.symm ▸ hr⟩,hh⟩
theorem mass_lower (h : c ∈ Motion.all P) : 2 ≤ mass P (ofPair c) := by
  have hn := (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  have hh : {c.1.1,c.1.2} ⊆ domain P (ofPair c) :=
    insert_subset (act_first h).1 (singleton_subset_iff.mpr (act_second h).1)
  have he := card_le_card hh
  rw [card_pair hn] at he
  unfold mass Motion.k
  exact_mod_cast he
theorem same_motion {d : Comparison} (h : c ∈ Motion.all P) (h' : d ∈ Motion.all P)
    (he : ofPair c = ofPair d) (hs : c.1 = d.1) : c = d := by
  refine Prod.ext hs (Prod.ext ?_ ?_)
  · rw [← (act_first h).2, he, hs,(act_first h').2]
  · rw [← (act_second h).2, he, hs,(act_second h').2]
theorem comparison_sum (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ D)
    (hh : ∀ c ∈ S, c.1 ∈ V₀ (ofPair c)) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, hits D (V₀ g) := by
  have he : Set.MapsTo ofPair ↑S ↑(S.image ofPair) :=
    fun _ h => mem_image_of_mem _ h
  rw [card_eq_sum_card_fiberwise he,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  refine Nat.cast_le.mpr (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro c h
    obtain ⟨hc,rfl⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨hd c hc,hh c hc⟩
  intro c hc d h' he'
  obtain ⟨hc,hec⟩ := mem_filter.mp hc
  obtain ⟨hd,hed⟩ := mem_filter.mp h'
  exact same_motion (hs hc) (hs hd) (hec.trans hed.symm) he'
theorem many_matches (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hu : ∀ g ∈ Γ, ‖g.u‖ = 1)
    (hm : ∀ g ∈ Γ, 2 ≤ mass P g ∧ exp (-X)*P.card ≤ mass P g) :
    ∑ g ∈ Γ, mass P g ^ 2 ≤ 8*C*(1+X)*(P.card:ℝ)^3 := by
  let v := max 2 (exp (-X)*P.card)
  have hn' : (2:ℝ) ≤ P.card := by exact_mod_cast hn
  have hv : v ≤ P.card := max_le hn'
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (exp_le_one_iff.mpr (by linarith)))
  have he := (hC.full_band hc hu (le_max_left ..) hv (fun g h => ⟨max_le (hm g h).1
    (hm g h).2, mass_le _ _⟩)).1
  have hpos : (0:ℝ) < P.card := by linarith
  have ht := log_le_log (by positivity : 0 < exp (-X)*P.card) (le_max_right 2 _)
  rw [log_mul (exp_pos _).ne' hpos.ne',log_exp] at ht
  have hl : 1+log P.card-log v ≤ 1+X := by unfold v; linarith
  exact he.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring)))
def rotation (c : Comparison) := (ofPair c).u
end
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace PrimeMass
section
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}
-- UniformMertens
theorem rank_bound (hn : 0 < n) (hh : log n ≤ H) :
    (rankOfDiscrBdd n:ℝ) ≤ 2*(H+3) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have hl : (1:ℝ)/2 ≤ log (3*π/4) :=
    (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2).trans
      (log_le_log (by norm_num) (by linarith [pi_gt_three]))
  have hp : 0 < log (3*π/4) := by linarith
  have hq : 0 ≤ log (9/4*(n:ℝ)) := log_nonneg (by linarith)
  rw [rankOfDiscrBdd,Nat.cast_max,Nat.cast_one]
  apply max_le (by linarith)
  refine (Nat.floor_le (div_nonneg hq hp.le)).trans ((div_le_iff₀ hp).mpr ?_)
  rw [log_mul (by norm_num) (by positivity)]
  nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/4)]
theorem hermite_bound (hn : 0 < n) (hh : log n ≤ H) :
    (boundOfDiscBdd n:ℝ)+1 ≤ exp (3*H+10) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hH := (log_nonneg hn').trans hh
  have he : (n:ℝ) ≤ exp H := (log_le_iff_le_exp (by positivity)).mp hh
  have hs : √(n:ℝ) ≤ exp H := le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) he
  have hp : (2:ℝ)^rankOfDiscrBdd n ≤ exp (2*(H+3)) := by
    refine (pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) _).trans ?_
    rw [← exp_nat_mul, mul_one,exp_le_exp]
    exact rank_bound hn hh
  have h := mul_le_mul hs hp (by positivity) (exp_pos _).le
  rw [← exp_add] at h
  unfold boundOfDiscBdd
  push_cast
  rw [show 3*H+10=H+2*(H+3)+4 by ring,exp_add]
  nlinarith [add_one_le_exp 4,one_le_exp (by positivity : 0 ≤ H+2*(H+3))]
theorem discr_log_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ log |(NumberField.discr K:ℝ)| := by
  apply log_nonneg
  exact_mod_cast (Int.one_le_abs (discr_ne_zero K))
set_option maxHeartbeats 1400000 in
theorem generator (F : StableField) {B : ℝ≥0} (hB : minkowskiBound F.K 1 < B) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ (B:ℝ)+1 := by
  rcases (InfinitePlace.mk F.K.subtype).isReal_or_isComplex with hr|hc
  · have hl : (1:ℝ≥0∞) ≤ convexBodyLTFactor F.K :=
      by exact_mod_cast one_le_convexBodyLTFactor F.K
    obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isReal F.K hr (B := B)
      (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
    refine ⟨v,hv,?_⟩
    intro σ
    refine (he (InfinitePlace.mk σ)).le.trans ?_
    push_cast
    exact max_le (by linarith) (by simp)
  have hl : (1:ℝ≥0∞) ≤ convexBodyLT'Factor F.K :=
    by exact_mod_cast one_le_convexBodyLT'Factor F.K
  obtain ⟨v,hv,he⟩ := exists_primitive_element_lt_of_isComplex F.K hc (B := B)
    (hB.trans_le (le_mul_of_one_le_left (by simp) hl))
  refine ⟨v,hv,?_⟩
  intro σ
  exact (he (InfinitePlace.mk σ)).le.trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [B.coe_nonneg]⟩)
theorem generator_bound (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    ∃ v : 𝓞 F.K, ℚ⟮(v:F.K)⟯ = ⊤ ∧ ∀ σ, ‖emb σ v‖ ≤ exp (3*H+10) := by
  let n := (NumberField.discr F.K).natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr (discr_ne_zero _)
  have he : (n:ℝ) = |(NumberField.discr F.K:ℝ)| := by
    rw [← Int.cast_natCast, show (n:ℤ) = |NumberField.discr F.K| by exact Int.natCast_natAbs _, Int.cast_abs]
  have hh : |NumberField.discr F.K| ≤ (n:ℤ) := by rw [Int.natCast_natAbs]
  obtain ⟨v,hv,hg⟩ := generator F (minkowskiBound_lt_boundOfDiscBdd hh)
  exact ⟨v,hv,fun σ => (hg σ).trans (hermite_bound hn (he.symm ▸ h))⟩
def height (F : StableField) (H : ℝ) := F.degree*(3*H+10)
set_option maxHeartbeats 1400000 in
theorem frame (h : log |(NumberField.discr F.K:ℝ)| ≤ H) :
    Nonempty (Frame F (height F H)) := by
  obtain ⟨v,hv,hg⟩ := generator_bound h
  have hi : IsIntegral ℚ (v:F.K) := Algebra.IsIntegral.isIntegral _
  have he : Algebra.adjoin ℚ {(v:F.K)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      hv,IntermediateField.top_toSubalgebra]
  let p := PowerBasis.ofAdjoinEqTop hi he
  let e : Fin p.dim ≃ Idx F := finCongr p.finrank.symm
  have hH := (discr_log_nonneg _).trans h
  refine ⟨⟨fun i => v^(e.symm i).val, p.basis.reindex e,?_,?_⟩⟩
  · intro i
    rw [Module.Basis.reindex_apply,p.basis_eq_pow,show p.gen = (v:F.K) from
      PowerBasis.ofAdjoinEqTop_gen hi he]
    simp
  intro i
  apply mem_box.mpr
  intro σ
  rw [map_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hg σ) _).trans ?_
  rw [← exp_nat_mul,height,exp_le_exp]
  have ht : (e.symm i).val ≤ F.degree := (e.symm i).isLt.le.trans_eq p.finrank.symm
  gcongr
end
section
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}
variable (B₀ : Frame F a)
def sumDigit (f : Idx F → Fin m) : 𝓞 F.K :=
  ∑ i, ((f i).val:𝓞 F.K) * B₀.v i
theorem digit_cast (f : Idx F → Fin m) :
    (sumDigit B₀ f:F.K) = ∑ i, ((f i).val:ℚ) • B₀.basis i := by
  have he (i) : (algebraMap (𝓞 F.K) F.K) (B₀.v i) = B₀.basis i := B₀.agrees _
  change algebraMap (𝓞 F.K) F.K (∑ i, _) = _
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,map_natCast,he, Nat.cast_smul_eq_nsmul,nsmul_eq_mul]
theorem digit_inj (m : ℕ) : Function.Injective (sumDigit B₀ (m := m)) := by
  intro f g h
  have he := congrArg (fun x : 𝓞 F.K => (x:F.K)) h
  change (sumDigit B₀ f:F.K) = sumDigit B₀ g at he
  rw [digit_cast,digit_cast] at he
  have hi := Fintype.linearIndependent_iffₛ.mp B₀.basis.linearIndependent _ _ he
  ext i
  exact_mod_cast hi i
def cube (m : ℕ) := (univ : Finset (Idx F → Fin m)).image (sumDigit B₀)
theorem card_cube (m : ℕ) : (cube B₀ m).card = m^F.degree := by
  rw [cube,card_image_of_injective _ (digit_inj B₀ m),card_univ,Fintype.card_fun]
  simp [Idx]
theorem cube_mem (hx : v₀ ∈ cube B₀ m) :
    v₀ ∈ Lattice.box F.K (F.degree*m*exp a) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hx
  apply mem_box.mpr
  intro σ
  rw [sumDigit,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Idx F, (m:ℝ)*exp a := by
      refine sum_le_sum fun i _ => ?_
      rw [map_mul,map_natCast,norm_mul, Complex.norm_natCast]
      exact mul_le_mul (Nat.cast_le.mpr (f i).isLt.le) (mem_box.mp (B₀.size i) σ)
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; simp [Idx,mul_assoc]
def allowance (F : StableField) (a : ℝ) := F.degree*(F.degree+2+a)
set_option maxHeartbeats 1400000 in
theorem cube_diff {x y : 𝓞 F.K} (hx : x ∈ cube B₀ m) (hy : y ∈ cube B₀ m)
    (hm : (m:ℝ) ≤ exp (X/F.degree)+1) (hX : 0 ≤ X) :
    (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp (X + allowance F a) := by
  have he : 1 ≤ exp (X/F.degree) := one_le_exp (by positivity)
  have hf : (F.degree:ℝ) ≤ exp (F.degree:ℝ) := by linarith [add_one_le_exp (F.degree:ℝ)]
  have hn : 2*F.degree*m ≤ exp (F.degree:ℝ) * exp 2 * exp (X/F.degree) := by
    calc
      _ ≤ 2*exp (F.degree:ℝ) * (2*exp (X/F.degree)) := by gcongr; linarith
      _ = exp (F.degree:ℝ)*(2*2)*exp (X/F.degree) := by ring
      _ ≤ _ := by gcongr; rw [show (2:ℝ) = 1+1 by norm_num,exp_add]; nlinarith [add_one_le_exp 1]
  have ht : x-y ∈ Lattice.box F.K (exp (X/F.degree+(F.degree+2+a))) := by
    apply mem_box.mpr
    intro σ
    rw [map_sub]
    have hb := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add (mem_box.mp (cube_mem B₀ hx) σ) (mem_box.mp (cube_mem B₀ hy) σ))
    simp only [exp_add]
    exact hb.trans (by linarith only [mul_le_mul_of_nonneg_right hn (exp_pos a).le])
  have hp : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  have h := principal_bound ht
  rw [← exp_nat_mul, ← StableField.degree,mul_add,mul_div_cancel₀ _ hp] at h
  exact h
end
section
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}
variable {S₀ : Finset (𝓞 F.K)}
def hits (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :=
  S₀.offDiag.filter fun t => t.1 - t.2 ∈ p.asIdeal
theorem lower_nat (S₀ : Finset (𝓞 F.K)) (p : Place F.K) :
    S₀.card^2 ≤ Ideal.absNorm p.asIdeal * ((hits S₀ p).card + S₀.card) := by
  let := Fintype.ofFinite (𝓞 F.K ⧸ p.asIdeal)
  let f := Ideal.Quotient.mk p.asIdeal
  have h := comparisons_cs (S := S₀) (f := f) (B := univ) (fun x _ => mem_univ _)
  rw [card_univ, ← Nat.card_eq_fintype_card] at h
  rw [Ideal.absNorm_apply]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  have he : comparisons S₀ f ⊆ hits S₀ p ∪ S₀.diag := by
    intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    by_cases h : t.1 = t.2
    · exact mem_union_right _ (mem_diag.mpr ⟨h₁,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨h₁,h₂,h⟩,Ideal.Quotient.eq.mp he⟩)
  simpa only [diag_card] using (card_le_card he).trans (card_union_le _ _)
set_option maxHeartbeats 1400000 in
theorem total_log (S₀ : Finset (𝓞 F.K)) (I₀ : Finset (Place F.K))
    (hs : ∀ x ∈ S₀, ∀ y ∈ S₀, (Ideal.absNorm (principal (x-y)):ℝ) ≤ exp X)
    (hp : 0 ≤ X) :
    ∑ p ∈ I₀, log (primeSize p)*(hits S₀ p).card ≤ X*S₀.card^2 := by
  simp only [hits, ← nsmul_eq_mul', ← sum_const, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ S₀.offDiag, X := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter,← log_prod (fun p _ => (primeSize_pos p).ne')]
      apply (log_le_iff_le_exp (prod_pos fun p _ => primeSize_pos p)).mpr
      obtain ⟨h₁,h₂,hne⟩ := mem_offDiag.mp ht
      refine le_trans ?_ (hs _ h₁ _ h₂)
      simp only [primeSize, ← Nat.cast_prod]
      apply Nat.cast_le.mpr
      apply Nat.le_of_dvd (norm_pos (sub_ne_zero.mpr hne))
      exact PrimeCount.support_product fun p h =>
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (mem_filter.mp h).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul,mul_comm X]
      gcongr
      rw [offDiag_card]
      rw [sq]
      exact_mod_cast (Nat.sub_le (S₀.card*S₀.card) S₀.card)
theorem collision_bound (h : primeSize p₀ * (1+T) ≤ S₀.card) (hT : 0 ≤ T) :
    (log (primeSize p₀) / primeSize p₀) * (S₀.card^2*T) ≤
      log (primeSize p₀) * (hits S₀ p₀).card * (1+T) := by
  have hs : (S₀.card:ℝ)^2 ≤ primeSize p₀ * ((hits S₀ p₀).card + S₀.card) := by
    unfold primeSize
    exact_mod_cast lower_nat S₀ p₀
  rw [div_mul_eq_mul_div,div_le_iff₀ (primeSize_pos _)]
  have hl := Real.log_pos (one_lt_primeSize p₀)
  have hd : (S₀.card:ℝ)^2*T ≤ (hits S₀ p₀).card*(1+T)*primeSize p₀ := by
    linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 1+T by positivity),
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) S₀.card)]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hd hl.le
def logs (I₀ : Finset (Place F.K)) := ∑ p ∈ I₀, log (primeSize p)/primeSize p
set_option maxHeartbeats 1400000 in
theorem weighted (B₀ : Frame F a) (hY : 1 ≤ Y) (ha : 0 ≤ a)
    (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ * √Y ≤ (Y+√Y+allowance F a)*(1+√Y) := by
  let X := Y + √Y
  have hX : 0 ≤ X := by unfold X; positivity
  let m := ⌈exp (X/F.degree)⌉₊
  let S₀ := cube B₀ m
  have hn : exp X ≤ S₀.card := by
    dsimp [S₀]
    rw [card_cube,Nat.cast_pow]
    have hd : (F.degree:ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
    have hb := pow_le_pow_left₀ (exp_pos (X/F.degree)).le
      (Nat.le_ceil (exp (X/F.degree))) F.degree
    rwa [← exp_nat_mul, mul_div_cancel₀ _ hd] at hb
  have hl : 0 < (S₀.card:ℝ) := (exp_pos _).trans_le hn
  have hm : (m:ℝ) ≤ exp (X/F.degree)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have he := total_log S₀ I₀ (fun x hx y hy => cube_diff B₀ hx hy hm hX)
    (by unfold allowance; positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  rw [mul_right_comm (logs _),mul_assoc (logs _),mul_right_comm _ (1+√Y)]
  unfold logs
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+√Y))
  rw [sum_mul]
  refine sum_le_sum fun p hp => collision_bound (le_trans ?_ hn) (sqrt_nonneg _)
  rw [show X = Y+√Y from rfl,exp_add]
  exact mul_le_mul ((log_le_iff_le_exp (primeSize_pos _)).mp (h _ hp))
    (by linarith [add_one_le_exp (√Y)]) (by positivity) (exp_pos _).le
end
section
open NumberField.mixedEmbedding NumberField.hermiteTheorem
open scoped NNReal ENNReal IntermediateField
variable {I₀ : Finset (Place F.K)} {p₀ : Place F.K} {v₀ : 𝓞 F.K}
theorem logs_bound (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, log (primeSize p) ≤ Y) :
    logs I₀ ≤ Y + 2*√Y + 3*Z := by
  have hy := hZ.trans hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Y by simpa)
  have he := weighted B₀ hy ha h
  apply le_of_mul_le_mul_right _ (show 0 < √Y by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hz (show 0 ≤ 1+√Y by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ Z by positivity),
    mul_le_mul_of_nonneg_right hZ (Real.sqrt_nonneg Y),Real.sq_sqrt (show 0 ≤ Y by positivity)]
theorem transfer_sqrt (hb : 0 < b) (hy : b ≤ Y) :
    √b*(1/b - 1/Y) ≤ 2*(1/√b - 1/√Y) := by
  have hY := hb.trans_le hy
  have h₁ := Real.sqrt_pos_of_pos hb
  have h₂ := Real.sqrt_pos_of_pos hY
  have hg : ∀ x y : ℝ, 0 < x → 0 < y →
      x*(1/x^2 - 1/y^2) ≤ 2*(1/x - 1/y) := by
    intro x y hx hy
    field_simp
    nlinarith [sq_nonneg (x-y)]
  simpa only [Real.sq_sqrt hb.le,Real.sq_sqrt hY.le] using hg _ _ h₁ h₂
def gain (Z Y : ℝ) :=
  log (Y/Z) + 4*(1/√Z - 1/√Y) + 3*Z*(1/Z - 1/Y)
theorem transfer (hZ : 0 < Z) (hb : Z ≤ b) (hy : b ≤ Y)
    (hK : K ≤ b + 2*√b + 3*Z) : K/b + gain Z b ≤ K/Y + gain Z Y := by
  have hp := hZ.trans_le hb
  have hY := hp.trans_le hy
  have he : b*(1/b - 1/Y) ≤ log Y - log b := by
    have ht := log_le_sub_one_of_pos (div_pos hp hY)
    rw [log_div hp.ne' hY.ne'] at ht
    rw [mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
    linarith only [ht]
  have hg := mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr (one_div_le_one_div_of_le hp hy))
  unfold gain
  rw [log_div hp.ne' hZ.ne', log_div hY.ne' hZ.ne', div_eq_mul_one_div K,
    div_eq_mul_one_div K Y]
  linarith only [hg, transfer_sqrt hp hy, he]
set_option maxHeartbeats 1400000 in
theorem partial_sum (B₀ : Frame F a) (ha : 0 ≤ a) (hZ : 1 ≤ Z) (hz : allowance F a ≤ Z)
    (hY : Z ≤ Y) (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ logs I₀/Y + gain Z Y := by
  have h₀ : 0 < Z := by positivity
  induction I₀ using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    by_cases he : S.Nonempty
    · obtain ⟨p,hp,hm⟩ := exists_max_image S (fun p => log (primeSize p)) he
      obtain ⟨hl,hu⟩ := h p hp
      have hi := ih _ (erase_ssubset hp) hl (fun q hq => by
        have hq' := (mem_erase.mp hq).2
        exact ⟨(h _ hq').1,hm _ hq'⟩)
      refine le_trans ?_ (transfer h₀ hl hu (logs_bound B₀ ha hZ hz hl hm))
      have hd : logs S = logs (S.erase p) + log (primeSize p)/primeSize p :=
        (sum_erase_add S (fun q => log (primeSize q)/primeSize q) hp).symm
      rw [← sum_erase_add S _ hp,hd,add_div,div_right_comm _ (primeSize p),
        div_self (h₀.trans_le hl).ne']
      linarith
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, logs, sum_empty, zero_div,zero_add,
      ← show gain Z Z = 0 by simp [gain,h₀.ne']]
    simpa only [zero_div,zero_add] using
      transfer h₀ (le_refl Z) hY (K := 0) (by positivity)
def threshold (F : StableField) (H : ℝ) := allowance F (height F H)
set_option maxHeartbeats 1400000 in
theorem mertens (hd : log |(NumberField.discr F.K:ℝ)| ≤ H)
    (hZ : 1 ≤ Z) (hz : threshold F H ≤ Z) (hY : Z ≤ Y)
    (h : ∀ p ∈ I₀, Z ≤ log (primeSize p) ∧ log (primeSize p) ≤ Y) :
    ∑ p ∈ I₀, 1 / primeSize p ≤ log (Y/Z) + 13 := by
  obtain ⟨B₀⟩ := frame hd
  have hH := (discr_log_nonneg _).trans hd
  have ha : 0 ≤ height F H := by unfold height; positivity
  refine (partial_sum B₀ ha hZ hz hY h).trans ?_
  have h₁ : 0 < Z := by positivity
  have h₂ := h₁.trans_le hY
  have hs := Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Z by simpa)
  have he : logs I₀/Y ≤ 6 := by
    rw [div_le_iff₀ h₂]
    have ht := logs_bound B₀ ha hZ hz hY (fun p hp => (h _ hp).2)
    have hg := hs.trans (Real.sqrt_le_sqrt hY)
    nlinarith only [ht,hY,hg,Real.sq_sqrt h₂.le]
  have hf : 1 / √Z ≤ 1 := (div_le_iff₀ (by positivity : 0 < √Z)).mpr (by simpa)
  unfold gain
  rw [mul_sub (3*Z),mul_assoc (3:ℝ),mul_one_div_cancel h₁.ne']
  linarith only [he,hf,show 0 ≤ 3*Z*(1/Y) by positivity,show 0 ≤ 1/√Y by positivity]
end
end PrimeMass
namespace Descent
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
variable (F)
-- InvariantIdeal
def bar : F.K ≃ₐ[ℚ] F.K :=
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective).toRatAlgEquiv
def Nonreal := bar F ≠ 1
end
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
theorem norm_nonzero {I : Ideal (𝓞 L₀)} (h : I ≠ 0) : Ideal.absNorm I ≠ 0 :=
  mt Ideal.absNorm_eq_zero_iff.mp h
end
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
open NumberField.mixedEmbedding
open scoped NNReal ENNReal
variable {I J' : Ideal (𝓞 L₀)} {v₁ w₁ : 𝓞 L₀}
-- ScaleWeight
def logN (I : Ideal (𝓞 L₀)) := log (Ideal.absNorm I)
def delta (K : Type) [Field K] [NumberField K] := log |(NumberField.discr K:ℝ)|
def deg (K : Type) [Field K] [NumberField K] : ℝ := Module.finrank ℚ K
theorem exp_logN (hi : I ≠ 0) : exp (logN I) = Ideal.absNorm I :=
  exp_log (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
theorem logN_nonneg (hi : I ≠ 0) : 0 ≤ logN I :=
  log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hi))
theorem logN_mul (hi : I ≠ 0) (hj : J' ≠ 0) : logN (I*J') = logN I + logN J' := by
  apply exp_injective
  rw [exp_logN (mul_ne_zero hi hj),exp_add,exp_logN hi,exp_logN hj,map_mul,Nat.cast_mul]
theorem exp_delta (K : Type) [Field K] [NumberField K] : exp (delta K) = |(NumberField.discr K:ℝ)| :=
  exp_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero _)))
theorem deg_pos (K : Type) [Field K] [NumberField K] : 0 < deg K := by
  unfold deg
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
def frac (hi : I ≠ 0) : (FractionalIdeal (𝓞 L₀)⁰ L₀)ˣ :=
  Units.mk0 I (FractionalIdeal.coeIdeal_ne_zero.mpr hi)
set_option maxHeartbeats 1400000 in
theorem minkowski_log (hi : I ≠ 0) :
    (minkowskiBound L₀ (frac hi)).toReal < exp (logN I + delta L₀ / 2 + 2*deg L₀) := by
  have hv := covolume_idealLattice L₀ (frac hi)
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice _ _),
    MeasureTheory.measureReal_def] at hv
  have hf : FractionalIdeal.absNorm (frac hi).val = (Ideal.absNorm I:ℚ) :=
    FractionalIdeal.coeIdeal_absNorm _
  rw [hf,Rat.cast_natCast] at hv
  rw [minkowskiBound, ENNReal.toReal_mul, ENNReal.toReal_pow, mixedEmbedding.finrank,
    ENNReal.toReal_ofNat,hv,exp_add,exp_add,exp_logN hi,exp_half,exp_delta]
  have h1 := Nat.pos_of_ne_zero (norm_nonzero hi)
  have h2 := abs_pos.mpr (Int.cast_ne_zero (α := ℝ) |>.mpr (discr_ne_zero L₀))
  refine mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ?_ ?_ (by positivity) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hp := deg_pos L₀
  have he : (2:ℝ)^Module.finrank ℚ L₀ ≤ exp (deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1] :
      (2:ℝ) ≤ exp 1) _).trans_eq ?_
    rw [← exp_nat_mul,mul_one]; rfl
  exact he.trans_lt (exp_lt_exp.mpr (by linarith))
set_option maxHeartbeats 1400000 in
theorem small_point (hi : I ≠ 0) (f : InfinitePlace L₀ → ℝ)
    (hs : logN I + delta L₀/2 + 2*deg L₀ ≤ ∑ w, (w.mult:ℝ) * f w) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ w : InfinitePlace L₀, w (y:L₀) ≤ exp (f w) := by
  let g (w : InfinitePlace L₀) : ℝ≥0 := ⟨exp (f w),(exp_pos _).le⟩
  have hv : minkowskiBound L₀ (frac hi) < MeasureTheory.volume (convexBodyLT L₀ g) := by
    rw [convexBodyLT_volume]
    have he : (1:ℝ≥0∞) ≤ convexBodyLTFactor L₀ := by
      exact_mod_cast one_le_convexBodyLTFactor L₀
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by simp) he)
    rw [← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top _ _).ne ENNReal.coe_ne_top,
      ENNReal.coe_toReal,NNReal.coe_prod]
    refine (minkowski_log hi).trans_le ((exp_le_exp.mpr hs).trans_eq ?_)
    rw [exp_sum]
    exact prod_congr rfl fun w _ => by rw [exp_nat_mul,NNReal.coe_pow]; rfl
  obtain ⟨u,hu,h₀,h⟩ := exists_ne_zero_mem_ideal_lt L₀ (frac hi) hv
  obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L₀)⁰ (I := I)).mp hu
  exact ⟨y,hy,fun e => h₀ (by rw [e,map_zero]),fun w => (h w).le⟩
theorem ell_pos (σ : L₀ →+* ℂ) (hv : v₁ ≠ 0) : 0 < ‖emb σ v₁‖ :=
  norm_pos_iff.mpr (fun e => hv ((σ.injective.comp (IsFractionRing.injective (𝓞 L₀) L₀))
    (e.trans (map_zero (emb σ)).symm)))
end
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
-- SpinningRepresentative
theorem flip_ne (hz : v₀ ≠ 0) : F.flip v₀ ≠ 0 := F.flip.map_ne_zero_iff.mpr hz
def Spins (z : 𝓞 F.K) (u : ℂ) : Prop := F.evalC z = u * F.evalC (F.flip z)
namespace Packing
section
variable {M₀ : Type} [AddCommGroup M₀] [Module.Free ℤ M₀] [Module.Finite ℤ M₀]
    {S₀ : Finset M₀} {A₀ : Submodule ℤ M₀} {b₀ : Module.Basis ι ℤ M₀}
    {x₀ y₀ : M₀} {v₀ : ι → M₀}
-- ScaledDifference
def generated (S₀ : Finset M₀) := Submodule.span ℤ (S₀ : Set M₀)
def toGenerated (S₀ : Finset M₀) (x : S₀) : generated S₀ :=
  ⟨x.val,Submodule.subset_span x.property⟩
theorem spans (S₀ : Finset M₀) :
    Submodule.span ℤ (Set.range (toGenerated S₀)) = ⊤ := by
  apply Submodule.map_injective_of_injective (generated S₀).subtype_injective
  rw [Submodule.map_subtype_top, Submodule.map_span,← Set.range_comp]
  change Submodule.span ℤ (Set.range (Subtype.val : S₀ → M₀)) = _
  rw [Subtype.range_val]
  rfl
set_option maxHeartbeats 1400000 in
theorem exists_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → S₀, b₀.det (fun i => (v i).val) ≠ 0 := by
  by_contra! h
  let N := generated S₀
  have he : Module.finrank ℤ N = Fintype.card ι := hg.trans (Module.finrank_eq_card_basis b₀)
  let bN := (Module.finBasis ℤ N).reindex (Fintype.equivFinOfCardEq he.symm).symm
  let c := b₀.det.toMultilinearMap.compLinearMap (M₁ := fun _ => N) (fun _ => N.subtype)
  have hz : c = 0 := MultilinearMap.ext_of_span_eq_top
    (γ := fun _ : ι => S₀) (g := fun {_} => toGenerated S₀) (fun _ => spans S₀) h
  have hf := congrArg (fun f : MultilinearMap ℤ (fun _ : ι => N) ℤ => f bN) hz
  change b₀.det (Subtype.val ∘ bN) = 0 at hf
  let := N.finiteQuotientOfFreeOfRankEq hg
  have hn : 0 < Nat.card (M₀ ⧸ N) := Nat.card_pos
  rw [← Submodule.natAbs_det_basis_change b₀ N bN,hf] at hn
  exact (lt_irrefl _ hn)
theorem max_tuple (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧ b₀.det v ≠ 0 ∧
      ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v i x)| ≤ |b₀.det v| := by
  obtain ⟨v,hv⟩ := exists_tuple b₀ hg
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (ι → S₀))
    (fun v => |b₀.det (fun i => (v i).val)|) ⟨v,mem_univ _⟩
  refine ⟨fun i => (w i).val,fun i => (w i).property,abs_pos.mp ?_,fun i x hx => ?_⟩
  · exact (abs_pos.mpr hv).trans_le (hw v (mem_univ _))
  have he : Function.update (fun i => (w i).val) i x =
      fun j => (Function.update w i ⟨x,hx⟩ j).val := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [he]
  exact hw _ (mem_univ _)
theorem coord (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) (a : ι → ℤ) (i : ι) :
    b₀.det (Function.update v i (∑ j, a j • v j)) = a i * b₀.det v := by
  rw [AlternatingMap.map_update_sum,Finset.sum_eq_single i _ (by simp),
    AlternatingMap.map_update_smul,Function.update_eq_self,smul_eq_mul]
  intro j _ h
  rw [AlternatingMap.map_update_smul,
    b₀.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [h]) h,smul_zero]
theorem independent (hb : b₀.det v₀ ≠ 0) : LinearIndependent ℤ v₀ := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro a ha i
  have he := coord b₀ v₀ a i
  rw [ha,AlternatingMap.map_update_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hb
def triple (v : ι → M₀) (i : ι) := (3:ℤ) • v i
theorem triple_det (b₀ : Module.Basis ι ℤ M₀) (v : ι → M₀) :
    b₀.det (triple v) = 3^Fintype.card ι * b₀.det v := by
  unfold triple
  rw [AlternatingMap.map_smul_univ _ (fun _ => (3:ℤ)),
    prod_const,card_univ,smul_eq_mul]
theorem separated (hb : b₀.det v₀ ≠ 0)
    (h : ∀ i, ∀ x ∈ S₀, |b₀.det (Function.update v₀ i x)| ≤ |b₀.det v₀|)
    (hx : x₀ ∈ S₀) (hy : y₀ ∈ S₀)
    (hd : x₀-y₀ ∈ Submodule.span ℤ (Set.range (triple v₀))) :
    x₀ = y₀ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hd
  simp only [triple,smul_smul] at hc
  have hz (i : ι) : c i = 0 := by
    have he := coord b₀ v₀ (fun j => c j*3) i
    rw [hc,AlternatingMap.map_update_sub] at he
    have hu := (abs_sub _ _).trans (add_le_add (h i x₀ hx) (h i y₀ hy))
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3)] at hu
    by_contra hn
    nlinarith [Int.one_le_abs hn,Int.one_le_abs hb]
  apply sub_eq_zero.mp
  simpa [hz] using hc.symm
set_option maxHeartbeats 1400000 in
theorem count_rel {N : Submodule ℤ M₀} (hl : N ≤ A₀) (hn : N.toAddSubgroup.index ≠ 0)
    (ha : ∀ x ∈ S₀, x ∈ A₀) (he : ∀ x ∈ S₀, ∀ y ∈ S₀, x-y ∈ N → x = y) :
    S₀.card * A₀.toAddSubgroup.index ≤ N.toAddSubgroup.index := by
  let K := A₀.toAddSubgroup
  let H := N.toAddSubgroup
  have eq := AddSubgroup.relIndex_mul_index (show H ≤ K from hl)
  have ht : H.relIndex K ≠ 0 := left_ne_zero_of_mul (eq.symm ▸ hn : H.relIndex K * K.index ≠ 0)
  let := Nat.finite_of_card_ne_zero (α := K ⧸ H.addSubgroupOf K) ht
  let f (x : S₀) : K := ⟨x.val,ha _ x.property⟩
  have hi : Function.Injective (fun x : S₀ => (↑(f x) : K ⧸ H.addSubgroupOf K)) := by
    intro x y hh
    exact Subtype.ext (he _ x.property _ y.property (QuotientAddGroup.eq_iff_sub_mem.mp hh))
  have hu : S₀.card ≤ H.relIndex K := by
    have H₁ := Nat.card_le_card_of_injective _ hi
    rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at H₁
    exact H₁
  exact (Nat.mul_le_mul_right _ hu).trans_eq eq
theorem index_value (h : b₀.det v₀ ≠ 0) :
    (Submodule.span ℤ (Set.range v₀)).toAddSubgroup.index = (b₀.det v₀).natAbs := by
  have he := Submodule.natAbs_det_basis_change b₀ _ (Module.Basis.span (independent h))
  have hh : Subtype.val ∘ (Module.Basis.span (independent h)) = v₀ := by
    funext i
    rw [Function.comp_apply,Module.Basis.span_apply]
  rw [hh] at he
  exact he.symm
theorem pack_full (b₀ : Module.Basis ι ℤ M₀)
    (hg : Module.finrank ℤ (generated S₀) = Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀) :
    ∃ v : ι → M₀, (∀ i, v i ∈ S₀) ∧
      S₀.card * A₀.toAddSubgroup.index ≤ 3^Fintype.card ι * (b₀.det v).natAbs := by
  obtain ⟨v,hv,hb,h⟩ := max_tuple b₀ hg
  have : b₀.det (triple v) ≠ 0 := by rw [triple_det]; exact mul_ne_zero (by positivity) hb
  have hn : Submodule.span ℤ (Set.range (triple v)) ≤ A₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A₀.smul_mem _ (ha _ (hv i))
  have hi := index_value this
  have he := count_rel hn (by rw [hi]; exact Int.natAbs_ne_zero.mpr this) ha
    (fun _ hx _ hy => separated hb h hx hy)
  rw [hi,triple_det,Int.natAbs_mul,Int.natAbs_pow] at he
  exact ⟨v,hv,he⟩
set_option maxHeartbeats 1400000 in
theorem pack_thin (hm : 1 ≤ m) (hg : Module.finrank ℤ (generated S₀) < Module.finrank ℤ M₀)
    (ha : ∀ x ∈ S₀, x ∈ A₀)
    (he : ∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z ∈ A₀, x-y = m • z → x = y) :
    S₀.card ≤ m^(Module.finrank ℤ M₀-1) := by
  let H := generated S₀
  have hl : H ≤ A₀ := Submodule.span_le.mpr (fun x hx => ha _ hx)
  let K : AddSubgroup H := (nsmulAddMonoidHom m).range
  have hk : K.index = m ^ Module.finrank ℤ H := AddSubgroup.index_range_nsmul _ _
  have hn : K.index ≠ 0 := hk.symm ▸ pow_ne_zero _ (Nat.ne_of_gt hm)
  let := Nat.finite_of_card_ne_zero (α := H ⧸ K) hn
  have hi : Function.Injective (fun x : S₀ => (↑(toGenerated S₀ x) : H ⧸ K)) := by
    intro x y h
    obtain ⟨z,hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    apply Subtype.ext
    apply he _ x.property _ y.property z.val (hl z.property)
    exact congrArg Subtype.val hz.symm
  have he' := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_eq_fintype_card (α := S₀),Fintype.card_coe] at he'
  exact (show S₀.card ≤ K.index from he').trans (hk.le.trans
    (Nat.pow_le_pow_right hm (Nat.le_sub_one_of_lt hg)))
end
abbrev Id (K : Type) [Field K] := K →+* ℂ
def fullBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Id K) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis (RingOfIntegers.basis K),
      RingOfIntegers.rank,Embeddings.card]))
def cols (v : Id L₀ → 𝓞 L₀) : Matrix (Id L₀) (Id L₀) ℂ :=
  Matrix.of fun i σ => emb σ (v i)
theorem discr_cast (v : ι → 𝓞 L₀) :
    (Algebra.discr ℤ v:ℚ) = Algebra.discr ℚ (fun i => (v i:L₀)) := by
  have he : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ v) =
      Algebra.traceMatrix ℚ (fun i => (v i:L₀)) := by
    ext i j
    change (Algebra.trace ℤ (𝓞 L₀) (v i * v j):ℚ) = _
    rw [trace_cast,Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rfl
  rw [Algebra.discr,Algebra.discr,← he,← RingHom.map_det]
  rfl
theorem det_eq (v : Id L₀ → 𝓞 L₀) :
    ‖(cols v).det‖ = ((fullBasis L₀).det v).natAbs * exp (delta L₀/2) := by
  have ht := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ
    (fun i => (v i:L₀)) (RingHom.equivRatAlgHom L₀ ℂ)
  have hc := Algebra.discr_of_matrix_vecMul (fullBasis L₀) ((fullBasis L₀).toMatrix v)
  rw [Module.Basis.toMatrix_map_vecMul,NumberField.discr_eq_discr,← Module.Basis.det_apply] at hc
  rw [← discr_cast,hc] at ht
  have hh : (cols v).det^2 = (((fullBasis L₀).det v:ℂ)^2 * (NumberField.discr L₀:ℂ)) := by
    simp only [map_intCast,map_mul,map_pow,Int.cast_mul,Int.cast_pow] at ht
    exact ht.symm
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← norm_pow,hh,
    norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_intCast,
    mul_pow,exp_half,Real.sq_sqrt (exp_pos _).le,exp_delta]
  simp
section
variable {S₀ : Finset (𝓞 L₀)} {I : Ideal (𝓞 L₀)} {f : Id L₀ → ℝ}
set_option maxHeartbeats 1400000 in
theorem det_bound {v : Id L₀ → 𝓞 L₀} (h : ∀ i σ, ‖emb σ (v i)‖ ≤ exp (f σ)) :
    ‖(cols v).det‖ ≤ exp (deg L₀^2 + ∑ σ, f σ) := by
  rw [Matrix.det_apply',exp_add,exp_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Id L₀), ∏ σ, exp (f σ) := by
      refine sum_le_sum fun σ _ => ?_
      have hs : ‖((Equiv.Perm.sign σ:ℤ):ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
      rw [norm_mul,hs,one_mul,norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => h _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Embeddings.card]
      gcongr
      refine (Nat.cast_le.mpr (Nat.factorial_le_pow _)).trans ?_
      rw [Nat.cast_pow]
      have hp : deg L₀ ≤ exp (deg L₀) := by linarith [add_one_le_exp (deg L₀)]
      exact (pow_le_pow_left₀ (deg_pos L₀).le hp _).trans_eq (by rw [← exp_nat_mul,sq]; rfl)
def Contained (I : Ideal (𝓞 L₀)) (S₀ : Finset (𝓞 L₀)) (f : Id L₀ → ℝ) :=
  ∀ x ∈ S₀, x ∈ I ∧ ∀ σ, ‖emb σ x‖ ≤ exp (f σ)
set_option maxHeartbeats 1400000 in
theorem box_full (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (h : Module.finrank ℤ (generated S₀) = Module.finrank ℤ (𝓞 L₀)) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  obtain ⟨v,hv,hc⟩ := pack_full (fullBasis L₀) h (A₀ := I.restrictScalars ℤ)
    (fun x hx => (hs _ hx).1)
  rw [Embeddings.card] at hc
  have hp : (S₀.card:ℝ) * Ideal.absNorm I ≤
      3^Module.finrank ℚ L₀ * ((fullBasis L₀).det v).natAbs := by
    rw [Ideal.absNorm_apply]
    exact_mod_cast hc
  have hb := det_bound (v := v) (fun i σ => (hs _ (hv i)).2 σ)
  have h3 : (3:ℝ)^Module.finrank ℚ L₀ ≤ exp (2*deg L₀) := by
    refine (pow_le_pow_left₀ (by norm_num) (show (3:ℝ) ≤ exp 2 by
      linarith [add_one_le_exp 2]) _).trans_eq ?_
    rw [← exp_nat_mul,mul_comm]; rfl
  apply le_of_mul_le_mul_right _ (exp_pos (logN I))
  apply le_of_mul_le_mul_right _ (exp_pos (delta L₀/2))
  calc
    _ ≤ 3^Module.finrank ℚ L₀ * ‖(cols v).det‖ := by
      rw [det_eq,← mul_assoc,exp_logN hi]
      exact mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ ≤ exp (2*deg L₀) * exp (deg L₀^2 + ∑ σ, f σ) :=
      mul_le_mul h3 hb (norm_nonneg _) (exp_pos _).le
    _ ≤ _ := by simp only [← exp_add,exp_le_exp]; linarith
theorem norm_ideal {v : 𝓞 L₀} (hv : v ≠ 0) (hi : v ∈ I) :
    (Ideal.absNorm I:ℝ) ≤ ∏ σ : Id L₀, ‖emb σ v‖ := by
  rw [← integral_norm]
  apply Nat.cast_le.mpr
  exact Nat.le_of_dvd (Rotation.norm_pos hv) (map_dvd _ (Ideal.dvd_span_singleton.mpr hi))
set_option maxHeartbeats 1400000 in
theorem scaled_diff (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hm : 3*exp (X/deg L₀) ≤ m) (x : 𝓞 L₀) (h₁ : x ∈ S₀) (y : 𝓞 L₀) (h₂ : y ∈ S₀)
    (z : 𝓞 L₀) (hz : z ∈ I) (he : x-y = m • z) : x = y := by
  by_contra hne
  have hz' : z ≠ 0 := by rintro rfl; exact hne (sub_eq_zero.mp (by simpa using he))
  have hu (σ : Id L₀) : exp (X/deg L₀) * ‖emb σ z‖ < exp (f σ) := by
    have ht := (norm_sub_le (emb σ x) (emb σ y)).trans
      (add_le_add ((hs _ h₁).2 σ) ((hs _ h₂).2 σ))
    rw [← map_sub,he,nsmul_eq_mul,map_mul,map_natCast,norm_mul,Complex.norm_natCast] at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hm (norm_nonneg (emb σ z)),exp_pos (f σ)]
  have ht := prod_lt_prod_of_nonempty (s := univ)
    (fun σ _ => mul_pos (exp_pos (X/deg L₀)) (ell_pos σ hz')) (fun σ _ => hu σ) univ_nonempty
  rw [prod_mul_distrib, prod_const,card_univ,Embeddings.card,← exp_nat_mul,← exp_sum,
    show (Module.finrank ℚ L₀:ℝ) = deg L₀ from rfl,mul_div_cancel₀ _ (deg_pos L₀).ne'] at ht
  have hh := ht.trans_le (exp_le_exp.mpr hx)
  rw [exp_add,exp_logN hi,mul_comm _ (exp X)] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (norm_ideal hz' hz) (exp_pos _).le)
set_option maxHeartbeats 1400000 in
theorem box_bound (hi : I ≠ 0) (hs : Contained I S₀ f) (hx : ∑ σ, f σ ≤ logN I + X)
    (hl : deg L₀*delta L₀/2 ≤ X) :
    (S₀.card:ℝ) ≤ exp (X + deg L₀^2 + 2*deg L₀ - delta L₀/2) := by
  rcases (generated S₀).finrank_le.eq_or_lt with hh|hh
  · exact box_full hi hs hx hh
  have hd := deg_pos L₀
  have hd' : 1 ≤ Module.finrank ℚ L₀ := Module.finrank_pos
  have hx' : delta L₀/2 ≤ X/deg L₀ := (le_div_iff₀ hd).mpr (by linarith)
  have he := one_le_exp (le_trans (div_nonneg (PrimeMass.discr_log_nonneg L₀) (by norm_num)) hx')
  let m := ⌈3*exp (X/deg L₀)⌉₊
  have hm : 3*exp (X/deg L₀) ≤ m := Nat.le_ceil _
  have hm' : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hk : (m:ℝ) ≤ exp (2+X/deg L₀) := by
    have hu : (4:ℝ) ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]; nlinarith [add_one_le_exp 1]
    rw [exp_add]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*exp (X/deg L₀))).le.trans
      (by linarith only [he,mul_le_mul_of_nonneg_right hu (exp_pos (X/deg L₀)).le])
  have hb := pack_thin hm' hh (A₀ := I.restrictScalars ℤ) (fun x hx => (hs _ hx).1)
    (scaled_diff hi hs hx hm)
  rw [RingOfIntegers.rank] at hb
  refine (Nat.cast_le.mpr hb).trans ?_
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hk _).trans ?_
  rw [← exp_nat_mul,Nat.cast_sub hd',Nat.cast_one,exp_le_exp]
  change (deg L₀-1)*(2+X/deg L₀) ≤ _
  linarith only [mul_div_cancel₀ X hd.ne',hx',sq_nonneg (deg L₀)]
end
end Packing
end
end Descent
end
end Erdos89.Rotation
end
section
open Finset NumberField
open scoped Classical
namespace Erdos89.Lattice
section
variable {K : Type} [Field K] [NumberField K]
open scoped nonZeroDivisors
-- Exponents
theorem sizeI_of_dvd {J : NZ K} {I : Ideal (𝓞 K)} (hd : I ∣ J.val) :
    (Ideal.absNorm I : ℝ) ≤ sizeI J :=
  Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
    (map_dvd Ideal.absNorm hd))
theorem ord_log_le (J : NZ K) (p : Place K) :
    (ord p J.val:ℝ) * Real.log (primeSize p) ≤ Real.log (sizeI J) := by
  have hh := sizeI_of_dvd (J := J) (pow_multiplicity_dvd p.asIdeal J.val)
  rw [map_pow,Nat.cast_pow] at hh
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (primeSize_pos _) _) hh
def large (J : NZ K) (Y : ℝ) := (places K (sizeI J)).filter
  (fun p => Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val)
theorem mem_large {p : Place K} {J : NZ K} {Y : ℝ} :
    p ∈ large J Y ↔ Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val := by
  rw [large,mem_filter,mem_places]
  exact ⟨And.right,fun h => ⟨sizeI_of_dvd h.2,h⟩⟩
theorem card_large {J : NZ K} {Y : ℝ} {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) : (large J Y).card ≤ m := by
  have hf : (large J Y).filter (fun p => p.asIdeal ∣ J.val) = large J Y :=
    filter_true_of_mem (fun p hp => (mem_large.mp hp).2)
  have hh := sum_log_primes_dvd J (large J Y)
  rw [hf] at hh
  have ha := sum_le_sum (s := large J Y) (fun p hp => (mem_large.mp hp).1.le)
  rw [sum_const,nsmul_eq_mul] at ha
  exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))
end
end Erdos89.Lattice
end
section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate
namespace Erdos89.Rotation
section
open Motion Progress Erdos89.Additive
variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}
variable {u v w γ : ℂ} {a b d e h δ ρ Z T D₀ : ℝ} {i j l : ℕ} {G : StableField}
open NumberField Erdos89.Lattice
open scoped nonZeroDivisors
variable {L₀ : Type} [Field L₀] [NumberField L₀] {σ τ : F.K →+* ℂ}
namespace Descent
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
namespace Counting
section
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}
-- ExceptionalDivisors
def Supported (P₀ : Finset (Place L₀)) (I : Ideal (𝓞 L₀)) : Prop :=
  I ≠ 0 ∧ ∀ p : Place L₀, p.asIdeal ∣ I → p ∈ P₀
theorem Supported.vanish (hi : Supported P₀ I) (hp : p₀ ∉ P₀) :
    ord p₀ I = 0 := multiplicity_eq_zero.mpr (mt (hi.2 _) hp)
theorem Supported.fact (hi : Supported P₀ I) : ∏ p ∈ P₀, p.asIdeal ^ ord p I = I := by
  refine Eq.trans (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi.1)
  intro p hp
  by_contra hn
  exact hp (by simp only [hi.vanish hn,pow_zero])
theorem Supported.cost (hi : Supported P₀ I) :
    logN I = ∑ p ∈ P₀, (ord p I:ℝ)*log (primeSize p) := by
  have he := congrArg (fun J : Ideal (𝓞 L₀) => (Ideal.absNorm J:ℝ)) hi.fact
  simp only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] at he
  rw [logN,← he,log_prod]
  · simp only [log_pow,primeSize]
  exact fun p _ => pow_ne_zero _ (primeSize_pos p).ne'
theorem Supported.restr (hi : Supported P₀ I) (hj : Supported P₀ J')
    (he : ∀ p ∈ P₀, ord p I = ord p J') : I = J' := by
  rw [← hi.fact,← hj.fact]
  exact prod_congr rfl fun p hp => by rw [he p hp]
set_option maxHeartbeats 1400000 in
theorem euler (h : ∀ I ∈ A₀, Supported P₀ I) (f : Place L₀ → ℕ → ℝ)
    (hf : ∀ p i, 0 ≤ f p i) (g : Place L₀ → ℝ) (hg : ∀ p ∈ P₀,
      ∀ k, ∑ i ∈ range k, f p i ≤ g p) :
    ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) ≤ ∏ p ∈ P₀, g p := by
  let K := A₀.sup fun I => P₀.sup fun p => ord p I
  let tag (I : Ideal (𝓞 L₀)) (p : P₀) := ord p.val I
  have ht : Set.InjOn tag A₀ := by
    intro I hi J hj e
    exact (h I hi).restr (h J hj) fun p hp => congrFun e ⟨p,hp⟩
  let weight (c : P₀ → ℕ) := ∏ p, f p.val (c p)
  have he : ∑ I ∈ A₀, ∏ p ∈ P₀, f p (ord p I) = ∑ c ∈ A₀.image tag, weight c := by
    rw [sum_image ht]
    exact sum_congr rfl fun I _ => prod_attach P₀ (fun p => f p (ord p I)) |>.symm
  rw [he, ← prod_attach P₀ g]
  have hs : A₀.image tag ⊆ Fintype.piFinset (fun _ : P₀ => range (K+1)) := by
    intro c hc
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro p
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.le_sup (f := fun q => ord q I) p.property).trans (Finset.le_sup (f := fun J => P₀.sup fun q => ord q J) hi)))
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => prod_nonneg fun _ _ => hf _ _)).trans ?_
  have hprod := prod_univ_sum (fun _ : P₀ => range (K+1)) (fun p i => f p.val i)
  rw [← hprod]
  exact prod_le_prod (fun _ _ => sum_nonneg fun _ _ => hf _ _) (fun p _ => hg _ p.property _)
def debt (a : ℝ) (p : Place L₀) := 1/(exp (a*log (primeSize p))-1)
theorem log_prime (p : Place L₀) : 1/2 ≤ log (primeSize p) :=
  (show 1/2 ≤ log (2:ℝ) by linarith [log_two_gt_d9]).trans
    (log_le_log (by norm_num) (two_le_primeSize p))
theorem geo_bound (hz : 0 < Z) (k : ℕ) :
    ∑ j ∈ range k, exp (-Z)^j ≤ exp (1/(exp Z-1)) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have h := geom_sum_mul_neg (exp (-Z)) k
  refine le_trans ?_ (add_one_le_exp _)
  apply le_of_mul_le_mul_right _ h₂
  rw [h]
  refine (sub_le_self _ (by positivity)).trans_eq ?_
  rw [exp_neg]
  have he := exp_pos Z
  field_simp
  <;> ring
theorem harmonic_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a) :
    ∑ I ∈ A₀, exp (-a*logN I) ≤ exp (∑ p ∈ P₀, debt a p) := by
  let f (p : Place L₀) (j : ℕ) := exp (-(a*log (primeSize p))) ^ j
  have hg : ∀ p ∈ P₀, ∀ k, ∑ i ∈ range k, f p i ≤ exp (debt a p) :=
    fun p _ k => geo_bound (mul_pos ha (Real.log_pos (one_lt_primeSize p))) k
  rw [exp_sum]
  refine le_trans ?_ (euler hs f (fun _ _ => pow_nonneg (exp_pos _).le _) _ hg)
  refine sum_le_sum fun I hI => le_of_eq ?_
  rw [(hs I hI).cost,Finset.mul_sum,exp_sum]
  exact prod_congr rfl fun p _ => by unfold f; rw [← exp_nat_mul]; congr 1; ring
theorem total_bound (hs : ∀ I ∈ A₀, Supported P₀ I) (ha : 0 < a)
    (hx : ∀ I ∈ A₀, logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (a*X + ∑ p ∈ P₀, debt a p) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound hs ha) (exp_pos _).le)
  rw [Finset.mul_sum]
  calc
    _ = ∑ _ ∈ A₀, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun I hi => by
      rw [← exp_add]
      exact one_le_exp (by linarith only [mul_le_mul_of_nonneg_left (hx I hi) ha.le])
end
section
variable {P₀ : Finset (Place L₀)} {p₀ : Place L₀}
    {A₀ : Finset (Ideal (𝓞 L₀))} {I J' : Ideal (𝓞 L₀)}
open Erdos89.FinitePlace
theorem interval_prime (h : ∀ p ∈ P₀, Y ≤ log (prime p) ∧ log (prime p) ≤ 2*Y)
    (hy : 0 ≤ Y) : ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ 4*deg L₀ := by
  refine (Levels.multiplicity P₀).weight (deg_pos L₀).le (one_le_exp hy)
    (fun p _ => natPrime p) fun p hp => ?_
  have h0 : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
  rw [sq,← exp_add,← two_mul]
  exact ⟨(le_log_iff_exp_le h0).mp (h p hp).1,(log_le_iff_le_exp h0).mp (h p hp).2⟩
theorem split_prime (n : ℕ) (h : ∀ p ∈ P₀, log (prime p) ≤ (1/2)*2^n) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ n*(4*deg L₀) := by
  induction n generalizing P₀ with
  | zero =>
    have he : P₀ = ∅ := eq_empty_of_forall_notMem (fun p hp => by
      have ht := log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ prime p by exact_mod_cast (natPrime p).two_le)
      linarith [h p hp,log_two_gt_d9])
    simp [he]
  | succ n ih =>
    rw [← sum_filter_add_sum_filter_not P₀ (fun p => log (prime p) ≤ (1/2)*2^n),
      Nat.cast_succ,add_mul,one_mul]
    refine add_le_add (ih (fun p hp => (mem_filter.mp hp).2))
      (interval_prime (Y := (1/2)*2^n) ?_ (by positivity))
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    refine ⟨(lt_of_not_ge he).le,?_⟩
    rw [pow_succ] at h
    linarith [h p hp]
theorem prime_sum (hx : 0 ≤ X) (h : ∀ p ∈ P₀, log (prime p) ≤ X) :
    ∑ p ∈ P₀, (prime p:ℝ)⁻¹ ≤ (12+8*log (X+1))*deg L₀ := by
  have hl : 0 ≤ log (X+1) := log_nonneg (by linarith)
  let n := ⌈2*(1+log (X+1))⌉₊
  have hn : 2*(1+log (X+1)) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 2*(1+log (X+1))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have he : X ≤ 1/2*2^n := by
    have ht : log 2 + log (X+1) ≤ n * log 2 := by
      nlinarith [log_two_gt_d9,log_two_lt_d9]
    apply_fun Real.exp at ht using exp_monotone
    rw [exp_add,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log (by positivity)] at ht
    linarith only [ht]
  refine (split_prime n (fun p hp => (h p hp).trans he)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (deg_pos _).le
theorem rat_pos (p : Place L₀) : (0:ℝ) < prime p := by exact_mod_cast (natPrime p).pos
theorem rat_size (p : Place L₀) : (prime p:ℝ) ≤ primeSize p :=
  Nat.cast_le.mpr (Levels.prime_le_norm p)
theorem debt_one (p : Place L₀) : debt 1 p ≤ 2*(prime p:ℝ)⁻¹ := by
  rw [debt,one_mul,exp_log (primeSize_pos _),← div_eq_mul_inv,div_le_div_iff₀
    (sub_pos.mpr (one_lt_primeSize _)) (rat_pos p)]
  linarith only [rat_size p,two_le_primeSize p]
def bonus (K : Type) [Field K] [NumberField K] (X : ℝ) := (24+16*log (X+1))*deg K
theorem ideal_count (hx : 0 ≤ X) (h : ∀ I ∈ A₀, I ≠ 0 ∧ logN I ≤ X) :
    (A₀.card:ℝ) ≤ exp (X + bonus L₀ X) := by
  let B₀ := places L₀ (exp X)
  have hs (I) (hi : I ∈ A₀) : Supported B₀ I := by
    obtain ⟨hne,ht⟩ := h I hi
    refine ⟨hne,fun p hp => mem_places.mpr ?_⟩
    rw [← log_le_iff_le_exp (primeSize_pos _)]
    exact (log_le_log (primeSize_pos p) (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (norm_nonzero hne)) (map_dvd Ideal.absNorm hp)))).trans ht
  refine (total_bound hs one_pos (fun I hi => (h I hi).2)).trans (exp_le_exp.mpr ?_)
  rw [one_mul]
  apply add_le_add_right
  have ht := prime_sum (P₀ := B₀) hx (fun p hp =>
    (log_le_iff_le_exp (rat_pos p)).mpr ((rat_size p).trans (mem_places.mp hp)))
  refine (sum_le_sum (s := B₀) (fun p _ => debt_one p)).trans ?_
  rw [← Finset.mul_sum,bonus]
  linarith only [ht]
end
end Counting
end
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
open Counting
variable  {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}
-- CountRotations
theorem eval_ne (hv : v₀ ≠ 0) : F.evalC v₀ ≠ 0 :=
  fun h => hv (F.evalC_injective (h.trans (map_zero _).symm))
end
section
open scoped IntermediateField
variable {I₀ J₀ : Ideal (𝓞 F.K)} {v₀ : 𝓞 F.K}
open Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {T₀ S₀ W₀ : Finset (Place F.K)}
    {B₀ C₀ : Ideal (𝓞 F.K)} {w₀ : 𝓞 F.K}
-- OverlapFree
theorem mul_conjugate (hu : ‖u‖ = 1) : u * conj u = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  simp
theorem nonfix (h : Nonreal F) : ∃ z ∈ F.K, z ≠ conj z := by
  by_contra! hf
  exact h (AlgEquiv.ext fun z => Subtype.ext (hf z z.property).symm)
theorem hilbert (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z ∈ F.K, z ≠ 0 ∧ z = u * conj z := by
  by_cases he : u = -1
  · obtain ⟨z,hz,hz'⟩ := nonfix h
    refine ⟨z - conj z,F.K.sub_mem hz (F.stable _ hz),sub_ne_zero.mpr hz',?_⟩
    rw [he,map_sub,Complex.conj_conj]
    ring
  refine ⟨u+1,F.K.add_mem hu F.K.one_mem,fun hz => he (eq_neg_of_add_eq_zero_left hz),?_⟩
  rw [map_add,map_one,mul_add,mul_conjugate hn,mul_one,add_comm]
theorem integer_pair (h : z ∈ F.K) :
    ∃ x y : 𝓞 F.K, y ≠ 0 ∧ F.evalC x = z * F.evalC y := by
  obtain ⟨x,y,hy,he⟩ := IsFractionRing.div_surjective (𝓞 F.K) (pick F z)
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hy
  refine ⟨x,y,hn,?_⟩
  have hh : F.evalC x / F.evalC y = z := by
    change F.K.subtype ((x:F.K)/(y:F.K)) = _
    rw [show (x:F.K)/(y:F.K) = pick F z from he]
    exact pick_spec h
  exact (div_eq_iff (eval_ne hn)).mp hh
theorem spin_exists (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1) :
    ∃ z : 𝓞 F.K, z ≠ 0 ∧ Spins z u := by
  obtain ⟨z,hz,hz',he⟩ := hilbert h hu hn
  obtain ⟨x,y,hy,hxy⟩ := integer_pair hz
  have hx : x ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hz' (eval_ne hy)) (hxy.symm.trans (map_zero _))
  refine ⟨x * F.flip y,mul_ne_zero hx (flip_ne hy),?_⟩
  rw [Spins,map_mul F.flip,F.flip_inv,map_mul,map_mul,StableField.eval_flip,
    StableField.eval_flip,hxy,map_mul]
  calc
    _ = u * conj z * F.evalC y * conj (F.evalC y) := by rw [← he]
    _ = _ := by ring
def step (F : StableField) (u : ℂ) (p : Place F.K) : ℤ := -(rates F u p).log
theorem step_iff (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) :
    step F u p₀ = step F v p₀ ↔ rates F u p₀ = rates F v p₀ := by
  rw [step,step,neg_inj]
  exact ⟨fun he => by rw [← WithZero.exp_log (rates_ne hu hu' p₀),he,WithZero.exp_log
    (rates_ne hv hv' p₀)],fun he => by rw [he]⟩
theorem step_mul (hu : u ∈ F.K) (hv : v ∈ F.K) (hu' : u ≠ 0) (hv' : v ≠ 0) (p : Place F.K) :
    step F (u*v) p = step F u p + step F v p := by
  have he : rates F (u*v) p = rates F u p * rates F v p := by
    rw [rates,pick_mul hu hv,map_mul]; rfl
  rw [step,step,step,he,WithZero.log_mul (rates_ne hu hu' p) (rates_ne hv hv' p),neg_add]
theorem step_eval (hz : v₀ ≠ 0) (p : Place F.K) :
    step F (F.evalC v₀) p = (ord p (principal v₀):ℤ) := by
  have he : pick F (F.evalC v₀) = (v₀:F.K) :=
    Subtype.ext (pick_spec (show F.evalC v₀ ∈ F.K from (v₀:F.K).property))
  unfold step rates
  rw [he]
  change -(p.valuation F.K (algebraMap (𝓞 F.K) F.K v₀)).log = _
  rw [p.valuation_of_algebraMap,p.intValuation_eq_exp_neg_multiplicity hz,
    WithZero.log_exp,neg_neg]; rfl
theorem step_eq (hu : u ∈ F.K) (hu' : u ≠ 0) (hx : v₀ ≠ 0)
    (he : F.evalC w₀ = u * F.evalC v₀) (p : Place F.K) :
    step F u p = (ord p (principal w₀):ℤ) - ord p (principal v₀) := by
  have hw : w₀ ≠ 0 := by
    intro h
    exact (mul_ne_zero hu' (eval_ne hx)) (he.symm.trans (by rw [h,map_zero]))
  rw [← step_eval hw,he,step_mul hu (show F.evalC v₀ ∈ F.K from (v₀:F.K).property) hu' (eval_ne hx),step_eval hx,add_sub_cancel_right]
theorem ord_flip (hz : v₀ ≠ 0) (p : Place F.K) :
    ord p (principal (F.flip v₀)) = ord (F.mirror.act p) (principal v₀) := by
  have ht := ord_span_map F.flip (mapped F.flip p) hz
  rw [mapped_twice F.flip_inv] at ht
  exact ht
theorem spin_eq (hu : u ∈ F.K) (hn : ‖u‖ = 1) (hz : v₀ ≠ 0) (he : Spins v₀ u)
    (p : Place F.K) :
    step F u p = (ord p (principal v₀):ℤ) - ord (F.mirror.act p) (principal v₀) := by
  rw [step_eq hu (nz_of_unit hn) (flip_ne hz) he p,ord_flip hz]
theorem reverse_order (h : Nonreal F) (hu : u ∈ F.K) (hn : ‖u‖ = 1)
    (p : Place F.K) : step F u (F.mirror.act p) = -step F u p := by
  obtain ⟨z,hz,he⟩ := spin_exists h hu hn
  rw [spin_eq hu hn hz he,spin_eq hu hn hz he,F.mirror.inv]
  ring
theorem ord_prime (p q : Place L₀) :
    ord p q.asIdeal = if p = q then 1 else 0 := by
  by_cases h : p = q
  · rw [if_pos h,h,ord,multiplicity_self]
  rw [if_neg h,ord,multiplicity_eq_zero]
  exact fun hd => p.prime.not_isUnit ((p.isCoprime_of_ne q h).isUnit_of_dvd hd)
theorem ord_one (p : Place L₀) : ord p 1 = 0 :=
  multiplicity_eq_zero.mpr fun h => p.prime.not_isUnit (isUnit_of_dvd_one h)
theorem ord_pow {I : Ideal (𝓞 L₀)} (hi : I ≠ 0) (p : Place L₀) (n : ℕ) :
    ord p (I ^ n) = n * ord p I := by
  induction n with
  | zero => rw [pow_zero,ord_one,zero_mul]
  | succ n ih =>
    rw [pow_succ,ord_mul _ (pow_ne_zero n hi) hi,ih,Nat.succ_mul]
theorem ord_prod {α : Type} {A₀ : Finset α} {f : α → Ideal (𝓞 L₀)}
    (hf : ∀ i ∈ A₀, f i ≠ 0) (p : Place L₀) :
    ord p (∏ i ∈ A₀, f i) = ∑ i ∈ A₀, ord p (f i) := by
  induction A₀ using Finset.induction_on with
  | empty => rw [prod_empty,ord_one,sum_empty]
  | @insert a s ha ih =>
    rw [forall_mem_insert] at hf
    rw [prod_insert ha, sum_insert ha,ord_mul _ hf.1 (prod_ne_zero_iff.mpr hf.2),ih hf.2]
theorem ord_factors (p : Place L₀) (A₀ : Finset (Place L₀)) (f : Place L₀ → ℕ) :
    ord p (∏ q ∈ A₀, q.asIdeal ^ f q) = if p ∈ A₀ then f p else 0 := by
  rw [ord_prod (fun q _ => pow_ne_zero _ q.prime.ne_zero)]
  simp only [ord_pow (IsDedekindDomain.HeightOneSpectrum.prime _).ne_zero,ord_prime,
    mul_ite,mul_one,mul_zero,sum_ite_eq]
def factors (S : Finset (Place L₀)) := ∏ p ∈ S, p.asIdeal
def price (S : Finset (Place L₀)) := ∑ p ∈ S, log (primeSize p)
theorem factors_ne (S : Finset (Place L₀)) : factors S ≠ 0 :=
  prod_ne_zero_iff.mpr fun p _ => p.prime.ne_zero
theorem price_log (S : Finset (Place L₀)) : logN (factors S) = price S := by
  rw [logN,factors,map_prod,Nat.cast_prod]
  exact log_prod fun p _ => (primeSize_pos p).ne'
def barred (F : StableField) (S : Finset (Place F.K)) := S ∪ S.image F.mirror.act
theorem barred_size (S : Finset (Place F.K)) : (barred F S).card ≤ 2*S.card :=
  (card_union_le ..).trans (by rw [two_mul]; exact Nat.add_le_add le_rfl card_image_le)
end
end Descent
namespace Signal
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
-- FamilyError
structure Phase (A : AddSubgroup ℂ) (φ : ℂ → ℂ) : Prop where
  unit : ∀ z, ‖φ z‖ = 1
  add : ∀ x ∈ A, ∀ y ∈ A, φ (x+y) = φ x*φ y
theorem two_term {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    2*(s*u)*(t*v) ≤ s*u^2*t+t*v^2*s := by
  linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u-v))]
set_option maxHeartbeats 1400000 in
theorem schur_sum {K : ι₀ → ι₀ → ℝ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hn : ∀ i ∈ Q₀, ∀ j ∈ Q₀, 0 ≤ K i j)
    (hs : ∀ i ∈ Q₀, ∀ j ∈ Q₀, K i j = K j i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * K i j ≤ C)
    (v : ι₀ → ℝ) :
    ∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j ≤
      C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
  let g i j := W₀ i*(v i)^2 * (W₀ j*K i j)
  have h₀ : ∑ i ∈ Q₀, ∑ j ∈ Q₀, g i j ≤ C * ∑ i ∈ Q₀, W₀ i*(v i)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    unfold g
    rw [← Finset.mul_sum,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hr _ hi) (mul_nonneg (hw _ hi) (sq_nonneg _))
  have h₁ : 2 * (∑ i ∈ Q₀, ∑ j ∈ Q₀, (W₀ i*v i)*(W₀ j*v j)*K i j) ≤
      ∑ i ∈ Q₀, ∑ j ∈ Q₀, (g i j + g j i) := by
    simp only [Finset.mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    unfold g
    rw [hs j hj i hi]
    linarith only [mul_le_mul_of_nonneg_right
      (two_term (u := v i) (v := v j) (hw i hi) (hw j hj)) (hn i hi j hj)]
  simp only [sum_add_distrib] at h₁
  have he := sum_comm (s := Q₀) (t := Q₀) (f := g)
  linarith only [h₀,h₁,he]
def corr {α : Type} (G : Finset α) (f g : α → ℂ) :=
  ∑ x ∈ G, f x * conj (g x)
theorem corr_swap {f g : α → ℂ} (G : Finset α) :
    ‖corr G f g‖ = ‖corr G g f‖ := by
  rw [← Complex.norm_conj (corr G f g)]
  simp only [corr,map_sum,map_mul,starRingEnd_self_apply,mul_comm]
def Energy (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) :=
  ∑ i ∈ Q, W i * ‖a i‖^2
def blend (Q : Finset ι₀) (W : ι₀ → ℝ) (a : ι₀ → ℂ) (f : ι₀ → α → ℂ) (x : α) :=
  ∑ i ∈ Q, W i * a i * f i x
theorem schur {T : Finset α} {f : ι₀ → α → ℂ} (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i)
    (hr : ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * ‖corr T (f i) (f j)‖ ≤ C) (a : ι₀ → ℂ) :
    ∑ x ∈ T, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a := by
  have he := Beat.gram_sum Q₀ T (fun x i => f i x) (fun i => (W₀ i:ℂ)*a i)
  unfold blend
  rw [← abs_of_nonneg (by positivity : 0 ≤ ∑ x ∈ T, ‖∑ i ∈ Q₀, (W₀ i:ℂ)*a i*f i x‖^2),
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  refine (norm_sum_le ..).trans (le_trans ?_ (schur_sum (K := fun i j => ‖corr T (f i) (f j)‖)
    hw (fun _ _ _ _ => norm_nonneg _) (fun _ _ _ _ => corr_swap _) hr (fun i => ‖a i‖)))
  refine sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real, Real.norm_of_nonneg (hw i hi),
    Real.norm_of_nonneg (hw j hj)]
  exact le_rfl
theorem Phase.zero (h : Phase A₀ Ξ) : Ξ 0 = 1 := by
  have ht := h.add _ A₀.zero_mem _ A₀.zero_mem
  rw [zero_add] at ht
  exact (mul_left_cancel₀ (show Ξ 0 ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
    (ht.symm.trans (mul_one _).symm))
theorem Phase.neg (h : Phase A₀ Ξ) (hx : x ∈ A₀) : Ξ (-x) = conj (Ξ x) := by
  apply mul_left_cancel₀ (show Ξ x ≠ 0 from norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  rw [← h.add _ hx _ (A₀.neg_mem hx),add_neg_cancel,h.zero,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h.unit]
  simp
theorem Phase.pairs (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) :
    Phase A₀ (fun z => Ξ z * conj (Ψ z)) :=
  ⟨fun z => by simp only [norm_mul,Complex.norm_conj,h.unit,h'.unit,one_mul],
    fun x hx y hy => by rw [h.add x hx y hy,h'.add x hx y hy,map_mul]; ring⟩
def walk (t : Fin m → B) := ∑ i, (t i).val
theorem walk_mem (t : Fin m → B) : walk t ∈ m • B :=
  mem_nsmul.mpr ⟨t,List.sum_ofFn⟩
theorem walk_in (hb : ∀ z ∈ B, z ∈ A₀) (t : Fin m → B) :
    walk t ∈ A₀ := A₀.sum_mem fun i _ => hb _ (t i).property
theorem Phase.sum (h : Phase A₀ Ξ) {T : Finset α} {f : α → ℂ}
    (hf : ∀ i ∈ T, f i ∈ A₀) :
    Ξ (∑ i ∈ T, f i) = ∏ i ∈ T, Ξ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    rw [forall_mem_insert] at hf
    rw [sum_insert hi,prod_insert hi,h.add _ hf.1 _ (A₀.sum_mem hf.2),ih hf.2]
theorem walk_sum (m : ℕ) (h : Phase A₀ Ξ) (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ∑ t : Fin m → B, Ξ (y+walk t) = Ξ y * (∑ z ∈ B, Ξ z)^m := by
  have he (t : Fin m → B) : Ξ (y+walk t) = Ξ y * ∏ i, Ξ (t i).val := by
    rw [h.add _ hy _ (walk_in hb t),walk,h.sum (fun i _ => hb _ (t i).property)]
  simp_rw [he]
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun _ : Fin m => fun t : B => Ξ t.val),
    prod_const,card_univ,Fintype.card_fin,sum_coe_sort]
theorem walk_corr (m : ℕ) (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ)
    (hb : ∀ z ∈ B, z ∈ A₀) (hy : y ∈ A₀) :
    ‖corr (univ : Finset (Fin m → B)) (fun t => Ξ (y+walk t)) (fun t => Ψ (y+walk t))‖ =
      ‖corr B Ξ Ψ‖^m := by
  have he := walk_sum m (h.pairs h') hb hy
  simp only [corr,he,norm_mul,norm_pow,Complex.norm_conj,h.unit,h'.unit,one_mul]
def Synthesis (P : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ)
    (f : ι₀ → ℂ → ℂ) (C : ℝ) :=
  ∀ a, ∑ x ∈ P, ‖blend Q₀ W₀ a f x‖^2 ≤ C * Energy Q₀ W₀ a
def Tested (B : Finset ℂ) (Q₀ : Finset ι₀) (W₀ : ι₀ → ℝ) (f : ι₀ → ℂ → ℂ)
    (m : ℕ) (C : ℝ) :=
  ∀ i ∈ Q₀, ∑ j ∈ Q₀, W₀ j * (‖corr B (f i) (f j)‖ / B.card)^m ≤ C
theorem in_sumset (hb : ∀ z ∈ B, z ∈ A₀) (hx : x ∈ m • B) : x ∈ A₀ := by
  obtain ⟨t,ht⟩ := mem_nsmul.mp hx
  rw [List.sum_ofFn] at ht
  exact ht ▸ A₀.sum_mem fun i _ => hb _ (t i).property
theorem gain_shift (t : Fin m → B) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) (P : Finset ℂ) :
    ∑ x ∈ P, f x ≤ ∑ y ∈ P - m • B, f (y+walk t) := by
  let g (x : ℂ) := x - walk t
  have h : P.image g ⊆ P - m • B := by
    exact image_subset_iff.mpr (fun x hx => sub_mem_sub hx (walk_mem t))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun y _ _ => hf _))
  rw [sum_image (show Set.InjOn g ↑P from fun _ _ _ _ h => sub_left_inj.mp h)]
  simp [g]
set_option maxHeartbeats 1400000 in
theorem Tested.lift (h : Tested B Q₀ W₀ f₀ m C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (he : ∀ i ∈ Q₀, Phase A₀ (f₀ i))
    (hn : B.Nonempty) (hb : ∀ z ∈ B, z ∈ A₀) (hp : ∀ z ∈ P, z ∈ A₀) :
    Synthesis P Q₀ W₀ f₀ ((P - m • B).card * C) := by
  have ht : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hn
  intro a
  let T := (univ : Finset (Fin m → B))
  let D := P - m • B
  let g x := ‖blend Q₀ W₀ a f₀ x‖^2
  have hg : ∀ x, 0 ≤ g x := fun _ => sq_nonneg _
  have hc (y) (hy : y ∈ D) :
      ∑ t ∈ T, g (y+walk t) ≤ (C * (B.card:ℝ)^m) * Energy Q₀ W₀ a := by
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_sub.mp hy
    have hs := A₀.sub_mem (hp _ hx) (in_sumset hb hz)
    refine schur (f := fun i t => f₀ i (x-z+walk t)) hw ?_ a
    intro i hi
    have hmul := mul_le_mul_of_nonneg_right (h i hi) (pow_nonneg ht.le m)
    rw [Finset.sum_mul] at hmul
    refine le_trans ?_ hmul
    refine sum_le_sum fun j hj => ?_
    rw [walk_corr m (he _ hi) (he _ hj) hb hs,div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ ht.ne')]
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  change (B.card:ℝ)^m * (∑ x ∈ P, g x) ≤ _
  calc
    _ = ∑ _ ∈ T, ∑ x ∈ P, g x := by
      simp [T,nsmul_eq_mul]
    _ ≤ ∑ t ∈ T, ∑ y ∈ D, g (y+walk t) := sum_le_sum fun t _ => gain_shift t g hg P
    _ ≤ _ := by
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ _ hc).trans_eq ?_
      rw [nsmul_eq_mul]; unfold D; ring
theorem Energy.nonneg (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (a : ι₀ → ℂ) :
    0 ≤ Energy Q₀ W₀ a :=
  sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
theorem pairing {d : ℂ → ℂ}
    (a : ι₀ → ℂ) (ha : ∀ i, a i = conj (∑ x ∈ V, d x * f₀ i x)) :
    ∑ x ∈ V, d x * blend Q₀ W₀ a f₀ x = (Energy Q₀ W₀ a : ℂ) := by
  simp only [blend,Finset.mul_sum,Energy, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (d _) ((W₀ i:ℂ) * a i)]
  rw [← Finset.mul_sum,ha,mul_assoc, mul_comm (conj _),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.norm_conj,Complex.ofReal_mul]
set_option maxHeartbeats 1400000 in
theorem Synthesis.dual (h : Synthesis P Q₀ W₀ f₀ C)
    (hw : ∀ i ∈ Q₀, 0 ≤ W₀ i) (hc : 0 ≤ C) (hv : V ⊆ P) (d : ℂ → ℂ) :
    ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 ≤ C * ∑ x ∈ V, ‖d x‖^2 := by
  let a i := conj (∑ x ∈ V, d x * f₀ i x)
  have hp := pairing (V := V) (W₀ := W₀) (Q₀ := Q₀) (f₀ := f₀) (d := d) a (fun i => rfl)
  have he : Energy Q₀ W₀ a = ∑ i ∈ Q₀, W₀ i * ‖∑ x ∈ V, d x * f₀ i x‖^2 := by
    simp only [Energy,a,Complex.norm_conj]
  have hn := Energy.nonneg hw a
  have hl : Energy Q₀ W₀ a ≤ ∑ x ∈ V, ‖d x‖ * ‖blend Q₀ W₀ a f₀ x‖ := by
    rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← hp]
    simpa only [norm_mul] using norm_sum_le V (fun x => d x * blend Q₀ W₀ a f₀ x)
  rw [← he]
  by_cases hz : Energy Q₀ W₀ a = 0
  · rw [hz]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hn (Ne.symm hz))
  rw [← sq]
  refine (pow_le_pow_left₀ hn hl _).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hv (fun x _ _ => sq_nonneg _)).trans (h a))
    (sum_nonneg fun x _ => sq_nonneg _)
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}
def q (Γ : Type) [Fintype Γ] : ℝ := Fintype.card Γ
theorem full_orth (x y : Γ) :
    ∑ ψ : AddChar Γ ℂ, ψ x * conj (ψ y) = if x = y then (q Γ:ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
  rw [AddChar.sum_apply_eq_ite,sub_eq_zero]
  simp [q]
def tone (r : ℂ → Γ) (ψ : AddChar Γ ℂ) (x : ℂ) := ψ (r x)
def Admits (A : AddSubgroup ℂ) (r : ℂ → Γ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, r (x+y) = r x + r y
theorem Admits.phase (ha : Admits A₀ r₀) (ψ : AddChar Γ ℂ) : Phase A₀ (tone r₀ ψ) :=
  ⟨fun _ => ψ.norm_apply _,fun x hx y hy => by simp only [tone,ha _ hx _ hy,AddChar.map_add_eq_mul]⟩
def overlap (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) := ‖corr B Ξ Ψ‖ / B.card
theorem overlap_le (h : Phase A₀ Ξ) (h' : Phase A₀ Ψ) (B : Finset ℂ) :
    overlap B Ξ Ψ ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,h'.unit]
theorem overlap_nonneg (B : Finset ℂ) (Ξ Ψ : ℂ → ℂ) : 0 ≤ overlap B Ξ Ψ := by
  unfold overlap; positivity
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
-- TestRows
theorem sum_boundary (h : Phase A₀ Ξ) (hu : U ⊆ V) :
    ‖(∑ x ∈ V, Ξ x) - ∑ x ∈ U, Ξ x‖ ≤ (V.card:ℝ) - U.card := by
  rw [← eq_sub_of_add_eq (sum_sdiff (f := Ξ) hu)]
  refine (norm_sum_le ..).trans_eq ?_
  simp [h.unit,card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)]
set_option maxHeartbeats 1400000 in
theorem phase_move (h : Phase A₀ Ξ) (hb : ∀ x ∈ B, x ∈ A₀) (hu : 0 ∈ U)
    (hy : y ∈ U) (hy' : y ∈ A₀) :
    ‖Ξ y - 1‖ * ‖∑ x ∈ B, Ξ x‖ ≤ 2 * (((B+U).card:ℝ) - B.card) := by
  have h₀ : B ⊆ B+U := fun x hx => by simpa using add_mem_add hx hu
  let T := B.image (fun x => y+x)
  have hi : Set.InjOn (fun x => y+x) (B : Set ℂ) := fun _ _ _ _ h => add_left_cancel h
  have ht : T ⊆ B+U :=
    image_subset_iff.mpr fun x hx => by rw [add_comm B]; exact Finset.add_mem_add hy hx
  have hm : Ξ y * (∑ x ∈ B, Ξ x) = ∑ x ∈ T, Ξ x := by
    rw [Finset.mul_sum,sum_image hi]
    exact sum_congr rfl fun x hx => (h.add y hy' x (hb x hx)).symm
  rw [← norm_mul,sub_mul,hm,one_mul,two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ x ∈ B+U, Ξ x) _).trans ?_
  rw [norm_sub_rev (∑ x ∈ T, _)]
  refine add_le_add ?_ (sum_boundary h h₀)
  simpa only [T,card_image_of_injOn hi] using sum_boundary h ht
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}
-- TrimRegime
theorem Admits.zero (ha : Admits A₀ r₀) : r₀ 0 = 0 := by
  have h := ha _ A₀.zero_mem _ A₀.zero_mem
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
theorem Admits.neg (ha : Admits A₀ r₀) (hx : x ∈ A₀) : r₀ (-x) = -r₀ x := by
  symm
  apply neg_eq_of_add_eq_zero_left
  rw [← ha _ (A₀.neg_mem hx) _ hx,neg_add_cancel,ha.zero]
theorem Admits.sub (ha : Admits A₀ r₀) (hx : x ∈ A₀) (hy : y ∈ A₀) :
    r₀ (x-y) = r₀ x - r₀ y := by
  rw [sub_eq_add_neg,ha _ hx _ (A₀.neg_mem hy), ha.neg hy,sub_eq_add_neg]
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}
variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}
variable {V' U' : Finset ℂ}
open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}
-- PacketTrials
abbrev integral (F : StableField) : AddSubgroup ℂ := F.evalC.range.toAddSubgroup
theorem whole_in (hx : Whole F x H) : x ∈ integral F := by
  obtain ⟨v,_,he⟩ := (whole_box ..).mp hx
  exact ⟨v,he⟩
def reprZ (F : StableField) := Function.invFun F.evalC
theorem rep_eval (F : StableField) (z : 𝓞 F.K) : reprZ F (F.evalC z) = z :=
  Function.leftInverse_invFun F.evalC_injective _
theorem eval_rep (hx : x ∈ integral F) : F.evalC (reprZ F x) = x := by
  obtain ⟨z,rfl⟩ := hx
  rw [rep_eval]
theorem in_K (hx : x ∈ integral F) : x ∈ F.K := by
  obtain ⟨z,rfl⟩ := hx
  exact (algebraMap (𝓞 F.K) F.K z).property
theorem reprZ_box (hx : Whole F x H) : reprZ F x ∈ Lattice.box F.K H := by
  obtain ⟨v,hv,he⟩ := (whole_box ..).mp hx
  change F.evalC v = x at he
  rw [← he,rep_eval]
  exact hv
theorem reprZ_ne (hx : x ∈ integral F) (hn : x ≠ 0) : reprZ F x ≠ 0 :=
  fun he => hn ((eval_rep hx).symm.trans (by rw [he,map_zero]))
theorem reprZ_ord (hx : x ∈ integral F) (hn : x ≠ 0) (p : Place F.K) :
    step F x p = (ord p (principal (reprZ F x)) : ℤ) :=
  (congrArg (fun z => step F z p) (eval_rep hx).symm).trans (step_eval (reprZ_ne hx hn) _)
theorem reprZ_add (hx : x ∈ integral F) (hy : y ∈ integral F) :
    reprZ F (x+y) = reprZ F x + reprZ F y := by
  apply F.evalC_injective
  rw [eval_rep ((integral F).add_mem hx hy),map_add,eval_rep hx,eval_rep hy]
abbrev Residues (I : NZ L₀) := (𝓞 L₀) ⧸ I.val
noncomputable instance resFintype (I : NZ L₀) : Fintype (Residues I) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot I.val
    (mem_nonZeroDivisors_iff_ne_zero.mp I.property))
theorem residues_card (I : NZ L₀) : Fintype.card (Residues I) = Ideal.absNorm I.val := by
  rw [← Nat.card_eq_fintype_card,Ideal.absNorm_apply]
  rfl
theorem res_q (I : NZ L₀) : q (Residues I) = sizeI I := by rw [q,residues_card,sizeI]
def residue (F : StableField) (I : NZ F.K) (x : ℂ) : Residues I :=
  Ideal.Quotient.mk I.val (reprZ F x)
theorem admits_residue (I : NZ F.K) : Admits (integral F) (residue F I) :=
  fun _ hx _ hy => by simp only [residue,reprZ_add hx hy,map_add]
theorem residue_zero (I : NZ F.K) (x : ℂ) :
    residue F I x = 0 ↔ I.val ∣ principal (reprZ F x) := by
  rw [residue,Ideal.Quotient.eq_zero_iff_mem,Ideal.dvd_iff_le,Lattice.principal,
    Ideal.span_singleton_le_iff_mem]
theorem lives (p : Place L₀) :
    p.asIdeal.LiesOver (Ideal.span {(prime p:ℤ)}) := by
  have hp := Levels.dvd_char p
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem] at hp
  rw [Ideal.liesOver_span_iff p.isPrime.ne_top (Nat.prime_iff_prime_int.mp (natPrime p)),
    map_natCast]
  exact hp
theorem natural_mem (p : Place L₀) (n : ℕ) :
    (n : 𝓞 L₀) ∈ p.asIdeal ↔ prime p ∣ n := by
  rw [← Int.natCast_dvd_natCast,← Ideal.mem_span_singleton,
    (lives p).over,Ideal.mem_under,map_natCast]
theorem principal_ne {v : 𝓞 L₀} (hv : v ≠ 0) : principal v ≠ 0 := by
  rw [Lattice.principal,Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]
  exact hv
theorem natural_order (p : Place L₀) (hn : n ≠ 0) :
    1 ≤ ord p (principal (n : 𝓞 L₀)) ↔ prime p ∣ n := by
  rw [ord_ge _ (principal_ne (Nat.cast_ne_zero.mpr hn)),pow_one,Ideal.dvd_iff_le,
    Lattice.principal,Ideal.span_singleton_le_iff_mem,natural_mem]
def packet (T : Finset (Place L₀)) (m : ℕ) : NZ L₀ :=
  ⟨factors T ^ m,mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (factors_ne _))⟩
theorem packet_val (T : Finset (Place L₀)) (m : ℕ) :
    (packet T m).val = ∏ p ∈ T, p.asIdeal ^ m := (prod_pow _ _ _).symm
theorem packet_order (T : Finset (Place L₀)) (m : ℕ) (p : Place L₀) :
    ord p (packet T m).val = if p ∈ T then m else 0 := by
  rw [packet_val,ord_factors]
theorem packet_size (T : Finset (Place L₀)) (m : ℕ) :
    sizeI (packet T m) = exp (m * price T) := by
  unfold sizeI packet
  simp only [map_pow,Nat.cast_pow,Real.exp_nat_mul]
  have hp : 0 < Ideal.absNorm (factors T) :=
    Ideal.absNorm_pos_of_nonZeroDivisors (⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr (factors_ne T)⟩ : NZ L₀)
  rw [← price_log,logN,Real.exp_log (Nat.cast_pos.mpr hp)]
theorem packet_prime (T : Finset (Place L₀)) (m : ℕ) {p : Place L₀} (hp : p ∈ T) :
    p.asIdeal^m ∣ (packet T m).val := by
  rw [packet_val]
  exact dvd_prod_of_mem _ hp
def label (F : StableField) (m : ℕ) (T : Finset (Place F.K)) := residue F (packet T m)
theorem packet_iff {T : Finset (Place L₀)} {I : Ideal (𝓞 L₀)} :
    (packet T m).val ∣ I ↔ ∀ p ∈ T, p.asIdeal^m ∣ I := by
  refine ⟨fun h _ hp => (packet_prime T m hp).trans h,fun h => ?_⟩
  rw [packet_val]
  refine prod_dvd_of_isRelPrime ?_ h
  intro p _ q _ hpq
  exact (Ideal.isCoprime_of_isMaximal (show p.asIdeal ≠ q.asIdeal from
    fun e => hpq (IsDedekindDomain.HeightOneSpectrum.ext e))).isRelPrime.pow
theorem label_zero (hx : x ∈ integral F) (hn : x ≠ 0) :
    label F m T₀ x = 0 ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F x p := by
  rw [label,residue_zero,packet_iff]
  have hv := principal_ne (reprZ_ne hx hn)
  refine forall_congr' fun p => forall_congr' fun _ => ?_
  rw [reprZ_ord hx hn,← ord_ge p hv]
  exact_mod_cast Iff.rfl
theorem label_eq (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F m T₀ x = label F m T₀ y ↔ ∀ p ∈ T₀, (m:ℤ) ≤ step F (x-y) p := by
  rw [← label_zero ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn),label,
    (admits_residue _).sub hx hy,sub_eq_zero]
def carrierI (F : StableField) (x : ℂ) : NZ F.K :=
  if h : reprZ F x ≠ 0 then
    ⟨principal (reprZ F x),mem_nonZeroDivisors_iff_ne_zero.mpr (principal_ne h)⟩
  else 1
theorem carrierI_val (hx : x ∈ integral F) (hn : x ≠ 0) :
    (carrierI F x).val = principal (reprZ F x) := by simp [carrierI,reprZ_ne hx hn]
def supp (F : StableField) (x : ℂ) := Lattice.large (carrierI F x) (1/4)
theorem mem_supp (hx : x ∈ integral F) (hn : x ≠ 0) :
    p₀ ∈ supp F x ↔ 1 ≤ step F x p₀ := by
  have hh : 1/4 < log (primeSize p₀) := by linarith only [Counting.log_prime p₀]
  rw [supp,Lattice.mem_large,and_iff_right hh,carrierI_val hx hn,reprZ_ord hx hn]
  have he := ord_ge p₀ (m := 1) (principal_ne (reprZ_ne hx hn))
  rw [pow_one] at he
  exact_mod_cast he.symm
theorem carrier_bound (hx : Whole F x H) (hn : x ≠ 0) :
    log (sizeI (carrierI F x)) ≤ F.degree * log H := by
  have he : sizeI (carrierI F x) ≤ H^F.degree := by
    rw [sizeI,carrierI_val (whole_in hx) hn,integral_norm]
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => Lattice.mem_box.mp (reprZ_box hx) σ)).trans_eq ?_
    rw [prod_const,card_univ,Embeddings.card,StableField.degree]
  exact (Real.log_le_log (sizeI_pos _) he).trans_eq (Real.log_pow _ _)
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {r₀ : ℂ → Γ} {ψ χ : AddChar Γ ℂ}
variable {Δ : ι₀ → Type} [∀ i, AddCommGroup (Δ i)] [∀ i, Fintype (Δ i)]
    {res : ∀ i, ℂ → Δ i} {I : Finset ι₀}
variable {V' U' : Finset ℂ}
open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}
variable {𝒯 : Finset (Finset (Place F.K))}
theorem single_one (hx : x ∈ integral F) (hy : y ∈ integral F) (hn : x ≠ y) :
    label F 1 {p₀} x = label F 1 {p₀} y ↔ p₀ ∈ supp F (x-y) := by
  simp [label_eq hx hy hn,mem_supp ((integral F).sub_mem hx hy) (sub_ne_zero.mpr hn)]
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}
open Growth Signal Descent Erdos89.FinitePlace
namespace Initial
section
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
variable {𝒯 : Finset (Finset (Place F.K))}
-- DefectCost
theorem cover_sum {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (f : β → ℝ)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ f i) :
    (A.card:ℝ) ≤ ∑ i ∈ I, f i := by
  let B i := A.filter fun x => p x i
  have he : A ⊆ I.biUnion B := by
    intro x hx
    obtain ⟨i,hi,hp⟩ := h _ hx
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hp⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun i hi => hc i hi (B i) (filter_subset ..) fun _ hx => (mem_filter.mp hx).2
theorem cover_by {α β : Type*} {A : Finset α} {I : Finset β}
    (p : α → β → Prop) (h : ∀ x ∈ A, ∃ i ∈ I, p x i)
    (hc : ∀ i ∈ I, ∀ A' ⊆ A, (∀ x ∈ A', p x i) → (A'.card:ℝ) ≤ C) :
    (A.card:ℝ) ≤ I.card*C := by
  simpa only [sum_const,nsmul_eq_mul] using cover_sum p h (fun _ => C) hc
-- ReadMask
theorem exp_product {α : Type} {T : Finset α} {f : α → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    ∏ i ∈ T, (1 + f i) ≤ exp (∑ i ∈ T, f i) := by
  rw [exp_sum]
  refine prod_le_prod (fun _ hi => add_nonneg zero_le_one (hf _ hi)) fun i _ => ?_
  rw [add_comm]
  exact add_one_le_exp _
set_option maxHeartbeats 1400000 in
theorem elementary_tail {α : Type} {T : Finset α} {D : Finset (Finset α)} {f : α → ℝ}
    (hf : ∀ i ∈ T, 0 ≤ f i) (h : ∀ s ∈ D, s ⊆ T ∧ k ≤ s.card) (ha : 0 ≤ a) :
    ∑ s ∈ D, ∏ i ∈ s, f i ≤ exp (exp a * (∑ i ∈ T, f i) - k*a) := by
  let g i := exp a * f i
  have hg : ∀ i ∈ T, 0 ≤ g i := fun _ hi => mul_nonneg (exp_pos _).le (hf _ hi)
  have he := exp_product hg
  rw [prod_one_add] at he
  rw [exp_sub,le_div_iff₀ (exp_pos _),Finset.sum_mul,Finset.mul_sum]
  refine le_trans ?_ he
  have hu : D ⊆ T.powerset := fun _ hs => mem_powerset.mpr (h _ hs).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu (fun s hs _ =>
    prod_nonneg fun i hi => hg _ (mem_powerset.mp hs hi)))
  refine sum_le_sum fun s hs => ?_
  unfold g
  rw [prod_mul_distrib,prod_const,mul_comm,← exp_nat_mul]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h s hs).2) ha))
    (prod_nonneg fun i hi => hf _ ((h s hs).1 hi))
-- PrimeFew
theorem rot_vec (hc : c ∈ Motion.all P) : rotation c * vec c.1 = vec c.2 :=
  div_mul_cancel₀ _ (vec_ne_zero (mem_comparisons.mp hc).1)
def agrees (F : StableField) (s : Segment) (p : Place F.K) :=
  label F 1 {p} s.1 = label F 1 {p} s.2
def markedAt (F : StableField) (U : Finset (Place F.K)) (s : Segment) :=
  U.filter (agrees F s)
-- NormCost
def prescribed (T : Finset (Place L₀)) (f : Place L₀ → ℕ) : NZ L₀ :=
  ∏ p ∈ T, packet {p} (f p)
theorem prescribed_order (T : Finset (Place L₀)) (f : Place L₀ → ℕ) (p : Place L₀) :
    ord p (prescribed T f) = if p ∈ T then f p else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    have h := ord_mul p (I := 1) (J := 1) one_ne_zero one_ne_zero
    rw [one_mul] at h
    rw [prescribed,prod_empty,Submonoid.coe_one,if_neg (notMem_empty p)]
    omega
  | @insert a T ha ih =>
    rw [prescribed,prod_insert ha,Submonoid.coe_mul]
    change ord p ((packet {a} (f a)).val * (prescribed T f).val) = _
    rw [ord_mul p (nonZeroDivisors.ne_zero
      (packet {a} (f a)).property) (nonZeroDivisors.ne_zero (prescribed T f).property),
      packet_order,ih]
    by_cases hh : p = a
    · subst p; simp [ha]
    simp [hh]
theorem packet_log (T : Finset (Place L₀)) :
    logN (packet T 1).val = price T := by
  change log (sizeI (packet T 1)) = _
  rw [packet_size,log_exp,Nat.cast_one,one_mul]
namespace Bonferroni
section
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}
-- UnionTests
def chunks (k : ℕ) (I : Finset α) := I.powerset.filter fun S => S.card < k
theorem mem_chunks : J ∈ chunks k I ↔ J ⊆ I ∧ J.card < k := by simp [chunks]
theorem chunks_insert (hi : i₀ ∉ I) :
    chunks (k+1) (insert i₀ I) = chunks (k+1) I ∪ (chunks k I).image (insert i₀) := by
  unfold chunks
  rw [powerset_insert,filter_union,filter_image]
  congr 2
  exact filter_congr fun S hs => by
    have ha : i₀ ∉ S := fun h => hi (mem_powerset.mp hs h)
    simp [card_insert_of_notMem ha]
def poly (D : Finset (Finset α)) (f : α → ℝ) : ℝ := ∑ S ∈ D, ∏ p ∈ S, f p
theorem poly_decomp {D E : Finset (Finset α)}
    (hi : i₀ ∉ I) (hd : ∀ S ∈ D, S ⊆ I) (he : ∀ S ∈ E, S ⊆ I) (f : α → ℝ) :
    poly (D ∪ E.image (insert i₀)) f = poly D f + f i₀ * poly E f := by
  have hn : ∀ S ∈ E, i₀ ∉ S := fun S h hi' => hi (he _ h hi')
  have hm : Disjoint D (E.image (insert i₀)) := by
    rw [Finset.disjoint_left]
    intro S hs hh
    obtain ⟨_,_,rfl⟩ := mem_image.mp hh
    exact hi (hd _ hs (mem_insert_self ..))
  have hj : Set.InjOn (insert i₀) (E:Set (Finset α)) := by
    intro S hs T ht h
    simpa only [erase_insert (hn S hs), erase_insert (hn T ht)] using congrArg (·.erase i₀) h
  rw [poly,sum_union hm,sum_image hj,poly,poly,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ h => prod_insert (hn _ h))
def approx (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (chunks k I) (-f)
def level (k : ℕ) (I : Finset α) (f : α → ℝ) := poly (I.powersetCard k) f
theorem approx_insert (hi : i₀ ∉ I) :
    approx (k+1) (insert i₀ I) f = approx (k+1) I f - f i₀ * approx k I f := by
  rw [approx,chunks_insert hi,poly_decomp hi (fun _ h => (mem_chunks.mp h).1)
    (fun _ h => (mem_chunks.mp h).1),Pi.neg_apply,neg_mul,sub_eq_add_neg]
  rfl
theorem level_insert (hi : i₀ ∉ I) :
    level (k+1) (insert i₀ I) f = level (k+1) I f + f i₀ * level k I f := by
  rw [level,powersetCard_succ_insert hi]
  exact poly_decomp hi (fun _ h => (mem_powersetCard.mp h).1)
    (fun _ h => (mem_powersetCard.mp h).1) _
def avoid (I : Finset α) (f : α → ℝ) := ∏ p ∈ I, (1 - f p)
set_option maxHeartbeats 1400000 in
theorem bound (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (k : ℕ) :
    |avoid I f - approx k I f| ≤ level k I f := by
  induction I using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [avoid,approx,chunks,level,poly]
    | succ k =>
      have h : chunks (k+1) (∅:Finset α) = {∅} := by ext; simp [mem_chunks]; aesop
      have h' : powersetCard (k+1) (∅:Finset α) = ∅ := by
        ext; simp [mem_powersetCard]; aesop
      simp [avoid,approx,level,h,h',poly]
  | @insert i I hi ih =>
    cases k with
    | zero =>
      have hh : ∀ p ∈ insert i I, 0 ≤ 1-f p := fun _ h => sub_nonneg.mpr (hf _ h).2
      simp only [avoid,approx,chunks,level,poly,Nat.not_lt_zero,filter_false,sum_empty,
        sub_zero,powersetCard_zero,sum_singleton,prod_empty,abs_of_nonneg (prod_nonneg hh)]
      exact prod_le_one hh (fun _ h => sub_le_self _ (hf _ h).1)
    | succ k =>
      have hi' := (hf i (mem_insert_self ..)).1
      have ha := ih (fun _ h => hf _ (mem_insert_of_mem h))
      have he : avoid (insert i I) f = (1-f i)*avoid I f := prod_insert hi
      rw [he,approx_insert hi,level_insert hi,show (1-f i)*avoid I f -
        (approx (k+1) I f - f i * approx k I f) =
        (avoid I f - approx (k+1) I f) - f i * (avoid I f - approx k I f) by ring]
      refine (abs_sub ..).trans (add_le_add (ha _) ?_)
      rw [abs_mul,abs_of_nonneg hi']
      exact mul_le_mul_of_nonneg_left (ha _) hi'
theorem level_scaled (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    level k I (fun i => a*f i) ≤ exp (exp 1 * ∑ i ∈ I, f i - k * 1) := by
  refine le_trans ?_ (elementary_tail hf (fun _ h => (mem_powersetCard.mp h).imp_right
    (fun h => h.ge)) zero_le_one)
  refine sum_le_sum fun S hs => prod_le_prod ?_ ?_
  · exact fun i hi => mul_nonneg ha (hf i ((mem_powersetCard.mp hs).1 hi))
  exact fun i hi => mul_le_of_le_one_left (hf i ((mem_powersetCard.mp hs).1 hi)) ha'
set_option maxHeartbeats 1400000 in
theorem exp_product_error (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) :
    |avoid I f - exp (-(∑ p ∈ I, f p))| ≤ ∑ p ∈ I, (f p)^2 := by
  induction I using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i I hi ih =>
    have hh := hf i (mem_insert_self ..)
    have ht : ∀ p ∈ I, f p ∈ Set.Icc 0 1 := fun _ h => hf _ (mem_insert_of_mem h)
    have ha := ih ht
    have hm : |1 - f i - exp (-f i)| ≤ (f i)^2 := by
      rw [abs_of_nonpos (by linarith only [add_one_le_exp (-f i)])]
      have hs := add_one_le_exp (f i)
      have hl : exp (-f i) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hh.1)
      have hx := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hh.2)
      have he := mul_le_mul_of_nonneg_right hx (exp_pos (-f i)).le
      rw [mul_assoc (1-f i) (exp (f i)),← exp_add,add_neg_cancel,exp_zero,mul_one] at he
      nlinarith only [he, mul_le_mul_of_nonneg_right hl (sq_nonneg (f i))]
    have hb : exp (-(∑ p ∈ I, f p)) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg (fun _ h => (ht _ h).1)))
    rw [sum_insert hi,sum_insert hi,neg_add,exp_add,show avoid (insert i I) f =
      (1-f i)*avoid I f from prod_insert hi]
    rw [show (1-f i)*avoid I f - exp (-f i)*exp (-(∑ p ∈ I, f p)) =
      (1-f i-exp (-f i))*exp (-(∑ p ∈ I, f p)) +
      (1-f i)*(avoid I f-exp (-(∑ p ∈ I, f p))) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans hm
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hh.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1)).trans ha
end
section
variable {Ω : Type} [DecidableEq α] {I J : Finset α} {R₀ : Finset Ω} {f g : α → ℝ} {i₀ : α}
variable {w : Ω → ℝ} {data : Ω → α → ℝ} {N₀ : ℝ}
    {𝒟 : Finset (Finset α)}
def scale (a : ℝ) (f : α → ℝ) := fun p => a * f p
theorem poly_scale (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (a : ℝ) (R : Finset Ω) :
    (∑ x ∈ R, w x * poly D (scale a (data x))) - N * poly D (scale a f) =
      ∑ S ∈ D, a^S.card * ((∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p) := by
  simp only [poly,scale,Finset.prod_mul_distrib,prod_const,Finset.mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sub,Finset.mul_sum]
  have hh : ∑ x ∈ R, w x * (a^S.card * ∏ p ∈ S, data x p) =
    ∑ x ∈ R, a^S.card * (w x * ∏ p ∈ S, data x p) :=
      sum_congr rfl fun x _ => mul_left_comm ..
  rw [hh,mul_left_comm N]
def totalError (w : Ω → ℝ) (data : Ω → α → ℝ) (N : ℝ) (f : α → ℝ)
    (D : Finset (Finset α)) (R : Finset Ω) :=
  ∑ S ∈ D, |(∑ x ∈ R, w x * ∏ p ∈ S, data x p) - N * ∏ p ∈ S, f p|
theorem poly_error (ha : |a| ≤ 1) (hd : 𝒟 ⊆ chunks (k+1) I)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * poly 𝒟 (scale a (data x))) - N₀ * poly 𝒟 (scale a f)| ≤ ε := by
  rw [poly_scale]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => abs_nonneg _)).trans he))
  intro S _
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
theorem level_bound (hf : ∀ p ∈ I, 0 ≤ f p) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hn : 0 ≤ N₀) (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    ∑ x ∈ R₀, w x * level k I (scale a (data x)) ≤
      N₀ * exp (exp 1 * ∑ i ∈ I, f i - k) + ε := by
  have hc : I.powersetCard k ⊆ chunks (k+1) I := by
    intro S hs
    exact mem_chunks.mpr ((mem_powersetCard.mp hs).imp_right fun h => by omega)
  have hb := (le_abs_self _).trans (poly_error (by rwa [abs_of_nonneg ha]) hc he)
  have hl : level k I (scale a f) ≤ exp (exp 1 * ∑ i ∈ I, f i - k) := by
    have hh := level_scaled (k := k) hf ha ha'
    rw [mul_one] at hh
    exact hh
  have ht := mul_le_mul_of_nonneg_left hl hn
  unfold level at ht ⊢
  linarith only [ht,hb]
theorem scale_range (hf : ∀ p ∈ I, f p ∈ Set.Icc 0 1) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ p ∈ I, scale a f p ∈ Set.Icc 0 1 := by
  intro p hp
  have h := hf _ hp
  exact ⟨mul_nonneg ha h.1,mul_le_one₀ ha' h.1 h.2⟩
theorem approx_error (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : totalError w data N₀ f (chunks (k+1) I) R₀ ≤ ε) :
    |(∑ x ∈ R₀, w x * approx k I (scale a (data x))) - N₀ * approx k I (scale a f)| ≤ ε := by
  have hc : chunks k I ⊆ chunks (k+1) I := fun _ hs =>
    mem_chunks.mpr ((mem_chunks.mp hs).imp_right fun h => by omega)
  have hs (g : α → ℝ) : -scale a g = scale (-a) g := by funext p; simp [scale]
  simp only [approx,hs]
  exact poly_error (by rwa [abs_neg,abs_of_nonneg ha]) hc he
end
end Bonferroni
end
section
variable {P' Q' : Finset ℂ} {ω ε : ℝ}
variable {𝒯 : Finset (Finset (Place F.K))}
open Bonferroni
variable {𝒜 𝓑 : Finset (Finset (Place F.K))} {I J : Finset (Place F.K)}
def chance (p : Place L₀) := (primeSize p)⁻¹
def volume (I : Finset (Place L₀)) := ∑ p ∈ I, chance p
theorem chance_pos (p : Place L₀) : 0 < chance p := inv_pos.mpr (primeSize_pos _)
theorem chance_range (p : Place L₀) : chance p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(chance_pos _).le,inv_le_one_of_one_le₀ (one_lt_primeSize _).le⟩
theorem volume_nonneg (I : Finset (Place L₀)) : 0 ≤ volume I :=
  sum_nonneg fun _ _ => (chance_pos _).le
-- PassingDensity
def passingRate (I : Finset (Place L₀)) := exp (-volume I)
structure Paired (F : StableField) (I : Finset (Place F.K)) : Prop where
  stable : ∀ p ∈ I, F.mirror.act p ∈ I
  moved : ∀ p ∈ I, F.mirror.act p ≠ p
structure Half (F : StableField) (J I : Finset (Place F.K)) : Prop where
  separate : Disjoint I (I.image F.mirror.act)
  full : J = I ∪ I.image F.mirror.act
theorem Half.sub (h : Half F J I) : I ⊆ J := h.full ▸ subset_union_left
theorem Half.other (h : Half F J I) (hp : p₀ ∈ J) (hn : p₀ ∉ I) : F.mirror.act p₀ ∈ I := by
  rw [h.full] at hp
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ((mem_union.mp hp).resolve_left hn)
  rwa [F.mirror.inv]
theorem volume_mirror (F : StableField) (I : Finset (Place F.K)) :
    volume (I.image F.mirror.act) = volume I := by
  rw [volume,sum_image F.mirror.inv.injective.injOn]
  exact sum_congr rfl fun _ _ => by rw [chance,F.mirror.size];rfl
theorem Half.balance (h : Half F J I) : volume J = 2*volume I := by
  rw [h.full,volume,sum_union h.separate]
  change volume I + volume (I.image F.mirror.act) = _
  rw [volume_mirror,two_mul]
def passes (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ I, ¬ agrees F s p
def survivors (F : StableField) (I : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (passes F I)
theorem survives_iff : s ∈ survivors F I D ↔ s ∈ D ∧ passes F I s := mem_filter
-- ChosenSide
set_option maxHeartbeats 1400000 in
theorem Paired.take_out (h : Paired F I) (hp : p₀ ∈ I) :
    ∃ J : Finset (Place F.K), Paired F J ∧ p₀ ∉ J ∧ F.mirror.act p₀ ∉ J ∧
       I = insert p₀ (insert (F.mirror.act p₀) J) ∧ J.card < I.card := by
  let J := I \ {p₀,F.mirror.act p₀}
  have hx : ∀ p ∈ J, p ∈ I ∧ p ≠ p₀ ∧ p ≠ F.mirror.act p₀ := by
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    exact ⟨ht,fun he => hn (mem_insert.mpr (.inl he)),
      fun he => hn (mem_insert.mpr (.inr (mem_singleton.mpr he)))⟩
  have hk : p₀ ∉ J := fun h => (hx _ h).2.1 rfl
  have hl : F.mirror.act p₀ ∉ J := fun h => (hx _ h).2.2 rfl
  refine ⟨J,⟨?_,fun _ ht => h.moved _ (hx _ ht).1⟩,hk,hl,?_,?_⟩
  · intro p ht
    obtain ⟨ht,h₁,h₂⟩ := hx _ ht
    refine mem_sdiff.mpr ⟨h.stable _ ht,fun he => ?_⟩
    rcases mem_insert.mp he with he|he
    · exact h₂ ((F.mirror.inv p).symm.trans (congrArg _ he))
    exact h₁ (F.mirror.inv.injective (mem_singleton.mp he))
  · have hs : {p₀,F.mirror.act p₀} ⊆ I :=
      insert_subset hp (singleton_subset_iff.mpr (h.stable _ hp))
    exact (union_sdiff_of_subset hs).symm.trans (by rw [insert_union,singleton_union])
  exact card_lt_card ⟨sdiff_subset,fun he => hk (he hp)⟩
theorem Half.extend (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert p₀ I) := by
  constructor
  · have hs : I.image F.mirror.act ⊆ J := h.full ▸ subset_union_right
    rw [image_insert,disjoint_insert_left,disjoint_insert_right]
    exact ⟨fun hp => (mem_insert.mp hp).elim hne.symm (fun hh => hn (hs hh)),
      fun hp => hq (h.sub hp),h.separate⟩
  rw [image_insert,h.full]
  ext p
  simp only [mem_insert,mem_union]
  tauto
theorem Half.extend' (h : Half F J I)
    (hn : p₀ ∉ J) (hq : F.mirror.act p₀ ∉ J) (hne : F.mirror.act p₀ ≠ p₀) :
    Half F (insert p₀ (insert (F.mirror.act p₀) J)) (insert (F.mirror.act p₀) I) := by
  have hh := h.extend hq (by rwa [F.mirror.inv]) (by rw [F.mirror.inv];exact hne.symm)
  rwa [F.mirror.inv,insert_comm] at hh
def missing (F : StableField) (p : Place F.K) (D : Finset Segment) :=
  D.filter fun s => ¬ agrees F s p
theorem choose_first (F : StableField) (I : Finset (Place F.K)) (p : Place F.K)
    (D : Finset Segment) :
    survivors F (insert p I) D = survivors F I (missing F p D) := by
  apply Finset.ext
  intro s
  simp only [survives_iff,passes,forall_mem_insert,missing,mem_filter]
  tauto
def halfWeight (F : StableField) (I : Finset (Place F.K)) (s : Segment) :=
  (1/2:ℝ)^(markedAt F I s).card
theorem half_insert (h : p₀ ∉ I) :
    halfWeight F (insert p₀ I) s =
      if agrees F s p₀ then halfWeight F I s / 2 else halfWeight F I s := by
  unfold halfWeight markedAt
  rw [filter_insert]
  have hn : p₀ ∉ I.filter (agrees F s) := fun hp => h (mem_filter.mp hp).1
  split
  · rw [card_insert_of_notMem hn,pow_succ]; ring
  rfl
theorem avoid_mid (hp : p₀ ∉ I) (hq : q₀ ∉ I) (hne : q₀ ≠ p₀) (D : Finset Segment) :
    (∑ s ∈ missing F p₀ D, halfWeight F I s) + (∑ s ∈ missing F q₀ D, halfWeight F I s) ≤
      2 * ∑ s ∈ D, halfWeight F (insert p₀ (insert q₀ I)) s := by
  have hn : p₀ ∉ insert q₀ I := by simp [hp,hne.symm]
  rw [missing,missing,sum_filter,sum_filter,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [half_insert hn,half_insert hq]
  have ht : 0 ≤ halfWeight F I s := by unfold halfWeight; positivity
  split_ifs <;> linarith
set_option maxHeartbeats 1400000 in
theorem choose_avoidance (h : Paired F I) (D : Finset Segment) :
    ∃ J, Half F I J ∧ ((survivors F J D).card:ℝ) ≤ ∑ s ∈ D, halfWeight F I s := by
  induction I using Finset.strongInductionOn generalizing D with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · exact ⟨∅,⟨by simp,by simp⟩,by simp [survivors,halfWeight,markedAt]; exact card_filter_le ..⟩
    obtain ⟨K,hk,hn,hq,he,hl⟩ := h.take_out hp
    have ht : K ⊂ I := ssubset_iff_of_subset (by rw [he]; intro x hx; simp [hx]) |>.mpr
      ⟨p,hp,hn⟩
    have hm := avoid_mid hn hq (h.moved _ hp) D
    rw [← he] at hm
    obtain ⟨J,hj,hj'⟩ := ih K ht hk (missing F p D)
    obtain ⟨J',ha,ha'⟩ := ih K ht hk (missing F (F.mirror.act p) D)
    rcases le_total ((survivors F J (missing F p D)).card:ℝ)
        (survivors F J' (missing F (F.mirror.act p) D)).card with hy|hy
    · refine ⟨insert p J,he.symm ▸ hj.extend hn hq (h.moved _ hp),?_⟩
      rw [choose_first]; linarith only [hm,hj',ha',hy]
    refine ⟨insert (F.mirror.act p) J',he.symm ▸ ha.extend' hn hq (h.moved _ hp),?_⟩
    rw [choose_first]; linarith only [hm,hj',ha',hy]
-- FirstBox
theorem conj_fixed (hr : bar F = 1) (hx : x ∈ F.K) : conj x = x :=
  congrArg (fun z : F.K => (z:ℂ)) (DFunLike.congr_fun hr (⟨x,hx⟩ : F.K))
theorem real_distances (hr : bar F = 1) (hu : ∀ x ∈ P, x ∈ F.K) (hp : P.Nonempty) :
    P.card ≤ distinctDistances P + 1 := by
  obtain ⟨x,hx,hm⟩ := exists_min_image P Complex.re hp
  have hs : P ⊆ insert x ((distanceSet P).image fun d : ℝ => x+(d:ℂ)) := by
    intro y hy
    by_cases h : y = x
    · exact mem_insert.mpr (.inl h)
    refine mem_insert.mpr (.inr (mem_image.mpr ⟨dist y x,
      mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨hy,hx,h⟩,rfl⟩,?_⟩))
    have hh := conj_fixed hr (F.K.sub_mem (hu _ hy) (hu _ hx))
    obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp hh
    have ht : 0 ≤ r := by
      rw [← Complex.ofReal_re r,← hr,Complex.sub_re]
      exact sub_nonneg.mpr (hm _ hy)
    rw [dist_eq_norm,hr,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,← hr,add_sub_cancel]
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le _))
theorem nonreal_of_few :
    ∀ᶠ n in atTop, ∀ (P : Finset ℂ), P.card = n → ratio P ≤ 1 →
      ∀ F : StableField, (∀ x ∈ P, x ∈ F.K) → Nonreal F := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 16),eventually_ge_atTop 4]
    with n hx hn P he hp F hf
  subst n
  have h₁ : (4:ℝ) ≤ P.card := by exact_mod_cast hn
  have h₂ : 4 ≤ √(L P.card) := le_sqrt_of_sq_le (by norm_num;exact hx)
  have h₃ := (ratio_le_iff (by omega : 1 ≤ P.card) 1).mp hp
  rw [one_mul,le_div_iff₀ (by linarith : 0 < √(L P.card))] at h₃
  intro hr
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (real_distances hr hf (card_pos.mp (by omega)))
  rw [Nat.cast_add,Nat.cast_one] at h₄
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (distinctDistances P)),
    h₁,h₃,h₄]
end
end Initial
end
section
open Erdos89.Spatial
variable {α ι₀ : Type} {A₀ : AddSubgroup ℂ} {Q₀ : Finset ι₀}
    {Ξ Ψ : ℂ → ℂ} {c₀ : ℂ} {W₀ : ι₀ → ℝ} {f₀ : ι₀ → ℂ → ℂ}
open Descent Erdos89.FinitePlace
variable {p₀ q₀ : Place F.K} {v₀ w₀ : 𝓞 F.K} {I₀ : NZ F.K}
    {T₀ S₀ : Finset (Place F.K)}
namespace Wide
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
-- BoxSpectrum
theorem floor_error (q : ℚ) : ‖(q:ℂ) - ↑⌊q⌋‖ ≤ 1 := by
  rw [show (q:ℂ) - ↑⌊q⌋ = ↑(q - ↑⌊q⌋ : ℚ) by push_cast; rfl, Complex.norm_ratCast]
  exact_mod_cast (abs_le.mpr ⟨by linarith [Int.floor_le q],
    by linarith [Int.lt_floor_add_one q]⟩ : |q - ↑⌊q⌋| ≤ 1)
set_option maxHeartbeats 1400000 in
theorem rounded (B₁ : Frame F a) (hv : v₀ ≠ 0) (hb : v₀ ∈ Lattice.box F.K H)
    (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (F.degree * exp a * H), v₀ ∣ x₀ - y₀ := by
  let q := B₁.basis.repr ((x₀:F.K) / (v₀:F.K))
  let y := ∑ i : Idx F, (⌊q i⌋ : 𝓞 F.K) * B₁.v i
  refine ⟨x₀ - v₀ * y, mem_box.mpr fun σ => ?_,by rw [sub_sub_cancel]; exact dvd_mul_right _ _⟩
  have hn : (v₀:F.K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hv
  have hq : ∑ i, (q i:ℂ) * emb σ (B₁.v i) = emb σ x₀ / emb σ v₀ := by
    have hr (x : ℚ) : σ (algebraMap ℚ F.K x) = ↑x := by
      simpa only [Rat.cast_id, RingHom.comp_apply] using map_ratCast (σ.comp (algebraMap ℚ F.K)) x
    have h := congrArg σ (B₁.basis.sum_repr ((x₀:F.K) / (v₀:F.K)))
    simp only [map_sum, Algebra.smul_def, map_mul, map_div₀, ← B₁.agrees, hr] at h
    exact h
  have hy : emb σ (x₀ - v₀*y) =
      (∑ i, ((q i:ℂ) - ↑⌊q i⌋) * emb σ (B₁.v i)) * emb σ v₀ := by
    simp only [y,map_sub,map_mul,map_sum,map_intCast,sub_mul,sum_sub_distrib,hq]
    rw [div_mul_cancel₀ _ (show emb σ v₀ ≠ 0 from (map_ne_zero σ).mpr hn)]
    ring
  rw [hy,norm_mul]
  refine mul_le_mul ?_ (mem_box.mp hb σ) (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Idx F, exp a)
  · apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact (mul_le_mul (floor_error _) (mem_box.mp (B₁.size i) σ)
      (norm_nonneg _) zero_le_one).trans (one_mul _).le
  · simp [Idx]
structure Span (F : StableField) (M₀ Λ : ℝ) : Prop where
  min : 100 ≤ M₀
  disc : delta F.K ≤ M₀
  dim : (F.degree:ℝ) ≤ M₀
  wide : 10000*M₀^4 ≤ Λ
def stretch (F : StableField) (Λ : ℝ) := Λ / F.degree
def radius (F : StableField) (M₀ Λ : ℝ) := exp (M₀ + stretch F Λ)
def reach (F : StableField) (Λ : ℝ) := exp (stretch F Λ / 4)
theorem dim_one (F : StableField) : 1 ≤ (F.degree:ℝ) := by
  exact_mod_cast (show 1 ≤ F.degree from F.degree_pos)
theorem stretch_dim (F : StableField) (Λ : ℝ) : stretch F Λ * F.degree = Λ :=
  div_mul_cancel₀ Λ (Nat.cast_ne_zero.mpr F.degree_pos.ne')
namespace Span
section
variable (env : Span F M₀ Λ)
include env
theorem pos : 0 < M₀ := by linarith [env.min]
theorem long : 10000*M₀^3 ≤ stretch F Λ := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr F.degree_pos)).mpr
  exact (mul_le_mul_of_nonneg_left env.dim (by have := env.pos; positivity :
    0 ≤ 10000*M₀^3)).trans (by linarith only [env.wide])
theorem square : 10000*M₀^2 ≤ stretch F Λ := by
  nlinarith [mul_nonneg (sq_nonneg M₀) (show 0 ≤ M₀-1 by linarith [env.min]),env.long]
theorem enough : 10000*M₀ ≤ stretch F Λ := by nlinarith [env.square,env.min]
theorem covered : 10000*M₀^2 ≤ Λ := by
  nlinarith [env.square,stretch_dim F Λ,dim_one F,env.enough,env.pos]
theorem large : 1000000 ≤ Λ := by nlinarith [env.covered,env.min]
set_option maxHeartbeats 1400000 in
theorem small_reps (hi : I ≠ 0) (hl : logN I ≤ Λ/8) (x₀ : 𝓞 F.K) :
    ∃ y₀ ∈ Lattice.box F.K (reach F Λ), x₀ - y₀ ∈ I := by
  let r := stretch F Λ
  have ds : deg F.K = (F.degree:ℝ) := rfl
  have hs : logN I + delta F.K/2 + 2*deg F.K ≤
      ∑ w : InfinitePlace F.K, (w.mult:ℝ)*(r/6) := by
    rw [← sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    change _ ≤ deg F.K*(stretch F Λ/6)
    rw [ds]
    nlinarith [env.dim, env.disc, env.covered, env.min, stretch_dim F Λ]
  obtain ⟨v,hv,hv',h⟩ := small_point hi _ hs
  obtain ⟨B⟩ := PrimeMass.frame env.disc
  obtain ⟨y,hy,hd⟩ := rounded B hv' ((mem_box (R := exp (r/6))).mpr
    (fun σ => h (InfinitePlace.mk σ))) x₀
  refine ⟨y,mem_box.mpr fun σ => (mem_box.mp hy σ).trans ?_, Ideal.mem_of_dvd _ hd hv⟩
  calc
    _ ≤ exp M₀ * exp (PrimeMass.height F M₀) * exp (r/6) := by
      gcongr
      linarith [env.dim, add_one_le_exp M₀]
    _ ≤ reach F Λ := by
      rw [← exp_add,← exp_add,reach,exp_le_exp]
      unfold r PrimeMass.height
      nlinarith [env.min,env.dim,env.square]
end
end Span
abbrev Frequency (F : StableField) := AddChar (𝓞 F.K) ℂ
def periodic (I : Ideal (𝓞 F.K)) (χ : Frequency F) : Prop := ∀ x ∈ I, χ x = 1
def extend (I₀ : NZ F.K) (χ : AddChar (Residues I₀) ℂ) : Frequency F :=
  χ.compAddMonoidHom (Ideal.Quotient.mk I₀.val).toAddMonoidHom
def spectrum (I₀ : NZ F.K) : Finset (Frequency F) :=
  univ.image (extend I₀)
def wave (χ : Frequency F) (z : ℂ) := χ (reprZ F z)
theorem nz (I₀ : NZ F.K) : I₀.val ≠ 0 := nonZeroDivisors.ne_zero I₀.property
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}
theorem periodic.mono (h : periodic I χ) (hk : J ≤ I) : periodic J χ :=
  fun x hx => h x (hk hx)
theorem periodic.sup (h : periodic I χ) (h' : periodic J χ) : periodic (I ⊔ J) χ := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [AddChar.map_add_eq_mul,h a ha,h' b hb,one_mul]
theorem periodic.eq (h : periodic I χ) (hv : v₀ - w₀ ∈ I) : χ v₀ = χ w₀ := by
  calc
    _ = χ (v₀ - w₀ + w₀) := by rw [sub_add_cancel]
    _ = _ := by rw [AddChar.map_add_eq_mul,h _ hv,one_mul]
theorem ext_apply (I₀ : NZ F.K) (f : AddChar (Residues I₀) ℂ) (v : 𝓞 F.K) :
    extend I₀ f v = f (Ideal.Quotient.mk I₀.val v) := rfl
theorem ext_inj (I₀ : NZ F.K) : Function.Injective (extend I₀) := by
  intro f g h
  apply AddChar.ext
  intro x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (fun t : Frequency F => t v) h
theorem mem_spectrum : χ ∈ spectrum I₀ ↔ periodic I₀.val χ := by
  constructor
  · intro h
    obtain ⟨f,_,rfl⟩ := mem_image.mp h
    intro x hx
    rw [ext_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,AddChar.map_zero_eq_one]
  · intro h
    let ρ := Ideal.Quotient.mk I₀.val
    let s := Function.invFun ρ
    have hs (x : Residues I₀) : ρ (s x) = x :=
      Function.rightInverse_invFun Ideal.Quotient.mk_surjective x
    have e (v : 𝓞 F.K) : χ (s (ρ v)) = χ v :=
      h.eq (Ideal.Quotient.eq.mp (hs _))
    let f : AddChar (Residues I₀) ℂ :=
      { toFun := fun z => χ (s z)
        map_zero_eq_one' := by rw [← map_zero ρ,e,AddChar.map_zero_eq_one]
        map_add_eq_mul' := by
          intro a b
          conv_lhs => rw [← hs a,← hs b,← map_add,e,AddChar.map_add_eq_mul] }
    exact mem_image.mpr ⟨f,mem_univ _,AddChar.ext _ _ e⟩
theorem spectrum_phase (h : χ ∈ spectrum I₀) : Phase (integral F) (wave χ) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp h
  exact (admits_residue I₀).phase f
theorem fourier (I₀ : NZ F.K) (v w : 𝓞 F.K) :
    ∑ χ ∈ spectrum I₀, χ v * conj (χ w) =
      if v - w ∈ I₀.val then (sizeI I₀:ℂ) else 0 := by
  rw [spectrum,sum_image (ext_inj _).injOn]
  simp only [ext_apply]
  rw [full_orth,res_q,Ideal.Quotient.eq]
def Short (Λ : ℝ) (χ : Frequency F) : Prop :=
  ∃ I₀ : NZ F.K, logN I₀.val ≤ Λ/16 ∧ χ ∈ spectrum I₀
theorem Short.phase (h : Short Λ χ) : Phase (integral F) (wave χ) := by
  obtain ⟨_,_,hm⟩ := h
  exact spectrum_phase hm
theorem periodic.div (h : periodic I χ) (h' : periodic J ψ) :
    periodic (I*J) (χ/ψ) := by
  intro x hx
  rw [AddChar.div_apply,h _ (Ideal.mul_le_left hx),
    h' _ (J.neg_mem (Ideal.mul_le_right hx)),mul_one]
theorem at_eval (χ : Frequency F) (x : 𝓞 F.K) : wave χ (F.evalC x) = χ x := by
  rw [wave,rep_eval]
theorem eval_in (F : StableField) (x : 𝓞 F.K) : F.evalC x ∈ integral F := ⟨x,rfl⟩
theorem sub_wave (h : Phase (integral F) (wave ψ)) (χ : Frequency F) (x : ℂ) :
    wave (χ/ψ) x = wave χ x * conj (wave ψ x) := by
  have hm := h.neg (eval_in F (reprZ F x))
  rw [← map_neg, at_eval, at_eval] at hm
  exact congrArg (fun z => χ (reprZ F x)*z) hm
theorem far {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {f : AddChar Γ ℂ} (hf : f ≠ 1) :
    ∃ x, 1 ≤ ‖f x - 1‖ := by
  by_contra! h
  have hh := (norm_sum_le (univ : Finset Γ) (fun x => f x - 1)).trans_lt
    (sum_lt_sum_of_nonempty univ_nonempty (fun x _ => h x))
  simpa [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one hf] using hh
set_option maxHeartbeats 1400000 in
theorem Short.apart (env : Span F M₀ Λ) (h : Short Λ χ) (h' : Short Λ ψ) (hne : χ ≠ ψ) :
    Phase (integral F) (wave (χ/ψ)) ∧
    ∃ z ∈ Lattice.box F.K (reach F Λ), 1 ≤ ‖wave (χ/ψ) (F.evalC z) - 1‖ := by
  obtain ⟨I,hi,hm⟩ := h
  obtain ⟨J,hj,hn⟩ := h'
  have hc : χ/ψ ∈ spectrum (I*J) :=
    mem_spectrum.mpr ((mem_spectrum.mp hm).div (mem_spectrum.mp hn))
  refine ⟨spectrum_phase hc,?_⟩
  obtain ⟨f,_,hf⟩ := mem_image.mp hc
  have hfn : f ≠ 1 := by
    intro h
    apply hne
    apply div_eq_one.mp
    rw [← hf,h]
    exact AddChar.ext _ _ (fun x => rfl)
  obtain ⟨x,hx⟩ := far hfn
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hs : logN (I*J).val ≤ Λ/8 := by
    change logN (I.val*J.val) ≤ _
    rw [logN_mul (nz I) (nz J)]
    linarith
  obtain ⟨z,hz,hz'⟩ := env.small_reps (nz (I*J)) hs v
  refine ⟨z,hz,?_⟩
  rw [at_eval,← (mem_spectrum.mp hc).eq hz',← hf,ext_apply]
  exact hx
def cube (F : StableField) (H : ℝ) := (Lattice.box F.K H).image F.evalC
theorem mem_cube : x ∈ cube F H ↔ Whole F x H := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact ⟨(show IsIntegral ℤ (v:F.K) from v.property).map F.K.subtype.toIntAlgHom, v,rfl, mem_box.mp hv⟩
  · intro h
    exact mem_image.mpr ⟨_,reprZ_box h,eval_rep (whole_in h)⟩
theorem cube_zero (F : StableField) (h : 0 ≤ H) : 0 ∈ cube F H := by
  exact mem_image.mpr ⟨0,mem_box.mpr (by simpa),map_zero _⟩
theorem cube_in : ∀ x ∈ cube F H, x ∈ integral F :=
  fun _ hx => whole_in (mem_cube.mp hx)
theorem cube_card (F : StableField) (h : 0 ≤ H) :
    ((cube F H).card:ℝ) ≤ (2*H+1)^F.degree := by
  rw [cube,card_image_of_injective _ F.evalC_injective]
  exact card_box _ h
theorem in_cube {J : ℝ} (h : U ⊆ cube F H) (hn : (n:ℝ) * H ≤ J) :
    n • U ⊆ cube F J :=
  fun _ hx => mem_cube.mpr ((Whole.nsmul (fun _ hu => mem_cube.mp (h hu)) hx).mono hn)
namespace Span
def bill (M₀ Λ : ℝ) := exp (Λ + 2*M₀^2)
section
variable (env : Span F M₀ Λ)
include env
theorem rpos : 1000000 ≤ stretch F Λ := by linarith [env.enough,env.min]
theorem basis_card (h : P ⊆ cube F (radius F M₀ Λ)) :
    (P.card:ℝ) ≤ bill M₀ Λ := by
  have hh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  apply (cube_card F hh).trans
  have hc : 2*radius F M₀ Λ + 1 ≤ exp (2*M₀+stretch F Λ) := by
    rw [radius,show 2*M₀+stretch F Λ = M₀ + (M₀+stretch F Λ) by ring, exp_add M₀ (M₀+stretch F Λ)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp M₀,env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,bill,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]
set_option maxHeartbeats 1400000 in
theorem shift_card (h : P ⊆ cube F (radius F M₀ Λ)) (hb : B ⊆ cube F (exp (stretch F Λ))) :
    ((P - (16*F.degree) • B).card:ℝ) ≤ exp (Λ+3*M₀^2) := by
  let r := stretch F Λ
  have eh : 0 ≤ radius F M₀ Λ := (exp_pos _).le
  have eb : exp r * (16 * (F.degree:ℝ)) ≤ radius F M₀ Λ := by
    rw [radius,add_comm,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hh := add_one_le_exp (M₀/2)
    rw [show M₀ = M₀/2 + M₀/2 by ring,exp_add]
    nlinarith [env.min,env.dim]
  have hi : P - (16*F.degree) • B ⊆ cube F (2*radius F M₀ Λ) := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sub.mp hx
    apply mem_cube.mpr
    refine ((mem_cube.mp (h hy)).sub (Whole.nsmul (fun _ hx => mem_cube.mp (hb hx)) hz)).mono ?_
    push_cast
    change _ + 16 * (F.degree:ℝ) * exp r ≤ _
    linarith
  apply (Nat.cast_le.mpr (card_le_card hi)).trans
  apply (cube_card F (show 0 ≤ 2*radius F M₀ Λ by positivity)).trans
  have hc : 2*(2*radius F M₀ Λ)+1 ≤ exp (3*M₀+stretch F Λ) := by
    rw [radius,show 3*M₀+stretch F Λ = 2*M₀ + (M₀+stretch F Λ) by ring,exp_add (2*M₀)]
    have h1 : 1 ≤ exp (M₀+stretch F Λ) := one_le_exp_iff.mpr (by linarith [env.min,env.rpos])
    nlinarith [add_one_le_exp (2*M₀),env.min]
  refine (pow_le_pow_left₀ (by positivity) hc F.degree).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [env.dim,env.min,stretch_dim F Λ]
end
end Span
theorem slow_step {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/4)
    (h : ((n • U).card:ℝ) < exp (n*a)) :
    ∃ k < n, 2*(((k • U+U).card:ℝ) - (k • U).card) ≤ 4*a*(k • U).card := by
  have e : exp a ≤ 1+2*a := (exp_bound_div_one_sub_of_interval ha.le
    (by linarith)).trans ((div_le_iff₀ (by linarith : 0 < 1-a)).mpr (by nlinarith))
  by_contra! hn
  suffices hh : ∀ i ≤ n, exp (i*a) ≤ ((i • U).card:ℝ) from (not_le.mpr h) (hh n le_rfl)
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < n := hi
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,add_smul,one_smul]
    refine (mul_le_mul (ih hi'.le) e (exp_pos _).le (Nat.cast_nonneg _)).trans ?_
    linarith [hn i hi']
namespace Span
section
variable (env : Span F M₀ Λ)
include env
set_option maxHeartbeats 1400000 in
theorem cushion :
    ∃ B ⊆ cube F (exp (stretch F Λ)), B.Nonempty ∧
      2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card := by
  let r := stretch F Λ
  let U := cube F (reach F Λ)
  let n := ⌈16*Λ * exp (r/8)⌉₊
  let a := exp (-(r/8))/4
  have hr : 1000000 ≤ r := env.rpos
  have hr' : 10000*(F.degree:ℝ) ≤ r := by unfold r; linarith [env.enough,env.dim]
  have hr2 : r*F.degree = Λ := stretch_dim F Λ
  have hn : (n:ℝ) * reach F Λ ≤ exp r := by
    have hl : 0 < Λ := by linarith [env.large]
    have h1 : (n:ℝ) ≤ (16*Λ+1)*exp (r/8) := by
      exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*Λ * exp (r/8))).le.trans
        (by linarith [add_one_le_exp (r/8)])
    have h2 : 16*Λ+1 ≤ exp (r/2) := by
      rw [show r/2 = r/4 + r/4 by ring,exp_add]
      nlinarith [add_one_le_exp (r/4)]
    unfold reach
    change (n:ℝ) * exp (r/4) ≤ _
    refine (mul_le_mul_of_nonneg_right (h1.trans
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have small (k : ℕ) (h : k ≤ n) : k • U ⊆ cube F (exp r) :=
    in_cube (Subset.refl _) ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
      (exp_pos _).le).trans hn)
  have hh : (n:ℝ)*a ≥ 4*Λ := by
    calc
      _ ≥ (16*Λ * exp (r/8))*a :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by unfold a; positivity)
      _ = 4*Λ := by rw [show a = (exp (r/8))⁻¹/4 by unfold a; rw [exp_neg]]; field_simp; ring
  have hw : ((n • U).card:ℝ) < exp (n*a) := by
    have sub : n • U ⊆ cube F (radius F M₀ Λ) := fun x hx => mem_cube.mpr
      ((mem_cube.mp (small n le_rfl hx)).mono (exp_le_exp.mpr (by unfold r; linarith [env.min])))
    apply (env.basis_card sub).trans_lt
    rw [bill,exp_lt_exp]
    linarith [env.covered,env.large]
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1/4 := by
    unfold a
    gcongr
    exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨k,hk,h⟩ := slow_step ha hb hw
  exact ⟨k • U, small k hk.le,
    ⟨0,Finset.zero_mem_nsmul (cube_zero F (exp_pos _).le)⟩,
    by rw [show exp (-(stretch F Λ/8)) = 4*a by unfold a r; ring]; exact h⟩
theorem decorrelate (hb : B ⊆ cube F (exp (stretch F Λ))) (hn : B.Nonempty)
    (hm : 2*(((B + cube F (reach F Λ)).card:ℝ) - B.card) ≤ exp (-(stretch F Λ/8))*B.card)
    (h : Short Λ χ) (h' : Short Λ ψ) (he : χ ≠ ψ) :
    (‖corr B (wave χ) (wave ψ)‖ / B.card)^(16*F.degree) ≤ exp (-2*Λ) := by
  obtain ⟨ha,z,hz,hf⟩ := h.apart env h' he
  have ht := phase_move ha (fun x hx => cube_in x (hb hx))
    (cube_zero F (exp_pos _).le) (mem_image_of_mem F.evalC hz) (eval_in F z)
  have hc : corr B (wave χ) (wave ψ) = ∑ x ∈ B, wave (χ/ψ) x :=
    sum_congr rfl (fun x _ => (sub_wave h'.phase χ x).symm)
  rw [hc]
  have hd : 0 < (B.card:ℝ) := Nat.cast_pos.mpr hn.card_pos
  have hl := (div_le_iff₀ hd).mpr ((le_mul_of_one_le_left (norm_nonneg _)
    hf).trans (ht.trans hm))
  apply (pow_le_pow_left₀ (by positivity) hl _).trans
  rw [← exp_nat_mul,exp_le_exp]
  push_cast
  linarith [stretch_dim F Λ]
set_option maxHeartbeats 1400000 in
theorem test_box (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ))) := by
  obtain ⟨B,hb,hn,hm⟩ := env.cushion
  have h : Tested B 𝒳 (fun _ => 1) wave (16*F.degree) (1+𝒳.card*exp (-2*Λ)) := by
    intro χ hχ
    apply le_trans (b := ∑ ψ ∈ 𝒳, ((if χ = ψ then (1:ℝ) else 0) + exp (-2*Λ)))
    · apply sum_le_sum
      intro ψ hψ
      rw [one_mul]
      split
      · exact (pow_le_one₀ (overlap_nonneg B _ _)
          (overlap_le (hs χ hχ).phase (hs ψ hψ).phase B)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
      · rename_i he
        rw [zero_add]
        exact env.decorrelate hb hn hm (hs χ hχ) (hs ψ hψ) he
    · rw [sum_add_distrib,sum_ite_eq_of_mem _ _ (fun _ => (1:ℝ)) hχ,sum_const,nsmul_eq_mul]
  intro f
  apply (h.lift (fun _ _ => zero_le_one) (fun χ hχ => (hs χ hχ).phase)
    hn (fun x hx => cube_in x (hb hx)) cube_in f).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (env.shift_card (Subset.refl _) hb) (by positivity))
    (Energy.nonneg (fun _ _ => zero_le_one) _)
set_option maxHeartbeats 1400000 in
theorem synthesis (hs : ∀ χ ∈ 𝒳, Short Λ χ) :
    Synthesis (cube F (radius F M₀ Λ)) 𝒳 (fun _ => 1) wave
      (exp (Λ+4*M₀^2)) := by
  have h := env.test_box hs
  have h0 := h.dual (fun _ _ => zero_le_one) (by positivity)
    (singleton_subset_iff.mpr (cube_zero F (exp_pos _).le)) (fun _ => 1)
  have h1 : ∀ χ ∈ 𝒳, wave χ 0 = 1 := fun χ hχ => (hs χ hχ).phase.zero
  simp only [sum_singleton, one_mul, norm_one,one_pow,mul_one] at h0
  have hc : (𝒳.card:ℝ) ≤ exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) := by
    have h' : ∑ χ ∈ 𝒳, ‖wave χ 0‖ ^ 2 = ∑ _ ∈ 𝒳, (1:ℝ) :=
      sum_congr rfl (fun χ hχ => by rw [h1 χ hχ,norm_one,one_pow])
    rw [h'] at h0
    simpa using h0
  have hl : exp (Λ+3*M₀^2) * exp (-2*Λ) ≤ 1/2 := by
    rw [← exp_add, show Λ+3*M₀^2 + -2*Λ = -(Λ-3*M₀^2) by ring,exp_neg]
    rw [inv_eq_one_div]
    gcongr
    linarith [env.large,env.covered,add_one_le_exp (Λ-3*M₀^2)]
  have he : exp (Λ+3*M₀^2)*(1+𝒳.card*exp (-2*Λ)) ≤ exp (Λ+4*M₀^2) := by
    apply le_trans (b := exp (Λ+3*M₀^2)*2)
    · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) 𝒳.card)]
    · rw [show Λ+4*M₀^2 = (Λ+3*M₀^2)+M₀^2 by ring,exp_add (Λ+3*M₀^2)]
      gcongr
      nlinarith [add_one_le_exp (M₀^2),env.min]
  exact fun f => (h f).trans (mul_le_mul_of_nonneg_right he
    (Energy.nonneg (fun _ _ => zero_le_one) _))
theorem spectrum_bound (hs : ∀ χ ∈ 𝒳, Short Λ χ) (hu : U ⊆ cube F (radius F M₀ Λ))
    (d : ℂ → ℂ) :
    ∑ χ ∈ 𝒳, ‖∑ x ∈ U, d x * wave χ x‖ ^ 2 ≤ exp (Λ+4*M₀^2) * ∑ x ∈ U, ‖d x‖ ^ 2 := by
  simpa only [one_mul] using
    (env.synthesis hs).dual (fun _ _ => zero_le_one) (exp_pos _).le hu d
end
end Span
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}
variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}
-- UniformSamples
theorem other_prime (h : p₀ ∉ T₀) : IsCoprime p₀.asIdeal (factors T₀) := by
  apply IsCoprime.prod_right
  exact fun q hq => Ideal.isCoprime_iff_sup_eq.mpr
    (p₀.isMaximal.coprime_of_ne q.isMaximal
      (fun e => h (IsDedekindDomain.HeightOneSpectrum.ext e ▸ hq)))
theorem periodic.required (hm : periodic (I * factors S₀) χ) (h : ¬periodic I χ) :
    ∃ p ∈ S₀, ∀ T, periodic (I * factors T) χ → p ∈ T := by
  induction S₀ using Finset.induction_on with
  | empty => simp [factors] at hm; exact (h hm).elim
  | @insert p A hp ih =>
    by_cases hA : periodic (I*factors A) χ
    · obtain ⟨q,hq,hq'⟩ := ih hA
      exact ⟨q,mem_insert_of_mem hq,hq'⟩
    refine ⟨p,mem_insert_self _ _,fun T ht => ?_⟩
    by_contra hpt
    have e : p.asIdeal ⊔ factors T = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp (other_prime hpt)
    have h1 : periodic (I*factors A*p.asIdeal) χ := by
      rw [mul_assoc,mul_comm (factors A)]
      simpa only [factors,prod_insert hp] using hm
    have h2 : periodic (I*factors A*factors T) χ := by
      rw [mul_right_comm]
      exact ht.mono Ideal.mul_le_left
    have hh := h1.sup h2
    rw [← Ideal.mul_sup,e,Ideal.mul_top] at hh
    exact hA hh
def attachI (I₀ : NZ F.K) (T : Finset (Place F.K)) := I₀ * packet T 1
theorem attach_val (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (attachI I₀ T).val = I₀.val * factors T := by
  change I₀.val * (packet T 1).val = _
  simp only [packet_val,pow_one,factors]
theorem attach_log (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    logN (attachI I₀ T).val = logN I₀.val + price T := by
  change logN (I₀.val * (packet T 1).val) = _
  rw [logN_mul (nz _) (nz _),packet_log]
def prob (S₀ : Finset (Place L₀)) := ∏ p ∈ S₀, chance p
theorem prob_pos (T : Finset (Place L₀)) : 0 < prob T :=
  prod_pos (fun _ _ => chance_pos _)
theorem prob_union {T U : Finset (Place L₀)} (h : Disjoint T U) :
    prob (T ∪ U) = prob T * prob U := prod_union h
theorem prob_val (T : Finset (Place L₀)) : prob T = exp (-price T) := by
  simp only [prob,price,chance,exp_neg,exp_sum,prod_inv_distrib,exp_log (primeSize_pos _)]
theorem prob_powerset (T : Finset (Place L₀)) :
    ∑ S ∈ T.powerset, prob S ≤ exp (volume T) := by
  rw [volume,exp_sum]
  unfold prob
  rw [← prod_one_add]
  apply prod_le_prod (fun i _ => add_nonneg zero_le_one (chance_pos _).le)
  exact fun i _ => by linarith [add_one_le_exp (chance i)]
theorem attach_prob (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    (sizeI (attachI I₀ T))⁻¹ = (sizeI I₀)⁻¹ * prob T := by
  rw [attachI,sizeI_mul,packet_size,prob_val,exp_neg,mul_inv, Nat.cast_one,one_mul]
def novel (I₀ : NZ F.K) (T : Finset (Place F.K)) :=
  spectrum (attachI I₀ T) \ spectrum I₀
theorem novel_witness (h : χ ∈ novel I₀ S₀) :
    ∃ p ∈ S₀, ∀ T, χ ∈ novel I₀ T → p ∈ T := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp h
  rw [mem_spectrum,attach_val] at hm
  obtain ⟨p,hp,hh⟩ := hm.required (mt mem_spectrum.mpr hn)
  exact ⟨p,hp,fun T ht => hh T (by
    rw [← attach_val,← mem_spectrum]; exact (mem_sdiff.mp ht).1)⟩
theorem novel_short (h : χ ∈ novel I₀ S₀)
    (hl : logN I₀.val + price S₀ ≤ Λ/16) : Short Λ χ :=
  ⟨_,by rwa [attach_log],(mem_sdiff.mp h).1⟩
theorem p_cost (hp : Y ≤ log (primeSize p₀)) : chance p₀ ≤ exp (-Y) := by
  rw [chance,exp_neg]
  exact (inv_le_inv₀ (primeSize_pos _) (exp_pos _)).mpr ((le_log_iff_exp_le (primeSize_pos _)).mp hp)
theorem required_bound (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ T ∈ 𝒟, p₀ ∈ T) :
    ∑ T ∈ 𝒟, prob T ≤ chance p₀ * exp (volume S₀) := by
  let g := fun T : Finset (Place F.K) => T.erase p₀
  have h1 : Set.InjOn g (𝒟 : Set (Finset (Place F.K))) := by
    intro x hx y hy e
    have he := congrArg (insert p₀) e
    simpa only [g,insert_erase (hp x hx),insert_erase (hp y hy)] using he
  have h2 : 𝒟.image g ⊆ S₀.powerset := by
    intro _ ht
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp (h hT)))
  calc
    _ = chance p₀ * ∑ T ∈ 𝒟.image g, prob T := by
      rw [sum_image h1,mul_sum]
      exact sum_congr rfl (fun T hT => (mul_prod_erase T chance (hp T hT)).symm)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg h2 (fun T _ _ => (prob_pos T).le)).trans
        (prob_powerset S₀)) (chance_pos _).le
theorem novel_mass (h : 𝒟 ⊆ S₀.powerset)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p)) (hc : χ ∈ 𝒟.biUnion (novel I₀)) :
    ∑ T ∈ 𝒟 with χ ∈ novel I₀ T, prob T ≤ exp (volume S₀ - Y) := by
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hc
  obtain ⟨p,hp',hr⟩ := novel_witness ht
  have hy := p_cost (hp p (mem_powerset.mp (h hT) hp'))
  rw [sub_eq_neg_add,exp_add]
  exact (required_bound ((filter_subset _ _).trans h)
    (fun A hA => hr A (mem_filter.mp hA).2)).trans
    (mul_le_mul_of_nonneg_right hy (exp_pos _).le)
theorem reverse_sum {ι ι' : Type} (S : Finset ι) (t : ι → Finset ι')
    (a : ι → ℝ) (b : ι' → ℝ) :
    ∑ i ∈ S, a i * ∑ j ∈ t i, b j =
    ∑ j ∈ S.biUnion t, (∑ i ∈ S with j ∈ t i, a i) * b j := by
  simp only [sum_filter,mul_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := S.biUnion t)]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  have h : (S.biUnion t).filter (· ∈ t i) = t i := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨mem_biUnion.mpr ⟨i,hi,hj⟩,hj⟩⟩
  rw [h]
theorem summed_cost {f : Frequency F → ℝ} (hn : ∀ χ, 0 ≤ f χ)
    (hf : ∀ 𝒳, (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, f χ ≤ C)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, prob T * ∑ χ ∈ novel I₀ T, f χ ≤ exp (volume S₀ - Y) * C := by
  rw [reverse_sum]
  apply le_trans (b := exp (volume S₀ - Y) * ∑ χ ∈ 𝒟.biUnion (novel I₀), f χ)
  · rw [mul_sum]
    exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_right (novel_mass h hp hχ) (hn χ)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply hf
  intro χ hχ
  obtain ⟨T,hT,ht⟩ := mem_biUnion.mp hχ
  exact novel_short ht (hl T hT)
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}
variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}
variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}
def massAt (A : Finset α) (r : α → ℂ) (χ : Frequency F) : ℂ := ∑ x ∈ A, wave χ (r x)
def billAt (A : Finset α) (r : α → ℂ) (B : Finset ι₀) (t : ι₀ → ℂ) (χ : Frequency F) :=
  ‖massAt A r χ‖ * ‖massAt B t χ‖
def SumBound (F : StableField) (Λ C : ℝ) (A : Finset α) (r : α → ℂ) (B : Finset ι₀)
    (t : ι₀ → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, billAt A r B t χ ≤ C
def Classes (F : StableField) (Λ H : ℝ) (A : Finset α) (r : α → ℂ) :=
  ∀ 𝒳 : Finset (Frequency F), (∀ χ ∈ 𝒳, Short Λ χ) → ∑ χ ∈ 𝒳, ‖massAt A r χ‖^2 ≤ H
theorem Classes.pair (ha : Classes F Λ H A₁ r₁) (hb : Classes F Λ K B₁ r₂) :
    SumBound F Λ (√H * √K) A₁ r₁ B₁ r₂ := by
  intro 𝒳 h𝒳
  apply (Real.sum_mul_le_sqrt_mul_sqrt 𝒳
    (fun χ => ‖massAt A₁ r₁ χ‖) (fun χ => ‖massAt B₁ r₂ χ‖)).trans
  exact mul_le_mul (Real.sqrt_le_sqrt (ha 𝒳 h𝒳)) (Real.sqrt_le_sqrt (hb 𝒳 h𝒳))
    (sqrt_nonneg _) (sqrt_nonneg _)
theorem Span.classes (env : Span F M₀ Λ) (h : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ)) :
    Classes F Λ (exp (Λ+4*M₀^2) * A₁.card) A₁ r₁ := by
  have hi : A₁.image r₁ ⊆ cube F (radius F M₀ Λ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cube.mpr (hs _ hx)
  intro 𝒳 h𝒳
  simpa only [one_mul,norm_one,one_pow,sum_const,nsmul_eq_mul,mul_one,
    card_image_of_injOn h,sum_image h,massAt] using env.spectrum_bound h𝒳 hi (fun _ => 1)
theorem Span.pair (env : Span F M₀ Λ) (ha : Set.InjOn r₁ ↑A₁)
    (hs : ∀ x ∈ A₁, Whole F (r₁ x) (radius F M₀ Λ))
    (hb : Set.InjOn r₂ ↑B₁) (ht : ∀ x ∈ B₁, Whole F (r₂ x) (radius F M₀ Λ)) :
    SumBound F Λ (exp (Λ+4*M₀^2) * (√(A₁.card:ℝ) * √(B₁.card:ℝ))) A₁ r₁ B₁ r₂ := by
  have h := (env.classes ha hs).pair (env.classes hb ht)
  rw [Real.sqrt_mul (exp_pos _).le,Real.sqrt_mul (exp_pos _).le,mul_mul_mul_comm,
    Real.mul_self_sqrt (exp_pos _).le] at h
  exact h
def collision (I : NZ F.K) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ I.val then 1 else 0
def sample (F : StableField) (r : α → ℂ) (t : ι₀ → ℂ) (x : α × ι₀) (p : Place F.K) : ℝ :=
  if reprZ F (r x.1) - reprZ F (t x.2) ∈ p.asIdeal then 1 else 0
theorem collision_nonneg (I₀ : NZ F.K) (x : α × ι₀) : 0 ≤ collision I₀ r₁ r₂ x := by
  unfold collision; split <;> simp
theorem sample_range (F : StableField) (x : α × ι₀) (p : Place F.K) :
    sample F r₁ r₂ x p ∈ Set.Icc (0:ℝ) 1 := by unfold sample; split <;> simp
theorem collision_transform (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) :
    ((∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x : ℝ) : ℂ) =
    (↑(sizeI I₀) : ℂ)⁻¹ *
      ∑ χ ∈ spectrum I₀, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) := by
  have he (χ : Frequency F) : massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ) =
      ∑ x ∈ A₁ ×ˢ B₁, wave χ (r₁ x.1) * conj (wave χ (r₂ x.2)) := by
    rw [massAt,massAt,map_sum,sum_mul_sum,sum_product]
  simp_rw [he]
  rw [sum_comm, mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold wave
  rw [fourier,collision]
  split
  · rw [Complex.ofReal_one,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (sizeI_pos _).ne')]
  · rw [Complex.ofReal_zero,mul_zero]
def incidence (I₀ : NZ F.K) (A₁ : Finset α) (r₁ : α → ℂ)
    (B₁ : Finset ι₀) (r₂ : ι₀ → ℂ) := ∑ x ∈ A₁ ×ˢ B₁, collision I₀ r₁ r₂ x
theorem incidence_nonneg (I₀ : NZ F.K) : 0 ≤ incidence I₀ A₁ r₁ B₁ r₂ :=
  sum_nonneg (fun x _ => collision_nonneg I₀ x)
theorem bill_nonneg (χ : Frequency F) : 0 ≤ billAt A₁ r₁ B₁ r₂ χ :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)
theorem norm_charge (𝒳 : Finset (Frequency F)) :
    ‖∑ χ ∈ 𝒳, massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)‖ ≤
      ∑ χ ∈ 𝒳, billAt A₁ r₁ B₁ r₂ χ := by
  apply (norm_sum_le _ _).trans
  simp [billAt]
theorem SumBound.incidence_bound (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hl : logN I₀.val ≤ Λ/16) : incidence I₀ A₁ r₁ B₁ r₂ ≤ (sizeI I₀)⁻¹ * C := by
  have hn : incidence I₀ A₁ r₁ B₁ r₂ = ‖(incidence I₀ A₁ r₁ B₁ r₂:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (incidence_nonneg _)]
  rw [hn,incidence,collision_transform,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sizeI_pos _)]
  exact mul_le_mul_of_nonneg_left ((norm_charge _).trans
    (hb _ (fun _ h => ⟨_,hl,h⟩))) (inv_pos.mpr (sizeI_pos _)).le
theorem spectrum_grows (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    spectrum I₀ ⊆ spectrum (attachI I₀ T) :=
  fun _ h => mem_spectrum.mpr ((mem_spectrum.mp h).mono Ideal.mul_le_left)
set_option maxHeartbeats 1400000 in
theorem extra_bound (I₀ : NZ F.K) (T : Finset (Place F.K)) :
    |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      (sizeI I₀)⁻¹ * (prob T * ∑ χ ∈ novel I₀ T, billAt A₁ r₁ B₁ r₂ χ) := by
  let f := fun χ : Frequency F => massAt A₁ r₁ χ * conj (massAt B₁ r₂ χ)
  have he : ((incidence (attachI I₀ T) A₁ r₁ B₁ r₂ -
      incidence I₀ A₁ r₁ B₁ r₂ * prob T : ℝ):ℂ) =
      (↑((sizeI I₀)⁻¹ * prob T) : ℂ) * ∑ χ ∈ novel I₀ T, f χ := by
    rw [Complex.ofReal_sub,Complex.ofReal_mul,incidence,incidence,
      collision_transform,collision_transform,novel,sum_sdiff_eq_sub (spectrum_grows _ _),
      ← Complex.ofReal_inv,attach_prob]
    unfold f
    push_cast
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr (sizeI_pos _)) (prob_pos _)),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_charge _) (mul_pos (inv_pos.mpr
    (sizeI_pos _)) (prob_pos _)).le
theorem SumBound.extra (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (h : 𝒟 ⊆ S₀.powerset) (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p))
    (hl : ∀ T ∈ 𝒟, logN I₀.val + price T ≤ Λ/16) :
    ∑ T ∈ 𝒟, |incidence (attachI I₀ T) A₁ r₁ B₁ r₂ - incidence I₀ A₁ r₁ B₁ r₂ * prob T| ≤
      ((sizeI I₀)⁻¹ * C) * exp (volume S₀ - Y) := by
  apply (sum_le_sum (fun T _ => extra_bound (A₁ := A₁) (r₁ := r₁) (B₁ := B₁)
    (r₂ := r₂) I₀ T)).trans
  rw [← mul_sum, mul_assoc,mul_comm C]
  exact mul_le_mul_of_nonneg_left (summed_cost bill_nonneg hb h hp hl)
    (inv_pos.mpr (sizeI_pos _)).le
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}
variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}
variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}
open Bonferroni
variable {Ω : Type} {R₀ : Finset Ω} {w₁ w₂ : Ω → ℝ} {f : Ω → Place F.K → ℝ}
theorem factors_mem {T : Finset (Place F.K)} :
    v₀ ∈ factors T ↔ ∀ p ∈ T, v₀ ∈ p.asIdeal := by
  have hv : (packet T 1).val = factors T := by simp only [packet_val,pow_one,factors]
  rw [← hv,← Ideal.span_singleton_le_iff_mem,← Ideal.dvd_iff_le,packet_iff]
  simp only [pow_one,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
def Free (I₀ : NZ F.K) (S₀ : Finset (Place F.K)) :=
  ∀ p ∈ S₀, IsCoprime I₀.val p.asIdeal
theorem Free.mono (h : Free I₀ S₀) (ht : T₀ ⊆ S₀) : Free I₀ T₀ :=
  fun _ hp => h _ (ht hp)
theorem Free.attach (h : Free I₀ S₀) (ht : Disjoint S₀ T₀) : Free (attachI I₀ T₀) S₀ := by
  intro p hp
  rw [attach_val]
  exact (h _ hp).mul_left (other_prime (disjoint_left.mp ht hp)).symm
theorem Free.product (h : Free I₀ S₀) (x : α × ι₀) :
    collision I₀ r₁ r₂ x * ∏ p ∈ S₀, sample F r₁ r₂ x p =
      collision (attachI I₀ S₀) r₁ r₂ x := by
  have hh : IsCoprime I₀.val (factors S₀) := IsCoprime.prod_right h
  unfold sample collision
  rw [prod_boole,attach_val,Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hh),
    Submodule.mem_inf,factors_mem]
  split_ifs <;> simp_all only [one_mul,zero_mul] <;> tauto
def Flat (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop :=
  ∀ (U V : Finset (Place F.K)), U ⊆ S → V ⊆ S → Disjoint U V →
    ∀ 𝒟 ⊆ V.powerset, (∀ T ∈ 𝒟, price U + price T ≤ K) →
    ∀ Y, (∀ p ∈ V, Y ≤ log (primeSize p)) →
      totalError (fun x => w x * ∏ p ∈ U, f x p) f
        (∑ x ∈ R, w x * ∏ p ∈ U, f x p) chance 𝒟 R ≤
        (C * prob U) * exp (volume V - Y)
structure Regular (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (K C : ℝ) (w : Ω → ℝ) : Prop where
  flat : Flat R f S K C w
  nonneg : ∀ x ∈ R, 0 ≤ w x
  mass : ∑ x ∈ R, w x ≤ C
  data : ∀ x ∈ R, ∀ p ∈ S, f x p ∈ Set.Icc 0 1
theorem SumBound.regular (hb : SumBound F Λ C A₁ r₁ B₁ r₂) (hf : Free I₀ S₀)
    (hk : 0 ≤ K) (hl : logN I₀.val + K ≤ Λ/16) :
    Regular (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ K ((sizeI I₀)⁻¹*C) (collision I₀ r₁ r₂) := by
  refine ⟨?_,fun x _ => collision_nonneg _ x,hb.incidence_bound (by linarith),
    fun x _ p _ => sample_range _ x p⟩
  intro U V hu hv hd 𝒟 h𝒟 hs y hy
  have hl' : ∀ T ∈ 𝒟, logN (attachI I₀ U).val + price T ≤ Λ/16 := by
    intro T hT
    rw [attach_log]
    linarith [hs T hT]
  have he := hb.extra h𝒟 hy hl'
  have ft := (hf.mono hv).attach hd.symm
  unfold totalError
  simp_rw [(hf.mono hu).product]
  rw [attach_prob,mul_right_comm _ (prob U) C] at he
  refine (le_of_eq ?_).trans he
  refine sum_congr rfl fun T hT => ?_
  simp_rw [(ft.mono (mem_powerset.mp (h𝒟 hT))).product]
  rfl
-- BoxSieve
def moments (R : Finset Ω) (f : Ω → Place F.K → ℝ) (𝒟 : Finset (Finset (Place F.K)))
    (w : Ω → ℝ) := totalError w f (∑ x ∈ R, w x) chance 𝒟 R
set_option maxHeartbeats 1400000 in
theorem combine_moments (R : Finset Ω) (f : Ω → Place F.K → ℝ)
    (𝒟 : Finset (Finset (Place F.K))) (U : Finset α) (c : α → ℝ)
    (g : α → Ω → ℝ) (hc : ∀ i ∈ U, |c i| ≤ 1) :
    moments R f 𝒟 (fun x => ∑ i ∈ U, c i * g i x) ≤
      ∑ i ∈ U, moments R f 𝒟 (g i) := by
  unfold moments totalError
  rw [sum_comm (s := U)]
  refine sum_le_sum fun S _ => ?_
  have he :
      (∑ x ∈ R, (∑ i ∈ U, c i * g i x) * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, ∑ i ∈ U, c i * g i x) * ∏ p ∈ S, chance p =
        ∑ i ∈ U, c i * ((∑ x ∈ R, g i x * ∏ p ∈ S, f x p) -
        (∑ x ∈ R, g i x) * ∏ p ∈ S, chance p) := by
    rw [sum_comm (s := R) (t := U)]
    simp only [sum_mul,mul_sub,sum_sub_distrib,mul_sum,mul_assoc]
    rw [sum_comm (s := R)]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc i hi)
set_option maxHeartbeats 1400000 in
theorem Flat.weigh (h : Flat R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hc : 0 ≤ C) (ha : |a| ≤ 1) (hw : 𝒟 ⊆ S₀.powerset) (hk : ∀ S ∈ 𝒟, price S + H ≤ K)
    (hb : volume S₀ ≤ X) :
    Flat R₀ f T₀ H (C * exp X)
      (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x))) := by
  intro U V hu hv huv 𝒜 hs ht y hy
  let g := fun (S : Finset (Place F.K)) (x : Ω) => w₁ x * ∏ p ∈ S ∪ U, f x p
  let c := fun (S : Finset (Place F.K)) => a ^ S.card
  have hsu (S) (hs : S ∈ 𝒟) := mem_powerset.mp (hw hs)
  have he : (fun x => w₁ x * poly 𝒟 (Bonferroni.scale a (f x)) * ∏ p ∈ U, f x p) =
      fun x => ∑ S ∈ 𝒟, c S * g S x := by
    funext x
    rw [poly,mul_sum,sum_mul]
    apply sum_congr rfl
    intro S hS
    have hd' : Disjoint S U := hd.mono (hsu S hS) hu
    unfold c g Bonferroni.scale
    rw [prod_union hd',prod_mul_distrib,prod_const]
    ring
  have hh (S) (hS : S ∈ 𝒟) :
      moments R₀ f 𝒜 (g S) ≤ prob S * ((C * prob U) * exp (volume V - y)) := by
    have hh := hsu S hS
    have hd' : Disjoint S U := hd.mono hh hu
    have hp (D) (hD : D ∈ 𝒜) : price (S ∪ U) + price D ≤ K := by
      rw [show price (S ∪ U) = price S + price U from sum_union hd']
      linarith [hk _ hS,ht _ hD]
    have ho := h (S ∪ U) V (union_subset_union hh hu) (hv.trans subset_union_right)
      (disjoint_union_left.mpr ⟨hd.mono hh hv,huv⟩) 𝒜 hs hp y hy
    rw [prob_union hd'] at ho
    apply ho.trans
    exact le_of_eq (by ring)
  change moments R₀ f 𝒜 _ ≤ _
  rw [he]
  refine (combine_moments R₀ f 𝒜 𝒟 c g (fun S _ => ?_)).trans
    ((sum_le_sum hh).trans ?_)
  · unfold c; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  rw [← sum_mul]
  have hl : ∑ S ∈ 𝒟, prob S ≤ exp X :=
    (sum_le_sum_of_subset_of_nonneg hw (fun S _ _ => (prob_pos S).le)).trans
      ((prob_powerset _).trans (exp_le_exp.mpr hb))
  exact (mul_le_mul_of_nonneg_right hl (by have := prob_pos U; positivity)).trans
    (le_of_eq (by ring))
theorem avoid_ge {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1) :
    0 ≤ avoid T f := prod_nonneg fun i hi => sub_nonneg.mpr (h i hi).2
theorem bonf_sign {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (k : ℕ) : 0 ≤ (-1:ℝ)^k * (avoid T f - approx k T f) := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [approx,poly,chunks,avoid,filter_singleton]
  | @insert i T hi ih =>
    cases k with
    | zero =>
      have e : chunks 0 (insert i T) = ∅ := by ext; simp [chunks]
      rw [pow_zero,one_mul,approx,e,poly,sum_empty,sub_zero]
      exact avoid_ge h
    | succ k =>
      have hn : 0 ≤ f i := (h i (mem_insert_self _ _)).1
      have hh : ∀ j ∈ T, f j ∈ Set.Icc 0 1 := fun _ hj => h _ (mem_insert_of_mem hj)
      rw [approx_insert hi,show avoid (insert i T) f = (1-f i)*avoid T f from prod_insert hi]
      have hs := add_nonneg (ih hh (k+1)) (mul_nonneg hn (ih hh k))
      rw [pow_succ] at hs ⊢
      linarith
def order (j : ℕ) := 2*j+201
def upper (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  approx (order j) T (Bonferroni.scale a f)
def tail (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  level (order j) T (Bonferroni.scale a f)
def survive (a : ℝ) (T : Finset α) (f : α → ℝ) :=
  avoid T (Bonferroni.scale a f)
theorem upper_poly (j : ℕ) (a : ℝ) (T : Finset α) (f : α → ℝ) :
    upper j a T f = poly (chunks (order j) T) (Bonferroni.scale (-a) f) := by
  unfold upper approx Bonferroni.scale
  simp only [Pi.neg_def,neg_mul]
theorem upper_sandwich {T : Finset α} {f : α → ℝ} (h : ∀ i ∈ T, f i ∈ Set.Icc 0 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    0 ≤ survive a T f ∧ survive a T f ≤ upper j a T f ∧
      upper j a T f ≤ survive a T f + tail j a T f := by
  have h' := scale_range h ha ha'
  have he := bonf_sign h' (order j)
  rw [order,pow_add,pow_mul] at he
  norm_num at he
  refine ⟨avoid_ge h',?_,?_⟩
  · exact he
  · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (bound h' (order j))).2
def model (a : ℝ) (S : Finset (Place L₀)) := exp (-(a*volume S))
theorem model_pos (a : ℝ) (S : Finset (Place L₀)) : 0 < model a S := exp_pos _
theorem model_one (ha : 0 ≤ a) (S : Finset (Place L₀)) : model a S ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha (volume_nonneg _)))
theorem model_union (a : ℝ) (hs : Disjoint S₀ T₀) :
    model a (S₀ ∪ T₀) = model a S₀ * model a T₀ := by
  simp only [model,volume,sum_union hs,mul_add,neg_add,exp_add]
theorem survive_union {T V : Finset α} (a : ℝ) (h : Disjoint T V) (f : α → ℝ) :
    survive a (T ∪ V) f = survive a T f * survive a V f :=
  prod_union h
structure Block (S₀ : Finset (Place F.K)) (Y : ℝ) : Prop where
  start : 1000 ≤ Y
  half : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y
  thin : volume S₀ ≤ 14
def slack (j : ℕ) (Y C N : ℝ) := exp (-(j:ℝ)-20)*N + exp (-3*Y/4)*C
theorem slack_small (hc : 0 ≤ C) (hn : 0 ≤ N) (hm : N ≤ C) (hy : 1000 ≤ Y) :
    slack j Y C N ≤ 2*C := by
  have h : exp (-(j:ℝ)-20) ≤ 1 := exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h' : exp (-3*Y/4) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold slack
  nlinarith
namespace Block
section
variable (bl : Block S₀ Y)
include bl
theorem price_le (ht : T₀ ⊆ S₀) (hk : T₀.card ≤ k) :
    price T₀ ≤ k*(2*Y) := by
  unfold price
  apply (sum_le_sum (fun p hp => (bl.half p (ht hp)).2)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith [bl.start])
theorem squares : ∑ p ∈ S₀, chance p ^ 2 ≤ exp (14-Y) := by
  calc
    _ ≤ ∑ p ∈ S₀, chance p * exp (-Y) := sum_le_sum fun p hp => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (p_cost (bl.half _ hp).1) (chance_pos _).le
    _ ≤ _ := by
      rw [← sum_mul,sub_eq_add_neg,exp_add]
      exact mul_le_mul_of_nonneg_right (bl.thin.trans (by linarith [add_one_le_exp 14]))
        (exp_pos _).le
set_option maxHeartbeats 1400000 in
theorem pay (ha : a ≤ 1) (hn : 0 ≤ N) (hm : N ≤ C) (j : ℕ) :
    C*exp (volume S₀-Y) + N*(exp (exp 1 * volume S₀ - order j) + exp (14-Y))
      ≤ model a S₀ * slack j Y C N := by
  have h1 : a*volume S₀ ≤ 14 := (mul_le_of_le_one_left (volume_nonneg _) ha).trans bl.thin
  have hl : exp (exp 1 * volume S₀ - order j) ≤ model a S₀ * exp (-(j:ℝ)-20) := by
    rw [model,← exp_add,exp_le_exp,order]
    push_cast
    nlinarith [exp_one_lt_three,bl.thin,volume_nonneg S₀,Nat.cast_nonneg (α := ℝ) j]
  have hh : 2*exp (14-Y) ≤ model a S₀ * exp (-3*Y/4) := by
    apply (mul_le_mul_of_nonneg_right
      (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
    rw [model,← exp_add,← exp_add,exp_le_exp]
    linarith [bl.start]
  have hr : exp (volume S₀ - Y) ≤ exp (14-Y) := exp_le_exp.mpr (by linarith [bl.thin])
  have hc := hn.trans hm
  unfold slack
  linarith [mul_le_mul_of_nonneg_left hl hn,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_left hr hc,mul_le_mul_of_nonneg_right hm (exp_pos (14-Y)).le]
theorem error (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    |upper j a S₀ chance - model a S₀| ≤
      exp (exp 1 * volume S₀ - order j) + exp (14-Y) := by
  have hf := scale_range (I := S₀) (fun p _ => chance_range p) ha ha'
  have hh := exp_product_error hf
  have he : (∑ i ∈ S₀, Bonferroni.scale a chance i) = a * volume S₀ := by
    rw [volume,mul_sum]; rfl
  rw [he] at hh
  apply (abs_sub_le (upper j a S₀ chance) (survive a S₀ chance) (model a S₀)).trans
  apply add_le_add
  · rw [abs_sub_comm]
    exact (bound hf (order j)).trans (by
      unfold Bonferroni.scale
      simpa only [mul_one,volume] using level_scaled (I := S₀) (k := order j) (fun p _ => (chance_pos p).le) ha ha')
  · apply hh.trans
    refine (sum_le_sum ?_).trans bl.squares
    intro p _
    exact pow_le_pow_left₀ (by have := chance_pos p; positivity)
      (mul_le_of_le_one_left (chance_pos p).le ha') _
end
end Block
theorem Regular.total (h : Regular R₀ f S₀ K C w₁) : 0 ≤ ∑ x ∈ R₀, w₁ x :=
  sum_nonneg h.nonneg
theorem Regular.cost_pos (h : Regular R₀ f S₀ K C w₁) : 0 ≤ C :=
  h.total.trans h.mass
def applyTop (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * upper j a S₀ (f x)
def applyTail (j : ℕ) (a : ℝ) (S₀ : Finset (Place F.K)) (w : Ω → ℝ)
    (f : Ω → Place F.K → ℝ) (x : Ω) := w x * tail j a S₀ (f x)
set_option maxHeartbeats 1400000 in
theorem Block.one_step (bl : Block S₀ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (hh : 0 ≤ H) (hk : order j * (2*Y) + H ≤ K) :
    let u := applyTop j a S₀ w₁ f
    let v := applyTail j a S₀ w₁ f
    let q := model a S₀
    let n := ∑ x ∈ R₀, w₁ x
    |∑ x ∈ R₀, u x - n * q| ≤ q * slack j Y C n ∧
    ∑ x ∈ R₀, v x ≤ q * slack j Y C n ∧
    Regular R₀ f T₀ H (C*exp 14) u ∧ Regular R₀ f T₀ H (C*exp 14) v := by
  let n := ∑ x ∈ R₀, w₁ x
  let q := model a S₀
  let u := applyTop j a S₀ w₁ f
  let v := applyTail j a S₀ w₁ f
  have hc := h.cost_pos
  have hn : 0 ≤ n := h.total
  have hm : n ≤ C := h.mass
  have hb : ∀ D ∈ chunks (order j + 1) S₀, price D + H ≤ K := by
    intro D hD
    obtain ⟨h1,h2⟩ := mem_chunks.mp hD
    linarith [bl.price_le h1 (Nat.le_of_lt_succ h2)]
  have he : totalError w₁ f n chance (chunks (order j+1) S₀) R₀ ≤
      C*exp (volume S₀-Y) := by
    have he := h.flat ∅ S₀ (empty_subset _) subset_union_left (disjoint_empty_left _)
      (chunks (order j+1) S₀) (filter_subset _ _)
      (fun D hD => by rw [price,sum_empty,zero_add]; linarith [hb _ hD])
      Y (fun _ hp => (bl.half _ hp).1)
    simpa only [prob,prod_empty,mul_one] using he
  have hu : |∑ x ∈ R₀, u x - n*q| ≤ q * slack j Y C n := by
    apply (abs_sub_le _ (n * upper j a S₀ chance) _).trans
    rw [← mul_sub,abs_mul,abs_of_nonneg hn]
    exact (add_le_add (approx_error ha ha' he)
      (mul_le_mul_of_nonneg_left (bl.error ha ha' j) hn)).trans (bl.pay ha' hn hm j)
  have hv : ∑ x ∈ R₀, v x ≤ q * slack j Y C n := by
    apply (level_bound (fun p _ => (chance_pos p).le) ha ha' hn he).trans
    apply le_trans _ (bl.pay ha' hn hm j)
    unfold volume
    linarith [mul_nonneg hn (exp_pos (14-Y)).le]
  have hl : q * slack j Y C n ≤ 2*C := by
    have hs : 0 ≤ slack j Y C n := by unfold slack; positivity
    exact (mul_le_of_le_one_left hs (model_one ha S₀)).trans
      (slack_small hc hn hm bl.start)
  have hu' : ∑ x ∈ R₀, u x ≤ C*exp 14 := by
    have hz : n*q ≤ C := (mul_le_of_le_one_right hn (model_one ha S₀)).trans hm
    linarith [le_trans (le_abs_self _) hu,
      mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hv' : ∑ x ∈ R₀, v x ≤ C*exp 14 := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp 14) hc]
  have hm' (x) (hx : x ∈ R₀) := upper_sandwich
    (fun i hi => h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j
  have hdata : ∀ x ∈ R₀, ∀ p ∈ T₀, f x p ∈ Set.Icc 0 1 :=
    fun x hx p hp => h.data x hx p (mem_union_right _ hp)
  have ha0 : |a| ≤ 1 := by rwa [abs_of_nonneg ha]
  refine ⟨hu,hv,⟨?_,?_,hu',hdata⟩,⟨?_,?_,hv',hdata⟩⟩
  · unfold applyTop
    simp only [upper_poly]
    exact h.flat.weigh hd hc (by rwa [abs_neg]) (filter_subset _ _)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_chunks.mp hD).1,
        (mem_chunks.mp hD).2.trans (Nat.lt_succ_self _)⟩)) bl.thin
  · intro x hx
    obtain ⟨e,e',_⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (e.trans e')
  · exact h.flat.weigh hd hc ha0 (fun _ hD => mem_powerset.mpr (mem_powersetCard.mp hD).1)
      (fun D hD => hb D (mem_chunks.mpr ⟨(mem_powersetCard.mp hD).1,
        by rw [(mem_powersetCard.mp hD).2]; exact Nat.lt_succ_self _⟩)) bl.thin
  · intro x hx
    obtain ⟨_,e,e'⟩ := hm' x hx
    exact mul_nonneg (h.nonneg _ hx) (by linarith)
def margin (j : ℕ) := (1 - exp (-(j:ℝ))) / 20
theorem margin_nonneg (j : ℕ) : 0 ≤ margin j :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by simp))) (by norm_num)
theorem margin_le (j : ℕ) : margin j ≤ 1/20 := by
  unfold margin
  linarith [exp_pos (-(j:ℝ))]
theorem margin_increase (j : ℕ) : margin j + 5*exp (-(j:ℝ)-20) ≤ margin (j+1) := by
  have he : exp 1 ≥ 2 := by linarith [add_one_le_exp 1]
  have h1 : exp (-1) ≤ 1/2 := by rw [exp_neg,inv_eq_one_div]; gcongr
  have h2 : exp (-20) ≤ 1/200 := by
    rw [exp_neg,inv_eq_one_div]
    gcongr
    apply le_trans (b := (2:ℝ)^20)
    · norm_num
    simpa only [← exp_nat_mul, Nat.cast_ofNat, mul_one] using
      pow_le_pow_left₀ (by norm_num) he 20
  unfold margin
  rw [Nat.cast_succ,neg_add,exp_add,sub_eq_add_neg (-(j:ℝ)) 20,exp_add (-(j:ℝ)) (-20)]
  linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (-(j:ℝ))).le,
    mul_le_mul_of_nonneg_left h2 (exp_pos (-(j:ℝ))).le]
def allowance (j : ℕ) (Y C N : ℝ) := margin j*N + exp (-Y/2)*C
set_option maxHeartbeats 1400000 in
theorem slack_sum (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N)
    (hq : exp (-14) ≤ μ) (j : ℕ) :
    margin j*(N*μ) + 5*(μ*slack j Y C N) + 2*(exp (-(2*Y)/2)*(C*exp 14))
      ≤ μ*allowance (j+1) Y C N := by
  have h1 : 5*exp (-3*Y/4) ≤ (1/2)*exp (-Y/2) := by
    have h : 10*exp (-3*Y/4) ≤ exp (-Y/2) := by
      refine (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 10] : 10 ≤ exp 10)
        (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]; linarith
    linarith
  have h2 : 4*exp (-(2*Y)/2)*exp 14 ≤ μ*exp (-Y/2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
    apply le_trans (b := exp 4 * exp (-(2*Y)/2) * exp 14)
    · gcongr; linarith [add_one_le_exp 4]
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]; linarith
  have hm := (exp_pos _).le.trans hq
  unfold slack allowance
  linarith [mul_le_mul_of_nonneg_right (margin_increase j) (mul_nonneg hn hm),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hc hm),
    mul_le_mul_of_nonneg_right h2 hc]
set_option maxHeartbeats 1400000 in
theorem join_bounds {u v z r₁ r₂ : ℝ}
    (hy : 1000 ≤ Y) (hc : 0 ≤ C) (hn : 0 ≤ N) (hq : exp (-14) ≤ μ) (hw : 0 ≤ ω)
    (hu : |u-N*μ| ≤ μ*slack j Y C N) (hv : v ≤ μ*slack j Y C N)
    (hr : |r₁-u*ω| ≤ ω*allowance j (2*Y) (C*exp 14) u)
    (ht : |r₂-v*ω| ≤ ω*allowance j (2*Y) (C*exp 14) v)
    (hr' : z ≤ r₁) (ht' : r₁ ≤ z+r₂) :
    |z-N*(μ*ω)| ≤ (μ*ω)*allowance (j+1) Y C N := by
  have he := slack_sum hy hc hn hq j
  have hz := (abs_nonneg _).trans hu
  have hs := margin_nonneg j
  have hs' : margin j ≤ 1 := by linarith [margin_le j]
  have hb := mul_le_mul_of_nonneg_right hs' hz
  have he' : allowance j (2*Y) (C*exp 14) u + allowance j (2*Y) (C*exp 14) v +
      2*(μ*slack j Y C N) ≤ μ*allowance (j+1) Y C N := by
    unfold allowance at *
    linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hu) hs,
      mul_le_mul_of_nonneg_left hv hs]
  have hep := mul_le_mul_of_nonneg_right he' hw
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have ht2 := (abs_le.mp ht).2
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_right hu1 hw, mul_le_mul_of_nonneg_right hv hw]
  · linarith [mul_le_mul_of_nonneg_right hu2 hw, mul_nonneg hw hz,
      (abs_nonneg _).trans ht]
def budget (j : ℕ) (Y : ℝ) := (408*(2:ℝ)^j - (4*j+408))*Y
theorem budget_step (j : ℕ) (hy : 0 ≤ Y) :
    order j * (2*Y) + budget j (2*Y) ≤ budget (j+1) Y := by
  unfold order budget; rw [pow_succ]; push_cast
  linarith
theorem budget_nonneg (j : ℕ) (hy : 0 ≤ Y) : 0 ≤ budget j Y := by
  induction j generalizing Y with
  | zero => simp [budget]
  | succ j ih =>
    exact (add_nonneg (by positivity) (ih (by positivity))).trans (budget_step j hy)
def measure (R : Finset Ω) (f : Ω → Place F.K → ℝ) (S : Finset (Place F.K))
    (a : ℝ) (w : Ω → ℝ) :=
  ∑ x ∈ R, w x * survive a S (f x)
set_option maxHeartbeats 1400000 in
theorem as_union (h : Regular R₀ f (S₀ ∪ T₀) K C w₁) (hd : Disjoint S₀ T₀)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    let u := measure R₀ f T₀ a (applyTop j a S₀ w₁ f)
    let v := measure R₀ f T₀ a (applyTail j a S₀ w₁ f)
    let z := measure R₀ f (S₀ ∪ T₀) a w₁
    z ≤ u ∧ u ≤ z + v := by
  have ht (x) (hx : x ∈ R₀) : 0 ≤ w₁ x * survive a T₀ (f x) :=
    mul_nonneg (h.nonneg x hx) (avoid_ge (scale_range
      (fun i hi => h.data x hx i (mem_union_right _ hi)) ha ha'))
  have hs (x) (hx : x ∈ R₀) := (upper_sandwich (fun i hi =>
    h.data x hx i (mem_union_left T₀ (show i ∈ S₀ from hi))) ha ha' j).2
  unfold measure
  simp only [applyTop,applyTail,survive_union a hd,← sum_add_distrib]
  constructor
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).1 (ht x hx)]
  · apply sum_le_sum; intro x hx
    linarith [mul_le_mul_of_nonneg_left (hs x hx).2 (ht x hx)]
theorem vol_band (hd : delta F.K ≤ H) (hy : 1 ≤ Y) (ht : PrimeMass.threshold F H ≤ Y)
    (hp : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y) :
    volume S₀ ≤ 14 := by
  have h := PrimeMass.mertens hd hy ht (by linarith : Y ≤ 2*Y) hp
  rw [mul_div_cancel_right₀ _ (show Y ≠ 0 by linarith)] at h
  simp only [volume,chance,← one_div]
  linarith [log_two_lt_d9]
set_option maxHeartbeats 1400000 in
theorem Regular.blocks (j : ℕ) (hd : delta F.K ≤ H) (hy : 1000 ≤ Y)
    (ht : PrimeMass.threshold F H ≤ Y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hp : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y)
    (h : Regular R₀ f S₀ K C w₁) (hk : budget j Y ≤ K) :
    |measure R₀ f S₀ a w₁ - (∑ x ∈ R₀, w₁ x)*model a S₀| ≤
      model a S₀ * allowance j Y C (∑ x ∈ R₀, w₁ x) := by
  induction j generalizing Y S₀ K C w₁ with
  | zero =>
    have hs : S₀ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h'
      have hh := hp _ h'
      simp only [pow_zero,one_mul] at hh
      exact (not_lt.mpr hh.2) hh.1
    have hc := h.cost_pos
    simp [hs,measure,survive,avoid,model,volume,allowance,margin]
    positivity
  | succ j ih =>
    let U := S₀.filter fun p => log (primeSize p) ≤ 2*Y
    let V := S₀.filter fun p => 2*Y < log (primeSize p)
    have he : S₀ = U ∪ V := by
      ext p
      simp only [U,V,mem_union,mem_filter]
      exact ⟨fun hx => (le_or_gt (log (primeSize p)) (2*Y)).imp (And.intro hx)
        (And.intro hx),fun h => h.elim And.left And.left⟩
    have ds : Disjoint U V :=
      disjoint_left.mpr (fun _ hu hv => (not_lt.mpr (mem_filter.mp hu).2) (mem_filter.mp hv).2)
    have hv (p) (h : p ∈ V) : 2*Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*(2*Y) := by
      obtain ⟨hs,hv⟩ := mem_filter.mp h
      exact ⟨hv,by simpa only [pow_succ,mul_assoc] using (hp _ hs).2⟩
    have hu (p) (h : p ∈ U) : Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ 2*Y :=
      ⟨(hp p (mem_filter.mp h).1).1.le,(mem_filter.mp h).2⟩
    have bl : Block U Y := ⟨hy,hu,vol_band hd (by linarith) ht hu⟩
    rw [he] at h ⊢
    obtain ⟨hu',hv',hu'',hv''⟩ := bl.one_step ha ha' h ds
      (budget_nonneg j (by linarith)) ((budget_step j (by linarith)).trans hk)
    have hm : exp (-14) ≤ model a U := exp_le_exp.mpr
      (neg_le_neg ((mul_le_of_le_one_left (volume_nonneg _) ha').trans bl.thin))
    rw [model_union _ ds]
    obtain ⟨hz,hz'⟩ := as_union h ds ha ha' j
    exact join_bounds hy h.cost_pos h.total hm (model_pos _ _).le hu' hv'
      (ih (by linarith) (by linarith) hv hu'' le_rfl)
      (ih (by linarith) (by linarith) hv hv'' le_rfl) hz hz'
def limit (Λ : ℝ) := Λ / 1000000
structure Interval (S₀ : Finset (Place F.K)) (Λ Y : ℝ) : Prop where
  start : 1000 ≤ Y
  good : PrimeMass.threshold F (delta F.K) ≤ Y
  range : ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ
theorem Interval.depth (h : Interval S₀ Λ Y) (hl : 0 ≤ Λ) :
    ∃ j, budget j Y ≤ Λ/32 ∧
      ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ 2^j*Y := by
  by_cases hr : limit Λ < Y
  · refine ⟨0,by simp [budget]; positivity,?_⟩
    intro p hp
    exact ((not_lt.mpr (h.range p hp).2) (hr.trans (h.range p hp).1)).elim
  have hy : 0 < Y := by linarith [h.start]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_div hy).mpr (not_lt.mp hr)) (by norm_num : (1:ℝ)<2)
  have hb := (le_div_iff₀ hy).mp hj
  have hb' := (div_lt_iff₀ hy).mp hj'
  refine ⟨j+1,?_,fun p hp => ⟨(h.range _ hp).1,(h.range _ hp).2.trans hb'.le⟩⟩
  unfold limit at hb
  rw [budget,pow_succ]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hy.le]
def Estimate (W N μ E : ℝ) := |W - N*μ| ≤ μ * (N/20 + E)
theorem Estimate.upper {W : ℝ} (he : Estimate W N μ ε) :
    W ≤ μ * (1.05*N+ε) := by unfold Estimate at he; linarith [(abs_le.mp he).2]
theorem Estimate.lower {W : ℝ} (he : Estimate W N μ ε) :
    μ * (0.95*N-ε) ≤ W := by unfold Estimate at he; linarith [(abs_le.mp he).1]
theorem Estimate.weaken {W : ℝ} (he : Estimate W N μ ε) (hm : 0 ≤ μ) (h : ε ≤ e) :
    Estimate W N μ e :=
  he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hm)
theorem Regular.sieve (h : Regular R₀ f S₀ (Λ/32) C w₁)
    (hd : Interval S₀ Λ Y) (hl : 0 ≤ Λ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure R₀ f S₀ a w₁) (∑ x ∈ R₀, w₁ x) (model a S₀) (exp (-Y/2)*C) := by
  obtain ⟨j,hk,hp⟩ := hd.depth hl
  apply (h.blocks j le_rfl hd.start hd.good ha ha' hp hk).trans
  apply mul_le_mul_of_nonneg_left _ (model_pos _ _).le
  unfold allowance
  linarith [mul_le_mul_of_nonneg_right (margin_le j) h.total]
theorem SumBound.sieve (hb : SumBound F Λ C A₁ r₁ B₁ r₂)
    (hd : Interval S₀ Λ Y) (hf : Free I₀ S₀)
    (hi : logN I₀.val ≤ Λ/32) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Estimate (measure (A₁ ×ˢ B₁) (sample F r₁ r₂) S₀ a (collision I₀ r₁ r₂))
      (incidence I₀ A₁ r₁ B₁ r₂) (model a S₀) (exp (-Y/2)*((sizeI I₀)⁻¹ * C)) := by
  have hl : 0 ≤ Λ := by linarith [logN_nonneg (nz I₀)]
  exact (hb.regular hf (by positivity : 0 ≤ Λ/32) (by linarith)).sieve hd hl ha ha'
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {χ ψ φ : Frequency F} {I₁ I₂ : NZ F.K} {𝒳 𝒴 : Finset (Frequency F)}
variable {D₀' G₀' : Finset (Place F.K)} {𝒟 : Finset (Finset (Place F.K))}
variable {A₁ : Finset α} {B₁ : Finset ι₀} {r₁ : α → ℂ} {r₂ : ι₀ → ℂ}
variable {E₁ : Finset (α × ι₀)} {Z₁ : Finset ℂ} {r₃ : ℂ → ℂ}
-- SplitTests
theorem free_unit (S₀ : Finset (Place F.K)) : Free 1 S₀ := by
  intro p _
  apply Ideal.isCoprime_iff_sup_eq.mpr
  change 1 ⊔ p.asIdeal = ⊤
  rw [Ideal.one_eq_top,top_sup_eq]
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
-- SheetSieve
structure Room (P : Finset ℂ) (F : StableField) (H : ℝ) where
  min : 100 ≤ H
  dim : (F.degree:ℝ) ≤ H
  disc : delta F.K ≤ H
  den : ℂ → ℕ
  pos : ∀ x ∈ P, 0 < den x
  den_le : ∀ x ∈ P, (den x:ℝ) ≤ exp H
  ok : ∀ x ∈ P, IsIntegral ℤ ((den x:ℂ)*x)
  cap : ∀ x ∈ P, Capped F x (radius F H (L P.card))
def Ample (P : Finset ℂ) (H : ℝ) := 10000000 * H^4 ≤ L P.card
def High (H Y : ℝ) := 100 * H^4 ≤ Y
def Range (S₀ : Finset (Place F.K)) (Λ Y : ℝ) :=
  ∀ p ∈ S₀, Y < log (primeSize p) ∧ log (primeSize p) ≤ limit Λ
theorem Range.mono (h : Range S₀ Λ Y) (hs : T₀ ⊆ S₀) : Range T₀ Λ Y :=
  fun _ hp => h _ (hs hp)
theorem High.large (h : High H Y) (hh : 100 ≤ H) : 1000000*H^2 ≤ Y := by
  unfold High at h
  nlinarith [mul_le_mul_of_nonneg_right (show 10000 ≤ H^2 by nlinarith) (sq_nonneg H)]
theorem High.lower (h : High H Y) (hh : 100 ≤ H) : 1000 ≤ Y := by
  nlinarith [h.large hh]
theorem High.mono (h : High H Y) (hy : Y ≤ T) : High H T := le_trans h hy
theorem prime_norm_log (p : Place F.K) :
    log (primeSize p) ≤ (F.degree:ℝ)*log (prime p) := by
  have hp : 0 < (prime p:ℝ) := Nat.cast_pos.mpr (natPrime p).pos
  rw [← log_pow]
  exact log_le_log (primeSize_pos _) (by unfold primeSize StableField.degree; exact_mod_cast Levels.norm_le_prime_pow p)
theorem exp_length (hn : 0 < n) : exp (L n) = 2*n :=
  exp_log (by positivity)
namespace Room
section
variable (rm : Room P F H)
include rm
theorem field (hx : x ∈ P) : x ∈ F.K := (rm.cap x hx).mem
theorem lower : 0 < H := by linarith [rm.min]
theorem span (h : Ample P H) : Span F (4*H) (L P.card) := by
  refine ⟨by linarith [rm.min],by linarith [rm.disc,rm.min],by linarith [rm.dim,rm.min],?_⟩
  unfold Ample at h
  linarith [show 0 ≤ H^4 from by positivity]
theorem populated (h : Ample P H) : 0 < P.card := by
  by_contra! hn
  have hl := (rm.span h).large
  have hz : P.card = 0 := by omega
  norm_num [L,hz] at hl
theorem threshold (hy : High H Y) : PrimeMass.threshold F (delta F.K) ≤ Y := by
  apply le_trans _ hy
  unfold PrimeMass.threshold PrimeMass.allowance PrimeMass.height
  have hm := rm.min
  have hh : 0 ≤ H := rm.lower.le
  calc
    _ ≤ H * (H + 2 + H*(3*H+10)) := by
      refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) F.degree)).trans
        (mul_le_mul_of_nonneg_right rm.dim (by positivity : 0 ≤ H + 2 + H*(3*H+10)))
      · apply add_le_add (by linarith [rm.dim])
        exact (mul_le_mul_of_nonneg_left (by linarith [rm.disc] : 3*delta F.K+10 ≤ 3*H+10)
          (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right rm.dim (by positivity))
    _ ≤ _ := by
      have hl : H^3 ≤ H^4 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      have hk : H^2 ≤ H^3 := pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)
      nlinarith
theorem interval (hy : High H Y) (hr : Range S₀ Λ Y) : Interval S₀ Λ Y :=
  ⟨hy.lower rm.min,rm.threshold hy,hr⟩
theorem high_unit (hy : High H Y) (hp : Y < log (primeSize p₀)) :
    exp (3*H) < (prime p₀:ℝ) := by
  apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr (natPrime p₀).pos)).mp
  by_contra! h
  have hb := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) F.degree)
  nlinarith [hy.large rm.min,rm.min,rm.dim,prime_norm_log p₀]
end
end Room
def dil (n : ℕ) (x : ℂ) := (n:ℂ)*x
theorem dil_inj (hn : 0 < n) : Function.Injective (dil n) :=
  fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h
theorem Room.cleared (rm : Room P F H) (hx : x ∈ P) (hd : rm.den x ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) : Whole F (dil n x) (radius F (4*H) (L P.card)) := by
  refine ⟨?_,((rm.cap _ hx).scale n).mono ?_⟩
  · obtain ⟨k,rfl⟩ := hd
    rw [dil,Nat.cast_mul,mul_comm (rm.den x:ℂ),mul_assoc]
    exact (isIntegral_natCast k).mul (rm.ok _ hx)
  · apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    simp only [radius]
    rw [← exp_add,exp_le_exp]; linarith
end
section
open Growth Initial
variable {I J : Ideal (𝓞 F.K)} {M₀ Λ μ ω ε : ℝ}
variable {rm : Room P F H} {m₁ m₂ m₃ : ℕ}
theorem step_nat (p : Place F.K) (hm : 0 < m) :
    Descent.step F (m:ℂ) p = ↑(ord p (principal (m:𝓞 F.K))) := by
  simpa only [map_natCast] using step_eval (F := F) (Nat.cast_ne_zero.mpr hm.ne' :
    (m : 𝓞 F.K) ≠ 0) p
theorem nat_unit (hm : 0 < m) (hu : m < prime p₀) : Descent.step F (m:ℂ) p₀ = 0 := by
  rw [step_nat _ hm]
  have h : ¬1 ≤ ord p₀ (principal (m:𝓞 F.K)) :=
    mt (natural_order p₀ hm.ne').mp (fun h => (not_le.mpr hu) (Nat.le_of_dvd hm h))
  omega
theorem scale_step (hx : x ∈ F.K) (hn : x ≠ 0) (hm : 0 < m) (hu : m < prime p₀) :
    Descent.step F (dil m x) p₀ = Descent.step F x p₀ := by
  rw [dil,step_mul (show (m:ℂ) ∈ F.K by simp) hx (Nat.cast_ne_zero.mpr hm.ne') hn,
    nat_unit hm hu,zero_add]
def Hit (F : StableField) (s : Segment) (p : Place F.K) : Prop :=
  vec s = 0 ∨ 1 ≤ Descent.step F (vec s) p
def mark (F : StableField) (s : Segment) (p : Place F.K) : ℝ :=
  if Hit F s p then 1 else 0
def value (F : StableField) (a : ℝ) (S : Finset (Place F.K)) (s : Segment) :=
  survive a S (mark F s)
def Pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :=
  ∀ p ∈ S, ¬Hit F s p
def kept (F : StableField) (S : Finset (Place F.K)) (D : Finset Segment) :=
  D.filter (Pass F S)
def pass (F : StableField) (S : Finset (Place F.K)) (P : Finset ℂ) :=
  kept F S (P ×ˢ P)
theorem value_pass (F : StableField) (S : Finset (Place F.K)) (s : Segment) :
    value F 1 S s = if Pass F S s then 1 else 0 := by
  have e (p : Place F.K) : (1 - 1 * mark F s p) = if ¬Hit F s p then 1 else 0 := by
    unfold mark; split <;> simp_all
  unfold value survive Bonferroni.avoid Bonferroni.scale
  simp_rw [e]
  rw [prod_boole]; exact if_congr Iff.rfl rfl rfl
theorem label_mark (hx : x ∈ integral F) (hy : y ∈ integral F) (p : Place F.K) :
    reprZ F x - reprZ F y ∈ p.asIdeal ↔ Hit F (x,y) p := by
  have e : (packet {p} 1).val = p.asIdeal := by simp [packet_val]
  rw [← e,← Ideal.Quotient.eq,eq_comm]
  change Signal.label F 1 {p} y = Signal.label F 1 {p} x ↔ y-x = 0 ∨ 1 ≤ Descent.step F (y-x) p
  by_cases he : y = x
  · simp [he]
  rw [single_one hy hx he,mem_supp ((integral F).sub_mem hy hx) (sub_ne_zero.mpr he),
    or_iff_right (sub_ne_zero.mpr he)]
theorem sample_scale (hx : x ∈ F.K) (hy : y ∈ F.K)
    (hx' : dil m x ∈ integral F) (hy' : dil m y ∈ integral F)
    (hm : 0 < m) (hu : m < prime p₀) :
    sample F (dil m) (dil m) (x,y) p₀ = mark F (x,y) p₀ := by
  have e : Hit F (dil m x,dil m y) p₀ ↔ Hit F (x,y) p₀ := by
    unfold Hit vec
    simp only [dil,← mul_sub]
    by_cases he : y-x = 0
    · simp [he]
    have h : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [or_iff_right (mul_ne_zero h he),or_iff_right he]
    rw [show (m:ℂ)*(y-x) = dil m (y-x) from rfl,scale_step (F.K.sub_mem hy hx) he hm hu]
  unfold sample mark
  simp only [label_mark hx' hy',e]
theorem Estimate.collect {ι α : Type} [DecidableEq ι] {I : Finset ι} {U : Finset α}
    {g : α → ι} {f e : α → ℝ} (hg : ∀ x ∈ U, g x ∈ I)
    (h : ∀ i ∈ I, Estimate (∑ x ∈ U with g x = i, f x) (∑ x ∈ U with g x = i, e x) μ ε) :
    Estimate (∑ x ∈ U, f x) (∑ x ∈ U, e x) μ (I.card*ε) := by
  unfold Estimate at *
  rw [← sum_fiberwise_of_maps_to hg f,← sum_fiberwise_of_maps_to hg e,sum_mul,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_const,nsmul_eq_mul]
def names (H : ℝ) := Icc 1 ⌊exp H⌋₊
theorem names_le (H : ℝ) : ((names H).card:ℝ) ≤ exp H := by
  simp only [names,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le (exp_pos _).le
theorem names_prop (h : m ∈ names H) : 0 < m ∧ (m:ℝ) ≤ exp H :=
  ⟨(mem_Icc.mp h).1, (Nat.cast_le.mpr (mem_Icc.mp h).2).trans (Nat.floor_le (exp_pos _).le)⟩
namespace Room
section
variable (rm : Room P F H)
def sheet (U : Finset ℂ) (m : ℕ) := U.filter (rm.den · = m)
def tag (s : Segment) := (rm.den s.1,rm.den s.2)
def common (s : Segment) := rm.den s.1 * rm.den s.2
def clearedVec (s : Segment) := dil (rm.common s) (vec s)
def integer (s : Segment) := reprZ F (rm.clearedVec s)
def test (I₀ : NZ F.K) (s : Segment) : ℝ := if rm.integer s ∈ I₀.val then 1 else 0
theorem test_nonneg (I₀ : NZ F.K) (s : Segment) : 0 ≤ rm.test I₀ s := by
  unfold test; split <;> simp
theorem name (hx : x ∈ P) : rm.den x ∈ names H :=
  mem_Icc.mpr ⟨rm.pos x hx,Nat.le_floor (rm.den_le x hx)⟩
theorem pair_name (hx : s ∈ P ×ˢ P) : rm.tag s ∈ names H ×ˢ names H :=
  mem_product.mpr ⟨rm.name (mem_product.mp hx).1,rm.name (mem_product.mp hx).2⟩
theorem range_sheet (U : Finset ℂ) (m : ℕ) : rm.sheet U m ⊆ U := filter_subset _ _
theorem tag_split (U V : Finset ℂ) (i : ℕ × ℕ) :
    ((U ×ˢ V).filter fun s => rm.tag s = i) = rm.sheet U i.1 ×ˢ rm.sheet V i.2 := by
  ext s
  simp only [sheet,tag,mem_filter,mem_product,Prod.ext_iff]
  tauto
theorem sheet_whole (hu : U ⊆ P) (hx : x ∈ rm.sheet U m) (hd : m ∣ n)
    (hn : (n:ℝ) ≤ exp (3*H)) :
    Whole F (dil n x) (radius F (4*H) (L P.card)) :=
  rm.cleared (hu (mem_filter.mp hx).1) (by rwa [(mem_filter.mp hx).2]) hn
theorem common_pos (hs : s ∈ P ×ˢ P) : 0 < rm.common s :=
  Nat.mul_pos (rm.pos _ (mem_product.mp hs).1) (rm.pos _ (mem_product.mp hs).2)
theorem common_le (hs : s ∈ P ×ˢ P) : (rm.common s:ℝ) ≤ exp (2*H) := by
  rw [common,Nat.cast_mul,two_mul,exp_add]
  exact mul_le_mul (rm.den_le _ (mem_product.mp hs).1) (rm.den_le _ (mem_product.mp hs).2)
    (Nat.cast_nonneg _) (exp_pos _).le
theorem sample_clear (hy : High H Y) (hr : Range S₀ Λ Y) (hx : x ∈ P) (hy' : y ∈ P)
    (h₁ : rm.den x ∣ n) (h₂ : rm.den y ∣ n) (hn : 0 < n) (hl : (n:ℝ) ≤ exp (3*H))
    (a : ℝ) :
    survive a S₀ (sample F (dil n) (dil n) (x,y)) = value F a S₀ (x,y) := by
  apply prod_congr rfl
  intro p hp
  have hs : n < prime p := by exact_mod_cast hl.trans_lt (rm.high_unit hy (hr p hp).1)
  rw [Bonferroni.scale,Bonferroni.scale,sample_scale (rm.field hx) (rm.field hy')
    (whole_in (rm.cleared hx h₁ hl)) (whole_in (rm.cleared hy' h₂ hl)) hn hs]
theorem test_eq (hs : s ∈ P ×ˢ P) (hn : rm.common s = n) (I₀ : NZ F.K) :
    rm.test I₀ s = collision I₀ (dil n) (dil n) s := by
  subst n
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have ht : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.lower]))
  have xh := whole_in (rm.cleared hx (dvd_mul_right _ _) ht)
  have yh := whole_in (rm.cleared hy (dvd_mul_left _ _) ht)
  change dil (rm.common s) s.1 ∈ integral F at xh
  change dil (rm.common s) s.2 ∈ integral F at yh
  have e : rm.integer s = -(reprZ F (dil (rm.common s) s.1) -
      reprZ F (dil (rm.common s) s.2)) := by
    apply F.evalC_injective
    rw [integer,clearedVec,vec,dil,mul_sub]
    rw [map_neg,map_sub,eval_rep xh,eval_rep yh,neg_sub]
    exact eval_rep ((integral F).sub_mem yh xh)
  unfold test collision
  rw [e,Submodule.neg_mem_iff]
set_option maxHeartbeats 1400000 in
theorem fixed (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    let D := (U ×ˢ V).filter fun s => rm.tag s = i
    Estimate (∑ s ∈ D, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ D, rm.test I₀ s) (model a S₀)
      (exp (-Y/2)*((sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2) *
        (√(U.card:ℝ) * √(V.card:ℝ))))) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hu hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole hv hx ha₂ hl)
  have hs := hb.sieve (rm.interval hy hr) hf hi ha ha'
  let D := rm.sheet U i.1 ×ˢ rm.sheet V i.2
  have he (s : Segment) (hs : s ∈ D) :
      rm.test I₀ s = collision I₀ (dil n) (dil n) s ∧
      value F a S₀ s = survive a S₀ (sample F (dil n) (dil n) s) := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    obtain ⟨hx,hx'⟩ := mem_filter.mp h₁
    obtain ⟨ht,ht'⟩ := mem_filter.mp h₂
    exact ⟨rm.test_eq (mem_product.mpr ⟨hu hx,hv ht⟩) (by rw [common,hx',ht']) _,
      (rm.sample_clear hy hr (hu hx) (hv ht) (by rwa [hx']) (by rwa [ht']) hp hl a).symm⟩
  have he₁ : (∑ s ∈ D, rm.test I₀ s * value F a S₀ s) =
      measure D (sample F (dil n) (dil n)) S₀ a (collision I₀ (dil n) (dil n)) :=
    sum_congr rfl fun s hs => congrArg₂ (· * ·) (he s hs).1 (he s hs).2
  have he₂ : (∑ s ∈ D, rm.test I₀ s) =
      ∑ s ∈ D, collision I₀ (dil n) (dil n) s :=
    sum_congr rfl fun s hs => (he s hs).1
  rw [tag_split]
  dsimp only
  rw [he₁,he₂]
  apply hs.weaken (model_pos _ _).le
  have := sizeI_pos I₀
  gcongr
  · exact rm.range_sheet _ _
  · exact rm.range_sheet _ _
include rm in
theorem pair_error (hh : Ample P H) (hy : High H Y) :
    (((names H ×ˢ names H).card:ℝ)*exp (-Y/2))*exp (L P.card+4*(4*H)^2)
      ≤ exp (-Y/3)*P.card := by
  have hn := (rm.span hh).large
  rw [card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have hl : ((names H).card:ℝ)*(names H).card*exp (-Y/2)*exp (4*(4*H)^2)*2 ≤
      exp (-Y/3) := by
    apply le_trans (b := exp H * exp H * exp (-Y/2)*exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [hy.large rm.min,rm.min]
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) P.card)]
theorem extra_sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : Free I₀ S₀) (hi : logN I₀.val ≤ L P.card/32)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, rm.test I₀ s * value F a S₀ s)
      (∑ s ∈ U ×ˢ V, rm.test I₀ s) (model a S₀)
      (exp (-Y/3)*P.card*((sizeI I₀)⁻¹ * (√(U.card:ℝ) * √(V.card:ℝ)))) := by
  apply (Estimate.collect (fun _ hs => rm.pair_name (product_subset_product hu hv hs))
    (fun _ h => rm.fixed hh hy hr ha ha' hf hi hu hv h)).weaken (model_pos _ _).le
  have := sizeI_pos I₀
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (rm.pair_error hh hy) (by positivity))
theorem one (s : Segment) : rm.test 1 s = 1 := by
  unfold test
  change (if _ ∈ (1 : Ideal (𝓞 F.K)) then _ else _) = _
  rw [Ideal.one_eq_top,if_pos Submodule.mem_top]
include rm in
theorem sieve (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate (∑ s ∈ U ×ˢ V, value F a S₀ s) (U.card*V.card) (model a S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  have hi : logN (1 : NZ F.K).val ≤ L P.card/32 := by
    change logN (1 : Ideal (𝓞 F.K)) ≤ _
    rw [logN,map_one,Nat.cast_one,log_one]
    linarith [(rm.span hh).large]
  simpa only [rm.one,one_mul,sum_const,nsmul_eq_mul,mul_one,sizeI_one,inv_one,
    card_product,Nat.cast_mul] using rm.extra_sieve hh hy hr ha ha' (free_unit _) hi hu hv
end
end Room
-- HighSieve
theorem omega_pos (T : Finset (Place L₀)) : 0 < passingRate T := exp_pos _
theorem mem_kept : s ∈ kept F S₀ E ↔ s ∈ E ∧ Pass F S₀ s := mem_filter
theorem mem_pass : s ∈ pass F S₀ P ↔ s ∈ P ×ˢ P ∧ Pass F S₀ s := mem_filter
theorem kept_mono (hs : T₀ ⊆ S₀) (he : E ⊆ D) :
    kept F S₀ E ⊆ kept F T₀ D := fun s h => by
  obtain ⟨ht,hh⟩ := mem_kept.mp h
  exact mem_kept.mpr ⟨he ht,fun _ hp => hh _ (hs hp)⟩
theorem value_sum (F : StableField) (S₀ : Finset (Place F.K)) (E : Finset Segment) :
    ∑ s ∈ E, value F 1 S₀ s = ((kept F S₀ E).card:ℝ) := by
  simp only [value_pass,sum_boole,kept]
namespace Room
section
variable (rm : Room P F H)
include rm
theorem rectangle (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hv : V ⊆ P) :
    Estimate ((kept F S₀ (U ×ˢ V)).card:ℝ) (U.card*V.card) (passingRate S₀)
      (exp (-Y/3)*P.card*(√(U.card:ℝ) * √(V.card:ℝ))) := by
  simpa only [value_sum,model,one_mul,passingRate] using
    (sieve (rm := rm) hh hy hr zero_le_one le_rfl hu hv)
theorem plain (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) (hu : U ⊆ P) :
    Estimate ((pass F S₀ U).card:ℝ) (U.card^2) (passingRate S₀)
      (exp (-Y/3)*P.card*U.card) := by
  have h := rectangle (rm := rm) hh hy hr hu hu
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg _),← sq] at h
end
end Room
def raiseTo (S₀ : Finset (Place L₀)) (Z : ℝ) :=
  S₀.filter fun p => Z < log (primeSize p)
theorem above_range (h : Range S₀ Λ Y) (Z : ℝ) :
    Range (raiseTo S₀ Z) Λ Z :=
  fun _ hp => ⟨(mem_filter.mp hp).2,(h _ (mem_filter.mp hp).1).2⟩
theorem vol_interval (hd : PrimeMass.threshold F (delta F.K) ≤ Y)
    (hy : 1 ≤ Y) (hz : Y ≤ Z)
    (h : ∀ p ∈ S₀, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z) :
    volume S₀ ≤ log (Z/Y) + 13 := by
  simpa only [volume,chance,one_div] using PrimeMass.mertens le_rfl hy hd hz h
theorem raise_bound (hi : Interval S₀ Λ Y) (hz : Y ≤ Z) :
    passingRate (raiseTo S₀ Z) ≤ passingRate S₀ * (exp 13 * (Z/Y)) := by
  have hl : 1 ≤ Y := by linarith [hi.start]
  have hm : ∀ p ∈ S₀ \ raiseTo S₀ Z, Y ≤ log (primeSize p) ∧ log (primeSize p) ≤ Z := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    exact ⟨(hi.range _ h).1.le,not_lt.mp fun he => h' (mem_filter.mpr ⟨h,he⟩)⟩
  have hv := vol_interval hi.good hl hz hm
  have he : volume (S₀ \ raiseTo S₀ Z) = volume S₀ - volume (raiseTo S₀ Z) :=
    sum_sdiff_eq_sub (filter_subset _ _)
  have hp : 0 < Z/Y := div_pos (by linarith) (by linarith)
  rw [he] at hv
  unfold passingRate
  rw [← exp_log hp,← exp_add,← exp_add,exp_le_exp]
  linarith
namespace Room
section
variable (rm : Room P F H)
include rm
set_option maxHeartbeats 1400000 in
theorem dense_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : P.card*exp (-X) ≤ U.card) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * (exp 16 * (1 + X/Y)) * U.card^2 := by
  let Z := Y + 3*X
  have hz : Y ≤ Z := by unfold Z; linarith
  have hd' := plain (rm := rm) hh (hy.mono hz) (above_range hr _) hu
  have hs : exp (-Z/3)*P.card ≤ U.card := by
    rw [mul_comm]
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply exp_le_exp.mpr
    unfold Z
    linarith [hy.lower rm.min]
  have h₁ : pass F S₀ U ⊆ pass F (raiseTo S₀ Z) U :=
    kept_mono (filter_subset _ _) (Subset.refl _)
  have h₂ : 1.05*(U.card:ℝ)^2+exp (-Z/3)*P.card*U.card ≤ 3*U.card^2 := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) U.card),
      sq_nonneg (U.card:ℝ)]
  apply (Nat.cast_le.mpr (card_le_card h₁)).trans
  apply hd'.upper.trans
  have hy' : 0 < Y := by linarith [hy.lower rm.min]
  have hz' : 0 < Z := hy'.trans_le hz
  apply (mul_le_mul (raise_bound (rm.interval hy hr) hz) h₂ (by positivity)
    (mul_nonneg (omega_pos _).le (by positivity))).trans
  have he : 9*exp 13 ≤ exp 16 := by
    have h9 : (9:ℝ) ≤ exp 3 := by
      have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.5)
        (by linarith [exp_one_gt_d9] : (2.5:ℝ) ≤ exp 1) 3
      rw [← exp_nat_mul] at ht
      norm_num at ht
      linarith
    rw [show (16:ℝ) = 3+13 by norm_num,exp_add]
    gcongr
  have h₃ : exp 13*(Z/Y)*3 ≤ exp 16*(1+X/Y) := by
    rw [show Z/Y = 1+3*(X/Y) by unfold Z; field_simp]
    linarith [mul_le_mul_of_nonneg_right he (div_nonneg hx hy'.le),exp_pos 13]
  linarith [mul_le_mul_of_nonneg_right h₃ (mul_nonneg (omega_pos S₀).le (sq_nonneg (U.card:ℝ)))]
set_option maxHeartbeats 1400000 in
theorem thin_pass (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hu : U ⊆ P) (hx : 0 ≤ X) (hd : (U.card:ℝ) ≤ P.card*exp (-X)) :
    ((pass F S₀ U).card:ℝ) ≤ passingRate S₀ * exp (18-X/2) * P.card * U.card := by
  by_cases hc : U.card = 0
  · have h0 := card_eq_zero.mp hc
    simp [h0,pass,kept]
  have hn := rm.populated hh
  have hu' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  let Z := log (P.card/U.card:ℝ)
  have hp : 0 < (P.card/U.card:ℝ) := by positivity
  have he : (P.card:ℝ)*exp (-Z) = U.card := by
    unfold Z; rw [exp_neg,exp_log hp]; field_simp
  have hz : X ≤ Z := by
    rw [← neg_le_neg_iff,← exp_le_exp]
    exact le_of_mul_le_mul_left (he.le.trans hd) (Nat.cast_pos.mpr hn)
  have hy' := hy.lower rm.min
  have ha : (1+Z/Y)*exp 16*exp (-Z) ≤ exp (18-X/2) := by
    have hh : 1+Z/Y ≤ 2*exp (Z/2) := by
      linarith [div_le_self (hx.trans hz) (by linarith : 1 ≤ Y),add_one_le_exp (Z/2)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (exp_pos _).le) (exp_pos _).le).trans
    rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
    apply (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 2] : 2 ≤ exp 2)
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith
  refine (dense_pass (rm := rm) hh hy hr hu (hx.trans hz) he.le).trans ?_
  have hh' := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ passingRate S₀ * P.card * U.card by have := omega_pos S₀; positivity)
  linarith [congrArg (fun z => passingRate S₀ * (1+Z/Y)*exp 16*U.card*z) he]
end
end Room
theorem Interval.volume_le (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) :
    volume S₀ ≤ log Λ - log Y + 13 := by
  have hy : 0 < Y := by linarith [hi.start]
  rw [← log_div (hy.trans_le hl).ne' hy.ne']
  exact vol_interval hi.good (by linarith [hi.start]) hl (fun p hp =>
    ⟨(hi.range p hp).1.le,(hi.range p hp).2.trans (by unfold limit; linarith)⟩)
theorem half_density (hi : Interval S₀ Λ Y) (hl : Y ≤ Λ) (hf : Half F S₀ T₀) :
    exp (log Y/2 - 7) ≤ passingRate T₀ * √Λ := by
  have hy : 0 < Y := by linarith [hi.start]
  have hp := hy.trans_le hl
  have hm := omega_pos T₀
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_mul hm.ne'
    (Real.sqrt_pos.mpr hp).ne',passingRate,log_exp,log_sqrt hp.le]
  linarith [hi.volume_le hl,hf.balance]
theorem tiny_error (hy : 1000 ≤ Y) : exp (-Y/3) ≤ 1/100 := by
  rw [show -Y/3 = -(Y/3) by ring,exp_neg,inv_eq_one_div]
  gcongr
  linarith [add_one_le_exp (Y/3)]
namespace Room
section
variable (rm : Room P F H)
include rm
theorem total (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y) :
    0.9*passingRate S₀*P.card^2 ≤ ((pass F S₀ P).card:ℝ) ∧
      ((pass F S₀ P).card:ℝ) ≤ 1.1*passingRate S₀*P.card^2 := by
  have h := plain (rm := rm) hh hy hr (Subset.refl _)
  have hp : 0 ≤ passingRate S₀*P.card^2 := by have := omega_pos S₀; positivity
  have he := mul_le_mul_of_nonneg_right (tiny_error (hy.lower rm.min)) hp
  constructor <;> linarith [h.lower,h.upper]
end
end Room
namespace Terminal
section
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}
-- SmoothException
def below (K : Type) [Field K] [NumberField K] (Y : ℝ) :=
  places K (exp Y)
theorem below_iff {p : Place L₀} : p ∈ below L₀ Y ↔ log (primeSize p) ≤ Y :=
  mem_places.trans (log_le_iff_le_exp (primeSize_pos p)).symm
def smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) := Supported (below L₀ Y) I
def part (Y : ℝ) (I : Ideal (𝓞 L₀)) := prescribed (below L₀ Y) (fun p => ord p I)
theorem part_ord (Y : ℝ) (I : Ideal (𝓞 L₀)) (p : Place L₀) :
    ord p (part Y I).val = if log (primeSize p) ≤ Y then ord p I else 0 := by
  rw [part,prescribed_order]; simp only [below_iff]
theorem part_smooth (Y : ℝ) (I : Ideal (𝓞 L₀)) : smooth Y (part Y I).val := by
  refine ⟨nonZeroDivisors.ne_zero (part Y I).property,?_⟩
  intro p hp
  by_contra h
  have hz : ord p (part Y I).val = 0 := by rw [part_ord,if_neg (mt below_iff.mpr h)]
  exact multiplicity_eq_zero.mp hz hp
theorem coprime_places {p q : Place L₀} (hp : p ≠ q) : IsCoprime p.asIdeal q.asIdeal :=
  Ideal.isCoprime_iff_sup_eq.mpr (p.isMaximal.coprime_of_ne q.isMaximal
    (fun he => hp (IsDedekindDomain.HeightOneSpectrum.ext he)))
theorem part_dvd (Y : ℝ) (I : Ideal (𝓞 L₀)) : (part Y I).val ∣ I := by
  rw [← (part_smooth Y I : Supported _ _).fact]
  refine prod_dvd_of_coprime (fun _ _ _ _ he => (coprime_places he).pow) ?_
  intro p hp
  rw [part_ord,if_pos (below_iff.mp hp)]
  exact pow_multiplicity_dvd _ _
theorem smooth.sub (hs : smooth Y I) (hj : J ∣ I) : smooth Y J :=
  ⟨ne_zero_of_dvd_ne_zero hs.1 hj,fun p hp => hs.2 p (hp.trans hj)⟩
theorem smooth.free (hs : smooth Y I₀.val) (hr : Range S₀ Λ Y) : Free I₀ S₀ := by
  intro p hp
  have hh : p ∉ below F.K Y := mt below_iff.mp (not_le.mpr (hr p hp).1)
  rw [← (hs : Supported _ _).fact]
  exact IsCoprime.prod_left fun q hq => (coprime_places (by rintro rfl; contradiction)).pow_left
set_option maxHeartbeats 1400000 in
theorem smooth.divisor (hs : smooth Y I) (hy : 0 ≤ Y) (hz : 0 < Z) (hb : Z ≤ logN I) :
    ∃ J₀ : NZ F.K, J₀.val ∣ I ∧ smooth Y J₀.val ∧ Z ≤ logN J₀.val ∧ logN J₀.val ≤ Z+Y := by
  induction hN : Ideal.absNorm I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases ha : logN I ≤ Z+Y
    · exact ⟨⟨I,mem_nonZeroDivisors_of_ne_zero hs.1⟩,dvd_refl I,hs,hb,ha⟩
    have hd : ∃ p ∈ below F.K Y, p.asIdeal ∣ I := by
      by_contra! hu
      have h : logN I = 0 := by
        rw [(hs : Supported _ _).cost]
        exact sum_eq_zero fun p hp => by rw [ord,multiplicity_eq_zero.mpr (hu p hp)]; simp
      linarith
    obtain ⟨p,hp,J,hj⟩ := hd
    have hdiv : J ∣ I := hj.symm ▸ dvd_mul_left J p.asIdeal
    have ht := hs.sub hdiv
    have hv : logN I = log (primeSize p)+logN J := by
      rw [hj,logN_mul p.prime.ne_zero ht.1]; rfl
    have hu : Ideal.absNorm J < n := by
      rw [← hN]
      apply Nat.cast_lt (α := ℝ) |>.mp
      rw [← exp_logN hs.1,← exp_logN ht.1,exp_lt_exp]; linarith [log_prime p]
    obtain ⟨K',h₁,h₂,h₃,h₄⟩ := ih _ hu ht (by linarith [below_iff.mp hp]) rfl
    exact ⟨K',h₁.trans hdiv,h₂,h₃,h₄⟩
theorem rankin_debt {p : Place L₀} (hy : 2 ≤ Y) (hp : p ∈ below L₀ Y) :
    debt (1-1/Y) p ≤ 15*(prime p:ℝ)⁻¹ := by
  let x := (1-1/Y)*log (primeSize p)
  have hy' : 0 < Y := by linarith
  have ha : 1/2 ≤ 1-1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hx : 1/4 ≤ x := by unfold x; nlinarith [log_prime p]
  have ht : 5/4 ≤ exp x := by linarith [add_one_le_exp x]
  have hx' : log (primeSize p) ≤ 1 + x := by
    unfold x
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(div_le_one hy').mpr (below_iff.mp hp)]
  have hq : primeSize p ≤ 3 * exp x := by
    apply le_trans ((log_le_iff_le_exp (primeSize_pos _)).mp hx')
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le
  change 1/(exp x-1) ≤ _
  rw [← div_eq_mul_inv,(div_le_div_iff₀ (by linarith : 0 < exp x - 1) (rat_pos p))]
  linarith [rat_size p]
set_option maxHeartbeats 1400000 in
theorem smooth_sum (hy : 2 ≤ Y) (hs : ∀ I ∈ 𝒜, smooth Y I.val)
    (hz : ∀ I ∈ 𝒜, Z ≤ logN I.val) :
    ∑ I ∈ 𝒜, (sizeI I)⁻¹ ≤ exp (15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 0 < Y := by linarith
  have ha : 0 < 1 - 1/Y := by linarith [one_div_le_one_div_of_le (by norm_num) hy]
  have hp : ∀ p ∈ below F.K Y, log (prime p) ≤ Y := fun p hp =>
    (log_le_log (rat_pos _) (rat_size _)).trans (below_iff.mp hp)
  have h1 : ∑ p ∈ below F.K Y, debt (1-1/Y) p ≤ 15*((12+8*log (Y+1))*deg F.K) := by
    apply (sum_le_sum (fun p h => rankin_debt hy h)).trans
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (prime_sum hy'.le hp) (by norm_num)
  let A := 𝒜.image Subtype.val
  have hA : ∀ I ∈ A, Supported (below F.K Y) I := by
    intro I h
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
    exact hs _ hJ
  have h2 := (harmonic_bound hA ha).trans (exp_le_exp.mpr h1)
  unfold A at h2
  rw [sum_image Subtype.val_injective.injOn] at h2
  rw [exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  apply le_trans _ h2
  refine sum_le_sum fun I hI => ?_
  have e : exp (logN I.val) = sizeI I := exp_logN (nz I)
  rw [← e,← exp_neg,← exp_add,exp_le_exp]
  rw [neg_mul,sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith [div_le_div_of_nonneg_right (hz I hI) hy'.le]
set_option maxHeartbeats 1400000 in
theorem fixed_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) {i : ℕ × ℕ} (hn : i ∈ names H ×ˢ names H) :
    ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s ≤
      (sizeI I₀)⁻¹ * (exp (L P.card+4*(4*H)^2)*P.card) := by
  obtain ⟨hi₁,hi₂⟩ := mem_product.mp hn
  let n := i.1*i.2
  have hp : 0 < n := Nat.mul_pos (names_prop hi₁).1 (names_prop hi₂).1
  have hl : (n:ℝ) ≤ exp (3*H) := by
    unfold n; rw [Nat.cast_mul]
    apply (mul_le_mul (names_prop hi₁).2 (names_prop hi₂).2 (Nat.cast_nonneg _) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]; linarith [rm.lower]
  have ha₁ : i.1 ∣ n := dvd_mul_right _ _
  have ha₂ : i.2 ∣ n := dvd_mul_left _ _
  have hb := (rm.span hh).pair (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₁ hl) (dil_inj hp).injOn
    (fun _ hx => rm.sheet_whole (Subset.refl P) hx ha₂ hl)
  have hs := hb.incidence_bound (I₀ := I₀) (by linarith [(rm.span hh).large])
  have ht : ∑ s ∈ P ×ˢ P with rm.tag s = i, rm.test I₀ s =
      incidence I₀ (rm.sheet P i.1) (dil n) (rm.sheet P i.2) (dil n) := by
    rw [incidence,← rm.tag_split]
    refine sum_congr rfl fun s h => rm.test_eq (mem_filter.mp h).1 ?_ _
    exact congrArg (fun t => t.1*t.2) (mem_filter.mp h).2
  rw [ht]
  apply hs.trans
  have := sizeI_pos I₀
  have hh' : (P.card:ℝ) = √(P.card:ℝ)*√(P.card:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
  conv_rhs => rw [hh']
  gcongr <;> exact rm.range_sheet _ _
theorem all_test (rm : Room P F H) (hh : Ample P H)
    (hi : logN I₀.val ≤ L P.card/32) :
    ∑ s ∈ P ×ˢ P, rm.test I₀ s ≤
      exp (70*H^2)*P.card^2*(sizeI I₀)⁻¹ := by
  rw [← sum_fiberwise_of_maps_to (g := rm.tag) (fun _ h => rm.pair_name h)]
  apply (sum_le_sum (fun i hi' => fixed_test rm hh hi hi')).trans
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,exp_add,exp_length (rm.populated hh)]
  have h : ((names H).card:ℝ)*(names H).card*exp (4*(4*H)^2)*2 ≤ exp (70*H^2) := by
    apply le_trans (b := exp H * exp H * exp (4*(4*H)^2)*exp 1)
    · gcongr <;> first | exact names_le _ | linarith [add_one_le_exp 1]
    simp only [← exp_add,exp_le_exp]
    nlinarith [rm.min]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (P.card:ℝ)^2*(sizeI I₀)⁻¹)]
set_option maxHeartbeats 1400000 in
theorem pass_test (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hi : logN I₀.val ≤ L P.card/32) (hf : Free I₀ S₀) :
    ∑ s ∈ pass F S₀ P, rm.test I₀ s ≤
      (passingRate S₀*P.card^2) * exp (71*H^2) * (sizeI I₀)⁻¹ := by
  have hs := (rm.extra_sieve hh hy hr zero_le_one le_rfl hf hi
    (Subset.refl _) (Subset.refl _)).upper
  have e : ∑ s ∈ P ×ˢ P, rm.test I₀ s * value F 1 S₀ s =
      ∑ s ∈ pass F S₀ P, rm.test I₀ s := by
    simp only [value_pass,mul_ite,mul_one,mul_zero,pass,kept,sum_filter]
  rw [e,model,one_mul,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  have hp : 0 ≤ passingRate S₀ := (omega_pos _).le
  change _ ≤ passingRate S₀ * _ at hs
  apply hs.trans
  have h : 1.05*exp (70*H^2) + exp (-Y/3) ≤ exp (71*H^2) := by
    rw [show 71*H^2 = H^2+70*H^2 by ring,exp_add]
    have he : 3 ≤ exp (H^2) := by nlinarith [rm.min,add_one_le_exp (H^2)]
    have he' : 1 ≤ exp (70*H^2) := one_le_exp_iff.mpr (by positivity)
    nlinarith [tiny_error (hy.lower rm.min)]
  have := sizeI_pos I₀
  linarith [mul_le_mul_of_nonneg_left (all_test rm hh hi) hp,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ passingRate S₀*P.card^2*(sizeI I₀)⁻¹)]
def low (rm : Room P F H) (Y : ℝ) (s : Segment) := part Y (principal (rm.integer s))
set_option maxHeartbeats 1400000 in
theorem bad_support (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hs : D ⊆ pass F S₀ P) (hb : ∀ s ∈ D, Z ≤ logN (low rm Y s).val) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 *
      exp (71*H^2 + 15*((12+8*log (Y+1))*deg F.K) - Z/Y) := by
  have hy' : 2 ≤ Y := by linarith [hy.lower rm.min]
  have he (s : D) := (part_smooth Y (principal (rm.integer s.val))).divisor
    (by linarith) hz (hb s.val s.property)
  choose f hf using he
  let 𝒜 := D.attach.image f
  have ok (I) (hi : I ∈ 𝒜) : smooth Y I.val ∧ Z ≤ logN I.val ∧ logN I.val ≤ Z+Y := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    exact (hf s).2
  have all (s) (h : s ∈ D) : ∃ I ∈ 𝒜, rm.test I s = 1 := by
    let x : D := ⟨s,h⟩
    have hi : (f x).val ∣ principal (rm.integer s) := (hf x).1.trans (part_dvd Y _)
    exact ⟨f x,mem_image_of_mem f (mem_attach D x),
      if_pos (Ideal.dvd_span_singleton.mp hi)⟩
  let R := passingRate S₀ * P.card^2
  apply le_trans (b := ∑ I ∈ 𝒜, R * exp (71*H^2) * (sizeI I)⁻¹)
  · apply cover_sum (fun s I => rm.test I s = 1) all
    intro I hI D' hD' hd'
    obtain ⟨hi,_,hk⟩ := ok I hI
    have hd : (D'.card:ℝ) = ∑ s ∈ D', rm.test I s := by
      rw [sum_congr rfl hd',sum_const,nsmul_eq_mul,mul_one]
    rw [hd]
    exact (sum_le_sum_of_subset_of_nonneg (hD'.trans hs)
      (fun s _ _ => rm.test_nonneg I s)).trans (pass_test rm hh hy hr (hk.trans hl) (hi.free hr))
  rw [← mul_sum,sub_eq_add_neg,add_assoc,exp_add (71*H^2),← mul_assoc]
  have h0 : 0 ≤ R := mul_nonneg (omega_pos _).le (by positivity)
  exact mul_le_mul_of_nonneg_left
    (smooth_sum hy' (fun I hi => (ok I hi).1) (fun I hi => (ok I hi).2.1)) (by positivity)
theorem small_orders (rm : Room P F H) (hh : Ample P H)
    (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hz : 0 < Z) (hl : Z+Y ≤ L P.card/32)
    (hgain : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y) :
    ((pass F S₀ P).filter (fun s => Z < logN (low rm Y s).val)).card ≤
      passingRate S₀*P.card^2 * exp (-X) := by
  refine (bad_support rm hh hy hr hz hl (filter_subset _ _)
    (fun _ h => (mem_filter.mp h).2.le)).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg (omega_pos _).le (by positivity))
-- TerminalCleanup
def embAt (σ : F.K →+* ℂ) (z : ℂ) := σ (pick F z)
theorem embAt_sub (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x-y) = embAt σ x - embAt σ y := by
  rw [embAt,pick_sub hx hy,map_sub]; rfl
theorem embAt_mul (σ : F.K →+* ℂ) (hx : x ∈ F.K) (hy : y ∈ F.K) :
    embAt σ (x*y) = embAt σ x * embAt σ y := by
  rw [embAt,pick_mul hx hy,map_mul]; rfl
theorem embAt_cast (σ : F.K →+* ℂ) (n : ℕ) : embAt σ n = n := by
  have h : pick F (n:ℂ) = n := F.K.subtype.injective
    ((pick_spec (by simp)).trans (map_natCast F.K.subtype n).symm)
  rw [embAt,h,map_natCast]
theorem embAt_eval (σ : F.K →+* ℂ) (z : 𝓞 F.K) : embAt σ (F.evalC z) = emb σ z := by
  have h : pick F (F.evalC z) = (z:F.K) :=
    F.K.subtype.injective (pick_spec (eval_in F z |> in_K))
  rw [embAt,h]; rfl
theorem embAt_dil (σ : F.K →+* ℂ) (hx : x ∈ F.K) (n : ℕ) :
    embAt σ (dil n x) = n * embAt σ x := by
  rw [dil,embAt_mul _ (by simp) hx,embAt_cast]
def Fits (F : StableField) (f : (F.K →+* ℂ) → ℝ) (U : Finset ℂ) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ σ, ‖embAt σ x - embAt σ y‖ ≤ exp (f σ)
set_option maxHeartbeats 1400000 in
theorem sheet_occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hm : m ∈ names H) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    ((rm.sheet U m).card:ℝ) ≤ exp (X+4*H^2) := by
  by_cases hn : (rm.sheet U m).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨y,hy⟩ := hn
  let r := fun x => reprZ F (dil m x - dil m y)
  have hh (x) (h : x ∈ rm.sheet U m) : dil m x ∈ integral F :=
    whole_in (rm.sheet_whole hu h dvd_rfl
      ((names_prop hm).2.trans (exp_le_exp.mpr (by linarith [rm.min]))))
  have he (x) (h : x ∈ rm.sheet U m) : F.evalC (r x) = dil m x - dil m y :=
    eval_rep ((integral F).sub_mem (hh x h) (hh y hy))
  have hi : Set.InjOn r ↑(rm.sheet U m) := by
    intro x hx z hz e
    have e' := congrArg F.evalC e
    rw [he x hx,he z hz] at e'
    exact dil_inj (names_prop hm).1 (sub_left_inj.mp e')
  have hb : Packing.Contained 1 ((rm.sheet U m).image r) (fun σ => H+f σ) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    refine ⟨by rw [Ideal.one_eq_top]; exact Submodule.mem_top,fun σ => ?_⟩
    rw [← embAt_eval,he x hx,embAt_sub _ (in_K (hh x hx)) (in_K (hh y hy)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hx).1)),
      embAt_dil _ (rm.field (hu (mem_filter.mp hy).1)),← mul_sub,norm_mul,Complex.norm_natCast,exp_add]
    exact mul_le_mul (names_prop hm).2
      (h x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 σ) (norm_nonneg _) (exp_pos _).le
  have hf : ∑ σ : F.K →+* ℂ, (H+f σ) ≤ logN (1 : Ideal (𝓞 F.K)) + (X+2*H^2) := by
    rw [sum_add_distrib,sum_const,card_univ,Embeddings.card,nsmul_eq_mul,logN,map_one,
      Nat.cast_one,log_one]
    change (F.degree:ℝ)*H + _ ≤ _
    nlinarith [rm.dim,rm.min]
  have heq : deg F.K = (F.degree:ℝ) := rfl
  have hv : deg F.K * delta F.K / 2 ≤ X+2*H^2 := by
    rw [heq]
    nlinarith [rm.dim,rm.disc,rm.min,dim_one F]
  have hbound := Packing.box_bound one_ne_zero hb hf hv
  rw [card_image_of_injOn hi,heq] at hbound
  apply hbound.trans
  apply exp_le_exp.mpr
  have hp : 0 ≤ delta F.K := PrimeMass.discr_log_nonneg _
  nlinarith [rm.min,rm.dim,dim_one F]
theorem occupancy (rm : Room P F H) {f : (F.K →+* ℂ) → ℝ}
    (h : Fits F f U) (hu : U ⊆ P) (hs : ∑ σ, f σ ≤ X) (hx : 0 ≤ X) :
    (U.card:ℝ) ≤ exp (X+5*H^2) := by
  apply le_trans (b := ((names H).card:ℝ) * exp (X+4*H^2))
  · rw [← nsmul_eq_mul,← sum_const,card_eq_sum_card_fiberwise
      (f := rm.den) (t := names H) (s := U) (fun _ hx => rm.name (hu hx)),Nat.cast_sum]
    exact sum_le_sum (fun _ hm => sheet_occupancy rm h hu hm hs hx)
  apply (mul_le_mul_of_nonneg_right (names_le _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith [rm.min]
abbrev Key := ℤ × ℤ
def nbr (z : ℤ) := Icc (z-1) (z+1)
def around (z : Key) := nbr z.1 ×ˢ nbr z.2
def locate (R : ℝ) (z : ℂ) : Key := (⌊z.re/R⌋,⌊z.im/R⌋)
def patch (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) (i : Key) :=
  P.filter fun x => i ∈ around (locate R (f x))
def keys (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) := P.image (fun x => locate R (f x))
theorem near_floor {a b : ℝ} (h : |a-b| ≤ R) (hr : 0 < R) : ⌊a/R⌋ ∈ nbr ⌊b/R⌋ := by
  have h₁ : a/R ≤ b/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (abs_le.mp h).2
  have h₂ : b/R ≤ a/R + 1 := by
    rw [← sub_le_iff_le_add',← sub_div]
    exact (div_le_one hr).mpr (by linarith [(abs_le.mp h).1])
  have he := Int.floor_mono h₁
  have he' := Int.floor_mono h₂
  rw [Int.floor_add_one] at he he'
  exact mem_Icc.mpr ⟨by omega,he⟩
theorem near_cell (h : ‖x-y‖ ≤ R) (hr : 0 < R) :
    locate R x ∈ around (locate R y) := by
  refine mem_product.mpr ⟨near_floor ?_ hr,near_floor ?_ hr⟩
  · exact (Complex.abs_re_le_norm (x-y)).trans h
  · exact (Complex.abs_im_le_norm (x-y)).trans h
theorem floor_diam {a b : ℝ} {i : ℤ} (h : i ∈ nbr ⌊a/R⌋) (h' : i ∈ nbr ⌊b/R⌋)
    (hr : 0 < R) : |a-b| ≤ 3*R := by
  obtain ⟨ha,hA⟩ := mem_Icc.mp h
  obtain ⟨hb,hB⟩ := mem_Icc.mp h'
  have hl : (⌊a/R⌋:ℝ) ≤ ⌊b/R⌋+2 := by exact_mod_cast (by omega : ⌊a/R⌋ ≤ ⌊b/R⌋+2)
  have hu : (⌊b/R⌋:ℝ) ≤ ⌊a/R⌋+2 := by exact_mod_cast (by omega : ⌊b/R⌋ ≤ ⌊a/R⌋+2)
  have e₁ : a/R - b/R ≤ 3 := by linarith [Int.lt_floor_add_one (a/R),Int.floor_le (b/R)]
  have e₂ : b/R - a/R ≤ 3 := by linarith [Int.lt_floor_add_one (b/R),Int.floor_le (a/R)]
  rw [← sub_div,div_le_iff₀ hr] at e₁ e₂
  exact abs_le.mpr ⟨by linarith,e₁⟩
theorem patch_diam {f : ℂ → ℂ} {i : Key} (hr : 0 < R)
    (hx : x ∈ patch P f R i) (hy : y ∈ patch P f R i) :
    ‖f x - f y‖ ≤ 6*R := by
  obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).2
  obtain ⟨hy₁,hy₂⟩ := mem_product.mp (mem_filter.mp hy).2
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (floor_diam hx₁ hy₁ hr) (floor_diam hx₂ hy₂ hr)).trans (by linarith))
theorem patch_cover {f : ℂ → ℂ} (hr : 0 < R) (hs : s ∈ P ×ˢ P)
    (hn : ‖f s.1 - f s.2‖ ≤ R) :
    ∃ i ∈ keys P f R, s ∈ patch P f R i ×ˢ patch P f R i := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  exact ⟨locate R (f s.1),mem_image_of_mem _ hx,
    mem_product.mpr ⟨mem_filter.mpr ⟨hx,near_cell (by simpa using hr.le) hr⟩,
      mem_filter.mpr ⟨hy,near_cell hn hr⟩⟩⟩
theorem patch_sum (P : Finset ℂ) (f : ℂ → ℂ) (R : ℝ) :
    ∑ i ∈ keys P f R, ((patch P f R i).card:ℝ) ≤ 9*P.card := by
  have he (z : ℤ) : (nbr z).card = 3 := by rw [nbr,Int.card_Icc]; omega
  have h (i : Key) : ((patch P f R i).card:ℝ) =
      ∑ x ∈ P, if i ∈ around (locate R (f x)) then (1:ℝ) else 0 := by
    rw [sum_boole]; rfl
  simp_rw [h]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  have hlo : (keys P f R).filter (· ∈ around (locate R (f x))) ⊆ around (locate R (f x)) :=
    fun _ hi => (mem_filter.mp hi).2
  exact Nat.cast_le (α := ℝ) |>.mpr (card_le_card hlo) |>.trans (by rw [around,card_product,he,he]; norm_num)
def width (P : Finset ℂ) (F : StableField) (H X : ℝ) :=
  radius F H (L P.card) * exp (-X)
def Close (F : StableField) (H X : ℝ) (P : Finset ℂ) (s : Segment) :=
  ∃ σ : F.K →+* ℂ, ‖embAt σ (vec s)‖ ≤ width P F H X
theorem width_pos (P : Finset ℂ) (F : StableField) (H X : ℝ) : 0 < width P F H X :=
  mul_pos (exp_pos _) (exp_pos _)
theorem diff_bound (rm : Room P F H) (hx : x ∈ P) (hy : y ∈ P)
    (σ : F.K →+* ℂ) :
    ‖embAt σ x - embAt σ y‖ ≤ 2*radius F H (L P.card) := by
  apply (norm_sub_le _ _).trans
  rw [two_mul]
  exact add_le_add (picked (rm.cap _ hx) _) (picked (rm.cap _ hy) _)
theorem radius_weight (P : Finset ℂ) (F : StableField) (H : ℝ) (a : ℝ) :
    a * radius F H (L P.card) ≤ exp (H+stretch F (L P.card)+a) := by
  rw [radius,exp_add (H+stretch F _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (exp_pos _).le
set_option maxHeartbeats 1400000 in
theorem thin_patch (rm : Room P F H) (hp : 0 < P.card) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (i : Key) :
    ((patch P (embAt σ) (width P F H X) i).card:ℝ) ≤
      P.card*exp (10*H^2 - X) := by
  let U := patch P (embAt σ) (width P F H X) i
  let f : (F.K →+* ℂ) → ℝ :=
    fun τ => H+stretch F (L P.card)+6 - (if τ = σ then X else 0)
  have hs : U ⊆ P := filter_subset _ _
  have h : Fits F f U := by
    intro x hx y hy τ
    unfold f
    split
    · rename_i he
      subst τ
      apply (patch_diam (width_pos P F H X) hx hy).trans
      rw [width,← mul_assoc,sub_eq_add_neg,exp_add _ (-X)]
      exact mul_le_mul_of_nonneg_right (radius_weight P F H 6) (exp_pos _).le
    · rw [sub_zero]
      exact (diff_bound rm (hs hx) (hs hy) τ).trans
        ((radius_weight P F H 2).trans (exp_le_exp.mpr (by linarith)))
  have hsum : ∑ τ, f τ ≤ L P.card+3*H^2-X := by
    unfold f
    rw [sum_sub_distrib,sum_ite_eq_of_mem' _ σ (fun _ => X) (mem_univ _),
      sum_const,card_univ,Embeddings.card,nsmul_eq_mul]
    change (F.degree:ℝ)*_ - _ ≤ _
    nlinarith [rm.dim,rm.min,stretch_dim F (L P.card)]
  have hv := occupancy rm h hs hsum (by nlinarith)
  apply hv.trans
  calc
    _ ≤ exp (L P.card) * exp (10*H^2-X-1) := by
      rw [← exp_add,exp_le_exp]
      nlinarith [rm.min]
    _ ≤ _ := by
      rw [exp_length hp,exp_sub]
      field_simp
      linarith [add_one_le_exp 1]
set_option maxHeartbeats 1400000 in
theorem close_at (rm : Room P F H) (hh : Ample P H) (hy : High H Y)
    (hr : Range S₀ (L P.card) Y) (hl : X ≤ L P.card)
    (σ : F.K →+* ℂ) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, ‖embAt σ (vec s)‖ ≤ width P F H X) :
    (D.card:ℝ) ≤ passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card) := by
  let U := patch P (embAt σ) (width P F H X)
  let I := keys P (embAt σ) (width P F H X)
  let C := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card
  have hpos : 0 ≤ C := by unfold C; have := omega_pos S₀; positivity
  have hcov : ∀ s ∈ D, ∃ i ∈ I, s ∈ U i ×ˢ U i := by
    intro s hs
    have ht := (mem_pass.mp (hd hs)).1
    apply patch_cover (width_pos _ _ _ _) ht
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have he := hn _ hs
    rw [vec,embAt_sub _ (rm.field hb) (rm.field ha),norm_sub_rev] at he
    exact he
  apply le_trans _ (mul_le_mul_of_nonneg_left (patch_sum P (embAt σ) (width P F H X)) hpos)
  rw [mul_sum]
  apply cover_sum (fun s i => s ∈ U i ×ˢ U i) hcov
  intro i _ E he hs
  have hsub : E ⊆ pass F S₀ (U i) := fun s h =>
    mem_pass.mpr ⟨hs s h,(mem_pass.mp (hd (he h))).2⟩
  have h1 := (Room.plain (rm := rm) hh hy hr (show U i ⊆ P from filter_subset _ _)).upper
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply h1.trans
  have h2 : ((U i).card:ℝ) ≤ P.card * exp (10*H^2-X) :=
    thin_patch rm (rm.populated hh) hl σ i
  unfold C
  linarith [mul_le_mul_of_nonneg_right h2
    (mul_nonneg (omega_pos S₀).le (Nat.cast_nonneg (α := ℝ) (U i).card))]
structure Scale (P : Finset ℂ) (H X Y Z : ℝ) : Prop where
  ample : Ample P H
  high : High H Y
  enough : 100*H^2 ≤ X
  span : X ≤ Y
  log_cap : Y ≤ limit (L P.card)
  zpos : 0 < Z
  small : Z+Y ≤ L P.card/32
  gain : 71*H^2 + 15*((12+8*log (Y+1))*H) + X ≤ Z/Y
  width : X ≤ Z
set_option maxHeartbeats 1400000 in
theorem close_bound (rm : Room P F H) (sc : Scale P H X Y Z)
    (hr : Range S₀ (L P.card) Y) (hd : D ⊆ pass F S₀ P)
    (hn : ∀ s ∈ D, Close F H X P s) :
    (D.card:ℝ) ≤ passingRate S₀*P.card^2 * exp (-X/4) := by
  have hl : X ≤ L P.card := by linarith [sc.span,sc.small,sc.zpos,sc.enough,sq_nonneg H]
  have hh : 1000000 ≤ X := by nlinarith [rm.min,sc.enough]
  let c := passingRate S₀ * (1.05*exp (10*H^2-X)+exp (-Y/3)) * P.card * (9*P.card)
  have h₁ : (D.card:ℝ) ≤ (F.degree:ℝ)*c := by
    rw [StableField.degree,← Embeddings.card F.K ℂ,← card_univ]
    apply cover_by (fun s σ => ‖embAt σ (vec s)‖ ≤ width P F H X)
    · intro s hs
      obtain ⟨σ,hσ⟩ := hn _ hs
      exact ⟨σ,mem_univ _,hσ⟩
    · intro σ _ A h h'
      exact close_at rm sc.ample sc.high hr hl σ (h.trans hd) h'
  have h₂ : 9*(F.degree:ℝ)*(1.05*exp (10*H^2-X)+exp (-Y/3)) ≤ exp (-X/4) := by
    have ht : 1.05*exp (10*H^2-X)+exp (-Y/3) ≤ 3*exp (-X/3) := by
      linarith [exp_le_exp.mpr (by linarith [sc.enough] : 10*H^2-X ≤ -X/3),
        exp_le_exp.mpr (by linarith [sc.span] : -Y/3 ≤ -X/3),exp_pos (-X/3)]
    have hd : 27*(F.degree:ℝ) ≤ exp (X/12) := by
      nlinarith [rm.min,rm.dim,sc.enough,add_one_le_exp (X/12)]
    have he : exp (X/12) * exp (-X/3) = exp (-X/4) := by rw [← exp_add]; congr 1; ring
    linarith [mul_le_mul_of_nonneg_right hd (exp_pos (-X/3)).le,
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) F.degree)]
  unfold c at h₁
  linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg (omega_pos S₀).le
    (sq_nonneg (P.card:ℝ)))]
structure Good (rm : Room P F H) (X Y Z : ℝ) (s : Segment) : Prop where
  mem : s ∈ P ×ˢ P
  spread : ¬Close F H X P s
  small : logN (low rm Y s).val ≤ Z
def chosen (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  (pass F S₀ P).filter (Good rm X Y Z)
theorem Good.ne (h : Good rm X Y Z s) : vec s ≠ 0 := by
  intro he
  apply h.spread
  refine ⟨F.K.subtype,?_⟩
  rw [he,show embAt (F := F) F.K.subtype 0 = 0 by simpa using embAt_cast (F := F) F.K.subtype 0]
  exact (norm_zero.trans_le (width_pos _ _ _ _).le)
theorem Good.off (h : Good rm X Y Z s) : s ∈ P.offDiag :=
  mem_offDiag.mpr ⟨(mem_product.mp h.mem).1,(mem_product.mp h.mem).2,fun e =>
    h.ne (sub_eq_zero.mpr e.symm)⟩
set_option maxHeartbeats 1400000 in
theorem cleanup (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    ((pass F S₀ P \ chosen rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀*P.card^2 * exp (-X/5) := by
  let D := pass F S₀ P
  let A := D.filter (Close F H X P)
  let B := D.filter fun s => Z < logN (low rm Y s).val
  have hs : D \ chosen rm S₀ X Y Z ⊆ A ∪ B := by
    intro s hs
    obtain ⟨h,h'⟩ := mem_sdiff.mp hs
    by_cases hc : Close F H X P s
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hc⟩)
    have hz : Z < logN (low rm Y s).val :=
      not_le.mp fun hh => h' (mem_filter.mpr ⟨h,(⟨(mem_pass.mp h).1,hc,hh⟩ : Good rm X Y Z s)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,hz⟩)
  have h₁ := close_bound rm sc hr (show A ⊆ D from filter_subset _ _)
    (fun _ hs => (mem_filter.mp hs).2)
  have hg : 71*H^2 + 15*((12+8*log (Y+1))*deg F.K) + X ≤ Z/Y := by
    have ht : 0 ≤ log (Y+1) := log_nonneg (by linarith [sc.high.lower rm.min])
    apply le_trans _ sc.gain
    have hd : deg F.K ≤ H := rm.dim
    gcongr
  have h₂ := small_orders rm sc.ample sc.high hr sc.zpos sc.small hg
  have h₃ : exp (-X/4)+exp (-X) ≤ exp (-X/5) := by
    have hx : 100 ≤ X := by nlinarith [sc.enough,rm.min]
    have hb : 2*exp (-X/4) ≤ exp (-X/5) := by
      apply (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]
      linarith
    linarith [exp_le_exp.mpr (by linarith : -X ≤ -X/4)]
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.cast_add]
  exact (add_le_add h₁ h₂).trans (by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h₃
      (mul_nonneg (omega_pos S₀).le (sq_nonneg _)))
-- RatioList
def swaps (F : StableField) (Λ Y : ℝ) :=
  (below F.K (limit Λ)).filter fun p => Y < log (primeSize p) ∧ F.mirror.act p ≠ p
theorem swap_iff : p₀ ∈ swaps F Λ Y ↔
    Y < log (primeSize p₀) ∧ log (primeSize p₀) ≤ limit Λ ∧ F.mirror.act p₀ ≠ p₀ := by
  rw [swaps,mem_filter,below_iff]
  tauto
theorem swap_range (F : StableField) (Λ Y : ℝ) : Range (swaps F Λ Y) Λ Y :=
  fun _ hp => ⟨(swap_iff.mp hp).1,(swap_iff.mp hp).2.1⟩
theorem swap_paired (F : StableField) (Λ Y : ℝ) : Paired F (swaps F Λ Y) := by
  refine ⟨?_,fun _ hp => (swap_iff.mp hp).2.2⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := swap_iff.mp hp
  rw [swap_iff,F.mirror.size,F.mirror.inv p]
  exact ⟨h₁,h₂,Ne.symm h₃⟩
theorem select (F : StableField) (Λ Y : ℝ) : ∃ T, Half F (swaps F Λ Y) T :=
  (choose_avoidance (swap_paired F Λ Y) ∅).imp fun _ h => h.1
theorem vec_in (rm : Room P F H) (hs : s ∈ P ×ˢ P) : vec s ∈ F.K :=
  F.K.sub_mem (rm.field (mem_product.mp hs).2) (rm.field (mem_product.mp hs).1)
theorem off_sub (P : Finset ℂ) : P.offDiag ⊆ P ×ˢ P := fun _ hs =>
  mem_product.mpr ⟨(mem_offDiag.mp hs).1,(mem_offDiag.mp hs).2.1⟩
theorem comparison_in (rm : Room P F H) (hc : c ∈ Motion.all P) : rotation c ∈ F.K := by
  obtain ⟨hs,hs',_⟩ := mem_comparisons.mp hc
  exact F.K.div_mem (vec_in rm (off_sub _ hs'))
    (vec_in rm (off_sub _ hs))
theorem by_rotation (rm : Room P F H) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (rotation c) p = step F (vec c.2) p - step F (vec c.1) p := by
  have ht := (mem_comparisons.mp hc).1
  rw [← rot_vec hc,step_mul (comparison_in rm hc)
    (vec_in rm (off_sub _ ht)) (nz_of_unit (Motion.unit hc)) (vec_ne_zero ht),
    add_sub_cancel_right]
theorem by_length (rm : Room P F H) (h : Nonreal F) (hc : c ∈ Motion.all P) (p : Place F.K) :
    step F (vec c.1) p + step F (vec c.1) (F.mirror.act p) =
    step F (vec c.2) p + step F (vec c.2) (F.mirror.act p) := by
  have hr := reverse_order h (comparison_in rm hc) (Motion.unit hc) p
  rw [by_rotation rm hc,by_rotation rm hc] at hr
  omega
theorem good_length (hs : Good rm X Y Z s) (hs' : Good rm X Y Z s')
    (he : lengthOf s = lengthOf s') : (s,s') ∈ Motion.all P :=
  mem_comparisons.mpr ⟨hs.off,hs'.off,he⟩
theorem vec_bound (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Capped F (vec s) (2*radius F H (L P.card)) := by
  rw [two_mul]
  exact (rm.cap _ (mem_product.mp hs).2).sub (rm.cap _ (mem_product.mp hs).1)
theorem whole_vec (rm : Room P F H) (hs : s ∈ P ×ˢ P) :
    Whole F (rm.clearedVec s) (radius F (4*H) (L P.card)) := by
  obtain ⟨hx,hy⟩ := mem_product.mp hs
  have hl : (rm.common s:ℝ) ≤ exp (3*H) :=
    (rm.common_le hs).trans (exp_le_exp.mpr (by linarith [rm.min]))
  have h₁ := rm.cleared hx (dvd_mul_right _ _) hl
  have h₂ := rm.cleared hy (dvd_mul_left _ _) hl
  refine ⟨?_,((vec_bound rm hs).scale _).mono ?_⟩
  · rw [Room.clearedVec,dil,vec,mul_sub]
    exact h₂.1.sub h₁.1
  have ht : 2 ≤ exp H := by linarith [add_one_le_exp H,rm.min]
  rw [radius,radius]
  apply le_trans (b := exp (2*H) * (exp H * exp (H+stretch F (L P.card))))
  · exact mul_le_mul (rm.common_le hs) (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
      (by positivity) (exp_pos _).le
  rw [← exp_add,← exp_add,exp_le_exp]; linarith
theorem wide_size (rm : Room P F H) (hh : Ample P H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) :
    log (sizeI (carrierI F (rm.clearedVec s))) ≤ 2*L P.card := by
  have hn' : rm.clearedVec s ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn
  apply (carrier_bound (whole_vec rm hs) hn').trans
  rw [radius,log_exp]
  have hd : (F.degree:ℝ) ≤ H := rm.dim
  nlinarith [stretch_dim F (L P.card),(rm.span hh).covered,rm.min]
theorem step_int (rm : Room P F H) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0) (p : Place F.K) :
    (ord p (principal (rm.integer s)) : ℤ) =
      step F (rm.common s) p + step F (vec s) p := by
  have hm : (rm.common s:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rm.common_pos hs).ne'
  rw [Room.integer,← reprZ_ord (whole_in (whole_vec rm hs)) (mul_ne_zero hm hn)]
  exact step_mul (by simp) (vec_in rm hs) hm hn _
theorem intact (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = ↑(ord p₀ (carrierI F (rm.clearedVec s)).val) := by
  have hu : rm.common s < prime p₀ := by
    have ht := (rm.common_le hs).trans ((exp_le_exp.mpr (by linarith [rm.min] : 2*H ≤ 3*H)))
    exact_mod_cast ht.trans_lt (rm.high_unit hy hp)
  rw [carrierI_val (whole_in (whole_vec rm hs))
    (mul_ne_zero (Nat.cast_ne_zero.mpr (rm.common_pos hs).ne') hn)]
  change _ = (ord p₀ (principal (rm.integer s)) : ℤ)
  rw [step_int rm hs hn,nat_unit (rm.common_pos hs) hu,zero_add]
theorem step_nonneg (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) : 0 ≤ step F (vec s) p₀ := by
  rw [intact rm hy hs hn hp]; omega
theorem forced_zero (rm : Room P F H) (hy : High H Y) (hs : s ∈ P ×ˢ P) (hn : vec s ≠ 0)
    (hp : Y < log (primeSize p₀)) (ht : Pass F S₀ s) (hi : p₀ ∈ S₀) :
    step F (vec s) p₀ = 0 := by
  have hl : ¬1 ≤ step F (vec s) p₀ := fun h => ht _ hi (Or.inr h)
  have := step_nonneg rm hy hs hn hp
  omega
def tall (P : Finset ℂ) (F : StableField) (s : Segment) (p : Place F.K) :=
  if limit (L P.card) < log (primeSize p) then (step F (vec s) p).toNat else 0
def shade (P : Finset ℂ) (F : StableField) (s : Segment) :=
  (lengthOf s,tall P F s)
theorem tall_small (sc : Scale P H X Y Z) (h : Good rm X Y Z s) (p : Place F.K) :
    tall P F s p ≤ 2000000 := by
  unfold tall
  split_ifs with hp
  · rw [intact rm sc.high h.mem h.ne (sc.log_cap.trans_lt hp),Int.toNat_natCast]
    have hl := (ord_log_le (carrierI F (rm.clearedVec s)) p).trans
      (wide_size rm sc.ample h.mem h.ne)
    have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
    change L P.card / 1000000 < _ at hp
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply le_of_mul_le_mul_right _ (by linarith : 0 < log (primeSize p))
    linarith
  exact Nat.zero_le _
def primeList (rm : Room P F H) (s : Segment) :=
  barred F (large (carrierI F (rm.clearedVec s)) (limit (L P.card)))
theorem list_size (hh : Ample P H) (h : Good rm X Y Z s) :
    (primeList rm s).card ≤ 4000000 := by
  have hn : 0 < L P.card := L_pos (card_pos.mpr ⟨s.1,(mem_product.mp h.mem).1⟩)
  refine (barred_size _).trans (Nat.mul_le_mul_left 2 (card_large (m:=2000000) ?_ ?_))
  · unfold limit; positivity
  unfold limit; push_cast; linarith [wide_size rm hh h.mem h.ne]
theorem large_of_step (hy : High H Y) (h : Good rm X Y Z s)
    (hp : Y < log (primeSize p₀)) (hh : limit (L P.card) < log (primeSize p₀))
    (hi : 1 ≤ step F (vec s) p₀) :
    p₀ ∈ large (carrierI F (rm.clearedVec s)) (limit (L P.card)) := by
  rw [intact rm hy h.mem h.ne hp] at hi
  refine mem_large.mpr ⟨hh,?_⟩
  simpa only [pow_one] using
    (ord_ge p₀ (nonZeroDivisors.ne_zero (carrierI F (rm.clearedVec s)).property) (m:=1)).mp
      (by exact_mod_cast hi)
theorem tall_support (sc : Scale P H X Y Z) (hr : Nonreal F)
    (h : Good rm X Y Z s) (h' : Good rm X Y Z s') (he : lengthOf s = lengthOf s')
    (hn : p₀ ∉ primeList rm s') : tall P F s p₀ = 0 := by
  unfold tall
  split_ifs with hp
  · have hv := sc.log_cap.trans_lt hp
    have hp' : limit (L P.card) < log (primeSize (F.mirror.act p₀)) := by
      rwa [F.mirror.size]
    have hv' := sc.log_cap.trans_lt hp'
    have ht := by_length rm hr (good_length h h' he) p₀
    change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
      step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at ht
    have hm := step_nonneg rm sc.high h.mem h.ne hv'
    by_contra hx
    apply hn
    apply mem_union.mpr
    by_cases hl : 1 ≤ step F (vec s') p₀
    · exact Or.inl (large_of_step sc.high h' hv hp hl)
    exact Or.inr (mem_image.mpr ⟨_,large_of_step sc.high h' hv' hp' (by omega),F.mirror.inv _⟩)
  rfl
theorem count_words {α β : Type} [DecidableEq α] [DecidableEq β] {A : Finset α}
    (B : Finset β) {w : α → β → ℕ} (m : ℕ) (n : ℕ)
    (hc : B.card ≤ n) (hw : ∀ x ∈ A, ∀ y, w x y ≤ m)
    (hz : ∀ x ∈ A, ∀ y ∉ B, w x y = 0) :
    ((A.image w).card:ℝ) ≤ ((m:ℝ)+1)^n := by
  let f (x : α) (y : B) : Fin (m+1) := ⟨min (w x y.val) m,by omega⟩
  have hi : (A.image w).card ≤ (A.image f).card := by
    apply Classes.image_refine
    intro x hx z hz' he
    funext y
    by_cases hy : y ∈ B
    · have h := congrArg Fin.val (congrFun he ⟨y,hy⟩)
      simpa only [f,min_eq_left (hw _ hx y),min_eq_left (hw _ hz' y)] using h
    rw [hz _ hx _ hy,hz _ hz' _ hy]
  refine (Nat.cast_le.mpr (hi.trans (card_le_univ _))).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  push_cast
  exact pow_le_pow_right₀ (by simp) hc
def shadeCost : ℝ := (2000000+1 : ℝ)^4000000
theorem shade_pos : 0 < shadeCost := by unfold shadeCost; positivity
theorem shade_count (sc : Scale P H X Y Z) (hr : Nonreal F)
    (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost := by
  refine image_by _ (f:=lengthOf) ?_ shade_pos.le ?_
  · exact Nat.cast_le.mpr (card_le_card (image_mono lengthOf (show D ⊆ P.offDiag from fun s hs => (hd s hs).off)))
  intro B hb he
  obtain rfl|⟨s,hs⟩ := B.eq_empty_or_nonempty
  · simpa using shade_pos.le
  have hi : (B.image (shade P F)).card ≤ (B.image (tall P F)).card :=
    Classes.image_refine fun _ hx _ hy ht => Prod.ext (he _ hx _ hy) ht
  refine (Nat.cast_le.mpr hi).trans ?_
  apply count_words (primeList rm s) 2000000 4000000 (list_size sc.ample (hd _ (hb hs)))
  · exact fun _ h => tall_small sc (hd _ (hb h))
  exact fun _ h _ hn => tall_support sc hr (hd _ (hb h)) (hd _ (hb hs)) (he _ h _ hs) hn
theorem chosen_iff : s ∈ chosen rm S₀ X Y Z ↔ Good rm X Y Z s ∧ Pass F S₀ s := by
  rw [chosen,pass,kept,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.mem,h.2⟩,h.1⟩⟩
theorem shade_all (hd : ∀ s ∈ D, Good rm X Y Z s) :
    comparisons D (shade P F) ⊆ Motion.all P := by
  intro c hc
  obtain ⟨h₁,h₂,h₃⟩ := mem_comparisons.mp hc
  exact good_length (hd _ h₁) (hd _ h₂) (congrArg Prod.fst h₃)
set_option maxHeartbeats 1400000 in
theorem high_match (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (h : s ∈ chosen rm S₀ X Y Z) (h' : s' ∈ chosen rm S₀ X Y Z)
    (he : shade P F s = shade P F s') (hp : Y < log (primeSize p₀)) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨h,hs⟩ := chosen_iff.mp h
  obtain ⟨h',hs'⟩ := chosen_iff.mp h'
  by_cases hb : limit (L P.card) < log (primeSize p₀)
  · have hl : tall P F s p₀ = tall P F s' p₀ := congrFun (congrArg Prod.snd he) _
    rw [tall,if_pos hb,tall,if_pos hb] at hl
    have ha := step_nonneg rm sc.high h.mem h.ne hp
    have ha' := step_nonneg rm sc.high h'.mem h'.ne hp
    omega
  have hg := by_length rm hr (good_length h h' (congrArg Prod.fst he)) p₀
  change step F (vec s) p₀ + step F (vec s) (F.mirror.act p₀) =
    step F (vec s') p₀ + step F (vec s') (F.mirror.act p₀) at hg
  by_cases hf : F.mirror.act p₀ = p₀
  · rw [hf] at hg
    omega
  by_cases hm : p₀ ∈ S₀
  · rw [forced_zero rm sc.high h.mem h.ne hp hs hm,forced_zero rm sc.high h'.mem h'.ne hp hs' hm]
  have hi := ht.other (swap_iff.mpr ⟨hp,le_of_not_gt hb,hf⟩) hm
  have hv : Y < log (primeSize (F.mirror.act p₀)) := by rwa [F.mirror.size]
  rw [forced_zero rm sc.high h.mem h.ne hv hs hi,forced_zero rm sc.high h'.mem h'.ne hv hs' hi] at hg
  exact add_right_cancel hg
def label (rm : Room P F H) (Y : ℝ) (s : Segment) :=
  ((low rm Y s).val,rm.common s)
theorem low_match (h : Good rm X Y Z s) (h' : Good rm X Y Z s')
    (he : label rm Y s = label rm Y s') (hp : log (primeSize p₀) ≤ Y) :
    step F (vec s) p₀ = step F (vec s') p₀ := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have hl := congrArg (fun I => (ord p₀ I:ℤ)) ha
  simp only [low,part_ord,if_pos hp,step_int rm h.mem h.ne,step_int rm h'.mem h'.ne,hb] at hl
  exact add_left_cancel hl
theorem label_cost (hz : 0 ≤ Z) (hd : ∀ s ∈ D, Good rm X Y Z s) :
    ((D.image (label rm Y)).card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) := by
  let f (s : Segment) := (low rm Y s).val
  have hf : ((D.image f).card:ℝ) ≤ exp (Z + bonus F.K Z) := by
    apply ideal_count hz
    intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨nonZeroDivisors.ne_zero (low rm Y x).property,(hd _ hx).small⟩
  have hs : D.image (label rm Y) ⊆ D.image f ×ˢ Icc 1 ⌊exp (2*H)⌋₊ := by
    intro u hu
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem f hs,mem_Icc.mpr ⟨rm.common_pos (hd _ hs).mem,
      Nat.le_floor (rm.common_le (hd _ hs).mem)⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul hf (by simpa using Nat.floor_le (exp_pos (2*H)).le) (by positivity) (exp_pos _).le
set_option maxHeartbeats 1400000 in
theorem flags_card (ha : 0 ≤ a) (h : ∀ u ∈ U, ∀ σ, |logs F u σ - b| ≤ a) :
    ((U.image (flags F)).card:ℝ) ≤ (2*(a+3)+1)^F.degree := by
  let m := ⌈a+2⌉₊
  let f (u : ℂ) (σ : F.K →+* ℂ) := flags F u σ - ⌊b⌋
  have hs : U.image f ⊆ sides (fun _ => m) := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro σ
    apply mem_Icc.mpr
    have hb : a+2 ≤ (m:ℝ) := Nat.le_ceil _
    have he := abs_le.mp (h _ hu σ)
    have hh := Int.lt_floor_add_one (logs F u σ)
    have hl := Int.floor_le (logs F u σ)
    have h₁ := Int.floor_le b
    have h₂ := Int.lt_floor_add_one b
    unfold f flags
    exact_mod_cast (show -(m:ℝ) ≤ (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ∧
      (⌊logs F u σ⌋:ℝ) - ⌊b⌋ ≤ m from ⟨by linarith,by linarith⟩)
  have hc : (U.image (flags F)).card ≤ (U.image f).card := by
    apply Classes.image_refine
    intro x _ y _ he
    funext σ
    exact sub_left_inj.mp (congrFun he σ)
  apply (Nat.cast_le.mpr (hc.trans (card_le_card hs))).trans
  rw [card_sides,prod_const,card_univ,NumberField.Embeddings.card]
  push_cast
  have ht : (m:ℝ) ≤ a+3 := by
    unfold m
    linarith [Nat.ceil_lt_add_one (show 0 ≤ a+2 by positivity)]
  unfold StableField.degree at *
  gcongr
theorem log_vec (h : Good rm X Y Z s) (σ : F.K →+* ℂ) :
    log (radius F H (L P.card)) - X ≤ logs F (vec s) σ ∧
    logs F (vec s) σ ≤ log (radius F H (L P.card)) + 2 := by
  have hl : width P F H X < ‖σ (pick F (vec s))‖ :=
    lt_of_not_ge (fun he => h.spread ⟨σ,he⟩)
  have hu := picked (vec_bound rm h.mem) σ
  have hr : 0 < radius F H (L P.card) := exp_pos _
  have hp : 0 < width P F H X := mul_pos hr (exp_pos _)
  have ht := log_le_log hp hl.le
  have hq := log_le_log (hp.trans hl) hu
  rw [width,log_mul hr.ne' (exp_pos _).ne',log_exp] at ht
  rw [log_mul (by norm_num) hr.ne'] at hq
  unfold logs
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem log_rot (h : Good rm X Y Z c.1) (h' : Good rm X Y Z c.2) (σ : F.K →+* ℂ) :
    |logs F (rotation c) σ| ≤ X+2 := by
  have hp (s : Segment) (hs : Good rm X Y Z s) : ‖σ (pick F (vec s))‖ ≠ 0 :=
    (norm_pos_iff.mpr ((map_ne_zero σ).mpr (pick_ne (vec_in rm hs.mem) hs.ne))).ne'
  change |log ‖σ (pick F (vec c.2 / vec c.1))‖| ≤ X + 2
  rw [pick_div (vec_in rm h'.mem) (vec_in rm h.mem),map_div₀,
    norm_div,log_div (hp _ h') (hp _ h)]
  change |logs F (vec c.2) σ - logs F (vec c.1) σ| ≤ X + 2
  rw [abs_le]
  constructor <;> linarith [log_vec h σ,log_vec h' σ]
def tickets (rm : Room P F H) (Y : ℝ) (c : Comparison) :=
  (label rm Y c.1,label rm Y c.2)
def matched (rm : Room P F H) (S₀ : Finset (Place F.K)) (X Y Z : ℝ) :=
  comparisons (chosen rm S₀ X Y Z) (shade P F)
theorem match_all : matched rm S₀ X Y Z ⊆ Motion.all P :=
  shade_all (fun _ h => (chosen_iff.mp h).1)
theorem ticket_count (hz : 0 ≤ Z) :
    (((matched rm S₀ X Y Z).image (tickets rm Y)).card:ℝ) ≤
      (exp (Z + bonus F.K Z) * exp (2*H))^2 := by
  let B := (chosen rm S₀ X Y Z).image (label rm Y)
  have hb : (B.card:ℝ) ≤ exp (Z + bonus F.K Z) * exp (2*H) :=
    label_cost hz fun _ hs => (chosen_iff.mp hs).1
  have hs : (matched rm S₀ X Y Z).image (tickets rm Y) ⊆ B ×ˢ B := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hc
    exact mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  gcongr
set_option maxHeartbeats 1400000 in
theorem same_rates (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hc : c ∈ matched rm S₀ X Y Z) (hd : c' ∈ matched rm S₀ X Y Z)
    (he : tickets rm Y c = tickets rm Y c') :
    rates F (rotation c) = rates F (rotation c') := by
  have hl := match_all hc
  have hl' := match_all hd
  obtain ⟨h₁,h₂,he₁⟩ := mem_comparisons.mp hc
  obtain ⟨h₃,h₄,he₂⟩ := mem_comparisons.mp hd
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  funext p
  apply (step_iff (comparison_in rm hl) (comparison_in rm hl')
    (nz_of_unit (Motion.unit hl)) (nz_of_unit (Motion.unit hl'))).mp
  rw [by_rotation rm hl,by_rotation rm hl']
  rcases le_or_gt (log (primeSize p)) Y with hp|hp
  · rw [low_match (chosen_iff.mp h₁).1 (chosen_iff.mp h₃).1 ha hp,
      low_match (chosen_iff.mp h₂).1 (chosen_iff.mp h₄).1 hb hp]
  rw [high_match sc hr ht h₁ h₂ he₁ hp,high_match sc hr ht h₃ h₄ he₂ hp,
    sub_self,sub_self]
def ratioCost (F : StableField) (H X Z : ℝ) :=
  (exp (Z + bonus F.K Z) * exp (2*H))^2 *
    ((2*(X+2+3)+1)^F.degree * (2*exp 1+1)^F.degree)
set_option maxHeartbeats 1400000 in
theorem ratio_list (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀) :
    (((matched rm S₀ X Y Z).image rotation).card:ℝ) ≤ ratioCost F H X Z := by
  have hx : 0 ≤ X + 2 := by nlinarith [sc.enough]
  refine image_by rotation (ticket_count sc.zpos.le) (by positivity) ?_
  intro B hb he
  have hf : ∀ u ∈ B.image rotation, ∀ σ, |logs F u σ - 0| ≤ X+2 := by
    intro u hu σ
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hb hc)
    rw [sub_zero]
    exact log_rot (chosen_iff.mp h₁).1 (chosen_iff.mp h₂).1 σ
  refine count_by (fun x h => mem_image_of_mem (flags F) h)
    (flags_card hx hf) (by positivity) ?_
  intro A ha he'
  refine order_flag_size ?_ ?_ he'
  · intro x h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
    exact ⟨comparison_in rm (match_all (hb hc)),nz_of_unit (Motion.unit (match_all (hb hc)))⟩
  intro x h y h'
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (ha h)
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (ha h')
  exact same_rates sc hr ht (hb hc) (hb hd) (he _ hc _ hd)
-- PrimeAbundance
theorem half_range (hr : Range S₀ Λ Y) (ht : Half F S₀ T₀) : Range T₀ Λ Y :=
  hr.mono (by rw [ht.full]; exact subset_union_left)
theorem hit_pass (hu : U ⊆ P) :
    Passing.hits (pass F S₀ P) (U ×ˢ U) = ((pass F S₀ U).card:ℝ) := by
  unfold Passing.hits
  congr 2
  ext s
  simp only [pass,kept,mem_inter,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨hu h.1.1,hu h.1.2⟩,h.2⟩,h.1⟩⟩
theorem compare_pass (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ pass F S₀ P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, ((pass F S₀ (domain P g)).card:ℝ) := by
  refine (comparison_sum (V₀ := fun g => domain P g ×ˢ domain P g) hs hd
    (fun c h => mem_product.mpr ⟨(act_first (hs h)).1,(act_second (hs h)).1⟩)).trans ?_
  exact le_of_eq (sum_congr rfl fun g _ => hit_pass (domain_sub P g))
theorem small_domains {Γ : Finset Motion} (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hx : 0 ≤ X)
    (h₁ : ∀ g ∈ Γ, Motion.mass P g ≤ exp (-X)*P.card)
    (h₂ : ∀ g ∈ Γ, g.u ∈ U) :
    ∑ g ∈ Γ, ((pass F S₀ (domain P g)).card:ℝ) ≤
      passingRate S₀ * (exp (18-X/2)*U.card) * (P.card:ℝ)^3 := by
  have hw : 0 < passingRate S₀ := exp_pos _
  calc
    _ ≤ ∑ g ∈ Γ, passingRate S₀ * exp (18-X/2)*P.card*Motion.mass P g := by
      refine sum_le_sum fun g hg => Room.thin_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
      rw [mul_comm]; exact h₁ _ hg
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (linear_count P h₂) (by positivity)).trans
        (le_of_eq (by ring))
def passCost (C X Y : ℝ) := exp 16 * (1+X/Y) * (8*C*(1+X))
set_option maxHeartbeats 1400000 in
theorem large_domains {Γ : Finset Motion} (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hu : ∀ g ∈ Γ, ‖g.u‖ = 1)
    (hm : ∀ g ∈ Γ, 2 ≤ Motion.mass P g ∧ exp (-X)*P.card ≤ Motion.mass P g) :
    ∑ g ∈ Γ, ((pass F S₀ (domain P g)).card:ℝ) ≤
      passingRate S₀ * passCost C X Y * (P.card:ℝ)^3 := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have hy' : 0 ≤ Y := (by positivity : (0:ℝ) ≤ 100*H^4).trans hy
  calc
    _ ≤ ∑ g ∈ Γ, passingRate S₀ * (exp 16*(1+X/Y)) * Motion.mass P g ^ 2 := by
      refine sum_le_sum fun g hg => Room.dense_pass (rm:=rm) hh hy hr (domain_sub P g) hx ?_
      rw [mul_comm]; exact (hm _ hg).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (many_matches hC hc hn hx hu hm) (by positivity)).trans
        (le_of_eq (by unfold passCost; ring))
set_option maxHeartbeats 1400000 in
theorem pass_count (rm : Room P F H)
    (hh : Ample P H) (hy : High H Y) (hr : Range S₀ (L P.card) Y)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hx : 0 ≤ X) (hs : S ⊆ Motion.all P) (hd : ∀ c ∈ S, c.1 ∈ pass F S₀ P) :
    (S.card:ℝ) ≤ passingRate S₀ * (exp (18-X/2)*(S.image rotation).card +
      passCost C X Y) * (P.card:ℝ)^3 := by
  let Γ := S.image ofPair
  let light (g : Motion) := Motion.mass P g ≤ exp (-X)*P.card
  have ht : ∀ g ∈ Γ, g.u ∈ S.image rotation ∧ ‖g.u‖ = 1 ∧ 2 ≤ Motion.mass P g := by
    intro g hg
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hg
    exact ⟨mem_image_of_mem rotation hc,Motion.unit (hs hc),mass_lower (hs hc)⟩
  have ht₁ := small_domains (Γ:=Γ.filter light) rm hh hy hr hx
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (ht _ (mem_filter.mp h).1).1)
  have ht₂ := large_domains (Γ:=Γ.filter fun g => ¬light g) rm hh hy hr hC hc hn hx
    (fun _ h => (ht _ (mem_filter.mp h).1).2.1)
    (fun _ h => ⟨(ht _ (mem_filter.mp h).1).2.2,le_of_not_ge (mem_filter.mp h).2⟩)
  have hv := add_le_add ht₁ ht₂
  rw [sum_filter_add_sum_filter_not,← add_mul,← mul_add] at hv
  exact (compare_pass hs hd).trans hv
theorem chosen_count (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Range S₀ (L P.card) Y) :
    passingRate S₀ * (P.card:ℝ)^2 / 2 ≤ (chosen rm S₀ X Y Z).card := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have he : exp (-X/5) ≤ 1/4 := by
    rw [neg_div,exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [rm.min,sc.enough,add_one_le_exp (X/5)])
  have h₁ := (Room.total (rm:=rm) sc.ample sc.high hr).1
  have h₂ := (cleanup rm sc hr).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h₃ : ((pass F S₀ P).card:ℝ) ≤
      (pass F S₀ P \ chosen rm S₀ X Y Z).card + (chosen rm S₀ X Y Z).card := by
    exact_mod_cast card_le_card_sdiff_add_card
  linarith [show 0 ≤ passingRate S₀ * (P.card:ℝ)^2 by positivity]
set_option maxHeartbeats 1400000 in
theorem terminal_estimate (rm : Room P F H) (sc : Scale P H X Y Z) (hr : Nonreal F)
    (ht : Half F (swaps F (L P.card) Y) S₀)
    (hC : SparseCount C) (hc : 0 ≤ C) (hn : 2 ≤ P.card)
    (hb : 0 ≤ b) (hl : exp (18-b/2)*ratioCost F H X Z ≤ 1) :
    passingRate S₀ * P.card ≤ 4*shadeCost*(1+passCost C b Y)*distinctDistances P := by
  have hw : 0 < passingRate S₀ := exp_pos _
  have hp : 0 < (P.card:ℝ) := by exact_mod_cast (by omega : 0 < P.card)
  have hg := half_range (swap_range F (L P.card) Y) ht
  let D := chosen rm S₀ X Y Z
  have h₁ : passingRate S₀ * (P.card:ℝ)^2 / 2 ≤ D.card := chosen_count rm sc hg
  have h₂ : (D.card:ℝ)^2 ≤ (D.image (shade P F)).card * ((matched rm S₀ X Y Z).card:ℝ) := by
    unfold matched
    exact_mod_cast comparisons_cs (fun s h => mem_image_of_mem (shade P F) (s:=D) h)
  have h₃ : ((D.image (shade P F)).card:ℝ) ≤ distinctDistances P * shadeCost :=
    shade_count sc hr (fun _ h => (chosen_iff.mp h).1)
  have h₄ : ((matched rm S₀ X Y Z).card:ℝ) ≤
      passingRate S₀ * (1 + passCost C b Y) * (P.card:ℝ)^3 := by
    refine (pass_count rm sc.ample sc.high hg hC hc hn hb match_all
      (fun c h => (mem_filter.mp (mem_comparisons.mp h).1).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left ((mul_le_mul_of_nonneg_left (ratio_list sc hr ht) (exp_pos _).le).trans hl) _)
      hw.le) (by positivity)
  have he := ((pow_le_pow_left₀ (by positivity) h₁ 2).trans h₂).trans
    (mul_le_mul h₃ h₄ (by positivity) (mul_nonneg (by positivity) shade_pos.le))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < passingRate S₀ * (P.card:ℝ)^3)
  linarith only [he]
end
section
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}
variable {θ θ' ξ η : ℝ}
structure Conditions (P : Finset ℂ) (F : StableField) (θ : ℝ) where
  room : Room P F (exp (3*θ))
  many : 2 ≤ P.card
  space : exp (1000000000000*θ) ≤ L P.card
  few : ratio P ≤ 1
  deg : (F.degree:ℝ) ≤ θ^3
  nonreal : Nonreal F
theorem log_plus (hx : 0 ≤ X) : log (exp X+1) ≤ X+1 := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hx,add_one_le_exp 1]
set_option maxHeartbeats 1400000 in
theorem scale_event :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, exp (1000000000000*t) ≤ L P.card →
      Scale P (exp (3*t)) (exp (10*t)) (exp (100*t)) (exp (111*t)) := by
  have h₁ : ∀ᶠ t : ℝ in atTop, 10000000 * exp (3*t)^4 ≤ exp (1000000000000*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₂ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^4 ≤ exp (100*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₃ : ∀ᶠ t : ℝ in atTop, 100 * exp (3*t)^2 ≤ exp (10*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₄ : ∀ᶠ t : ℝ in atTop, 1000000 * exp (100*t) + 32*(exp (111*t)+exp (100*t)) ≤
      exp (1000000000000*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have h₅ : ∀ᶠ t : ℝ in atTop,
      71*exp (3*t)^2 + 15*((12+8*(100*t+1))*exp (3*t)) + exp (10*t) ≤ exp (11*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [h₁,h₂,h₃,h₄,h₅,eventually_ge_atTop 0] with t h₁ h₂ h₃ h₄ h₅ ht P hl
  have h₆ := exp_pos (111*t)
  have h₇ := exp_pos (100*t)
  refine ⟨h₁.trans hl,h₂,h₃,exp_le_exp.mpr (by linarith),
    by unfold limit; linarith,h₆,by linarith,?_,exp_le_exp.mpr (by linarith)⟩
  rw [← exp_sub,show 111*t-100*t = 11*t by ring]
  refine le_trans ?_ h₅
  have h₈ := log_plus (show 0 ≤ 100*t by positivity)
  gcongr
set_option maxHeartbeats 1400000 in
theorem ratio_cost_event :
    ∀ᶠ t : ℝ in atTop, ∀ F : StableField, (F.degree:ℝ) ≤ t^3 →
      exp (18-exp (115*t)/2)*ratioCost F (exp (3*t)) (exp (10*t)) (exp (111*t)) ≤ 1 := by
  have hg : ∀ᶠ t : ℝ in atTop,
      36 + 4*(exp (111*t) + (24+16*(111*t+1))*t^3 + 2*exp (3*t)) +
        2*(t^3*(103+10*t) + t^3*102) ≤ exp (115*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hg,eventually_ge_atTop 10] with t hg ht F hd
  unfold ratioCost
  rw [← exp_zero]
  (first | apply Cap.mono | apply Cap.out | apply Cap.lt)
  · repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num
  try push_cast
  rw [exp_zero,max_eq_left (by linarith : 100 ≤ 10*t),max_eq_left (by linarith : 100 ≤ 10*t+1),
    max_eq_left (by linarith : 0 ≤ 100+(10*t+1+1)),max_eq_left (by norm_num : (0:ℝ) ≤ 100+1)]
  have hb : bonus F.K (exp (111*t)) ≤ (24+16*(111*t+1))*t^3 := by
    change (24+16*log (exp (111*t)+1))*(F.degree:ℝ) ≤ _
    exact mul_le_mul (by linarith [log_plus (show 0 ≤ 111*t by linarith)]) hd
      (by positivity) (by linarith)
  linarith only [hg,hb,mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 103+10*t),hd]
end
section
open Counting
variable {I₁ I₂ : NZ F.K} {𝒜 : Finset (NZ F.K)} {s' : Segment} {c' : Comparison}
variable {θ θ' ξ η : ℝ}
variable {ctx : Conditions P F θ}
set_option maxHeartbeats 1200000 in
theorem pass_cost_event (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, 4*shadeCost*(1+passCost C (exp (115*t)) (exp (100*t))) ≤
      exp (160*t) := by
  have hg : ∀ᶠ t : ℝ in atTop,
      4*shadeCost*(1+exp 16*(1+exp (15*t))*(8*C*(1+exp (115*t)))) ≤ exp (160*t) := by
    ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hg] with t ht
  rwa [passCost,← exp_sub,show 115*t-100*t = 15*t by ring]
def Main (P : Finset ℂ) (F : StableField) (θ : ℝ) :=
  swaps F (L P.card) (exp (100*θ))
theorem terminal_count (hs : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
    ∀ {T : Finset (Place F.K)}, Half F (Main P F t) T →
      passingRate T * P.card ≤ exp (160*t)*distinctDistances P := by
  obtain ⟨C,hc,hC⟩ := hs
  filter_upwards [scale_event,ratio_cost_event,pass_cost_event C] with t hsc hr hg P F hp T ht
  exact (terminal_estimate hp.room (hsc _ hp.space) hp.nonreal ht hC
    (by linarith) hp.many (exp_pos _).le (hr _ hp.deg)).trans
      (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))
theorem Conditions.npos (ctx : Conditions P F θ) : 0 < (P.card:ℝ) :=
  by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) ctx.many
theorem box_terminal (hs : ∃ C : ℝ, 1 ≤ C ∧ SparseCount C) :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, Conditions P F t →
      exp (-111*t) ≤ ratio P := by
  filter_upwards [terminal_count hs,scale_event,eventually_ge_atTop 7] with t hc hsc ht P F hp
  obtain ⟨T,hf⟩ := select F (L P.card) (exp (100*t))
  have sc := hsc _ hp.space
  have hm : exp (100*t) ≤ L P.card :=
    (exp_le_exp.mpr (by linarith)).trans hp.space
  have h := half_density (hp.room.interval sc.high (swap_range F (L P.card) _)) hm hf
  rw [log_exp] at h
  rw [ratio,le_div_iff₀ hp.npos]
  apply le_of_mul_le_mul_left _ (exp_pos (160*t))
  calc
    _ = exp (49*t)*P.card := by rw [← mul_assoc,← exp_add]; ring_nf
    _ ≤ passingRate T * √(L P.card)*P.card :=
      mul_le_mul_of_nonneg_right ((exp_le_exp.mpr (by linarith)).trans h) hp.npos.le
    _ ≤ _ := by
      rw [mul_right_comm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc hp hf) (sqrt_nonneg _)
end
end Terminal
end
end Wide
end
end Signal
end
end Erdos89.Rotation
end
section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox
section
open Erdos89.Progress Growth Descent Initial
variable {P V : Finset ℂ} {t H T : ℝ} {F : StableField} {m n : ℕ}
-- NormalizeBox
theorem geom_bound (F : StableField) :
    geomFactor F.K ≤ exp (delta F.K / 2 + 2*(F.degree:ℝ)) := by
  have hi : (1 : Ideal (𝓞 F.K)) ≠ 0 := one_ne_zero
  have h := minkowski_log hi
  have he : FractionalIdeal.absNorm (frac hi).val =
      (Ideal.absNorm (1 : Ideal (𝓞 F.K)):ℚ) := FractionalIdeal.coeIdeal_absNorm _
  rw [bound_toReal,he,logN,map_one,Nat.cast_one,Rat.cast_one,one_mul,
    Nat.cast_one,log_one,zero_add] at h
  exact h.le
set_option maxHeartbeats 1200000 in
theorem balancing_rate :
    ∀ᶠ t : ℝ in atTop, ∀ (F : StableField), (F.degree:ℝ) ≤ t^3 →
      delta F.K ≤ exp t → balancingCost F (exp t) ≤ exp (exp (2*t)) := by
  have hh : ∀ᶠ t : ℝ in atTop, 1 + 2*exp (1*t) + 2*t^3 ≤ exp (2*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hh,eventually_ge_atTop 0] with t h ht F hd hδ
  rw [one_mul] at h
  let s := exp t/2 + 2*t^3 + exp t
  have hs : 1 ≤ exp s := one_le_exp_iff.mpr (by unfold s; positivity)
  have ha : geomFactor F.K * exp (exp t) ≤ exp s := by
    unfold s
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right ((geom_bound F).trans (exp_le_exp.mpr (by linarith only [hd,hδ])))
      (exp_pos _).le
  calc
    _ ≤ exp 1 * exp s := by
      unfold balancingCost
      linarith only [ha,hs,mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos s).le]
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; unfold s; linarith [exp_pos t]
theorem balanced_cap (hn : 0 < n) (hc : balancingCost F T ≤ exp H) :
    balancingCost F T * Erdos89.scale F.degree n ≤ radius F H (L n) := by
  rw [radius,exp_add,Erdos89.scale,rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply mul_le_mul hc _ (exp_pos _).le (exp_pos _).le
  rw [exp_le_exp,stretch,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (log_le_L hn) (by positivity)
theorem clears_one (b : BoxData P F T) {a : F.K} (ha : a ∈ b.lattice⁻¹)
    (x : ℂ) (hx : x ∈ P) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧
      IsIntegral ℤ ((m:ℂ) * ((a:ℂ)*(b.u*x+b.v))) := by
  obtain ⟨m,hm,hmt,hmem⟩ := b.clears x hx
  have h := FractionalIdeal.mul_mem_mul ha hmem
  rw [inv_mul_cancel₀ b.nonzero] at h
  obtain ⟨z,hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F.K)⁰).mp h
  refine ⟨m,hm,hmt,?_⟩
  have hc : IsIntegral ℤ (F.evalC z) :=
    (RingOfIntegers.isIntegral_coe z).map (RingHom.toIntAlgHom F.K.subtype)
  have he : F.evalC z = (m:ℂ) * ((a:ℂ)*(b.u*x+b.v)) := by
    change F.K.subtype (algebraMap (𝓞 F.K) F.K z) = _
    rw [hz,map_mul,map_mul,map_natCast,mul_left_comm]
    rfl
  rwa [← he]
set_option maxHeartbeats 1400000 in
theorem normalize (b : BoxData P F T) (hp : 0 < P.card)
    (hh : 100 ≤ H) (hd : (F.degree:ℝ) ≤ H) (ht : T ≤ H)
    (hc : balancingCost F T ≤ exp H) :
    ∃ u v : ℂ, u ≠ 0 ∧ Nonempty (Room (Progress.copy P u v) F H) := by
  obtain ⟨a,ha,hne,hsmall⟩ := b.multiplier hp
  let u := (a:ℂ)*b.u
  let v := (a:ℂ)*b.v
  have hu : u ≠ 0 := mul_ne_zero (F.K.subtype.injective.ne hne) b.hu
  let A := Progress.copy P u v
  have he (x : ℂ) : u*x+v = (a:ℂ)*(b.u*x+b.v) := by unfold u v; ring
  have hclear : ∀ y ∈ A, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*y) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [he]
    obtain ⟨m,hm,hm',hi⟩ := clears_one b ha x hx
    exact ⟨m,hm,hm'.trans (exp_le_exp.mpr ht),hi⟩
  choose! m hm hle hi using hclear
  refine ⟨u,v,hu,⟨hh,hd,b.discr.trans ht,m,hm,hle,hi,?_⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [he,copy_card P hu]
  refine ⟨a * (⟨b.u*x+b.v,b.image x hx⟩:F.K),rfl,fun σ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (b.bounded _ hx σ) (norm_nonneg _)).trans
    ((hsmall σ).le.trans (balanced_cap hp hc))
def exponent : ℝ := 1/100000000000000
structure Start (P : Finset ℂ) (F : StableField) (t : ℝ) where
  room : Room P F (exp (2*t))
  many : 4 ≤ P.card
  space : exp (100000000000000*t) ≤ L P.card
  deg : (F.degree:ℝ) ≤ t^3
  nonreal : Nonreal F
  large : 100 ≤ t
theorem admissible_space (ha : Admissible P exponent t) :
    exp (100000000000000*t) ≤ L P.card := by
  rw [← le_log_iff_exp_le (L_pos (by have := ha.1; omega))]
  have h := ha.2.1
  unfold exponent W at h
  linarith only [h]
set_option maxHeartbeats 1400000 in
theorem normalize_admissible :
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P exponent t → ratio P ≤ 1 →
      ∃ (u v : ℂ) (F : StableField), u ≠ 0 ∧ Nonempty (Start (Progress.copy P u v) F t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp nonreal_of_few
  have h₁ : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (2*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [balancing_rate,h₁,eventually_ge_atTop 100,eventually_ge_atTop (N:ℝ)]
    with t hc h₁ ht hN' P ha hp
  have hs := admissible_space ha
  obtain ⟨hn,_,F,hd,⟨b⟩⟩ := ha
  have hz : 0 < P.card := by omega
  have h₂ : 100000000000000*t + 1 ≤ 2*(P.card:ℝ) - 1 :=
    ((add_one_le_exp _).trans hs).trans (log_le_sub_one_of_pos (by positivity))
  have hn' : N ≤ P.card := by exact_mod_cast (show (N:ℝ) ≤ P.card by linarith)
  have h₄ : 4 ≤ P.card := by exact_mod_cast (show (4:ℝ) ≤ P.card by linarith)
  obtain ⟨u,v,hu,⟨rm⟩⟩ := normalize b hz (by linarith [add_one_le_exp (2*t)])
    (hd.trans h₁) (exp_le_exp.mpr (by linarith)) (hc _ hd b.discr)
  have he := copy_card P hu v
  have hq := hN P.card hn' _ he ((scaled_ratio P hu v).trans hp) F (fun _ h => rm.field h)
  exact ⟨u,v,F,hu,⟨rm,he.symm ▸ h₄,by rwa [he],hd,hq,ht⟩⟩
theorem half_log (hn : 1 ≤ n) (hm : 1 ≤ m) (h : n ≤ 2*m) : L n ≤ L m + 1 := by
  apply (L_mono hn h).trans
  rw [L,L,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),add_comm]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem half_stretch (F : StableField) (h : L n ≤ L m + 1) :
    stretch F (L n) ≤ stretch F (L m) + 1 := by
  rw [stretch,stretch]
  have hd := dim_one F
  have hd' : 0 < (F.degree:ℝ) := by linarith
  rw [div_le_iff₀ hd',add_mul,div_mul_cancel₀ _ hd'.ne']
  linarith
theorem grow_exp {x y : ℝ} (hx : 0 ≤ x) (hy : 1+x ≤ y) : 1 + exp x ≤ exp y := by
  apply le_trans _ (exp_le_exp.mpr hy)
  rw [exp_add]
  have := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos x).le
  linarith [one_le_exp_iff.mpr hx]
set_option maxHeartbeats 1400000 in
theorem Start.conditions (s : Start P F t) (hs : V ⊆ P) (hv : P.card ≤ 2*V.card)
    (hr : ratio V ≤ 1) : Nonempty (Conditions V F t) := by
  have hn := s.many
  have ht := s.large
  have hl := half_log (by omega : 1 ≤ P.card) (by omega : 1 ≤ V.card) hv
  have hh : 1 + exp (2*t) ≤ exp (3*t) :=
    grow_exp (by linarith) (by linarith)
  have he : exp (2*t) ≤ exp (3*t) := by linarith
  let r := s.room
  have rm : Room V F (exp (3*t)) := {
    min := r.min.trans he
    dim := r.dim.trans he
    disc := r.disc.trans he
    den := r.den
    pos := fun _ h => r.pos _ (hs h)
    den_le := fun _ h => (r.den_le _ (hs h)).trans (exp_le_exp.mpr he)
    ok := fun _ h => r.ok _ (hs h)
    cap := fun _ h => (r.cap _ (hs h)).mono (by
      rw [radius,radius,exp_le_exp]
      linarith only [hh,half_stretch F hl]) }
  refine ⟨rm,by omega,?_,hr,s.deg,s.nonreal⟩
  have hw : 1 + exp (1000000000000*t) ≤ exp (100000000000000*t) :=
    grow_exp (by linarith) (by linarith)
  linarith only [hw,s.space,hl]
end
end Erdos89.Rotation.Signal.Wide.Terminal.Rebox
end
section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox
namespace Erdos89
set_option maxHeartbeats 1000000 in
theorem terminal_bound (hs : ∃ C : ℝ, 1 ≤ C ∧ Motion.SparseCount C) : Erdos89.Terminal exponent := by
  have he : ∀ᶠ t : ℝ in atTop, 111*t ≤ exp (110*t) := by ((first | apply Erdos89.Growth.Rate.le | apply Erdos89.Growth.Rate.lt); (repeat' first | apply Erdos89.Growth.Rate.const | apply Erdos89.Growth.Rate.self | exact Erdos89.Growth.Rate.power _ | apply Erdos89.Growth.Rate.pow | apply Erdos89.Growth.Rate.div | apply Erdos89.Growth.Rate.mul | apply Erdos89.Growth.Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [normalize_admissible,Rotation.Signal.Wide.Terminal.box_terminal hs,he,
    eventually_ge_atTop 0] with t hn hh he ht P ha
  by_cases hr : ratio P ≤ 1
  · obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn P ha hr
    have hq : ratio (Progress.copy P u v) = ratio P := ratio_direct hu _ _
    obtain ⟨ctx⟩ := s.conditions Subset.rfl (by omega) (hq.le.trans hr)
    rw [← hq]
    apply le_trans _ (hh ctx)
    rw [exp_le_exp,neg_mul,neg_le_neg_iff,← exp_nat_mul]
    push_cast
    exact he
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans (le_of_not_ge hr)
end Erdos89
end
end
open Filter
theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2.H4 := by
  intro hs
  filter_upwards [Erdos89.terminal_bound (Erdos89.Motion.sparse_of_pairs hs)] with t ht
  rintro P ⟨hp,hw,K,nf,hst,hdeg,u,v,hu,h,I,R,hI,hR,hPair,hd,hvol,hb,hc⟩
  let F : Erdos89.StableField := {K:=K, nf:=nf, stable:=hst}
  exact ht P ⟨hp,hw,F,hdeg,⟨⟨⟨u,v,hu,h⟩,I,hI,R,hR,hPair,hd,hvol,hb,hc⟩⟩⟩
