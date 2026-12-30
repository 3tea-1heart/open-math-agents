import OMAReductions.R_Erdos89_erdos_89_R3
import Mathlib

/-!
Erdős 89. 归约到稀疏刚体运动计数、初始盒子、盒子收缩和终端计数。
据 Liam Price 的 §1.2 和 https://github.com/Leeham06972452/erdos-89
(Basic, Boxes, Asymptotics, Iteration, Reduction, Apache-2.0) 改编。
在假设中直接展开数域和分式理想的条件，结论转为 R3 所需的二进制对数界。
-/

open Filter Finset EuclideanGeometry NumberField
open scoped Classical Topology ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2

/-- 平移和旋转的稀疏关联界。每个运动由复乘数和位移给出。 -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card

/-- 初始盒子。在距离数较少时，统一保留至少八十分之一的点。 -/
def H2 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_nf : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → ∀ᶠ n : ℕ in atTop,
    ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
    ∃ Q ⊆ P, (1/80:ℝ)*n ≤ Q.card ∧ box Q (Real.exp (δ*W n)) (100*W n^2)

/-- 盒子收缩 -/
def H3 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_nf : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  let Admissible := fun (P : Finset ℂ) (δ₀ t : ℝ) =>
    2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ box P (Real.exp t) (t ^ 3)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P (1/100000000000000) t → ratio P ≤ 1/2 →
    ∃ Q ⊆ P, (P.card : ℝ) * (1 - 1 / t ^ 4) ≤ Q.card ∧
      box Q (Real.exp (t / 2)) ((t / 2) ^ 3)

/-- 终端计数 -/
def H4 : Prop :=
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_nf : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  let Admissible := fun (P : Finset ℂ) (δ₀ t : ℝ) =>
    2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ box P (Real.exp t) (t ^ 3)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P (1/100000000000000) t →
    Real.exp (-(Real.exp t) ^ 110) ≤ ratio P

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos89_erdos_89_R3.H2 := by
  intro hs hf hi he
  have hFirst := hf hs
  have hImp := hi hs
  have hEnd := he hs
  let L := fun n : ℕ => Real.log (2 * (n : ℝ))
  let W := fun n : ℕ => Real.log (L n)
  let ratio := fun P : Finset ℂ => (distinctDistances P : ℝ) * Real.sqrt (L P.card) / P.card
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_nf : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      Real.log |(NumberField.discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * Real.exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  let BadSequence := fun P : ℕ → Finset ℂ =>
    Tendsto (fun i => (P i).card) atTop atTop ∧ Tendsto (fun i => ratio (P i)) atTop (𝓝 0)
  let Admissible := fun (P : Finset ℂ) (δ₀ t : ℝ) =>
    2 ≤ P.card ∧ t ≤ δ₀ * W P.card ∧ box P (Real.exp t) (t ^ 3)
  let FirstBox :=
    ∀ δ : ℝ, 0 < δ → δ ≤ 0.01 → ∀ᶠ n : ℕ in atTop,
      ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1/4 →
      ∃ Q ⊆ P, (1/80:ℝ)*n ≤ Q.card ∧ box Q (Real.exp (δ*W n)) (100*W n^2)
  let Improvement := fun δ₀ C : ℝ =>
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
      ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
        box Q (Real.exp (t / 2)) ((t / 2) ^ 3)
  let Terminal := fun δ₀ : ℝ =>
    ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, Admissible P δ₀ t →
      Real.exp (-(Real.exp t) ^ 110) ≤ ratio P
  let ComplexBound := ∃ c : ℝ, 0 < c ∧ ∀ P : Finset ℂ, 2 ≤ P.card →
    c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ)
  have box_degree {P : Finset ℂ} {T d d' : ℝ} (h : box P T d) (hd : d ≤ d') : box P T d' := by
    obtain ⟨K,nf,st,hk,hb⟩ := h
    exact ⟨K,nf,st,hk.trans hd,hb⟩
  have mem_distanceSet {X : Type} [MetricSpace X] {P : Finset X} {r : ℝ} :
      r ∈ distanceSet P ↔ ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ dist x y = r := by
    constructor
    · intro hr
      obtain ⟨⟨x,y⟩, hp, e⟩ := mem_image.mp hr
      obtain ⟨hx,hy,h⟩ := mem_offDiag.mp hp
      exact ⟨x,hx,y,hy,h,e⟩
    · rintro ⟨x,hx,y,hy,h,rfl⟩
      exact mem_image.mpr ⟨(x,y), mem_offDiag.mpr ⟨hx,hy,h⟩, rfl⟩

  have distanceSet_pos {X : Type} [MetricSpace X] {P : Finset X} {r : ℝ} (h : r ∈ distanceSet P) : 0 < r := by
    obtain ⟨x,_,y,_,hne,rfl⟩ := mem_distanceSet.mp h
    exact dist_pos.mpr hne

  have distanceSet_mono {X : Type} [MetricSpace X] {P Q : Finset X} (h : Q ⊆ P) :
      distanceSet Q ⊆ distanceSet P := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_distanceSet.mp hd
    exact mem_distanceSet.mpr ⟨x,h hx,y,h hy,hne,rfl⟩

  have distinctDistances_mono {X : Type} [MetricSpace X] {P Q : Finset X} (h : Q ⊆ P) :
      distinctDistances Q ≤ distinctDistances P :=
    card_le_card (distanceSet_mono h)

  have distinctDistances_pos {X : Type} [MetricSpace X] {P : Finset X} (h : 2 ≤ P.card) :
      0 < distinctDistances P := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h
    exact card_pos.mpr ⟨dist x y, mem_distanceSet.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩
  have log_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < n from hn)

  have log_le_L {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ L n := by
    exact Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])

  have L_pos {n : ℕ} (hn : 1 ≤ n) : 0 < L n := by
    apply Real.log_pos
    have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

  have L_mono {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : L n ≤ L m := by
    unfold L
    apply Real.log_le_log (by positivity)
    gcongr

  have L_le_log {n : ℕ} (hn : 2 ≤ n) : L n ≤ 2 * Real.log (n : ℝ) := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold L
    rw [Real.log_mul (by norm_num) (by positivity), two_mul]
    exact add_le_add_left (Real.log_le_log (by norm_num) h) _

  have sqrt_L_le {n : ℕ} (hn : 2 ≤ n) :
      Real.sqrt (L n) ≤ 2 * Real.sqrt (Real.log n) := by
    have hp := log_pos hn
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith [L_le_log hn]

  have tendsto_L : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0 : ℝ) < 2 by norm_num))

  have tendsto_W : Tendsto W atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_L

  have ratio_nonneg (P : Finset ℂ) : 0 ≤ ratio P := by
    unfold ratio
    positivity
  have ratio_subset {P Q : Finset ℂ} (hs : Q ⊆ P) (hQ : 1 ≤ Q.card) :
      ratio Q * (Q.card : ℝ) ≤ ratio P * P.card := by
    have hc := card_le_card hs
    have hp := hQ.trans hc
    unfold ratio
    rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul (by exact_mod_cast distinctDistances_mono hs)
      (Real.sqrt_le_sqrt (L_mono hQ hc)) (Real.sqrt_nonneg _) (by positivity)

  have ratio_subset_lt {P Q : Finset ℂ} {a b : ℝ} (hs : Q ⊆ P)
      (hQ : 1 ≤ Q.card) (ha : a * P.card ≤ (Q.card : ℝ))
      (hb : 0 ≤ b) (hr : ratio P < a * b) : ratio Q < b := by
    have hp := hQ.trans (card_le_card hs)
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ _)
    calc
      _ ≤ _ := ratio_subset hs hQ
      _ < (a*b) * P.card := mul_lt_mul_of_pos_right hr (by positivity)
      _ = b * (a * P.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hb

  have uniform_of_eventual {X : Type} [MetricSpace X] {b : ℝ} (hb : 0 < b)
      (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset X, P.card = n →
        b * n / Real.sqrt (Real.log n) ≤ (distinctDistances P : ℝ)) :
      ∃ c : ℝ, 0 < c ∧ ∀ P : Finset X, 2 ≤ P.card →
        c * P.card / Real.sqrt (Real.log P.card) ≤ (distinctDistances P : ℝ) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    let a := Real.sqrt (Real.log 2) / ((N : ℝ) + 1)
    have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 < a := by unfold a; positivity
    refine ⟨min b a, lt_min hb ha, fun P hp => ?_⟩
    have hs : 0 < Real.sqrt (Real.log P.card) := Real.sqrt_pos.mpr (log_pos hp)
    by_cases he : N ≤ P.card
    · exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left b a) (Nat.cast_nonneg P.card)) hs.le)
        (hN _ he P rfl)
    · have hd : (1 : ℝ) ≤ distinctDistances P := by
        exact_mod_cast (show 1 ≤ distinctDistances P from distinctDistances_pos hp)
      apply le_trans _ hd
      rw [div_le_iff₀ hs, one_mul]
      calc
        _ ≤ a * ((N : ℝ) + 1) :=
          mul_le_mul (min_le_right _ _) (by
            have hle : (P.card : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_ge he)
            linarith) (by positivity) ha.le
        _ = Real.sqrt (Real.log 2) := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have complex_of_ratio {b : ℝ} (hb : 0 < b)
      (h : ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → b ≤ ratio P) :
      ComplexBound := by
    apply uniform_of_eventual (half_pos hb)
    filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hh hn
    intro P hP
    have hc := hh P hP
    subst n
    have hs := Real.sqrt_pos.mpr (log_pos hn)
    rw [div_le_iff₀ hs]
    have h' := (le_div_iff₀ (show 0 < (P.card : ℝ) by positivity)).mp hc
    have hh' := mul_le_mul_of_nonneg_left (sqrt_L_le hn) (Nat.cast_nonneg (distinctDistances P))
    linarith only [h',hh']

  have counterexamples (h : ¬ComplexBound) : ∃ P : ℕ → Finset ℂ, BadSequence P := by
    have bad (i : ℕ) : ∃ P : Finset ℂ, i ≤ P.card ∧ ratio P < ((i : ℝ) + 1)⁻¹ := by
      by_contra! hi
      apply h
      apply complex_of_ratio (show (0 : ℝ) < ((i : ℝ)+1)⁻¹ by positivity)
      filter_upwards [eventually_ge_atTop i] with n hn
      exact fun P hp => hi P (hp.symm ▸ hn)
    choose P hP hr using bad
    refine ⟨P,tendsto_atTop_mono hP tendsto_id, ?_⟩
    have hu : Tendsto (fun i : ℕ => ((i : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun i => ratio_nonneg (P i)) (fun i => (hr i).le)
  have dense_card {a : ℝ} (ha : 0 < a) :
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, a * n ≤ (m : ℝ) → 2 ≤ m ∧ W n ≤ 2 * W m := by
    filter_upwards [eventually_ge_atTop 1, tendsto_L.eventually (eventually_ge_atTop (-2 * Real.log a)),
      tendsto_W.eventually (eventually_ge_atTop (2 * Real.log 2)),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / a))]
      with n hn hl hw hlarge
    intro m hm
    have hm' : 2 ≤ m := by
      have h : (2 : ℝ) ≤ m := ((div_le_iff₀' ha).mp hlarge).trans hm
      exact_mod_cast h
    refine ⟨hm', ?_⟩
    have hlog : Real.log a + L n ≤ L m := by
      unfold L
      rw [← Real.log_mul ha.ne' (by positivity)]
      apply Real.log_le_log (by positivity)
      linarith
    have hl' : L n ≤ 2 * L m := by linarith
    have hu := Real.log_le_log (L_pos hn) hl'
    rw [Real.log_mul (by norm_num) (L_pos (by omega : 1 ≤ m)).ne'] at hu
    change W n ≤ Real.log 2 + W m at hu
    change 2 * Real.log 2 ≤ W n at hw
    linarith

  have initial_degree {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, 100 * W n ^ 2 ≤ (δ * W n) ^ 3 := by
    filter_upwards [tendsto_W.eventually (eventually_ge_atTop (100 / δ ^ 3))] with n hn
    have h : 100 ≤ W n * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hn
    calc
      _ ≤ (W n * δ ^ 3) * W n ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring

  have step_cutoff {δ₀ C : ℝ} (_hC : 0 ≤ C)
      (himp : Improvement δ₀ C) (y : ℝ) :
      ∃ B : ℝ, 0 < B ∧ y ≤ B ∧
        (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
        (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
          ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
            box Q (Real.exp (t / 2)) ((t / 2) ^ 3)) := by
    obtain ⟨x,hx⟩ := eventually_atTop.1 himp
    let B := max (max x y) (max 1 (2*C))
    have hB : 1 ≤ B := le_trans (le_max_left ..) (le_max_right ..)
    refine ⟨B,by linarith, (le_max_right x y).trans (le_max_left ..), ?_, fun t ht => hx t (le_trans (le_trans
      (le_max_left x y) (le_max_left ..)) ht)⟩
    intro t ht
    have ht₁ := hB.trans ht
    have ht₂ : 2*C ≤ t := le_trans (le_trans (le_max_right ..) (le_max_right ..)) ht
    have hp : t ≤ t ^ 4 := le_self_pow₀ ht₁ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith

  have common_cutoff {δ₀ C : ℝ} (hC : 0 ≤ C)
      (himp : Improvement δ₀ C) (hterm : Terminal δ₀) :
      ∃ B : ℝ, 0 < B ∧
        (∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2) ∧
        (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t → ratio P ≤ 1/2 →
          ∃ Q ⊆ P, (P.card : ℝ) * (1 - C / t ^ 4) ≤ Q.card ∧
            box Q (Real.exp (t / 2)) ((t / 2) ^ 3)) ∧
        (∀ t : ℝ, B ≤ t → ∀ P : Finset ℂ, Admissible P δ₀ t →
          Real.exp (-(Real.exp t) ^ 110) ≤ ratio P) := by
    obtain ⟨y,hy⟩ := eventually_atTop.1 hterm
    obtain ⟨B,hB,hBy,loss,step⟩ := step_cutoff hC himp y
    exact ⟨B,hB,loss,step,fun t ht => hy t (hBy.trans ht)⟩

  have transport_size {s m q C t : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
      (hc : C / t ^ 4 ≤ 1/2)
      (h : s * (1 - C / t ^ 4) ≤ m)
      (step : m * (1 - C / t ^ 4) ≤ q) :
      s * (1 - C / (t / 2) ^ 4) ≤ q := by
    have hc' : 0 ≤ C / t ^ 4 := by positivity
    have he : C / (t / 2) ^ 4 = 16 * (C / t ^ 4) := by ring
    rw [he]
    calc
      _ ≤ s * ((1 - C / t ^ 4) * (1 - C / t ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ hs
        nlinarith only [hc',sq_nonneg (C / t ^ 4)]
      _ = s * (1 - C / t ^ 4) * (1 - C / t ^ 4) := by ring
      _ ≤ m * (1 - C / t ^ 4) := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ q := step

  have descend {P : Finset ℂ} {δ₀ C B t₀ s : ℝ}
      (hB : 0 < B) (hs : 0 ≤ s) (hC : 0 ≤ C)
      (loss : ∀ t : ℝ, B ≤ t → C / t ^ 4 ≤ 1/2)
      (step : ∀ t : ℝ, B ≤ t → ∀ Q : Finset ℂ, Admissible Q δ₀ t → ratio Q ≤ 1/2 →
        ∃ R ⊆ Q, (Q.card : ℝ) * (1 - C / t ^ 4) ≤ R.card ∧
          box R (Real.exp (t / 2)) ((t / 2) ^ 3))
      (valid : ∀ Q ⊆ P, s / 2 ≤ (Q.card : ℝ) →
        2 ≤ Q.card ∧ t₀ ≤ δ₀ * W Q.card ∧ ratio Q ≤ 1/2)
      {t : ℝ} (ht : B ≤ t) (hu : t ≤ t₀)
      {Q : Finset ℂ} (hq : Q ⊆ P) (hn : s * (1 - C / t ^ 4) ≤ Q.card)
      (hbox : box Q (Real.exp t) (t ^ 3)) :
      ∃ R ⊆ P, s / 2 ≤ (R.card : ℝ) ∧
        ∃ u : ℝ, B ≤ u ∧ u ≤ 2 * B ∧ Admissible R δ₀ u := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t/B) (show (1 : ℝ) < 2 by norm_num)
    have bound : t ≤ 2 ^ k * B := ((div_lt_iff₀ hB).mp hk).le
    clear hk
    induction k generalizing t Q with
    | zero =>
      have hhalf : s / 2 ≤ (Q.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (loss t ht) hs
        linarith
      obtain ⟨h2,hw,_⟩ := valid Q hq hhalf
      rw [pow_zero,one_mul] at bound
      exact ⟨Q,hq,hhalf,t,ht,by linarith,h2,hu.trans hw,hbox⟩
    | succ k ih =>
      have hhalf : s / 2 ≤ (Q.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left (loss t ht) hs
        linarith
      obtain ⟨h2,hw,hr⟩ := valid Q hq hhalf
      have hadm : Admissible Q δ₀ t := ⟨h2,hu.trans hw,hbox⟩
      by_cases stop : t ≤ 2 * B
      · exact ⟨Q,hq,hhalf,t,ht,stop,hadm⟩
      obtain ⟨R,hrq,hrn,hrb⟩ := step t ht Q hadm hr
      rw [pow_succ] at bound
      exact ih (t := t/2) (by linarith) (by linarith) (hrq.trans hq)
        (transport_size hs hC (loss t ht) hn hrn) hrb (by linarith)
  have first_box_on_bad_sequence (hB : FirstBox)
      {P : ℕ → Finset ℂ} (bad : BadSequence P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
      ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ δ₀ ∧ ∃ c : ℝ, 0 < c ∧
        ∃ᶠ i in atTop, ∃ Q ⊆ P i, c * (P i).card ≤ (Q.card : ℝ) ∧
          box Q (Real.exp (δ * W (P i).card)) ((δ * W (P i).card) ^ 3) := by
    let δ := min 0.01 (δ₀ / 2)
    have hδ : 0 < δ := lt_min (by norm_num) (half_pos hδ₀)
    refine ⟨δ,hδ,by linarith [show δ ≤ δ₀ / 2 from min_le_right ..],1/80,by norm_num,?_⟩
    apply Eventually.frequently
    filter_upwards [bad.1.eventually (hB δ hδ (min_le_left ..)),
      bad.2.eventually_le_const (show (0:ℝ) < 1/4 by norm_num),
      bad.1.eventually (initial_degree hδ)] with i hf hr hd
    obtain ⟨Q,hQ,hn,hb⟩ := hf (P i) rfl hr
    exact ⟨Q,hQ,hn,box_degree hb hd⟩

  have no_bad_sequence (hB : FirstBox)
      {δ₀ C : ℝ} (hδ₀ : 0 < δ₀) (hC : 0 ≤ C)
      (himp : Improvement δ₀ C) (hterm : Terminal δ₀)
      (P : ℕ → Finset ℂ) (bad : BadSequence P) : False := by
    obtain ⟨B,hBpos,loss,step,term⟩ := common_cutoff hC himp hterm
    obtain ⟨δ,hδ,hδ',c,hc,hfreq⟩ := first_box_on_bad_sequence hB bad hδ₀
    let b := Real.exp (-(Real.exp (2*B)) ^ 110)
    have hb : 0 < b := Real.exp_pos _
    let a := c/2
    have ha : 0 < a := half_pos hc
    have hlarge := (tendsto_W.comp bad.1).eventually (eventually_ge_atTop (B / δ))
    have hcard := bad.1.eventually (dense_card ha)
    have hsmall := bad.2.eventually (gt_mem_nhds (show 0 < a * min (1/2) b from
      mul_pos ha (lt_min (by norm_num) hb)))
    obtain ⟨i,⟨Q,hQ,hn,hbox⟩,hl,hv,hr⟩ :=
      (hfreq.and_eventually (hlarge.and (hcard.and hsmall))).exists
    let n := (P i).card
    let t₀ := δ * W n
    change B / δ ≤ W n at hl
    change ratio (P i) < a * min (1/2) b at hr
    change c * (n : ℝ) ≤ (Q.card : ℝ) at hn
    have ht : B ≤ t₀ := (div_le_iff₀' hδ).mp hl
    have small (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
        2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R < min (1/2) b := by
      have hsize : a * n ≤ (R.card : ℝ) := by unfold a; linarith
      obtain ⟨h2,hw⟩ := hv R.card hsize
      have hwn : 0 ≤ W n := by linarith [div_pos hBpos hδ]
      change W n ≤ 2 * W R.card at hw
      refine ⟨h2, ?_, ratio_subset_lt hR (by omega) hsize (le_min (by norm_num) hb.le) hr⟩
      calc
        t₀ ≤ (δ₀ / 2) * W n := mul_le_mul_of_nonneg_right (by linarith) hwn
        _ ≤ (δ₀ / 2) * (2 * W R.card) := mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring
    have valid (R : Finset ℂ) (hR : R ⊆ P i) (hrn : (Q.card : ℝ) / 2 ≤ R.card) :
        2 ≤ R.card ∧ t₀ ≤ δ₀ * W R.card ∧ ratio R ≤ 1/2 := by
      obtain ⟨h2,hw,hmin⟩ := small R hR hrn
      exact ⟨h2,hw,hmin.le.trans (min_le_left ..)⟩
    have hstart : (Q.card : ℝ) * (1 - C / t₀ ^ 4) ≤ Q.card :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
    obtain ⟨R,hR,hrn,u,hu,h2b,hadm⟩ :=
      descend hBpos (Nat.cast_nonneg Q.card) hC loss step valid ht le_rfl hQ hstart hbox
    have hlow : b ≤ ratio R := by
      refine le_trans ?_ (term u hu R hadm)
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr h2b) _)
    exact (not_lt_of_ge hlow) (lt_of_lt_of_le (small R hR hrn).2.2 (min_le_right ..))
  have hComplex : ComplexBound := by
    by_contra hn
    obtain ⟨P,hP⟩ := counterexamples hn
    exact no_bad_sequence hFirst (δ₀ := 1/100000000000000) (C := 1)
      (by norm_num) zero_le_one hImp hEnd P hP
  obtain ⟨c,hc,h⟩ := hComplex
  obtain ⟨C,hC⟩ := exists_nat_gt (2/c)
  refine ⟨C,2,?_⟩
  intro n hn
  obtain ⟨S,hS⟩ := Infinite.exists_subset_card_eq ℝ² n
  obtain ⟨P,hP,hm⟩ : ∃ P : Finset ℝ², P.card = n ∧
      distinctDistances P = minimalDistinctDistances ℝ² n :=
    Nat.sInf_mem (s := {m : ℕ | ∃ P : Finset ℝ², P.card = n ∧ distinctDistances P = m})
      ⟨_,S,hS,rfl⟩
  let f : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have he : (P.image f).card = n := (card_image_of_injective _ f.injective).trans hP
  have hl := h (P.image f) (he.symm ▸ hn)
  have hdist : distanceSet (P.image f) = distanceSet P := by
    ext r
    simp only [mem_distanceSet]
    constructor
    · rintro ⟨a,ha,b,hb,hab,rfl⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact ⟨x,hx,y,hy,fun hxy => hab (congrArg f hxy), (f.isometry.dist_eq x y).symm⟩
    · rintro ⟨x,hx,y,hy,hxy,rfl⟩
      exact ⟨_,mem_image_of_mem f hx,_,mem_image_of_mem f hy,f.injective.ne hxy,f.isometry.dist_eq x y⟩
  have heq : distinctDistances (P.image f) = minimalDistinctDistances ℝ² n :=
    (congrArg Finset.card hdist).trans hm
  rw [he,heq,div_le_iff₀ (Real.sqrt_pos.mpr (log_pos hn))] at hl
  let m := Nat.log 2 n
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hlog : Real.log (n : ℝ) ≤ 2 * m := by
    have hlt : (n : ℝ) < 2 ^ (m+1) := by
      exact_mod_cast (Nat.lt_pow_of_log_lt (b := 2) (x := m + 1) (y := n) (by decide) (Nat.lt_succ_self m))
    have hu := Real.log_le_log (by positivity : 0 < (n : ℝ)) hlt.le
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  let g : ℝ := minimalDistinctDistances ℝ² n
  have hc' : 2 ≤ (C : ℝ) * c := ((div_lt_iff₀ hc).mp hC).le
  have hg : 2 * (n : ℝ) ≤ (C : ℝ) * (g * Real.sqrt (Real.log n)) :=
    calc
      _ ≤ C * c * (n : ℝ) := mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = (C : ℝ) * (c*n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity) hg 2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (log_pos hn).le] at hsq
  have hh := mul_le_mul_of_nonneg_left hlog (sq_nonneg ((C : ℝ)*g))
  have goal : (n : ℝ)^2 ≤ (C : ℝ)^2 * g^2 * (m : ℝ) := by nlinarith only [hsq,hh,sq_nonneg (n:ℝ)]
  unfold g m at goal
  exact_mod_cast goal

end OMA.R_Erdos89_erdos_89_R3_H2_R2
