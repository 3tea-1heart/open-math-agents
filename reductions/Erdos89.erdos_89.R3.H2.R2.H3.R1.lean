import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2
import Mathlib

/-!
盒子收缩。平衡分式理想后，对保留至少一半点的子集使用同一个共轭封闭数域。
分别控制次数和差集，再在较小尺度上重建盒子。
依据 Liam Price 的 NormalizeBox、InnerDegree、BoxDifference 和 BoxImprovement 改编。
https://github.com/Leeham06972452/erdos-89
-/

open Filter Finset Real NumberField EuclideanGeometry
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1

/-- 归一化并把新盒子拉回原来的点集。 -/
def H1 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_ : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      log |(discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  ∀ᶠ t : ℝ in atTop, ∀ P : Finset ℂ, 2 ≤ P.card → t ≤ 1/100000000000000 * log (L P.card) →
    box P (exp t) (t^3) → (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1/2 →
    ∃ (A : Finset ℂ) (K : Subfield ℂ) (_ : NumberField K), A.card = P.card ∧
      (∀ V ⊆ A, A.card ≤ 2*V.card → ready V K t) ∧
      ∀ Q ⊆ A, box Q (exp (t/2)) ((t/2)^3) →
        ∃ U ⊆ P, U.card = Q.card ∧ box U (exp (t/2)) ((t/2)^3)

/-- 归一化后，原数域的次数已满足下一尺度的要求。 -/
def H2 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  (∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))∧
  ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℂ) (K : Subfield ℂ) [NumberField K],
    ready P K t → (Module.finrank ℚ K:ℝ) ≤ (t/2)^3

/-- 删除指数小的一部分点以控制差集。 -/
def H3 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  (∀ᶠ t:ℝ in atTop,∀ (P:Finset ℂ)(K:Subfield ℂ)[NumberField K],ready P K t→
    ∀ E⊆P ×ˢ P,exp (-(1000000*t))*P.card^2≤(E.card:ℝ)→
    (∀ T:Finset (ℂ × ℂ)→ℝ→Prop,(∀ U V,T (U ×ˢ V) 1)→ T ∅ 0→
      (∀ A B x y,T A x→ T B y→ Disjoint A B→ T (A∪B) (x+y))→
      (∀ A x y,T A x→ x≤y→ T A y)→ T E (exp (exp (200*t))))→
    let W:=E∩P.offDiag
    L P.card*P.card^3*exp (-(60000000*t))<
      (((W ×ˢ W).filter fun z=>dist z.1.1 z.1.2=dist z.2.1 z.2.2).card:ℝ))→
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in atTop, ∀ (P : Finset ℂ) (K : Subfield ℂ) [NumberField K],
    ready P K t → ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*t)*P.card ∧
      ((V-V).card:ℝ) ≤ P.card * exp (exp (0.00000000001*t))

/-- 用小差集和次数界将绝大部分点放入更小的盒子。 -/
def H4 : Prop :=
  let L (n : ℕ) := log (2*(n:ℝ))
  let ready (P : Finset ℂ) (K : Subfield ℂ) [NumberField K] (t : ℝ) :=
    let d : ℝ := Module.finrank ℚ K
    let H := exp (3*t)
    (∀ z ∈ K, conj z ∈ K) ∧ (∃ z ∈ K, conj z ≠ z) ∧ d ≤ t^3 ∧
    2 ≤ P.card ∧ exp (1000000000000*t) ≤ L P.card ∧
    (distinctDistances P:ℝ)*√(L P.card)/P.card ≤ 1 ∧
    log |(discr K:ℝ)| ≤ H ∧
    (∀ x ∈ P, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp H ∧ IsIntegral ℤ ((m:ℂ)*x)) ∧
    ∀ x ∈ P, ∃ z : K, (z:ℂ) = x ∧ ∀ σ : K →+* ℂ, ‖σ z‖ ≤ exp (H+L P.card/d)
  let box := fun (P : Finset ℂ) (T d : ℝ) =>
    ∃ (K : Subfield ℂ) (_ : NumberField K), (∀ z ∈ K, conj z ∈ K) ∧
      (Module.finrank ℚ K : ℝ) ≤ d ∧ ∃ (u v : ℂ) (_hu : u ≠ 0) (h : ∀ z ∈ P, u*z+v ∈ K)
      (I : FractionalIdeal (𝓞 K)⁰ K) (R : (K →+* ℂ) → ℝ),
      I ≠ 0 ∧ (∀ σ, 0 < R σ) ∧ (∀ σ τ, (∀ z, τ z = conj (σ z)) → R σ = R τ) ∧
      log |(discr K : ℝ)| ≤ T ∧
      (∏ σ, R σ) ≤ (P.card : ℝ) * exp T * (FractionalIdeal.absNorm I : ℝ) ∧
      (∀ z (hz : z ∈ P) (σ : K →+* ℂ), ‖σ ⟨u*z+v, h z hz⟩‖ ≤ R σ) ∧
      (∀ z (hz : z ∈ P), ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ exp T ∧
        (m : K) * (⟨u*z+v, h z hz⟩ : K) ∈ I)
  (∃ C : ℝ, 1 ≤ C ∧ ∀ P : Finset ℂ, ∀ E ⊆ P ×ˢ P,
    ∀ (G : Finset (ℂ × ℂ)) (t N : ℝ), 2 ≤ t → t ≤ N → P.card ≤ N*t → E.card ≤ N^2 →
    (∀ g ∈ G, ‖g.1‖ = 1) →
    (∀ g ∈ G, t ≤ ((E.filter fun p => g.1*p.1+g.2 = p.2).card : ℝ)) →
    (G.card:ℝ)*t^2 ≤ C*N*E.card) →
  ∀ᶠ t : ℝ in atTop, ∀ (V : Finset ℂ) (K : Subfield ℂ) [NumberField K] (n : ℕ),
    ready V K t → (Module.finrank ℚ K:ℝ) ≤ (t/2)^3 → n ≤ 2*V.card →
    ((V-V).card:ℝ) ≤ n * exp (exp (0.00000000001*t)) →
    ∃ Q ⊆ V, (1-exp (-(0.000003*t)))*V.card ≤ (Q.card:ℝ) ∧ box Q (exp (t/2)) ((t/2)^3)

theorem losses {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, exp (-d*t) ≤ 1/2 ∧
      exp (-d*t) + exp (-(0.000003*t)) ≤ 1/t^4 := by
  have aux (a : ℝ) (ha : 0 < a) : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (a*t) := by
    filter_upwards [(tendsto_exp_mul_div_rpow_atTop (↑(4:ℕ)) a ha).eventually
      (eventually_ge_atTop 2), eventually_gt_atTop 0] with t h ht
    change 2 ≤ exp (a*t) / t ^ (↑(4:ℕ):ℝ) at h
    rw [Real.rpow_natCast] at h
    exact (le_div_iff₀ (by positivity)).mp h
  filter_upwards [aux d hd, aux 0.000003 (by norm_num), eventually_ge_atTop 1]
    with t h₁ h₂ ht
  have hp : 0 < t := by linarith
  have hh : 1 ≤ t^4 := one_le_pow₀ ht
  rw [neg_mul,exp_neg,exp_neg]
  have he : (exp (d*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₁
  have he' : (exp (0.000003*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₂
  refine ⟨he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  exact (add_le_add he he').trans_eq (by field_simp; ring)

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos89_erdos_89_R3_H2_R2.H3 := by
  intro hbal hd hset hrepack hs
  obtain ⟨d,hpos,hh⟩ := hset hs (hd hs).1
  filter_upwards [hbal,(hd hs).2,hh,hrepack hs,losses hpos] with t hb hg hx hr hl
  rintro P ⟨hp,ht,hbox⟩ hratio
  obtain ⟨A,K,nf,he,ha,hback⟩ :=
    hb P hp ht hbox hratio
  have h := ha A Subset.rfl (by omega)
  obtain ⟨V,hv,hv',hΔ⟩ := hx A K h
  have hn : A.card ≤ 2*V.card := by
    have hle := hv'.trans (mul_le_mul_of_nonneg_right hl.1 (Nat.cast_nonneg _))
    have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hv)
    rw [Nat.cast_add] at hc
    exact_mod_cast (show (A.card:ℝ) ≤ 2*V.card by linarith)
  obtain ⟨Q,hq,hsize,hb'⟩ := hr V K A.card (ha V hv hn) (hg A K h) hn hΔ
  obtain ⟨U,hu,hu',hb''⟩ := hback Q (hq.trans hv) hb'
  refine ⟨U,hu,?_,hb''⟩
  rw [hu',← he]
  rw [card_sdiff_of_subset hv,Nat.cast_sub (card_le_card hv)] at hv'
  have hsmall := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv))
    (exp_pos (-(0.000003*t))).le
  have hcost := mul_le_mul_of_nonneg_right hl.2 (Nat.cast_nonneg (α:=ℝ) A.card)
  linarith only [hv',hsize,hsmall,hcost]

end OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1
