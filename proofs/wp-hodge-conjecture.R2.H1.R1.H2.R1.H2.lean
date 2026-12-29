import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1

/-!
# Hausdorff dimension from a pointwise bound on polynomial independence

Step wp-hodge-conjecture.R2.H1.R1.H2.R1.H2. Credit: @William7743.
Original statement by @Hennyrick.

For every deletion of a coordinate the independence bound is inherited.
When there are too many coordinates, each point belongs to the zero set
of some nonzero polynomial from a fixed countable collection. On each
zero set, use the implicit function theorem at regular points and descend
in degree on the exceptional set. This gives a bound even on arbitrary
subsets of the affine space, with no measurability assumption.

The implicit sections and the projector computations are adapted from
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
with the projector computations building on @AnilAlapati and @matthewalbert-tech.
-/

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1
open Set Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff BigOperators ENNReal
noncomputable section
namespace ProfileDimension
variable {n k : ℕ}

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

abbrev Base (k : ℕ) := Fin k → ℂ
abbrev Pol (k : ℕ) := MvPolynomial (Fin k) ℂ

theorem cont_eval (p : Pol k) :
    ContDiff ℂ ω (fun y : Base k => MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

theorem simple_inverse {a : ℂ} (h : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro x
    change x * a⁻¹ * a = x
    rw [mul_assoc,inv_mul_cancel₀ h,mul_one]
  · apply ContinuousLinearMap.ext
    intro x
    change x * a * a⁻¹ = x
    rw [mul_assoc,mul_inv_cancel₀ h,mul_one]


namespace Partials
open MvPolynomial
variable {α I : Type}
lemma some_deriv (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) :
    ∃ i : α, pderiv i p ≠ 0 := by
  classical
  by_contra! hz
  apply h
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm hm)
  have hu := congrArg (coeff (m - Finsupp.single i 1)) (hz i)
  rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi),
    coeff_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_right (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

lemma lower (p : MvPolynomial α ℂ) (h : p ≠ C (coeff 0 p)) (i : α) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have pos : 0 < p.totalDegree :=
    Nat.pos_of_ne_zero (mt totalDegree_eq_zero_iff_eq_C.mp h)
  rw [totalDegree,Finset.sup_lt_iff pos]
  intro m hm
  rw [mem_support_iff,coeff_pderiv] at hm
  have le := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at le
  exact le

lemma strict_poly [Fintype I] [DecidableEq I] (p : MvPolynomial I ℂ) (z : I → ℂ) :
    ∃ D : (I → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt (fun y => eval y p) D z ∧
      ∀ i, D (Pi.single i 1) = eval z (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,pderiv_C,map_zero]
    exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨P,dp,ep⟩ := hp
    obtain ⟨Q,dq,eq⟩ := hq
    simp only [map_add]
    exact ⟨_,dp.add dq,fun i => by rw [_root_.add_apply,ep,eq]⟩
  | mul_X p j hp =>
    obtain ⟨P,dp,ep⟩ := hp
    let Q : (I → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have dq : HasStrictFDerivAt (fun y : I → ℂ => y j) Q z := Q.hasStrictFDerivAt
    simp only [pderiv_mul,pderiv_X,map_mul,map_add,eval_X]
    refine ⟨_,dp.mul dq,?_⟩
    intro i
    simp only [_root_.add_apply,_root_.smul_apply,ep,smul_eq_mul]
    change eval z p * (Pi.single (M := fun _ : I => ℂ) i 1 j) + _ = _
    by_cases h : j = i <;> simp [h] <;> ring

end Partials

def drop (i : Fin (n+1)) : Base (n+1) →L[ℂ] Base n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i.succAbove j)

def paste (i : Fin (n+1)) : (Base n × ℂ) →L[ℂ] Base (n+1) :=
  ContinuousLinearMap.pi <| Fin.insertNth (α := fun _ => (Base n × ℂ) →L[ℂ] ℂ) i
    (ContinuousLinearMap.snd ℂ (Base n) ℂ)
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Base n) ℂ))

theorem paste_same (i : Fin (n+1)) (v : Base n × ℂ) : paste i v i = v.2 := by
  simp [paste]

theorem paste_other (i : Fin (n+1)) (v : Base n × ℂ) (j : Fin n) :
    paste i v (i.succAbove j) = v.1 j := by
  simp [paste]

theorem paste_drop (i : Fin (n+1)) (z : Base (n+1)) : paste i (drop i z, z i) = z := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => exact paste_same _ _
  | p j => exact paste_other _ _ _

theorem paste_unit (i : Fin (n+1)) (t : ℂ) :
    paste i (0,t) = t • Pi.single i (1 : ℂ) := by
  funext j
  cases j using Fin.succAboveCases i with
  | x => simp [paste_same]
  | p j => simp [paste_other,i.succAbove_ne j]

theorem implicit_section (p : Pol (n+1)) (i : Fin (n+1)) (z : Base (n+1))
    (hz : eval z p = 0) (reg : eval z (pderiv i p) ≠ 0) :
    ∃ b : Base n → Base (n+1), ContDiffAt ℂ ω b (drop i z) ∧
      (∀ᶠ v in 𝓝 z, eval v p = 0 → b (drop i v) = v) := by
  let F := (fun x => eval x p) ∘ paste i
  let u := (drop i z,z i)
  have ep : paste i u = z := paste_drop _ _
  have cur : F u = 0 := by simp only [F,Function.comp_apply,ep,hz]
  have dn : (ω : ℕ∞ω) ≠ 0 := by simp
  have cd : ContDiffAt ℂ ω F u := ((cont_eval p).comp (paste i).contDiff).contDiffAt
  obtain ⟨D,dD,hD⟩ := Partials.strict_poly p z
  have der : fderiv ℂ F u = D ∘L paste i := by
    have d₁ : HasFDerivAt (fun x => eval x p) D (paste i u) := by
      rw [ep]; exact dD.hasFDerivAt
    exact (d₁.comp u (paste i).hasFDerivAt).fderiv
  have inv : (fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ).IsInvertible := by
    have eq : fderiv ℂ F u ∘L ContinuousLinearMap.inr ℂ (Base n) ℂ =
        ContinuousLinearMap.toSpanSingleton ℂ (eval z (pderiv i p)) := by
      apply ContinuousLinearMap.ext
      intro t
      rw [der]
      change D (paste i (0,t)) = t • _
      rw [paste_unit,map_smul,hD]
    rw [eq]
    exact simple_inverse reg
  let b := cd.implicitFunction dn inv
  refine ⟨fun x => paste i (x,b x),
    (paste i).contDiff.contDiffAt.comp _ (contDiffAt_id.prodMk
      (cd.contDiffAt_implicitFunction dn inv)),?_⟩
  have c : Continuous (fun x => (drop i x,x i)) :=
    (drop i).continuous.prodMk (continuous_apply i)
  filter_upwards [(c.tendsto z).eventually
    (cd.eventually_apply_eq_iff_implicitFunction dn inv)] with v hv
  intro h
  have h₁ : b (drop i v) = v i :=
    hv.mp (by rw [cur]; simpa only [F,Function.comp_apply,paste_drop] using h)
  rw [h₁,paste_drop]


theorem local_bound {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    {q : ℝ≥0∞} {S : Set E}
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, dimH (S ∩ U) ≤ q) : dimH S ≤ q := by
  choose U hu ht using h
  obtain ⟨a,c,hcov⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' U hu
  let := c.to_subtype
  suffices S ⊆ ⋃ i : a, S ∩ U i.val i.val.property by
    apply (dimH_mono this).trans
    rw [dimH_iUnion]
    exact iSup_le fun i => ht _ _
  intro x hx
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hcov hx)
  exact mem_iUnion.mpr ⟨⟨z,hz⟩, hx,h⟩

theorem zeros {S : Set (Base (n+1))} {q : ℝ≥0∞}
    (hd : ∀ i, dimH (drop i '' S) ≤ q)
    (p : Pol (n+1)) (hp : p ≠ 0) (hz : ∀ z ∈ S, eval z p = 0) : dimH S ≤ q := by
  by_cases hc : p = C (coeff 0 p)
  · have hempty : S ⊆ ∅ := by
      intro z h
      have e := hz z h
      rw [hc,eval_C] at e
      exact (hp (hc.trans (by rw [e,map_zero]))).elim
    exact (dimH_mono hempty).trans (by rw [dimH_empty]; exact zero_le)
  obtain ⟨i,hi⟩ := Partials.some_deriv p hc
  let A := {z ∈ S | eval z (pderiv i p) = 0}
  have smallA : dimH A ≤ q := zeros
    (fun j => (dimH_mono (image_mono (show A ⊆ S from fun _ hx => hx.1))).trans (hd j))
    (pderiv i p) hi (fun _ hx => hx.2)
  suffices dimH (S \ A) ≤ q by
    apply (dimH_mono (show S ⊆ A ∪ (S \ A) from by grind)).trans
    rw [dimH_union]
    exact max_le smallA this
  apply local_bound
  intro x hx
  have reg : eval x (pderiv i p) ≠ 0 := fun he => hx.2 ⟨hx.1,he⟩
  obtain ⟨b,cb,eq⟩ := implicit_section p i x (hz x hx.1) reg
  obtain ⟨K,T,ht,lip⟩ := (cb.of_le (show (1 : ℕ∞ω) ≤ ω by simp)).exists_lipschitzOnWith
  have near : ∀ᶠ z in 𝓝 x, (eval z p = 0 → b (drop i z) = z) ∧ drop i z ∈ T :=
    eq.and ((drop i).continuous.tendsto x ht)
  refine ⟨_,near,?_⟩
  have sub : (S \ A) ∩ {z | (eval z p = 0 → b (drop i z) = z) ∧ drop i z ∈ T}
      ⊆ b '' (drop i '' S ∩ T) := by
    intro z hz'
    exact ⟨drop i z, ⟨⟨z,hz'.1.1,rfl⟩,hz'.2.2⟩,hz'.2.1 (hz z hz'.1.1)⟩
  exact (dimH_mono sub).trans ((lip.mono inter_subset_right).dimH_image_le.trans
    ((dimH_mono inter_subset_left).trans (hd i)))
termination_by p.totalDegree
decreasing_by exact Partials.lower _ hc _

variable (F : Subfield ℂ)

def Bounded (k : ℕ) (z : Base n) : Prop :=
  ∀ e : Fin (k+1) → Fin n, ¬ AlgebraicIndependent F (z ∘ e)

theorem Bounded.forget {z : Base (n+1)} (h : Bounded F k z) (i : Fin (n+1)) :
    Bounded F k (drop i z) :=
  fun e => h (i.succAbove ∘ e)

theorem relation {z : Base n} (h : Bounded F k z) (le : k+1 ≤ n) :
    ∃ p : MvPolynomial (Fin n) F, p ≠ 0 ∧ aeval z p = 0 := by
  let e := Fin.castLE le
  have hn := h e
  rw [algebraicIndependent_iff] at hn
  push Not at hn
  obtain ⟨p,hp,ne⟩ := hn
  refine ⟨rename e p,?_,?_⟩
  · intro eq
    exact ne (rename_injective e (Fin.castLE_injective le) (eq.trans (map_zero _).symm))
  · rw [aeval_rename]
    exact hp

theorem low (S : Set (Base n)) (le : n ≤ k) : dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  apply (dimH_mono (subset_univ S)).trans
  rw [Real.dimH_univ_eq_finrank]
  apply Nat.cast_le.mpr
  simp only [Base, Module.finrank_pi_fintype,Complex.finrank_real_complex,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem affine [Countable F] {S : Set (Base n)}
    (h : ∀ z ∈ S, Bounded F k z) : dimH S ≤ ((2*k : ℕ) : ℝ≥0∞) := by
  induction n with
  | zero => exact low S (Nat.zero_le _)
  | succ n ih =>
    obtain le | lt := le_or_gt (n+1) k
    · exact low S le
    let P := {p : MvPolynomial (Fin (n+1)) F // p ≠ 0}
    let _ : Countable (MvPolynomial (Fin (n+1)) F) := polynomial_countable _ _
    let A : P → Set (Base (n+1)) := fun p => {z ∈ S | aeval z p.val = 0}
    have cov : S ⊆ ⋃ p : P, A p := by
      intro z hz
      obtain ⟨p,hp,eq⟩ := relation F (h z hz) lt
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,hz,eq⟩
    apply (dimH_mono cov).trans
    rw [dimH_iUnion]
    refine iSup_le (fun p => ?_)
    apply zeros (S := A p) _ (MvPolynomial.map (algebraMap F ℂ) p.val)
    · intro eq
      exact p.property (MvPolynomial.map_injective (algebraMap F ℂ)
        (algebraMap F ℂ).injective (eq.trans (map_zero _).symm))
    · intro z hz
      rw [eval_field]
      exact hz.2
    · intro i
      apply ih
      rintro _ ⟨z,hz,rfl⟩
      exact Bounded.forget F (h z hz.1) i

theorem smooth_projector {z : Base (n+1)} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (@projPt n) z := by
  have ap (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Base (n+1) => v i) z :=
    (contDiff_apply ℝ ℂ i).contDiffAt
  have cnj (i : Fin (n+1)) : ContDiffAt ℝ 1 (fun v : Base (n+1) => star (v i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (ap i)
  have ds : ContDiffAt ℝ 1 (fun v : Base (n+1) => ∑ j, v j * star (v j)) z :=
    ContDiffAt.sum (fun i _ => (ap i).mul (cnj i))
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((ap ij.1).mul (cnj ij.2)).mul (ds.inv (normSum_ne_zero' hz))

end ProfileDimension
open ProfileDimension

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro n k F count
  let A := {z : Base (n+1) | z ≠ 0 ∧ Bounded F k z}
  have small : dimH (projPt '' A) ≤ ((2*k : ℕ) : ℝ≥0∞) := by
    apply le_trans _ (affine F (S := A) (k := k) (fun _ hz => hz.2))
    apply dimH_image_le_of_locally_lipschitzOn
    intro z hz
    obtain ⟨C,t,ht,lip⟩ := (smooth_projector hz.1).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,lip⟩
  refine le_trans (dimH_mono ?_) small
  rintro x ⟨z,hz,rfl,h⟩
  obtain ⟨b,hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let v := fun i => z i / z b
  have he : v = (z b)⁻¹ • z := by
    funext i
    simp [v,div_eq_mul_inv,mul_comm]
  refine ⟨v,⟨?_,?_⟩,by rw [he,projPt_smul z (inv_ne_zero hb)]⟩
  · rw [he]
    exact smul_ne_zero (inv_ne_zero hb) hz
  · intro e
    have dep := h b hb (fun i => X (e i))
    have eq : (aeval v : MvPolynomial (Fin (n+1)) F →ₐ[F] ℂ) ∘
        (fun i => X (e i)) = v ∘ e := by
      funext i
      simp
    rw [← eq]
    exact dep
