import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1

/-!
# Limits of detecting sets with a critical exceptional set

-- Credit: @William7743
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/172648

This conditional reduction addresses the known support step of @gdyan2022
in the chain model by @Hennyrick, over R2 by @matthewalbert-tech.
The original (k+1)-dimensional support is an assumption. H1 retains it.
The existence of the sequence in H1 is the outstanding geometric input.
For classical background see C. Voisin, The Hodge conjecture, Lemma 6,
and Hodge structures and the topology of algebraic varieties, Thm. 2.19.

For each separating functional choose a countable field and a sequence
of arbitrary sets each carrying a cycle detected by the functional.
We impose no relation among the cycles. Only their upper limit matters,
and there we ignore a set of zero (2k-1)-dimensional Hausdorff measure.
In particular no individual set needs to satisfy the field bound.
H2 is a uniform neighborhood theorem for arbitrary projective pairs
and H3 a two-open subdivision statement. Neither uses Hodge theory.

The proof takes a compact upper limit, removes the exceptional points
and all crossings using open neighborhoods chosen in a specific order,
then undoes finitely many cuts in reverse order. Each common boundary
is filled inside the preceding neighborhoods. The pieces form a
countable closed family and the exceptional set need not be closed.
The separation proof allows the field to depend on the functional.

The arithmetic and continuum arguments adapt my earlier #327076.
The avoidance and separation lemmas are adapted from my #326797.
The projective compactness proof uses calculations of @AnilAlapati,
@matthewalbert-tech and @tharunekam as indicated below.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open Set
open scoped MeasureTheory ENNReal BigOperators
namespace OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R3

/-- Detection at every scale, with arithmetic control only on the upper
limit. The witness a is allowed to depend on i, L and the input. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → k + 2 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  ¬ (∃ S : Finset (HSpace n), (S : Set (HSpace n)) ⊆ X ∧ ChainIn (S : Set (HSpace n)) c) →
  ¬ (∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c) →
  ¬ (∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d)
      (u₀ : HChartSpace d),
      HolLiftInto X U g ∧ u₀ ∈ U ∧ StarConvex ℝ u₀ U ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ChainIn (X ∩ V) c) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ L : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → L (boundary (2*k) b) = 0) → L c ≠ 0 →
    ∃ F : Subfield ℂ, Countable F ∧ ∃ P : ℕ → Set (HSpace n),
      (∀ i, P i ⊆ X ∧ ∃ a, ChainIn (P i) a ∧ IsCycle a ∧ L a ≠ 0) ∧
      μH[((2*k-1 : ℕ) : ℝ)] ((⋂ i : ℕ, closure (⋃ j ≥ i, P j)) \
        {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}) = 0

/-- The tube around T and D can be chosen before the cycle. The
exceptional part of D outside the indicated field bound may be dense. -/
def H2 : Prop :=
  ∀ (n j p : ℕ), 2*p < j+1 → ∀ (F : Subfield ℂ), Countable F →
  ∀ X T D U : Set (HSpace n), ProjAlg n X → ProjAlg n T → IsOpen U → T ∪ D ⊆ X ∩ U →
    μH[((j+1 : ℕ) : ℝ)] (D \ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
        ∀ b, z b ≠ 0 → ∀ v : Fin (p+1) → MvPolynomial (Fin (n+1)) F,
          ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}) = 0 →
    ∃ W, IsOpen W ∧ T ∪ D ⊆ W ∧ W ⊆ U ∧
      ∀ a : Chain (j+1) (HSpace n), ChainIn (X ∩ W) a → IsCycle a →
        ∃ u, ChainIn T u ∧ IsCycle u ∧ ∃ b, ChainIn (X ∩ U) b ∧ boundary (j+1) b = a-u

/-- Two-open decomposition before the correction on the overlap.
Here even Z may be arbitrary. -/
def H3 : Prop :=
  ∀ n m : ℕ, ∀ Z A B : Set (HSpace n), IsOpen A → IsOpen B → Z ⊆ A ∪ B →
  ∀ c : Chain (m+2) (HSpace n), ChainIn Z c → IsCycle c →
    ∃ a b : Chain (m+2) (HSpace n), ChainIn (Z ∩ A) a ∧ ChainIn (Z ∩ B) b ∧
      ChainIn (Z ∩ (A ∩ B)) (boundary (m+1) a) ∧ IsCycle (boundary (m+1) a) ∧
      IsCycle (a+b) ∧ ∃ t, ChainIn Z t ∧ boundary (m+2) t = c - (a+b)

section Arithmetic
open MvPolynomial Cardinal
variable {I J F : Type} [Field F] [Algebra F ℂ] {n k : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R2.H3.R1.lean
lemma exists_smul_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (hp : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1), w t ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  have hrel : ∀ i : Fin (n + 1), z i = (z t / w t) * w i := by
    intro i
    have hLw : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * w l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hLz : ∑ l : Fin (n + 1),
        ((if l = i then w t else 0) - (if l = t then w i else 0)) * z l = 0 :=
      OMA.R_wp_hodge_conjecture_R2.dot_eq_zero_of_projPt_eq hz hp.symm _ hLw
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hLz
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination hLz
  have hsmul : z = (z t / w t) • w := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, hrel i]
  refine ⟨z t / w t, ?_, hsmul⟩
  intro h0
  apply hz
  rw [hsmul, h0, zero_smul]

section
variable {R : Type} [CommRing R] [Algebra F R]

/-- A polynomial that survives generically but vanishes after
specialization adds one independent function to any independent family
on the special locus. -/
lemma extra (φ ψ : R →ₐ[F] ℂ)
    (le : ∀ p, φ p = 0 → ψ p = 0) (p : R) (hn : φ p ≠ 0) (hz : ψ p = 0)
    (u : J → R) (hi : AlgebraicIndependent F (ψ ∘ u)) :
    AlgebraicIndependent F (φ ∘ (fun o : Option J => o.elim p u)) := by
  let S := Algebra.adjoin F (Set.range (φ ∘ u))
  have inc : S ≤ φ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,rfl⟩
  have eq (f : R →ₐ[F] ℂ) (q : MvPolynomial J F) :
      f (aeval u q) = aeval (f ∘ u) q := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  have orig : AlgebraicIndependent F (φ ∘ u) := by
    rw [algebraicIndependent_iff]
    intro q h
    rw [← eq] at h
    exact hi.eq_zero_of_aeval_eq_zero q ((eq ψ q).symm.trans (le _ h))
  have tr : Transcendental S (φ p) := by
    intro ha
    obtain ⟨t,ht,r,nr,e⟩ := ha.exists_nonzero_eq_adjoin_mul
      (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
    have trange : t ∈ φ.range := by
      refine Algebra.adjoin_induction (p := fun v _ => v ∈ φ.range) ?_
        (fun a => inc a.property) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun _ _ _ _ ha hb => mul_mem ha hb) ht
      rintro x hx
      rw [mem_singleton_iff.mp hx]
      exact ⟨p,rfl⟩
    obtain ⟨a,ea⟩ := trange
    change φ a = t at ea
    change φ p * t = r.val at e
    have rq := (Algebra.adjoin_range_eq_range_aeval F (φ ∘ u)).le r.property
    obtain ⟨q,eqr⟩ := rq
    change aeval (φ ∘ u) q = r.val at eqr
    have zero : φ (aeval u q - p*a) = 0 := by
      rw [map_sub,map_mul,ea,eq,eqr,e]
      exact sub_self _
    have red := le _ zero
    rw [map_sub,map_mul,hz,zero_mul,sub_zero,eq] at red
    have hq := hi.eq_zero_of_aeval_eq_zero q red
    apply nr
    apply Subtype.ext
    rw [← eqr,hq,map_zero]
    rfl
  have h := (orig.option_iff_transcendental _).mpr tr
  convert h using 1
  funext o
  cases o <;> rfl

end

theorem degree_drop {z w : I → ℂ} (h : (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v)))
    (le : ∀ p : MvPolynomial I F, aeval z p = 0 → aeval w p = 0)
    (p : MvPolynomial I F) (hp : aeval z p ≠ 0) (hw : aeval w p = 0) :
    (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval w) ∘ v)) := by
  intro v hv
  let e := (Fintype.equivFinOfCardEq (α := Option (Fin (k+1))) (n := k+1+1) (by simp)).symm
  have hi := extra (aeval z) (aeval w) le p hp hw v hv
  exact h ((fun o : Option (Fin (k+1)) => o.elim p v) ∘ e) (hi.comp e e.injective)

lemma homogeneous_chart (p : MvPolynomial I F) (b : J) (e : I → J) :
    ∃ N : ℕ, ∃ q : MvPolynomial J F, q.IsHomogeneous N ∧
      ∀ z : J → ℂ, z b ≠ 0 → aeval z q = z b ^ N * aeval ((fun i => z i / z b) ∘ e) p := by
  have hx (n : ℕ) : (X b ^ n : MvPolynomial J F).IsHomogeneous n := by
    simpa only [one_mul] using (isHomogeneous_X F b).pow n
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hm,ep⟩ := hp
    obtain ⟨n,Q,hn,eq⟩ := hq
    refine ⟨m+n,_,(hm.mul (hx n)).add ((hx m).mul hn),?_⟩
    intro z hz
    simp only [map_add,map_mul,map_pow,aeval_X,ep z hz,eq z hz,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hm,ep⟩ := hp
    refine ⟨m+1,_,hm.mul (isHomogeneous_X F (e i)),?_⟩
    intro z hz
    simp only [map_mul,aeval_X,ep z hz,pow_succ,Function.comp_apply]
    field_simp

lemma eval_field (z : I → ℂ) (p : MvPolynomial I F) :
    eval z (MvPolynomial.map (algebraMap F ℂ) p) = aeval z p := by
  rw [← aeval_eq_eval,aeval_map_algebraMap]

lemma homogeneous_scaled {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (z : I → ℂ) : aeval (c • z) p = c ^ d * aeval z p := by
  rw [← eval_field,← eval_field,eval_smul (hp.map _)]

lemma in_chart_iff {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d)
    {z : I → ℂ} {b : I} (hz : z b ≠ 0) :
    aeval ((fun i => z i / z b)) p = 0 ↔ aeval z p = 0 := by
  have e : (fun i => z i / z b) = (z b)⁻¹ • z := by ext1 i; simp [div_eq_mul_inv,mul_comm]
  rw [e,homogeneous_scaled hp,mul_eq_zero,or_iff_right (pow_ne_zero d (inv_ne_zero hz))]

lemma specialize {z w : I → ℂ} (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0})
    {b : I} (hw : w b ≠ 0) :
    z b ≠ 0 ∧ ∀ p : MvPolynomial I F,
      aeval ((fun i => z i / z b)) p = 0 → aeval ((fun i => w i / w b)) p = 0 := by
  have hz : z b ≠ 0 := by
    intro e
    have m : X b ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨1,isHomogeneous_X F b⟩,(aeval_X _ b).trans e⟩
    exact hw ((aeval_X w b).symm.trans (le m).2)
  refine ⟨hz,?_⟩
  intro p hp
  obtain ⟨N,q,hq,eq⟩ := homogeneous_chart p b id
  have e : q ∈ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} := ⟨⟨N,hq⟩,by rw [eq z hz,Function.comp_id,hp,mul_zero]⟩
  have h := (le e).2
  rw [eq w hw,Function.comp_id] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero N hw)

theorem strict_drop {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin ((k+1)+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (lt : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊂ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp lt.2
  obtain ⟨⟨d,hd⟩,van⟩ := hp
  intro b hb
  obtain ⟨zb,le⟩ := specialize lt.1 hb
  exact degree_drop (hz b zb) le p
    (fun h => np ⟨⟨d,hd⟩,(in_chart_iff hd zb).mp h⟩) ((in_chart_iff hd hb).mpr van)

lemma polynomial_countable (I F : Type) [Countable I] [Field F] [Countable F] :
    Countable (MvPolynomial I F) :=
  Function.Surjective.countable
    (show Function.Surjective (AddMonoidAlgebra.ofCoeff : ((I →₀ ℕ) →₀ F) → MvPolynomial I F)
     from fun p => ⟨p.coeff,rfl⟩)

lemma ideals_countable (R : Type) [CommRing R] [Countable R] [IsNoetherianRing R] :
    Countable (Ideal R) := by
  have surj : Function.Surjective (fun s : Finset R => Ideal.span (s : Set R)) := by
    intro A
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian A
    exact ⟨s,hs⟩
  exact surj.countable

lemma kinds_countable (I F : Type) [Finite I] [Field F] [Countable F] [Algebra F ℂ] :
    (Set.range (fun z : I → ℂ => {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0})).Countable := by
  let _ : Countable (MvPolynomial I F) := polynomial_countable _ _
  let _ : Countable (Ideal (MvPolynomial I F)) := ideals_countable _
  let parts (P : Ideal (MvPolynomial I F)) := {p : MvPolynomial I F |
    (∃ d, p.IsHomogeneous d) ∧ p ∈ P}
  apply (Set.countable_range parts).mono
  rintro _ ⟨z,rfl⟩
  exact ⟨RingHom.ker (aeval z : MvPolynomial I F →ₐ[F] ℂ),rfl⟩

theorem level_of_le {z w : I → ℂ} (hz : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))))
    (le : {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval z p = 0} ⊆ {p : MvPolynomial I F | (∃ d, p.IsHomogeneous d) ∧ aeval w p = 0}) : (∀ b, w b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval (fun i => w i / w b)) ∘ v))) := by
  intro b hb u hi
  obtain ⟨zb,rel⟩ := specialize le hb
  apply hz b zb u
  rw [algebraicIndependent_iff]
  intro q h
  apply hi.eq_zero_of_aeval_eq_zero
  have ee (v : I → ℂ) : aeval (aeval v ∘ u) q = aeval v (aeval u q) := by
    rw [← AlgHom.comp_apply,comp_aeval]
    rfl
  rw [ee] at h ⊢
  exact rel _ h

theorem shared (F : Type) [Field F] [Countable F] [Algebra F ℂ] (I : Type)
    [Fintype I] : ∃ a : I → ℂ, AlgebraicIndependent F a := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F ℂ
  have inf : Infinite ↥s := by
    by_contra! h
    let _ : Finite ↥s := h
    let _ := polynomial_countable ↥s F
    let S := Algebra.adjoin F (Set.range (Subtype.val : ↥s → ℂ))
    have count : Countable ↥S := by
      unfold S
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact (aeval (R := F) (Subtype.val : ↥s → ℂ)).rangeRestrict_surjective.countable
    let _ : Algebra.IsAlgebraic S ℂ := hs.isAlgebraic
    exact not_countable_complex ((Algebraic.countable S ℂ).mono
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x))
  let e := ((Fintype.equivFin I).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩).trans
    (Infinite.natEmbedding ↥s)
  exact ⟨_,hs.1.comp e e.injective⟩

lemma degree_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) :
    Algebra.trdeg F (aeval z : MvPolynomial I F →ₐ[F] ℂ).range ≤ (k : Cardinal) := by
  let f := (aeval z : MvPolynomial I F →ₐ[F] ℂ)
  have bound (D : Finset f.range) (hi : AlgebraicIndependent F (fun i : D => i.val)) :
      D.card ≤ k := by
    by_contra! lt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (k+1)) (β := ↥D)
      (by simpa only [Fintype.card_fin,Fintype.card_coe] using Nat.succ_le_of_lt lt)
    choose u hu using fun i => f.rangeRestrict_surjective (e i).val
    have indep : AlgebraicIndependent F (f.rangeRestrict ∘ u) := by
      rw [show f.rangeRestrict ∘ u = (fun i : D => i.val) ∘ e from funext hu]
      exact hi.comp e e.injective
    apply h u
    exact indep.map (f := f.range.val) (Subtype.val_injective.injOn)
  rw [Algebra.trdeg]
  exact ciSup_le' (fun s =>
    algebraicIndependent_bounded_of_finset_algebraicIndependent_bounded bound s.val s.property)

lemma more_rank {z : I → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial I F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) :
    let A := (aeval z : MvPolynomial I F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    Algebra.trdeg F B ≤ (k : Cardinal) + #J := by
  intro A B
  let _ : FaithfulSMul ↥A ↥B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun x y e => Subtype.ext (congrArg (Subtype.val : B → ℂ) e))
  rw [← trdeg_add_eq F A]
  refine add_le_add (degree_rank h) ?_
  simpa only [MvPolynomial.trdeg_of_isDomain, lift_id] using trdeg_le_of_surjective
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict
    (aeval extra : MvPolynomial J A →ₐ[A] ℂ).rangeRestrict_surjective

lemma contradiction {I J H : Type} [Fintype I] [Fintype J]
    {z : H → ℂ} (h : (∀ v : Fin (k+1) → MvPolynomial H F,
      ¬ AlgebraicIndependent F ((aeval z) ∘ v))) (extra : J → ℂ) (a : I → ℂ)
    (ha : AlgebraicIndependent F a)
    (size : Fintype.card J + k < Fintype.card I) :
    let A := (aeval z : MvPolynomial H F →ₐ[F] ℂ).range
    let B := (aeval extra : MvPolynomial J A →ₐ[A] ℂ).range
    (∀ i, a i ∈ B) → False := by
  intro A B all
  let v : I → B := fun i => ⟨a i,all i⟩
  have hi : AlgebraicIndependent F v :=
    AlgebraicIndependent.of_comp (B.val.restrictScalars F) ha
  have bound := hi.cardinalMk_le_trdeg.trans (more_rank h extra)
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype,add_comm] at bound
  exact size.not_ge (by exact_mod_cast bound)

theorem avoids {A : Fin (k+1) × Fin (n+1) → ℂ} (ha : AlgebraicIndependent F A)
    (z : Fin (n+1) → ℂ) (nz : z ≠ 0) (low : (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)))) :
    ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  by_contra! bad
  obtain ⟨b,hb⟩ := Function.ne_iff.mp nz
  have ne : z b ≠ 0 := hb
  let w : Fin (n+1) → ℂ := fun i => z i / z b
  have one : w b = 1 := div_self ne
  have van (i) : (∑ j, A (i,j) * w j) = 0 := by
    simp only [w,← mul_div_assoc,← Finset.sum_div,bad,zero_div]
  let J := Fin (k+1) × {j : Fin (n+1) // j ≠ b}
  let extra (r : J) := A (r.1,r.2.val)
  have size : Fintype.card J + k < Fintype.card (Fin (k+1) × Fin (n+1)) := by
    have c : Fintype.card {j : Fin (n+1) // j ≠ b} = n := by
      rw [Fintype.card_subtype_compl (fun j => j = b),Fintype.card_subtype_eq,Fintype.card_fin]
      omega
    simp only [J,Fintype.card_prod,Fintype.card_fin,c,Nat.mul_add,Nat.mul_one]
    omega
  apply contradiction (low b ne) extra A ha size
  let S := (aeval w : MvPolynomial (Fin (n+1)) F →ₐ[F] ℂ).range
  let B := (aeval extra : MvPolynomial J S →ₐ[S] ℂ).range
  have col (j : Fin (n+1)) : w j ∈ B := by
    exact B.algebraMap_mem (⟨w j,X j,aeval_X (R := F) w j⟩ : S)
  have other (i) (j) (hj : j ≠ b) : A (i,j) ∈ B :=
    ⟨X (i,⟨j,hj⟩),aeval_X (R := S) extra (i,⟨j,hj⟩)⟩
  rintro ⟨i,j⟩
  by_cases h : j = b
  · subst j
    have eq := (Finset.sum_erase_add Finset.univ (fun r => A (i,r) * w r)
      (Finset.mem_univ b)).trans (van i)
    rw [one,mul_one,add_comm] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    apply B.neg_mem
    apply B.sum_mem
    intro r hr
    exact B.mul_mem (other i r (Finset.mem_erase.mp hr).1) (col r)
  exact other i j h

theorem simultaneous (F : Type) [Field F] [Countable F] [Algebra F ℂ] (n k : ℕ) :
    ∃ A : Fin (k+1) × Fin (n+1) → ℂ,
    ∀ z : Fin (n+1) → ℂ, z ≠ 0 → (∀ b, z b ≠ 0 → (∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
      ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v))) →
      ∃ i, (∑ j, A (i,j) * z j) ≠ 0 := by
  obtain ⟨A,hA⟩ := shared F (Fin (k+1) × Fin (n+1))
  exact ⟨A,avoids hA⟩

end Arithmetic

section CompactCuts
open Topology Filter

variable {E : Type} [TopologicalSpace E] [T2Space E] {K A B : Set E}

/-- If no continuum meets both closed sets, the compact space splits
    into two compact pieces separating them. -/
lemma compact_split (hk : IsCompact K) (ha : IsClosed A) (hb : IsClosed B)
    (no : ∀ C : Set E, C ⊆ K → IsCompact C → IsPreconnected C →
      (C ∩ A).Nonempty → (C ∩ B).Nonempty → False) :
    ∃ P Q : Set E, IsCompact P ∧ IsCompact Q ∧ P ∪ Q = K ∧ Disjoint P Q ∧
      Disjoint P B ∧ Disjoint Q A := by
  classical
  let _ : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk
  let π : ↥K → ConnectedComponents ↥K := ConnectedComponents.mk
  let v : ↥K → E := Subtype.val
  have cp : Continuous π := ConnectedComponents.continuous_coe
  have cv : Continuous v := continuous_subtype_val
  have ah := ((ha.preimage cv).isCompact.image cp).isClosed
  have bh := ((hb.preimage cv).isCompact.image cp).isClosed
  have sub : π '' (v ⁻¹' A) ⊆ (π '' (v ⁻¹' B))ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    apply no (v '' connectedComponent x)
    · rintro _ ⟨p,_,rfl⟩
      exact p.property
    · exact isClosed_connectedComponent.isCompact.image cv
    · exact isPreconnected_connectedComponent.image _ cv.continuousOn
    · exact ⟨v x,⟨x,mem_connectedComponent,rfl⟩,hx⟩
    exact ⟨v y,⟨y,ConnectedComponents.coe_eq_coe'.mp eq,rfl⟩,hy⟩
  obtain ⟨U,hU,h1,h2⟩ := exists_clopen_of_closed_subset_open ah bh.isOpen_compl sub
  have cl := hU.preimage cp
  refine ⟨v '' (π ⁻¹' U),v '' (π ⁻¹' U)ᶜ,cl.isClosed.isCompact.image cv,
    cl.compl.isClosed.isCompact.image cv,?_,?_,?_,?_⟩
  · rw [← Set.image_union,union_compl_self,image_univ]
    exact Subtype.range_val
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have h : y = x := Subtype.ext eq
    exact hy (h.symm ▸ hx)
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact h2 hx ⟨x,h,rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ h
    exact hx (h1 ⟨x,h,rfl⟩)

variable [NormalSpace E]

/-- A closed set containing x and another closed set disjoint from
    it in the same continuum admit a smaller continuum meeting the
    first, escaping it, and missing the second. -/
lemma bump (hk : IsCompact K) (conn : IsPreconnected K)
    (ha : IsClosed A) (hb : IsClosed B) (dis : Disjoint A B)
    (hitA : (K ∩ A).Nonempty) (hitB : (K ∩ B).Nonempty) :
    ∃ C : Set E, C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧
      (C ∩ A).Nonempty ∧ ¬ C ⊆ A ∧ Disjoint C B := by
  obtain ⟨U,V,hu,hv,au,bv,uv⟩ := normal_separation ha hb dis
  by_contra h
  have no (C : Set E) (sub : C ⊆ K \ V) (comp : IsCompact C)
      (conn : IsPreconnected C) (ca : (C ∩ A).Nonempty) (co : (C ∩ Uᶜ).Nonempty) :
      False := by
    obtain ⟨z,hz,nz⟩ := co
    exact h ⟨C,fun _ hx => (sub hx).1,comp,conn,ca,fun e => nz (au (e hz)),
      Set.disjoint_left.mpr fun _ hx y => (sub hx).2 (bv y)⟩
  obtain ⟨P,Q,hp,hq,eq,pq,po,qa⟩ := compact_split (hk.diff hv) ha hu.isClosed_compl no
  have pu : P ⊆ U := fun _ hx =>
    not_not.mp (fun hn => Set.disjoint_left.mp po hx hn)
  have cov : K ⊆ P ∪ (Q ∪ Uᶜ) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have e : x ∈ K \ V := ⟨hx,Set.disjoint_left.mp uv hxu⟩
      rw [← eq] at e
      exact e.imp_right Or.inl
    exact .inr (.inr hxu)
  have sp := (isPreconnected_iff_subset_of_fully_disjoint_closed hk.isClosed).mp conn
    P (Q ∪ Uᶜ) hp.isClosed (hq.isClosed.union hu.isClosed_compl) cov
    (disjoint_union_right.mpr ⟨pq,po⟩)
  rcases sp with hp'|hq'
  · obtain ⟨x,hx,b⟩ := hitB
    exact Set.disjoint_left.mp uv (pu (hp' hx)) (bv b)
  obtain ⟨x,hx,a⟩ := hitA
  exact (hq' hx).elim (fun q => Set.disjoint_left.mp qa q a) (fun u => u (au a))

/-- Sierpiński's countable closed partition theorem, in the compact case.
    The index sets can be empty. -/
theorem one_piece (hk : IsCompact K) (conn : IsPreconnected K)
    (F : ℕ → Set E) (cl : ∀ i, IsClosed (F i)) (cov : ∀ x ∈ K, ∃ i, x ∈ F i)
    (dis : ∀ i j, i ≠ j → Disjoint (F i) (F j)) :
    ∃ i, K ⊆ F i := by
  classical
  by_contra hn
  let H := {C : Set E // C ⊆ K ∧ IsCompact C ∧ IsPreconnected C ∧ ∀ i, ¬ C ⊆ F i}
  have initial : H := ⟨K,Subset.rfl,hk,conn,fun i sub => hn ⟨i,sub⟩⟩
  have step (n : ℕ) (C : H) : ∃ D : H, D.val ⊆ C.val ∧ Disjoint D.val (F n) := by
    by_cases meet : (C.val ∩ F n).Nonempty
    · obtain ⟨x,hx,nx⟩ := Set.not_subset.mp (C.property.2.2.2 n)
      obtain ⟨i,hi⟩ := cov x (C.property.1 hx)
      have ne : i ≠ n := fun h => nx (h ▸ hi)
      obtain ⟨D,sub,dcomp,dconn,hit,esc,avoid⟩ := bump C.property.2.1 C.property.2.2.1
        (cl i) (cl n) (dis i n ne) ⟨x,hx,hi⟩ meet
      have bad (l : ℕ) (e : D ⊆ F l) : False := by
        by_cases eq : i = l
        · exact esc (eq.symm ▸ e)
        obtain ⟨y,hy,iy⟩ := hit
        exact Set.disjoint_left.mp (dis i l eq) iy (e hy)
      exact ⟨⟨D,sub.trans C.property.1,dcomp,dconn,bad⟩,sub,avoid⟩
    exact ⟨C,Subset.rfl,not_not.mp (mt not_disjoint_iff_nonempty_inter.mp meet)⟩
  choose next hstep using step
  let c : ℕ → H := Nat.rec initial next
  have hsub (i : ℕ) : (c (i+1)).val ⊆ (c i).val := (hstep i (c i)).1
  have ne (i : ℕ) : (c i).val.Nonempty := by
    obtain ⟨x,hx,_⟩ := Set.not_subset.mp ((c i).property.2.2.2 0)
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => (c i).val) hsub ne (c 0).property.2.1 (fun i => (c i).property.2.1.isClosed)
  obtain ⟨n,hnx⟩ := cov x ((c 0).property.1 (mem_iInter.mp hx 0))
  exact Set.disjoint_left.mp (hstep n (c n)).2 (mem_iInter.mp hx (n+1)) hnx

end CompactCuts

section Geometry
open MvPolynomial
variable {n k : ℕ} {V : Set (HSpace n)}

/-- Cut the ambient variety by the homogeneous equations of one point
over a smaller field. All lifts of a point in the cut satisfy them. -/
lemma fibre (F : Subfield ℂ) (hV : ProjAlg n V) (z : Fin (n+1) → ℂ) :
    let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
    ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) := by
  intro K
  obtain ⟨P,hom,defV⟩ := hV
  let S := P ∪ MvPolynomial.map (algebraMap F ℂ) '' K z
  let T := {x : HSpace n | ∃ u : Fin (n+1) → ℂ, u ≠ 0 ∧ projPt u = x ∧
    ∀ p ∈ S, eval u p = 0}
  have sub : T ⊆ V := by
    rintro x ⟨u,nu,ex,h⟩
    exact (defV x).mpr ⟨u,nu,ex,fun p hp => h p (.inl hp)⟩
  have hs (p) (hp : p ∈ S) : ∃ d, p.IsHomogeneous d := by
    rcases hp with h|⟨q,⟨⟨d,hd⟩,_⟩,rfl⟩
    · exact hom p h
    exact ⟨d,hd.map _⟩
  refine ⟨T,sub,⟨S,hs,fun _ => Iff.rfl⟩,?_⟩
  intro w nw
  constructor
  · intro h
    refine ⟨sub h,?_⟩
    obtain ⟨u,nu,e,van⟩ := h
    obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
    rintro p ⟨⟨d,hd⟩,hp⟩
    have zero := van _ (.inr ⟨p,⟨⟨d,hd⟩,hp⟩,rfl⟩)
    rw [eval_field] at zero
    exact ⟨⟨d,hd⟩,by rw [eq,homogeneous_scaled hd,zero,mul_zero]⟩
  rintro ⟨inV,le⟩
  obtain ⟨u,nu,e,van⟩ := (defV _).mp inV
  obtain ⟨a,_,eq⟩ := exists_smul_of_projPt_eq nw nu e.symm
  refine ⟨w,nw,rfl,?_⟩
  rintro p (hp|⟨q,hq,rfl⟩)
  · obtain ⟨d,hd⟩ := hom p hp
    rw [eq,eval_smul hd,van p hp,mul_zero]
  exact (eval_field _ _).trans (le hq).2

/-- All loci in the countable cover share the same avoiding rows.
Distinct loci can meet only at points of lower degree. -/
theorem split_profiles (F : Subfield ℂ) (ct : Countable F)
    (hV : ProjAlg n V) (k : ℕ) :
    let low (z : Fin (n+1) → ℂ) := ∀ b, z b ≠ 0 →
      ∀ v : Fin (k+1+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((aeval (fun i => z i / z b)) ∘ v)
    ∃ (G : ℕ → Set (HSpace n)) (A : Fin (k+1+1) × Fin (n+1) → ℂ),
      (∀ i, G i ⊆ V) ∧ (∀ i, ProjAlg n (G i)) ∧
      (∀ i, ∀ w : Fin (n+1) → ℂ, w ≠ 0 → projPt w ∈ G i →
        ∃ r, (∑ j, A (r,j) * w j) ≠ 0) ∧
      (∀ i j, i ≠ j → G i ∩ G j ⊆
        {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
          ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
            ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}) ∧
      ∀ z, z ≠ 0 → projPt z ∈ V → low z → projPt z ∈ ⋃ i, G i := by
  classical
  intro low
  let K (u : Fin (n+1) → ℂ) := {p : MvPolynomial (Fin (n+1)) F |
      (∃ d, p.IsHomogeneous d) ∧ aeval u p = 0}
  let _ : Countable ↥(Set.range K) := kinds_countable _ F
  obtain ⟨f,inj⟩ := Countable.exists_injective_nat ↥(Set.range K)
  let idx (z : Fin (n+1) → ℂ) := f ⟨K z,Set.mem_range_self z⟩
  have key {z w} (h : idx z = idx w) : K z = K w :=
    congrArg Subtype.val (inj h)
  have family (z : Fin (n+1) → ℂ) : ∃ T ⊆ V, ProjAlg n T ∧
      ∀ w : Fin (n+1) → ℂ, w ≠ 0 → (projPt w ∈ T ↔ projPt w ∈ V ∧ K z ⊆ K w) :=
    fibre F hV z
  choose T inside alg rel using family
  let P (i : ℕ) := ∃ z, low z ∧ idx z = i
  let G (i : ℕ) := if h : P i then T (Classical.choose h) else ∅
  have get (i : ℕ) (x) (hx : x ∈ G i) :
      ∃ z, low z ∧ idx z = i ∧ G i = T z := by
    by_cases h : P i
    · obtain ⟨l,e⟩ := Classical.choose_spec h
      exact ⟨Classical.choose h,l,e,dif_pos h⟩
    rw [show G i = ∅ from dif_neg h] at hx
    exact hx.elim
  have sub (i) : G i ⊆ V := by
    intro x hx
    obtain ⟨z,_,_,eq⟩ := get i x hx
    exact inside z (eq ▸ hx)
  obtain ⟨A,avoidsAll⟩ := simultaneous F n (k+1)
  refine ⟨G,A,sub,?_,?_,?_,?_⟩
  · intro i
    unfold G
    split
    · exact alg _
    exact projAlg_empty' n
  · intro i w nw hw
    obtain ⟨z,l,_,e⟩ := get i _ hw
    rw [e] at hw
    exact avoidsAll w nw (level_of_le l ((rel z w nw).mp hw).2)
  · intro i j ne
    rintro x ⟨hi,hj⟩
    have xv := sub i hi
    obtain ⟨z,lz,zi,ei⟩ := get i _ hi
    obtain ⟨v,lv,vj,ej⟩ := get j _ hj
    obtain ⟨_,_,desc⟩ := hV
    obtain ⟨w,nw,ew,_⟩ := (desc x).mp xv
    rw [ei,← ew] at hi
    rw [ej,← ew] at hj
    have left := ((rel z w nw).mp hi).2
    have right := ((rel v w nw).mp hj).2
    refine ⟨w,nw,ew,?_⟩
    by_cases h : K w ⊆ K z
    · refine strict_drop lv ⟨right,?_⟩
      intro r
      have eq := Set.Subset.antisymm (left.trans r) (right.trans h)
      have eq' : idx z = idx v := congrArg f (Subtype.ext eq)
      exact ne (zi.symm.trans (eq'.trans vj))
    exact strict_drop lz ⟨left,h⟩
  intro z nz hz lz
  have p : P (idx z) := ⟨z,lz,rfl⟩
  apply mem_iUnion.mpr
  refine ⟨idx z,?_⟩
  rw [show G (idx z) = T (Classical.choose p) from dif_pos p]
  exact (rel _ z nz).mpr ⟨hz,le_of_eq (key (Classical.choose_spec p).2)⟩

end Geometry

namespace SmallSeparation

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m N : ℕ}

section Avoidance

open MvPolynomial
open scoped Pointwise

variable {σ τ : Type}

/-- An empty projective fibre forces a power of the irrelevant ideal into the
ideal of the fibre equations. No finite list of defining equations is required. -/
theorem power_of_only_zero [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hA : ∀ z : σ → ℂ, (∀ f ∈ A, eval z f = 0) → z = 0) :
    ∃ N : ℕ, Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N ≤ Ideal.span A := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (Submodule.fg_span (Set.finite_range _))
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  intro z hz
  rw [zeroLocus_span] at hz
  have hz' : z = 0 := hA z (fun f hf => hz f hf)
  rw [aeval_X, hz']
  rfl

/-- The degree N component is contained in the Nth power of the irrelevant
ideal, by evaluating a second copy of the polynomial ring. -/
theorem degree_mem_power {R : Type} [CommRing R] (N : ℕ) (q : MvPolynomial σ R)
    (hq : q ∈ homogeneousSubmodule σ R N) :
    q ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨MvPolynomial.map C q, (show q.IsHomogeneous N from hq).map C, ?_⟩
  rw [eval_map, eval₂_eta]

/-- A single coefficient polynomial works for the whole degree N piece.
The determinant trick is used in the form of Nakayama's lemma for finite
submodules, without assuming a choice of basis. -/
theorem uniform_killer [Fintype σ] {R : Type} [CommRing R] (J : Ideal (MvPolynomial σ R))
    (hJ : letI := gradedAlgebra (σ := σ) (R := R)
      J.IsHomogeneous (homogeneousSubmodule σ R))
    (I : Ideal R) (N : ℕ)
    (hN : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤
      J ⊔ I.map (algebraMap R (MvPolynomial σ R))) :
    ∃ p : R, p - 1 ∈ I ∧ ∀ i : σ, C p * X i ^ N ∈ J := by
  let _ := gradedAlgebra (σ := σ) (R := R)
  let V := homogeneousSubmodule σ R N
  have le : V ≤ J.restrictScalars R ⊔ I • V := by
    intro q hq
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hN (degree_mem_power N q hq))
    have hb' : b ∈ I • (⊤ : Submodule R (MvPolynomial σ R)) := by
      rw [Ideal.smul_top_eq_map]
      exact hb
    have hbN : homogeneousComponent N b ∈ I • V := by
      refine Submodule.smul_induction_on (p := fun t => homogeneousComponent N t ∈ I • V)
        hb' ?_ ?_
      · intro r hr y _
        rw [map_smul]
        exact Submodule.smul_mem_smul hr (homogeneousComponent_mem N y)
      · intro x y hx hy
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    refine Submodule.mem_sup.mpr ⟨_, homogeneousComponent_mem_of_mem hJ ha N, _, hbN, ?_⟩
    rw [← map_add, hab, homogeneousComponent_eq_self hq]
  obtain ⟨p, hp, kill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (homogeneousSubmodule_fg σ R N) le_rfl le
  refine ⟨p, hp, fun i => ?_⟩
  have hg : X i ^ N ∈ V := isHomogeneous_X_pow i N
  have hh := kill (Submodule.smul_mem_pointwise_smul _ p _ hg)
  change p • (X i ^ N : MvPolynomial σ R) ∈ J at hh
  rwa [smul_eq_C_mul] at hh

/-- An open set of detecting tuples containing the given good tuple. -/
theorem cone_certificate [Fintype σ] (A : Set (MvPolynomial σ ℂ))
    (hom : ∀ f ∈ A, ∃ e, f.IsHomogeneous e)
    (L₀ : τ × σ → ℂ)
    (good : ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
      ∃ j, (∑ i : σ, L₀ (j,i) * z i) ≠ 0) :
    ∃ p : MvPolynomial (τ × σ) ℂ, eval L₀ p = 1 ∧
      ∀ L : τ × σ → ℂ, eval L p ≠ 0 →
        ∀ z : σ → ℂ, z ≠ 0 → (∀ f ∈ A, eval z f = 0) →
          ∃ j, (∑ i : σ, L (j,i) * z i) ≠ 0 := by
  let row := fun j : τ => ∑ i : σ, C (L₀ (j,i)) * X i
  have isolated : ∀ z : σ → ℂ, (∀ f ∈ A ∪ Set.range row, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hn
    obtain ⟨j,hj⟩ := good z hn (fun f hf => hz f (.inl hf))
    apply hj
    simpa only [row, map_sum, map_mul, eval_C, eval_X] using hz (row j) (.inr (Set.mem_range_self j))
  obtain ⟨N,hN⟩ := power_of_only_zero _ isolated
  let R := MvPolynomial (τ × σ) ℂ
  let _ := gradedAlgebra (σ := σ) (R := R)
  let F : MvPolynomial σ ℂ →+* MvPolynomial σ R := MvPolynomial.map C
  let U := fun j : τ => ∑ i : σ, C (X (j,i) : R) * X i
  let J := Ideal.span (F '' A ∪ Set.range U)
  let I := RingHom.ker (eval L₀)
  let B := I.map (algebraMap R (MvPolynomial σ R))
  have homJ : J.IsHomogeneous (homogeneousSubmodule σ R) := by
    apply Ideal.homogeneous_span
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · obtain ⟨d,hd⟩ := hom f hf
      exact ⟨d,hd.map C⟩
    · exact ⟨1,IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X _ _)⟩
  have le : Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N ≤ J ⊔ B := by
    have hx : Ideal.map F (Ideal.span (Set.range (X : σ → MvPolynomial σ ℂ)) ^ N) =
        Ideal.span (Set.range (X : σ → MvPolynomial σ R)) ^ N := by
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
      simp only [Function.comp_def, F, map_X]
    rw [← hx]
    apply (Ideal.map_mono (f := F) hN).trans
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro f (hf | ⟨j, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f,hf,rfl⟩))
    change F (row j) ∈ J ⊔ B
    have ht : U j ∈ J := Ideal.subset_span (.inr (Set.mem_range_self j))
    have hd : F (row j) - U j ∈ B := by
      simp only [row, F, U, map_sum, map_mul, map_C, map_X, ← Finset.sum_sub_distrib]
      apply Ideal.sum_mem
      intro i _
      rw [← sub_mul, ← map_sub]
      apply Ideal.mul_mem_right
      have hker : C (L₀ (j,i)) - X (j,i) ∈ I := by
        rw [show I = RingHom.ker (eval L₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X, sub_self]
      exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial σ R)) hker
    exact (sub_add_cancel (F (row j)) (U j)) ▸
      (show F (row j) - U j + U j ∈ J ⊔ B from
        add_mem (Ideal.mem_sup_right hd) (Ideal.mem_sup_left ht))
  obtain ⟨p,hp,kill⟩ := uniform_killer J homJ I N le
  change p - 1 ∈ RingHom.ker (eval L₀) at hp
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
  refine ⟨p,hp,?_⟩
  intro L hLp z hn hz
  by_contra bad
  have bad' : ∀ j, (∑ i : σ, L (j,i) * z i) = 0 := by
    intro j
    by_contra hj
    exact bad ⟨j,hj⟩
  have van : J ≤ RingHom.ker (eval₂Hom (eval L) z) := by
    rw [show J = Ideal.span (F '' A ∪ Set.range U) from rfl, Ideal.span_le]
    rintro _ (⟨f,hf,rfl⟩ | ⟨j,rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, F, eval₂Hom_map_hom]
      have hcomp : (eval L).comp (C : ℂ →+* R) = RingHom.id ℂ :=
        RingHom.ext fun r => eval_C r
      rw [hcomp]
      exact hz f hf
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simpa only [U, map_sum, map_mul, eval₂Hom_C, eval_X, eval₂Hom_X'] using bad' j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have h := van (kill i)
  rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
  exact (mul_ne_zero hLp (pow_ne_zero N hi)) h

theorem open_rows {n j : ℕ} {Y : Set (HSpace n)} (hY : SmallSupport n j Y) :
    ∃ p : MvPolynomial (Fin (j+1) × Fin (n+1)) ℂ, p ≠ 0 ∧
      ∀ L : Fin (j+1) × Fin (n+1) → ℂ, eval L p ≠ 0 →
        ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
          ∃ r, (∑ i, L (r,i) * z i) ≠ 0 := by
  obtain ⟨⟨A,hom,hy⟩,M,hM⟩ := hY
  let L : Fin (j+1) × Fin (n+1) → ℂ := fun a => M a.1 a.2
  obtain ⟨p,hp,good⟩ := cone_certificate A hom L
    (fun z hn hz => hM z hn ((hy _).2 ⟨z,hn,rfl,hz⟩))
  refine ⟨p,?_,?_⟩
  · intro he
    rw [he, map_zero] at hp
    exact zero_ne_one hp
  intro T hT z _ hz
  obtain ⟨w,hw,he,hwA⟩ := (hy _).1 hz
  obtain ⟨r,hr⟩ := good T hT w hw hwA
  exact ⟨r,fun h => hr (dot_eq_zero_of_projPt_eq hw he.symm (fun i => T (r,i)) h)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3dcaf7b8ad8a30b948d9be5816fad227a16bd8f6/reductions/wp-hodge-conjecture.R3.lean (via LTS Wiki)
-- The common_projection argument of @zxcipo753, now with the certificate above.
lemma union_support {n j : ℕ} {Y Z : Set (HSpace n)}
    (hY : SmallSupport n j Y) (hZ : SmallSupport n j Z) : SmallSupport n j (Y ∪ Z) := by
  obtain ⟨p,hp,yp⟩ := open_rows hY
  obtain ⟨q,hq,zq⟩ := open_rows hZ
  have existsL : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! he
    apply mul_ne_zero hp hq
    apply MvPolynomial.funext
    intro L
    rw [he L, map_zero]
  obtain ⟨L,hL⟩ := existsL
  rw [map_mul] at hL
  refine ⟨projAlg_union hY.1 hZ.1,fun r i => L (r,i),?_⟩
  rintro z hn (hy | hz)
  · exact yp L (left_ne_zero_of_mul hL) z hn hy
  · exact zq L (right_ne_zero_of_mul hL) z hn hz

end Avoidance

lemma add_cycles {n r : ℕ} {a b : Chain r (HSpace n)} (ha : IsCycle a) (hb : IsCycle b) :
    IsCycle (a+b) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r b = 0 at hb
    change boundary r (a+b) = 0
    rw [map_add, ha, hb, add_zero]

lemma scale_cycle {n r : ℕ} {a : Chain r (HSpace n)} (q : ℚ) (ha : IsCycle a) :
    IsCycle (q • a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r (q • a) = 0
    rw [map_smul, ha, smul_zero]

lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

theorem obstruction_iff {n t j : ℕ} (X : Set (HSpace n)) (c : Chain t (HSpace n)) :
    (¬ ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
      ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
        ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = c-a) ↔
    ∃ L : Chain t (HSpace n) →ₗ[ℚ] ℚ, L c ≠ 0 ∧
      (∀ b : Chain (t+1) (HSpace n), ChainIn X b → L (boundary t b) = 0) ∧
      ∀ A : Set (HSpace n), A ⊆ X → SmallSupport n j A →
        ∀ a : Chain t (HSpace n), ChainIn A a → IsCycle a → L a = 0 := by
  have emp : SmallSupport n j ∅ := ⟨projAlg_empty' n,0,fun _ _ h => h.elim⟩
  constructor
  · intro hn
    let W : Submodule ℚ (Chain t (HSpace n)) :=
      { carrier := {v | ∃ A : Set (HSpace n), A ⊆ X ∧ SmallSupport n j A ∧
            ∃ a : Chain t (HSpace n), ChainIn A a ∧ IsCycle a ∧
              ∃ b : Chain (t+1) (HSpace n), ChainIn X b ∧ boundary t b = v-a}
        zero_mem' := ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
          0,chainIn_zero' _,by rw [map_zero,sub_zero]⟩
        add_mem' := by
          rintro v w ⟨A,hA,sA,a,ha,za,b,hb,eb⟩ ⟨B,hB,sB,u,hu,zu,f,hf,ef⟩
          refine ⟨A ∪ B,Set.union_subset hA hB,union_support sA sB,a+u,?_,
            add_cycles za zu,b+f,chainIn_add hb hf,?_⟩
          · exact chainIn_add (chainIn_mono Set.subset_union_left ha)
              (chainIn_mono Set.subset_union_right hu)
          · rw [map_add, eb, ef]
            abel
        smul_mem' := by
          rintro q v ⟨A,hA,sA,a,ha,za,b,hb,eb⟩
          refine ⟨A,hA,sA,q • a,scale_in q ha,scale_cycle q za,q • b,scale_in q hb,?_⟩
          rw [map_smul, eb, smul_sub] }
    have nc : c ∉ W := hn
    obtain ⟨L,ne,hL⟩ := Submodule.exists_le_ker_of_notMem nc
    refine ⟨L,ne,?_,?_⟩
    · intro b hb
      exact hL ⟨∅,Set.empty_subset _,emp,0,chainIn_zero' _,isCycle_zero',
        b,hb,(sub_zero _).symm⟩
    · intro A hA sA a ha za
      exact hL ⟨A,hA,sA,a,ha,za,0,chainIn_zero' _,by rw [map_zero,sub_self]⟩
  · rintro ⟨L,ne,hb,ha⟩ ⟨A,hA,sA,a,h,za,b,hb',e⟩
    have hzero := hb b hb'
    rw [e,map_sub,ha A hA sA a h za,sub_zero] at hzero
    exact ne hzero

end SmallSeparation

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

section Sequence
variable {n : ℕ} {X : Set (HSpace n)}
theorem cluster_control (xc : IsCompact X)
    {P : ℕ → Set (HSpace n)} (sub : ∀ i, P i ⊆ X) :
    (⋂ i : ℕ, closure (⋃ j ≥ i, P j)) ⊆ X ∧ IsCompact ((⋂ i : ℕ, closure (⋃ j ≥ i, P j))) ∧
      ∀ W, IsOpen W → (⋂ i : ℕ, closure (⋃ j ≥ i, P j)) ⊆ W → ∃ i, ∀ j ≥ i, P j ⊆ W := by
  let C (i : ℕ) := closure (⋃ j ≥ i, P j)
  have cx (i : ℕ) : C i ⊆ X :=
    closure_minimal (iUnion_subset fun j => iUnion_subset fun _ => sub j) xc.isClosed
  have cl (i : ℕ) : IsClosed (C i) := isClosed_closure
  have kx : (⋂ i : ℕ, closure (⋃ j ≥ i, P j)) ⊆ X := (iInter_subset C 0).trans (cx 0)
  refine ⟨kx,xc.of_isClosed_subset (isClosed_iInter cl) kx,?_⟩
  intro W op inc
  have away : (X \ W) ∩ ⋂ i, C i = ∅ := Set.eq_empty_of_forall_notMem
    (fun _ h => h.1.2 (inc h.2))
  have dec : Antitone C := by
    intro i j hij
    apply closure_mono
    exact iUnion_subset fun p => iUnion_subset fun hp =>
      subset_iUnion₂_of_subset p (hij.trans hp) Subset.rfl
  obtain ⟨i,hi⟩ := (xc.diff op).elim_directed_family_closed C cl away dec.directed_ge
  refine ⟨i,?_⟩
  intro j hj x hx
  by_contra h
  have bad : x ∈ (X \ W) ∩ C i :=
    ⟨⟨sub j hx,h⟩,subset_closure (mem_iUnion₂.mpr ⟨j,hj,hx⟩)⟩
  exact notMem_empty _ (hi ▸ bad)

end Sequence

section RelativeCut
variable {n m : ℕ} {E : Type} [TopologicalSpace E] [T2Space E] [NormalSpace E]
lemma diff_in {j : ℕ} {X : Set (HSpace n)} {a b : Chain j (HSpace n)}
    (ha : ChainIn X a) (hb : ChainIn X b) : ChainIn X (a-b) := by
  intro s hs t
  by_cases h : a s = 0
  · exact hb s (fun e => hs (by rw [Finsupp.sub_apply,h,e,sub_self])) t
  exact ha s h t

variable {K R : Set E} {G : ℕ → Set E}

/-- After removing a neighborhood of all exceptions, the closed pieces are disjoint.
Separate the part on one designated piece from the part outside its tube. -/
theorem separate_one (hk : IsCompact K)
    (cl : ∀ i, IsClosed (G i))
    (cover : ∀ x ∈ K, x ∉ R → ∃ i, x ∈ G i)
    (meet : ∀ i j, i ≠ j → K ∩ G i ∩ G j ⊆ R)
    (i : ℕ) {U W : Set E} (uo : IsOpen U) (gu : G i ⊆ U)
    (wo : IsOpen W) (rw' : R ⊆ W) :
    ∃ A B : Set E, IsOpen A ∧ IsOpen B ∧ A ⊆ U ∧ Disjoint A B ∧
      K ⊆ A ∪ (B ∪ W) ∧ K \ W ∩ G i ⊆ A := by
  let D := K \ W
  have dc : IsCompact D := hk.diff wo
  let J (k : ℕ) := D ∩ G k
  have dis (p q) (ne : p ≠ q) : Disjoint (J p) (J q) := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨hx,nw⟩,hp⟩ ⟨_,hq⟩
    exact nw (rw' (meet p q ne ⟨⟨hx,hp⟩,hq⟩))
  have avoid (C : Set E) (cd : C ⊆ D) (cc : IsCompact C) (con : IsPreconnected C)
      (h : (C ∩ G i).Nonempty) (v : (C ∩ Uᶜ).Nonempty) : False := by
    have all (x) (hx : x ∈ C) : ∃ p, x ∈ J p := by
      obtain ⟨p,hp⟩ := cover x (cd hx).1 (fun h => (cd hx).2 (rw' h))
      exact ⟨p,cd hx,hp⟩
    obtain ⟨p,sub⟩ := one_piece cc con J (fun p => dc.isClosed.inter (cl p)) all dis
    obtain ⟨x,hx,hg⟩ := h
    have eq : i = p := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i p ne) ⟨cd hx,hg⟩ (sub hx)
    subst p
    obtain ⟨y,hy,no⟩ := v
    exact no (gu (sub hy).2)
  obtain ⟨P,Q,hp,hq,pq,dd,pu,qg⟩ := compact_split dc (cl i) uo.isClosed_compl avoid
  have good : P ⊆ U ∩ Qᶜ :=
    subset_inter (Set.disjoint_compl_right_iff_subset.mp pu) (Set.disjoint_left.mp dd)
  obtain ⟨A,ao,pa,small⟩ := hp.exists_isOpen_closure_subset
    ((uo.inter hq.isClosed.isOpen_compl).mem_nhdsSet.mpr good)
  refine ⟨A,(closure A)ᶜ,ao,isClosed_closure.isOpen_compl,
    subset_closure.trans (small.trans inter_subset_left),
    Set.disjoint_left.mpr (fun _ h hn => hn (subset_closure h)),?_,?_⟩
  · intro x hx
    by_cases hw : x ∈ W
    · exact Or.inr (Or.inr hw)
    have h : x ∈ P ∪ Q := pq.symm ▸ (show x ∈ D from ⟨hx,hw⟩)
    exact h.elim (fun p => Or.inl (pa p)) (fun q => Or.inr (Or.inl (fun a => (small a).2 q)))
  · rintro x ⟨hd,hg⟩
    have h : x ∈ P ∪ Q := pq.symm ▸ (show x ∈ D from hd)
    exact pa (h.resolve_right (fun q => Set.disjoint_left.mp qg q hg))

section
variable {X K R U V A B O : Set (HSpace n)}
variable {G : ℕ → Set (HSpace n)}
variable {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}

lemma restrict_glue (split_open : H3) {S : Set (HSpace n)} {L : Chain (m+2) (HSpace n) →ₗ[ℚ] ℚ}
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (badU : ¬ (∃ a, ChainIn (X ∩ U) a ∧ IsCycle a ∧ L a ≠ 0))
    (badV : ¬ (∃ a, ChainIn (X ∩ V) a ∧ IsCycle a ∧ L a ≠ 0))
    (ao : IsOpen A) (bo : IsOpen B) (incl : S ⊆ A ∪ B)
    (au : S ∩ A ⊆ U) (bv : S ∩ B ⊆ V)
    (cut : A ∩ B ⊆ O)
    (fill : ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ O) a → IsCycle a →
      ∃ b, ChainIn (X ∩ (U ∩ V)) b ∧ boundary (m+1) b = a) :
    ¬ (∃ a, ChainIn (X ∩ S) a ∧ IsCycle a ∧ L a ≠ 0) := by
  rintro ⟨c,hc,zc,nz⟩
  obtain ⟨a,b,ha,hb,cross,cycle,z,t,it,et⟩ := split_open _ _ _ A B ao bo
    (inter_subset_right.trans incl) c hc zc
  change boundary (m+1) (a+b) = 0 at z
  rw [map_add] at z
  have opp : boundary (m+1) a = -boundary (m+1) b := eq_neg_of_add_eq_zero_left z
  have both : ChainIn (X ∩ O) (boundary (m+1) a) :=
    chainIn_mono (fun _ h => ⟨h.1.1,cut h.2⟩) cross
  obtain ⟨u,hu,eu⟩ := fill _ both cycle
  have left0 : L (a-u) = 0 := by
    by_contra ne
    refine badU ⟨a-u,diff_in (chainIn_mono (fun _ h => ⟨h.1.1,au ⟨h.1.2,h.2⟩⟩) ha)
      (chainIn_mono (fun _ h => ⟨h.1,h.2.1⟩) hu),?_,ne⟩
    change boundary (m+1) (a-u) = 0
    rw [map_sub,eu,sub_self]
  have right0 : L (b+u) = 0 := by
    by_contra ne
    refine badV ⟨b+u,chainIn_add (chainIn_mono (fun _ h => ⟨h.1.1,bv ⟨h.1.2,h.2⟩⟩) hb)
      (chainIn_mono (fun _ h => ⟨h.1,h.2.2⟩) hu),?_,ne⟩
    change boundary (m+1) (b+u) = 0
    rw [map_add,eu,opp,add_neg_cancel]
  have h := closed _ (chainIn_mono inter_subset_left it)
  rw [et,show a+b = (a-u)+(b+u) by abel,map_sub,map_add,left0,right0,zero_add,sub_zero] at h
  exact nz h

/-- Pick the next neighborhood before cutting. The open sets along
the sequence need not have a uniform size near the exceptional set. -/
theorem step_open (sl : ∀ U : Set (HSpace n), IsOpen U →
      ∃ W : Set (HSpace n), IsOpen W ∧ R ∩ U ⊆ W ∧
        ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ W) a → IsCycle a →
          ∃ b, ChainIn (X ∩ U) b ∧ boundary (m+1) b = a) {N T : Set (HSpace n)}
    (no : IsOpen N) (nt : closure T ⊆ N)
    (wo : IsOpen O) (ro : R ⊆ O) :
    ∃ W, IsOpen W ∧ R ⊆ W ∧ W ⊆ O ∧
      ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ (T ∩ W)) a → IsCycle a →
        ∃ b, ChainIn (X ∩ (N ∩ O)) b ∧ boundary (m+1) b = a := by
  obtain ⟨D,op,inc,fill⟩ := sl (N ∩ O) (no.inter wo)
  refine ⟨O ∩ (D ∪ (closure T)ᶜ), wo.inter (op.union isClosed_closure.isOpen_compl),
    ?_,inter_subset_left,fun a ha => fill a (chainIn_mono ?_ ha)⟩
  · intro x hr
    by_cases h : x ∈ closure T
    · exact ⟨ro hr,Or.inl (inc ⟨hr,nt h,ro hr⟩)⟩
    exact ⟨ro hr,Or.inr h⟩
  · rintro x ⟨hx,ht,_,h⟩
    exact ⟨hx,h.resolve_right (fun nc => nc (subset_closure ht))⟩

/-- A compact carrier is only required to have witnesses arbitrarily
close to it. The intersection of the finitely many open requirements
is chosen after the cuts, so no chain needs to be supported in K. -/
theorem buffered (split_open : H3) (hk : IsCompact K) (cl : ∀ i, IsClosed (G i))
    (cover : ∀ x ∈ K, x ∉ R → ∃ i, x ∈ G i)
    (meet : ∀ i j, i ≠ j → K ∩ G i ∩ G j ⊆ R)
    (small : ∀ U : Set (HSpace n), IsOpen U →
      ∃ W : Set (HSpace n), IsOpen W ∧ R ∩ U ⊆ W ∧
        ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ W) a → IsCycle a →
          ∃ b, ChainIn (X ∩ U) b ∧ boundary (m+1) b = a)
    (tiny : ∀ U : Set (HSpace n), IsOpen U →
      ∃ W : Set (HSpace n), IsOpen W ∧ R ∩ U ⊆ W ∧
        ∀ a : Chain (m+2) (HSpace n), ChainIn (X ∩ W) a → IsCycle a →
          ∃ b, ChainIn (X ∩ U) b ∧ boundary (m+2) b = a)
    (closed : ∀ b, ChainIn X b → L (boundary (m+2) b) = 0)
    (bad : ∀ i, ∃ N, IsOpen N ∧ G i ⊆ N ∧ ¬ (∃ a, ChainIn (X ∩ N) a ∧ IsCycle a ∧ L a ≠ 0)) :
    ∃ H, IsOpen H ∧ K ⊆ H ∧ ¬ (∃ a, ChainIn (X ∩ H) a ∧ IsCycle a ∧ L a ≠ 0) := by
  classical
  choose N no gn nn using bad
  have shrunk (i : ℕ) : ∃ T, IsOpen T ∧ G i ⊆ T ∧ closure T ⊆ N i := by
    obtain ⟨T,op,sub,c⟩ := normal_exists_closure_subset (cl i) (no i) (gn i)
    exact ⟨T,op,sub,c⟩
  choose T to' gt tn using shrunk
  obtain ⟨U,uo,ru,kill⟩ := tiny univ isOpen_univ
  let J := {O : Set (HSpace n) // IsOpen O ∧ R ⊆ O}
  let init : J := ⟨U,uo,by simpa only [inter_univ] using ru⟩
  have next' (i : ℕ) (o : J) : ∃ w : J, w.val ⊆ o.val ∧
      ∀ a : Chain (m+1) (HSpace n), ChainIn (X ∩ (T i ∩ w.val)) a → IsCycle a →
        ∃ b, ChainIn (X ∩ (N i ∩ o.val)) b ∧ boundary (m+1) b = a := by
    obtain ⟨W,wo,rw',sub,f⟩ := step_open small (no i) (tn i) o.property.1 o.property.2
    exact ⟨⟨W,wo,rw'⟩,sub,f⟩
  choose f smaller fill using next'
  let d : ℕ → J := Nat.rec init f
  let W (i : ℕ) := (d i).val
  have step (i : ℕ) : W (i+1) ⊆ W i := smaller i (d i)
  have dec (i : ℕ) : W i ⊆ U := by
    induction i with
    | zero => exact Subset.rfl
    | succ i ih => exact (step i).trans ih
  have cut (i : ℕ) := separate_one hk cl cover meet i (to' i) (gt i)
    (d (i+1)).property.1 (d (i+1)).property.2
  choose A B ao bo at' dis ab grab using cut
  have ind (p : ℕ) (Z : Set (HSpace n)) (zk : ∀ i < p, Z ⊆ A i ∪ (B i ∪ W (i+1)))
      (rest : ∀ x ∈ Z, (∀ i < p, x ∈ B i) → x ∈ U) :
      ¬ (∃ a, ChainIn (X ∩ (Z ∪ W p)) a ∧ IsCycle a ∧ L a ≠ 0) := by
    induction p generalizing Z with
    | zero =>
      rintro ⟨a,ha,za,hit⟩
      obtain ⟨b,hb,e⟩ := kill a (chainIn_mono (inter_subset_inter_right _
        (union_subset (fun x hx => rest x hx (fun _ h => (Nat.not_lt_zero _ h).elim))
          (dec 0))) ha) za
      exact hit (e ▸ closed _ (chainIn_mono inter_subset_left hb))
    | succ p ih =>
      have off : ¬ (∃ a, ChainIn (X ∩ ((Z ∩ B p) ∪ W p)) a ∧ IsCycle a ∧ L a ≠ 0) := by
        apply ih (Z ∩ B p) (fun i hi => inter_subset_left.trans (zk i (by omega)))
        rintro x ⟨hx,hb⟩ h
        exact rest x hx fun i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (h i) (fun e => e.symm ▸ hb)
      apply restrict_glue (O := T p ∩ W (p+1)) split_open closed (nn p) off
        (ao p) ((bo p).union (d (p+1)).property.1)
      · intro x hx
        exact hx.elim (fun hz => zk p (Nat.lt_succ_self p) hz) fun hw => Or.inr (Or.inr hw)
      · exact inter_subset_right.trans ((at' p).trans (subset_closure.trans (tn p)))
      · rintro x ⟨hz,hb⟩
        rcases hz with h|h
        · exact hb.elim (fun b => Or.inl ⟨h,b⟩) (fun w => Or.inr (step p w))
        · exact Or.inr (step p h)
      · rintro x ⟨hx,h⟩
        exact ⟨at' p hx, h.resolve_left (Set.disjoint_left.mp (dis p) hx)⟩
      · intro a ha za
        obtain ⟨b,hb,e⟩ := fill p (d p) a ha za
        exact ⟨b,chainIn_mono (fun _ h => ⟨h.1,h.2.1,Or.inr h.2.2⟩) hb,e⟩
  have covered : K \ U ⊆ ⋃ i, A i := by
    rintro x ⟨hx,hu⟩
    obtain ⟨i,hi⟩ := cover x hx (fun h => hu (init.property.2 h))
    exact mem_iUnion.mpr ⟨i,grab i ⟨⟨hx,fun h => hu (dec (i+1) h)⟩,hi⟩⟩
  obtain ⟨s,hs⟩ := (hk.diff uo).elim_finite_subcover A ao covered
  let l := s.sup id + 1
  let Z := (U ∪ ⋃ i ∈ s, A i) ∩ ⋂ i : Fin l, A i.val ∪ (B i.val ∪ W (i.val+1))
  have op : IsOpen Z :=
    (uo.union (isOpen_iUnion (fun i => isOpen_iUnion (fun _ => ao i)))).inter
      (isOpen_iInter_of_finite (fun i =>
        (ao i.val).union ((bo i.val).union (d (i.val+1)).property.1)))
  have coverZ : K ⊆ Z := by
    intro x hx
    refine ⟨?_,Set.mem_iInter.mpr (fun i => ab i.val hx)⟩
    by_cases h : x ∈ U
    · exact Or.inl h
    exact Or.inr (hs ⟨hx,h⟩)
  have rest (x) (hx : x ∈ Z) (all : ∀ i < l, x ∈ B i) : x ∈ U := by
    by_contra h
    obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp (hx.1.resolve_left h)
    exact Set.disjoint_left.mp (dis i) ha (all i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
  have good (i) (hi : i < l) : Z ⊆ A i ∪ (B i ∪ W (i+1)) :=
    fun _ h => Set.mem_iInter.mp h.2 ⟨i,hi⟩
  exact ⟨Z ∪ W l,op.union (d l).property.1,coverZ.trans subset_union_left,ind l Z good rest⟩

end
end RelativeCut

section Endgame
open MeasureTheory
variable {n j p k : ℕ} {X T K : Set (HSpace n)}

/-- The two uses of a tube around singular sets. First take the empty
projective set, at either the cycle degree or one degree lower. -/
lemma sparse_fill (tube : H2) (alg : ProjAlg n X)
    (F : Subfield ℂ) (ct : Countable F) (lt : 2*p < j+1)
    {R : Set (HSpace n)} (rx : R ⊆ X)
    (sm : μH[((j+1 : ℕ) : ℝ)] (R \ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
        ∀ b, z b ≠ 0 → ∀ v : Fin (p+1) → MvPolynomial (Fin (n+1)) F,
          ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}) = 0) :
    ∀ U : Set (HSpace n), IsOpen U →
      ∃ W : Set (HSpace n), IsOpen W ∧ R ∩ U ⊆ W ∧
        ∀ a : Chain (j+1) (HSpace n), ChainIn (X ∩ W) a → IsCycle a →
          ∃ b, ChainIn (X ∩ U) b ∧ boundary (j+1) b = a := by
  intro U op
  have sub : ∅ ∪ (R ∩ U) ⊆ X ∩ U := union_subset (empty_subset _)
    (inter_subset_inter_left U rx)
  obtain ⟨W,wo,inc,_,move⟩ := tube n j p lt F ct X ∅ (R ∩ U) U alg
    (projAlg_empty' n) op sub (by
      refine measure_mono_null ?_ sm
      exact fun _ h => ⟨h.1.1,h.2⟩)
  refine ⟨W,wo,subset_union_right.trans inc,?_⟩
  intro a ha za
  obtain ⟨u,hu,_,b,hb,e⟩ := move a ha za
  have zero : u = 0 := by
    ext s
    rw [Finsupp.zero_apply]
    exact Classical.byContradiction fun h => notMem_empty _ (hu s h (_root_.stdSimplex.vertex 0))
  exact ⟨b,hb,by rw [e,zero,sub_zero]⟩

/-- Secondly use the projective set itself, with no exceptional set. -/
lemma unseen (tube : H2) (alg : ProjAlg n X)
    (F : Subfield ℂ) (ct : Countable F) (sub : T ⊆ X) (pr : ProjAlg n T)
    {L : Chain (j+1) (HSpace n) →ₗ[ℚ] ℚ}
    (closed : ∀ b, ChainIn X b → L (boundary (j+1) b) = 0)
    (no : ∀ a, ChainIn T a → IsCycle a → L a = 0) :
    ∃ N, IsOpen N ∧ T ⊆ N ∧ ¬ (∃ a, ChainIn (X ∩ N) a ∧ IsCycle a ∧ L a ≠ 0) := by
  obtain ⟨N,op,inc,_,back⟩ := tube n j 0 (by omega) F ct X T ∅ univ alg pr isOpen_univ
    (by simpa only [inter_univ,union_empty] using sub) (by simp)
  refine ⟨N,op,subset_union_left.trans inc,?_⟩
  rintro ⟨a,ha,za,ne⟩
  obtain ⟨u,hu,zu,b,hb,eb⟩ := back a ha za
  have h := closed b (chainIn_mono inter_subset_left hb)
  rw [eb,map_sub,no u hu zu,sub_zero] at h
  exact ne h

theorem recovery (tube : H2) (split_open : H3) (alg : ProjAlg n X)
    {L : Chain (2*k+2) (HSpace n) →ₗ[ℚ] ℚ}
    (closed : ∀ b, ChainIn X b → L (boundary (2*k+2) b) = 0)
    (no : ∀ T, T ⊆ X → SmallSupport n (k+1) T →
      ∀ a, ChainIn T a → IsCycle a → L a = 0)
    (F : Subfield ℂ) (ct : Countable F) (kx : K ⊆ X) (ck : IsCompact K)
    (sm : μH[((2*k+1 : ℕ) : ℝ)] (K \ {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
        ∀ b, z b ≠ 0 → ∀ v : Fin (k+1+1) → MvPolynomial (Fin (n+1)) F,
          ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}) = 0)
    (pers : ∀ W, IsOpen W → K ⊆ W →
      ∃ a, ChainIn (X ∩ W) a ∧ IsCycle a ∧ L a ≠ 0) : False := by
  obtain ⟨G,A,sub,pg,avoid,low,cov⟩ := split_profiles F ct alg k
  let B : Set (HSpace n) := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
  let P : Set (HSpace n) := {x | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ b, z b ≠ 0 → ∀ v : Fin (k+1+1) → MvPolynomial (Fin (n+1)) F,
        ¬ AlgebraicIndependent F ((MvPolynomial.aeval (fun i => z i / z b)) ∘ v)}
  let R := (K \ P) ∪ (K ∩ B)
  have rx : R ⊆ X := union_subset (fun _ h => kx h.1) (inter_subset_left.trans kx)
  have null : μH[((2*k+1 : ℕ) : ℝ)] (R \ B) = 0 := by
    refine measure_mono_null ?_ sm
    exact fun _ h => h.1.resolve_right (fun b => h.2 b.2)
  have tiny : μH[((2*k+2 : ℕ) : ℝ)] (R \ B) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.hausdorffMeasure_mono
      (show ((2*k+1 : ℕ) : ℝ) ≤ ((2*k+2 : ℕ) : ℝ) by
        exact_mod_cast Nat.le_succ (2*k+1)) (R \ B)).trans_eq null)
  have cover (x) (hx : x ∈ K) (hr : x ∉ R) : ∃ i, x ∈ G i := by
    have ip : x ∈ P := by
      by_contra h
      exact hr (Or.inl ⟨hx,h⟩)
    obtain ⟨z,nz,eq,lev⟩ := ip
    subst x
    exact mem_iUnion.mp (cov z nz (kx hx) lev)
  have meet (i j) (ne : i ≠ j) : K ∩ G i ∩ G j ⊆ R :=
    fun _ h => Or.inr ⟨h.1.1,low i j ne ⟨h.1.2,h.2⟩⟩
  have small := sparse_fill (j := 2*k) (p := k) tube alg F ct (by omega) rx null
  have large := sparse_fill (j := 2*k+1) (p := k) tube alg F ct (by omega) rx tiny
  have bad := fun i => unseen (j := 2*k+1) (L := L) tube alg F ct (sub i) (pg i) closed
    (no _ (sub i) ⟨pg i,fun r l => A (r,l),avoid i⟩)
  obtain ⟨H,op,inc,miss⟩ := buffered (G := G) (R := R) (m := 2*k) (L := L)
    split_open ck (fun i => (PairCompact.projective_compact (pg i)).isClosed)
    cover meet small large closed bad
  exact miss (pers H op inc)
end Endgame

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H1_R1.H2 := by
  intro input tube split_open n d X hX k hk hd c hc sc zc hod nf nb nc old
  by_contra h
  obtain ⟨L,nz,closed,no⟩ := (SmallSeparation.obstruction_iff (j := k) X c).mp h
  obtain ⟨F,ct,P,hit,sm⟩ := input n d X hX k hk hd c hc sc zc hod nf nb nc old L closed nz
  obtain ⟨kx,ck,tail⟩ := cluster_control (P := P) (PairCompact.projective_compact hX.1)
    (fun i => (hit i).1)
  cases k with
  | zero => omega
  | succ k =>
    refine recovery (k := k) (L := L) tube split_open hX.1 closed no F ct kx ck sm ?_
    intro W op inc
    obtain ⟨i,all⟩ := tail W op inc
    obtain ⟨sub,a,ha,za,ne⟩ := hit i
    exact ⟨a,chainIn_mono (subset_inter sub (all i le_rfl)) ha,za,ne⟩

end OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R3
