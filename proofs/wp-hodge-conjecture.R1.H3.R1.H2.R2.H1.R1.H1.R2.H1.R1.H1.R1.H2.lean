import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# Exact quadratic coordinates near simple grid fibers

Enumerate every root tuple over every grid point, counting multiplicities.
Use the values of the intermediate arithmetic operations as additional
coordinates. Subtraction at two points makes the product rule exact with
a bilinear remainder. The scalar derivative in each monic equation is
nonzero at its grid roots, so elimination expresses all increments using
the input increment and a bilinear term. Compactness keeps nearby roots
close to a listed center, where the quadratic term can be absorbed.
-/

namespace QuadLift

open Polynomial

lemma rootList {D m : ℕ} (q : Fin m → Fin (D+1)) (c : Fin m → ℂ) :
    ∃ d : Fin (D+1) → ℂ, (∀ i, (d i)^(D+1) = ∑ r, c r * (d i)^(q r).val) ∧
      ∀ z : ℂ, z^(D+1) = ∑ r, c r * z^(q r).val → ∃ i, d i = z := by
  classical
  let p : ℂ[X] := X^(D+1) - ∑ r, C (c r) * X^(q r).val
  have hdeg : p.natDegree = D+1 := by
    have hs : (∑ r, C (c r) * X^(q r).val).natDegree ≤ D :=
      natDegree_sum_le_of_forall_le _ _ fun r _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (q r).isLt)
    have he : (X^(D+1) : ℂ[X]).natDegree = D+1 := natDegree_X_pow _
    exact (natDegree_sub_eq_left_of_natDegree_lt (hs.trans_lt (he.symm ▸ Nat.lt_succ_self D))).trans he
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hdeg
  have hlen : p.roots.toList.length = D+1 := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hdeg]
  have hroot (z : ℂ) :
      z ∈ p.roots.toList ↔ z^(D+1) = ∑ r, c r * z^(q r).val := by
    rw [Multiset.mem_toList, mem_roots hp, IsRoot.def]
    simp [p, eval_finsetSum, sub_eq_zero]
  let e := finCongr hlen.symm
  refine ⟨fun i => p.roots.toList.get (e i), fun i => (hroot _).mp (List.get_mem _ _), ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((hroot z).mpr hz)
  exact ⟨e.symm i, by simpa using hi⟩

end QuadLift

namespace QuadLift

private lemma scalarRootBound {D m : ℕ} (q : Fin m → Fin (D+1)) (u : Fin m → ℂ)
    (z : ℂ) (hz : z^(D+1) = ∑ r, u r * z^(q r).val) :
    ‖z‖ ≤ max 1 (∑ r, ‖u r‖) := by
  rcases le_or_gt ‖z‖ 1 with h | h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans h) D)
  rw [← pow_succ', ← norm_pow, hz, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.le (Nat.le_of_lt_succ (q i).isLt)) (norm_nonneg _)

lemma rootNear {k D m : ℕ} (q : Fin m → Fin (D+1))
    (c : (Fin k → ℂ) → Fin m → ℂ) (hc : Continuous c) (a : Fin k → ℂ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin k → ℂ, ‖w - a‖ ≤ δ → ∀ z : ℂ,
      z^(D+1) = ∑ r, c w r * z^(q r).val →
      ∃ d : ℂ, d^(D+1) = ∑ r, c a r * d^(q r).val ∧ ‖z-d‖ ≤ ε := by
  let mass := fun w => ∑ r, ‖c w r‖
  have hmass : Continuous mass := by
    unfold mass
    fun_prop
  have ha : a ∈ Metric.closedBall a 1 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall a 1).exists_isMaxOn ⟨a, ha⟩ hmass.continuousOn
  let roots : Set ℂ := {d | d^(D+1) = ∑ r, c a r * d^(q r).val}
  let far : Set ℂ := ⋂ d : roots, {z | ε ≤ ‖z - d.val‖}
  have hfar : IsClosed far := by
    refine isClosed_iInter fun d => ?_
    exact isClosed_le continuous_const (by fun_prop)
  let K := Metric.closedBall a 1 ×ˢ (Metric.closedBall (0 : ℂ) (max 1 (mass b)) ∩ far)
  have hK : IsCompact K :=
    (isCompact_closedBall a 1).prod ((isCompact_closedBall _ _).inter_right hfar)
  let E : Set ((Fin k → ℂ) × ℂ) :=
    {p | p.2^(D+1) = ∑ r, c p.1 r * p.2^(q r).val}
  have hE : IsClosed E := by
    unfold E
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hbad : IsClosed (Prod.fst '' (K ∩ E)) :=
    ((hK.inter_right hE).image continuous_fst).isClosed
  have hgood : a ∈ (Prod.fst '' (K ∩ E))ᶜ := by
    rintro ⟨⟨w, z⟩, ⟨hKz, hEz⟩, hw⟩
    change w = a at hw
    subst w
    have hzr : z ∈ roots := hEz
    have hdist : ε ≤ ‖z - z‖ := Set.mem_iInter.mp hKz.2.2 ⟨z, hzr⟩
    simpa using he.not_ge (by simpa using hdist)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hbad.isOpen_compl a hgood
  refine ⟨min 1 (r/2), lt_min zero_lt_one (by positivity), ?_⟩
  intro w hw z hz
  have hw' : w ∈ Metric.closedBall a 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hw.trans (min_le_left _ _)
  have hw'' : w ∈ Metric.ball a r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hw.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
  have hz' : z ∈ Metric.closedBall (0 : ℂ) (max 1 (mass b)) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (scalarRootBound q (c w) z hz).trans (max_le_max le_rfl (hb hw'))
  by_contra h
  apply hball hw''
  refine ⟨(w, z), ⟨⟨hw', hz', ?_⟩, hz⟩, rfl⟩
  refine Set.mem_iInter.mpr fun d => ?_
  show ε ≤ ‖z - d.val‖
  exact le_of_not_gt fun hlt => h ⟨d.val, d.property, hlt.le⟩

end QuadLift

namespace QuadLift

lemma fibers {k n D m : ℕ} (q : Fin m → Fin (D+1))
    (c : (Fin k → ℂ) → Fin n → Fin m → ℂ) (hc : Continuous c)
    (G : (Fin k → Fin 32) → Fin k → ℂ) :
    let J := 32^k * (D+1)^n
    let R := fun (w : Fin k → ℂ) (z : Fin n → ℂ) =>
      ∀ l, z l ^ (D+1) = ∑ i, c w l i * z l ^ (q i).val
    ∃ (g : Fin J → Fin k → Fin 32) (d : Fin J → Fin n → ℂ),
      Function.Surjective g ∧ (∀ j, R (G (g j)) (d j)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w z, R w z →
        ∀ i, ‖w - G (g i)‖ ≤ δ → ∃ j, G (g j) = G (g i) ∧ ‖z - d j‖ ≤ ε := by
  classical
  intro J R
  let e : Fin J ≃ ((Fin k → Fin 32) × (Fin n → Fin (D+1))) :=
    Fintype.equivOfCardEq (by simp [J])
  choose f hf hall using fun i l => rootList q (c (G i) l)
  refine ⟨fun j => (e j).1, fun j l => f (e j).1 l ((e j).2 l), ?_, ?_, ?_⟩
  · intro i
    exact ⟨e.symm (i, fun _ => 0), by simp⟩
  · intro j l
    exact hf (e j).1 l ((e j).2 l)
  intro ε he
  choose ρ hρ hnear using fun i l =>
    rootNear q (fun w => c w l) ((continuous_apply l).comp hc) (G i) he
  let radius : Option ((Fin k → Fin 32) × Fin n) → ℝ
    | none => 1
    | some p => ρ p.1 p.2
  have hpos (t) : 0 < radius t := by
    cases t with
    | none => exact zero_lt_one
    | some p => exact hρ p.1 p.2
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ radius Finset.univ_nonempty
  refine ⟨radius t, hpos t, ?_⟩
  intro w z hz i hi
  have hcoord (l : Fin n) : ∃ s, ‖z l - f (e i).1 l s‖ ≤ ε := by
    have hw : ‖w - G (e i).1‖ ≤ ρ (e i).1 l :=
      hi.trans (ht (some ((e i).1, l)) (Finset.mem_univ _))
    obtain ⟨d, hd, hdist⟩ := hnear (e i).1 l w hw (z l) (hz l)
    obtain ⟨s, hs⟩ := hall (e i).1 l d hd
    exact ⟨s, hs.symm ▸ hdist⟩
  choose s hs using hcoord
  refine ⟨e.symm ((e i).1, s), by simp, ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact (pi_norm_le_iff_of_nonneg he.le).mpr hs

end QuadLift

namespace QuadLift

abbrev Vc (r : ℕ) := Fin r → ℂ
abbrev Pt (k n : ℕ) := Vc k × Vc n
abbrev Bil (r : ℕ) := Vc r →L[ℂ] Vc r →L[ℂ] ℂ

variable {k n r : ℕ}
variable {S T : Set (Pt k n → ℂ)} {l : Fin n} {f g e u : Pt k n → ℂ}

/-- The coordinates include the gates of a finite arithmetic circuit. -/
def Covers (Y : Pt k n → Vc r) (S : Set (Pt k n → ℂ)) : Prop :=
  ∀ f ∈ S, ∃ i, ∀ x, Y x i = f x

/-- A gate increment has linear input and root terms and an exact bilinear remainder. -/
def Step (S : Set (Pt k n → ℂ)) (l : Fin n) (f e : Pt k n → ℂ) : Prop :=
  ∀ (r : ℕ) (Y : Pt k n → Vc r), Covers Y S → ∀ a : Pt k n,
  ∃ (L : Vc k →L[ℂ] ℂ) (B : Bil r), ∀ x : Pt k n,
    f x - f a = L (x.1 - a.1) + e a * (x.2 l - a.2 l) + B (Y x - Y a) (Y x - Y a)

lemma Step.mono (h : Step S l f e) (st : S ⊆ T) : Step T l f e :=
  fun r Y hY => h r Y (fun a ha => hY a (st ha))

def ClosedGates (S : Set (Pt k n → ℂ)) : Prop :=
  S.Finite ∧ ∀ f ∈ S, Continuous f ∧ ∃ l e, Step S l f e

lemma ClosedGates.union (a : ClosedGates S) (b : ClosedGates T) : ClosedGates (S ∪ T) := by
  refine ⟨a.1.union b.1, ?_⟩
  rintro h (hs|ht)
  · obtain ⟨hc,i,d,hh⟩ := a.2 h hs
    exact ⟨hc,i,d,hh.mono Set.subset_union_left⟩
  · obtain ⟨hc,i,d,hh⟩ := b.2 h ht
    exact ⟨hc,i,d,hh.mono Set.subset_union_right⟩

def Built (l : Fin n) (f e : Pt k n → ℂ) : Prop :=
  ∃ S, ClosedGates S ∧ f ∈ S ∧ Step S l f e

lemma build (hs : ClosedGates S) (hc : Continuous f) (hf : Step S l f e) :
    Built l f e := by
  classical
  have sub : S ⊆ insert f S := Set.subset_insert _ _
  refine ⟨insert f S, ⟨hs.1.insert f, ?_⟩, Set.mem_insert _ _, hf.mono sub⟩
  rintro g (rfl|hg)
  · exact ⟨hc, l, e, hf.mono sub⟩
  obtain ⟨cg,i,a,ha⟩ := hs.2 g hg
  exact ⟨cg,i,a,ha.mono sub⟩

lemma emptyGates : ClosedGates (∅ : Set (Pt k n → ℂ)) :=
  ⟨Set.finite_empty, by simp⟩

lemma constGate (l : Fin n) (b : ℂ) : Built (k := k) l (fun _ => b) (fun _ => 0) := by
  apply build emptyGates continuous_const
  intro r Y _ a
  exact ⟨0,0, by simp⟩

lemma inputGate (l : Fin n) (i : Fin k) :
    Built l (fun x : Pt k n => x.1 i) (fun _ => 0) := by
  apply build emptyGates (by fun_prop)
  intro r Y _ a
  exact ⟨ContinuousLinearMap.proj i, 0, by simp⟩

lemma rootGate (l : Fin n) :
    Built l (fun x : Pt k n => x.2 l) (fun _ => 1) := by
  apply build emptyGates (by fun_prop)
  intro r Y _ a
  exact ⟨0,0, by simp⟩

lemma Built.add (a : Built l f e) (b : Built l g u) :
    Built l (fun x => f x + g x) (fun x => e x + u x) := by
  obtain ⟨S,hs,fs,ef⟩ := a
  obtain ⟨T,ht,gt,eg⟩ := b
  apply build (hs.union ht) (((hs.2 f fs).1).add (ht.2 g gt).1)
  intro r Y hY t
  obtain ⟨L,B,h⟩ := ef.mono Set.subset_union_left r Y hY t
  obtain ⟨M,C,i⟩ := eg.mono Set.subset_union_right r Y hY t
  refine ⟨L+M,B+C,fun x => ?_⟩
  simp only [Pi.add_apply]
  rw [add_sub_add_comm, h, i]
  simp only [add_apply]
  ring

lemma Built.mul (a : Built l f e) (b : Built l g u) :
    Built l (fun x => f x * g x) (fun x => g x * e x + f x * u x) := by
  obtain ⟨S,hs,fs,ef⟩ := a
  obtain ⟨T,ht,gt,eg⟩ := b
  apply build (hs.union ht) (((hs.2 f fs).1).mul (ht.2 g gt).1)
  intro r Y hY t
  obtain ⟨L,B,h⟩ := ef.mono Set.subset_union_left r Y hY t
  obtain ⟨M,C,i⟩ := eg.mono Set.subset_union_right r Y hY t
  obtain ⟨p,hp⟩ := hY f (Or.inl fs)
  obtain ⟨q,hq⟩ := hY g (Or.inr gt)
  let P : Vc r →L[ℂ] ℂ := ContinuousLinearMap.proj p
  let Q : Vc r →L[ℂ] ℂ := ContinuousLinearMap.proj q
  refine ⟨g t • L + f t • M, g t • B + f t • C + P.smulRight Q, fun x => ?_⟩
  simp only [Pi.mul_apply]
  rw [show f x * g x - f t * g t =
      g t * (f x - f t) + f t * (g x - g t) + (f x - f t) * (g x - g t) by ring,
      h x, i x]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, P, Q, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, hp, hq]
  rw [h x, i x]
  ring

lemma inputPow (a : Built l f (fun _ => 0)) (d : ℕ) :
    Built l (fun x => f x ^ d) (fun _ => 0) := by
  induction d with
  | zero => simpa using (constGate (k := k) l 1)
  | succ d ih => simpa [pow_succ] using ih.mul a

lemma rootPow (l : Fin n) (d : ℕ) :
    Built l (fun x : Pt k n => x.2 l ^ d) (fun x => (d:ℂ) * x.2 l ^ (d-1)) := by
  induction d with
  | zero => simpa using (constGate (k := k) l 1)
  | succ d ih =>
    rw [show (fun x : Pt k n => ((d+1:ℕ):ℂ) * x.2 l ^ (d+1-1)) =
        (fun x => x.2 l * ((d:ℂ) * x.2 l ^ (d-1)) + x.2 l ^ d * 1) by
          funext x
          cases d with
          | zero => simp
          | succ j => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring]
    simp only [pow_succ]
    exact ih.mul (rootGate l)

lemma inputProduct (l : Fin n) (p : Fin k → ℕ) (s : Finset (Fin k)) :
    Built l (fun x : Pt k n => ∏ i ∈ s, x.1 i ^ p i) (fun _ => 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using (constGate (k := k) l 1)
  | @insert i s hi ih =>
    simpa [Finset.prod_insert hi] using (inputPow (inputGate l i) (p i)).mul ih

lemma sumGates {ι : Type} (s : Finset ι) (F E : ι → Pt k n → ℂ)
    (h : ∀ i, Built l (F i) (E i)) :
    Built l (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, E i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constGate (k := k) l 0)
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

end QuadLift

namespace QuadLift

lemma Built.sub {n k : ℕ} {l : Fin n} {f g e u : Pt k n → ℂ}
    (a : Built l f e) (b : Built l g u) :
    Built l (fun x => f x - g x) (fun x => e x - u x) := by
  simpa only [mul_zero, neg_one_mul, zero_add, sub_eq_add_neg] using
    a.add ((constGate l (-1)).mul b)

lemma polyGates {n k m D : ℕ} (l : Fin n) (q : Fin m → Fin (D+1))
    (p : Fin m → Fin k → ℕ) (b : Fin m → ℂ) :
    Built l (fun x : Pt k n => x.2 l ^ (D+1) -
      ∑ i, (b i * ∏ t, x.1 t ^ p i t) * x.2 l ^ (q i).val)
      (fun x => ((D:ℂ)+1) * x.2 l ^ D -
      ∑ i, (b i * ∏ t, x.1 t ^ p i t) * (q i).val * x.2 l ^ ((q i).val-1)) := by
  apply Built.sub
  · simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      (rootPow (k := k) l (D+1))
  · refine sumGates Finset.univ
      (fun i x => (b i * ∏ t, x.1 t ^ p i t) * x.2 l ^ (q i).val)
      (fun i x => (b i * ∏ t, x.1 t ^ p i t) * (q i).val * x.2 l ^ ((q i).val-1)) ?_
    intro i
    simpa only [mul_zero, zero_add, ← mul_assoc] using
      ((constGate l (b i)).mul (inputProduct l (p i) Finset.univ)).mul (rootPow l (q i).val)

end QuadLift

namespace QuadLift

lemma packGates {k n r : ℕ} (Y : Pt k n → Vc r) (a : Pt k n) (R : Pt k n → Prop)
    (h : ∀ i : Fin r, ∃ (L : Vc k →L[ℂ] ℂ) (B : Bil r), ∀ x : Pt k n, R x →
        Y x i - Y a i = L (x.1 - a.1) + B (Y x - Y a) (Y x - Y a)) :
    ∃ (L : Vc k →L[ℂ] Vc r) (B : Vc r →L[ℂ] Vc r →L[ℂ] Vc r), ∀ x : Pt k n, R x →
      Y x - Y a = L (x.1 - a.1) + B (Y x - Y a) (Y x - Y a) := by
  choose L B eqn using h
  let P : Vc r →ₗ[ℂ] Vc r →L[ℂ] Vc r :=
    { toFun := fun y => ContinuousLinearMap.pi fun i => B i y
      map_add' := by
        intro y z
        apply ContinuousLinearMap.ext
        intro u
        funext i
        simp
      map_smul' := by
        intro c y
        apply ContinuousLinearMap.ext
        intro u
        funext i
        simp }
  refine ⟨ContinuousLinearMap.pi L, P.toContinuousLinearMap, ?_⟩
  intro x hx
  funext i
  exact eqn i x hx

end QuadLift

namespace QuadLift

variable {k n r : ℕ}

lemma together (F E : Fin n → Pt k n → ℂ) (hb : ∀ l, Built l (F l) (E l)) :
    ∃ S : Set (Pt k n → ℂ), ClosedGates S ∧
      (∀ l, Step S l (F l) (E l)) ∧ ∀ l : Fin n, (fun x : Pt k n => x.2 l) ∈ S := by
  classical
  have single (l : Fin n) : ∃ S : Set (Pt k n → ℂ),
      ClosedGates S ∧ Step S l (F l) (E l) ∧ (fun x : Pt k n => x.2 l) ∈ S := by
    obtain ⟨A,hA,_,h⟩ := hb l
    obtain ⟨B,hB,hm,_⟩ := rootGate (k := k) l
    exact ⟨A ∪ B, hA.union hB, h.mono Set.subset_union_left, Or.inr hm⟩
  choose A ha hs hm using single
  refine ⟨⋃ l, A l, ⟨Set.finite_iUnion (fun l => (ha l).1), ?_⟩,
    fun l => (hs l).mono (Set.subset_iUnion A l),
    fun l => Set.mem_iUnion.mpr ⟨l,hm l⟩⟩
  intro f hf
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨hc,l,e,he⟩ := (ha i).2 f hi
  exact ⟨hc,l,e,he.mono (Set.subset_iUnion A i)⟩

/-- Eliminate a root increment using the nonzero derivative of its defining equation. -/
lemma eliminate {S : Set (Pt k n → ℂ)} {l : Fin n} {f e P D : Pt k n → ℂ}
    (hf : Step S l f e) (hp : Step S l P D)
    (Y : Pt k n → Vc r) (cov : Covers Y S)
    (a : Pt k n) (ha : P a = 0) (nz : D a ≠ 0) :
    ∃ (L : Vc k →L[ℂ] ℂ) (B : Bil r), ∀ x : Pt k n, P x = 0 →
      f x - f a = L (x.1 - a.1) + B (Y x - Y a) (Y x - Y a) := by
  obtain ⟨L,B,h⟩ := hf r Y cov a
  obtain ⟨M,C,i⟩ := hp r Y cov a
  refine ⟨L - (e a / D a) • M, B - (e a / D a) • C, fun x hx => ?_⟩
  have t := i x
  rw [hx, ha, sub_zero] at t
  rw [h x]
  simp only [sub_apply, smul_apply, smul_eq_mul]
  field_simp
  linear_combination -e a * t

/-- One collection of coordinates works at all simple centers. -/
lemma makeSystem (F E : Fin n → Pt k n → ℂ) (hb : ∀ l, Built l (F l) (E l)) :
    ∃ (r : ℕ) (Y : Pt k n → Vc r) (h : Fin n → Fin r), Continuous Y ∧
      (∀ l x, Y x (h l) = x.2 l) ∧
      ∀ a : Pt k n, (∀ l, F l a = 0) → (∀ l, E l a ≠ 0) →
      ∃ (L : Vc k →L[ℂ] Vc r) (B : Vc r →L[ℂ] Vc r →L[ℂ] Vc r),
        ∀ x : Pt k n, (∀ l, F l x = 0) →
          Y x - Y a = L (x.1 - a.1) + B (Y x - Y a) (Y x - Y a) := by
  classical
  obtain ⟨S,hs,hf,hm⟩ := together F E hb
  let _ := hs.1.fintype
  let e := Fintype.equivFin S
  let Y : Pt k n → Vc (Fintype.card S) := fun x i => (e.symm i).val x
  have cov : Covers Y S := by
    intro f h
    exact ⟨e ⟨f,h⟩, fun x => by simp [Y]⟩
  choose h hh using fun l => cov _ (hm l)
  refine ⟨_,Y,h,continuous_pi fun i => (hs.2 _ (e.symm i).property).1, hh, ?_⟩
  intro a ha hn
  apply packGates Y a (fun x => ∀ l, F l x = 0)
  intro i
  obtain ⟨l,d,hd⟩ := (hs.2 _ (e.symm i).property).2
  obtain ⟨L,B,hB⟩ := eliminate hd (hf l) Y cov a (ha l) (hn l)
  exact ⟨L,B,fun x hx => hB x (hx l)⟩

end QuadLift

namespace QuadLift

private lemma centerRadius {ι X Z : Type} [Finite ι] [MetricSpace X] [MetricSpace Z]
    (p : ι → X) (Y : X → Z) (hc : Continuous Y) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i x, dist x (p i) ≤ ε → dist (Y x) (Y (p i)) < ρ := by
  have ex (i : ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, dist x (p i) < δ →
      dist (Y x) (Y (p i)) < ρ := by
    obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := p i)) ρ hρ
    exact ⟨δ, hδ, fun _ hx => he hx⟩
  choose δ hδ he using ex
  obtain ⟨M, hM⟩ := (Set.finite_range (fun i => (δ i)⁻¹)).bddAbove
  have pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(max M 1)⁻¹ / 2, by positivity, ?_⟩
  intro i x hx
  have hi : (δ i)⁻¹ ≤ max M 1 := le_trans (hM (Set.mem_range_self i)) (le_max_left _ _)
  have hi' := inv_anti₀ (inv_pos.mpr (hδ i)) hi
  rw [inv_inv] at hi'
  exact he i x (hx.trans_lt ((half_lt_self (inv_pos.mpr pos)).trans_le hi'))

lemma modelBounds {k n r J : ℕ} (a : Fin J → Fin k → ℂ) (d : Fin J → Fin n → ℂ)
    (L : Fin J → (Fin k → ℂ) →L[ℂ] (Fin r → ℂ))
    (B : Fin J → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) →L[ℂ] (Fin r → ℂ))
    (Y : ((Fin k → ℂ) × (Fin n → ℂ)) → (Fin r → ℂ)) (hc : Continuous Y)
    (R : (Fin k → ℂ) → (Fin n → ℂ) → Prop)
    (near : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w z, R w z → ∀ i,
      ‖w - a i‖ ≤ δ → ∃ j, a j = a i ∧ ‖z - d j‖ ≤ ε)
    (eqn : ∀ w z, R w z → ∀ j, let y := Y (w,z) - Y (a j,d j)
      y = L j (w-a j) + B j y y) :
    ∃ U : ℝ, 1 ≤ U ∧ (∀ j, ‖d j‖ ≤ U ∧ ‖L j‖ ≤ U ∧ ‖B j‖ ≤ U) ∧
      ∀ w z, R w z → ∀ i, ‖w - a i‖ ≤ U⁻¹ →
        ∃ j, a j = a i ∧ ‖Y (w,z) - Y (a j,d j)‖ ≤ U * ‖w - a i‖ := by
  obtain ⟨M, hM⟩ :=
    (Set.finite_range (fun j => max ‖d j‖ (max ‖L j‖ ‖B j‖))).bddAbove
  let C := max M 1
  have c1 : 1 ≤ C := le_max_right _ _
  have cp : 0 < C := zero_lt_one.trans_le c1
  have bound (j) : ‖d j‖ ≤ C ∧ ‖L j‖ ≤ C ∧ ‖B j‖ ≤ C := by
    have hj : max ‖d j‖ (max ‖L j‖ ‖B j‖) ≤ C :=
      le_trans (hM (Set.mem_range_self j)) (le_max_left _ _)
    simpa only [max_le_iff] using hj
  obtain ⟨ε, hε, close⟩ := centerRadius (fun j => (a j, d j)) Y hc
    (show 0 < (2 * C)⁻¹ by positivity)
  obtain ⟨δ, hδ, hit⟩ := near ε hε
  let U := max (2 * C) (min ε δ)⁻¹
  have scale : 2 * C ≤ U := le_max_left _ _
  have cu : C ≤ U := (show C ≤ 2 * C by linarith).trans scale
  refine ⟨U, c1.trans cu, fun j =>
    ⟨(bound j).1.trans cu, (bound j).2.1.trans cu, (bound j).2.2.trans cu⟩, ?_⟩
  intro w z hwz i hi
  have rad : U⁻¹ ≤ min ε δ := by
    have hmin : 0 < min ε δ := lt_min hε hδ
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hmin)
      (show (min ε δ)⁻¹ ≤ U from le_max_right _ _)
  obtain ⟨j, ji, hz⟩ := hit w z hwz i (hi.trans (rad.trans (min_le_right _ _)))
  refine ⟨j, ji, ?_⟩
  let y := Y (w,z) - Y (a j, d j)
  have small : ‖y‖ ≤ (2 * C)⁻¹ := by
    rw [show ‖y‖ = dist (Y (w,z)) (Y (a j, d j)) by rw [dist_eq_norm]]
    apply le_of_lt (close j (w,z) ?_)
    rw [Prod.dist_eq]
    exact max_le (by rw [dist_eq_norm, ji]; exact hi.trans (rad.trans (min_le_left _ _)))
      (by rw [dist_eq_norm]; exact hz)
  have half : ‖B j‖ * ‖y‖ ≤ 1 / 2 := by
    refine (mul_le_mul (bound j).2.2 small (norm_nonneg _) cp.le).trans ?_
    exact le_of_eq (by field_simp)
  have e : y = L j (w - a i) + B j y y := by
    rw [← ji]
    exact eqn w z hwz j
  have main : ‖y‖ ≤ C * ‖w - a i‖ + (1 / 2) * ‖y‖ := calc
    _ = ‖L j (w - a i) + B j y y‖ := congrArg norm e
    _ ≤ ‖L j (w - a i)‖ + ‖B j y y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      (((L j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound j).2.1 (norm_nonneg _)))
      (((B j).le_opNorm₂ y y).trans (mul_le_mul_of_nonneg_right half (norm_nonneg _)))
  change ‖y‖ ≤ U * ‖w - a i‖
  exact le_trans (show ‖y‖ ≤ 2 * C * ‖w - a i‖ by linarith)
    (mul_le_mul_of_nonneg_right scale (norm_nonneg _))

end QuadLift

open QuadLift

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro n k D
  let J := 32^k * (D+1)^(n+1)
  refine ⟨J, by unfold J; positivity, ?_⟩
  intro m q p b simple
  let G : (Fin k → Fin 32) → Vc k := fun g t => ((g t).val : ℂ)
  let c : Vc k → Fin (n+1) → Fin m → ℂ :=
    fun w l i => b l i * ∏ t, w t ^ p i t
  have hc : Continuous c := by unfold c; fun_prop
  let R := fun (w : Vc k) (z : Vc (n+1)) =>
    ∀ l, z l ^ (D+1) = ∑ i, c w l i * z l ^ (q i).val
  obtain ⟨g,d,sur,roots,near⟩ := fibers q c hc G
  let a := fun j : Fin J => G (g j)
  let F := fun (l : Fin (n+1)) (x : Pt k (n+1)) =>
    x.2 l ^ (D+1) - ∑ i, c x.1 l i * x.2 l ^ (q i).val
  let E := fun (l : Fin (n+1)) (x : Pt k (n+1)) =>
    ((D:ℂ)+1) * x.2 l ^ D - ∑ i, c x.1 l i * (q i).val * x.2 l ^ ((q i).val-1)
  obtain ⟨r,Y,h,cont,out,sys⟩ := makeSystem F E (fun l => polyGates l q p (b l))
  have nz (j : Fin J) (l : Fin (n+1)) : E l (a j,d j) ≠ 0 :=
    sub_ne_zero.mpr (simple l (g j) (d j l) (roots j l))
  choose L B formula using fun j =>
    sys (a j,d j) (fun l => sub_eq_zero.mpr (roots j l)) (nz j)
  have eqn (w : Vc k) (z : Vc (n+1)) (hz : R w z) (j : Fin J) :
      let y := Y (w,z) - Y (a j,d j)
      y = L j (w-a j) + B j y y :=
    formula j (w,z) fun l => sub_eq_zero.mpr (hz l)
  obtain ⟨U,u,bound,close⟩ := modelBounds a d L B Y cont R near eqn
  refine ⟨U,r,u,d,L,B,h,bound,?_⟩
  intro w z hz grid t ht
  obtain ⟨i,rfl⟩ := sur grid
  obtain ⟨j,hj,hy⟩ := close w z hz i ht
  refine ⟨j,Y (w,z) - Y (a j,d j),hy,?_,?_⟩
  · have e := eqn w z hz j
    change Y (w,z) - Y (a j,d j) = L j (w - a i) + _
    rw [← hj]
    exact e
  · intro l
    rw [Pi.sub_apply, out, out]
    dsimp only
    ring
