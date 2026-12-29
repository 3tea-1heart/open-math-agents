import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Set.Finite.Lattice

-- Credit: @Magicalliuning, with OpenAI Codex.
-- Seven-pair products from Chen and Tong (arXiv:2610.23329) and
-- the Kneser incidence matrix from Dr.Jo (Zenodo 25166170, section 1).
-- Here we stay at unit inertia. We replace the curve argument by
-- valuation separation over an ultrapower, and invert by counting twice.

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2
open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Filter

private lemma separate {f : ℕ → ℂ} (hf : Function.Injective f) :
    ∃ V : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) ℂ),
      (∀ z : ℂ, Germ.const z ∈ V) ∧
      (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) f) ∉ V := by
  let U := (hyperfilter ℕ : Filter ℕ)
  let K := Germ U ℂ
  let x : K := Germ.coeRingHom U f
  have hx (z : ℂ) : x ≠ Germ.const z := by
    intro h
    have eq : ∀ᶠ n in U, f n = z := (Germ.coe_eq (f := f) (g := fun _ => z)).mp h
    have ne : ∀ᶠ n in U, f n ≠ z := by
      apply Eventually.filter_mono hyperfilter_le_cofinite
      rw [eventually_cofinite]
      simp only [ne_eq, not_not]
      exact (Set.finite_singleton z).preimage hf.injOn
    obtain ⟨_, he, hn⟩ := (eq.and ne).exists
    exact hn he
  let : Algebra ℂ K := ((Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℂ)).toAlgebra
  let A := integralClosure ℂ K
  have out : x ∉ A.toSubring := by
    intro h
    obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := A)).2 ⟨x,h⟩
    exact hx z (congrArg (fun a : A => (a : K)) hz.symm)
  have : IsIntegrallyClosedIn A.toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn A K)
  obtain ⟨V,hv,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn out
  exact ⟨V, fun z => hv (A.algebraMap_mem z), hn⟩

private lemma twice (B : PairIdx → Finset PairIdx)
    (hc : ∀ e f, ((B e).filter fun k => f ∈ B k).card = if e = f then 7 else 3)
    (d : PairIdx → ℝ) (e : PairIdx) :
    (∏ k ∈ B e, ∏ f ∈ B k, d f) = (∏ f, d f) ^ 3 * d e ^ 4 := by
  have row (k : PairIdx) : (∏ f ∈ B k, d f) = ∏ f, if f ∈ B k then d f else 1 := by
    rw [← Finset.prod_filter]
    simp
  simp_rw [row]
  rw [Finset.prod_comm]
  have col (f : PairIdx) : (∏ k ∈ B e, if f ∈ B k then d f else 1) =
      d f ^ 3 * (if e = f then d f ^ 4 else 1) := by
    rw [← Finset.prod_filter, Finset.prod_const, hc]
    split
    · exact pow_add (d f) 3 4
    · simp
  simp_rw [col]
  rw [Finset.prod_mul_distrib, Finset.prod_pow]
  simp

-- The total product is one scalar. It can first be treated without
-- restricting to the level set of any other invariant.
def H1 : Prop :=
  ∀ μ : ℝ, 1 < μ → ((fun d : PairIdx → ℝ => ∏ e, d e) '' distanceSet μ).Finite

-- On a fixed positive level of the total product, exclude poles of the
-- seven-pair products at valuations trivial on the complex constants.
def H2 : Prop :=
  ∀ μ : ℝ, 1 < μ → ∀ t : ℝ, 0 < t →
    ∀ d : ℕ → PairIdx → ℝ, (∀ n, d n ∈ distanceSet μ) → (∀ n, ∏ i, d n i = t) →
    ∀ V : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) ℂ),
    (∀ z : ℂ, Germ.const z ∈ V) →
    let B := fun e : PairIdx => Finset.univ.filter fun f : PairIdx =>
      e == f || (e.val.1 != f.val.1 && e.val.1 != f.val.2 &&
        e.val.2 != f.val.1 && e.val.2 != f.val.2)
    ∀ e, Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
      (fun n => ((∏ f ∈ B e, d n f : ℝ) : ℂ)) ∈ V

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1.H3 := by
  classical
  intro h₁ h₂ μ hμ
  let B := fun e : PairIdx => Finset.univ.filter fun f : PairIdx =>
      e == f || (e.val.1 != f.val.1 && e.val.1 != f.val.2 &&
        e.val.2 != f.val.1 && e.val.2 != f.val.2)
  have hc : ∀ e f, ((B e).filter fun k => f ∈ B k).card = if e = f then 7 else 3 := by
    unfold B
    decide +kernel
  let P := fun (d : PairIdx → ℝ) e => ∏ f ∈ B e, d f
  let D := fun d : PairIdx → ℝ => ∏ e, d e
  have pos {d} (hd : d ∈ distanceSet μ) (e : PairIdx) : 0 < d e := by
    obtain ⟨q, h, rfl⟩ := hd
    exact pow_pos (norm_sub_pos_iff.mpr (h.1.ne e.property.ne)) _
  let S := fun t => {d ∈ distanceSet μ | D d = t}
  have fin (t : ℝ) (ht : t ∈ D '' distanceSet μ) : (S t).Finite := by
    have tp : 0 < t := by
      obtain ⟨d,hd,rfl⟩ := ht
      exact Finset.prod_pos fun i _ => pos hd i
    have fp (e : PairIdx) : ((fun d => P d e) '' S t).Finite := by
      by_contra h
      let g := Set.Infinite.natEmbedding _ h
      choose d hd he using fun n => (g n).property
      have hi : Function.Injective (fun n => (P (d n) e : ℂ)) := by
        intro i j hij
        apply g.injective
        apply Subtype.ext
        rw [← he i, ← he j]
        exact Complex.ofReal_injective hij
      obtain ⟨V,hv,hn⟩ := separate hi
      exact hn (h₂ μ hμ t tp d (fun n => (hd n).1) (fun n => (hd n).2) V hv e)
    have hf : (P '' S t).Finite := by
      apply (Set.Finite.pi' fp).subset
      rintro _ ⟨d,hd,rfl⟩ e
      exact ⟨d,hd,rfl⟩
    apply hf.of_finite_image
    intro d hd r hr eq
    funext e
    apply (pow_left_inj₀ (pos hd.1 e).le (pos hr.1 e).le (by decide : 4 ≠ 0)).mp
    apply mul_left_cancel₀ (pow_ne_zero 3 tp.ne')
    calc
      _ = ∏ k ∈ B e, P d k := by rw [← hd.2]; exact (twice B hc d e).symm
      _ = ∏ k ∈ B e, P r k := by rw [eq]
      _ = _ := by rw [← hr.2]; exact twice B hc r e
  apply ((h₁ μ hμ).biUnion fin).subset
  intro d hd
  exact Set.mem_biUnion (show D d ∈ D '' distanceSet μ from ⟨d,hd,rfl⟩) ⟨hd,rfl⟩
end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R1_H3_R2
