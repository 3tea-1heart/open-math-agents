import OMAStatements.S_mo_407293
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_407293

lemma r2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt] <;> norm_num

lemma diracEq {M : Type*} [AddCommGroup M] [Module ℂ M] (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = ((Real.sqrt 2 : ℝ) : ℂ) • (delbarJet d + delbarAdjJet d) := by
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  ext <;> simp [diracJet, delbarJet, delbarAdjJet, cliffordOp, wedgeOp, contractOp, pi01,
    antiHolDeriv, holDeriv, barTheta, stdBasis] <;> match_scalars <;> simp [h0]

lemma comm {V : Type*} [AddCommGroup V] [Module ℂ V] (L : V →ₗ[ℂ] V) (d : Fin 4 → V →ₗ[ℂ] V)
    (h : ∀ j x, d j (L x) = L (d j x)) (a : Fin 2) (x : V) :
    antiHolDeriv d a (L x) = L (antiHolDeriv d a x) ∧ holDeriv d a (L x) = L (holDeriv d a x) := by
  unfold antiHolDeriv holDeriv; split_ifs <;> simp [h]

lemma sq0 {V : Type*} [AddCommGroup V] [Module ℂ V] (W P : Fin 2 → V →ₗ[ℂ] V) (x : V)
    (hW : ∀ x y z, W 0 (W 0 x + W 1 y) + W 1 (W 0 y + W 1 z) = 0)
    (hc : ∀ a b x, P a (W b x) = W b (P a x)) (h : P 0 (P 1 x) = P 1 (P 0 x)) :
    (W 0 ∘ₗ P 0 + W 1 ∘ₗ P 1) ((W 0 ∘ₗ P 0 + W 1 ∘ₗ P 1) x) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add (P _), hc, h]; exact hW _ _ _

end OMA.S_mo_407293

open OMA.S_mo_407293 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_407293.main := by
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  refine ⟨⟨fun α ω η => ?_, fun u v ω => ?_, fun v ω η => ?_, fun v ω h => ?_, fun v ω h => ?_⟩,
    fun M _ _ s ds t dt => ?_, fun M _ _ nab => ?_, fun _ _ _ => ?_⟩
  · simp [hermInner, wedgeOp, contractOp]; ring
  · ext <;> simp [cliffordOp, wedgeOp, contractOp, pi01, euclidInner] <;> field_simp <;> ring_nf <;>
      simp <;> ring
  · simp [hermInner, cliffordOp, wedgeOp, contractOp, pi01]; ring
  · simp [cliffordOp, wedgeOp, contractOp, h]
  · simp [cliffordOp, wedgeOp, contractOp, h, Prod.ext_iff]
  · refine ⟨?_, ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, diracEq _⟩ <;>
      ext <;> simp [*, diracJet, coupledJet, couplingRemainder, pureTensor, cliffordOp, wedgeOp,
        contractOp, pi01, stdBasis, barTheta, antiHolDeriv, holDeriv] <;>
      match_scalars <;> field_simp <;> simp <;> ring
  · intro r f
    refine ⟨fun ω => diracEq _, fun hc h2 h3 ω => ?_⟩
    have hL : ∀ α, IsLinearMap ℂ (wedgeOp α : TwistedSpinor4 M → _) ∧
        IsLinearMap ℂ (contractOp α : TwistedSpinor4 M → _) := fun α => by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intros <;> ext <;> simp [wedgeOp, contractOp] <;> module
    let W a := (hL (barTheta a)).1.mk'
    let K a := (hL (barTheta a)).2.mk'
    let B := W 0 ∘ₗ antiHolDeriv nab 0 + W 1 ∘ₗ antiHolDeriv nab 1
    let A := K 0 ∘ₗ holDeriv nab 0 + K 1 ∘ₗ holDeriv nab 1
    have b : B (B ω) = 0 := sq0 W (antiHolDeriv nab) ω
      (fun x y z => by ext <;> simp [W, wedgeOp, barTheta])
      (fun a b x => (comm _ _ (fun j y => (hc j b y).1) a x).1) (h2 ω)
    have a : A (A ω) = 0 := sq0 K (holDeriv nab) ω
      (fun x y z => by ext <;> simp [K, contractOp, barTheta])
      (fun a b x => (comm _ _ (fun j y => (hc j b y).2) a x).2) (h3 ω)
    have e : ∀ x, diracOp f x = r • (B x + -A x) := fun x => diracEq _
    refine ⟨b, ?_, ?_⟩
    · show -A (-A ω) = 0
      simpa using a
    · rw [e, e]
      show r • (B (r • (B ω + -A ω)) + -A (r • (B ω + -A ω))) = (2 : ℂ) • (B (-A ω) + -A (B ω))
      simp only [map_smul, map_add, map_neg, b, a]
      match_scalars <;> linear_combination -r2sq
  · constructor <;> intro h j <;> linear_combination -h j
