import OMAReductions.R_mo_32785_R1_H2_R1

-- Step mo-32785.R1.H2.R1.H2 of the reduction by @qixingyiguan
-- Credit: @gaogentleman-beep

/- The common kernel of the tests has finite codimension. Push the bidual
vector to this quotient, where it comes from an actual vector of no larger
norm. Lifting that vector costs at most one unit of slack, independently
of the number of tests. Each test factors through the quotient. -/

open NormedSpace
noncomputable section
namespace FiniteTests
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tests (T : Finset (StrongDual ℝ E)) : E →L[ℝ] (↥T → ℝ) :=
  ContinuousLinearMap.pi fun f : ↥T => (f : StrongDual ℝ E)

theorem small (T : Finset (StrongDual ℝ E)) :
    FiniteDimensional ℝ (E ⧸ (tests T).ker) := by
  let e := (tests T).toLinearMap.quotKerEquivRange
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

theorem descend (T : Finset (StrongDual ℝ E)) (f : StrongDual ℝ E) (hf : f ∈ T) :
    ∃ g : StrongDual ℝ (E ⧸ (tests T).ker), g.comp (tests T).ker.mkQL = f := by
  have h : (tests T).ker ≤ f.ker := by
    intro x hx
    change tests T x = 0 at hx
    change f x = 0
    exact congrFun hx ⟨f, hf⟩
  exact ⟨(tests T).ker.liftQL f h, ContinuousLinearMap.ext fun _ => rfl⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem push (b : StrongDual ℝ (StrongDual ℝ E)) (p : E →L[ℝ] F) (hp : ‖p‖ ≤ 1) :
    ∃ c : StrongDual ℝ (StrongDual ℝ F), ‖c‖ ≤ ‖b‖ ∧
      ∀ g : StrongDual ℝ F, c g = b (g.comp p) := by
  let q : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E F ℝ).flip p
  have hq : ‖q‖ ≤ 1 := by
    apply q.opNorm_le_bound zero_le_one
    intro g
    calc
      ‖q g‖ ≤ ‖g‖ * ‖p‖ := g.opNorm_comp_le p
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg g)
      _ = 1 * ‖g‖ := mul_comm _ _
  refine ⟨b.comp q, ?_, fun _ => rfl⟩
  calc
    ‖b.comp q‖ ≤ ‖b‖ * ‖q‖ := b.opNorm_comp_le q
    _ ≤ ‖b‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg b)
    _ = ‖b‖ := mul_one _

theorem realize [FiniteDimensional ℝ F] (c : StrongDual ℝ (StrongDual ℝ F)) :
    ∃ z : F, ‖z‖ ≤ ‖c‖ ∧ ∀ g : StrongDual ℝ F, g z = c g := by
  let e : Module.Dual ℝ F ≃ₗ[ℝ] StrongDual ℝ F := LinearMap.toContinuousLinearMap
  let d : Module.Dual ℝ (Module.Dual ℝ F) := c.toLinearMap.comp e.toLinearMap
  let z := (Module.evalEquiv ℝ F).symm d
  have hz (g : StrongDual ℝ F) : g z = c g := by
    obtain ⟨f, rfl⟩ := e.surjective g
    exact Module.apply_evalEquiv_symm_apply ℝ F f d
  refine ⟨z, norm_le_dual_bound ℝ z (norm_nonneg c) ?_, hz⟩
  intro g
  rw [hz]
  exact c.le_opNorm g

theorem lift_small (S : Submodule ℝ E) [IsClosed (S : Set E)] (z : E ⧸ S) :
    ∃ y : E, ‖y‖ ≤ ‖z‖ + 1 ∧ S.mkQL y = z := by
  obtain ⟨y, hy, hnorm⟩ := Submodule.Quotient.norm_mk_lt z (zero_lt_one : (0 : ℝ) < 1)
  exact ⟨y, hnorm.le, hy⟩

theorem contract (S : Submodule ℝ E) [IsClosed (S : Set E)] :
    ‖S.mkQL‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  exact Submodule.Quotient.norm_mk_le S y

end FiniteTests
end

open FiniteTests

theorem OMA.solution : OMA.R_mo_32785_R1_H2_R1.H2 := by
  intro E _ _ _ b
  refine ⟨‖b‖ + 1, fun T => ?_⟩
  let : IsClosed ((tests T).ker : Set E) := (tests T).isClosed_ker
  let : FiniteDimensional ℝ (E ⧸ (tests T).ker) := small T
  obtain ⟨c, hc, hc'⟩ := push b (tests T).ker.mkQL (contract (tests T).ker)
  obtain ⟨z, hz, hz'⟩ := realize c
  obtain ⟨y, hy, hy'⟩ := lift_small (tests T).ker z
  refine ⟨y, hy.trans (add_le_add_left (hz.trans hc) _), ?_⟩
  intro f hf
  obtain ⟨g, hg⟩ := descend T f hf
  calc
    f y = g ((tests T).ker.mkQL y) := by rw [← hg]; rfl
    _ = g z := by rw [hy']
    _ = c g := hz' g
    _ = b f := (hc' g).trans (congrArg b hg)
