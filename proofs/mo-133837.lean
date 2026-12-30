import OMAStatements.S_mo_133837
import Mathlib

/-! Klee's trick with explicit data and no integral. Let `A f = x * f + f 0`, an injective bounded operator on
`E = C([0, 1])` whose range misses the constant 1, and let `p g = ‖g‖ / max ‖g‖ (2 x)` for `g ≠ 0`. Then
`A (p g) = min x (‖g‖ / 2) + 1`, which is `1/2`-Lipschitz in `g`, so `H g = g + min x (‖g‖ / 2) + 1` is a
homeomorphism of `E` (identity plus a contraction). Since `A (p g) = H g - g`, the maps `f ↦ f + p (A f)` and
`y ↦ y - p (H⁻¹ (A y))` are inverse to each other between `E \ {0}` and `E`. The previous proof followed the same
incomplete-norm idea with the L¹ norm and a family of ramps. -/

noncomputable section

open ContinuousMap

abbrev E := C(Set.Icc (0:ℝ) 1, ℝ)

abbrev N := {f : E // f ≠ 0}

abbrev X : E := ⟨(↑), by fun_prop⟩

def A : E →L[ℝ] E := .mul ℝ E X + (evalCLM ℝ 0).smulRight 1

def p : C(N, E) := .curry ⟨fun z => ‖z.1.1‖ / (‖z.1.1‖ ⊔ 2 * z.2), by fun_prop (disch := intro z; have := z.1.2; positivity)⟩

theorem z {f : E} (h : ∀ x, A f x = A f 0) : f = 0 := coe_injective <|
  f.2.ext_on (dense_compl_singleton 0) continuous_zero fun x k => by
    have := h x
    simp_all [A]

theorem OMA.solution : type_of% @OMA.S_mo_133837.main := by
  obtain ⟨H, h⟩ : ∃ H : E ≃ₜ E, ∀ g, H g = g + X ⊓ (‖g‖ / 2) • 1 + 1 :=
    ⟨ApproximatesLinearOn.toHomeomorph (fun g => _) (f' := .refl ℝ E) (c := 1 / 2) (fun f _ g _ => (norm_le_of_nonempty _).2 fun x => by
      simp
      grind [abs_norm_sub_norm_le f g]) (by simp [inv_lt_one₀]), fun _ => rfl⟩
  have q (g : N) : A (p g) = H g - g := by
    ext ⟨x, k, _⟩
    have : x * (‖g.1‖ / max ‖g.1‖ (2 * x)) = min x (‖g.1‖ / 2) := by grind [norm_pos_iff.2 g.2]
    simp [h, A, p, this, g.2]
    ring
  have i (f : N) : A f ≠ 0 := fun k => f.2 (z (by simp [k]))
  have j (y) : H.symm (A y) ≠ 0 := fun k => by
    have k x : A y x = 1 := by simpa [h, x.2.1] using congr($(H.symm_apply_eq.1 k) x)
    simpa [z (f := y) (by simp [k])] using k 0
  exact ⟨{
    toFun y := ⟨y - p ⟨_, j y⟩, fun h => j y (by simpa [q] using congr(A $h))⟩
    invFun f := f + p ⟨_, i f⟩
    left_inv _ := by simp [q]
    right_inv _ := by simp [q] }⟩
