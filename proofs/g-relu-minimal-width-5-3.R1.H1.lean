import OMAReductions.R_g_relu_minimal_width_5_3_R1
import Mathlib

-- Step g-relu-minimal-width-5-3.R1.H1: hypothesis H1 of reduction g-relu-minimal-width-5-3.R1
-- Credit: @SultanovIlnur
-- Width-w networks are closed under an affine change of input coordinates (it only changes the
-- first layer) and under scaling of the output (induction on the network). So accuracy 1 on the
-- unit cube gives accuracy ε on any compact set: rescale the set into the cube and f by 1/ε.

namespace OMA.P_g_relu_minimal_width_5_3_R1_H1

open OMA.S_g_relu_minimal_width_5_3

theorem layer_pre {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Vec m) (a c : ℝ) (x : Vec n) :
    layer A b (fun i => x i * a + c) =
      layer (fun j i => A j i * a) (fun j => b j + ∑ i, A j i * c) x := by
  funext j
  simp only [layer]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem net_pre {w n m : ℕ} {g : Vec n → Vec m} (h : Net w g) (a c : ℝ) :
    Net w (fun x => g (fun i => x i * a + c)) := by
  cases h with
  | last A b =>
    have e : (fun x => layer A b (fun i => x i * a + c)) =
        layer (fun j i => A j i * a) (fun j => b j + ∑ i, A j i * c) := by
      funext x
      exact layer_pre A b a c x
    rw [e]
    exact Net.last _ _
  | hidden A b tail hk ht =>
    have e : (fun x => (fun x => tail fun j => max 0 (layer A b x j)) (fun i => x i * a + c)) =
        fun x => tail fun j =>
          max 0 (layer (fun j i => A j i * a) (fun j => b j + ∑ i, A j i * c) x j) := by
      funext x
      simp only [layer_pre]
    rw [e]
    exact Net.hidden _ _ tail hk ht

theorem net_post {w n m : ℕ} {g : Vec n → Vec m} (h : Net w g) (c : ℝ) :
    Net w (fun x j => c * g x j) := by
  induction h with
  | last A b =>
    have e : (fun x j => c * layer A b x j) = layer (fun j i => c * A j i) (fun j => c * b j) := by
      funext x j
      simp only [layer]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [e]
    exact Net.last _ _
  | hidden A b tail hk _ ih =>
    exact Net.hidden A b (fun y j => c * tail y j) hk ih

end OMA.P_g_relu_minimal_width_5_3_R1_H1

open OMA.S_g_relu_minimal_width_5_3 in
theorem OMA.solution : OMA.R_g_relu_minimal_width_5_3_R1.H1 := by
  constructor
  · intro hu f hf
    have hcube : IsCompact (Set.univ.pi fun _ : Fin 5 => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨g, hg, hk⟩ := hu f hf _ hcube 1 one_pos
    refine ⟨g, hg, fun x hx i => hk x ?_ i⟩
    exact Set.mem_univ_pi.mpr fun k => ⟨(hx k).1, (hx k).2⟩
  · intro h f hf K hK ε hε
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec 5)).mp hK.isBounded
    set R : ℝ := max r 0 + 1 with hRdef
    have hR0 : 0 < R := by positivity
    have hR : ∀ x ∈ K, ∀ k, |x k| ≤ R := by
      intro x hx k
      have h1 : ‖x‖ ≤ r := by simpa [dist_zero_right] using hr hx
      have h2 : ‖x k‖ ≤ ‖x‖ := norm_le_pi_norm x k
      rw [Real.norm_eq_abs] at h2
      have : r ≤ R := by rw [hRdef]; linarith [le_max_left r 0]
      linarith
    have h2R : 0 < 2 * R := by positivity
    have hf' : Continuous fun (y : Vec 5) (i : Fin 3) => ε⁻¹ * f (fun k => y k * (2 * R) + -R) i := by
      fun_prop
    obtain ⟨g', hg', hk'⟩ := h _ hf'
    refine ⟨fun x j => ε * g' (fun i => x i * (2 * R)⁻¹ + R * (2 * R)⁻¹) j,
      OMA.P_g_relu_minimal_width_5_3_R1_H1.net_post
        (OMA.P_g_relu_minimal_width_5_3_R1_H1.net_pre hg' _ _) ε, ?_⟩
    intro x hx i
    have hy : ∀ k, 0 ≤ x k * (2 * R)⁻¹ + R * (2 * R)⁻¹ ∧ x k * (2 * R)⁻¹ + R * (2 * R)⁻¹ ≤ 1 := by
      intro k
      have hb := abs_le.mp (hR x hx k)
      have e : x k * (2 * R)⁻¹ + R * (2 * R)⁻¹ = (x k + R) / (2 * R) := by ring
      rw [e]
      exact ⟨div_nonneg (by linarith) h2R.le, (div_le_one h2R).mpr (by linarith)⟩
    have hφ : (fun k => (x k * (2 * R)⁻¹ + R * (2 * R)⁻¹) * (2 * R) + -R) = x := by
      funext k
      field_simp
      ring
    have hlt := hk' _ hy i
    simp only [hφ] at hlt
    have e : ε * g' (fun i => x i * (2 * R)⁻¹ + R * (2 * R)⁻¹) i - f x i =
        ε * (g' (fun i => x i * (2 * R)⁻¹ + R * (2 * R)⁻¹) i - ε⁻¹ * f x i) := by
      field_simp
    show |ε * g' (fun i => x i * (2 * R)⁻¹ + R * (2 * R)⁻¹) i - f x i| < ε
    rw [e, abs_mul, abs_of_pos hε]
    calc ε * |g' (fun i => x i * (2 * R)⁻¹ + R * (2 * R)⁻¹) i - ε⁻¹ * f x i| < ε * 1 :=
          mul_lt_mul_of_pos_left hlt hε
      _ = ε := mul_one ε
