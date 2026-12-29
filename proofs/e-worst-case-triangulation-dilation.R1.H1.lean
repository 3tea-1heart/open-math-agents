import OMAReductions.R_e_worst_case_triangulation_dilation_R1

-- Step e-worst-case-triangulation-dilation.R1.H1: hypothesis H1 of reduction e-worst-case-triangulation-dilation.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, (regularPolygon n).Nontrivial ∧     ∀ x : Pt, ‖x‖ = 1 → ∃ a ∈ regularPolygon n, dist a x < t


namespace RegularMesh
open Filter Topology OMA.S_e_worst_case_triangulation_dilation
open OMA.R_e_worst_case_triangulation_dilation_R1
open Real

noncomputable def ray (x : ℝ) : Pt := !₂[cos x, sin x]
noncomputable def pt (n : ℕ) (k : ℤ) := ray (k * (2 * π / n))

lemma ray_norm (x : ℝ) : ‖ray x‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [ray,Real.norm_eq_abs, sq_abs,cos_sq_add_sin_sq]

lemma dot (x y : ℝ) : inner ℝ (ray x) (ray y) = cos (y - x) := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [ray,cos_sub]

lemma chord (x y : ℝ) : dist (ray x) (ray y) = 2 * |sin ((y - x) / 2)| := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2 * |sin ((y - x) / 2)|)).mp
  rw [dist_eq_norm,norm_sub_sq_real,ray_norm,ray_norm,dot,mul_pow,sq_abs,sin_sq_eq_half_sub,
    show 2 * ((y-x)/2) = y-x by ring]
  ring

lemma ray_lip (x y : ℝ) : dist (ray x) (ray y) ≤ |y-x| := by
  rw [chord]
  exact (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)

lemma period {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    pt n (a + n * b) = pt n a := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold pt ray
  push_cast
  rw [show ((a:ℝ) + n * b) * (2 * π / n) = a * (2 * π / n) + b * (2 * π) by
    field_simp,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

lemma pt_mem {n : ℕ} (hn : 0 < n) (k : ℤ) : pt n k ∈ regularPolygon n := by
  have h : (0:ℤ) < n := by exact_mod_cast hn
  let j := k % (n:ℤ)
  have hj : 0 ≤ j := Int.emod_nonneg k h.ne'
  have hj' : j < n := Int.emod_lt_of_pos k h
  have hp : pt n k = pt n j := by
    calc
      _ = pt n (j + (n:ℤ) * (k / n)) := congrArg _ (Int.emod_add_mul_ediv k n).symm
      _ = _ := period hn j _
  refine ⟨j.toNat,by omega,?_⟩
  rw [hp]
  have hjr : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj
  unfold pt ray
  rw [hjr,show (j:ℝ) * (2 * π / n) = 2 * π * j / n by ring]

lemma represent {n : ℕ} {x : Pt} (hx : x ∈ regularPolygon n) : ∃ i, x = pt n i := by
  obtain ⟨k,_,rfl⟩ := hx
  refine ⟨k,?_⟩
  unfold pt ray
  push_cast
  rw [show (k:ℝ) * (2 * π / n) = 2 * π * k / n by ring]

lemma polar {x : Pt} (hx : ‖x‖ = 1) : ∃ a, x = ray a := by
  let z : ℂ := ⟨x 0,x 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← hx,EuclideanSpace.norm_eq, Fin.sum_univ_two,Complex.norm_def]
    simp [Complex.normSq_apply,z, sq,Real.norm_eq_abs,abs_mul_abs_self]
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨z.arg,?_⟩
  ext i
  fin_cases i <;> simp [ray,Complex.cos_arg hne,Complex.sin_arg,hz] <;> rfl

theorem cover : H1 := by
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * π / t)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with n h hn
  have hn' : 0 < n := by omega
  have hn'' : (0:ℝ) < n := by positivity
  let q := 2 * π / n
  have hq : 0 < q := by unfold q; positivity
  have hqt : q < t := (div_lt_iff₀ hn'').mpr
    (by rw [mul_comm t]; exact (div_lt_iff₀ ht).mp (hN.trans_le (show (N:ℝ) ≤ n by exact_mod_cast h)))
  constructor
  · refine ⟨pt n 0,pt_mem hn' _,pt n 1,pt_mem hn' _,?_⟩
    apply dist_pos.mp
    unfold pt
    rw [chord]
    simp only [Int.cast_one,one_mul,Int.cast_zero,zero_mul,sub_zero]
    have hq' : q / 2 < π := by
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have : q ≤ π := (div_le_iff₀ hn'').mpr (by nlinarith [pi_pos])
      linarith [pi_pos]
    exact mul_pos two_pos (abs_pos.mpr (sin_pos_of_pos_of_lt_pi (half_pos hq) hq').ne')
  · intro x hx
    obtain ⟨a,rfl⟩ := polar hx
    let k := ⌊a/q⌋
    have hk : (k:ℝ) * q ≤ a := (le_div_iff₀ hq).mp (Int.floor_le _)
    have ha : a < ((k:ℝ) + 1) * q := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one _)
    refine ⟨pt n k,pt_mem hn' _,(ray_lip ((k:ℝ)*q) a).trans_lt ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hk)]
    linarith

end RegularMesh

theorem OMA.solution : OMA.R_e_worst_case_triangulation_dilation_R1.H1 := by
  exact RegularMesh.cover

