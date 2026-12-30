import OMAStatements.S_mo_179622

open Matrix ComplexConjugate OMA.S_mo_179622

namespace OMA.S_mo_179622

private lemma diag_unitary {a b : ℂ} (ha : a ∈ unitary ℂ) (hb : b ∈ unitary ℂ) :
    !![a, 0; 0, b] ∈ unitaryGroup (Fin 2) ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  · exact ha.2
  · exact hb.2

private lemma continuous_diag {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => !![a x, 0; 0, b x]) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact ha | exact hb | exact continuous_const

-- 对酉矩阵 g，伴随矩阵等于 det(g) 乘以共轭转置。
private lemma canonical {g : Mat₂} (hg : g ∈ unitaryGroup (Fin 2) ℂ)
    (v : Fin 2 → ℂ) :
    cliff (g *ᵥ v) * !![1, 0; 0, g.det] = g * cliff v := by
  have hadj : g.det • star g = g.adjugate := by
    calc
      _ = (g.adjugate * g) * star g := by rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hg.2, Matrix.mul_one]
  have entry (i j : Fin 2) := congrArg (fun D : Mat₂ => D i j) hadj
  have h00 := entry 0 0
  have h01 := entry 0 1
  have h10 := entry 1 0
  have h11 := entry 1 1
  simp [Matrix.star_apply, Matrix.adjugate_fin_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cliff, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -conj (v 0) * h01 - conj (v 1) * h11
  · linear_combination conj (v 0) * h00 + conj (v 1) * h10

-- 与全部 Clifford 矩阵交换的复矩阵只能是标量矩阵。
private lemma commutant (T : Mat₂) (h : ∀ v, cliff v * T = T * cliff v) :
    T = T 0 0 • (1 : Mat₂) := by
  have h01 := congrArg (fun M : Mat₂ => M 0 1) (h ![Complex.I, 0])
  have h10 := congrArg (fun M : Mat₂ => M 1 0) (h ![Complex.I, 0])
  have hd := congrArg (fun M : Mat₂ => M 1 0) (h ![0, 1])
  simp [cliff, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
  have e01 : T 0 1 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination (1 / 2 : ℂ) * h01
  have e10 : T 1 0 = 0 := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -(1 / 2 : ℂ) * h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10, hd]

-- 消去标准提升后，剩下的两个矩阵相等，且落在上述交换子代数中。
private lemma phase {g A B : Mat₂} (hg : g ∈ unitaryGroup (Fin 2) ℂ)
    (hB : B ∈ unitaryGroup (Fin 2) ℂ)
    (h : ∀ v, cliff (g *ᵥ v) * A = B * cliff v) :
    (star g * B) 0 0 ∈ unitary ℂ ∧ B.det = ((star g * B) 0 0) ^ 2 * g.det := by
  let D : Mat₂ := !![1, 0; 0, g.det]
  have hD : D ∈ unitaryGroup (Fin 2) ℂ :=
    diag_unitary (unitary ℂ).one_mem (det_of_mem_unitary hg)
  have rel (v) : cliff v * (star D * A) = (star g * B) * cliff v := by
    have hc : cliff (g *ᵥ v) * D = g * cliff v := canonical hg v
    calc
      _ = star g * ((g * cliff v) * (star D * A)) := by
        simp only [← Matrix.mul_assoc, hg.1, Matrix.one_mul]
      _ = star g * (cliff (g *ᵥ v) * A) := by
        rw [← hc, Matrix.mul_assoc (cliff _), ← Matrix.mul_assoc D, hD.2, Matrix.one_mul]
      _ = _ := by rw [h v, Matrix.mul_assoc]
  have eq : star D * A = star g * B := by
    have hc : cliff ![1, 0] = 1 := by simp [cliff, Matrix.one_fin_two]
    simpa only [hc, Matrix.one_mul, Matrix.mul_one] using rel ![1, 0]
  have hs := commutant (star g * B) (fun v => by rw [← eq, rel v, eq])
  have hu : star g * B ∈ unitaryGroup (Fin 2) ℂ :=
    (unitaryGroup (Fin 2) ℂ).mul_mem (Unitary.star_mem hg) hB
  constructor
  · have hnorm := hu.2
    rw [hs] at hnorm
    generalize (star g * B) 0 0 = u at hnorm ⊢
    have he := congrArg (fun M : Mat₂ => M 0 0) hnorm
    simp [Matrix.mul_apply, Fin.sum_univ_two] at he
    exact ⟨by rw [mul_comm]; exact he, he⟩
  · have hscale : B = (star g * B) 0 0 • g := by
      calc
        B = g * (star g * B) := by rw [← Matrix.mul_assoc, hg.2, Matrix.one_mul]
        _ = _ := by conv_lhs => rw [hs, Matrix.mul_smul, Matrix.mul_one]
    exact (congrArg Matrix.det hscale).trans (by simp)

private lemma lift_iff {X : Type} [TopologicalSpace X] {g : X → Mat₂}
    (hg : Continuous g) (hu : ∀ x, g x ∈ unitaryGroup (Fin 2) ℂ) (d : X → ℂ) :
    HasSpinCLift g d ↔
      ∃ u : X → ℂ, Continuous u ∧ ∀ x, u x ∈ unitary ℂ ∧ d x = u x ^ 2 * (g x).det := by
  constructor
  · rintro ⟨A, B, _, hB, h⟩
    refine ⟨fun x => (star (g x) * B x) 0 0, (hg.star.mul hB).matrix_elem 0 0, ?_⟩
    intro x
    obtain ⟨_, hb, _, hd, he⟩ := h x
    rw [← hd]
    exact phase (hu x) hb he
  · rintro ⟨u, hc, h⟩
    refine ⟨fun x => u x • !![1, 0; 0, (g x).det], fun x => u x • g x,
      hc.smul (continuous_diag continuous_const hg.matrix_det), hc.smul hg, ?_⟩
    intro x
    have hD := diag_unitary (unitary ℂ).one_mem (det_of_mem_unitary (hu x))
    refine ⟨Unitary.smul_mem_of_mem (h x).1 hD, Unitary.smul_mem_of_mem (h x).1 (hu x),
      ?_, ?_, ?_⟩
    · simp [Matrix.det_fin_two_of, (h x).2, sq, mul_assoc]
    · simp [(h x).2]
    · intro v
      rw [Matrix.mul_smul, Matrix.smul_mul, canonical (hu x)]

private lemma circle_unit (z : Circle) (m : ℤ) : (z : ℂ) ^ m ∈ unitary ℂ := by
  rw [← Circle.coe_zpow]
  have he : (↑(z ^ m) : ℂ) * star (↑(z ^ m) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  exact ⟨by rw [mul_comm]; exact he, he⟩

private lemma circle_cont (m : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ m) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact hc.zpow₀ m fun z => Or.inl z.coe_ne_zero

-- 拉回到二重覆盖后，u(z²) 与 z^l 只差一个固定符号。
private lemma even_of_root (l : ℤ) {u : Circle → ℂ} (hc : Continuous u)
    (hu : ∀ z : Circle, u z ^ 2 = (z : ℂ) ^ l) : Even l := by
  have hf : Continuous (fun z : Circle => u (z ^ 2)) := hc.comp (continuous_pow 2)
  have hs : Set.EqOn ((fun z : Circle => u (z ^ 2)) ^ 2)
      ((fun z : Circle => (z : ℂ) ^ l) ^ 2) Set.univ := by
    intro z _
    simp only [Pi.pow_apply, hu, sq, Circle.coe_mul, mul_zpow]
  have he := isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn
    (circle_cont l).continuousOn hs (fun {z} _ => zpow_ne_zero _ z.coe_ne_zero)
  by_contra ho
  have hneg : (-1 : Circle) ^ 2 = 1 := by
    apply Circle.ext
    simp
  rcases he with h | h <;>
    have hp := h (Set.mem_univ (1 : Circle)) <;>
    have hm := h (Set.mem_univ (-1 : Circle)) <;>
    simp only [hneg, one_pow, Circle.coe_one, Circle.coe_neg, _root_.one_zpow, Pi.neg_apply,
      neg_one_zpow_eq_ite, if_neg ho, neg_neg] at hp hm <;>
    rw [hp] at hm <;> norm_num at hm

private lemma loop_iff (m n k : ℤ) :
    HasSpinCLift (fun z : Circle => !![(z : ℂ) ^ m, 0; 0, (z : ℂ) ^ n])
      (fun z => (z : ℂ) ^ k) ↔ Even (k - (m + n)) := by
  rw [lift_iff (continuous_diag (circle_cont m) (circle_cont n))
    (fun z => diag_unitary (circle_unit z m) (circle_unit z n))]
  have hd (z : Circle) :
      det !![(z : ℂ) ^ m, 0; 0, (z : ℂ) ^ n] = (z : ℂ) ^ (m + n) := by
    simp [Matrix.det_fin_two_of, zpow_add₀ z.coe_ne_zero]
  constructor
  · rintro ⟨u, hc, h⟩
    apply even_of_root _ hc
    intro z
    rw [zpow_sub₀ z.coe_ne_zero, eq_div_iff (zpow_ne_zero _ z.coe_ne_zero), ← hd z]
    exact (h z).2.symm
  · rintro ⟨a, ha⟩
    refine ⟨_, circle_cont a, fun z => ⟨circle_unit z a, ?_⟩⟩
    rw [hd, sq, ← zpow_add₀ z.coe_ne_zero, ← zpow_add₀ z.coe_ne_zero,
      ← ha, sub_add_cancel]

end OMA.S_mo_179622

theorem OMA.solution : type_of% @OMA.S_mo_179622.main := by
  exact ⟨fun _ _ _ hg hu d => lift_iff hg hu d, loop_iff⟩
