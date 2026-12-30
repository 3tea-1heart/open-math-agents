import OMAStatements.S_mo_515388

namespace OMA.S_mo_515388

open Matrix

private def polarization (H : M) (x y z : V) : ℂ :=
  (H *ᵥ z) ⬝ᵥ (x ⨯₃ y)

private theorem recover : Function.Injective polarization := by
  intro A B h
  ext i j
  have hv (x y : V) := congrFun (congrFun (congrFun h x) y) (Pi.single j 1)
  fin_cases i
  · simpa [polarization, mulVec_single_one, vec3_dotProduct, cross_apply] using!
      hv ![0,1,0] ![0,0,1]
  · simpa [polarization, mulVec_single_one, vec3_dotProduct, cross_apply] using!
      hv ![0,0,1] ![1,0,0]
  · simpa [polarization, mulVec_single_one, vec3_dotProduct, cross_apply] using!
      hv ![1,0,0] ![0,1,0]

private theorem pullback (H : M) (x y z : V) :
    polarization H x y z + polarization H y z x + polarization H z x y =
      H.trace * (x ⬝ᵥ (y ⨯₃ z)) := by
  simp only [polarization, trace_fin_three, mulVec, vec3_dotProduct, cross_apply,
    Matrix.cons_val]
  ring

private theorem rotate_form {R : M} (hr : IsRotation R) (H : M) (x y z : V) :
    polarization (R * H * Rᵀ) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) =
      polarization H x y z := by
  have rows (u v w : V) :
      of ![R *ᵥ u, R *ᵥ v, R *ᵥ w] = of ![u,v,w] * Rᵀ := by
    ext i j
    rw [mul_apply_eq_vecMul, vecMul_transpose]
    fin_cases i <;> rfl
  unfold polarization
  rw [← mulVec_mulVec, mulVec_mulVec z Rᵀ R, hr.1, one_mulVec, ← mulVec_mulVec,
    triple_product_eq_det, triple_product_eq_det]
  change (of ![R *ᵥ (H *ᵥ z), R *ᵥ x, R *ᵥ y]).det = (of ![H *ᵥ z, x, y]).det
  rw [rows, det_mul, det_transpose, hr.2.1, mul_one]

private theorem rotate_spin {R H : M} (hr : IsRotation R) (hh : SpinTwo H) :
    SpinTwo (R * H * Rᵀ) := by
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, hh.1, Matrix.mul_assoc]
  · rw [trace_mul_cycle, hr.1, one_mul, hh.2]

private def Equivariant (T : M →ₗ[ℂ] M) : Prop :=
  ∀ R : M, IsRotation R → ∀ H : M, SpinTwo H → T (R * H * Rᵀ) = R * T H * Rᵀ

private theorem coordinates (T : M →ₗ[ℂ] M)
    (ht : ∀ R : M, IsRotation R → ∀ H : M, SpinTwo H → ∀ x y z : V,
      polarization (T (R * H * Rᵀ)) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) =
        polarization (T H) x y z) : Equivariant T := by
  intro R hr H hh
  apply recover
  funext x y z
  have hi : R * Rᵀ = 1 := mul_eq_one_comm.mp hr.1
  have he (u v w : V) := (ht R hr H hh u v w).trans (rotate_form hr (T H) u v w).symm
  simpa only [mulVec_mulVec, hi, one_mulVec] using he (Rᵀ *ᵥ x) (Rᵀ *ᵥ y) (Rᵀ *ᵥ z)

-- 先研究 diag(1,-1,0) 的稳定子，再用它的旋转轨道张成整个自旋二空间。
private def D : M := !![1,0,0; 0,-1,0; 0,0,0]
private def A : M := !![1,0,0; 0,-1,0; 0,0,-1]
private def B : M := !![-1,0,0; 0,1,0; 0,0,-1]
private def P : M := !![0,1,0; 1,0,0; 0,0,-1]
private def C : M := !![0,0,1; 1,0,0; 0,1,0]
private noncomputable def Q : M := !![3/5,-4/5,0; 4/5,3/5,0; 0,0,1]

private theorem spinD : SpinTwo D := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · simp [D, trace_fin_three]

private theorem rotA : IsRotation A := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [A, det_fin_three, Matrix.of_apply, Matrix.cons_val]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]

private theorem rotB : IsRotation B := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [B, det_fin_three, Matrix.of_apply, Matrix.cons_val]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [B]

private theorem rotP : IsRotation P := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [P, det_fin_three, Matrix.of_apply, Matrix.cons_val]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [P]

private theorem rotC : IsRotation C := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [C, det_fin_three, Matrix.of_apply, Matrix.cons_val]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [C]

private theorem rotQ : IsRotation Q := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Q, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  · simp only [Q, det_fin_three, Matrix.of_apply, Matrix.cons_val]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Q, star_div₀]

private theorem stabilizer (X : M) (ha : X = A * X * Aᵀ) (hb : X = B * X * Bᵀ)
    (hp : -X = P * X * Pᵀ) : X = X 0 0 • D := by
  have ea (i j : Fin 3) := congrArg (fun Y : M => Y i j) ha
  have eb (i j : Fin 3) := congrArg (fun Y : M => Y i j) hb
  have ep (i j : Fin 3) := congrArg (fun Y : M => Y i j) hp
  simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply] at ea eb ep
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D]
  · simpa [A, CharZero.eq_neg_self_iff] using ea 0 1
  · simpa [A, CharZero.eq_neg_self_iff] using ea 0 2
  · simpa [A, CharZero.eq_neg_self_iff] using ea 1 0
  · simpa [P] using (ep 0 0).symm
  · simpa [B, CharZero.eq_neg_self_iff] using eb 1 2
  · simpa [A, CharZero.eq_neg_self_iff] using ea 2 0
  · simpa [B, CharZero.eq_neg_self_iff] using eb 2 1
  · simpa [P, CharZero.neg_eq_self_iff] using ep 2 2

private theorem onD {T : M →ₗ[ℂ] M} (ht : Equivariant T) :
    T D = T D 0 0 • D := by
  have da : A * D * Aᵀ = D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        transpose_apply, A, D, Matrix.of_apply, Matrix.cons_val] <;> norm_num
  have db : B * D * Bᵀ = D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three,
        transpose_apply, B, D, Matrix.of_apply, Matrix.cons_val] <;> norm_num
  have dp : P * D * Pᵀ = -D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
        transpose_apply, P, D, Matrix.of_apply, Matrix.cons_val] <;> norm_num
  apply stabilizer
  · simpa only [da] using ht A rotA D spinD
  · simpa only [db] using ht B rotB D spinD
  · simpa only [dp, map_neg] using ht P rotP D spinD

private def D' : M := !![0,0,0; 0,1,0; 0,0,-1]
private def E : M := !![0,1,0; 1,0,0; 0,0,0]
private def E' : M := !![0,0,0; 0,0,1; 0,1,0]
private def E'' : M := !![0,0,1; 0,0,0; 1,0,0]

private theorem cycleD : C * D * Cᵀ = D' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, C, D, D', Matrix.of_apply, Matrix.cons_val] <;> norm_num

private theorem mixD : (7/24 : ℂ) • D + (25/24 : ℂ) • (Q * D * Qᵀ) = E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, Q, D, E, Matrix.of_apply, Matrix.cons_val] <;> norm_num

private theorem cycleE : C * E * Cᵀ = E' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, C, E, E', Matrix.of_apply, Matrix.cons_val] <;> norm_num

private theorem cycleE' : C * E' * Cᵀ = E'' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, C, E', E'', Matrix.of_apply, Matrix.cons_val] <;> norm_num <;> rfl

private theorem expand_spin (H : M) (hh : SpinTwo H) :
    H = H 0 0 • D + (-H 2 2) • D' + H 0 1 • E + H 1 2 • E' + H 0 2 • E'' := by
  have symm (i j : Fin 3) : H j i = H i j := congrArg (fun X : M => X i j) hh.1
  have ht := hh.2
  rw [trace_fin_three] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, D', E, E', E'']
  · exact symm 0 1
  · linear_combination ht
  · exact symm 0 2
  · exact symm 1 2

private theorem scalar {T : M →ₗ[ℂ] M} (ht : Equivariant T) :
    ∃! c : ℂ, ∀ H : M, SpinTwo H → T H = c • H := by
  let c := T D 0 0
  let G := T - c • (LinearMap.id : M →ₗ[ℂ] M)
  have hg : Equivariant G := by
    intro R hr H hh
    simp only [G, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, ht R hr H hh,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have gd : G D = 0 := sub_eq_zero.mpr (onD ht)
  have gd' : G D' = 0 := by
    rw [← cycleD, hg C rotC D spinD, gd, mul_zero, zero_mul]
  have ge : G E = 0 := by
    rw [← mixD, map_add, map_smul, map_smul, hg Q rotQ D spinD, gd]
    simp
  have se : SpinTwo E := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · simp [E, trace_fin_three]
  have ge' : G E' = 0 := by
    rw [← cycleE, hg C rotC E se, ge, mul_zero, zero_mul]
  have se' : SpinTwo E' := cycleE ▸ rotate_spin rotC se
  have ge'' : G E'' = 0 := by
    rw [← cycleE', hg C rotC E' se', ge', mul_zero, zero_mul]
  refine ⟨c, ?_, ?_⟩
  · intro H hh
    have gz : G H = 0 := by
      rw [expand_spin H hh]
      simp only [map_add, map_smul, gd, gd', ge, ge', ge'', smul_zero, add_zero]
    exact sub_eq_zero.mp gz
  · intro b hb
    have h := congrArg (fun X : M => X 0 0) (hb D spinD)
    simpa [c, D] using h.symm

-- 将收缩写成取值于三线性形式的线性映射。
private noncomputable def contract : M →ₗ[ℂ] Tri where
  toFun H := crossProduct.compr₂
    (((dotProductBilin ℂ ℂ).comp (Matrix.mulVecBilin ℂ ℂ H)).flip)
  map_add' H K := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    change polarization (H + K) x y z = polarization H x y z + polarization K x y z
    simp only [polarization, add_mulVec, add_dotProduct]
  map_smul' c H := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
    change polarization (c • H) x y z = c • polarization H x y z
    simp only [polarization, smul_mulVec, smul_dotProduct]

private theorem injective_contract : Function.Injective contract := by
  intro H K h
  apply recover
  funext x y z
  exact congrArg (fun F : Tri => F x y z) h

private theorem alternating (H : M) (x z : V) : contract H x x z = 0 := by
  change (H *ᵥ z) ⬝ᵥ (x ⨯₃ x) = 0
  simp

private def u₀ : V := ![1,0,0]
private def u₁ : V := ![0,1,0]
private def u₂ : V := ![0,0,1]

private theorem expand_vec (x : V) : x = x 0 • u₀ + x 1 • u₁ + x 2 • u₂ := by
  ext i
  fin_cases i <;> simp [u₀, u₁, u₂]

-- 提取三个有向坐标平面上的系数。
private def coeff : Tri →ₗ[ℂ] M where
  toFun F := !![F u₁ u₂ u₀, F u₁ u₂ u₁, F u₁ u₂ u₂;
                F u₂ u₀ u₀, F u₂ u₀ u₁, F u₂ u₀ u₂;
                F u₀ u₁ u₀, F u₀ u₁ u₁, F u₀ u₁ u₂]
  map_add' F G := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' c F := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private theorem coeff_vec (F : Tri) (z : V) :
    coeff F *ᵥ z = ![F u₁ u₂ z, F u₂ u₀ z, F u₀ u₁ z] := by
  have row (x y : V) :
      F x y u₀ * z 0 + F x y u₁ * z 1 + F x y u₂ * z 2 = F x y z := by
    conv_rhs => rw [expand_vec z]
    simp [mul_comm]
  funext i
  fin_cases i <;>
    simp only [coeff, LinearMap.coe_mk, AddHom.coe_mk, mulVec, vec3_dotProduct,
      Matrix.of_apply] <;> apply row

private theorem reconstruct (F : Tri) (hf : ∀ x z : V, F x x z = 0) :
    contract (coeff F) = F := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_
  have skew (a b : V) : F a b z = - F b a z := by
    have h := hf (b + a) z
    simpa [map_add, hf, eq_neg_iff_add_eq_zero] using h
  change (coeff F *ᵥ z) ⬝ᵥ (x ⨯₃ y) = F x y z
  rw [coeff_vec]
  conv_rhs => rw [expand_vec x, expand_vec y]
  simp only [vec3_dotProduct, cross_apply, Matrix.cons_val, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf, skew u₁ u₀,
    skew u₀ u₂, skew u₂ u₁]
  ring

end OMA.S_mo_515388

open OMA.S_mo_515388 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_515388.main := by
  refine ⟨contract, fun _ _ _ _ => rfl, injective_contract, ?_,
    fun _ hr H x y z => rotate_form hr H x y z, pullback, ?_⟩
  · intro F
    constructor
    · rintro ⟨H, rfl⟩
      exact alternating H
    · intro hf
      exact ⟨coeff F, reconstruct F hf⟩
  intro T
  constructor
  · rintro ⟨ha, ht⟩
    let U := coeff.comp T
    have hu (H : M) (hh : SpinTwo H) : contract (U H) = T H :=
      reconstruct (T H) (ha H hh)
    have he : Equivariant U := by
      apply coordinates
      intro R hr H hh x y z
      change contract (U (R * H * Rᵀ)) (R *ᵥ x) (R *ᵥ y) (R *ᵥ z) =
        contract (U H) x y z
      rw [hu _ (rotate_spin hr hh), hu H hh]
      exact ht R hr H hh x y z
    obtain ⟨c, hc, huniq⟩ := scalar he
    refine ⟨c, ?_, ?_⟩
    · intro H hh
      rw [← hu H hh, hc H hh, map_smul]
    · intro b hb
      apply huniq
      intro H hh
      apply injective_contract
      rw [hu H hh, hb H hh, map_smul]
  · rintro ⟨c, hc, _⟩
    constructor
    · intro H hh x z
      rw [hc H hh]
      simp only [LinearMap.smul_apply, alternating, smul_zero]
    · intro R hr H hh x y z
      rw [hc _ (rotate_spin hr hh), hc _ hh]
      simp only [LinearMap.smul_apply]
      exact congrArg (fun a : ℂ => c • a) (rotate_form hr H x y z)
