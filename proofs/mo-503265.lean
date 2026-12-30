import OMAStatements.S_mo_503265

-- Credit: @t1c1

namespace OMA.P_mo_503265
open OMA.S_mo_503265 Matrix

def v : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

lemma v_in (i k : Fin 4) : ∑ c, v i c * v k c = 4 * (if i = k then 1 else 0) - 1 := by
  decide +revert

lemma v_sm (b : Fin 3) : ∑ j, v j b = 0 := by decide +revert

def stdZ (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun a b => ∑ i, v (σ i) a * v i b

noncomputable def std (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun a b => (stdZ σ a b : ℂ) / 4

lemma std_mul (σ τ : Equiv.Perm (Fin 4)) : std (σ * τ) = std σ * std τ := by
  ext a b
  have h : ∑ c, stdZ σ a c * stdZ τ c b = 4 * stdZ (σ * τ) a b := by
    calc ∑ c, stdZ σ a c * stdZ τ c b
        = ∑ i, ∑ j, v (σ i) a * v j b * ∑ c, v i c * v (τ j) c := by
          simp_rw [stdZ, Finset.sum_mul_sum, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ i, ∑ j, v (σ i) a * v j b * (4 * (if i = τ j then 1 else 0) - 1) := by
          simp_rw [v_in]
      _ = 4 * ∑ j, v (σ (τ j)) a * v j b - ∑ i, v (σ i) a * ∑ j, v j b := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_eq_single (τ j)]
            · simp [mul_comm]
            · intro c _ hc; simp [hc]
            · simp
      _ = 4 * stdZ (σ * τ) a b := by simp [stdZ, v_sm, Equiv.Perm.coe_mul]
  have h' : (∑ c, (stdZ σ a c : ℂ) * (stdZ τ c b : ℂ)) = 4 * (stdZ (σ * τ) a b : ℂ) := by
    exact_mod_cast h
  simp only [std, mul_apply]
  rw [show ∑ c, (stdZ σ a c : ℂ) / 4 * ((stdZ τ c b : ℂ) / 4) =
      (∑ c, (stdZ σ a c : ℂ) * (stdZ τ c b : ℂ)) / 16 by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring, h']; ring

lemma std_star (σ : Equiv.Perm (Fin 4)) : star (std σ) = std σ⁻¹ := by
  ext a b; simp only [star_apply, std, star_div₀, star_intCast, star_ofNat]
  congr 1; exact_mod_cast (by
    simp only [stdZ]; rw [← Equiv.sum_comp σ (fun i => v (σ⁻¹ i) a * v i b)]
    exact Finset.sum_congr rfl fun j _ => by simp [mul_comm] : stdZ σ b a = stdZ σ⁻¹ a b)

lemma std_irr : IsIrrUnitaryRep std := by
  refine ⟨⟨std_mul, fun x => ?_⟩, by norm_num, fun W hW => ?_⟩
  · rw [mem_unitaryGroup_iff, std_star, ← std_mul, mul_inv_cancel]
    ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, v, one_apply, Fin.sum_univ_four]
  · by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    let d1 : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
    let cyc : Equiv.Perm (Fin 4) := ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩
    have hc : ∀ u : Fin 3 → ℂ, std cyc *ᵥ u = ![u 2, u 0, u 1] := fun u => by
      have : std cyc = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [std, stdZ, cyc, v, Fin.sum_univ_four]
      rw [this]; funext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]
    have hd : ∀ u : Fin 3 → ℂ, (2 : ℂ)⁻¹ • (u + std d1 *ᵥ u) = ![u 0, 0, 0] := fun u => by
      have : std d1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [std, stdZ, d1, v, Fin.sum_univ_four]
      rw [this]; funext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, vecHead, vecTail]; ring
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hC : ∀ u ∈ W, (![u 2, u 0, u 1] : Fin 3 → ℂ) ∈ W := fun u hu => hc u ▸ hW cyc u hu
    have w1 := hC w hw; have w2 := hC _ w1
    obtain ⟨u, huW, hu0⟩ : ∃ u ∈ W, u 0 ≠ 0 := by
      by_contra! h
      exact hw0 (funext fun i => by fin_cases i; exact h w hw; exact h _ w2; exact h _ w1)
    have e0 : (![1, 0, 0] : Fin 3 → ℂ) ∈ W := by
      convert W.smul_mem (u 0)⁻¹ (hd u ▸ W.smul_mem _ (W.add_mem huW (hW d1 u huW))) using 1
      funext i; fin_cases i <;> simp [inv_mul_cancel₀ hu0]
    have e1 := hC _ e0; have e2 := hC _ e1
    rw [Submodule.eq_top_iff']; intro z
    convert W.add_mem (W.add_mem (W.smul_mem (z 0) e0) (W.smul_mem (z 1) e1)) (W.smul_mem (z 2) e2) using 1
    funext i; fin_cases i <;> simp

noncomputable def sgnR (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => (Equiv.Perm.sign σ : ℤ)

lemma sgnR_irr : IsIrrUnitaryRep sgnR := by
  refine ⟨⟨fun x y => by ext i j; simp [sgnR, mul_apply, Equiv.Perm.sign_mul], fun x => ?_⟩,
    by norm_num, fun W _ => ?_⟩
  · rw [mem_unitaryGroup_iff]; ext i j; fin_cases i; fin_cases j
    have h : ((Equiv.Perm.sign x : ℤ) : ℂ) * (Equiv.Perm.sign x : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp [sgnR, mul_apply, star_apply, h]
  · by_cases hb : W = ⊥
    · exact Or.inl hb
    right; obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have h0 : w 0 ≠ 0 := fun h => hw0 (funext fun i => by fin_cases i; exact h)
    rw [Submodule.eq_top_iff']; intro u
    convert W.smul_mem (u 0 / w 0) hw using 1
    funext i; fin_cases i; simp [div_mul_cancel₀ _ h0]

def pa : Equiv.Perm (Fin 4) := ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩
def pb : Equiv.Perm (Fin 4) := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩
def supp : Finset (Equiv.Perm (Fin 4)) := {pa, pb, pb⁻¹}
noncomputable def wf (x : Equiv.Perm (Fin 4)) : ℂ := if x ∈ supp then 1 else 0

lemma fhat_eq {ι : Type*} [Fintype ι] (σ : Equiv.Perm (Fin 4) → Matrix ι ι ℂ) :
    fhat wf σ = (24 : ℂ)⁻¹ • ((σ pa)ᴴ + (σ pb)ᴴ + (σ pb⁻¹)ᴴ) := by
  unfold fhat
  rw [show (Fintype.card (Equiv.Perm (Fin 4)) : ℂ) = 24 by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]]
  congr 1; simp only [wf, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, supp, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), add_assoc]

end OMA.P_mo_503265

open OMA.S_mo_503265 OMA.P_mo_503265 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503265.main) := by
  intro h
  have hinv : ∀ x, wf x⁻¹ = wf x := fun x => by
    have hp : pa⁻¹ = pa := Equiv.ext fun i => by fin_cases i <;> rfl
    simp only [wf, show x⁻¹ ∈ supp ↔ x ∈ supp by
      simp only [supp, Finset.mem_insert, Finset.mem_singleton, inv_eq_iff_eq_inv, inv_inv, hp]; tauto]
  have := h 4 wf (fun x => by unfold wf; split_ifs <;> simp) hinv 1 3 sgnR std sgnR_irr std_irr
  have spa : Equiv.Perm.sign pa = -1 := by decide
  have spb : Equiv.Perm.sign pb = 1 := by decide
  have mpa : std pa = !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, pa, v, Fin.sum_univ_four]
  have mpb : std pb = !![0, 1, 0; 0, 0, -1; -1, 0, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [std, stdZ, pb, v, Fin.sum_univ_four]
  have mpbi : std pb⁻¹ = (std pb)ᴴ := (std_star pb).symm
  have h1 : fhat wf sgnR = !![(24 : ℂ)⁻¹] := by
    rw [fhat_eq]; ext i j; fin_cases i; fin_cases j; simp [sgnR, spa, spb]
  have h2 : fhat wf std = (24 : ℂ)⁻¹ • !![1, 1, -1; 1, 0, 0; -1, 0, 0] := by
    rw [fhat_eq, mpbi, mpa, mpb]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  have h3 : fhat wf (fun x => kronecker (sgnR x) (std x)) =
      kronecker !![(1 : ℂ)] ((24 : ℂ)⁻¹ • !![-1, 1, -1; 1, 0, -2; -1, -2, 0]) := by
    rw [fhat_eq]; ext ⟨i1, i2⟩ ⟨j1, j2⟩; fin_cases i1; fin_cases j1
    fin_cases i2 <;> fin_cases j2 <;>
      simp [kronecker, kroneckerMap_apply, conjTranspose_apply, sgnR, spa, spb, mpbi, mpa, mpb] <;> norm_num
  have hk : ((kronecker (fhat wf sgnR) (fhat wf std) *
      fhat wf (fun x => kronecker (sgnR x) (std x))) ^ 2).trace = -7 / 191102976 := by
    rw [h1, h2, h3]; unfold kronecker
    rw [← mul_kronecker_mul, sq, ← mul_kronecker_mul, trace_kronecker]
    simp [trace, Fin.sum_univ_three]; norm_num
  rw [hk] at this; norm_num at this
