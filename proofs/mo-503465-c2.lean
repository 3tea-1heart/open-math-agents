import OMAStatements.S_mo_503465_c2

namespace OMA.P_mo_503465_c2

open Matrix
open scoped Kronecker

/-- The arithmetic core. -/
lemma nat_core (a b n m N : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : n = a + b) (hm : n * a + 1 ≤ m)
    (hN : 0 ≤ N) (h : N ^ 2 = (n * m + 2 * n - 4 * a) ^ 2 + 16 * a * b) : False := by
  obtain ⟨X, hX⟩ : ∃ X, X = n * m + 2 * n - 4 * a := ⟨_, rfl⟩
  rw [← hX] at h
  have hn2 : 2 ≤ n := by omega
  have h1 : n * (n * a + 1) + 2 * n - 4 * a ≤ X := by rw [hX]; nlinarith
  have hb' : b = n - a := by omega
  have key : 4 * a * b < X + 1 := by
    subst hb'
    have : 0 < a * ((n - 2) ^ 2 + 4 * a - 8) + 3 * n + 1 := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [← h]; nlinarith
      · have : 0 ≤ (n - 2) ^ 2 + 4 * a - 8 := by nlinarith [sq_nonneg (n - 2)]
        positivity
    nlinarith
  have hab : 1 ≤ a * b := by nlinarith
  have hXpos : 0 < X := by nlinarith
  have hlt : X < N := by
    by_contra hc
    push Not at hc
    nlinarith
  have hpar : N ≠ X + 1 := by
    rintro rfl
    have : 2 * X + 1 = 2 * (8 * (a * b)) := by nlinarith
    omega
  have : X + 2 ≤ N := by omega
  nlinarith

lemma rat_core (a n h g m : ℕ) (q : ℚ) (ha : 1 ≤ a) (han : a < n) (hh : 1 ≤ h) (hg : g = h * m)
    (hm : n * a + 1 ≤ m)
    (hq : q ^ 2 + (4 * h - g) * q + (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)) = 0) : False := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hh0 : (h : ℚ) ≠ 0 := by positivity
  set s : ℚ := n * (2 * q + 4 * h - g) / h with hs
  have hsq : s ^ 2 = (((n * m + 2 * n - 4 * a) ^ 2 + 16 * a * (n - a) : ℤ) : ℚ) := by
    subst hg
    rw [hs]
    push_cast at hq ⊢
    rw [div_pow, div_eq_iff (by positivity)]
    field_simp at hq
    linear_combination 4 * n * hq
  have hint : ∃ N : ℤ, s = N := by
    have : IsIntegral ℤ s := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hsq]; exact isIntegral_algebraMap
    obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
    exact ⟨N, by rw [← hN]; simp⟩
  obtain ⟨N, hN⟩ := hint
  rw [hN] at hsq
  have h2 : N ^ 2 = (n * m + 2 * n - 4 * a : ℤ) ^ 2 + 16 * a * (n - a) := by exact_mod_cast hsq
  refine nat_core a (n - a) n m |N| (by exact_mod_cast ha) (by omega) (by ring)
    (by exact_mod_cast hm) (abs_nonneg _) (by rw [sq_abs, h2])

section
variable {G : Type} [Group G] [Fintype G] {n : ℕ} (R : G →* Matrix (Fin n) (Fin n) ℂ)

lemma schur_avg (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ g, R g * B * R g⁻¹ = ((Fintype.card G : ℂ) / n * B.trace) • 1 := by
  obtain ⟨c, hc⟩ := hS (∑ g, R g * B * R g⁻¹) (by
    intro x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => ?_
    simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
    rw [← map_mul R x⁻¹ x]; simp)
  have ht := congrArg Matrix.trace hc
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∀ g, (R g * B * R g⁻¹).trace = B.trace := fun g => by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul]; simp
  rw [Matrix.trace_sum, Finset.sum_congr rfl fun g _ => h1 g] at ht
  simp at ht
  rw [hc]; congr 1
  field_simp
  linear_combination -ht

lemma coeff_inj (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℂ) (hX : ∀ g, (R g * X).trace = 0) : X = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : ∀ k l i j, ∑ g, R g k l * R g⁻¹ i j
      = (Fintype.card G : ℂ) / n * (if l = i then 1 else 0) * (if k = j then 1 else 0) := by
    intro k l i j
    have := congrFun (congrFun (schur_avg R hS hn (Matrix.single l i 1)) k) j
    rw [Matrix.sum_apply] at this
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
    rw [show (Matrix.single l i (1:ℂ)).trace = if l = i then 1 else 0 by
      split_ifs with h
      · subst h; simp
      · simp [Matrix.trace_single_eq_of_ne _ _ _ h]] at this
    rw [← this]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  ext i j
  have h0 : ∑ g, (R g * X).trace * R g⁻¹ i j = 0 := by simp [hX]
  have h1 : ∑ g, (R g * X).trace * R g⁻¹ i j = ∑ k, ∑ l, X l k * ∑ g, R g k l * R g⁻¹ i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g _ => by ring
  rw [h1] at h0
  simp only [e] at h0
  simp at h0
  simpa [hn.ne'] using h0

lemma sum_all (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hne : ∃ M : Matrix (Fin n) (Fin n) ℂ, ∀ c : ℂ, M ≠ c • 1) : ∑ g, R g = 0 := by
  have hl : ∀ x, R x * ∑ g, R g = ∑ g, R g := fun x => by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun g => by simp
  have hr : ∀ x, (∑ g, R g) * R x = ∑ g, R g := fun x => by
    rw [Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g => by simp
  obtain ⟨c, hc⟩ := hS _ fun x => (hl x).trans (hr x).symm
  by_cases h0 : c = 0
  · rw [hc, h0, zero_smul]
  · exfalso
    obtain ⟨M, hM⟩ := hne
    have h1 : ∀ x, R x = 1 := fun x => by
      have := hl x
      rw [hc, Matrix.mul_smul, Matrix.mul_one] at this
      exact smul_right_injective _ h0 this
    obtain ⟨d, hd⟩ := hS M fun g => by simp [h1]
    exact hM d hd

/-- Fixed vectors: `a * n + 1 ≤ [G : H]`. -/
lemma dim_bound (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (h0 : ∑ g, R g = 0) (H : Subgroup G) (W : Submodule ℂ (Fin n → ℂ))
    (hW : ∀ w ∈ W, ∀ x ∈ H, R x *ᵥ w = w) :
    n * Module.finrank ℂ W + 1 ≤ H.index := by
  classical
  let X : (Fin n → W) → Matrix (Fin n) (Fin n) ℂ := fun w => Matrix.of fun i j => (w j : Fin n → ℂ) i
  have hXx : ∀ w, ∀ x ∈ H, R x * X w = X w := by
    intro w x hx
    ext i j
    have := congrFun (hW (w j) (w j).2 x hx) i
    simpa [X, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  let F : ((Fin n → W) × ℂ) →ₗ[ℂ] (G ⧸ H → ℂ) :=
    { toFun := fun p => Quotient.lift (fun g => (R g * X p.1).trace + p.2) (by
        intro g g' hgg
        have hx : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.mp hgg
        have : R g' * X p.1 = R g * X p.1 := by
          conv_rhs => rw [← hXx p.1 _ hx]
          rw [← Matrix.mul_assoc, ← map_mul]; simp
        simp only [this])
      map_add' := by
        intro p p'
        ext q
        induction q using Quotient.inductionOn with | _ g => ?_
        have : X (p + p').1 = X p.1 + X p'.1 := by ext i j; simp [X]
        simp only [Quotient.lift_mk, Pi.add_apply, this, Matrix.mul_add, Matrix.trace_add, Prod.snd_add]
        ring
      map_smul' := by
        intro c p
        ext q
        induction q using Quotient.inductionOn with | _ g => ?_
        have : X (c • p).1 = c • X p.1 := by ext i j; simp [X]
        simp only [Quotient.lift_mk, Pi.smul_apply, this, Matrix.mul_smul, Matrix.trace_smul,
          Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        ring }
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have h1 : ∀ g, (R g * X p.1).trace + p.2 = 0 := fun g => congrFun hp (QuotientGroup.mk g)
    have h2 : p.2 = 0 := by
      have : ∑ g, ((R g * X p.1).trace + p.2) = 0 := by simp [h1]
      rw [Finset.sum_add_distrib, ← Matrix.trace_sum, ← Finset.sum_mul, h0] at this
      simpa using this
    have h3 := coeff_inj R hS hn (X p.1) fun g => by simpa [h2] using h1 g
    refine Prod.ext ?_ h2
    ext j i
    exact congrFun (congrFun h3 i) j
  have := LinearMap.finrank_le_finrank_of_injective hinj
  have hc : Fintype.card (G ⧸ H) = H.index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  simpa [Module.finrank_prod, Module.finrank_pi_fintype, hc] using this

/-- matrices as vectors indexed by pairs -/
def w (X : Matrix (Fin n) (Fin n) ℂ) : Fin n × Fin n → ℂ := fun p => X p.1 p.2

lemma kron_w (M N X : Matrix (Fin n) (Fin n) ℂ) : (M ⊗ₖ N) *ᵥ w X = w (M * X * Nᵀ) := by
  ext ⟨i, j⟩
  simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma core (hS : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ g, R g * M = M * R g) → ∃ c : ℂ, M = c • 1)
    (hn : 0 < n) (H : Subgroup G) (S : Finset G) (hSm : ∀ g, g ∈ S ↔ g ∉ H)
    (hA : ∀ c : ℂ, ∑ g ∈ S, R g ≠ c • 1) :
    ∃ μ : ℝ, Irrational μ ∧ ∃ X : Matrix (Fin n) (Fin n) ℂ, X ≠ 0 ∧
      (∑ g ∈ S, R g) * X + X * (∑ g ∈ S, R g) + ∑ g ∈ S, R g * X * R g⁻¹ = (μ : ℂ) • X := by
  classical
  have h0 := sum_all R hS ⟨_, hA⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  set U : Finset G := Finset.univ.filter (fun g => g ∈ H) with hU
  have hUm : ∀ g, g ∈ U ↔ g ∈ H := fun g => by simp [hU]
  have hUc : U.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have split : ∀ f : G → Matrix (Fin n) (Fin n) ℂ, ∑ g ∈ S, f g = ∑ g, f g - ∑ g ∈ U, f g := by
    intro f
    have : S = Uᶜ := by ext g; simp [hSm, hUm]
    rw [this, eq_sub_iff_add_eq, Finset.sum_compl_add_sum]
  obtain ⟨h, hh⟩ : ∃ h, h = Nat.card H := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := by rw [hh]; exact Nat.card_pos
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
  set P : Matrix (Fin n) (Fin n) ℂ := (h : ℂ)⁻¹ • ∑ g ∈ U, R g with hP
  have hAP : ∑ g ∈ S, R g = -(h : ℂ) • P := by
    rw [split, h0, hP, smul_smul]; simp [hhc]
  have hlP : ∀ x ∈ H, R x * P = P := by
    intro x hx
    rw [hP, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_equiv (Equiv.mulLeft x) (fun g => ?_) fun g _ => by simp
    simp [hUm, H.mul_mem_cancel_left hx]
  have hrP : ∀ x ∈ H, P * R x = P := by
    intro x hx
    rw [hP, Matrix.smul_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_equiv (Equiv.mulRight x) (fun g => ?_) fun g _ => by simp
    simp [hUm, H.mul_mem_cancel_right hx]
  have hPP : P * P = P := by
    conv_lhs => rw [hP, Matrix.smul_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun g hg => hlP g ((hUm g).1 hg)]
    rw [Finset.sum_const, hUc, ← hh, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hhc,
      one_smul]
  have hid : IsIdempotentElem (Matrix.toLin' P) := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hPP]
  set W := LinearMap.range (Matrix.toLin' P) with hW
  obtain ⟨a, ha⟩ : ∃ a, a = Module.finrank ℂ W := ⟨_, rfl⟩
  have htr : P.trace = a := by
    have := (LinearMap.IsIdempotentElem.isProj_range _ hid).trace
    rw [Matrix.trace_toLin'_eq] at this
    rw [this, ha]
  have hbd := dim_bound R hS hn h0 H W (by
    rintro w ⟨v, rfl⟩ x hx
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hlP x hx])
  rw [← ha] at hbd
  have hPne : ∀ c : ℂ, P ≠ c • 1 := by
    intro c hc
    refine hA (-(h : ℂ) * c) ?_
    rw [hAP, hc, smul_smul]
  have ha1 : 1 ≤ a := by
    by_contra hc
    have : a = 0 := by omega
    rw [this] at ha
    have h1 : W = ⊥ := Submodule.finrank_eq_zero.mp ha.symm
    have h2 : Matrix.toLin' P = 0 := LinearMap.range_eq_bot.mp h1
    exact hPne 0 (by rw [zero_smul]; exact (LinearEquiv.map_eq_zero_iff _).mp h2)
  have han : a < n := by
    by_contra hc
    have hle : Module.finrank ℂ W ≤ n := by simpa using Submodule.finrank_le W
    have h1 : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simp; omega)
    apply hPne 1
    rw [one_smul]
    apply Matrix.toLin'.injective
    ext1 i
    rw [Matrix.toLin'_one]
    ext1
    have : ∀ v, Matrix.toLin' P v = v := fun v => by
      obtain ⟨u, rfl⟩ : v ∈ W := by rw [h1]; trivial
      exact congrFun (congrArg DFunLike.coe hid) u
    simp only [LinearMap.comp_apply, this, LinearMap.id_apply]
  have hg : Fintype.card G = h * H.index := by
    rw [hh, Subgroup.card_mul_index, Nat.card_eq_fintype_card]
  obtain ⟨g, hgg⟩ : ∃ g, g = Fintype.card G := ⟨_, rfl⟩
  have hav : ∀ X : Matrix (Fin n) (Fin n) ℂ, (∀ x ∈ H, R x * X * R x⁻¹ = X) →
      ∑ x ∈ S, R x * X * R x⁻¹ = ((g : ℂ) / n * X.trace) • 1 - (h : ℂ) • X := by
    intro X hX
    rw [split, schur_avg R hS hn, Finset.sum_congr rfl fun x hx => hX x ((hUm x).1 hx),
      Finset.sum_const, hUc, ← hh, ← Nat.cast_smul_eq_nsmul ℂ, hgg]
  have hav1 := hav 1 (fun x _ => by rw [Matrix.mul_one, ← map_mul]; simp)
  have havP := hav P (fun x hx => by rw [hlP x hx, hrP _ (H.inv_mem hx)])
  -- the root
  have hdisc : (0 : ℝ) ≤ (4 * h - g) ^ 2 - 4 * (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)) := by
    have h1 : (a : ℝ) / n ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast han.le
    have h2 : (0 : ℝ) ≤ h * g * (1 - a / n) := by
      have := sub_nonneg.2 h1
      positivity
    nlinarith [sq_nonneg ((g : ℝ) - 2 * h)]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ,
      μ ^ 2 + (4 * h - g) * μ + (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)) = 0 := by
    refine ⟨(-(4 * h - g) + √((4 * h - g) ^ 2
      - 4 * (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)))) / 2, ?_⟩
    have := Real.sq_sqrt hdisc
    linear_combination this / 4
  refine ⟨μ, ?_, -((μ : ℂ) + 3 * h) • 1 + (2 * h : ℂ) • P, ?_, ?_⟩
  · rintro ⟨q, rfl⟩
    refine rat_core a n h g H.index q ha1 han hh1 (hgg.trans hg) hbd ?_
    have h3 : ((q ^ 2 + (4 * h - g) * q + (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)) : ℚ) : ℝ) = 0 := by
      push_cast; exact hμ
    exact_mod_cast h3
  · intro hz
    apply hPne (((μ : ℂ) + 3 * h) / (2 * h))
    have h2 : (2 * h : ℂ) • P = ((μ : ℂ) + 3 * h) • 1 := by
      rw [neg_smul, neg_add_eq_zero] at hz; exact hz.symm
    rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (by simp [hhc]), one_smul]
  · have hμc : (μ : ℂ) ^ 2 + (4 * h - g) * μ
        + (3 * h ^ 2 - 3 * h * g + 2 * h * g * (a / n)) = 0 := by
      have h3 := congrArg (fun x : ℝ => (x : ℂ)) hμ
      push_cast at h3; exact h3
    have hlin : ∑ x ∈ S, R x * (-((μ : ℂ) + 3 * h) • 1 + (2 * h : ℂ) • P) * R x⁻¹
        = -((μ : ℂ) + 3 * h) • ∑ x ∈ S, R x * 1 * R x⁻¹ + (2 * h : ℂ) • ∑ x ∈ S, R x * P * R x⁻¹ := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hlin, hav1, havP, hAP, htr, Matrix.trace_one, Fintype.card_fin, div_mul_cancel₀ _ hn0]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hPP, Matrix.mul_one,
      Matrix.one_mul]
    match_scalars
    · ring
    · linear_combination hμc

end

lemma schur_of_irr {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (h : (OMA.S_mo_503465_c2.toRep ρ).IsIrreducible) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℂ) * M = M * ρ g) : ∃ c : ℂ, M = c • 1 := by
  have hb := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := OMA.S_mo_503465_c2.toRep ρ)).2
  obtain ⟨c, hc⟩ := hb ⟨Matrix.toLin' M, fun g => by
    change Matrix.toLin' M ∘ₗ Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ Matrix.toLin' M
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hM g]⟩
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  have := congrArg (fun f => f.toLinearMap) hc
  simp only at this
  rw [← this, map_smul, Matrix.toLin'_one]
  rfl

end OMA.P_mo_503465_c2

open Matrix OMA.S_mo_503465_c2 OMA.P_mo_503465_c2 in
open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_503465_c2.main := by
  classical
  intro G _ _ H n ρ _ hn hirr hA
  have first : HasIrrationalEigenvalue (total H ρ (sumOutside H (dual ρ))) := by
    let R : G →* Matrix (Fin n) (Fin n) ℂ := (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ
    obtain ⟨μ, hμ, X, hX, h⟩ := core R (schur_of_irr ρ hirr) (by omega) H
      (Finset.univ.filter (fun g : G => g ∉ H)) (by simp) (by
        intro c hc; apply hA c; rw [← hc]; unfold sumOutside; congr!)
    refine ⟨μ, hμ, Module.End.hasEigenvalue_of_hasEigenvector (x := w X) ?_⟩
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, fun h0 => hX (by ext i j; exact congrFun h0 (i, j))⟩
    have hinv : (∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), dual ρ g)ᵀ
        = ∑ g ∈ Finset.univ.filter (fun g : G => g ∉ H), R g := by
      rw [Matrix.transpose_sum]
      exact Finset.sum_equiv (Equiv.inv G) (by simp) (by simp [dual, R])
    have hw : ((μ : ℂ) • w X) = w ((μ : ℂ) • X) := rfl
    rw [Matrix.toLin'_apply, hw, ← h]
    unfold total sumOutside
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec]
    have h3 : ∀ g, ((ρ g : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ dual ρ g) *ᵥ w X = w (R g * X * R g⁻¹) := by
      intro g; rw [kron_w]; rfl
    have h4 : ∀ (s : Finset G) (f : G → Matrix (Fin n) (Fin n) ℂ), ∑ g ∈ s, w (f g) = w (∑ g ∈ s, f g) := by
      intro s f; ext p; simp [w, Matrix.sum_apply]
    have h5 : ∀ A B : Matrix (Fin n) (Fin n) ℂ, w A + w B = w (A + B) := fun _ _ => rfl
    rw [kron_w, kron_w]
    simp only [h3]
    rw [h4, h5, h5, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
    rw [← hinv]
    congr!
    exact hinv.symm
  refine ⟨first, fun hs => ?_⟩
  have : sumOutside H (fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)) = sumOutside H (dual ρ) := by
    rw [← hs.eq]
    unfold sumOutside
    rw [Matrix.transpose_sum]
    exact Finset.sum_equiv (Equiv.inv G) (by simp) (by simp [dual])
  rw [this]; exact first
