import OMAStatements.S_mo_446170_c2

namespace OMA.P_mo_446170_c2
open Polynomial IntermediateField

noncomputable def pp (E : Subfield ℂ) : E[X] := X ^ 3 + 3 * X ^ 2 - 1

lemma pp_eval (E : Subfield ℂ) (z : ℂ) : aeval z (pp E) = z ^ 3 + 3 * z ^ 2 - 1 := by
  simp [pp, map_ofNat]

lemma pp_deg (E : Subfield ℂ) : (pp E).natDegree = 3 := by
  have : pp E = X ^ 3 + C 3 * X ^ 2 - C 1 := by simp [pp]; rfl
  rw [this]; compute_degree!

lemma pp_monic (E : Subfield ℂ) : (pp E).Monic := by
  have : pp E = X ^ 3 + C 3 * X ^ 2 - C 1 := by simp [pp]; rfl
  rw [this]; monicity!

def Good (t : ℂ) (E : Subfield ℂ) : Prop :=
  (∀ r ∈ E, r ^ 3 + 3 * r ^ 2 - 1 ≠ 0) ∧
    ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, (a + b * t + c * t ^ 2) ^ 2 ≠ t

variable {t : ℂ} (ht : t ^ 3 + 3 * t ^ 2 - 1 = 0)

lemma pp_irr {E : Subfield ℂ} (h : ∀ r ∈ E, r ^ 3 + 3 * r ^ 2 - 1 ≠ 0) : Irreducible (pp E) := by
  rw [(pp_monic E).irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [pp_deg]; norm_num)
    (by rw [pp_deg])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have h1 := (mem_roots'.1 hr).2
  apply h r r.2
  have h2 : aeval (r : ℂ) (pp E) = ((eval r (pp E) : E) : ℂ) := by
    simp [pp, map_ofNat]
    left; rfl
  rw [← pp_eval, h2, h1.eq_zero]; rfl

include ht in
lemma integral (E : Subfield ℂ) : IsIntegral E t := ⟨pp E, pp_monic E, by
  have := pp_eval E t
  rw [ht] at this; exact this⟩

lemma minpoly_eq {E : Subfield ℂ} (h : ∀ r ∈ E, r ^ 3 + 3 * r ^ 2 - 1 ≠ 0) {r : ℂ}
    (hr : r ^ 3 + 3 * r ^ 2 - 1 = 0) : minpoly E r = pp E :=
  (minpoly.eq_of_irreducible_of_monic (pp_irr h) (by rw [pp_eval, hr]) (pp_monic E)).symm

include ht in
lemma coords (E : Subfield ℂ) {y : ℂ} (hy : y ∈ E⟮t⟯) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, y = a + b * t + c * t ^ 2 := by
  have hy' : y ∈ E⟮t⟯.toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (integral ht E).isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, hq⟩ := hy'
  have hq : aeval t q = y := hq
  have h1 : aeval t (q %ₘ pp E) = y := by
    rw [← hq]
    conv_rhs => rw [← modByMonic_add_div q (pp E)]
    rw [map_add, map_mul, pp_eval, ht]; ring
  have h2 : (q %ₘ pp E).natDegree < 3 := by
    have := natDegree_modByMonic_lt q (pp_monic E) (by
      intro h; have := pp_deg E; rw [h] at this; simp at this)
    rwa [pp_deg] at this
  refine ⟨_, ((q %ₘ pp E).coeff 0).2, _, ((q %ₘ pp E).coeff 1).2, _, ((q %ₘ pp E).coeff 2).2, ?_⟩
  rw [← h1, aeval_eq_sum_range' h2]
  simp [Finset.sum_range_succ, Algebra.smul_def]
  rfl

include ht in
lemma notsq {E : Subfield ℂ} (h : Good t E) {y : ℂ} (hy : y ∈ E⟮t⟯) : y ^ 2 ≠ t := by
  obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := coords ht E hy
  exact h.2 a ha b hb c hc

include ht in
lemma step {E : Subfield ℂ} (h : Good t E) {b : ℂ} (hb : b ^ 2 ∈ E) (hbE : b ∉ E) :
    Good t (E⟮b⟯.toSubfield) := by
  have hbi : IsIntegral E b := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    exact isIntegral_algebraMap (R := E) (A := ℂ) (x := ⟨b ^ 2, hb⟩)
  have hmp : minpoly E b = X ^ 2 - C (⟨b ^ 2, hb⟩ : E) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic
    · rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
      intro c hc
      have : (c : ℂ) ^ 2 = b ^ 2 := congrArg Subtype.val hc
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
      · exact hbE (h ▸ c.2)
      · apply hbE
        have : b = -(c : ℂ) := by rw [h]; ring
        rw [this]; exact neg_mem c.2
    · simp
      exact sub_eq_zero.2 rfl
    · exact monic_X_pow_sub_C _ (by norm_num)
  have hfr : Module.finrank E E⟮b⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hbi, hmp, natDegree_X_pow_sub_C]
  have hco : ∀ y ∈ E⟮b⟯, ∃ x ∈ E, ∃ z ∈ E, y = x + z * b := by
    intro y hy
    have hy' : y ∈ E⟮b⟯.toSubalgebra := hy
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hbi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨q, hq⟩ := hy'
    have hq : aeval b q = y := hq
    have h1 : aeval b (q %ₘ minpoly E b) = y := by
      rw [← hq]
      conv_rhs => rw [← modByMonic_add_div q (minpoly E b)]
      rw [map_add, map_mul, minpoly.aeval]; ring
    have h2 : (q %ₘ minpoly E b).natDegree < 2 := by
      have := natDegree_modByMonic_lt q (minpoly.monic hbi) (minpoly.ne_one _ _)
      rwa [show (minpoly E b).natDegree = 2 by rw [hmp, natDegree_X_pow_sub_C]] at this
    refine ⟨_, ((q %ₘ minpoly E b).coeff 0).2, _, ((q %ₘ minpoly E b).coeff 1).2, ?_⟩
    rw [← h1, aeval_eq_sum_range' h2]
    simp [Finset.sum_range_succ, Algebra.smul_def]
    rfl
  have hdeg3 : ∀ r : ℂ, r ^ 3 + 3 * r ^ 2 - 1 = 0 → (minpoly E r).natDegree = 3 := fun r hr => by
    rw [OMA.P_mo_446170_c2.minpoly_eq h.1 hr, pp_deg]
  have : FiniteDimensional E E⟮b⟯ := IntermediateField.adjoin.finiteDimensional hbi
  have : FiniteDimensional E E⟮t⟯ := IntermediateField.adjoin.finiteDimensional (integral ht E)
  have hbt : b ∉ E⟮t⟯ := by
    intro hbt
    have h1 := minpoly.degree_dvd (K := E) (L := E⟮t⟯) (x := ⟨b, hbt⟩) (IsIntegral.of_finite _ _)
    rw [IntermediateField.adjoin.finrank (integral ht E), hdeg3 t ht, IntermediateField.minpoly_eq, hmp,
      natDegree_X_pow_sub_C] at h1
    norm_num at h1
  constructor
  · intro r hr h0
    have h1 := minpoly.degree_dvd (K := E) (L := E⟮b⟯) (x := ⟨r, hr⟩) (IsIntegral.of_finite _ _)
    rw [hfr, IntermediateField.minpoly_eq, hdeg3 r h0] at h1
    norm_num at h1
  · intro a ha c hc d hd h0
    obtain ⟨a0, ha0, a1, ha1, rfl⟩ := hco a ha
    obtain ⟨c0, hc0, c1, hc1, rfl⟩ := hco c hc
    obtain ⟨d0, hd0, d1, hd1, rfl⟩ := hco d hd
    have tm : t ∈ E⟮t⟯ := mem_adjoin_simple_self E t
    have em : ∀ {x}, x ∈ E → x ∈ E⟮t⟯ := fun {x} hx => _root_.algebraMap_mem E⟮t⟯ (⟨x, hx⟩ : E)
    set x := a0 + c0 * t + d0 * t ^ 2 with hx
    set y := a1 + c1 * t + d1 * t ^ 2 with hy
    have hxm : x ∈ E⟮t⟯ := add_mem (add_mem (em ha0) (mul_mem (em hc0) tm))
      (mul_mem (em hd0) (pow_mem tm 2))
    have hym : y ∈ E⟮t⟯ := add_mem (add_mem (em ha1) (mul_mem (em hc1) tm))
      (mul_mem (em hd1) (pow_mem tm 2))
    have h2 : x ^ 2 + b ^ 2 * y ^ 2 + 2 * x * y * b = t := by rw [← h0]; ring
    by_cases hy0 : y = 0
    · exact notsq ht h hxm (by rw [← h2, hy0]; ring)
    by_cases hx0 : x = 0
    · rw [hx0] at h2
      have h3 : t = b ^ 2 * y ^ 2 := by rw [← h2]; ring
      have h4 : (AdjoinSimple.gen E t) = algebraMap E E⟮t⟯ ⟨b ^ 2, hb⟩ * (⟨y, hym⟩ : E⟮t⟯) ^ 2 :=
        Subtype.ext h3
      have h5 := congrArg (Algebra.norm E) h4
      have h6 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis (integral ht E))
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_dim,
        hdeg3 t ht, AdjoinSimple.gen, IntermediateField.minpoly_eq, OMA.P_mo_446170_c2.minpoly_eq h.1 ht] at h6
      rw [AdjoinSimple.gen, h6, map_mul, map_pow, Algebra.norm_algebraMap,
        IntermediateField.adjoin.finrank (integral ht E), hdeg3 t ht] at h5
      set n := Algebra.norm E (⟨y, hym⟩ : E⟮t⟯)
      have h7 : (1 : ℂ) = (b ^ 2) ^ 3 * (n : ℂ) ^ 2 := by
        have := congrArg (Subtype.val) h5
        simp [pp] at this
        rw [← this]; norm_num
      have h8 : (b ^ 3 * n - 1) * (b ^ 3 * n + 1) = 0 := by linear_combination -h7
      have hb0 : b ≠ 0 := fun h => hbE (h ▸ zero_mem E)
      have key : b * (b ^ 2 * n) ∈ E := by
        rcases mul_eq_zero.1 h8 with h | h
        · rw [show b * (b ^ 2 * n) = 1 by linear_combination h]; exact one_mem E
        · rw [show b * (b ^ 2 * n) = -1 by linear_combination h]; exact neg_mem (one_mem E)
      have hne : b ^ 2 * (n : ℂ) ≠ 0 := by
        intro h; apply one_ne_zero (α := ℂ); rw [h7]; linear_combination (b ^ 4 * n) * h
      apply hbE
      rw [← mul_div_cancel_right₀ b hne]
      exact div_mem key (mul_mem hb n.2)
    · apply hbt
      have : b = (t - x ^ 2 - b ^ 2 * y ^ 2) / (2 * x * y) := by
        field_simp; linear_combination h2
      rw [this]
      have h2m : (2 : ℂ) ∈ E⟮t⟯ := ofNat_mem _ 2
      exact div_mem (sub_mem (sub_mem tm (pow_mem hxm 2)) (mul_mem (em hb) (pow_mem hym 2)))
        (mul_mem (mul_mem h2m hxm) hym)

lemma exists_root : ∃ r : ℝ, r < 0 ∧ r ^ 3 + 3 * r ^ 2 - 1 = 0 := by
  have := intermediate_value_Icc' (a := (-1 : ℝ)) (b := 0) (by norm_num)
    (f := fun r => r ^ 3 + 3 * r ^ 2 - 1) (by fun_prop)
  obtain ⟨r, hr, h0⟩ := this (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  refine ⟨r, lt_of_le_of_ne hr.2 ?_, h0⟩
  rintro rfl
  norm_num at h0

lemma base {r : ℝ} (hr : r < 0) : Good (r : ℂ) (algebraMap ℚ ℂ).fieldRange := by
  constructor
  · rintro _ ⟨q, rfl⟩ h
    have h1 : q ^ 3 + 3 * q ^ 2 - 1 = 0 := by
      have : ((q ^ 3 + 3 * q ^ 2 - 1 : ℚ) : ℂ) = 0 := by push_cast; exact h
      exact_mod_cast this
    have h2 : aeval q (X ^ 3 + C 3 * X ^ 2 - C 1 : ℤ[X]) = 0 := by simpa [map_ofNat] using h1
    have hm : (X ^ 3 + C 3 * X ^ 2 - C 1 : ℤ[X]).Monic := by monicity!
    obtain ⟨n, hn⟩ := isInteger_of_is_root_of_monic hm h2
    have hn : (n : ℚ) = q := hn
    rw [← hn] at h1
    have h3 : n ^ 3 + 3 * n ^ 2 - 1 = 0 := by exact_mod_cast h1
    have h4 : n * (n ^ 2 + 3 * n) = 1 := by linear_combination h3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h | h <;> subst h <;> norm_num at h3
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ h
    have h' : ((a + b * r + c * r ^ 2 : ℝ)) ^ 2 = r := by
      have : (((a + b * r + c * r ^ 2 : ℝ) ^ 2 : ℝ) : ℂ) = r := by push_cast; exact h
      exact_mod_cast this
    nlinarith [sq_nonneg (a + b * r + c * r ^ 2 : ℝ)]

theorem exists_field : ∃ (F : Subfield ℂ) (t : ℂ), (∀ a : F, IsSquare a) ∧ IsIntegral F t ∧
    ∀ y ∈ F⟮t⟯, y ^ 2 ≠ t := by
  obtain ⟨r, hr, h0⟩ := exists_root
  have ht : (r : ℂ) ^ 3 + 3 * (r : ℂ) ^ 2 - 1 = 0 := by exact_mod_cast congrArg (Complex.ofReal) h0
  obtain ⟨F, -, hF⟩ := zorn_le_nonempty₀ {E : Subfield ℂ | Good (r : ℂ) E} (by
    intro c hc hch E hE
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    have hm : ∀ {x}, x ∈ sSup c ↔ ∃ s ∈ c, x ∈ s := fun {x} =>
      Subfield.mem_sSup_of_directedOn ⟨E, hE⟩ hch.directedOn
    constructor
    · intro x hx
      obtain ⟨s, hs, hx⟩ := hm.1 hx
      exact (hc hs).1 x hx
    · intro x hx y hy z hz
      obtain ⟨s, hs, hx⟩ := hm.1 hx
      obtain ⟨s', hs', hy⟩ := hm.1 hy
      obtain ⟨s'', hs'', hz⟩ := hm.1 hz
      obtain ⟨u, hu, h1, h2⟩ := hch.directedOn s hs s' hs'
      obtain ⟨v, hv, h3, h4⟩ := hch.directedOn u hu s'' hs''
      exact (hc hv).2 x (h3 (h1 hx)) y (h3 (h2 hy)) z (h4 hz)) _ (base hr)
  refine ⟨F, r, ?_, integral ht F, fun y hy => notsq ht hF.prop hy⟩
  intro a
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : ℂ) (n := 2) (by norm_num)
  have hbF : b ∈ F := by
    by_contra hbF
    have h1 := step ht hF.prop (b := b) (by rw [hb]; exact a.2) hbF
    have h2 : F ≤ F⟮b⟯.toSubfield := fun x hx => _root_.algebraMap_mem F⟮b⟯ (⟨x, hx⟩ : F)
    exact hbF (hF.le_of_ge h1 h2 (mem_adjoin_simple_self F b))
  exact ⟨⟨b, hbF⟩, Subtype.ext (by rw [← hb]; exact pow_two b)⟩

end OMA.P_mo_446170_c2

namespace OMA.P_mo_446170_c2
open OMA.S_mo_446170_c2

section alg
variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The quadratic form (x, y) ↦ s (u (x² - y²)) on K × K. -/
noncomputable def qf (s : K →ₗ[F] F) (u : K) : QuadraticForm F (K × K) :=
  LinearMap.BilinMap.toQuadraticMap
    (LinearMap.mk₂ F (fun a b : K × K => s (u * (a.1 * b.1 - a.2 * b.2)))
      (fun a b c => by rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun r a b => by
        rw [← map_smul]; congr 1
        simp only [Prod.smul_fst, Prod.smul_snd]; simp only [Algebra.smul_def]; ring)
      (fun a b c => by rw [← map_add]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring)
      (fun r a b => by
        rw [← map_smul]; congr 1
        simp only [Prod.smul_fst, Prod.smul_snd]; simp only [Algebra.smul_def]; ring))

lemma qf_apply (s : K →ₗ[F] F) (u : K) (a : K × K) :
    qf s u a = s (u * (a.1 * a.1 - a.2 * a.2)) := rfl

lemma qf_ortho (h2 : (2 : F) ≠ 0) (s : K →ₗ[F] F) (u : K) (a b : K × K) :
    (qf s u).IsOrtho a b ↔ s (u * (a.1 * b.1 - a.2 * b.2)) = 0 := by
  have h : qf s u (a + b) = qf s u a + qf s u b + 2 * s (u * (a.1 * b.1 - a.2 * b.2)) := by
    simp only [qf_apply, two_mul, ← map_add]
    congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring
  rw [QuadraticMap.isOrtho_def, h]
  constructor
  · intro h; simpa [h2] using h
  · intro h; rw [h]; ring

/-- The K-line spanned by a vector, as an F-subspace. -/
def line (F : Type) {K : Type} [Field F] [Field K] [Algebra F K] (v : K × K) :
    Submodule F (K × K) :=
  LinearMap.range ((LinearMap.mulRight F v.1).prod (LinearMap.mulRight F v.2))

lemma mem_line {v w : K × K} : w ∈ line F v ↔ ∃ x : K, (x * v.1, x * v.2) = w := Iff.rfl

variable {s : K →ₗ[F] F} {t : K}

lemma nondeg (hs : s ≠ 0) {x : K} (h : ∀ y, s (x * y) = 0) : x = 0 := by
  by_contra hx
  apply hs
  ext y
  have := h (x⁻¹ * y)
  rwa [← mul_assoc, mul_inv_cancel₀ hx, one_mul] at this

/-- An F-subspace stable under a generator is everything or zero. -/
lemma stable (hgen : Algebra.adjoin F {t} = ⊤) (A : Submodule F K) (hA : ∀ a ∈ A, t * a ∈ A)
    (hne : A ≠ ⊥) : A = ⊤ := by
  have h1 : ∀ x : K, ∀ a ∈ A, x * a ∈ A := by
    intro x
    have hx : x ∈ Algebra.adjoin F {t} := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hA
    | algebraMap r => intro a ha; rw [← Algebra.smul_def]; exact A.smul_mem r ha
    | add y z _ _ hy hz => intro a ha; rw [add_mul]; exact A.add_mem (hy a ha) (hz a ha)
    | mul y z _ _ hy hz => intro a ha; rw [mul_assoc]; exact hy _ (hz a ha)
  obtain ⟨a, ha, ha0⟩ := A.ne_bot_iff.1 hne
  rw [eq_top_iff]
  intro x _
  have := h1 (x * a⁻¹) a ha
  rwa [mul_assoc, inv_mul_cancel₀ ha0, mul_one] at this

lemma indec (h2 : (2 : F) ≠ 0) (hs : s ≠ 0) (hgen : Algebra.adjoin F {t} = ⊤) (v : K × K)
    (hv : v.1 * v.1 - v.2 * v.2 ≠ 0) : Indecomposable (qf s 1) (qf s t) (line F v) := by
  set d := v.1 * v.1 - v.2 * v.2 with hd
  have hv0 : v ≠ 0 := by rintro rfl; simp at hd; exact hv hd
  set f : K →ₗ[F] K × K := (LinearMap.mulRight F v.1).prod (LinearMap.mulRight F v.2) with hf
  have hfa : ∀ x, f x = (x * v.1, x * v.2) := fun x => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [hfa, Prod.mk_eq_zero] at hx
    by_contra hx0
    exact hv0 (Prod.ext ((mul_eq_zero.1 hx.1).resolve_left hx0)
      ((mul_eq_zero.1 hx.2).resolve_left hx0))
  constructor
  · intro h
    have : f 1 ∈ line F v := ⟨1, rfl⟩
    rw [h, Submodule.mem_bot, ← map_zero f] at this
    exact one_ne_zero (hinj this)
  intro B C hBC hdis hort
  have hB : B ≤ LinearMap.range f := le_trans le_sup_left hBC.le
  have hC : C ≤ LinearMap.range f := le_trans le_sup_right hBC.le
  have o1 : ∀ b c, f b ∈ B → f c ∈ C → s (d * (b * c)) = 0 := by
    intro b c hb hc
    have := (qf_ortho h2 s 1 _ _).1 (hort _ hb _ hc).1
    rw [← this]; congr 1; simp only [hfa, hd]; ring
  have o2 : ∀ b c, f b ∈ B → f c ∈ C → s (d * (t * b * c)) = 0 := by
    intro b c hb hc
    have := (qf_ortho h2 s t _ _).1 (hort _ hb _ hc).2
    rw [← this]; congr 1; simp only [hfa, hd]; ring
  have dec : ∀ x, ∃ b c, f b ∈ B ∧ f c ∈ C ∧ x = b + c := by
    intro x
    have : f x ∈ B ⊔ C := hBC ▸ ⟨x, rfl⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 this
    obtain ⟨b, rfl⟩ := hB hy
    obtain ⟨c, rfl⟩ := hC hz
    exact ⟨b, c, hy, hz, hinj (by rw [← hyz, map_add])⟩
  by_cases hB0 : B = ⊥
  · exact Or.inl hB0
  right
  have htop : B.comap f = ⊤ := by
    apply stable hgen
    · intro b hb
      obtain ⟨b', c', hb', hc', h⟩ := dec (t * b)
      have hc0 : d * c' = 0 := by
        apply nondeg hs
        intro y
        obtain ⟨b1, c1, hb1, hc1, rfl⟩ := dec y
        have e1 := o1 b1 c' hb1 hc'
        have e2 := o2 b c1 hb hc1
        have e3 := o1 b' c1 hb' hc1
        have : d * c' * (b1 + c1) = d * (b1 * c') + d * (t * b * c1) - d * (b' * c1) := by
          rw [h]; ring
        rw [this, map_sub, map_add, e1, e2, e3]; simp
      have : c' = 0 := (mul_eq_zero.1 hc0).resolve_left hv
      show f (t * b) ∈ B
      rw [h, this, add_zero]; exact hb'
    · intro h
      apply hB0
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨b, rfl⟩ := hB hy
      have : b ∈ B.comap f := hy
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]; exact zero_mem _
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨c, rfl⟩ := hC hy
  have : c ∈ B.comap f := htop ▸ Submodule.mem_top
  exact hdis.le_bot ⟨this, hy⟩

lemma isDec (h2 : (2 : F) ≠ 0) (hs : s ≠ 0) (hgen : Algebra.adjoin F {t} = ⊤) (u v : K)
    (hv : u * u - v * v ≠ 0) :
    IsDecomposition (qf s 1) (qf s t) ![line F (u, v), line F (v, u)] := by
  have o : ∀ a b : K, ∀ w, (qf s w).IsOrtho (a * u, a * v) (b * v, b * u) := by
    intro a b w
    rw [qf_ortho h2, ← map_zero s]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_isCompl _ (i := 0) (j := 1) (by decide)
      (by ext i; fin_cases i <;> simp)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [Submodule.disjoint_def]
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have hb : ((b * v, b * u) : K × K) = (a * u, a * v) := hb
      rw [Prod.mk.injEq] at hb
      have : a * (u * u - v * v) = 0 := by linear_combination -u * hb.1 + v * hb.2
      have : a = 0 := (mul_eq_zero.1 this).resolve_right hv
      rw [this, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, y⟩ -
      rw [Submodule.mem_sup]
      refine ⟨_, ⟨(x * u - y * v) / (u * u - v * v), rfl⟩, _,
        ⟨(y * u - x * v) / (u * u - v * v), rfl⟩, ?_⟩
      show ((_ * u + _ * v, _ * v + _ * u) : K × K) = _
      ext <;> simp only <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hv] <;> ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨o a b _, o a b _⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨(o b a _).symm, (o b a _).symm⟩
  · intro i
    fin_cases i
    · exact indec h2 hs hgen (u, v) hv
    · exact indec h2 hs hgen (v, u) (fun h => hv (by linear_combination -h))

/-- An isomorphism between two lines gives a square. -/
lemma iso_sq (h2 : (2 : F) ≠ 0) (hs : s ≠ 0) (hgen : Algebra.adjoin F {t} = ⊤) (v w : K × K)
    (hv : v.1 * v.1 - v.2 * v.2 = 1) 
    (h : PairIso (qf s 1) (qf s t) (line F v) (line F w)) :
    ∃ c : K, (w.1 * w.1 - w.2 * w.2) * c ^ 2 = 1 := by
  obtain ⟨e, he⟩ := h
  set d := w.1 * w.1 - w.2 * w.2 with hd
  let g : K →ₗ[F] line F v := LinearMap.rangeRestrict _
  have hg : ∀ x, (g x : K × K) = (x * v.1, x * v.2) := fun x => rfl
  have hex : ∀ x, ∃ y, (y * w.1, y * w.2) = (e (g x) : K × K) := fun x => (e (g x)).2
  choose φ hφ using hex
  have bil : ∀ r x y, r = 1 ∨ r = t → s (r * (d * (φ x * φ y))) = s (r * (x * y)) := by
    intro r x y hr
    have q : ∀ z, qf s r (e z : K × K) = qf s r (z : K × K) := by
      intro z; rcases hr with rfl | rfl
      · exact (he z).1
      · exact (he z).2
    have p1 := q (g x + g y)
    have p2 := q (g x)
    have p3 := q (g y)
    rw [map_add, Submodule.coe_add, Submodule.coe_add] at p1
    simp only [← hφ, hg, qf_apply, Prod.fst_add, Prod.snd_add] at p1 p2 p3
    have p4 : s (r * (d * (φ x * φ y))) + s (r * (d * (φ x * φ y))) =
        s (r * (x * y)) + s (r * (x * y)) := by
      have := congrArg₂ (· - ·) p1 (congrArg₂ (· + ·) p2 p3)
      simp only [← map_add, ← map_sub] at this ⊢
      convert this using 2
      · rw [hd]; ring
      · linear_combination (-2 * r * x * y) * hv
    rw [← two_mul, ← two_mul] at p4
    exact mul_left_cancel₀ h2 p4
  have surj : ∀ z, ∃ y, d * φ y = d * z := by
    intro z
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := e.surjective ⟨(z * w.1, z * w.2), z, rfl⟩
    refine ⟨y, ?_⟩
    have h1 := hφ y
    have h2 : (e (g y) : K × K) = (z * w.1, z * w.2) := congrArg Subtype.val hy
    rw [h2, Prod.mk.injEq] at h1
    rw [hd]; linear_combination w.1 * h1.1 - w.2 * h1.2
  have ht : ∀ x, d * φ (t * x) = t * (d * φ x) := by
    intro x
    rw [← sub_eq_zero]
    apply nondeg hs
    intro z
    have hdz : ∀ z', (d * φ (t * x) - t * (d * φ x)) * z' =
        φ (t * x) * (d * z') - t * φ x * (d * z') := fun z' => by ring
    obtain ⟨y, hy⟩ := surj z
    rw [hdz, ← hy, map_sub]
    have b1 := bil 1 (t * x) y (Or.inl rfl)
    have b2 := bil t x y (Or.inr rfl)
    rw [sub_eq_zero]
    calc s (φ (t * x) * (d * φ y)) = s (1 * (d * (φ (t * x) * φ y))) := by congr 1; ring
      _ = s (t * (x * y)) := by rw [b1]; congr 1; ring
      _ = s (t * φ x * (d * φ y)) := by rw [← b2]; congr 1; ring
  -- additivity and scalar compatibility
  have hadd : ∀ x y, d * φ (x + y) = d * φ x + d * φ y := by
    intro x y
    have h1 := hφ (x + y)
    rw [map_add, map_add, Submodule.coe_add, ← hφ x, ← hφ y, Prod.mk_add_mk, Prod.mk.injEq] at h1
    rw [hd]; linear_combination w.1 * h1.1 - w.2 * h1.2
  have hsm : ∀ (r : F) x, d * φ (algebraMap F K r * x) = algebraMap F K r * (d * φ x) := by
    intro r x
    have h1 := hφ (r • x)
    rw [map_smul, map_smul, Submodule.coe_smul, ← hφ x, Prod.smul_mk, Prod.mk.injEq,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h1
    rw [hd]; linear_combination w.1 * h1.1 - w.2 * h1.2
  have hK : ∀ x y, d * φ (x * y) = x * (d * φ y) := by
    intro x
    have hx : x ∈ Algebra.adjoin F {t} := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact ht
    | algebraMap r => exact hsm r
    | add a b _ _ ha hb => intro y; rw [add_mul, hadd, ha, hb]; ring
    | mul a b _ _ ha hb => intro y; rw [mul_assoc, ha, hb]; ring
  refine ⟨φ 1, ?_⟩
  rw [← sub_eq_zero]
  apply nondeg hs
  intro y
  have b1 := bil 1 1 y (Or.inl rfl)
  have k := hK y 1
  rw [mul_one] at k
  rw [sub_mul, map_sub, sub_eq_zero]
  calc s (d * φ 1 ^ 2 * y) = s (1 * (d * (φ 1 * φ y))) := by
        congr 1; linear_combination (-φ 1) * k
    _ = s (1 * y) := by rw [b1]; congr 1; ring

theorem alg_main [FiniteDimensional F K] (h2 : (2 : F) ≠ 0) (hsq : ∀ a : F, IsSquare a)
    (hgen : Algebra.adjoin F {t} = ⊤) (θ : K) (hθ : ¬ IsSquare θ) :
    ¬ (type_of% @OMA.S_mo_446170_c2.main) := by
  intro H
  obtain ⟨s, hs⟩ : ∃ s : K →ₗ[F] F, s ≠ 0 := by
    obtain ⟨s, hs⟩ := Module.Projective.exists_dual_ne_zero F (one_ne_zero (α := K))
    exact ⟨s, fun h => hs (by rw [h]; rfl)⟩
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap F K)).2 h2
    rwa [map_ofNat] at this
  have hθ0 : θ ≠ 0 := by rintro rfl; exact hθ (IsSquare.zero)
  have e : (θ + 1) / 2 * ((θ + 1) / 2) - (θ - 1) / 2 * ((θ - 1) / 2) = θ := by field_simp; ring
  have D1 := isDec (s := s) (t := t) h2 hs hgen 1 0 (by simp)
  have D2 := isDec (s := s) (t := t) h2 hs hgen ((θ + 1) / 2) ((θ - 1) / 2) (by rw [e]; exact hθ0)
  obtain ⟨j, hj⟩ := (H F h2 hsq (K × K) _ _ 2 2 _ _ D1 D2).1 0
  obtain ⟨i, hi⟩ := hsq (-1)
  have hi' : algebraMap F K i * algebraMap F K i = -1 := by rw [← map_mul, ← hi]; simp
  fin_cases j
  · obtain ⟨c, hc⟩ := iso_sq h2 hs hgen _ _ (by simp) hj
    simp only at hc
    rw [e] at hc
    apply hθ
    have : c ≠ 0 := by rintro rfl; simp at hc
    exact ⟨c⁻¹, by field_simp; linear_combination hc⟩
  · obtain ⟨c, hc⟩ := iso_sq h2 hs hgen _ _ (by simp) hj
    simp only at hc
    have hc' : -θ * c ^ 2 = 1 := by linear_combination hc + c ^ 2 * e
    apply hθ
    have : c ≠ 0 := by rintro rfl; simp at hc'
    refine ⟨algebraMap F K i * c⁻¹, ?_⟩
    field_simp
    linear_combination -hc' - hi'
end alg
end OMA.P_mo_446170_c2

open IntermediateField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446170_c2.main) := by
  obtain ⟨F, t, hsq, hint, hns⟩ := OMA.P_mo_446170_c2.exists_field
  have : FiniteDimensional F F⟮t⟯ := IntermediateField.adjoin.finiteDimensional hint
  refine OMA.P_mo_446170_c2.alg_main (F := F) (K := F⟮t⟯) (t := AdjoinSimple.gen F t)
    two_ne_zero hsq ?_ (AdjoinSimple.gen F t) ?_
  · have := (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  · rintro ⟨y, hy⟩
    apply hns y y.2
    have := congrArg Subtype.val hy
    rw [pow_two]; exact this.symm
