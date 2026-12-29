import OMAStatements.S_mo_59886_c2
import Mathlib

namespace OMA.P_mo_59886_c2

open MeasureTheory Filter Topology OMA.S_mo_59886_c2 Polynomial

/-- fibres of a surjective homomorphism have equal size -/
lemma fiber_card {Ω G : Type*} [AddCommGroup Ω] [Fintype Ω] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (L : Ω →+ G) (hL : Function.Surjective L) (c : G) :
    (Finset.univ.filter (fun w => L w = c)).card * Fintype.card G = Fintype.card Ω := by
  classical
  have h1 : ∀ d : G, (Finset.univ.filter (fun w => L w = d)).card
      = (Finset.univ.filter (fun w => L w = c)).card := by
    intro d
    obtain ⟨a, ha⟩ := hL (c - d)
    refine Finset.card_bij (fun w _ => w + a) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [map_add, hw, ha]; abel
    · intro x _ y _ h
      exact add_right_cancel h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w - a, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [map_sub, hw, ha]; abel
  have h2 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Ω))
    (t := (Finset.univ : Finset G)) (f := L) (fun _ _ => by simp)
  rw [Finset.sum_congr rfl (fun d _ => h1 d)] at h2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  rw [h2]; ring

/-- law of `X` when the sample space is uniform -/
noncomputable def law {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ} (X : Ω → Fin n → Bool) :
    Measure (Fin n → Bool) :=
  ((PMF.uniformOfFintype Ω).map X).toMeasure

instance {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ} (X : Ω → Fin n → Bool) :
    IsProbabilityMeasure (law X) := by
  unfold law; infer_instance

lemma law_real {Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ} (X : Ω → Fin n → Bool)
    (A : Set (Fin n → Bool)) [DecidablePred (fun w => X w ∈ A)] :
    (law X).real A = ((Finset.univ.filter (fun w => X w ∈ A)).card : ℝ) / Fintype.card Ω := by
  classical
  let _ : MeasurableSpace Ω := ⊤
  have hX : Measurable X := fun _ _ => trivial
  have hA : MeasurableSet A := A.toFinite.measurableSet
  unfold law Measure.real
  rw [PMF.toMeasure_map_apply X _ A hX hA,
    PMF.toMeasure_uniformOfFintype_apply _ (hX hA), ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  congr 1
  ext w
  simp

/-- bits from a homomorphism into `(ZMod 2)ⁿ` -/
def bits {Ω : Type*} [AddCommGroup Ω] {n : ℕ} (L : Ω →+ (Fin n → ZMod 2)) (w : Ω) :
    Fin n → Bool := fun j => decide (L w j = 1)

lemma zmod2 (a : ZMod 2) (b : Bool) : decide (a = 1) = b ↔ a = if b then 1 else 0 := by
  revert a b; decide

lemma kwise {Ω : Type*} [AddCommGroup Ω] [Fintype Ω] {n k : ℕ} (L : Ω →+ (Fin n → ZMod 2))
    (hL : ∀ S : Finset (Fin n), S.card ≤ k → ∀ c : Fin n → ZMod 2, ∃ w, ∀ j ∈ S, L w j = c j) :
    KWiseIndependent k (law (bits L)) := by
  classical
  intro S b hS
  rw [law_real]
  let R : Ω →+ (S → ZMod 2) :=
    { toFun := fun w j => L w j
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp }
  have hR : Function.Surjective R := by
    intro c
    obtain ⟨w, hw⟩ := hL S hS (fun j => if h : j ∈ S then c ⟨j, h⟩ else 0)
    refine ⟨w, ?_⟩
    ext j
    have := hw j j.2
    simp only [j.2, dite_true] at this
    exact this
  have h := fiber_card R hR (fun j => if b (j : Fin n) then (1 : ZMod 2) else 0)
  have he : (Finset.univ.filter (fun w => bits L w ∈ {x : Fin n → Bool | ∀ i ∈ S, x i = b i}))
      = Finset.univ.filter (fun w => R w = fun j : S => if b (j : Fin n) then (1 : ZMod 2) else 0) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, bits, zmod2,
      funext_iff, Subtype.forall]
    rfl
  rw [he]
  have hc : Fintype.card (S → ZMod 2) = 2 ^ S.card := by simp [ZMod.card]
  rw [hc] at h
  have hpos : 0 < Fintype.card Ω := Fintype.card_pos
  rw [← h] at hpos ⊢
  have h0 := pos_of_mul_pos_left hpos (Nat.zero_le _)
  generalize (Finset.univ.filter (fun w => R w = fun j : S =>
    if b (j : Fin n) then (1 : ZMod 2) else 0)).card = m at h0 ⊢
  have h0' : (0 : ℝ) < m := by exact_mod_cast h0
  push_cast
  field_simp
  rw [← mul_pow]; norm_num

/-- sign vector of `b` -/
noncomputable def sgn {n : ℕ} (b : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (if b i then (1 : ℝ) else -1) / √n)

lemma sgn_norm {n : ℕ} (b : Fin n → Bool) : ‖sgn b‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, one_pow]
  refine ⟨zero_le_one, ?_⟩
  have : ∀ i, ‖(sgn b) i‖ ^ 2 = 1 / n := by
    intro i
    simp only [sgn, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have : (0 : ℝ) < n := by exact_mod_cast h
    field_simp; exact le_refl _

noncomputable def aff {n : ℕ} (b : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (sgn b) (x - pt b)

lemma aff_pt {n : ℕ} (b x : Fin n → Bool) :
    aff b (pt x) = - ((Finset.univ.filter (fun i => x i ≠ b i)).card : ℝ) / √n := by
  unfold aff
  rw [PiLp.inner_apply, Finset.card_filter]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sgn, pt, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  cases x i <;> cases b i <;> simp <;> ring

noncomputable def FF {n : ℕ} (B : Finset (Fin n → Bool)) (hB : B.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := B.sup' hB (fun b => aff b x)

lemma FF_convex {n : ℕ} (B : Finset (Fin n → Bool)) (hB : B.Nonempty) :
    ConvexOn ℝ Set.univ (FF B hB) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  refine Finset.sup'_le _ _ fun b hb => ?_
  have h1 : aff b x ≤ FF B hB x := Finset.le_sup' (fun b => aff b x) hb
  have h2 : aff b y ≤ FF B hB y := Finset.le_sup' (fun b => aff b y) hb
  have h3 : aff b (a • x + c • y) = a * aff b x + c * aff b y := by
    unfold aff
    simp only [inner_sub_right, inner_add_right, inner_smul_right]
    linear_combination (inner ℝ (sgn b) (pt b) : ℝ) * hac
  rw [h3]
  simp only [smul_eq_mul]
  gcongr

lemma FF_lip {n : ℕ} (B : Finset (Fin n → Bool)) (hB : B.Nonempty) :
    LipschitzWith 1 (FF B hB) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  refine Finset.sup'_le _ _ fun b hb => ?_
  have h2 : aff b y ≤ FF B hB y := Finset.le_sup' (fun b => aff b y) hb
  have h3 : aff b x = aff b y + inner ℝ (sgn b) (x - y) := by
    unfold aff
    simp only [inner_sub_right]; ring
  have h4 := real_inner_le_norm (sgn b) (x - y)
  have h5 := sgn_norm b
  have h6 := norm_nonneg (x - y)
  rw [dist_eq_norm]
  nlinarith

lemma FF_mem {n : ℕ} (B : Finset (Fin n → Bool)) (hB : B.Nonempty) (x : Fin n → Bool)
    (hx : x ∈ B) : FF B hB (pt x) = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun b _ => ?_
    rw [aff_pt]
    exact div_nonpos_of_nonpos_of_nonneg (by simp) (Real.sqrt_nonneg _)
  · have := Finset.le_sup' (fun b => aff b (pt x)) hx
    have h0 : aff x (pt x) = 0 := by simp [aff_pt]
    exact h0 ▸ this

lemma FF_far {n D : ℕ} (B : Finset (Fin n → Bool)) (hB : B.Nonempty) (x : Fin n → Bool)
    (hx : ∀ b ∈ B, D ≤ (Finset.univ.filter (fun i => x i ≠ b i)).card) :
    FF B hB (pt x) ≤ - (D : ℝ) / √n := by
  refine Finset.sup'_le _ _ fun b hb => ?_
  rw [aff_pt]
  have : (D : ℝ) ≤ ((Finset.univ.filter (fun i => x i ≠ b i)).card : ℝ) := by
    exact_mod_cast hx b hb
  gcongr

/-- The code: `Ω` a finite group of codewords, half of it far from the other half. -/
lemma code {n k s : ℕ} (hs : s ≠ 0) (hk : 1 ≤ k) (hn : 2 ^ s * s ≤ n) :
    ∃ (Ω : Type) (_ : AddCommGroup Ω) (_ : Fintype Ω) (L : Ω →+ (Fin n → ZMod 2))
      (H : Finset Ω), 2 * H.card = Fintype.card Ω ∧
      (∀ S : Finset (Fin n), S.card ≤ k → ∀ c : Fin n → ZMod 2, ∃ w, ∀ j ∈ S, L w j = c j) ∧
      ∀ a ∈ H, ∀ b ∉ H, 2 ^ s ≤ (Finset.univ.filter (fun i => L b i ≠ L a i)).card + (k - 1) := by
  classical
  let K := GaloisField 2 s
  let _ : Fintype K := Fintype.ofFinite K
  have hcK : Fintype.card K = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s hs
  let e : K ≃ₗ[ZMod 2] (Fin s → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [GaloisField.finrank 2 hs]; simp)
  let P := degreeLT K k
  have : Finite P := Finite.of_equiv _ (degreeLTEquiv K k).toEquiv.symm
  let _ : Fintype P := Fintype.ofFinite P
  let R := Fin (n - 2 ^ s * s)
  have hφ : Fintype.card (Fin n) = Fintype.card ((K × Fin s) ⊕ R) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcK, R]; omega
  let φ : Fin n ≃ (K × Fin s) ⊕ R := Fintype.equivOfCardEq hφ
  let L : P × (R → ZMod 2) →+ (Fin n → ZMod 2) :=
    { toFun := fun w j => Sum.elim (fun c : K × Fin s => e ((w.1 : K[X]).eval c.1) c.2) w.2 (φ j)
      map_zero' := by
        ext j
        rcases h : φ j with c | c <;> simp [h]
      map_add' := by
        intro x y
        ext j
        rcases h : φ j with c | c <;> simp [h] }
  have hcP : 2 ∣ Fintype.card P := by
    have : Fintype.card P = (2 ^ s) ^ k := by
      rw [Fintype.card_congr (degreeLTEquiv K k).toEquiv]; simp [hcK]
    rw [this, ← pow_mul]
    exact dvd_pow_self 2 (by positivity)
  obtain ⟨m, hm⟩ := hcP
  obtain ⟨H, -, hH⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := m)
    (by rw [Finset.card_univ, hm]; omega)
  refine ⟨P × (R → ZMod 2), inferInstance, inferInstance, L, H ×ˢ Finset.univ, ?_, ?_, ?_⟩
  · rw [Finset.card_product, Fintype.card_prod, hm, hH, Finset.card_univ]; ring
  · intro S hS c
    -- evaluation points that occur
    let T : Finset K := (S.image φ).biUnion (fun z => Sum.elim (fun c => {c.1}) (fun _ => ∅) z)
    have hT : T.card ≤ k := by
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_) ?_
      · intro z _
        rcases z with z | z <;> simp
      · simp only [smul_eq_mul, mul_one]
        exact Finset.card_image_le.trans hS
    let v : K → K := fun α => e.symm (fun i => c (φ.symm (Sum.inl (α, i))))
    let p := Lagrange.interpolate T id v
    have hp : p ∈ P := by
      rw [mem_degreeLT]
      refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt v (Set.injOn_id _)) ?_
      exact_mod_cast hT
    refine ⟨(⟨p, hp⟩, fun r => c (φ.symm (Sum.inr r))), ?_⟩
    intro j hj
    change Sum.elim (fun c : K × Fin s => e (p.eval c.1) c.2) _ (φ j) = c j
    rcases h : φ j with z | z
    · have hz : z.1 ∈ T := by
        simp only [T, Finset.mem_biUnion]
        exact ⟨φ j, Finset.mem_image_of_mem _ hj, by simp [h]⟩
      have := Lagrange.eval_interpolate_at_node v (Set.injOn_id (T : Set K)) hz
      simp only [id] at this
      simp only [Sum.elim_inl]
      rw [show p.eval z.1 = v z.1 from this]
      simp only [v, LinearEquiv.apply_symm_apply]
      rw [← h]; simp
    · simp only [Sum.elim_inr]
      rw [← h]; simp
  · rintro ⟨a, ra⟩ ha ⟨b, rb⟩ hb
    have hab : (b : K[X]) - a ≠ 0 := by
      intro h
      have : b = a := Subtype.ext (sub_eq_zero.1 h)
      subst this
      simp at ha hb
      exact hb ha
    have hdeg : ((b : K[X]) - a).natDegree ≤ k - 1 := by
      have : ((b : K[X]) - (a : K[X])) ∈ P := P.sub_mem b.2 a.2
      rw [mem_degreeLT, degree_eq_natDegree hab] at this
      have : ((b : K[X]) - a).natDegree < k := by exact_mod_cast this
      omega
    let Z : Finset K := Finset.univ.filter (fun α => ((b : K[X]) - a).eval α = 0)
    have hZ : Z.card ≤ k - 1 := by
      refine le_trans (card_le_degree_of_subset_roots (p := (b : K[X]) - (a : K[X])) ?_) hdeg
      intro α hα
      rw [mem_roots hab]
      simpa [Z] using hα
    have hZc : Zᶜ.card + Z.card = 2 ^ s := by
      rw [← hcK, Finset.card_compl]
      have := Finset.card_le_univ Z
      omega
    have hch : ∀ α ∈ Zᶜ, ∃ i : Fin s,
        L (b, rb) (φ.symm (Sum.inl (α, i))) ≠ L (a, ra) (φ.symm (Sum.inl (α, i))) := by
      intro α hα
      by_contra hcon
      push Not at hcon
      have h1 : e ((b : K[X]).eval α) = e ((a : K[X]).eval α) := by
        ext i
        have := hcon i
        simpa [L] using this
      have h2 := e.injective h1
      simp [Z, sub_eq_zero, h2] at hα
    have : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
    choose! f hf using hch
    have : Zᶜ.card ≤ (Finset.univ.filter (fun i => L (b, rb) i ≠ L (a, ra) i)).card := by
      refine Finset.card_le_card_of_injOn (fun α => φ.symm (Sum.inl (α, f α))) ?_ ?_
      · intro α hα
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact hf α hα
      · intro α _ β _ h
        have := φ.symm.injective h
        simp only [Sum.inl.injEq, Prod.mk.injEq] at this
        exact this.1
    omega

lemma choose_s {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h : 4 * k * Nat.log 2 n ≤ n) :
    ∃ s, s ≠ 0 ∧ 2 ^ s * s ≤ n ∧ n < 4 * Nat.log 2 n * (2 ^ s - (k - 1)) := by
  have hl1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have h4 : 4 * Nat.log 2 n ≤ n := by nlinarith
  have h8 : 8 ≤ n := by
    by_contra hlt
    have : 4 ≤ n := by omega
    have : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  let s := Nat.findGreatest (fun s => 2 ^ s * s ≤ n) n
  have hs2 : 2 ≤ s := Nat.le_findGreatest (by omega) (by omega)
  have hs : 2 ^ s * s ≤ n :=
    Nat.findGreatest_spec (P := fun s => 2 ^ s * s ≤ n) (m := 2) (by omega) (by omega)
  have hs' : n < 2 ^ (s + 1) * (s + 1) := by
    by_contra hcon
    push Not at hcon
    have h1 : s + 1 ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hcon
    have : s + 1 ≤ s := Nat.le_findGreatest (P := fun s => 2 ^ s * s ≤ n) h1 hcon
    omega
  have hsl : s + 1 ≤ Nat.log 2 n := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [pow_succ]
    exact le_trans (Nat.mul_le_mul_left _ hs2) hs
  refine ⟨s, by omega, hs, ?_⟩
  set q := 2 ^ s
  set l := Nat.log 2 n
  have h1 : n < 2 * q * l := by
    refine lt_of_lt_of_le hs' ?_
    rw [pow_succ, mul_comm (2 ^ s) 2]
    exact Nat.mul_le_mul_left _ hsl
  have h2 : 2 * k < q := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have h3 : q ≤ 2 * (q - (k - 1)) := by omega
  calc n < 2 * q * l := h1
    _ = 2 * l * q := by ring
    _ ≤ 2 * l * (2 * (q - (k - 1))) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

theorem strong (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (h : 4 * k * Nat.log 2 n ≤ n) :
    ∃ μ : Measure (Fin n → Bool), IsProbabilityMeasure μ ∧ KWiseIndependent k μ ∧
      ∃ F : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ Set.univ F ∧ LipschitzWith 1 F ∧
        IsMedian μ F 0 ∧
        ∀ M : ℝ, 1 / 2 ≤ μ.real {x | √n / (8 * Nat.log 2 n) < |F (pt x) - M|} := by
  classical
  obtain ⟨s, hs0, hs, hbig⟩ := choose_s hn hk h
  obtain ⟨Ω, _, _, L, H, hH, hsurj, hfar⟩ := code (n := n) (k := k) hs0 hk hs
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have hHne : H.Nonempty := Finset.card_pos.1 (by omega)
  let B := H.image (bits L)
  have hB : B.Nonempty := hHne.image _
  have hl1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
  have hin : ∀ w ∈ H, FF B hB (pt (bits L w)) = 0 := fun w hw =>
    FF_mem B hB _ (Finset.mem_image_of_mem _ hw)
  have hout : ∀ w ∉ H, FF B hB (pt (bits L w)) ≤ - ((2 ^ s - (k - 1) : ℕ) : ℝ) / √n := by
    intro w hw
    refine FF_far B hB _ ?_
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have h1 := hfar a ha w hw
    have h2 : (Finset.univ.filter (fun i => L w i ≠ L a i))
        = (Finset.univ.filter (fun i => bits L w i ≠ bits L a i)) := by
      have key : ∀ x y : ZMod 2, x ≠ y ↔ decide (x = 1) ≠ decide (y = 1) := by decide
      exact Finset.filter_congr fun i _ => key _ _
    rw [h2] at h1
    omega
  have hgap : 2 * (√n / (8 * Nat.log 2 n)) < ((2 ^ s - (k - 1) : ℕ) : ℝ) / √n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hl0 : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast hl1
    have hb : (n : ℝ) < 4 * Nat.log 2 n * ((2 ^ s - (k - 1) : ℕ) : ℝ) := by exact_mod_cast hbig
    have hsq := Real.mul_self_sqrt hn0.le
    have hsp := Real.sqrt_pos.2 hn0
    rw [lt_div_iff₀ hsp, mul_assoc, div_mul_eq_mul_div, hsq, mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  have half : ∀ A : Set (Fin n → Bool),
      ((∀ w ∈ H, bits L w ∈ A) ∨ (∀ w ∉ H, bits L w ∈ A)) → 1 / 2 ≤ (law (bits L)).real A := by
    intro A hA
    rw [law_real, div_le_div_iff₀ (by norm_num) (by exact_mod_cast hΩ)]
    have : Fintype.card Ω ≤ (Finset.univ.filter (fun w => bits L w ∈ A)).card * 2 := by
      rcases hA with hA | hA
      · have : H ⊆ Finset.univ.filter (fun w => bits L w ∈ A) := fun w hw => by simp [hA w hw]
        have := Finset.card_le_card this
        omega
      · have : Hᶜ ⊆ Finset.univ.filter (fun w => bits L w ∈ A) := fun w hw => by
          simp [hA w (Finset.mem_compl.1 hw)]
        have := Finset.card_le_card this
        rw [Finset.card_compl] at this
        omega
    rw [one_mul]
    exact_mod_cast this
  refine ⟨law (bits L), inferInstance, kwise L hsurj, FF B hB, FF_convex B hB, FF_lip B hB,
    ⟨half _ (Or.inl fun w hw => (hin w hw).le), half _ (Or.inl fun w hw => (hin w hw).ge)⟩, ?_⟩
  intro M
  apply half
  set t := √n / (8 * Nat.log 2 n)
  by_cases hM : t < |0 - M|
  · left
    intro w hw
    simp only [Set.mem_ofPred_eq, hin w hw]
    exact hM
  · right
    intro w hw
    have h1 := hout w hw
    rw [neg_div] at h1
    simp only [Set.mem_ofPred_eq]
    push Not at hM
    have h2 := abs_le.1 hM
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    linarith

lemma log_small (C : ℝ) : ∃ N : ℕ, ∀ n ≥ N, C * Nat.log 2 n ≤ √n := by
  have h := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := h.bound (c := Real.log 2 / (|C| + 1)) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  refine ⟨N + 1, fun n hn => ?_⟩
  have h3 := hN n (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  simp only [Function.comp, Real.norm_eq_abs] at h3
  rw [abs_of_nonneg (Real.log_nonneg hn1), ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h3
  have h4 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h5 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log 2 / (|C| + 1) * √n := h4.trans h3
  have h6 : (|C| + 1) * (Nat.log 2 n : ℝ) ≤ √n := by
    have : (0 : ℝ) < |C| + 1 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ this] at h5
    nlinarith
  have h7 := le_abs_self C
  have h8 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
  nlinarith

end OMA.P_mo_59886_c2

open MeasureTheory Filter Topology OMA.S_mo_59886_c2 OMA.P_mo_59886_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_59886_c2.main := by
  refine ⟨?_, ?_⟩
  · rintro k ⟨g, hg, hall⟩
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    obtain ⟨N₁, h₁⟩ := log_small (8 * (|T| + 1))
    obtain ⟨N₂, h₂⟩ := log_small (4 * (k + 1))
    set n := max 2 (max N₁ N₂)
    have hn : 2 ≤ n := le_max_left _ _
    have a₁ := h₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
    have a₂ := h₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
    have hl1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by norm_num) hn
    have hl0 : (0 : ℝ) < Nat.log 2 n := by exact_mod_cast hl1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hsn : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.2 (Or.inr hn1)
    have hk : 4 * (k + 1) * Nat.log 2 n ≤ n := by
      have := a₂.trans hsn
      exact_mod_cast this
    obtain ⟨μ, hμ, hkw, F, hF, hL, hmed, hM⟩ := strong n (k + 1) hn (by omega) hk
    have ht : |T| + 1 ≤ √n / (8 * Nat.log 2 n) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hpos : 0 < √(n : ℝ) / (8 * Nat.log 2 n) := lt_of_lt_of_le (by positivity) ht
    have b := hall n μ hμ (fun S b hS => hkw S b (by omega)) F hF hL 0 hmed _ hpos
    have c := hT (√n / (8 * Nat.log 2 n)) (by linarith [le_abs_self T])
    linarith [hM 0]
  · intro n k hn hk h
    obtain ⟨μ, hμ, hkw, F, hF, hL, -, hM⟩ := strong n k hn hk h
    exact ⟨μ, hμ, hkw, F, hF, hL, hM⟩
