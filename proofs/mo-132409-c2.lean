import OMAStatements.S_mo_132409_c2

namespace OMA.P_mo_132409_c2

open OMA.S_mo_132409_c2

lemma sep (r : ℕ) (a b : Fin r → ℝ)
    (h0 : ∀ j, a j = 0 → 0 ≤ b j)
    (h1 : ∀ j k, 0 < a j → a k < 0 → 0 ≤ a j * b k - a k * b j) :
    ∃ t : ℝ, ∀ j, 0 ≤ b j + a j * t := by
  classical
  let U : Finset ℝ := (Finset.univ.filter fun k => a k < 0).image fun k => b k / (- a k)
  let D : Finset ℝ := (Finset.univ.filter fun k => 0 < a k).image fun k => - b k / a k
  have key : ∃ t : ℝ, (∀ d ∈ D, d ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
    by_cases hD : D.Nonempty
    · refine ⟨D.max' hD, fun d hd => D.le_max' d hd, fun u hu => ?_⟩
      have hm := D.max'_mem hD
      simp only [D, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm hu
      obtain ⟨j, hj, hj'⟩ := hm
      obtain ⟨k, hk, hk'⟩ := hu
      change _ = D.max' hD at hj'
      rw [← hj', ← hk', div_le_div_iff₀ hj (by linarith)]
      nlinarith [h1 j k hj hk]
    · rw [Finset.not_nonempty_iff_eq_empty] at hD
      obtain ⟨t, ht⟩ := (U.image fun u => -u).exists_le
      refine ⟨-t, by simp [hD], fun u hu => ?_⟩
      have := ht (-u) (Finset.mem_image_of_mem _ hu)
      linarith
  obtain ⟨t, hd, hu⟩ := key
  refine ⟨t, fun j => ?_⟩
  rcases lt_trichotomy (a j) 0 with h | h | h
  · have := hu (b j / (- a j)) (by
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, h, rfl⟩)
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith
  · have := h0 j h
    simp [h, this]
  · have := hd (- b j / a j) (by
      simp only [D, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, h, rfl⟩)
    rw [div_le_iff₀ h] at this
    nlinarith

/-- Fourier-Motzkin elimination of all auxiliary variables, conic form. -/
lemma elim (p : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (J : Type) [Finite J]
    (g : J → V →ₗ[ℝ] ℝ) (a : J → Fin p → ℝ),
    ∃ (J' : Type) (_ : Finite J') (f : J' → V →ₗ[ℝ] ℝ), ∀ v,
      (∃ u : Fin p → ℝ, ∀ j, 0 ≤ g j v + ∑ i, a j i * u i) ↔ ∀ j', 0 ≤ f j' v := by
  induction p with
  | zero =>
    intro V _ _ J _ g a
    exact ⟨J, inferInstance, g, fun v => by simp⟩
  | succ p ih =>
    intro V _ _ J _ g a
    obtain ⟨J₁, _, f₁, hf₁⟩ := ih (V × ℝ) J
      (fun j => (g j).coprod ((a j 0) • LinearMap.id)) (fun j i => a j i.succ)
    let G : J₁ → V →ₗ[ℝ] ℝ := fun j => (f₁ j).comp (LinearMap.inl ℝ V ℝ)
    let c : J₁ → ℝ := fun j => f₁ j (0, 1)
    have hG : ∀ j v t, f₁ j (v, t) = G j v + c j * t := by
      intro j v t
      have : ((v, t) : V × ℝ) = (v, 0) + t • ((0, 1) : V × ℝ) := by ext <;> simp
      rw [this, map_add, map_smul]
      simp [G, c, mul_comm]
    classical
    refine ⟨{j : J₁ // c j = 0} ⊕ {q : J₁ × J₁ // 0 < c q.1 ∧ c q.2 < 0}, inferInstance,
      Sum.elim (fun j => G j.1) (fun q => c q.1.1 • G q.1.2 - c q.1.2 • G q.1.1), fun v => ?_⟩
    have e1 : (∃ u : Fin (p+1) → ℝ, ∀ j, 0 ≤ g j v + ∑ i, a j i * u i) ↔
        ∃ t : ℝ, ∀ j, 0 ≤ G j v + c j * t := by
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u 0, fun j => ?_⟩
        rw [← hG]
        refine (hf₁ (v, u 0)).1 ⟨fun i => u i.succ, fun j => ?_⟩ j
        have := hu j
        rw [Fin.sum_univ_succ] at this
        simpa [add_assoc] using this
      · rintro ⟨t, ht⟩
        obtain ⟨u, hu⟩ := (hf₁ (v, t)).2 (fun j => by rw [hG]; exact ht j)
        refine ⟨Fin.cons t u, fun j => ?_⟩
        have := hu j
        rw [Fin.sum_univ_succ]
        simpa [add_assoc] using this
    rw [e1]
    constructor
    · rintro ⟨t, ht⟩ (⟨j, hj⟩ | ⟨⟨j, k⟩, hj, hk⟩)
      · have := ht j
        simpa [hj] using this
      · have h1 := ht j
        have h2 := ht k
        simp only [Sum.elim_inr, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        simp only at hj hk
        nlinarith [mul_nonneg hj.le h2, mul_nonneg (neg_nonneg.2 hk.le) h1]
    · intro h
      have e := Finite.equivFin J₁
      obtain ⟨t, ht⟩ := sep _ (fun j => c (e.symm j)) (fun j => G (e.symm j) v)
        (fun j hj => h (Sum.inl ⟨_, hj⟩))
        (fun j k hj hk => by simpa using h (Sum.inr ⟨(e.symm j, e.symm k), hj, hk⟩))
      exact ⟨t, fun j => by simpa using ht (e j)⟩

lemma holds_iff {n : ℕ} (C : MinConstraint n) (x : Fin n → ℝ) :
    C.Holds x ↔ C.const ≤ C.sumA x ∧ C.const ≤ C.sumA x + C.sumB x ∧
      (C.sumA x = C.const ∨ C.sumA x + C.sumB x = C.const) := by
  unfold MinConstraint.Holds
  simp only [Set.image_pair, mul_zero, mul_one, Finset.sum_const_zero, add_zero]
  change IsLeast {C.sumA x, C.sumA x + C.sumB x} _ ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2 (by simp), h2 (by simp), ?_⟩
    rcases h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · rcases h3 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · rintro z (rfl | rfl)
      · exact h1
      · exact h2

/-- For a proper constraint there is a point with prescribed values of the two sums. -/
lemma pts {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) :
    ∃ e f : Fin n → ℝ, (∀ s t, C.sumA (s • e + t • f) = s ∧ C.sumB (s • e + t • f) = t) ∧
      ∀ s t R : ℝ, |s| ≤ R → |t| ≤ R → ∀ i, |(s • e + t • f) i| ≤ R := by
  classical
  unfold MinConstraint.Degenerate at hC
  push Not at hC
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := hC
  have ai : C.α i = 1 := (C.α_mem i).resolve_left hi'
  have bj : C.β j = 1 := (C.β_mem j).resolve_left hj'
  have hij : i ≠ j := fun h => Finset.disjoint_left.1 C.disjoint hi (h ▸ hj)
  have hjA : j ∉ C.A := fun h => Finset.disjoint_left.1 C.disjoint h hj
  have hiB : i ∉ C.B := fun h => Finset.disjoint_left.1 C.disjoint hi h
  refine ⟨Pi.single i 1, Pi.single j 1, fun s t => ⟨?_, ?_⟩, ?_⟩
  · unfold MinConstraint.sumA
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [ai, hij]
    · intro k hk hki
      have : k ≠ j := fun h => hjA (h ▸ hk)
      simp [hki, this]
  · unfold MinConstraint.sumB
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [bj, hij.symm]
    · intro k hk hki
      have : k ≠ i := fun h => hiB (h ▸ hk)
      simp [hki, this]
  · intro s t R hs ht k
    by_cases h1 : k = i
    · subst h1; simpa [hij] using hs
    · by_cases h2 : k = j
      · subst h2; simpa [h1] using ht
      · simpa [h1, h2] using (abs_nonneg s).trans hs

lemma not_enc {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) (q : ℕ) :
    ¬ Encodable q {x | C.Holds x} := by
  classical
  rintro ⟨p, r, G, H, L, h, hE⟩
  obtain ⟨e, f, hef, -⟩ := pts C hC
  obtain ⟨J, _, w, hw⟩ := elim p (Fin r → ℝ) (Fin r) (fun j => LinearMap.proj j) (fun j i => - H j i)
  have hw' : ∀ v : Fin r → ℝ, (∃ u : Fin p → ℝ, H.mulVec u ≤ v) ↔ ∀ j, 0 ≤ w j v := by
    intro v
    rw [← hw]
    refine exists_congr fun u => forall_congr' fun j => ?_
    simp [Matrix.mulVec, dotProduct]
  have hE' : ∀ x, C.Holds x ↔ ∃ z : Fin q → ℝ, (∀ j, z j = 0 ∨ z j = 1) ∧
      ∀ j, 0 ≤ w j (h - L.mulVec z - G.mulVec x) := by
    intro x
    rw [show C.Holds x ↔ x ∈ {x | C.Holds x} from Iff.rfl, hE, exists_comm]
    refine exists_congr fun z => ?_
    rw [← hw', exists_and_left]
    refine and_congr_right fun _ => exists_congr fun u => forall_congr' fun j => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    constructor <;> intro h <;> linarith
  -- the first ray
  have h1 : ∀ m : ℕ, ∃ z : Fin q → Bool, ∀ j,
      0 ≤ w j (h - L.mulVec (fun i => if z i then 1 else 0)
        - G.mulVec (C.const • e + (m : ℝ) • f)) := by
    intro m
    have : C.Holds (C.const • e + (m : ℝ) • f) := by
      rw [holds_iff, (hef _ _).1, (hef _ _).2]
      refine ⟨le_rfl, by simp, Or.inl rfl⟩
    obtain ⟨z, hz, hz'⟩ := (hE' _).1 this
    refine ⟨fun i => decide (z i = 1), ?_⟩
    have : (fun i => if decide (z i = 1) then (1:ℝ) else 0) = z := by
      funext i
      rcases hz i with h | h <;> simp [h]
    rw [this]
    exact hz'
  choose Z hZ using h1
  obtain ⟨z₀, hz₀⟩ := Finite.exists_infinite_fiber Z
  have hinf : (Z ⁻¹' {z₀}).Infinite := Set.infinite_coe_iff.1 hz₀
  have hrec : ∀ j, w j (G.mulVec f) ≤ 0 := by
    intro j
    by_contra hneg
    push Not at hneg
    set A := w j (h - L.mulVec (fun i => if z₀ i then 1 else 0) - G.mulVec (C.const • e)) with hA
    obtain ⟨N, hN⟩ := exists_nat_gt (A / w j (G.mulVec f))
    obtain ⟨m, hm, hNm⟩ := hinf.exists_gt N
    have hm' : Z m = z₀ := hm
    have := hZ m j
    rw [hm', Matrix.mulVec_add, ← sub_sub, map_sub, ← hA, Matrix.mulVec_smul, map_smul,
      smul_eq_mul] at this
    rw [div_lt_iff₀ hneg] at hN
    have : (N : ℝ) < m := by exact_mod_cast hNm
    nlinarith
  -- a point on the second ray
  have h2 : C.Holds ((C.const + 1) • e + (-1 : ℝ) • f) := by
    rw [holds_iff, (hef _ _).1, (hef _ _).2]
    refine ⟨by linarith, by linarith, Or.inr (by ring)⟩
  obtain ⟨z, hz, hz'⟩ := (hE' _).1 h2
  have h3 : C.Holds ((C.const + 1) • e + (0 : ℝ) • f) := by
    refine (hE' _).2 ⟨z, hz, fun j => ?_⟩
    have a1 := hz' j
    have a2 := hrec j
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, map_sub, map_add, map_smul,
      smul_eq_mul] at a1 ⊢
    linarith
  rw [holds_iff, (hef _ _).1, (hef _ _).2] at h3
  rcases h3.2.2 with h | h <;> linarith

lemma not_enc_box {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) (R : ℝ)
    (hR : |C.const| < R) : ¬ Encodable 0 {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
  rintro ⟨p, r, G, H, L, h, hE⟩
  obtain ⟨e, f, hef, hb⟩ := pts C hC
  have hc := abs_lt.1 hR
  have hc0 := abs_nonneg C.const
  set ε := R - |C.const| with hε
  have hε0 : 0 < ε := by linarith
  have hcε : |C.const + ε| ≤ R := by
    rw [abs_le]; constructor <;> cases abs_cases C.const <;> linarith
  have m1 : (C.const • e + ε • f) ∈ {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
    refine ⟨?_, hb _ _ _ hR.le (by rw [abs_of_pos hε0]; linarith)⟩
    rw [holds_iff, (hef _ _).1, (hef _ _).2]
    exact ⟨le_rfl, by linarith, Or.inl rfl⟩
  have m2 : ((C.const + ε) • e + (-ε) • f) ∈ {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
    refine ⟨?_, hb _ _ _ hcε (by rw [abs_neg, abs_of_pos hε0]; linarith)⟩
    rw [holds_iff, (hef _ _).1, (hef _ _).2]
    exact ⟨by linarith, by linarith, Or.inr (by ring)⟩
  obtain ⟨u1, z1, -, h1⟩ := (hE _).1 m1
  obtain ⟨u2, z2, -, h2⟩ := (hE _).1 m2
  have m3 : ((C.const + ε / 2) • e + (0 : ℝ) • f) ∈ {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
    refine (hE _).2 ⟨(1/2 : ℝ) • (u1 + u2), z1, fun j => j.elim0, fun j => ?_⟩
    have a1 := h1 j
    have a2 := h2 j
    have hz : z2 = z1 := Subsingleton.elim _ _
    rw [hz] at a2
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at a1 a2 ⊢
    linarith
  have h3 := m3.1
  rw [holds_iff, (hef _ _).1, (hef _ _).2] at h3
  rcases h3.2.2 with h | h <;> linarith

lemma enc_of {n q : ℕ} {F : Set (Fin n → ℝ)} (J : Type) [Fintype J] (G : J → Fin n → ℝ)
    (h : J → ℝ) (hF : ∀ x, x ∈ F ↔ ∀ j, ∑ i, G j i * x i ≤ h j) : Encodable q F := by
  let e := Fintype.equivFin J
  refine ⟨0, Fintype.card J, fun j => G (e.symm j), 0, 0, fun j => h (e.symm j), fun x => ?_⟩
  rw [hF]
  constructor
  · intro H
    refine ⟨0, 0, fun j => Or.inl rfl, fun j => ?_⟩
    simpa [Matrix.mulVec, dotProduct] using H (e.symm j)
  · rintro ⟨u, z, -, H⟩ j
    have := H (e j)
    simpa [Matrix.mulVec, dotProduct] using this

lemma sum_ite {n : ℕ} (A : Finset (Fin n)) (a x : Fin n → ℝ) (s : ℝ) :
    ∑ i, (s * if i ∈ A then a i else 0) * x i = s * ∑ i ∈ A, a i * x i := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => ¬ i ∈ A))]
  · rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [hi, mul_assoc]
  · intro i hi
    simp [(Finset.mem_filter.1 hi).2]

lemma degen {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) :
    ∃ (G : Bool → Fin n → ℝ) (h : Bool → ℝ), ∀ x, C.Holds x ↔ ∀ j, ∑ i, G j i * x i ≤ h j := by
  classical
  rcases hC with hC | hC
  · have hA : ∀ x, C.sumA x = 0 := fun x => Finset.sum_eq_zero fun i hi => by simp [hC i hi]
    rcases lt_trichotomy C.const 0 with hc | hc | hc
    · refine ⟨fun b i => (if b then 1 else -1) * if i ∈ C.B then C.β i else 0,
        fun b => (if b then 1 else -1) * C.const, fun x => ?_⟩
      simp only [sum_ite, holds_iff, hA, Bool.forall_bool]
      change _ ↔ _ * C.sumB x ≤ _ ∧ _ * C.sumB x ≤ _
      simp only [if_true, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨-, h2, h | h⟩
        · linarith
        · constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨hc.le, by linarith, Or.inr (by linarith)⟩
    · refine ⟨fun b i => (-1) * if i ∈ C.B then C.β i else 0, fun b => 0, fun x => ?_⟩
      simp only [sum_ite, holds_iff, hA, hc, Bool.forall_bool]
      change _ ↔ _ * C.sumB x ≤ _ ∧ _ * C.sumB x ≤ _
      constructor
      · rintro ⟨-, h2, -⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        exact ⟨le_rfl, by linarith, by first | exact Or.inl trivial | simp⟩
    · refine ⟨fun b i => 0, fun b => -1, fun x => ?_⟩
      simp only [holds_iff, hA]
      constructor
      · rintro ⟨h, -⟩
        linarith
      · intro h
        have := h true
        norm_num at this
  · have hB : ∀ x, C.sumB x = 0 := fun x => Finset.sum_eq_zero fun i hi => by simp [hC i hi]
    refine ⟨fun b i => (if b then 1 else -1) * if i ∈ C.A then C.α i else 0,
        fun b => (if b then 1 else -1) * C.const, fun x => ?_⟩
    simp only [sum_ite, holds_iff, hB, Bool.forall_bool]
    change _ ↔ _ * C.sumA x ≤ _ ∧ _ * C.sumA x ≤ _
    simp only [if_true, Bool.false_eq_true, if_false]
    constructor
    · rintro ⟨h1, h2, h | h⟩ <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

lemma enc_degen {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) :
    Encodable 0 {x | C.Holds x} := by
  obtain ⟨G, h, H⟩ := degen C hC
  exact enc_of Bool G h H

lemma enc_degen_box {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) (R : ℝ) :
    Encodable 0 {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
  classical
  obtain ⟨G, h, H⟩ := degen C hC
  refine enc_of (Bool ⊕ (Fin n ⊕ Fin n))
    (Sum.elim G (Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i (-1))))
    (Sum.elim h (fun _ => R)) fun x => ?_
  simp only [Set.mem_ofPred_eq, H, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.single_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← forall_and]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

lemma sum_bound {n : ℕ} (A : Finset (Fin n)) (a x : Fin n → ℝ) (R : ℝ)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hx : ∀ i, |x i| ≤ R) :
    ∑ i ∈ A, a i * x i ≤ ∑ i ∈ A, R := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := abs_le.1 (hx i)
  have h2 := (abs_nonneg _).trans (hx i)
  rcases ha i with h | h <;> rw [h] <;> linarith

lemma bigM {n : ℕ} (C : MinConstraint n) (R M : ℝ) (hM : |C.const| + n * R ≤ M)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ R) :
    C.sumA x ≤ C.const + M ∧ C.sumA x + C.sumB x ≤ C.const + M := by
  classical
  have hc := neg_abs_le C.const
  have key : ∀ T : Finset (Fin n), ∑ i ∈ T, R ≤ n * R := by
    intro T
    have h0 : ∀ i : Fin n, 0 ≤ R := fun i => (abs_nonneg _).trans (hx i)
    calc ∑ i ∈ T, R ≤ ∑ i : Fin n, R :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h0 i
      _ = n * R := by simp
  have hA := sum_bound C.A C.α x R C.α_mem hx
  have hB := sum_bound C.B C.β x R C.β_mem hx
  have hAB := key (C.A ∪ C.B)
  rw [Finset.sum_union C.disjoint] at hAB
  have := key C.A
  unfold MinConstraint.sumA MinConstraint.sumB
  constructor <;> linarith

end OMA.P_mo_132409_c2

open OMA.S_mo_132409_c2 OMA.P_mo_132409_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132409_c2.main := by
  intro n
  refine ⟨fun C => ⟨⟨?_, fun h => ⟨0, enc_degen C h⟩⟩, ?_, enc_degen C⟩, fun C R hR =>
    ⟨?_, fun h => enc_degen_box C h R⟩, ?_⟩
  · rintro ⟨q, hq⟩
    by_contra hC
    exact not_enc C hC q hq
  · intro hq
    by_contra hC
    exact not_enc C hC 0 hq
  · intro hq
    by_contra hC
    exact not_enc_box C hC R hR hq
  · intro K C R M hM x hx
    constructor
    · intro H
      have H' : ∀ k, ∃ y : ℝ, (y = 0 ∨ y = 1) ∧ (C k).const ≤ (C k).sumA x ∧
              (C k).const ≤ (C k).sumA x + (C k).sumB x ∧
              (C k).sumA x ≤ (C k).const + M * y ∧
              (C k).sumA x + (C k).sumB x ≤ (C k).const + M * (1 - y) := by
        intro k
        have h1 := (holds_iff _ _).1 (H k)
        have h2 := bigM (C k) R M (hM k) x hx
        rcases h1.2.2 with h | h
        · exact ⟨0, Or.inl rfl, h1.1, h1.2.1, by linarith, by linarith⟩
        · exact ⟨1, Or.inr rfl, h1.1, h1.2.1, by linarith, by linarith⟩
      choose y hy using H'
      exact ⟨y, fun k => (hy k).1, fun k => (hy k).2⟩
    · rintro ⟨y, hy, H⟩ k
      obtain ⟨h1, h2, h3, h4⟩ := H k
      rw [holds_iff]
      refine ⟨h1, h2, ?_⟩
      rcases hy k with h | h
      · left; rw [h] at h3; linarith
      · right; rw [h] at h4; linarith
