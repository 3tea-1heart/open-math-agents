import OMAStatements.S_mo_53525

namespace OMA.P_mo_53525

open OMA.S_mo_53525 Topology MvPolynomial

variable {n : ℕ}

/-! ### Conjugation and classes -/

/-- g x g⁻¹ -/
def cj (g : G n) (x : Mat n) : Mat n := (g : Mat n) * x * ((g⁻¹ : G n) : Mat n)

lemma cj_mul (g h : G n) (x : Mat n) : cj (g * h) x = cj g (cj h x) := by
  simp only [cj, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

lemma cj_one (x : Mat n) : cj 1 x = x := by simp [cj]

/-- Equal classes differ by an upper triangular factor. -/
lemma cls {g g' : G n} (e : Quot.mk (sameClass n) g = Quot.mk _ g') : sameClass n g g' := by
  refine (Equivalence.quot_mk_eq_iff ⟨fun x => ⟨1, Matrix.blockTriangular_one, (mul_one x).symm⟩, ?_, ?_⟩ _ _).1 e
  · rintro x _ ⟨b, hb, rfl⟩
    have := b.invertible
    have hb : Matrix.BlockTriangular (b : Mat n) id := hb
    exact ⟨b⁻¹, by rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb, by simp⟩
  · rintro x _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
    exact ⟨b * c, Matrix.BlockTriangular.mul hb hc, mul_assoc _ _ _⟩

/-! ### The saturation -/

variable {S : Set (Flag n × Mat n)}

lemma sat_act (h : G n) {g : G n} {x : Mat n} (hp : (Quot.mk _ g, x) ∈ saturation S) :
    (Quot.mk _ (h * g), cj h x) ∈ saturation S := by
  obtain ⟨h0, g0, x0, hs, e⟩ := hp
  have e1 : Quot.mk (sameClass n) g = Quot.mk _ (h0 * g0) := congrArg Prod.fst e
  have e2 : x = cj h0 x0 := congrArg Prod.snd e
  obtain ⟨c, hc, hc'⟩ := cls e1
  refine ⟨h * h0, g0, x0, hs, Prod.ext (Quot.sound ⟨c, hc, by rw [mul_assoc, hc', mul_assoc]⟩) ?_⟩
  show cj h x = cj (h * h0) x0
  rw [e2, cj_mul]

lemma sat_iff {g : G n} {x : Mat n} : (Quot.mk _ g, x) ∈ saturation S ↔ cj g⁻¹ x ∈ fibre (saturation S) :=
  ⟨fun h => by simpa [fibre] using sat_act g⁻¹ h, fun h => by simpa [← cj_mul, cj_one] using sat_act g (g := 1) h⟩

lemma fib_act {b : G n} (hb : (b : Mat n).BlockTriangular id) {x : Mat n} (hx : x ∈ fibre (saturation S)) :
    cj b x ∈ fibre (saturation S) := by
  have h := sat_act b (g := 1) hx
  rwa [← Quot.sound (show sameClass n 1 (b * 1) from ⟨b, hb, by simp⟩)] at h

/-! ### Zariski topologies -/

/-- A map which is polynomial in the coordinates is Zariski continuous. -/
lemma pc {α β σ τ : Type} {v : α → σ → ℂ} {w : β → τ → ℂ} (s : τ → MvPolynomial σ ℂ) {f : α → β}
    (h : ∀ a i, eval (v a) (s i) = w (f a) i) :
    Continuous[.generateFrom {W | ∃ P, W = {a | eval (v a) P ≠ 0}},
      .generateFrom {W | ∃ P, W = {b | eval (w b) P ≠ 0}}] f := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨P, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨aeval s P, Set.ext fun a => ?_⟩
  show eval _ _ ≠ 0 ↔ eval (v a) (aeval s P) ≠ 0
  rw [← funext (h a)]
  exact (aeval_bind₁ (v a) s P).symm ▸ Iff.rfl

/-- x ↦ (g, x) is continuous. -/
lemma slice_cont (g : G n) : Continuous[zarM n, zarGM n] (fun x => (g, x)) := by
  refine pc (fun p => ![C ((g : Mat n) p.2.1 p.2.2), C (((g⁻¹ : G n) : Mat n) p.2.1 p.2.2), X p.2] p.1) fun x p => ?_
  obtain ⟨a, i, j⟩ := p
  fin_cases a <;> simp

/-- (g, x) ↦ g x g⁻¹ or g⁻¹ x g is given by polynomials. -/
noncomputable def cjp (a b : Fin 3) (i j : Fin n) : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ :=
  ∑ l, (∑ k, X (a, i, k) * X (2, k, l)) * X (b, l, j)

lemma cjp_eval (g : G n) (x : Mat n) (i j : Fin n) :
    reg (cjp 0 1 i j) g x = cj g x i j ∧ reg (cjp 1 0 i j) g x = cj g⁻¹ x i j := by
  constructor <;> simp [reg, cjp, cj, Matrix.mul_apply]

lemma cj_cont : Continuous[zarGM n, zarM n] (fun p => cj p.1 p.2) :=
  by
  refine pc (fun p => cjp 0 1 p.1 p.2) fun x p => ?_
  exact (cjp_eval x.1 x.2 p.1 p.2).1

lemma cji_cont : Continuous[zarGM n, zarM n] (fun p => cj p.1⁻¹ p.2) :=
  by
  refine pc (fun p => cjp 1 0 p.1 p.2) fun x p => ?_
  exact (cjp_eval x.1 x.2 p.1 p.2).2

lemma shear_cont : Continuous[zarGM n, zarGM n] (fun p => (p.1, cj p.1 p.2)) := by
  refine pc (fun p => ![X (0, p.2), X (1, p.2), cjp 0 1 p.2.1 p.2.2] p.1) fun x p => ?_
  obtain ⟨a, i, j⟩ := p
  fin_cases a
  · simp
  · simp
  · exact (cjp_eval x.1 x.2 i j).1

lemma nb {u : Set (G n × Mat n)} (hu : IsOpen[zarGM n] u) {p : G n × Mat n} (hp : p ∈ u) :
    ∃ P, reg P p.1 p.2 ≠ 0 ∧ ∀ q : G n × Mat n, reg P q.1 q.2 ≠ 0 → q ∈ u := by
  let := zarGM n
  obtain ⟨_, rfl | ⟨P, rfl⟩, h, h'⟩ :=
    (TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter rfl (by
      rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩
      exact ⟨P * Q, by ext; simp [reg]⟩)).exists_subset_of_mem_open hp hu
  · exact ⟨1, by simp [reg], fun _ _ => h' trivial⟩
  · exact ⟨P, h, fun _ h => h' h⟩

/-- Some invertible matrix on the line through g₀ and g₁ lies in both open sets. -/
lemma irr {u v : Set (G n × Mat n)} (hu : IsOpen[zarGM n] u) (hv : IsOpen[zarGM n] v)
    {x y : Mat n} {g0 g1 : G n} (hxu : (g0, x) ∈ u) (hyv : (g1, y) ∈ v) :
    ∃ t : ℂ, ∃ g : G n, (g : Mat n) = g0 + t • ((g1 : Mat n) - g0) ∧ (g, x) ∈ u ∧ (g, y) ∈ v := by
  obtain ⟨P, hP, hP'⟩ := nb hu hxu
  obtain ⟨Q, hQ, hQ'⟩ := nb hv hyv
  let N : Matrix (Fin n) (Fin n) (Polynomial ℂ) := .of fun i j => .C ((g0 : Mat n) i j) + .X * .C (((g1 : Mat n) - g0) i j)
  have hd : ∀ t, N.det.eval t = (N.map (Polynomial.eval t)).det := fun t => (Polynomial.evalRingHom t).map_det N
  have key : ∀ (x : Mat n) (P : MvPolynomial (Fin 3 × Fin n × Fin n) ℂ), ∃ (R : Polynomial ℂ) (k : ℕ),
      ∀ t (g : G n), (g : Mat n) = N.map (Polynomial.eval t) → reg P g x * N.det.eval t ^ k = R.eval t := by
    intro x P
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨.C a, 0, by simp [reg]⟩
    | add p q hp hq =>
      obtain ⟨R, k, h⟩ := hp
      obtain ⟨S, l, h'⟩ := hq
      refine ⟨R * N.det ^ l + S * N.det ^ k, k + l, fun t g hg => ?_⟩
      simp [← h t g hg, ← h' t g hg, reg]
      ring
    | mul_X p i hp =>
      obtain ⟨R, k, h⟩ := hp
      obtain ⟨a, i, j⟩ := i
      refine ⟨R * ![N.det • N, N.adjugate, N.det • x.map Polynomial.C] a i j, k + 1, fun t g hg => ?_⟩
      have e : (![N.det • N, N.adjugate, N.det • x.map Polynomial.C] a i j).eval t =
          ![(g : Mat n), ((g⁻¹ : G n) : Mat n), x] a i j * N.det.eval t := by
        fin_cases a
        · simp [hg, mul_comm]
        · have := congrFun₂ ((Polynomial.evalRingHom t).map_adjugate N) i j
          change (N.adjugate i j).eval t = (N.map (Polynomial.eval t)).adjugate i j at this
          simp [this, hd, ← hg, Matrix.inv_def]
          field_simp [g.det_ne_zero]
        · simp [mul_comm]
      rw [Polynomial.eval_mul, e, ← h t g hg]
      simp [reg]
      ring
  obtain ⟨R, k, hR⟩ := key x P
  obtain ⟨S, l, hS⟩ := key y Q
  have h0 : (g0 : Mat n) = N.map (Polynomial.eval 0) := by ext; simp [N]
  have h1 : (g1 : Mat n) = N.map (Polynomial.eval 1) := by ext; simp [N]
  have d0 : N.det.eval 0 ≠ 0 := by rw [hd, ← h0]; exact g0.det_ne_zero
  have hR0 : R.eval 0 ≠ 0 := hR 0 g0 h0 ▸ mul_ne_zero hP (pow_ne_zero _ d0)
  have hS1 : S.eval 1 ≠ 0 := hS 1 g1 h1 ▸ mul_ne_zero hQ (pow_ne_zero _ (by rw [hd, ← h1]; exact g1.det_ne_zero))
  have ne : ∀ {p : Polynomial ℂ} {t}, p.eval t ≠ 0 → p ≠ 0 := fun h e => h (by simp [e])
  obtain ⟨t, ht⟩ := (Polynomial.finite_setOfPred_isRoot
    (mul_ne_zero (mul_ne_zero (ne hR0) (ne hS1)) (ne d0))).infinite_compl.nonempty
  simp [not_or] at ht
  obtain ⟨⟨hRt, hSt⟩, hdt⟩ := ht
  let g : G n := .mkOfDetNeZero (N.map (Polynomial.eval t)) (hd t ▸ hdt)
  refine ⟨t, g, ?_, hP' (g, x) (left_ne_zero_of_mul (hR t g rfl ▸ hRt)),
    hQ' (g, y) (left_ne_zero_of_mul (hS t g rfl ▸ hSt))⟩
  show N.map (Polynomial.eval t) = _
  ext
  simp [N]

/-! ### The theorem -/

lemma irr_iff (S : Set (Flag n × Mat n)) :
    @IsIrreducible _ (zarFM n) (saturation S) ↔ @IsIrreducible _ (zarM n) (fibre (saturation S)) := by
  constructor
  · rintro ⟨⟨⟨⟨g⟩, x⟩, hx⟩, hI⟩
    refine ⟨⟨_, sat_iff.1 hx⟩, fun W1 W2 hW1 hW2 ⟨y1, hy1, hyW1⟩ ⟨y2, hy2, hyW2⟩ => ?_⟩
    -- the open set of the points whose conjugates by B meet W
    let U : Set (Mat n) → Set (Flag n × Mat n) := fun W =>
      {p | ∃ g : G n, Quot.mk _ g = p.1 ∧ ∃ b : G n, (b : Mat n).BlockTriangular id ∧ cj b (cj g⁻¹ p.2) ∈ W}
    have hU : ∀ W, IsOpen[zarM n] W → IsOpen[zarFM n] (U W) := by
      intro W hW
      have : (fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), p.2)) ⁻¹' (U W) =
          ⋃ b : {b : G n // (b : Mat n).BlockTriangular id}, (fun p : G n × Mat n => cj p.1⁻¹ p.2) ⁻¹'
            ((fun x => (b.1, x)) ⁻¹' ((fun p : G n × Mat n => cj p.1 p.2) ⁻¹' W)) := by
        ext ⟨g, x⟩
        simp only [Set.mem_preimage, Set.mem_iUnion]
        constructor
        · rintro ⟨g', hg', b, hb, h⟩
          obtain ⟨c, hc, rfl⟩ := cls hg'
          exact ⟨⟨b * c, Matrix.BlockTriangular.mul hb hc⟩, by simpa [← cj_mul, mul_assoc] using h⟩
        · rintro ⟨⟨b, hb⟩, h⟩
          exact ⟨g, rfl, b, hb, h⟩
      refine isOpen_coinduced.2 (this ▸ ?_)
      exact @isOpen_iUnion _ _ (zarGM n) _ fun b =>
        continuous_def.1 cji_cont _ (continuous_def.1 (slice_cont b.1) _ (continuous_def.1 cj_cont _ hW))
    have hmem : ∀ W y, y ∈ W → ((Quot.mk _ 1 : Flag n), y) ∈ U W := fun W y hy =>
      ⟨1, rfl, 1, Matrix.blockTriangular_one, by simpa [cj_one]⟩
    obtain ⟨⟨c, z⟩, hz, ⟨g1, rfl, b1, hb1, h1⟩, g2, hg2, b2, hb2, h2⟩ :=
      hI (U W1) (U W2) (hU W1 hW1) (hU W2 hW2) ⟨_, hy1, hmem W1 y1 hyW1⟩ ⟨_, hy2, hmem W2 y2 hyW2⟩
    obtain ⟨c, hc, rfl⟩ := cls hg2
    -- both conjugates are conjugates of one point of the fibre
    replace h2 : cj (b2 * c) (cj (g2 * c)⁻¹ z) ∈ W2 := by simpa [← cj_mul, mul_assoc] using h2
    obtain ⟨t, b, hb, hbu, hbv⟩ := irr (continuous_def.1 cj_cont _ hW1) (continuous_def.1 cj_cont _ hW2)
      (x := cj (g2 * c)⁻¹ z) (y := cj (g2 * c)⁻¹ z) (g0 := b1) (g1 := b2 * c) h1 h2
    have hbc := Matrix.BlockTriangular.mul hb2 hc
    exact ⟨_, fib_act (b := b) (fun i j h => by simp [hb, hb1 h, hbc h]) (sat_iff.1 hz), hbu, hbv⟩
  · rintro ⟨⟨x, hx⟩, hI⟩
    refine ⟨⟨_, hx⟩, ?_⟩
    rintro W1 W2 hW1 hW2 ⟨⟨⟨g1⟩, y1⟩, hy1, hyW1⟩ ⟨⟨⟨g2⟩, y2⟩, hy2, hyW2⟩
    have hR : ∀ W, IsOpen[zarFM n] W → IsOpen[zarGM n]
        ((fun p : G n × Mat n => ((Quot.mk _ p.1 : Flag n), cj p.1 p.2)) ⁻¹' W) :=
      fun W hW => continuous_def.1 shear_cont _ (isOpen_coinduced.1 hW)
    obtain ⟨z, hz, hz1, hz2⟩ := hI _ _ (continuous_def.1 (slice_cont g1) _ (hR W1 hW1))
      (continuous_def.1 (slice_cont g2) _ (hR W2 hW2)) ⟨_, sat_iff.1 hy1, by simpa [← cj_mul, cj_one]⟩
      ⟨_, sat_iff.1 hy2, by simpa [← cj_mul, cj_one]⟩
    obtain ⟨-, g, -, hg1, hg2⟩ := irr (hR W1 hW1) (hR W2 hW2) (x := z) (y := z) hz1 hz2
    exact ⟨_, sat_iff.2 (by simpa [← cj_mul, cj_one] using hz), hg1, hg2⟩

lemma closed_iff (S : Set (Flag n × Mat n)) :
    @IsClosed _ (zarFM n) (saturation S) ↔ @IsClosed _ (zarM n) (fibre (saturation S)) := by
  refine isClosed_coinduced.trans
    ⟨fun h => (@continuous_iff_isClosed _ _ (zarM n) (zarGM n) _).1 (slice_cont 1) _ h, fun h => ?_⟩
  convert (@continuous_iff_isClosed _ _ (zarGM n) (zarM n) _).1 cji_cont _ h using 1
  exact Set.ext fun _ => sat_iff

end OMA.P_mo_53525

theorem OMA.solution : type_of% @OMA.S_mo_53525.main := by
  exact fun _ S => ⟨OMA.P_mo_53525.irr_iff S, OMA.P_mo_53525.closed_iff S⟩
