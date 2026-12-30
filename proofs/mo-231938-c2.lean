import OMAStatements.S_mo_231938_c2

open Matrix
open scoped ComplexOrder

namespace OMA.P_mo_231938_c2

lemma interp {ι : Type*} (T : Finset ι) (c : ι → ℂ) (e : ι → ℝ)
    (h : ∀ k : ℕ, ∑ m ∈ T, c m * Complex.exp (k * e m) = 0) (s : ℂ) :
    ∑ m ∈ T, c m * Complex.exp (s * e m) = 0 := by
  classical
  set B : Finset ℂ := T.image (fun m => Complex.exp (e m)) with hB
  set p := Lagrange.interpolate B id (fun z => Complex.exp (s * Complex.log z)) with hp
  have h1 : ∀ m ∈ T, Complex.exp (s * e m) = p.eval (Complex.exp (e m)) := by
    intro m hm
    have hm' : Complex.exp (e m) ∈ B := Finset.mem_image_of_mem _ hm
    have := Lagrange.eval_interpolate_at_node (s := B) (v := id)
      (fun z => Complex.exp (s * Complex.log z)) (Function.injective_id.injOn) hm'
    simp only [id] at this
    rw [hp, this, Complex.log_exp]
    · simpa using Real.pi_pos
    · simpa using Real.pi_pos.le
  calc _ = ∑ m ∈ T, ∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (c m * Complex.exp (j * e m)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [h1 m hm, Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.exp_nat_mul]; ring
    _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, h j, mul_zero]

lemma pow_poly {n : ℕ} (L R : Matrix (Fin n) (Fin n) ℂ) (l : Fin n → ℝ)
    (P : MvPolynomial (Fin n × Fin n) ℂ)
    (h : ∀ k : ℕ, MvPolynomial.eval (fun ij =>
      (L * diagonal (fun i => Complex.exp (k * l i)) * R) ij.1 ij.2) P = 0) (s : ℂ) :
    MvPolynomial.eval (fun ij =>
      (L * diagonal (fun i => Complex.exp (s * l i)) * R) ij.1 ij.2) P = 0 := by
  set Q : MvPolynomial (Fin n) ℂ := MvPolynomial.bind₁ (fun ij : Fin n × Fin n =>
    ∑ x, MvPolynomial.C (L ij.1 x * R x ij.2) * MvPolynomial.X x) P with hQ
  have key : ∀ t : ℂ, MvPolynomial.eval (fun ij =>
      (L * diagonal (fun i => Complex.exp (t * l i)) * R) ij.1 ij.2) P =
      ∑ m ∈ Q.support, Q.coeff m * Complex.exp (t * ((∑ i, m i * l i : ℝ) : ℂ)) := by
    intro t
    have e1 : MvPolynomial.eval (fun ij =>
      (L * diagonal (fun i => Complex.exp (t * l i)) * R) ij.1 ij.2) P
        = MvPolynomial.eval (fun i => Complex.exp (t * l i)) Q := by
      rw [hQ, ← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
      simp only [RingHom.coe_coe, MvPolynomial.aeval_bind₁]
      congr 2
      funext ij
      rw [mul_apply]
      simp only [mul_diagonal, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [e1, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [key]
  refine interp _ _ _ (fun k => ?_) s
  rw [← key, h]

variable {n : ℕ}

noncomputable def Dg (l : Fin n → ℝ) (s : ℂ) : GL (Fin n) ℂ where
  val := diagonal (fun i => Complex.exp (s * l i))
  inv := diagonal (fun i => Complex.exp (-s * l i))
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← Complex.exp_add]; simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rw [← Complex.exp_add]; simp

lemma Dg_mul (l : Fin n → ℝ) (s t : ℂ) : Dg l s * Dg l t = Dg l (s + t) := by
  ext1
  simp only [Dg, Units.val_mul, diagonal_mul_diagonal]
  congr 1; funext i; rw [← Complex.exp_add]; ring_nf

lemma Dg_zero (l : Fin n → ℝ) : Dg l 0 = 1 := by
  ext1; simp [Dg]

lemma star_Dg (l : Fin n → ℝ) (s : ℂ) : star (Dg l s) = Dg l (star s) := by
  ext1
  rw [Units.coe_star]
  simp only [Dg, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1; funext i
  simp [← Complex.exp_conj]

noncomputable def E (V : GL (Fin n) ℂ) (l : Fin n → ℝ) (s : ℂ) : GL (Fin n) ℂ := V * Dg l s * star V

lemma E_mul {V : GL (Fin n) ℂ} (hV : star V * V = 1) (l : Fin n → ℝ) (s t : ℂ) :
    E V l s * E V l t = E V l (s + t) := by
  have : E V l s * E V l t = V * Dg l s * (star V * V) * Dg l t * star V := by
    simp only [E, mul_assoc]
  rw [this, hV, mul_one, mul_assoc V, Dg_mul, E]

lemma E_zero {V : GL (Fin n) ℂ} (hV : star V * V = 1) (l : Fin n → ℝ) : E V l 0 = 1 := by
  rw [E, Dg_zero, mul_one, mul_eq_one_comm.1 hV]

lemma E_inv {V : GL (Fin n) ℂ} (hV : star V * V = 1) (l : Fin n → ℝ) (s : ℂ) :
    (E V l s)⁻¹ = E V l (-s) := by
  rw [inv_eq_iff_mul_eq_one, E_mul hV, add_neg_cancel, E_zero hV]

lemma star_E (V : GL (Fin n) ℂ) (l : Fin n → ℝ) (s : ℂ) :
    star (E V l s) = E V l (star s) := by
  simp only [E, star_mul, star_star, star_Dg, mul_assoc]

lemma spectral (A : GL (Fin n) ℂ) : ∃ (V : GL (Fin n) ℂ) (l : Fin n → ℝ),
    star V * V = 1 ∧ star A * A = E V l 1 := by
  have hp : (A.valᴴ * A.val).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit A.isUnit)
  have hs := hp.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  refine ⟨Unitary.toUnits hp.1.eigenvectorUnitary, fun i => Real.log (hp.1.eigenvalues i), ?_, ?_⟩
  · ext1
    rw [Units.val_mul, Units.coe_star, Units.val_one]
    exact Unitary.coe_star_mul_self _
  · ext1
    rw [E, Units.val_mul, Units.val_mul, Units.val_mul, Units.coe_star, Units.coe_star,
      star_eq_conjTranspose]
    refine hs.trans ?_
    congr 2
    simp only [Dg]
    refine congrArg diagonal (funext fun i => ?_)
    simp only [Function.comp, one_mul]
    rw [← Complex.ofReal_exp, Real.exp_log (hp.eigenvalues_pos i)]
    rfl

structure Good (G : Subgroup (GL (Fin n) ℂ)) : Prop where
  closed : IsClosed (G : Set (GL (Fin n) ℂ))
  star_mem : ∀ g ∈ G, star g ∈ G
  pow : ∀ V l, star V * V = 1 → E V l 1 ∈ G → ∀ s, E V l s ∈ G

/-- polar decomposition with roots -/
lemma polar {G : Subgroup (GL (Fin n) ℂ)} (hG : Good G) {x : GL (Fin n) ℂ} (hx : x ∈ G) :
    ∃ r ∈ G, star r = r ∧ star ((r * r)⁻¹ * x) * ((r * r)⁻¹ * x) = 1 := by
  obtain ⟨V, l, hV, h⟩ := spectral (star x)
  rw [star_star] at h
  have hm : E V l 1 ∈ G := h ▸ G.mul_mem hx (hG.star_mem x hx)
  refine ⟨E V l (1/4), hG.pow V l hV hm _, ?_, ?_⟩
  · rw [star_E]; congr 1; simp
  · rw [mul_eq_one_comm, star_mul]
    rw [E_mul hV, E_inv hV, star_E]
    have : E V l (-(1/4+1/4)) * x * (star x * E V l (star (-(1/4+1/4)))) =
      E V l (-(1/4+1/4)) * (x * star x) * E V l (star (-(1/4+1/4))) := by simp only [mul_assoc]
    rw [this, h, E_mul hV, E_mul hV, ← E_zero hV l]
    congr 1
    simp
    norm_num

/-- squared Frobenius norm -/
noncomputable def N (X : Matrix (Fin n) (Fin n) ℂ) : ℝ := (trace (Xᴴ * X)).re

lemma N_eq (X : Matrix (Fin n) (Fin n) ℂ) : N X = ∑ j, ∑ i, ‖X i j‖ ^ 2 := by
  simp only [N, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

lemma N_nonneg (X : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ N X := by
  rw [N_eq]; positivity

lemma N_entry (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖X i j‖ ^ 2 ≤ N X := by
  rw [N_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i, ‖X i j‖ ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun i => ‖X i j‖ ^ 2)
    (fun i _ => by positivity) (Finset.mem_univ i)

lemma N_zero {X : Matrix (Fin n) (Fin n) ℂ} (h : N X ≤ 0) : X = 0 := by
  ext i j
  have h1 := N_entry X i j
  have h2 : ‖X i j‖ ^ 2 = 0 := le_antisymm (h1.trans h) (by positivity)
  simpa using h2

lemma N_cont : Continuous (N : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  unfold N; fun_prop

lemma N_mul_left {U : Matrix (Fin n) (Fin n) ℂ} (hU : Uᴴ * U = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    N (U * X) = N X := by
  have : (U * X)ᴴ * (U * X) = Xᴴ * (Uᴴ * U) * X := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [N, this, hU, Matrix.mul_one, N]

lemma N_star (X : Matrix (Fin n) (Fin n) ℂ) : N Xᴴ = N X := by
  rw [N, N, conjTranspose_conjTranspose, trace_mul_comm]

lemma N_mul_right {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * Uᴴ = 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    N (X * U) = N X := by
  rw [← N_star, conjTranspose_mul, N_mul_left (by simpa using hU), N_star]

lemma N_par (X r : Matrix (Fin n) (Fin n) ℂ) (hr : rᴴ = r) :
    N X + N (X * (r * r)) - 2 * N (X * r) = N (X - X * (r * r)) := by
  have hc : trace (r * (Xᴴ * (X * r))) = trace (Xᴴ * (X * (r * r))) := by
    rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hd : trace (r * (r * (Xᴴ * X))) = trace (Xᴴ * (X * (r * r))) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [N, conjTranspose_mul, conjTranspose_sub, hr, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Complex.sub_re, Matrix.mul_assoc, hc, hd]
  ring

lemma N_par' (X r : Matrix (Fin n) (Fin n) ℂ) (hr : rᴴ = r) :
    2 * N (r * X) ≤ N X + N (r * r * X) := by
  have h := N_par Xᴴ r hr
  have h2 := N_nonneg (Xᴴ - Xᴴ * (r * r))
  have e1 : N (Xᴴ * (r * r)) = N (r * r * X) := by
    rw [← N_star (r * r * X)]; simp only [conjTranspose_mul, hr]
  have e2 : N (Xᴴ * r) = N (r * X) := by
    rw [← N_star (r * X)]; simp only [conjTranspose_mul, hr]
  rw [e1, e2, N_star] at h
  linarith

lemma compact_ball (R : ℝ) : IsCompact {X : Matrix (Fin n) (Fin n) ℂ | N X ≤ R} := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => Metric.closedBall (0 : ℂ) (Real.sqrt R)))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset hc (isClosed_le N_cont continuous_const) ?_
  intro X hX i _ j _
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le ((N_entry X i j).trans hX)

lemma compact_gl (R : ℝ) :
    IsCompact {g : GL (Fin n) ℂ | N g.val ≤ R ∧ N (g⁻¹).val ≤ R} := by
  have h1 := (compact_ball (n := n) R).prod
    ((compact_ball (n := n) R).image MulOpposite.continuous_op)
  have h2 := (Units.isClosedEmbedding_embedProduct
    (α := Matrix (Fin n) (Fin n) ℂ)).isCompact_preimage h1
  convert h2 using 1
  ext g
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h, _, h', rfl⟩
  · rintro ⟨h, x, h', hx⟩
    exact ⟨h, by rw [← MulOpposite.op_injective hx]; exact h'⟩

/-- the displacement function -/
noncomputable def phi (g k : GL (Fin n) ℂ) : ℝ := N (k * g).val + N ((k * g)⁻¹).val

lemma phi_cont : Continuous (fun p : GL (Fin n) ℂ × GL (Fin n) ℂ => phi p.1 p.2) := by
  unfold phi
  refine Continuous.add ?_ ?_
  · exact N_cont.comp (Units.continuous_val.comp (continuous_snd.mul continuous_fst))
  · exact N_cont.comp (Units.continuous_val.comp (continuous_snd.mul continuous_fst).inv)

lemma unit_star {u : GL (Fin n) ℂ} (hu : star u * u = 1) : u.valᴴ * u.val = 1 := by
  have := congrArg Units.val hu
  rwa [Units.val_mul, Units.coe_star, star_eq_conjTranspose] at this

lemma phi_unit {g y k₁ k u : GL (Fin n) ℂ} (hu : star u * u = 1) (hkg : k * g = y * u) :
    phi y k₁ = phi g (k₁ * k) := by
  have hu' := unit_star hu
  have hu'' : u.val * u.valᴴ = 1 := mul_eq_one_comm.1 hu'
  have hui : (u⁻¹).val = u.valᴴ := by
    rw [← Matrix.one_mul (u⁻¹).val, ← hu', Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e : k₁ * k * g = k₁ * y * u := by rw [mul_assoc, hkg, mul_assoc]
  have hu3 : (u⁻¹).valᴴ * (u⁻¹).val = 1 := by rw [hui, conjTranspose_conjTranspose, hu'']
  rw [phi, phi, e, mul_inv_rev _ u, Units.val_mul _ u, Units.val_mul u⁻¹, N_mul_right hu'',
    N_mul_left hu3]

lemma phi_strict {g r k₁ : GL (Fin n) ℂ} (hrs : star r = r) {m : ℝ}
    (a1 : phi g k₁ ≤ m) (a2 : phi (g * (r * r)) k₁ ≤ m) (a3 : m ≤ phi (g * r) k₁) :
    r * r = 1 := by
  have hrv : r.valᴴ = r.val := by
    have := congrArg Units.val hrs
    rwa [Units.coe_star, star_eq_conjTranspose] at this
  have hriv : (r⁻¹).valᴴ = (r⁻¹).val := by
    have h : star r⁻¹ = r⁻¹ := by rw [star_inv, hrs]
    have := congrArg Units.val h
    rwa [Units.coe_star, star_eq_conjTranspose] at this
  have b1 := N_par (k₁ * g).val r.val hrv
  have b2 := N_par' ((k₁ * g)⁻¹).val (r⁻¹).val hriv
  have c1 : (k₁ * (g * r)).val = (k₁ * g).val * r.val := by rw [← mul_assoc, Units.val_mul]
  have c2 : (k₁ * (g * (r * r))).val = (k₁ * g).val * (r.val * r.val) := by
    rw [← mul_assoc, Units.val_mul, Units.val_mul r r]
  have c3 : ((k₁ * (g * r))⁻¹).val = (r⁻¹).val * ((k₁ * g)⁻¹).val := by
    rw [← mul_assoc, mul_inv_rev _ r, Units.val_mul]
  have c4 : ((k₁ * (g * (r * r)))⁻¹).val = (r⁻¹).val * (r⁻¹).val * ((k₁ * g)⁻¹).val := by
    rw [← mul_assoc, mul_inv_rev _ (r * r), mul_inv_rev r r, Units.val_mul, Units.val_mul r⁻¹]
  rw [phi] at a1 a2 a3
  rw [c2, c4] at a2
  rw [c1, c3] at a3
  have hz := N_zero (X := (k₁ * g).val - (k₁ * g).val * (r.val * r.val)) (by linarith)
  have h5 : k₁ * g * (r * r) = k₁ * g := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul r r]
    exact (sub_eq_zero.1 hz).symm
  exact mul_eq_left.1 h5

lemma exists_min {G : Set (GL (Fin n) ℂ)} (hG : IsClosed G) (h1 : (1 : GL (Fin n) ℂ) ∈ G)
    {F : GL (Fin n) ℂ → ℝ} (hFc : Continuous F) (hF1 : ∀ g, N g.val + N (g⁻¹).val ≤ F g) :
    ∃ g ∈ G, ∀ x ∈ G, F g ≤ F x := by
  have hb : ∀ x, F x ≤ F 1 → x ∈ {g : GL (Fin n) ℂ | N g.val ≤ F 1 ∧ N (g⁻¹).val ≤ F 1} := by
    intro x hx
    have h := hF1 x
    have h2 := N_nonneg x.val
    have h3 := N_nonneg (x⁻¹).val
    constructor <;> linarith
  have hcpt := (compact_gl (n := n) (F 1)).inter_right
    (hG.inter (isClosed_le hFc (continuous_const (y := F 1))))
  obtain ⟨g, hg, hmin⟩ := hcpt.exists_isMinOn ⟨1, hb 1 le_rfl, h1, le_refl (F 1)⟩ hFc.continuousOn
  have hg1 : F g ≤ F 1 := hg.2.2
  refine ⟨g, hg.2.1, fun x hx => ?_⟩
  by_cases hx1 : F x ≤ F 1
  · exact isMinOn_iff.1 hmin x ⟨hb x hx1, hx, hx1⟩
  · exact hg1.trans (le_of_not_ge hx1)

lemma exists_F {K : Subgroup (GL (Fin n) ℂ)} (hK : IsCompact (K : Set (GL (Fin n) ℂ))) :
    ∃ F : GL (Fin n) ℂ → ℝ, Continuous F ∧ (∀ g, ∀ k ∈ K, phi g k ≤ F g) ∧
      ∀ g, ∃ k ∈ K, F g = phi g k := by
  have hpc : ∀ g : GL (Fin n) ℂ, Continuous (phi g) := by
    intro g
    refine Continuous.add ?_ ?_
    · exact N_cont.comp (Units.continuous_val.comp (continuous_id.mul continuous_const))
    · exact N_cont.comp (Units.continuous_val.comp (continuous_id.mul continuous_const).inv)
  have hu : Continuous (Function.uncurry (phi (n := n))) := phi_cont
  have hs : Continuous fun g => sSup (phi g '' (K : Set (GL (Fin n) ℂ))) :=
    IsCompact.continuous_sSup (f := phi) hK hu
  refine ⟨fun g => sSup (phi g '' (K : Set (GL (Fin n) ℂ))), hs, ?_, ?_⟩
  · intro g k hk
    exact le_csSup (hK.image (hpc g)).bddAbove (Set.mem_image_of_mem _ hk)
  · intro g
    obtain ⟨k, hk, he⟩ := IsCompact.exists_sSup_image_eq (f := phi g) hK ⟨1, K.one_mem⟩
      (hpc g).continuousOn
    exact ⟨k, hk, he⟩

/-- a compact subgroup of `G` is conjugate in `G` to a group of unitary matrices -/
lemma core {G K : Subgroup (GL (Fin n) ℂ)} (hG : Good G) (hK : IsCompact (K : Set (GL (Fin n) ℂ)))
    (hKG : K ≤ G) : ∃ g ∈ G, ∀ k ∈ K, star (g⁻¹ * k * g) * (g⁻¹ * k * g) = 1 := by
  obtain ⟨F, hFc, hle, hex⟩ := exists_F hK
  have hF1 : ∀ g, N g.val + N (g⁻¹).val ≤ F g := by
    intro g
    have h := hle g 1 K.one_mem
    rwa [phi, one_mul] at h
  obtain ⟨g, hgG, hmin⟩ := exists_min hG.closed G.one_mem hFc hF1
  refine ⟨g, hgG, fun k hk => ?_⟩
  obtain ⟨r, hrG, hrs, hu⟩ := polar hG
    (G.mul_mem (G.mul_mem (G.inv_mem hgG) (hKG hk)) hgG)
  have hkg : k * g = g * (r * r) * ((r * r)⁻¹ * (g⁻¹ * k * g)) := by
    rw [mul_assoc g, mul_inv_cancel_left, mul_assoc g⁻¹, mul_inv_cancel_left]
  obtain ⟨k₁, hk₁, he⟩ := hex (g * r)
  have a2 : phi (g * (r * r)) k₁ ≤ F g := by
    rw [phi_unit hu hkg]
    exact hle g _ (K.mul_mem hk₁ hk)
  have a3 : F g ≤ phi (g * r) k₁ := by
    rw [← he]
    exact hmin _ (G.mul_mem hgG hrG)
  have hrr := phi_strict hrs (hle g k₁ hk₁) a2 a3
  rw [hrr, inv_one, one_mul] at hu
  exact hu

lemma central {G : Subgroup (GL (Fin n) ℂ)} (hG : Good G) {z : GL (Fin n) ℂ}
    (hz : ∀ u ∈ G, star u * u = 1 → u * z = z * u) : ∀ A ∈ G, A * z = z * A := by
  intro A hA
  obtain ⟨V, l, hV, h⟩ := spectral A
  have hV' : V * star V = 1 := mul_eq_one_comm.1 hV
  have hm : E V l 1 ∈ G := h ▸ G.mul_mem (hG.star_mem A hA) hA
  have hE := hG.pow V l hV hm
  set B := star V * z * V with hB
  have hzB : z = V * B * star V := by
    rw [hB]
    calc z = (V * star V) * z * (V * star V) := by rw [hV']; simp
      _ = _ := by simp only [mul_assoc]
  have tr : ∀ s, Dg l s * B = B * Dg l s ↔ E V l s * z = z * E V l s := by
    intro s
    have e1 : E V l s * z = V * (Dg l s * B) * star V := by
      rw [E, hB]; simp only [mul_assoc]; rw [hV', mul_one]
    have e2 : z * E V l s = V * (B * Dg l s) * star V := by
      rw [E, hB]; simp only [← mul_assoc]; rw [hV', one_mul]
    rw [e1, e2, mul_left_inj, mul_right_inj]
  have ent : ∀ s, Dg l s * B = B * Dg l s ↔ ∀ i j,
      Complex.exp (s * l i) * B.val i j = B.val i j * Complex.exp (s * l j) := by
    intro s
    rw [Units.ext_iff, ← Matrix.ext_iff]
    simp only [Units.val_mul, Dg, diagonal_mul, mul_diagonal]
  have h1 : ∀ s : ℝ, Dg l (Complex.I * s) * B = B * Dg l (Complex.I * s) := by
    intro s
    rw [tr]
    refine hz _ (hE _) ?_
    rw [star_E, E_mul hV, ← E_zero hV l]
    congr 1
    simp
  have h2 : ∀ t, E V l t * z = z * E V l t := by
    intro t
    rw [← tr, ent]
    intro i j
    by_cases hb : B.val i j = 0
    · simp [hb]
    have hl : l i = l j := by
      by_contra hne
      have hne' : l i - l j ≠ 0 := sub_ne_zero.2 hne
      have h3 := (ent _).1 (h1 (Real.pi / (l i - l j))) i j
      rw [mul_comm (B.val i j)] at h3
      have h4 := mul_right_cancel₀ hb h3
      have h5 : Complex.exp (Complex.I * ((Real.pi / (l i - l j) : ℝ) : ℂ) * l i) =
          - Complex.exp (Complex.I * ((Real.pi / (l i - l j) : ℝ) : ℂ) * l j) := by
        have : Complex.I * ((Real.pi / (l i - l j) : ℝ) : ℂ) * l i =
            Complex.I * ((Real.pi / (l i - l j) : ℝ) : ℂ) * l j + Real.pi * Complex.I := by
          have h6 : (l i : ℂ) - l j ≠ 0 := by exact_mod_cast hne'
          push_cast
          field_simp
          ring
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [h5] at h4
      exact Complex.exp_ne_zero _ (self_eq_neg.1 h4.symm)
    rw [hl, mul_comm]
  have hU : star (A * E V l (-(1/2))) * (A * E V l (-(1/2))) = 1 := by
    have : star (A * E V l (-(1/2))) * (A * E V l (-(1/2))) =
        star (E V l (-(1/2))) * (star A * A) * E V l (-(1/2)) := by
      rw [star_mul]; simp only [mul_assoc]
    rw [this, h, star_E, E_mul hV, E_mul hV, ← E_zero hV l]
    congr 1
    simp
    norm_num
  have h3 := hz _ (G.mul_mem hA (hE _)) hU
  have hAe : A = A * E V l (-(1/2)) * E V l (1/2) := by
    rw [mul_assoc, E_mul hV, neg_add_cancel, E_zero hV, mul_one]
  rw [hAe, mul_assoc, h2, ← mul_assoc, h3, mul_assoc]

/-- `h G h⁻¹` -/
def Cj (G : Subgroup (GL (Fin n) ℂ)) (h : GL (Fin n) ℂ) : Subgroup (GL (Fin n) ℂ) :=
  G.comap (MulAut.conj h⁻¹).toMonoidHom

lemma mem_Cj {G : Subgroup (GL (Fin n) ℂ)} {h x : GL (Fin n) ℂ} :
    x ∈ Cj G h ↔ h⁻¹ * x * h ∈ G := by
  simp [Cj, Subgroup.mem_comap]

lemma good_Cj {G : Subgroup (GL (Fin n) ℂ)} {S : Set (MvPolynomial (Fin n × Fin n) ℂ)}
    (hS : ∀ g : GL (Fin n) ℂ,
      g ∈ G ↔ ∀ P ∈ S, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    {h : GL (Fin n) ℂ} (hh : ∀ g ∈ G, ∃ g' ∈ G, h * g' * h⁻¹ = star (h * g * h⁻¹)) :
    Good (Cj G h) where
  closed := by
    have h1 : IsClosed (G : Set (GL (Fin n) ℂ)) := by
      have : (G : Set (GL (Fin n) ℂ)) =
          ⋂ P ∈ S, {g | MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0} := by
        ext g; simp [hS g]
      rw [this]
      refine isClosed_biInter fun P _ => isClosed_eq ?_ continuous_const
      refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun ij => ?_)
      exact (Units.continuous_val).matrix_elem ij.1 ij.2
    have : (Cj G h : Set (GL (Fin n) ℂ)) = (fun x => h⁻¹ * x * h) ⁻¹' (G : Set (GL (Fin n) ℂ)) := by
      ext x; exact mem_Cj
    rw [this]
    exact h1.preimage (by fun_prop)
  star_mem := by
    intro x hx
    obtain ⟨g', hg', he⟩ := hh _ (mem_Cj.1 hx)
    have e : h * (h⁻¹ * x * h) * h⁻¹ = x := by group
    rw [e] at he
    rw [mem_Cj, ← he]
    have e2 : h⁻¹ * (h * g' * h⁻¹) * h = g' := by group
    rwa [e2]
  pow := by
    intro V l hV h1 s
    have hk : ∀ k : ℕ, E V l k ∈ Cj G h := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, E_zero hV]; exact Subgroup.one_mem _
      | succ k ih => rw [Nat.cast_succ, ← E_mul hV]; exact Subgroup.mul_mem _ ih h1
    have hv : ∀ s, (h⁻¹ * E V l s * h).val = ((h⁻¹).val * V.val) *
        diagonal (fun i => Complex.exp (s * l i)) * ((star V).val * h.val) := by
      intro s
      simp only [E, Units.val_mul, Dg, Matrix.mul_assoc]
    rw [mem_Cj, hS]
    intro P hP
    rw [hv]
    refine pow_poly _ _ l P (fun k => ?_) s
    have := (hS _).1 (mem_Cj.1 (hk k)) P hP
    rwa [hv] at this

/-- the unitary group inside `GL_n(ℂ)` -/
def Un (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {u | star u * u = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    have : star (a * b) * (a * b) = star b * (star a * a) * b := by
      rw [star_mul]; simp only [mul_assoc]
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [this, ha, mul_one, hb]
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq] at ha ⊢
    have h1 : a⁻¹ = star a := (eq_inv_of_mul_eq_one_left ha).symm
    rw [h1, star_star, ← h1, mul_inv_cancel]

lemma mem_Un {u : GL (Fin n) ℂ} : u ∈ Un n ↔ star u * u = 1 := Iff.rfl

lemma compact_Un {G : Subgroup (GL (Fin n) ℂ)} (hG : Good G) :
    IsCompact {u : GL (Fin n) ℂ | u ∈ G ∧ u ∈ Un n} := by
  have hc : IsClosed {u : GL (Fin n) ℂ | u ∈ G ∧ u ∈ Un n} := by
    refine hG.closed.inter (isClosed_eq (f := fun u : GL (Fin n) ℂ => star u * u) ?_
      continuous_const)
    fun_prop
  refine IsCompact.of_isClosed_subset (compact_gl (N (1 : Matrix (Fin n) (Fin n) ℂ))) hc ?_
  have key : ∀ u ∈ Un n, N u.val ≤ N (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro u hu
    have := N_mul_left (unit_star hu) 1
    rw [Matrix.mul_one] at this
    exact this.le
  rintro u ⟨_, hu⟩
  exact ⟨key u hu, key _ (Subgroup.inv_mem _ hu)⟩

end OMA.P_mo_231938_c2

open OMA.S_mo_231938_c2 OMA.P_mo_231938_c2

theorem OMA.solution : type_of% @OMA.S_mo_231938_c2.main := by
  rintro n G ⟨⟨S, hS⟩, h, hh⟩ K hK H hHK hd
  refine ⟨le_antisymm ?_ (Subgroup.centralizer_le hHK), le_antisymm ?_ ?_⟩
  · intro z hz
    rw [Subgroup.mem_centralizer_iff] at hz ⊢
    have hc : IsClosed {k : G | k * z = z * k} :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    intro k hk
    exact closure_minimal (s := (H : Set G)) hz hc (hd hk)
  · have hG := good_Cj hS hh
    have hKc : IsCompact (K : Set G) := hK.1
    set K' : Subgroup (GL (Fin n) ℂ) := Cj (K.map G.subtype) h with hK'
    have hK'c : IsCompact (K' : Set (GL (Fin n) ℂ)) := by
      have hf : Continuous (fun k : G => h * (k : GL (Fin n) ℂ) * h⁻¹) := by fun_prop
      convert hKc.image hf using 1
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk, he⟩ := mem_Cj.1 hx
        refine ⟨k, hk, ?_⟩
        change h * (G.subtype k) * h⁻¹ = x
        rw [he]; group
      · rintro ⟨k, hk, rfl⟩
        refine mem_Cj.2 ⟨k, hk, ?_⟩
        change (k : GL (Fin n) ℂ) = _
        group
    have hK'G : K' ≤ Cj G h := by
      intro x hx
      obtain ⟨k, hk, he⟩ := mem_Cj.1 hx
      exact mem_Cj.2 (he ▸ k.2)
    obtain ⟨g, hg, hgK⟩ := core hG hK'c hK'G
    set c := g⁻¹ * h with hc
    have hcG : ∀ x ∈ G, c * x * c⁻¹ ∈ Cj G h := by
      intro x hx
      have h1 : h * x * h⁻¹ ∈ Cj G h := mem_Cj.2 (by
        have : h⁻¹ * (h * x * h⁻¹) * h = x := by group
        rwa [this])
      have h2 := (Cj G h).mul_mem ((Cj G h).mul_mem ((Cj G h).inv_mem hg) h1) hg
      have : c * x * c⁻¹ = g⁻¹ * (h * x * h⁻¹) * g := by rw [hc]; group
      rwa [this]
    have hcG' : ∀ u ∈ Cj G h, c⁻¹ * u * c ∈ G := by
      intro u hu
      have h2 := mem_Cj.1 ((Cj G h).mul_mem ((Cj G h).mul_mem hg hu) ((Cj G h).inv_mem hg))
      have : c⁻¹ * u * c = h⁻¹ * (g * u * g⁻¹) * h := by rw [hc]; group
      rwa [this]
    let L : Subgroup G := (Un n).comap ((MulAut.conj c).toMonoidHom.comp G.subtype)
    have hLm : ∀ x : G, x ∈ L ↔ c * (x : GL (Fin n) ℂ) * c⁻¹ ∈ Un n := fun x => Iff.rfl
    have hLc : IsCompact (L : Set G) := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have hf : Continuous (fun u : GL (Fin n) ℂ => c⁻¹ * u * c) := by fun_prop
      convert (compact_Un hG).image hf using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨c * (y : GL (Fin n) ℂ) * c⁻¹, ⟨hcG _ y.2, (hLm y).1 hy⟩, ?_⟩
        change c⁻¹ * (c * (y : GL (Fin n) ℂ) * c⁻¹) * c = _
        group
      · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
        refine ⟨⟨c⁻¹ * u * c, hcG' u hu⟩, (hLm _).2 ?_, rfl⟩
        have : c * (c⁻¹ * u * c) * c⁻¹ = u := by group
        change c * (c⁻¹ * u * c) * c⁻¹ ∈ _
        rwa [this]
    have hKL : K ≤ L := by
      intro k hk
      rw [hLm, mem_Un]
      have h1 : h * (k : GL (Fin n) ℂ) * h⁻¹ ∈ K' := mem_Cj.2 ⟨k, hk, by
        change (k : GL (Fin n) ℂ) = _
        group⟩
      have h2 := hgK _ h1
      have : c * (k : GL (Fin n) ℂ) * c⁻¹ = g⁻¹ * (h * (k : GL (Fin n) ℂ) * h⁻¹) * g := by
        rw [hc]; group
      rwa [this]
    have hLK : L ≤ K := hK.2 hLc hKL
    intro z hz
    rw [Subgroup.mem_centralizer_iff] at hz
    have hw : ∀ u ∈ Cj G h, star u * u = 1 →
        u * (c * (z : GL (Fin n) ℂ) * c⁻¹) = (c * (z : GL (Fin n) ℂ) * c⁻¹) * u := by
      intro u hu huu
      have hx : (⟨c⁻¹ * u * c, hcG' u hu⟩ : G) ∈ L := by
        rw [hLm, mem_Un]
        have : c * (c⁻¹ * u * c) * c⁻¹ = u := by group
        change star (c * (c⁻¹ * u * c) * c⁻¹) * (c * (c⁻¹ * u * c) * c⁻¹) = 1
        rwa [this]
      have h1 := congrArg Subtype.val (hz _ (hLK hx))
      change c⁻¹ * u * c * (z : GL (Fin n) ℂ) = (z : GL (Fin n) ℂ) * (c⁻¹ * u * c) at h1
      calc _ = c * (c⁻¹ * u * c * (z : GL (Fin n) ℂ)) * c⁻¹ := by group
        _ = _ := by rw [h1]; group
    have hcen := central hG hw
    rw [Subgroup.mem_center_iff]
    intro y
    ext1
    change (y : GL (Fin n) ℂ) * (z : GL (Fin n) ℂ) = (z : GL (Fin n) ℂ) * (y : GL (Fin n) ℂ)
    have h1 := hcen _ (hcG _ y.2)
    calc _ = c⁻¹ * ((c * (y : GL (Fin n) ℂ) * c⁻¹) * (c * (z : GL (Fin n) ℂ) * c⁻¹)) * c := by group
      _ = _ := by rw [h1]; group
  · exact Subgroup.center_le_centralizer _
