import OMAStatements.S_mo_482122_c2

namespace OMA.P_mo_482122_c2

open OMA.S_mo_482122_c2
open scoped Matrix ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

lemma starz {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  have := Complex.conj_mul' z
  rw [hz] at this
  simpa using this

lemma zstar {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by rw [mul_comm]; exact starz hz

lemma U1 {p : Mat n} (h : p ∈ U n) : pᴴ * p = 1 := Matrix.mem_unitaryGroup_iff'.1 h
lemma U2 {p : Mat n} (h : p ∈ U n) : p * pᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 h
lemma SU_U {p : Mat n} (h : p ∈ SU n) : p ∈ U n := (Matrix.mem_specialUnitaryGroup_iff.1 h).1

lemma star_SU {p : Mat n} (h : p ∈ SU n) : pᴴ ∈ SU n := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at *
  refine ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact U1 h.1
  · rw [Matrix.det_conjTranspose, h.2]; simp

lemma psi_mem {w : Mat n} (hw : w ∈ SU n) {z : ℂ} (hz : ‖z‖ = 1) : psi (w, z) ∈ U n := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [psi, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [starz hz, U1 (SU_U hw), one_smul]

lemma dpsi_eq (w : Mat n) (z : ℂ) (v : Mat n × ℂ) :
    dpsi (w, z) v = star v.2 • w + star z • v.1 := by
  have h1 : HasFDerivAt (fun q : Mat n × ℂ => star q.2)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ (Mat n) ℂ)) (w, z) :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ (Mat n) ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Mat n × ℂ => q.1)
      (ContinuousLinearMap.fst ℝ (Mat n) ℂ) (w, z) :=
    (ContinuousLinearMap.fst ℝ (Mat n) ℂ).hasFDerivAt
  have h3 := h1.smul h2
  have h4 : dpsi (w, z) = _ := congrArg DFunLike.coe h3.fderiv
  rw [h4, add_comm]
  rfl

lemma key {w : Mat n} (hw : w ∈ SU n) {z : ℂ} (hz : ‖z‖ = 1) (v : Mat n × ℂ) :
    (psi (w, z))ᴴ * dpsi (w, z) v = wᴴ * v.1 + (z * star v.2) • (1 : Mat n) := by
  rw [dpsi_eq]
  simp only [psi, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_add, smul_smul]
  rw [starz hz, U1 (SU_U hw), one_smul, add_comm, mul_comm z]

lemma scal_add (hn : 1 ≤ n) {A : Mat n} (hA : A.trace = 0) (c : ℂ) :
    scalarPart (A + c • (1 : Mat n)) = c := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  simp [scalarPart, Matrix.trace_add, Matrix.trace_smul, hA, this]

lemma free_add (hn : 1 ≤ n) {A : Mat n} (hA : A.trace = 0) (c : ℂ) :
    traceFreePart (A + c • (1 : Mat n)) = A := by
  rw [traceFreePart, scal_add hn hA]; simp

lemma free_scal (A : Mat n) : A = traceFreePart A + scalarPart A • (1 : Mat n) := by
  simp [traceFreePart]

lemma star_scal {A : Mat n} (hA : A ∈ lieU n) : star (scalarPart A) = - scalarPart A := by
  have h : star A.trace = - A.trace := by
    rw [← Matrix.trace_conjTranspose, show Aᴴ = -A from hA, Matrix.trace_neg]
  simp only [scalarPart, star_div₀, h, star_natCast, neg_div]

lemma free_mem (hn : 1 ≤ n) {A : Mat n} (hA : A ∈ lieU n) : traceFreePart A ∈ lieSU n := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  constructor
  · rw [traceFreePart, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_scal hA,
      show Aᴴ = -A from hA, Matrix.conjTranspose_one, neg_smul]
    abel
  · simp [traceFreePart, scalarPart, Matrix.trace_sub, Matrix.trace_smul, this]

lemma mem_of {A : Mat n} (hA : A ∈ lieSU n) {c : ℂ} (hc : star c = -c) :
    A + c • (1 : Mat n) ∈ lieU n := by
  change (A + c • (1 : Mat n))ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1, hc, Matrix.conjTranspose_one,
    neg_smul]
  abel

lemma tan_star {z ζ : ℂ} (h : ζ ∈ tangentCircle z) : star (z * star ζ) = -(z * star ζ) := by
  have h : (star z * ζ).re = 0 := h
  apply Complex.ext <;> simp at h ⊢ <;> linarith

lemma tangent_one {A : Mat n} {k : Set (Mat n)} : A ∈ tangent k 1 ↔ A ∈ k := by
  simp [tangent]

lemma bij (hn : 1 ≤ n) {w : Mat n} (hw : w ∈ SU n) {z : ℂ} (hz : ‖z‖ = 1) :
    Set.BijOn (dpsi (w, z)) (tangent (lieSU n) w ×ˢ tangentCircle z)
      (tangent (lieU n) (psi (w, z))) := by
  have hp := psi_mem hw hz
  have canc : ∀ {p X Y : Mat n}, p ∈ U n → pᴴ * X = pᴴ * Y → X = Y := by
    intro p X Y hp h
    have := congrArg (fun M : Mat n => p * M) h
    simpa [← Matrix.mul_assoc, U2 hp] using this
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨h1, h2⟩
    change (psi (w, z))ᴴ * dpsi (w, z) v ∈ lieU n
    rw [key hw hz]
    exact mem_of h1 (tan_star h2)
  · rintro v ⟨h1, h2⟩ v' ⟨h1', h2'⟩ h
    have e := congrArg (fun M : Mat n => (psi (w, z))ᴴ * M) h
    simp only [key hw hz] at e
    have e1 := congrArg scalarPart e
    rw [scal_add hn h1.2, scal_add hn h1'.2] at e1
    have e2 := congrArg traceFreePart e
    rw [free_add hn h1.2, free_add hn h1'.2] at e2
    refine Prod.ext (canc (SU_U hw) e2) ?_
    have := congrArg (star z * ·) e1
    simp only [← mul_assoc, starz hz, one_mul] at this
    exact star_injective this
  · intro Y hY
    have hB : (psi (w, z))ᴴ * Y ∈ lieU n := hY
    set B := (psi (w, z))ᴴ * Y with hBdef
    have hwf : wᴴ * (w * traceFreePart B) = traceFreePart B := by
      rw [← Matrix.mul_assoc, U1 (SU_U hw), Matrix.one_mul]
    refine ⟨(w * traceFreePart B, z * star (scalarPart B)), ⟨?_, ?_⟩, ?_⟩
    · change wᴴ * (w * traceFreePart B) ∈ lieSU n
      rw [hwf]; exact free_mem hn hB
    · change (star z * (z * star (scalarPart B))).re = 0
      rw [← mul_assoc, starz hz, one_mul]
      have := congrArg Complex.re (star_scal hB)
      simp at this ⊢
      linarith
    · apply canc hp
      rw [key hw hz, ← hBdef]
      simp only [hwf, star_mul', star_star, ← mul_assoc, zstar hz, one_mul]
      exact (free_scal B).symm

lemma iso (hn : 1 ≤ n) {g : Mat n → Mat n → Mat n → ℝ} (hg : IsBiInvMetric (SU n) (lieSU n) g) :
    IsLocalIsometry g (inducedMetric g) := by
  intro w hw z hz
  refine ⟨psi_mem hw hz, bij hn hw hz, ?_⟩
  rintro v ⟨h1, h2⟩ v' ⟨h1', h2'⟩
  rw [inducedMetric, key hw hz, key hw hz, free_add hn h1.2, free_add hn h1'.2,
    scal_add hn h1.2, scal_add hn h1'.2, prodMetric]
  have e := hg.inv wᴴ (star_SU hw) 1 (one_mem _) w hw v.1 h1 v'.1 h1'
  simp only [Matrix.mul_one, U1 (SU_U hw)] at e
  rw [e]
  congr 1
  have : star (z * star v.2) * (z * star v'.2) = (star z * z) * star (star v.2 * v'.2) := by
    simp only [star_mul', star_star]; ring
  rw [this, starz hz, one_mul]
  simp

lemma surj (hn : 1 ≤ n) {p : Mat n} (hp : p ∈ U n) :
    ∃ w ∈ SU n, ∃ z : ℂ, ‖z‖ = 1 ∧ psi (w, z) = p := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq p.det (by omega : 0 < n)
  have hd : ‖p.det‖ = 1 := by
    have h := congrArg Matrix.det (U1 hp)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
    have := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at this
    nlinarith [norm_nonneg p.det]
  have hcn : ‖c‖ = 1 := by
    rw [← hc, norm_pow] at hd
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hd
  refine ⟨star c • p, ?_, star c, by simpa using hcn, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      simp only [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [starz hcn, U1 hp, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, ← hc, ← mul_pow, starz hcn, one_pow]
  · simp only [psi, star_star, smul_smul]
    rw [zstar hcn, one_smul]

lemma scal_lin (A B : Mat n) : scalarPart (A + B) = scalarPart A + scalarPart B := by
  simp [scalarPart, Matrix.trace_add, add_div]
lemma scal_smul (c : ℝ) (A : Mat n) : scalarPart (c • A) = c * scalarPart A := by
  simp [scalarPart, Matrix.trace_smul, mul_div_assoc]
lemma free_lin (A B : Mat n) : traceFreePart (A + B) = traceFreePart A + traceFreePart B := by
  simp only [traceFreePart, scal_lin, add_smul]; abel
lemma free_smul (c : ℝ) (A : Mat n) : traceFreePart (c • A) = c • traceFreePart A := by
  simp only [traceFreePart, scal_smul, smul_sub, ← smul_smul, Complex.coe_smul]

lemma biinv (hn : 1 ≤ n) {g : Mat n → Mat n → Mat n → ℝ}
    (hg : IsBiInvMetric (SU n) (lieSU n) g) :
    IsBiInvMetric (U n) (lieU n) (inducedMetric g) := by
  have T : ∀ {p X : Mat n}, X ∈ tangent (lieU n) p →
      traceFreePart (pᴴ * X) ∈ tangent (lieSU n) 1 := fun h => tangent_one.2 (free_mem hn h)
  have one := one_mem (SU n)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp X hX Y hY
    rw [inducedMetric, inducedMetric, hg.symm 1 one _ (T hX) _ (T hY)]
    congr 1
    simp; ring
  · intro p hp X hX X' hX' Y hY
    simp only [inducedMetric, Matrix.mul_add, free_lin, scal_lin]
    rw [hg.add 1 one _ (T hX) _ (T hX') _ (T hY), star_add, add_mul, Complex.add_re]
    ring
  · intro p hp c X hX Y hY
    simp only [inducedMetric, Matrix.mul_smul, free_smul, scal_smul]
    rw [hg.smul 1 one c _ (T hX) _ (T hY)]
    simp; ring
  · intro p hp X hX h0
    rw [inducedMetric]
    have hs : (star (scalarPart (pᴴ * X)) * scalarPart (pᴴ * X)).re
        = Complex.normSq (scalarPart (pᴴ * X)) := by
      simp [Complex.normSq_apply]
    rw [hs]
    by_cases h : traceFreePart (pᴴ * X) = 0
    · have hz : g 1 (traceFreePart (pᴴ * X)) (traceFreePart (pᴴ * X)) = 0 := by
        have := hg.smul 1 one 0 _ (T hX) _ (T hX)
        rwa [zero_smul, zero_mul, ← h] at this
      rw [hz, zero_add, Complex.normSq_pos]
      intro h'
      apply h0
      have e := free_scal (pᴴ * X)
      rw [h, h', zero_smul, add_zero] at e
      have := congrArg (fun M : Mat n => p * M) e
      simpa [← Matrix.mul_assoc, U2 hp] using this
    · have := hg.pos 1 one _ (T hX) h
      have := Complex.normSq_nonneg (scalarPart (pᴴ * X))
      linarith
  · intro a ha b hb p hp X hX Y hY
    obtain ⟨w, hw, z, hz, rfl⟩ := surj hn hb
    have conj : ∀ X : Mat n, (a * p * psi (w, z))ᴴ * (a * X * psi (w, z)) = wᴴ * (pᴴ * X) * w := by
      intro X
      simp only [psi, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_star,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [starz hz, one_smul]
      calc wᴴ * (pᴴ * aᴴ) * (a * X * w) = wᴴ * (pᴴ * ((aᴴ * a) * X)) * w := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [U1 ha, Matrix.one_mul]
    have sc : ∀ M : Mat n, scalarPart (wᴴ * M * w) = scalarPart M := by
      intro M
      rw [scalarPart, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U2 (SU_U hw), Matrix.one_mul,
        scalarPart]
    have fr : ∀ M : Mat n, traceFreePart (wᴴ * M * w) = wᴴ * traceFreePart M * w := by
      intro M
      rw [traceFreePart, sc, traceFreePart, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, U1 (SU_U hw)]
    rw [inducedMetric, conj, conj, sc, sc, fr, fr, inducedMetric]
    have e := hg.inv wᴴ (star_SU hw) w hw 1 one _ (T hX) _ (T hY)
    rw [Matrix.mul_one, U1 (SU_U hw)] at e
    rw [e]

lemma exp_shift (A : Mat n) (c : ℂ) :
    NormedSpace.exp (A + c • (1 : Mat n)) = Complex.exp c • NormedSpace.exp A := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right c)]
  have : (c • (1 : Mat n)) = Matrix.diagonal (fun _ => c) := by
    rw [Matrix.smul_one_eq_diagonal]
  rw [this, Matrix.exp_diagonal]
  have h2 : NormedSpace.exp (fun _ : Fin n => c) = fun _ => Complex.exp c := by
    ext i
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  rw [h2, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]

lemma eigen (hn : 1 ≤ n) {g : Mat n → Mat n → Mat n → ℝ} (f : Mat n → ℂ) (μ : ℝ)
    (h : IsEigenU (inducedMetric g) f μ) : IsEigenProd g (fun q => f (psi q)) μ := by
  intro A θ hA ho w hw z hz
  have hs : ∀ i, star (-(Complex.I * θ i)) = -(-(Complex.I * θ i)) := by
    intro i; simp
  have := h (fun i => A i + (-(Complex.I * θ i)) • (1 : Mat n)) (fun i => mem_of (hA i) (hs i))
    (by
      intro i j
      rw [← ho i j, inducedMetric]
      simp only [Matrix.conjTranspose_one, Matrix.one_mul]
      rw [free_add hn (hA i).2, free_add hn (hA j).2, scal_add hn (hA i).2, scal_add hn (hA j).2]
      congr 1
      simp)
    (psi (w, z)) (psi_mem hw hz)
  rw [← this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext t
  congr 1
  have e : t • (A i + (-(Complex.I * θ i)) • (1 : Mat n))
      = t • A i + (-(Complex.I * t * θ i)) • (1 : Mat n) := by
    rw [smul_add, ← Complex.coe_smul t ((-(Complex.I * θ i)) • (1 : Mat n)), smul_smul]
    congr 2; ring
  rw [e, exp_shift]
  simp only [psi, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [star_mul', mul_comm]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  simp

end OMA.P_mo_482122_c2

open OMA.S_mo_482122_c2 OMA.P_mo_482122_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_482122_c2.main := by
  intro n hn g hg
  refine ⟨biinv hn hg, iso hn hg, ?_, fun f _ μ _ h => eigen hn f μ h⟩
  intro G hG p hp X hX Y hY
  obtain ⟨w, hw, z, hz, rfl⟩ := surj hn hp
  obtain ⟨_, hb, hi⟩ := hG w hw z hz
  obtain ⟨_, _, hi'⟩ := iso hn hg w hw z hz
  obtain ⟨v, hv, rfl⟩ := hb.surjOn hX
  obtain ⟨v', hv', rfl⟩ := hb.surjOn hY
  rw [hi v hv v' hv', hi' v hv v' hv']
