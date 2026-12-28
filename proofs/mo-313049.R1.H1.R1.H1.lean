import OMAReductions.R_mo_313049_R1_H1_R1

/-!
# Proof of `mo-313049.R1.H1.R1.H1`

1. **Integrality of degree-0 bundle characters (`bundle_deg0_int`):**
   Given `IsBundleCharacter b` witnessed by a continuous projection family `P : C(Y, Mat n)`,
   evaluate at the point `y₀ = s (stdSimplex0_pt)`. The Hermitian idempotent `M = P y₀` has
   eigenvalues in `{0, 1}`, so its spectral decomposition splits `M` into a finite sum of
   `r` orthogonal rank-1 projections `Q : Fin r → Line n`. Pulling back to `Z = Unit` via the
   constant map `f = const y₀` and constant line maps `L j = const (Q j)` yields
   `b 0 s = (r : ℚ) = ((r : ℤ) : ℚ)`.

2. **Trivial rank-1 line character (`trivialChar`):**
   Define `c 0 = fun _ => 1` and `c (k + 1) = 0`. Then `IsCocycle c`, and for any cocycle `b`
   cohomologous to `c` in every even degree:
   - `b 0 = c 0`, so `b 0 s = 1`;
   - `IsIntegralClass b` (using `a = 1` in degree `0` and `a = 0` in degrees `2k + 2`);
   - `IsBundleCharacter b`, witnessed by `n = 1`, `P = const 1`, and `a = 0 : Cochain (Line 1) ℤ 2`
     (since `Line 1` is a subsingleton, `H²(Line 1; ℤ) = 0` so `GeneratesH2 0`, and any splitting
     over a nonempty base `Z` forces `r = 1` by taking traces).
-/

open OMA.S_mo_313049

private noncomputable def stdSimplexPt (d : ℕ) : stdSimplex ℝ (Fin (d + 1)) :=
  ⟨Pi.single 0 1,
    fun i => by by_cases h : i = 0 <;> simp [h],
    by simp⟩

private lemma stdSimplex0_eq (x y : stdSimplex ℝ (Fin 1)) : x = y := by
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hx := x.2.2
  have hy := y.2.2
  simp only [Fin.sum_univ_one] at hx hy
  exact hx.trans hy.symm

private lemma hermitian_proj_decomp {n : ℕ} {M : Mat n} (hM : IsProjection M) :
    ∃ (r : ℕ) (Q : Fin r → Line n), ∑ i : Fin r, (Q i).val = M := by
  classical
  have hH : M.IsHermitian := hM.1
  let b := hH.eigenvectorBasis
  let P : Fin n → Mat n := fun i => Matrix.of fun a c => (b i a) * star (b i c)
  have hP_herm : ∀ i, (P i).conjTranspose = P i := by
    intro i
    ext a c
    simp [P, Matrix.conjTranspose_apply, mul_comm]
  have hP_inner : ∀ i j, ∑ c : Fin n, star (b i c) * (b j c) = if i = j then 1 else 0 := by
    intro i j
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    have hinner : inner ℂ (b i) (b j) = ∑ c : Fin n, star (b i c) * (b j c) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [RCLike.inner_apply, mul_comm]
    rw [← hinner]
    exact horth
  have hP_idem : ∀ i, P i * P i = P i := by
    intro i
    ext a c
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    have hfact : ∑ x : Fin n, b i a * star (b i x) * (b i x * star (b i c)) =
        (b i a * star (b i c)) * ∑ x : Fin n, star (b i x) * b i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfact, hP_inner i i, if_pos rfl, mul_one]
  have hP_trace : ∀ i, (P i).trace = 1 := by
    intro i
    simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply]
    have hcomm : ∑ x : Fin n, b i x * star (b i x) = ∑ x : Fin n, star (b i x) * b i x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [hcomm, hP_inner i i, if_pos rfl]
  have hP_mulVec : ∀ i j, (P i).mulVec (b j).ofLp = if i = j then (b i).ofLp else 0 := by
    intro i j
    ext a
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    have hfact : ∑ x : Fin n, b i a * star (b i x) * (b j).ofLp x =
        b i a * ∑ x : Fin n, star (b i x) * b j x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfact, hP_inner i j]
    split_ifs <;> simp
  have heig_zero_one : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hv1 : M.mulVec (b i).ofLp = ((hH.eigenvalues i : ℝ) : ℂ) • (b i).ofLp :=
      hH.mulVec_eigenvectorBasis i
    have hv2 : M.mulVec (M.mulVec (b i).ofLp) = M.mulVec (b i).ofLp := by
      rw [Matrix.mulVec_mulVec, hM.2]
    rw [hv1, Matrix.mulVec_smul, hv1, smul_smul] at hv2
    have hne : (b i).ofLp ≠ 0 := by
      intro h0
      have h1 := hP_inner i i
      rw [if_pos rfl] at h1
      have hsum0 : ∑ c : Fin n, star (b i c) * (b i c) = 0 := by
        apply Finset.sum_eq_zero
        intro c _
        have hc : b i c = 0 := congr_fun h0 c
        simp [hc]
      rw [hsum0] at h1
      exact zero_ne_one h1
    have hsc : ((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ) =
        ((hH.eigenvalues i : ℝ) : ℂ) := by
      by_contra hneq
      have hsub : (((hH.eigenvalues i : ℝ) : ℂ) * ((hH.eigenvalues i : ℝ) : ℂ) -
          ((hH.eigenvalues i : ℝ) : ℂ)) • (b i).ofLp = 0 := by
        rw [sub_smul, hv2, sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · exact hneq (sub_eq_zero.mp h)
      · exact hne h
    have hreal : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      exact_mod_cast hsc
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Fin n) := Finset.univ.filter (fun i => hH.eigenvalues i = 1)
  have hsum_eq : ∑ i ∈ S, P i = M := by
    have hmul_b : ∀ j : Fin n, (∑ i ∈ S, P i).mulVec (b j).ofLp = M.mulVec (b j).ofLp := by
      intro j
      rw [Matrix.sum_mulVec]
      have hlhs : ∑ i ∈ S, (P i).mulVec (b j).ofLp = if j ∈ S then (b j).ofLp else 0 := by
        by_cases hj : j ∈ S
        · rw [if_pos hj, Finset.sum_eq_single j]
          · rw [hP_mulVec j j, if_pos rfl]
          · intro i _ hij
            rw [hP_mulVec i j, if_neg hij]
          · intro hj'; exact (hj' hj).elim
        · rw [if_neg hj]
          apply Finset.sum_eq_zero
          intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          rw [hP_mulVec i j, if_neg hij]
      rw [hlhs, hH.mulVec_eigenvectorBasis j]
      rcases heig_zero_one j with h0 | h1
      · have hj : j ∉ S := by simp [S, h0]
        rw [if_neg hj, h0]
        simp
      · have hj : j ∈ S := by simp [S, h1]
        rw [if_pos hj, h1]
        simp [b]
    have hmul_all : ∀ x : EuclideanSpace ℂ (Fin n),
        (∑ i ∈ S, P i).mulVec x.ofLp = M.mulVec x.ofLp := by
      intro x
      have hx : x = ∑ j : Fin n, inner ℂ (b j) x • b j := (b.sum_repr' x).symm
      have hxof : x.ofLp = ∑ j : Fin n, inner ℂ (b j) x • (b j).ofLp := by
        conv_lhs => rw [hx]
        ext a
        simp
      rw [hxof, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hmul_b j]
    ext a c
    have heq := congr_fun (hmul_all (WithLp.toLp 2 (Pi.single c (1 : ℂ)))) a
    simpa [Matrix.mulVec_single] using heq
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun j => ⟨P (e j).val, ⟨hP_herm _, hP_idem _⟩, hP_trace _⟩, ?_⟩
  rw [← hsum_eq]
  simpa using (Finset.sum_equiv e (by simp) (fun _ _ => rfl)).trans (Finset.sum_coe_sort S P)

private lemma bundle_deg0_int {Y : Type} [TopologicalSpace Y] (s : Simplex Y 0)
    (b : EvenCochains Y) (hb : IsBundleCharacter b) : ∃ z : ℤ, b 0 s = z := by
  obtain ⟨_, n, P, a, hPproj, _, hsplit⟩ := hb
  let y₀ : Y := s (stdSimplexPt 0)
  obtain ⟨r, Q, hQ⟩ := hermitian_proj_decomp (hPproj y₀)
  let f : C(Unit, Y) := ContinuousMap.const Unit y₀
  let L : Fin r → C(Unit, Line n) := fun j => ContinuousMap.const Unit (Q j)
  have hsum : ∀ u : Unit, ∑ j : Fin r, (L j u).val = P (f u) := fun _ => hQ
  have h0 := hsplit Unit f r L hsum 0
  change (fun t : Simplex Unit 0 => b 0 (f.comp t)) =
      (fun t : Simplex Unit 0 => ∑ j : Fin r, lineTerm a 0 ((L j).comp t)) at h0
  let t₀ : Simplex Unit 0 := ContinuousMap.const _ ()
  have hft : f.comp t₀ = s := by
    ext x
    simp [f, t₀, y₀, stdSimplex0_eq x (stdSimplexPt 0)]
  have hev := congr_fun h0 t₀
  rw [hft] at hev
  refine ⟨(r : ℤ), ?_⟩
  rw [hev]
  simp [lineTerm]

private lemma coboundary_zero_eq {Y R : Type} [TopologicalSpace Y] [CommRing R] {d : ℕ} :
    coboundary (0 : Cochain Y R d) = 0 := by
  funext t
  simp [coboundary]

private lemma coboundary_const_deg0 {Y R : Type} [TopologicalSpace Y] [CommRing R] (r : R) :
    coboundary (fun _ : Simplex Y 0 => r) = 0 := by
  funext t
  simp [coboundary, Fin.sum_univ_two]

private lemma coboundary_neg {Y R : Type} [TopologicalSpace Y] [CommRing R] {d : ℕ}
    (g : Cochain Y R d) : coboundary (-g) = -coboundary g := by
  funext t
  simp [coboundary, Finset.sum_neg_distrib]

private lemma coboundary_comp {Z Y R : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    [CommRing R] {d : ℕ} (f : C(Z, Y)) (g : Cochain Y R d) :
    coboundary (fun t : Simplex Z d => g (f.comp t)) =
      fun t : Simplex Z (d + 1) => coboundary g (f.comp t) := by
  funext t
  simp only [coboundary, restrictSimplex]
  rfl

private def line1Pt : Line 1 :=
  ⟨1, ⟨by simp [IsProjection], by simp [Matrix.trace]⟩⟩

private lemma line1_eq (p q : Line 1) : p = q := by
  apply Subtype.ext
  ext i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi
  subst hj
  have hp := p.2.2
  have hq := q.2.2
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] at hp hq
  exact hp.trans hq.symm

private lemma generatesH2_line1_zero : GeneratesH2 (0 : Cochain (Line 1) ℤ 2) := by
  refine ⟨coboundary_zero_eq, fun b _ => ⟨0, ?_⟩⟩
  let t₂ : Simplex (Line 1) 2 := ContinuousMap.const _ line1Pt
  let g : Cochain (Line 1) ℤ 1 := fun _ => b t₂
  refine ⟨g, ?_⟩
  funext t
  have ht : t = t₂ := ContinuousMap.ext fun x => line1_eq (t x) line1Pt
  rw [ht]
  simp only [zero_smul, sub_zero, coboundary, g]
  rw [Fin.sum_univ_three]
  simp

private noncomputable def trivialChar (Y : Type) [TopologicalSpace Y] : EvenCochains Y
  | 0 => fun _ => 1
  | _ + 1 => 0

private lemma trivialChar_isCocycle (Y : Type) [TopologicalSpace Y] :
    IsCocycle (trivialChar Y) := by
  intro k
  cases k with
  | zero => exact coboundary_const_deg0 (1 : ℚ)
  | succ k => exact coboundary_zero_eq

theorem OMA.solution : OMA.R_mo_313049_R1_H1_R1.H1 := by
  intro Y _ s
  refine ⟨bundle_deg0_int s, trivialChar Y, trivialChar_isCocycle Y, ?_⟩
  intro b hb_coc hcoh
  have hb0 : b 0 = fun _ => 1 := (hcoh 0).symm
  have hb_succ : ∀ k : ℕ, ∃ g : Cochain Y ℚ (2 * k + 1), b (k + 1) = coboundary g := by
    intro k
    have hk := hcoh (k + 1)
    change ∃ g : Cochain Y ℚ (2 * k + 1), (0 : Cochain Y ℚ (2 * (k + 1))) - b (k + 1) = coboundary g at hk
    obtain ⟨g, hg⟩ := hk
    refine ⟨-g, ?_⟩
    rw [coboundary_neg, ← hg]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro k
    cases k with
    | zero =>
      refine ⟨fun _ => (1 : ℤ), coboundary_const_deg0 (1 : ℤ), ?_⟩
      change b 0 = fun _ => ((1 : ℤ) : ℚ)
      simpa using hb0
    | succ k =>
      obtain ⟨g, hg⟩ := hb_succ k
      refine ⟨0, coboundary_zero_eq, ?_⟩
      change ∃ h : Cochain Y ℚ (2 * k + 1), b (k + 1) - (fun _ => ((0 : ℤ) : ℚ)) = coboundary h
      refine ⟨g, ?_⟩
      change b (k + 1) - 0 = coboundary g
      rwa [sub_zero]
  · refine ⟨hb_coc, 1, ContinuousMap.const Y (1 : Mat 1), (0 : Cochain (Line 1) ℤ 2),
      fun _ => ⟨by simp, by simp⟩, generatesH2_line1_zero, ?_⟩
    intro Z _ f r L hL k
    by_cases hZ : Nonempty Z
    · obtain ⟨z₀⟩ := hZ
      have hr : r = 1 := by
        have hsum := congrArg (fun M : Mat 1 => M 0 0) (hL z₀)
        simp only [ContinuousMap.const_apply, Matrix.sum_apply, Matrix.one_apply_eq] at hsum
        have heach : ∀ i : Fin r, (L i z₀).val 0 0 = 1 := by
          intro i
          have htr := (L i z₀).2.2
          simpa [Matrix.trace, Matrix.diag] using htr
        simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hsum
        exact_mod_cast hsum
      subst hr
      cases k with
      | zero =>
        change (fun t : Simplex Z 0 => b 0 (f.comp t)) =
            (fun t : Simplex Z 0 => ∑ i : Fin 1, lineTerm (0 : Cochain (Line 1) ℤ 2) 0 ((L i).comp t))
        funext t
        rw [hb0]
        simp [lineTerm]
      | succ k =>
        obtain ⟨g, hg⟩ := hb_succ k
        change ∃ h : Cochain Z ℚ (2 * k + 1),
          (fun t => b (k + 1) (f.comp t)) -
          (fun t => ∑ i : Fin 1, lineTerm (0 : Cochain (Line 1) ℤ 2) (k + 1) ((L i).comp t)) =
          coboundary h
        refine ⟨fun t => g (f.comp t), ?_⟩
        rw [coboundary_comp, ← hg]
        funext t
        have hlt0 : ∀ i : Fin 1, lineTerm (0 : Cochain (Line 1) ℤ 2) (k + 1) ((L i).comp t) = 0 := by
          intro i
          simp [lineTerm]
        simp [hlt0]
    · cases k with
      | zero =>
        change (fun t : Simplex Z 0 => b 0 (f.comp t)) = _
        funext t
        exact (hZ ⟨t (stdSimplexPt 0)⟩).elim
      | succ k =>
        change ∃ h : Cochain Z ℚ (2 * k + 1), _
        refine ⟨0, ?_⟩
        funext t
        exact (hZ ⟨t (stdSimplexPt (2 * (k + 1)))⟩).elim
  · rw [hb0]
