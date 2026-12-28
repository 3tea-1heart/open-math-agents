import OMAStatements.S_mo_134280_c2

namespace OMA.P_mo_134280_c2

open OMA.S_mo_134280_c2 Matrix Finset

universe u

/-! ### The largest eigenvalue -/

section Eigen
variable {V : Type u} [Fintype V] [DecidableEq V]

lemma spec_fin (A : Matrix V V ℝ) (hA : A.IsHermitian) : (spectrum ℝ A).Finite := by
  rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.finite_range _

lemma rayleigh (A : Matrix V V ℝ) (hA : A.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ sSup (spectrum ℝ A) * (x ⬝ᵥ x) := by
  set c := sSup (spectrum ℝ A) with hc
  have h : (algebraMap ℝ (Matrix V V ℝ) c - A).PosSemidef := by
    rw [Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨?_, ?_⟩
    · refine Matrix.IsHermitian.sub ?_ hA
      rw [Matrix.algebraMap_eq_diagonal]
      exact Matrix.isHermitian_diagonal _
    · intro t ht
      rw [← spectrum.singleton_sub_eq] at ht
      obtain ⟨a, ha, b, hb, rfl⟩ := ht
      have := le_csSup (spec_fin A hA).bddAbove hb
      simp only [Set.mem_singleton_iff] at ha
      subst ha
      simp only [Set.mem_ofPred_eq]
      linarith
  have h2 := h.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul] at h2
  simp only [star_trivial, smul_eq_mul] at h2
  linarith

lemma exists_eig [Nonempty V] (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    ∃ v : V → ℝ, v ≠ 0 ∧ A *ᵥ v = sSup (spectrum ℝ A) • v := by
  have hne : (spectrum ℝ A).Nonempty := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.range_nonempty _
  have hm := hne.csSup_mem (spec_fin A hA)
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hm
  obtain ⟨v, hv⟩ := hm.exists_hasEigenvector
  exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩

end Eigen

/-! ### The quadratic form of the Laplacian -/

section Form
variable {V : Type u} [Fintype V]

def q (x : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b => (x a - x b) ^ 2, fun a b => by ring⟩

@[simp] lemma q_mk (x : V → ℝ) (a b : V) : q x s(a, b) = (x a - x b) ^ 2 := rfl

open scoped Classical in
noncomputable def Q (G : SimpleGraph V) (x : V → ℝ) : ℝ := x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)

open scoped Classical in
lemma Q_eq (G : SimpleGraph V) (x : V → ℝ) :
    Q G x = (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  rw [Q, ← G.lapMatrix_toLinearMap₂' ℝ x, Matrix.toLinearMap₂'_apply']

lemma Q_nonneg (G : SimpleGraph V) (x : V → ℝ) : 0 ≤ Q G x := by
  rw [Q_eq]
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by norm_num)
  split_ifs <;> positivity

lemma dot_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h0 fun h => hx (dotProduct_self_eq_zero.1 h.symm)

lemma le_lambda {G : SimpleGraph V} {x : V → ℝ} (hx : x ≠ 0) {c : ℝ}
    (h : c * (x ⬝ᵥ x) ≤ Q G x) : c ≤ lambdaMax G := by
  classical
  have := rayleigh _ (G.isHermitian_lapMatrix (R := ℝ)) x
  exact le_of_mul_le_mul_right (h.trans this) (dot_pos hx)

lemma lambda_eig [Nonempty V] (G : SimpleGraph V) : ∃ v : V → ℝ, v ≠ 0 ∧
    Q G v = lambdaMax G * (v ⬝ᵥ v) ∧ lambdaMax G * ∑ i, v i = 0 := by
  classical
  obtain ⟨v, hv, h⟩ := exists_eig _ (G.isHermitian_lapMatrix (R := ℝ))
  refine ⟨v, hv, ?_, ?_⟩
  · unfold Q lambdaMax
    rw [h, dotProduct_smul, smul_eq_mul]
  · have h1 : (fun _ => (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq,
        G.lapMatrix_mulVec_const_eq_zero, zero_dotProduct]
    rw [h, dotProduct_smul, smul_eq_mul] at h1
    simpa [dotProduct, lambdaMax] using h1

lemma one_edge [DecidableEq V] (x : V → ℝ) (e : Sym2 V) :
    ∑ i, ∑ j, (if s(i, j) = e then q x e else 0) = 2 * q x e := by
  induction e using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · subst hab; simp
    · have : ∀ i j, (if s(i, j) = s(a, b) then q x s(a, b) else 0) =
          (if i = a then if j = b then q x s(a, b) else 0 else 0) +
          (if i = b then if j = a then q x s(a, b) else 0 else 0) := by
        intro i j
        simp only [Sym2.eq_iff]
        split_ifs <;> grind
      simp_rw [this, sum_add_distrib]
      simp
      ring

lemma sum_edges [DecidableEq V] (x : V → ℝ) (E : Finset (Sym2 V)) :
    ∑ i, ∑ j, (if s(i, j) ∈ E then (x i - x j) ^ 2 else 0) = 2 * ∑ e ∈ E, q x e := by
  have : ∀ i j, (if s(i, j) ∈ E then (x i - x j) ^ 2 else 0) =
      ∑ e ∈ E, if s(i, j) = e then q x e else 0 := by
    intro i j; rw [Finset.sum_ite_eq]; simp
  simp_rw [this]
  rw [mul_sum, sum_congr rfl fun i _ => sum_comm, sum_comm]
  exact sum_congr rfl fun e _ => one_edge x e

lemma walk_sum {G : SimpleGraph V} (x : V → ℝ) {a b : V} (p : G.Walk a b) :
    (p.edges.map (q x)).sum =
      ∑ i ∈ range p.length, (x (p.getVert (i + 1)) - x (p.getVert i)) ^ 2 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, sum_range_succ', SimpleGraph.Walk.edges_cons,
      List.map_cons, List.sum_cons, ih]
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, q_mk]
    ring

lemma Q_split [DecidableEq V] {G : SimpleGraph V} {a : V} (p : G.Walk a a) (hp : p.IsCycle)
    (x : V → ℝ) :
    Q G x = Q (G.deleteEdges p.edgeSet) x +
      ∑ i ∈ range p.length, (x (p.getVert (i + 1)) - x (p.getVert i)) ^ 2 := by
  classical
  rw [← walk_sum, ← List.sum_toFinset _ hp.isCircuit.isTrail.edges_nodup, Q_eq, Q_eq]
  have h := sum_edges x p.edges.toFinset
  have : (∑ i, ∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) =
      (∑ i, ∑ j, if (G.deleteEdges p.edgeSet).Adj i j then (x i - x j) ^ 2 else 0) +
      ∑ i, ∑ j, (if s(i, j) ∈ p.edges.toFinset then (x i - x j) ^ 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h1 : s(i, j) ∈ p.edges → G.Adj i j := fun h => p.adj_of_mem_edges h
    have h2 : s(i, j) ∈ p.edgeSet ↔ s(i, j) ∈ p.edges := Iff.rfl
    simp only [SimpleGraph.deleteEdges_adj, h2, List.mem_toFinset]
    by_cases hh : s(i, j) ∈ p.edges
    · simp [hh, h1 hh]
    · simp [hh]
  rw [this, h]
  ring

lemma ham_inj [DecidableEq V] {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) : Set.InjOn p.getVert (range (Fintype.card V) : Set ℕ) := by
  have hl := hp.length_eq
  have h3 := hp.isCycle.three_le_length
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact hp.isCycle.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) hij

lemma ham_image [DecidableEq V] {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) : (range (Fintype.card V)).image p.getVert = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (ham_inj hp), card_range]

lemma ham_sum [DecidableEq V] {G : SimpleGraph V} {a : V} {p : G.Walk a a}
    (hp : p.IsHamiltonianCycle) (g : V → ℝ) :
    ∑ i ∈ range (Fintype.card V), g (p.getVert i) = ∑ v, g v := by
  rw [← ham_image hp, sum_image (ham_inj hp)]

end Form

/-! ### The discrete Wirtinger inequality -/

section Wirtinger
open ZMod
open scoped ZMod ComplexConjugate

lemma parseval {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    ∑ k, ‖𝓕 f k‖ ^ 2 = n * ∑ j, ‖f j‖ ^ 2 := by
  have key : ∑ k, 𝓕 f k * conj (𝓕 f k) = n * ∑ j, f j * conj (f j) := by
    have h1 : ∀ k, 𝓕 f k * conj (𝓕 f k) =
        ∑ j, f j * (stdAddChar (-(j * k)) * conj (𝓕 f k)) := by
      intro k
      conv_lhs => lhs; rw [ZMod.dft_apply]
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul]; ring
    simp_rw [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum]
    have h2 : ∑ k, stdAddChar (-(j * k)) * conj (𝓕 f k) = conj (𝓕 (𝓕 f) (-j)) := by
      rw [ZMod.dft_apply, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, map_mul, ← AddChar.map_neg_eq_conj]
      congr 2; ring
    rw [h2, ZMod.dft_dft]
    simp
    ring
  have h : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h] at key
  exact_mod_cast key

lemma cos_le {n k : ℕ} (hk : 1 ≤ k) (hn : k < n) :
    Real.cos (2 * Real.pi * k / n) ≤ Real.cos (2 * Real.pi / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi := Real.pi_pos
  have aux : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ n →
      Real.cos (2 * Real.pi * m / n) ≤ Real.cos (2 * Real.pi / n) := by
    intro m h1 h2
    have h1' : (1 : ℝ) ≤ m := by exact_mod_cast h1
    have h2' : (2 : ℝ) * m ≤ n := by exact_mod_cast h2
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hn0]; nlinarith
    · rw [div_le_div_iff_of_pos_right hn0]; nlinarith
  rcases le_total (2 * k) n with h | h
  · exact aux k hk h
  · have := aux (n - k) (by omega) (by omega)
    have e : 2 * Real.pi * ((n - k : ℕ) : ℝ) / n = 2 * Real.pi - 2 * Real.pi * k / n := by
      rw [Nat.cast_sub hn.le]; field_simp
    rwa [e, Real.cos_two_pi_sub] at this

lemma char_norm {n : ℕ} [NeZero n] (k : ZMod n) (hk : k ≠ 0) :
    2 - 2 * Real.cos (2 * Real.pi / n) ≤ ‖(stdAddChar k : ℂ) - 1‖ ^ 2 := by
  have h1 : (stdAddChar k : ℂ) = Complex.exp ((2 * Real.pi * k.val / n : ℝ) * Complex.I) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1; push_cast; ring
  have h2 : ‖(stdAddChar k : ℂ) - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * k.val / n) := by
    rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * k.val / n)]
  rw [h2]
  have := cos_le (n := n) (k := k.val)
    (Nat.one_le_iff_ne_zero.2 (by rwa [Ne, ZMod.val_eq_zero])) k.val_lt
  linarith

lemma wirtinger_zmod {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (h0 : ∑ j, f j = 0) :
    (2 - 2 * Real.cos (2 * Real.pi / n)) * ∑ j, ‖f j‖ ^ 2 ≤ ∑ j, ‖f (j + 1) - f j‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : ∀ k, 𝓕 (fun j => f (j + 1) - f j) k = (stdAddChar k - 1) * 𝓕 f k := by
    intro k
    have e1 : ∑ j, stdAddChar (-(j * k)) • f (j + 1) =
        ∑ j, stdAddChar (-((j - 1) * k)) • f j :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => by simp)
    rw [ZMod.dft_apply, ZMod.dft_apply]
    simp_rw [smul_sub]
    rw [sum_sub_distrib, e1, sub_mul, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  have p1 := parseval f
  have p2 := parseval (fun j => f (j + 1) - f j)
  have h : (2 - 2 * Real.cos (2 * Real.pi / n)) * ∑ k, ‖𝓕 f k‖ ^ 2 ≤
      ∑ k, ‖𝓕 (fun j => f (j + 1) - f j) k‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [hs, norm_mul, mul_pow]
    by_cases hk : k = 0
    · subst hk
      rw [ZMod.dft_apply_zero, h0]; simp
    · exact mul_le_mul_of_nonneg_right (char_norm k hk) (by positivity)
  rw [p1, p2] at h
  refine le_of_mul_le_mul_left ?_ hn0
  linarith

lemma sum_zmod {n : ℕ} [NeZero n] (F : ℕ → ℝ) :
    ∑ j : ZMod n, F j.val = ∑ i ∈ range n, F i := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => exact Fin.sum_univ_eq_sum_range F (m + 1)

lemma wirtinger {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) (hf : f n = f 0)
    (h0 : ∑ i ∈ range n, f i = 0) :
    (2 - 2 * Real.cos (2 * Real.pi / n)) * ∑ i ∈ range n, f i ^ 2 ≤
      ∑ i ∈ range n, (f (i + 1) - f i) ^ 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have h := wirtinger_zmod (n := n) (fun j => (f j.val : ℂ)) (by
    have := sum_zmod (n := n) f
    rw [h0] at this
    exact_mod_cast this)
  have hstep : ∀ j : ZMod n, f (j + 1).val = f (j.val + 1) := by
    intro j
    have hv : (j + 1).val = (j.val + 1) % n := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp
    rcases (Nat.succ_le_of_lt j.val_lt).lt_or_eq with hlt | heq
    · rw [hv, Nat.mod_eq_of_lt hlt]
    · have heq' : j.val + 1 = n := heq
      rw [hv, heq', Nat.mod_self, hf]
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, hstep] at h
  rwa [sum_zmod (fun i => f i ^ 2), sum_zmod (fun i => (f (i + 1) - f i) ^ 2)] at h

end Wirtinger

/-! ### The lower bound -/

section Main
variable {V : Type u} [Fintype V] [DecidableEq V]

lemma cycle_form {G : SimpleGraph V} {a : V} {p : G.Walk a a} (hp : p.IsHamiltonianCycle)
    (x : V → ℝ) (h0 : ∑ v, x v = 0) :
    (2 - 2 * Real.cos (2 * Real.pi / Fintype.card V)) * (x ⬝ᵥ x) ≤
      ∑ i ∈ range p.length, (x (p.getVert (i + 1)) - x (p.getVert i)) ^ 2 := by
  have hl := hp.length_eq
  have h3 := hp.isCycle.three_le_length
  have h := wirtinger (n := Fintype.card V) (by omega) (fun i => x (p.getVert i))
    (by rw [← hl]; simp) (by rw [ham_sum hp x, h0])
  rw [ham_sum hp (fun v => x v ^ 2)] at h
  rw [hl]
  simpa [dotProduct, pow_two] using h

lemma lower {G : SimpleGraph V} {a : V} (p : G.Walk a a) (hp : p.IsHamiltonianCycle) :
    2 - 2 * Real.cos (2 * Real.pi / Fintype.card V) ≤
      lambdaMax G - lambdaMax (G.deleteEdges p.edgeSet) := by
  have : Nonempty V := ⟨a⟩
  set H := G.deleteEdges p.edgeSet with hH
  obtain ⟨x, hx, h0, hq⟩ : ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
      lambdaMax H * (x ⬝ᵥ x) ≤ Q H x := by
    obtain ⟨v, hv, h1, h2⟩ := lambda_eig H
    rcases mul_eq_zero.1 h2 with h | h
    · have h3 := hp.isCycle.three_le_length
      rw [hp.length_eq] at h3
      obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card (by omega) a
      refine ⟨Pi.single a 1 - Pi.single b 1, ?_, ?_, ?_⟩
      · intro h
        have := congrFun h a
        simp [hb.symm] at this
      · simp [sum_sub_distrib]
      · rw [h, zero_mul]; exact Q_nonneg _ _
    · exact ⟨v, hv, h, h1.ge⟩
  have h1 := cycle_form hp x h0
  have h2 := Q_split p hp.isCycle x
  have := le_lambda (G := G) hx
    (c := lambdaMax H + (2 - 2 * Real.cos (2 * Real.pi / Fintype.card V)))
    (by rw [h2, add_mul]; exact add_le_add hq h1)
  linarith

/-! ### Equality for the complete graph -/

lemma Q_top (x : V → ℝ) :
    Q (⊤ : SimpleGraph V) x = Fintype.card V * (x ⬝ᵥ x) - (∑ v, x v) ^ 2 := by
  classical
  rw [Q_eq]
  trans (∑ i, ∑ j, (x i * x i + x j * x j - 2 * (x i * x j))) / 2
  · congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]; ring
  · simp_rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    simp only [sum_const, card_univ, nsmul_eq_mul, dotProduct]
    have h : ∑ i, x i * ((Fintype.card V : ℝ) * x i) = Fintype.card V * ∑ i, x i * x i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h]
    ring

lemma lambda_top [Nonempty V] : lambdaMax (⊤ : SimpleGraph V) ≤ Fintype.card V := by
  obtain ⟨v, hv, h1, -⟩ := lambda_eig (⊤ : SimpleGraph V)
  rw [Q_top] at h1
  refine le_of_mul_le_mul_right ?_ (dot_pos hv)
  nlinarith [sq_nonneg (∑ i, v i)]

lemma exists_ham (hV : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : (⊤ : SimpleGraph V).Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 3 := ⟨_, (Nat.sub_add_cancel hV).symm⟩
  let e : Fin (m + 3) ≃ V := (Fintype.equivFinOfCardEq hm).symm
  let f : SimpleGraph.cycleGraph (m + 3) →g (⊤ : SimpleGraph V) :=
    ⟨e, fun {a b} h => by simpa using h.ne⟩
  refine ⟨_, (SimpleGraph.cycleGraph.cycle m).map f, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨(SimpleGraph.cycleGraph.isCycle_cycle (n := m)).map e.injective, ?_⟩
  rw [SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle, hm]

/-- The first cosine mode along the cycle. -/
lemma mode {n : ℕ} (hn : 3 ≤ n) :
    ∑ i ∈ range n, Real.cos (2 * Real.pi / n * i) = 0 ∧
    ∑ i ∈ range n, (Real.cos (2 * Real.pi / n * (i + 1 : ℕ)) - Real.cos (2 * Real.pi / n * i)) ^ 2 =
      (2 - 2 * Real.cos (2 * Real.pi / n)) * ∑ i ∈ range n, Real.cos (2 * Real.pi / n * i) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  set θ := 2 * Real.pi / n with hθ
  have hper : θ * n = 2 * Real.pi := by rw [hθ]; field_simp
  have hpi := Real.pi_pos
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 2 * Real.pi := by rw [← hper]; nlinarith
  have hc : Real.cos θ ≠ 1 := by
    intro h
    exact hθ0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθ1).1 h)
  have tel : ∀ F : ℕ → ℝ, F n = F 0 → ∑ i ∈ range n, F (i + 1) = ∑ i ∈ range n, F i := by
    intro F hF
    have := sum_range_sub F n
    rw [sum_sub_distrib, hF] at this
    linarith
  constructor
  · -- telescoping `sin (θ i)` against the sum
    have hC := tel (fun i => Real.cos (θ * i)) (by simp [hper])
    have hS := tel (fun i => Real.sin (θ * i)) (by simp [hper])
    have e1 : ∀ i : ℕ, Real.cos (θ * (i + 1 : ℕ)) =
        Real.cos (θ * i) * Real.cos θ - Real.sin (θ * i) * Real.sin θ := by
      intro i; rw [← Real.cos_add]; congr 1; push_cast; ring
    have e2 : ∀ i : ℕ, Real.sin (θ * (i + 1 : ℕ)) =
        Real.sin (θ * i) * Real.cos θ + Real.cos (θ * i) * Real.sin θ := by
      intro i; rw [← Real.sin_add]; congr 1; push_cast; ring
    simp only [e1, e2, sum_sub_distrib, sum_add_distrib, ← sum_mul] at hC hS
    set A := ∑ i ∈ range n, Real.cos (θ * i)
    set B := ∑ i ∈ range n, Real.sin (θ * i)
    have h1 : A * (2 - 2 * Real.cos θ) = 0 := by
      linear_combination (Real.cos θ - 1) * hC + Real.sin θ * hS - A * Real.sin_sq_add_cos_sq θ
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (by linarith) hc
  · have hT := tel (fun i => Real.cos (θ * i) ^ 2) (by simp [hper])
    have hU := tel (fun i => Real.cos (θ * i) * Real.sin (θ * i)) (by simp [hper])
    have e1 : ∀ i : ℕ, Real.cos (θ * (i + 1 : ℕ)) =
        Real.cos (θ * i) * Real.cos θ - Real.sin (θ * i) * Real.sin θ := by
      intro i; rw [← Real.cos_add]; congr 1; push_cast; ring
    have e2 : ∀ i : ℕ, Real.sin (θ * (i + 1 : ℕ)) =
        Real.sin (θ * i) * Real.cos θ + Real.cos (θ * i) * Real.sin θ := by
      intro i; rw [← Real.sin_add]; congr 1; push_cast; ring
    set c := Real.cos θ
    set s := Real.sin θ
    have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    set P := ∑ i ∈ range n, Real.cos (θ * i) ^ 2 with hP
    set R := ∑ i ∈ range n, Real.cos (θ * i) * Real.sin (θ * i) with hR
    set T := ∑ i ∈ range n, Real.sin (θ * i) ^ 2 with hT'
    have f1 : ∑ i ∈ range n, Real.cos (θ * (i + 1 : ℕ)) ^ 2 =
        c ^ 2 * P - 2 * c * s * R + s ^ 2 * T := by
      rw [hP, hR, hT', mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [e1]; ring
    have f2 : ∑ i ∈ range n, Real.cos (θ * (i + 1 : ℕ)) * Real.sin (θ * (i + 1 : ℕ)) =
        (c ^ 2 - s ^ 2) * R + c * s * P - c * s * T := by
      rw [hP, hR, hT', mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [e1, e2]; ring
    have f3 : ∑ i ∈ range n, (Real.cos (θ * (i + 1 : ℕ)) - Real.cos (θ * i)) ^ 2 =
        c ^ 2 * P - 2 * c * s * R + s ^ 2 * T + P - 2 * c * P + 2 * s * R := by
      rw [← f1, hP, hR, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [e1]; ring
    rw [f1] at hT
    rw [f2] at hU
    have g1 : s ^ 2 * (P - T) + 2 * c * s * R = 0 := by linear_combination -hT + P * hcs
    have g2 : 2 * s ^ 2 * R - c * s * (P - T) = 0 := by linear_combination -hU + R * hcs
    have g3 : s * R = 0 := by
      linear_combination c / 2 * g1 + s / 2 * g2 - s * R * hcs
    rw [f3]
    linear_combination hT + 2 * g3

lemma equality {a : V} (p : (⊤ : SimpleGraph V).Walk a a) (hp : p.IsHamiltonianCycle) :
    lambdaMax (⊤ : SimpleGraph V) - lambdaMax ((⊤ : SimpleGraph V).deleteEdges p.edgeSet) =
      2 - 2 * Real.cos (2 * Real.pi / Fintype.card V) := by
  have : Nonempty V := ⟨a⟩
  refine le_antisymm ?_ (lower p hp)
  have hl := hp.length_eq
  have h3 := hp.isCycle.three_le_length
  rw [hl] at h3
  set n := Fintype.card V with hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsurj : ∀ v, ∃ i, i < n ∧ p.getVert i = v := by
    intro v
    have := mem_univ v
    rw [← ham_image hp] at this
    simpa using this
  choose idx hidx hidx' using hsurj
  let x : V → ℝ := fun v => Real.cos (2 * Real.pi / n * idx v)
  have hx : ∀ i, i ≤ n → x (p.getVert i) = Real.cos (2 * Real.pi / n * i) := by
    have hlt : ∀ i, i < n → x (p.getVert i) = Real.cos (2 * Real.pi / n * i) := by
      intro i hi
      have : idx (p.getVert i) = i :=
        ham_inj hp (by simpa using hidx _) (by simpa using hi) (hidx' _)
      simp only [x, this]
    intro i hi
    rcases hi.lt_or_eq with h | h
    · exact hlt i h
    · have h0 := hlt 0 (by omega)
      have e : 2 * Real.pi / n * (n : ℝ) = 2 * Real.pi := by field_simp
      rw [h, e, Real.cos_two_pi, ← hl, SimpleGraph.Walk.getVert_length]
      simpa using h0
  obtain ⟨m1, m2⟩ := mode h3
  have s1 : ∑ v, x v = 0 := by
    rw [← ham_sum hp, ← m1]
    exact sum_congr rfl fun i hi => hx i (mem_range.1 hi).le
  have s2 : x ⬝ᵥ x = ∑ i ∈ range n, Real.cos (2 * Real.pi / n * i) ^ 2 := by
    rw [dotProduct, ← ham_sum hp (fun v => x v * x v)]
    exact sum_congr rfl fun i hi => by rw [hx i (mem_range.1 hi).le]; ring
  have s3 : ∑ i ∈ range p.length, (x (p.getVert (i + 1)) - x (p.getVert i)) ^ 2 =
      (2 - 2 * Real.cos (2 * Real.pi / n)) * (x ⬝ᵥ x) := by
    rw [s2, ← m2, hl]
    exact sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      rw [hx i this.le, hx (i + 1) this]
  have hne : x ≠ 0 := by
    intro h
    have h0 := hx 0 (by omega)
    rw [h] at h0
    simp at h0
  have hs := Q_split p hp.isCycle x
  rw [s3, Q_top, s1, ← hn] at hs
  have hle := le_lambda (G := (⊤ : SimpleGraph V).deleteEdges p.edgeSet) hne
    (c := n - (2 - 2 * Real.cos (2 * Real.pi / n))) (by linarith)
  have ht := lambda_top (V := V)
  rw [← hn] at ht
  linarith

end Main

end OMA.P_mo_134280_c2

theorem OMA.solution : type_of% @OMA.S_mo_134280_c2.main := by
  intro V _ _ hV
  refine ⟨fun G a C hC => OMA.P_mo_134280_c2.lower C hC, ?_⟩
  obtain ⟨a, p, hp⟩ := OMA.P_mo_134280_c2.exists_ham hV
  exact ⟨⊤, a, p, hp, OMA.P_mo_134280_c2.equality p hp⟩
