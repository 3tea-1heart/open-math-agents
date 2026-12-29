import OMAStatements.S_mo_211839_c2

namespace OMA.P_mo_211839_c2
open OMA.S_mo_211839_c2 Polynomial

/-! ### The Zariski topology on the Grassmannian -/

lemma eval_smul_hom {ι : Type} {k : ℕ} {F : MvPolynomial ι ℂ} (hF : F.IsHomogeneous k) (a : ℂ)
    (v : ι → ℂ) : MvPolynomial.eval (a • v) F = a ^ k * MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i ∈ m.support, m i = k := by
    have := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma rep_mk {ι : Type} (v : ι → ℂ) (h : v ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ Projectivization.rep (Projectivization.mk ℂ v h) = a • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h
  exact ⟨a, a.ne_zero, ha.symm⟩

/-- A point of the Grassmannian given by a matrix. -/
noncomputable def pt {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℂ) (h : plucker A ≠ 0) :
    grassmannian d n :=
  ⟨(Projectivization.mk ℂ (plucker A) h : Projectivization ℂ ((Fin d ↪o Fin n) → ℂ)), A, h, rfl⟩

lemma exists_pt {d n : ℕ} (q : grassmannian d n) : ∃ A h, q = pt A h := by
  obtain ⟨q, A, h, rfl⟩ := q
  exact ⟨A, h, rfl⟩

lemma pt_eq {d n : ℕ} {A B : Matrix (Fin d) (Fin n) ℂ} (hA : plucker A ≠ 0) (hB : plucker B ≠ 0)
    (a : ℂ) (h : plucker A = a • plucker B) : pt A hA = pt B hB := by
  apply Subtype.ext
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ hA hB).2 ⟨a, h.symm⟩

/-- The open set where a polynomial does not vanish. -/
def D {d n : ℕ} (F : MvPolynomial (Fin d ↪o Fin n) ℂ) : Set (grassmannian d n) :=
  {q | MvPolynomial.eval (Projectivization.rep q.1) F ≠ 0}

lemma mem_D {d n k : ℕ} {F : MvPolynomial (Fin d ↪o Fin n) ℂ} (hF : F.IsHomogeneous k)
    (A : Matrix (Fin d) (Fin n) ℂ) (h : plucker A ≠ 0) :
    pt A h ∈ D F ↔ MvPolynomial.eval (plucker A) F ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := rep_mk (plucker A) h
  change MvPolynomial.eval (Projectivization.rep (Projectivization.mk ℂ (plucker A) h)) F ≠ 0 ↔ _
  rw [h1, eval_smul_hom hF]
  simp [ha]

lemma mem_stratum {d n : ℕ} (M : Set (Fin d ↪o Fin n))
    (A : Matrix (Fin d) (Fin n) ℂ) (h : plucker A ≠ 0) :
    pt A h ∈ stratum M ↔ ∀ e, plucker A e ≠ 0 ↔ e ∈ M := by
  obtain ⟨a, ha, h1⟩ := rep_mk (plucker A) h
  change (∀ e, Projectivization.rep (Projectivization.mk ℂ (plucker A) h) e ≠ 0 ↔ e ∈ M) ↔ _
  rw [h1]
  simp [ha]

lemma isOpen_D {d n k : ℕ} {F : MvPolynomial (Fin d ↪o Fin n) ℂ} (hF : F.IsHomogeneous k) :
    IsOpen (D F) := by
  refine isOpen_induced_iff.2 ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem ⟨k, F, hF, rfl⟩, rfl⟩

lemma proj_basis (ι : Type) : TopologicalSpace.IsTopologicalBasis
    {U | ∃ (k : ℕ) (F : MvPolynomial ι ℂ), F.IsHomogeneous k ∧
      U = {p : ProjSpace ι | MvPolynomial.eval (Projectivization.rep p) F ≠ 0}} where
  exists_subset_inter := by
    rintro _ ⟨k, F, hF, rfl⟩ _ ⟨l, G, hG, rfl⟩ x hx
    refine ⟨_, ⟨k + l, F * G, hF.mul hG, rfl⟩, ?_, ?_⟩
    · simpa using hx
    · intro y hy
      simpa using hy
  sUnion_eq := by
    refine Set.eq_univ_of_forall fun x => ⟨_, ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, rfl⟩, ?_⟩
    simp
  eq_generateFrom := rfl

lemma exists_D {d n : ℕ} {u : Set (grassmannian d n)} (hu : IsOpen u) {q : grassmannian d n}
    (hq : q ∈ u) : ∃ (k : ℕ) (F : MvPolynomial (Fin d ↪o Fin n) ℂ), F.IsHomogeneous k ∧
      q ∈ D F ∧ D F ⊆ u := by
  obtain ⟨v, hv, rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨_, ⟨k, F, hF, rfl⟩, h1, h2⟩ := (proj_basis _).exists_subset_of_mem_open hq hv
  exact ⟨k, F, hF, h1, fun y hy => h2 hy⟩

/-! ### Polynomial curves of matrices -/

/-- Value of a polynomial matrix. -/
noncomputable def ev {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℂ[X]) (t : ℂ) :
    Matrix (Fin d) (Fin n) ℂ := B.map (Polynomial.eval t)

lemma pull {d n : ℕ} (B : Matrix (Fin d) (Fin n) ℂ[X]) (F : MvPolynomial (Fin d ↪o Fin n) ℂ) :
    ∃ f : ℂ[X], ∀ t, f.eval t = MvPolynomial.eval (plucker (ev B t)) F := by
  refine ⟨MvPolynomial.aeval (fun e : Fin d ↪o Fin n => (B.submatrix id e).det) F, fun t => ?_⟩
  have h : ∀ e : Fin d ↪o Fin n, plucker (ev B t) e = (Polynomial.evalRingHom t) ((B.submatrix id e).det) := by
    intro e
    rw [RingHom.map_det]
    rfl
  have h2 : plucker (ev B t) = fun e : Fin d ↪o Fin n => (Polynomial.evalRingHom t) ((B.submatrix id e).det) := funext h
  rw [h2]
  change Polynomial.evalRingHom t _ = _
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, ← MvPolynomial.eval₂_id]
  congr 1
  ext <;> simp

lemma exists_good (f : ℂ[X]) (hf : f ≠ 0) : ∃ t, f.eval t ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (Polynomial.funext (by simpa using h))

lemma irred_of_curves {d n : ℕ} (Z : Set (grassmannian d n)) (hZ : Z.Nonempty)
    (H : ∀ x ∈ Z, ∀ y ∈ Z, ∃ (B : Matrix (Fin d) (Fin n) ℂ[X]) (Q : ℂ[X]), Q ≠ 0 ∧
      (∃ h, x = pt (ev B 0) h) ∧ (∃ h, y = pt (ev B 1) h) ∧
      ∀ t, Q.eval t ≠ 0 → ∃ h, pt (ev B t) h ∈ Z) : IsIrreducible Z := by
  refine ⟨hZ, ?_⟩
  rintro u v hu hv ⟨x, hxZ, hxu⟩ ⟨y, hyZ, hyv⟩
  obtain ⟨k, F, hF, hxF, hFu⟩ := exists_D hu hxu
  obtain ⟨l, G, hG, hyG, hGv⟩ := exists_D hv hyv
  obtain ⟨B, Q, hQ, ⟨h0, rfl⟩, ⟨h1, rfl⟩, hB⟩ := H x hxZ y hyZ
  obtain ⟨f, hf⟩ := pull B F
  obtain ⟨g, hg⟩ := pull B G
  rw [mem_D hF, ← hf] at hxF
  rw [mem_D hG, ← hg] at hyG
  have hf0 : f ≠ 0 := by rintro rfl; simp at hxF
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyG
  obtain ⟨t, ht⟩ := exists_good (f * g * Q) (mul_ne_zero (mul_ne_zero hf0 hg0) hQ)
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  obtain ⟨h, hz⟩ := hB t ht.2
  refine ⟨_, hz, hFu ?_, hGv ?_⟩
  · rw [mem_D hF, ← hf]; exact ht.1.1
  · rw [mem_D hG, ← hg]; exact ht.1.2

lemma mem_closure_of_curve {d n : ℕ} (Z : Set (grassmannian d n)) (x : grassmannian d n)
    (B : Matrix (Fin d) (Fin n) ℂ[X]) (Q : ℂ[X]) (hQ : Q ≠ 0) (hx : ∃ h, x = pt (ev B 0) h)
    (H : ∀ t, Q.eval t ≠ 0 → ∃ h, pt (ev B t) h ∈ Z) : x ∈ closure Z := by
  rw [mem_closure_iff]
  intro u hu hxu
  obtain ⟨k, F, hF, hxF, hFu⟩ := exists_D hu hxu
  obtain ⟨h0, rfl⟩ := hx
  obtain ⟨f, hf⟩ := pull B F
  rw [mem_D hF, ← hf] at hxF
  have hf0 : f ≠ 0 := by rintro rfl; simp at hxF
  obtain ⟨t, ht⟩ := exists_good (f * Q) (mul_ne_zero hf0 hQ)
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  obtain ⟨h, hz⟩ := H t ht.2
  refine ⟨_, hFu ?_, hz⟩
  rw [mem_D hF, ← hf]; exact ht.1

/-! ### Rank two -/

/-- The minor on two columns. -/
def P {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) : ℂ := A 0 i * A 1 j - A 0 j * A 1 i

/-- The index given by an increasing pair. -/
def pr {n : ℕ} (i j : Fin n) (h : i < j) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

lemma pl2 {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) (e : Fin 2 ↪o Fin n) :
    plucker A e = P A (e 0) (e 1) := by
  simp [plucker, P, Matrix.det_fin_two]

lemma pl2' {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) (i j : Fin n) (h : i < j) :
    plucker A (pr i j h) = P A i j := by
  rw [pl2]; rfl

lemma P_transfer {n : ℕ} {A B : Matrix (Fin 2) (Fin n) ℂ}
    (h : ∀ e, plucker A e ≠ 0 ↔ plucker B e ≠ 0) (i j : Fin n) : P A i j = 0 ↔ P B i j = 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := h (pr i j hij)
    rw [pl2', pl2'] at this
    exact not_iff_not.1 this
  · simp [P, mul_comm]
  · have := h (pr j i hij)
    rw [pl2', pl2'] at this
    have h1 : ∀ C : Matrix (Fin 2) (Fin n) ℂ, P C i j = - P C j i := by intro C; simp [P]
    rw [h1, h1 B, neg_eq_zero, neg_eq_zero]
    exact not_iff_not.1 this

lemma loop_iff {n : ℕ} {A : Matrix (Fin 2) (Fin n) ℂ} (hA : plucker A ≠ 0) (i : Fin n) :
    (A 0 i = 0 ∧ A 1 i = 0) ↔ ∀ j, P A i j = 0 := by
  constructor
  · rintro ⟨h0, h1⟩ j
    simp [P, h0, h1]
  · intro h
    obtain ⟨e, he⟩ := Function.ne_iff.1 hA
    rw [pl2] at he
    have hk := h (e 0)
    have hl := h (e 1)
    change P A _ _ ≠ 0 at he
    constructor
    · refine (mul_eq_zero.1 (?_ : A 0 i * P A (e 0) (e 1) = 0)).resolve_right he
      simp only [P] at *
      linear_combination A 0 (e 0) * hl - A 0 (e 1) * hk
    · refine (mul_eq_zero.1 (?_ : A 1 i * P A (e 0) (e 1) = 0)).resolve_right he
      simp only [P] at *
      linear_combination A 1 (e 0) * hl - A 1 (e 1) * hk

/-- Being a loop. -/
def L {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) (i : Fin n) : Prop := A 0 i = 0 ∧ A 1 i = 0

lemma par_trans {n : ℕ} {A : Matrix (Fin 2) (Fin n) ℂ} {i j k : Fin n} (hj : ¬ L A j)
    (h1 : P A i j = 0) (h2 : P A j k = 0) : P A i k = 0 := by
  simp only [P] at *
  by_cases h : A 0 j = 0
  · have h3 : A 1 j ≠ 0 := fun h' => hj ⟨h, h'⟩
    refine (mul_eq_zero.1 (?_ : A 1 j * _ = 0)).resolve_left h3
    linear_combination A 1 k * h1 + A 1 i * h2
  · refine (mul_eq_zero.1 (?_ : A 0 j * _ = 0)).resolve_left h
    linear_combination A 0 k * h1 + A 0 i * h2

lemma par_symm {n : ℕ} {A : Matrix (Fin 2) (Fin n) ℂ} {i j : Fin n} 
    (h1 : P A i j = 0) : P A j i = 0 := by
  simp only [P] at *
  linear_combination -h1

lemma exists_repr {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) : ∃ r : Fin n → Fin n,
    (∀ i, ¬ L A i → ¬ L A (r i) ∧ P A i (r i) = 0) ∧
    ∀ i j, ¬ L A i → ¬ L A j → P A i j = 0 → r i = r j := by
  classical
  refine ⟨fun i => @Classical.epsilon _ ⟨i⟩ (fun k => ¬ L A k ∧ P A i k = 0), ?_, ?_⟩
  · intro i hi
    exact Classical.epsilon_spec (p := fun k => ¬ L A k ∧ P A i k = 0)
      ⟨i, hi, by simp [P, mul_comm]⟩
  · intro i j hi hj h
    have : (fun k => ¬ L A k ∧ P A i k = 0) = (fun k => ¬ L A k ∧ P A j k = 0) := by
      funext k
      refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
      · exact par_trans hi (par_symm h) h1
      · exact par_trans hj h h1
    simp only [this]

lemma exists_coef {n : ℕ} (A : Matrix (Fin 2) (Fin n) ℂ) (r : Fin n → Fin n)
    (h : ∀ i, ¬ L A i → ¬ L A (r i) ∧ P A i (r i) = 0) :
    ∃ a : Fin n → ℂ, (∀ i, L A i → a i = 0) ∧ ∀ k i, A k i = a i * A k (r i) := by
  have : ∀ i, ∃ a : ℂ, (L A i → a = 0) ∧ ∀ k, A k i = a * A k (r i) := by
    intro i
    by_cases hi : L A i
    · refine ⟨0, fun _ => rfl, fun k => ?_⟩
      fin_cases k
      · simpa using hi.1
      · simpa using hi.2
    · obtain ⟨h1, h2⟩ := h i hi
      simp only [P] at h2
      by_cases h0 : A 0 (r i) = 0
      · have h3 : A 1 (r i) ≠ 0 := fun h' => h1 ⟨h0, h'⟩
        refine ⟨A 1 i / A 1 (r i), fun h' => (hi h').elim, fun k => ?_⟩
        fin_cases k
        · simp only [Fin.zero_eta]
          rw [h0] at h2 ⊢
          simpa [h3] using h2
        · simp [h3]
      · refine ⟨A 0 i / A 0 (r i), fun h' => (hi h').elim, fun k => ?_⟩
        fin_cases k
        · simp [h0]
        · simp only [Fin.mk_one]
          field_simp
          linear_combination -h2
  choose a ha using this
  exact ⟨a, fun i => (ha i).1, fun k i => (ha i).2 k⟩

theorem rank_two (n : ℕ) (M : Set (Fin 2 ↪o Fin n)) (hM : (stratum M).Nonempty) :
    IsIrreducible (stratum M) := by
  classical
  refine irred_of_curves _ hM ?_
  intro x hx y hy
  obtain ⟨A, hA, rfl⟩ := exists_pt x
  obtain ⟨B, hB, rfl⟩ := exists_pt y
  rw [mem_stratum] at hx hy
  have hT := P_transfer (fun e => (hx e).trans (hy e).symm)
  have hLL : ∀ i, L A i ↔ L B i := fun i =>
    (loop_iff hA i).trans ((forall_congr' (hT i)).trans (loop_iff hB i).symm)
  obtain ⟨r, hr1, hr2⟩ := exists_repr A
  obtain ⟨a, ha0, ha⟩ := exists_coef A r hr1
  obtain ⟨b, hb0, hb⟩ := exists_coef B r (fun i hi => by
    rw [← hLL] at hi
    exact ⟨fun h => (hr1 i hi).1 ((hLL _).2 h), (hT _ _).1 (hr1 i hi).2⟩)
  let N : Matrix (Fin 2) (Fin n) ℂ[X] := fun k i =>
    (C (a i) + X * C (b i - a i)) * (C (A k (r i)) + X * C (B k (r i) - A k (r i)))
  have hN : ∀ t k i, ev N t k i =
      (a i + t * (b i - a i)) * (A k (r i) + t * (B k (r i) - A k (r i))) := by
    intro t k i
    change eval t ((C (a i) + X * C (b i - a i)) * (C (A k (r i)) + X * C (B k (r i) - A k (r i)))) = _
    simp only [eval_mul, eval_add, eval_C, eval_X]
  have hN0 : ev N 0 = A := by ext k i; rw [hN, ha k i]; ring
  have hN1 : ev N 1 = B := by ext k i; rw [hN, hb k i]; ring
  have hq : ∀ e, ∃ f : ℂ[X], ∀ t, f.eval t = plucker (ev N t) e := by
    intro e
    obtain ⟨f, hf⟩ := pull N (MvPolynomial.X e)
    exact ⟨f, fun t => by rw [hf]; simp⟩
  choose q hq using hq
  have : Finite (Fin 2 ↪o Fin n) := Finite.of_injective (fun e => (e : Fin 2 → Fin n)) DFunLike.coe_injective
  have : Fintype (Fin 2 ↪o Fin n) := Fintype.ofFinite _
  refine ⟨N, ∏ e, if e ∈ M then q e else 1, ?_, ⟨hN0 ▸ hA, ?_⟩, ⟨hN1 ▸ hB, ?_⟩, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun e _ => ?_
    split_ifs with he
    · intro h0
      have := hq e 0
      rw [h0, hN0] at this
      exact (hx e).2 he (by simpa using this.symm)
    · exact one_ne_zero
  · congr 1; exact hN0.symm
  · congr 1; exact hN1.symm
  · intro t ht
    rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at ht
    have h1 : ∀ e ∈ M, plucker (ev N t) e ≠ 0 := by
      intro e he
      have := ht e (Finset.mem_univ _)
      rwa [if_pos he, hq] at this
    have h2 : ∀ e, e ∉ M → plucker (ev N t) e = 0 := by
      intro e he
      have h3 : P A (e 0) (e 1) = 0 := by
        rw [← pl2]; by_contra h; exact he ((hx e).1 h)
      rw [pl2]
      simp only [P, hN]
      by_cases hi : L A (e 0)
      · rw [ha0 _ hi, hb0 _ ((hLL _).1 hi)]; ring
      by_cases hj : L A (e 1)
      · rw [ha0 _ hj, hb0 _ ((hLL _).1 hj)]; ring
      rw [hr2 _ _ hi hj h3]; ring
    have h3 : plucker (ev N t) ≠ 0 := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hA
      intro h
      exact h1 e ((hx e).1 he) (congrFun h e)
    refine ⟨h3, ?_⟩
    rw [mem_stratum]
    exact fun e => ⟨fun h => by_contra fun h' => h (h2 e h'), h1 e⟩

/-! ### Rank three: the MacLane matroid -/

/-- The index given by an increasing triple. -/
def tr {n : ℕ} (i j k : Fin n) (h : i < j ∧ j < k) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j, k] (by
    have h3 := h.1.trans h.2
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)

lemma pl3 {n : ℕ} (A : Matrix (Fin 3) (Fin n) ℂ) (i j k : Fin n) (h : i < j ∧ j < k) :
    plucker A (tr i j k h) = A 0 i * A 1 j * A 2 k - A 0 i * A 1 k * A 2 j - A 0 j * A 1 i * A 2 k
      + A 0 j * A 1 k * A 2 i + A 0 k * A 1 i * A 2 j - A 0 k * A 1 j * A 2 i := by
  have h0 : (tr i j k h) 0 = i := rfl
  have h1 : (tr i j k h) 1 = j := rfl
  have h2 : (tr i j k h) 2 = k := rfl
  simp only [plucker, Matrix.det_fin_three, Matrix.submatrix_apply, id, h0, h1, h2]

/-- The realization of the MacLane matroid with parameters `s`, `u`. -/
def Mac (s u : ℂ) : Matrix (Fin 3) (Fin 8) ℂ :=
  !![1, 0, 0, 1, 1, 0, u, u; 0, 1, 0, 1, s, s, 1, 0; 0, 0, 1, 1, 1, 1, 1, 1]

lemma plucker_mul {d n : ℕ} (g : Matrix (Fin d) (Fin d) ℂ) (A : Matrix (Fin d) (Fin n) ℂ) :
    plucker (g * A) = g.det • plucker A := by
  ext e
  simp only [plucker, Pi.smul_apply, smul_eq_mul]
  rw [← Matrix.det_mul]
  rfl

lemma mac_alg (a b c x4 y4 z4 y5 z5 x6 y6 z6 x7 z7 : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hy4 : y4 ≠ 0) (hy5 : y5 ≠ 0)
    (hy6 : y6 ≠ 0) (hz7 : z7 ≠ 0)
    (e1 : a * z4 = c * x4) (e2 : b * z6 = c * y6) (e3 : x4 * y6 = y4 * x6)
    (e4 : y4 * z5 = z4 * y5) (e5 : x6 * z7 = z6 * x7)
    (e6 : a * y5 * z7 + x7 * (b * z5 - c * y5) = 0) :
    (y4 * a) ^ 2 - (y4 * a) * (x4 * b) + (x4 * b) ^ 2 = 0 := by
  have h1 : z4 = c * x4 / a := by field_simp; linear_combination e1
  have h2 : z6 = c * y6 / b := by field_simp; linear_combination e2
  have h3 : x6 = x4 * y6 / y4 := by field_simp; linear_combination -e3
  subst h1 h2 h3
  have h4 : z5 = c * x4 * y5 / (a * y4) := by field_simp; field_simp at e4; linear_combination e4
  have h5 : x7 = x4 * b * z7 / (c * y4) := by
    field_simp; field_simp at e5; linear_combination -e5
  subst h4 h5
  field_simp at e6
  have : y5 * z7 ≠ 0 := mul_ne_zero hy5 hz7
  first
  | linear_combination e6
  | (refine (mul_eq_zero.1 (?_ : (y5 * z7) * _ = 0)).resolve_left this
     linear_combination e6)

/-- First bracket monomial. -/
noncomputable def m1 : MvPolynomial (Fin 3 ↪o Fin 8) ℂ :=
  MvPolynomial.X (tr 0 2 4 (by decide)) * MvPolynomial.X (tr 1 2 3 (by decide))

/-- Second bracket monomial. -/
noncomputable def m2 : MvPolynomial (Fin 3 ↪o Fin 8) ℂ :=
  MvPolynomial.X (tr 1 2 4 (by decide)) * MvPolynomial.X (tr 0 2 3 (by decide))

/-- The quadratic form separating the two components. -/
noncomputable def Fm (s : ℂ) : MvPolynomial (Fin 3 ↪o Fin 8) ℂ := m1 - MvPolynomial.C s * m2

lemma Fm_hom (s : ℂ) : (Fm s).IsHomogeneous 2 := by
  refine ((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).sub ?_
  have := (MvPolynomial.isHomogeneous_C (Fin 3 ↪o Fin 8) s).mul
    ((MvPolynomial.isHomogeneous_X ℂ (tr (n := 8) 1 2 4 (by decide))).mul
      (MvPolynomial.isHomogeneous_X ℂ (tr (n := 8) 0 2 3 (by decide))))
  simpa [m2] using this

lemma mac_rel (s u : ℂ) (hsu : s + u = 1) (hsu' : s * u = 1) (B : Matrix (Fin 3) (Fin 8) ℂ)
    (h : ∀ e, plucker (Mac s u) e ≠ 0 ↔ plucker B e ≠ 0) :
    MvPolynomial.eval (plucker B) (Fm s) * MvPolynomial.eval (plucker B) (Fm u) = 0 := by
  have hs : s ≠ 0 := left_ne_zero_of_mul_eq_one hsu'
  -- normalize the first three columns
  have key : ∀ B : Matrix (Fin 3) (Fin 8) ℂ,
      (∀ e, plucker (Mac s u) e ≠ 0 ↔ plucker B e ≠ 0) →
      (∀ i j : Fin 3, B i (Fin.castLE (by decide) j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j) →
      MvPolynomial.eval (plucker B) (Fm s) * MvPolynomial.eval (plucker B) (Fm u) = 0 := by
    intro B h h1
    have c00 : B 0 0 = 1 := h1 0 0
    have c10 : B 1 0 = 0 := h1 1 0
    have c20 : B 2 0 = 0 := h1 2 0
    have c01 : B 0 1 = 0 := h1 0 1
    have c11 : B 1 1 = 1 := h1 1 1
    have c21 : B 2 1 = 0 := h1 2 1
    have c02 : B 0 2 = 0 := h1 0 2
    have c12 : B 1 2 = 0 := h1 1 2
    have c22 : B 2 2 = 1 := h1 2 2
    have Z : ∀ i j k hh, plucker (Mac s u) (tr i j k hh) = 0 → plucker B (tr i j k hh) = 0 :=
      fun i j k hh h0 => by_contra fun h' => (h _).2 h' h0
    have NZ : ∀ i j k hh, plucker (Mac s u) (tr i j k hh) ≠ 0 → plucker B (tr i j k hh) ≠ 0 :=
      fun i j k hh h0 => (h _).1 h0
    have z027 := Z 0 2 7 (by decide) (by rw [pl3]; simp [Mac])
    have z125 := Z 1 2 5 (by decide) (by rw [pl3]; simp [Mac])
    have z134 := Z 1 3 4 (by decide) (by rw [pl3]; simp [Mac])
    have z036 := Z 0 3 6 (by decide) (by rw [pl3]; simp [Mac])
    have z246 := Z 2 4 6 (by decide) (by rw [pl3]; simp [Mac]; linear_combination -hsu')
    have z045 := Z 0 4 5 (by decide) (by rw [pl3]; simp [Mac])
    have z167 := Z 1 6 7 (by decide) (by rw [pl3]; simp [Mac])
    have z357 := Z 3 5 7 (by decide) (by rw [pl3]; simp [Mac]; linear_combination hsu - hsu')
    have n123 := NZ 1 2 3 (by decide) (by rw [pl3]; simp [Mac])
    have n023 := NZ 0 2 3 (by decide) (by rw [pl3]; simp [Mac])
    have n013 := NZ 0 1 3 (by decide) (by rw [pl3]; simp [Mac])
    have n024 := NZ 0 2 4 (by decide) (by rw [pl3]; simp [Mac, hs])
    have n025 := NZ 0 2 5 (by decide) (by rw [pl3]; simp [Mac, hs])
    have n026 := NZ 0 2 6 (by decide) (by rw [pl3]; simp [Mac])
    have n017 := NZ 0 1 7 (by decide) (by rw [pl3]; simp [Mac])
    rw [pl3] at z027 z125 z134 z036 z246 z045 z167 z357 n123 n023 n013 n024 n025 n026 n017
    simp only [c00, c10, c20, c01, c11, c21, c02, c12, c22, mul_zero, zero_mul, mul_one, one_mul,
      sub_zero, zero_sub, add_zero, zero_add, neg_eq_zero, ne_eq]
      at z027 z125 z134 z036 z246 z045 z167 n123 n023 n013 n024 n025 n026 n017
    have := mac_alg (B 0 3) (B 1 3) (B 2 3) (B 0 4) (B 1 4) (B 2 4) (B 1 5) (B 2 5) (B 0 6) (B 1 6)
      (B 2 6) (B 0 7) (B 2 7) n123 n023 n013 n024 n025 n026 n017
      (by linear_combination -z134) (by linear_combination z036) (by linear_combination z246)
      (by linear_combination z045) (by linear_combination -z167)
      (by rw [z027, z125] at z357; linear_combination z357)
    simp only [Fm, m1, m2, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, pl3]
    simp only [c00, c10, c20, c01, c11, c21, c02, c12, c22, mul_zero, zero_mul, mul_one, one_mul,
      sub_zero, zero_sub, add_zero, zero_add]
    linear_combination this - (B 1 4 * B 0 3) * (B 0 4 * B 1 3) * hsu + (B 0 4 * B 1 3) ^ 2 * hsu'
  have n012 : plucker B (tr 0 1 2 (by decide)) ≠ 0 := (h _).1 (by rw [pl3]; simp [Mac])
  let G : Matrix (Fin 3) (Fin 3) ℂ := B.submatrix id (tr 0 1 2 (by decide))
  have hG : G.det ≠ 0 := n012
  have hG' : IsUnit G.det := isUnit_iff_ne_zero.2 hG
  have hgi : (G⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]; simpa using hG
  have h2 := key (G⁻¹ * B) (by
    intro e
    rw [h e, plucker_mul]
    simp [hgi, -Matrix.det_nonsing_inv]) (by
    intro i j
    rw [← Matrix.nonsing_inv_mul G hG', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    fin_cases j <;> rfl)
  rw [plucker_mul, eval_smul_hom (Fm_hom s), eval_smul_hom (Fm_hom u)] at h2
  have h3 : ((G⁻¹).det ^ 2) * ((G⁻¹).det ^ 2) ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_left h3
  linear_combination h2

lemma mac_Fm (s u r : ℂ) : MvPolynomial.eval (plucker (Mac s u)) (Fm r) = r - s := by
  simp only [Fm, m1, m2, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, pl3]
  simp [Mac]
  ring

lemma mac_ne (s u : ℂ) : plucker (Mac s u) ≠ 0 := by
  intro h
  have := congrFun h (tr 0 1 2 (by decide))
  rw [pl3] at this
  simp [Mac] at this

theorem rank_three : ∃ M : Set (Fin 3 ↪o Fin 8), (stratum M).Nonempty ∧
    ¬ IsIrreducible (stratum M) := by
  let s : ℂ := ⟨1 / 2, √3 / 2⟩
  let u : ℂ := ⟨1 / 2, -(√3 / 2)⟩
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsu : s + u = 1 := by apply Complex.ext <;> simp [s, u]; norm_num
  have hsu' : s * u = 1 := by
    apply Complex.ext
    · simp only [s, u, Complex.mul_re, Complex.one_re]; linear_combination h3 / 4
    · simp only [s, u, Complex.mul_im, Complex.one_im]; ring
  have hne : s - u ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [s, u] at this
  have hsc : (starRingEnd ℂ) s = u := by apply Complex.ext <;> simp [s, u]
  have huc : (starRingEnd ℂ) u = s := by apply Complex.ext <;> simp [s, u]
  have hconj : Mac u s = (Mac s u).map (starRingEnd ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Mac, hsc, huc]
  have hsupp : ∀ e, plucker (Mac u s) e ≠ 0 ↔ plucker (Mac s u) e ≠ 0 := by
    intro e
    have : plucker (Mac u s) e = (starRingEnd ℂ) (plucker (Mac s u) e) := by
      rw [hconj]
      simp only [plucker]
      rw [RingHom.map_det]
      rfl
    rw [this]
    simp
  refine ⟨{e | plucker (Mac s u) e ≠ 0}, ⟨pt _ (mac_ne s u), ?_⟩, ?_⟩
  · rw [mem_stratum]; exact fun e => Iff.rfl
  · intro hI
    have h1 : pt _ (mac_ne s u) ∈ stratum {e | plucker (Mac s u) e ≠ 0} := by
      rw [mem_stratum]; exact fun e => Iff.rfl
    have h2 : pt _ (mac_ne u s) ∈ stratum {e | plucker (Mac s u) e ≠ 0} := by
      rw [mem_stratum]; exact hsupp
    obtain ⟨x, hx, hxu, hxs⟩ := hI.2 (D (Fm u)) (D (Fm s)) (isOpen_D (Fm_hom u))
      (isOpen_D (Fm_hom s))
      ⟨_, h1, by rw [mem_D (Fm_hom u), mac_Fm]; exact fun h => hne (by linear_combination -h)⟩
      ⟨_, h2, by rw [mem_D (Fm_hom s), mac_Fm]; exact hne⟩
    obtain ⟨B, hB, rfl⟩ := exists_pt x
    rw [mem_stratum] at hx
    rw [mem_D (Fm_hom _)] at hxu hxs
    exact mul_ne_zero hxs hxu (mac_rel s u hsu hsu' B (fun e => (hx e).symm))

/-! ### Codimension in G(2,4) -/

/-- The affine chart where the last Plücker coordinate is one. -/
def Ch (x : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 4) ℂ := !![x 0, x 1, 1, 0; x 2, x 3, 0, 1]

/-- The last index. -/
def e23 : Fin 2 ↪o Fin 4 := pr 2 3 (by decide)

lemma Ch_e23 (x : Fin 4 → ℂ) : plucker (Ch x) e23 = 1 := by
  rw [e23, pl2']; simp [P, Ch]

lemma Ch_ne (x : Fin 4 → ℂ) : plucker (Ch x) ≠ 0 := by
  intro h
  have := Ch_e23 x
  rw [h] at this
  simp at this

lemma forall_e {p : Fin 4 → Fin 4 → Prop}
    (h : p 0 1 ∧ p 0 2 ∧ p 0 3 ∧ p 1 2 ∧ p 1 3 ∧ p 2 3) (e : Fin 2 ↪o Fin 4) : p (e 0) (e 1) := by
  have he : e 0 < e 1 := e.strictMono (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize e 0 = i at *
  generalize e 1 = j at *
  fin_cases i <;> fin_cases j <;> first
    | exact absurd he (by decide)
    | assumption

lemma chart_surj (q : grassmannian 2 4) (hq : q ∈ D (MvPolynomial.X e23)) :
    ∃ x, q = pt (Ch x) (Ch_ne x) := by
  obtain ⟨A, hA, rfl⟩ := exists_pt q
  rw [mem_D (MvPolynomial.isHomogeneous_X _ _), MvPolynomial.eval_X, e23, pl2'] at hq
  have k : ∀ y, ∃ x, P A 2 3 * x = y := fun y => ⟨y / P A 2 3, by field_simp⟩
  obtain ⟨x0, h0⟩ := k (P A 0 3)
  obtain ⟨x1, h1⟩ := k (P A 1 3)
  obtain ⟨x2, h2⟩ := k (P A 0 2)
  obtain ⟨x3, h3⟩ := k (P A 1 2)
  refine ⟨![x0, x1, -x2, -x3], pt_eq _ _ (P A 2 3) ?_⟩
  ext e
  rw [Pi.smul_apply, pl2, pl2, smul_eq_mul]
  refine forall_e (p := fun i j => P A i j = P A 2 3 * P (Ch ![x0, x1, -x2, -x3]) i j) ?_ e
  have c01 : P (Ch ![x0, x1, -x2, -x3]) 0 1 = x1 * x2 - x0 * x3 := by simp [P, Ch]; ring
  have c02 : P (Ch ![x0, x1, -x2, -x3]) 0 2 = x2 := by simp [P, Ch]
  have c03 : P (Ch ![x0, x1, -x2, -x3]) 0 3 = x0 := by simp [P, Ch]
  have c12 : P (Ch ![x0, x1, -x2, -x3]) 1 2 = x3 := by simp [P, Ch]
  have c13 : P (Ch ![x0, x1, -x2, -x3]) 1 3 = x1 := by simp [P, Ch]
  have c23 : P (Ch ![x0, x1, -x2, -x3]) 2 3 = 1 := by simp [P, Ch]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c01]
    refine mul_left_cancel₀ hq ?_
    have h5 : P A 2 3 * P A 0 1 = P A 1 3 * P A 0 2 - P A 0 3 * P A 1 2 := by
      simp only [P]; ring
    rw [h5, ← h0, ← h1, ← h2, ← h3]; ring
  · rw [c02, h2]
  · rw [c03, h0]
  · rw [c12, h3]
  · rw [c13, h1]
  · rw [c23, mul_one]

lemma homogenize (f : MvPolynomial (Fin 4) ℂ) : ∃ (k : ℕ) (F : MvPolynomial (Fin 2 ↪o Fin 4) ℂ),
    F.IsHomogeneous k ∧ ∀ x, MvPolynomial.eval (plucker (Ch x)) F = MvPolynomial.eval x f := by
  let c : Fin 4 → MvPolynomial (Fin 2 ↪o Fin 4) ℂ :=
    ![MvPolynomial.X (pr 0 3 (by decide)), MvPolynomial.X (pr 1 3 (by decide)),
      - MvPolynomial.X (pr 0 2 (by decide)), - MvPolynomial.X (pr 1 2 (by decide))]
  have hc : ∀ i, (c i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).neg
    · exact (MvPolynomial.isHomogeneous_X _ _).neg
  have hcx : ∀ x i, MvPolynomial.eval (plucker (Ch x)) (c i) = x i := by
    intro x i
    fin_cases i <;> simp [c, pl2', P, Ch]
  refine ⟨f.totalDegree, ∑ m ∈ f.support, MvPolynomial.C (f.coeff m) * (∏ i, c i ^ m i) *
    MvPolynomial.X e23 ^ (f.totalDegree - ∑ i, m i), ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
    have h1 : ∑ i, m i ≤ f.totalDegree := by
      have := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    have h2 : (∏ i, c i ^ m i).IsHomogeneous (∑ i, m i) := by
      refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_
      simpa using (hc i).pow (m i)
    have h3 := ((MvPolynomial.isHomogeneous_C (Fin 2 ↪o Fin 4) (f.coeff m)).mul h2).mul
      ((MvPolynomial.isHomogeneous_X ℂ e23).pow (f.totalDegree - ∑ i, m i))
    convert h3 using 1
    omega
  · intro x
    rw [MvPolynomial.eval_eq' x f, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [hcx, Ch_e23, map_prod]

lemma pullCh (F : MvPolynomial (Fin 2 ↪o Fin 4) ℂ) : ∃ f : MvPolynomial (Fin 4) ℂ,
    ∀ x, MvPolynomial.eval x f = MvPolynomial.eval (plucker (Ch x)) F := by
  let G : Matrix (Fin 2) (Fin 4) (MvPolynomial (Fin 4) ℂ) :=
    !![MvPolynomial.X 0, MvPolynomial.X 1, 1, 0; MvPolynomial.X 2, MvPolynomial.X 3, 0, 1]
  refine ⟨MvPolynomial.aeval (fun e : Fin 2 ↪o Fin 4 => (G.submatrix id e).det) F, fun x => ?_⟩
  have h2 : plucker (Ch x) =
      fun e : Fin 2 ↪o Fin 4 => (MvPolynomial.eval x) ((G.submatrix id e).det) := by
    funext e
    rw [RingHom.map_det]
    have : Ch x = G.map (MvPolynomial.eval x) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Ch, G]
    rw [this]
    rfl
  rw [h2, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, ← MvPolynomial.eval₂_id]
  congr 1
  ext <;> simp

/-- The ideal of a subset of G(2,4) in the chart. -/
def I (Y : Set (grassmannian 2 4)) : Ideal (MvPolynomial (Fin 4) ℂ) where
  carrier := {f | ∀ x, pt (Ch x) (Ch_ne x) ∈ Y → MvPolynomial.eval x f = 0}
  add_mem' := by
    intro f g hf hg x hx
    rw [map_add, hf x hx, hg x hx, add_zero]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c f hf x hx
    rw [smul_eq_mul, map_mul, hf x hx, mul_zero]

lemma I_prime {Y : Set (grassmannian 2 4)} (hY : IsIrreducible Y)
    (h : (Y ∩ D (MvPolynomial.X e23)).Nonempty) : (I Y).IsPrime := by
  constructor
  · intro ht
    have h1 : (1 : MvPolynomial (Fin 4) ℂ) ∈ I Y := by rw [ht]; trivial
    obtain ⟨q, hq, hq'⟩ := h
    obtain ⟨x, rfl⟩ := chart_surj q hq'
    have := h1 x hq
    simp at this
  · intro f g hfg
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    have hf' : ∃ x, pt (Ch x) (Ch_ne x) ∈ Y ∧ MvPolynomial.eval x f ≠ 0 := by
      by_contra h'; push Not at h'; exact hf h'
    have hg' : ∃ x, pt (Ch x) (Ch_ne x) ∈ Y ∧ MvPolynomial.eval x g ≠ 0 := by
      by_contra h'; push Not at h'; exact hg h'
    obtain ⟨x, hx, hxf⟩ := hf'
    obtain ⟨y, hy, hyg⟩ := hg'
    obtain ⟨k, F, hF, hFe⟩ := homogenize f
    obtain ⟨l, G, hG, hGe⟩ := homogenize g
    have hFX := hF.mul (MvPolynomial.isHomogeneous_X ℂ e23)
    obtain ⟨z, hz, hz1, hz2⟩ := hY.2 (D (F * MvPolynomial.X e23)) (D G) (isOpen_D hFX) (isOpen_D hG)
      ⟨_, hx, by rw [mem_D hFX]; simpa [hFe, Ch_e23] using hxf⟩
      ⟨_, hy, by rw [mem_D hG]; simpa [hGe] using hyg⟩
    have hz3 : z ∈ D (MvPolynomial.X e23) := by
      simp only [D, Set.mem_ofPred_eq, map_mul] at hz1 ⊢
      exact right_ne_zero_of_mul hz1
    obtain ⟨w, rfl⟩ := chart_surj z hz3
    rw [mem_D hFX, map_mul, hFe] at hz1
    rw [mem_D hG, hGe] at hz2
    have := hfg w hz
    rw [map_mul] at this
    exact mul_ne_zero (left_ne_zero_of_mul hz1) hz2 this

lemma I_lt {Y Y' : TopologicalSpace.IrreducibleCloseds (grassmannian 2 4)} (h : Y < Y')
    (hY : ((Y : Set (grassmannian 2 4)) ∩ D (MvPolynomial.X e23)).Nonempty) :
    I (Y' : Set (grassmannian 2 4)) < I (Y : Set (grassmannian 2 4)) := by
  have hle : (Y : Set (grassmannian 2 4)) ⊆ Y' := h.le
  refine lt_of_le_not_ge (fun f hf x hx => hf x (hle hx)) fun hcon => ?_
  have : ¬ (Y' : Set (grassmannian 2 4)) ⊆ Y := fun h' => absurd h (not_lt_of_ge h')
  obtain ⟨y, hy, hyn⟩ := Set.not_subset.1 this
  obtain ⟨k, H, hH, h1, h2⟩ := exists_D Y.isClosed.isOpen_compl hyn
  obtain ⟨z, hz, hz1, hz2⟩ := Y'.isIrreducible.2 (D H) (D (MvPolynomial.X e23)) (isOpen_D hH)
    (isOpen_D (MvPolynomial.isHomogeneous_X _ _)) ⟨y, hy, h1⟩ (hY.mono (Set.inter_subset_inter_left _ hle))
  obtain ⟨w, rfl⟩ := chart_surj z hz2
  obtain ⟨f, hf⟩ := pullCh H
  have hfI : f ∈ I (Y : Set (grassmannian 2 4)) := by
    intro x hx
    rw [hf]
    by_contra hne
    exact h2 ((mem_D hH _ (Ch_ne x)).2 hne) hx
  have := hcon hfI w hz
  rw [hf] at this
  exact (mem_D hH _ _).1 hz1 this

lemma coheight_le_four (Y : TopologicalSpace.IrreducibleCloseds (grassmannian 2 4))
    (hY : ((Y : Set (grassmannian 2 4)) ∩ D (MvPolynomial.X e23)).Nonempty) :
    Order.coheight Y ≤ 4 := by
  refine Order.coheight_le fun p hp => ?_
  have hm : ∀ i, ((p i : Set (grassmannian 2 4)) ∩ D (MvPolynomial.X e23)).Nonempty := by
    intro i
    refine hY.mono (Set.inter_subset_inter_left _ ?_)
    rw [← hp]
    exact LTSeries.head_le p i
  let q : LTSeries (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)) :=
    { length := p.length
      toFun := fun i => ⟨I (p i.rev : Set (grassmannian 2 4)), I_prime (p i.rev).isIrreducible (hm _)⟩
      step := fun i => by
        refine I_lt (p.strictMono ?_) (hm _)
        simp [Fin.lt_def, Fin.rev]
        omega }
  have h1 := Order.LTSeries.length_le_krullDim q
  have h2 : Order.krullDim (PrimeSpectrum (MvPolynomial (Fin 4) ℂ)) = 4 := by
    change ringKrullDim _ = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing]
    simp
  rw [h2] at h1
  have h3 : p.length ≤ 4 := by exact_mod_cast h1
  exact_mod_cast h3

/-- Closure of a nonempty stratum of G(2,4). -/
def cl (M : Set (Fin 2 ↪o Fin 4)) (h : (stratum M).Nonempty) :
    TopologicalSpace.IrreducibleCloseds (grassmannian 2 4) where
  carrier := closure (stratum M)
  isIrreducible' := (rank_two 4 M h).closure
  isClosed' := isClosed_closure

lemma notMem_closure {M : Set (Fin 2 ↪o Fin 4)} {e : Fin 2 ↪o Fin 4} (he : e ∉ M)
    {A : Matrix (Fin 2) (Fin 4) ℂ} (hA : plucker A ≠ 0) (h : plucker A e ≠ 0) :
    pt A hA ∉ closure (stratum M) := by
  intro hc
  have h0 := MvPolynomial.isHomogeneous_X ℂ e
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hc (D (MvPolynomial.X e)) (isOpen_D h0)
    ((mem_D h0 A hA).2 (by simpa using h))
  obtain ⟨B, hB, rfl⟩ := exists_pt y
  rw [mem_stratum] at hy'
  rw [mem_D h0, MvPolynomial.eval_X] at hy
  exact he ((hy' e).1 hy)

/-- The matrix with last column `(0,1)` and other columns `(c,0)`. -/
def E (a b c : ℂ) : Matrix (Fin 2) (Fin 4) ℂ := !![a, b, c, 0; 0, 0, 0, 1]

lemma E_pl (a b c : ℂ) (e : Fin 2 ↪o Fin 4) :
    plucker (E a b c) e = if e 1 = 3 then ![a, b, c, 0] (e 0) else 0 := by
  rw [pl2]
  have he : e 0 < e 1 := e.strictMono (by decide)
  generalize e 0 = i at *
  generalize e 1 = j at *
  fin_cases i <;> fin_cases j <;> first
    | exact absurd he (by decide)
    | simp [P, E]

/-- Stratum supports: coordinates `(i,3)` with `i ≥ k`. -/
def Mk (k : Fin 4) : Set (Fin 2 ↪o Fin 4) := {e | e 1 = 3 ∧ k ≤ e 0}

lemma mem_Mk {A : Matrix (Fin 2) (Fin 4) ℂ} (hA : plucker A ≠ 0) (k : Fin 4) :
    pt A hA ∈ stratum (Mk k) ↔ P A 0 1 = 0 ∧ P A 0 2 = 0 ∧ P A 1 2 = 0 ∧
      (P A 0 3 ≠ 0 ↔ k ≤ 0) ∧ (P A 1 3 ≠ 0 ↔ k ≤ 1) ∧ (P A 2 3 ≠ 0 ↔ k ≤ 2) := by
  rw [mem_stratum]
  constructor
  · intro h
    have h' : ∀ i j (hij : i < j), P A i j ≠ 0 ↔ (j = 3 ∧ k ≤ i) := by
      intro i j hij
      rw [← pl2' A i j hij]
      exact h (pr i j hij)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h' 0 1 (by decide)
    · simpa using h' 0 2 (by decide)
    · simpa using h' 1 2 (by decide)
    · simpa using h' 0 3 (by decide)
    · simpa using h' 1 3 (by decide)
    · simpa using h' 2 3 (by decide)
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ e
    rw [pl2]
    refine forall_e (p := fun i j => P A i j ≠ 0 ↔ (j = 3 ∧ k ≤ i)) ?_ e
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simpa using h4
    · simp [h3]
    · simpa using h5
    · simpa using h6

lemma ne_of_P {A : Matrix (Fin 2) (Fin 4) ℂ} (h : P A 2 3 ≠ 0) : plucker A ≠ 0 := by
  intro h'
  rw [← pl2' A 2 3 (by decide), h'] at h
  exact h rfl

lemma ne0 : (stratum (Mk 0)).Nonempty :=
  ⟨pt (E 1 1 1) (ne_of_P (by simp [P, E])), by rw [mem_Mk]; simp [P, E]⟩
lemma ne1 : (stratum (Mk 1)).Nonempty :=
  ⟨pt (E 0 1 1) (ne_of_P (by simp [P, E])), by rw [mem_Mk]; simp [P, E]⟩
lemma ne2 : (stratum (Mk 2)).Nonempty :=
  ⟨pt (E 0 0 1) (ne_of_P (by simp [P, E])), by rw [mem_Mk]; simp [P, E]⟩

lemma sub10 : stratum (Mk 1) ⊆ closure (stratum (Mk 0)) := by
  intro x hx
  obtain ⟨A, hA, rfl⟩ := exists_pt x
  rw [mem_Mk] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have h4 : P A 0 3 = 0 := by simpa using h4
  have h5 : P A 1 3 ≠ 0 := by simpa using h5
  have h6 : P A 2 3 ≠ 0 := by simpa using h6
  let B : Matrix (Fin 2) (Fin 4) ℂ[X] := fun k i => C (A k i) + if i = 0 then X * C (A k 1) else 0
  have hB : ∀ t k i, ev B t k i = A k i + if i = 0 then t * A k 1 else 0 := by
    intro t k i
    change eval t (C (A k i) + if i = 0 then X * C (A k 1) else 0) = _
    split_ifs
    · simp only [eval_add, eval_mul, eval_C, eval_X]
    · simp only [eval_add, eval_C, eval_zero]
  have hB0 : ev B 0 = A := by ext k i; rw [hB]; simp
  refine mem_closure_of_curve _ _ B X X_ne_zero ⟨hB0 ▸ hA, by congr 1; exact hB0.symm⟩ ?_
  intro t ht
  have ht : t ≠ 0 := by simpa using ht
  have k1 : P (ev B t) 0 1 = 0 := by simp only [P, hB] at *; simp; linear_combination h1
  have k2 : P (ev B t) 0 2 = 0 := by simp only [P, hB] at *; simp; linear_combination h2 + t * h3
  have k3 : P (ev B t) 1 2 = 0 := by simp only [P, hB] at *; simp; linear_combination h3
  have k4 : P (ev B t) 0 3 = t * P A 1 3 := by
    simp only [P, hB] at *; simp; linear_combination h4
  have k5 : P (ev B t) 1 3 = P A 1 3 := by simp [P, hB]
  have k6 : P (ev B t) 2 3 = P A 2 3 := by simp [P, hB]
  refine ⟨ne_of_P (k6 ▸ h6), ?_⟩
  rw [mem_Mk, k1, k2, k3, k4, k5, k6]
  simp [h5, h6, ht]

lemma sub21 : stratum (Mk 2) ⊆ closure (stratum (Mk 1)) := by
  intro x hx
  obtain ⟨A, hA, rfl⟩ := exists_pt x
  rw [mem_Mk] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have h4 : P A 0 3 = 0 := by simpa using h4
  have h5 : P A 1 3 = 0 := by simpa using h5
  have h6 : P A 2 3 ≠ 0 := by simpa using h6
  let B : Matrix (Fin 2) (Fin 4) ℂ[X] := fun k i => C (A k i) + if i = 1 then X * C (A k 2) else 0
  have hB : ∀ t k i, ev B t k i = A k i + if i = 1 then t * A k 2 else 0 := by
    intro t k i
    change eval t (C (A k i) + if i = 1 then X * C (A k 2) else 0) = _
    split_ifs
    · simp only [eval_add, eval_mul, eval_C, eval_X]
    · simp only [eval_add, eval_C, eval_zero]
  have hB0 : ev B 0 = A := by ext k i; rw [hB]; simp
  refine mem_closure_of_curve _ _ B X X_ne_zero ⟨hB0 ▸ hA, by congr 1; exact hB0.symm⟩ ?_
  intro t ht
  have ht : t ≠ 0 := by simpa using ht
  have k1 : P (ev B t) 0 1 = 0 := by simp only [P, hB] at *; simp; linear_combination h1 + t * h2
  have k2 : P (ev B t) 0 2 = 0 := by simp only [P, hB] at *; simp; linear_combination h2
  have k3 : P (ev B t) 1 2 = 0 := by simp only [P, hB] at *; simp; linear_combination h3
  have k4 : P (ev B t) 0 3 = 0 := by simp only [P, hB] at *; simp; linear_combination h4
  have k5 : P (ev B t) 1 3 = t * P A 2 3 := by
    simp only [P, hB] at *; simp; linear_combination h5
  have k6 : P (ev B t) 2 3 = P A 2 3 := by simp [P, hB]
  refine ⟨ne_of_P (k6 ▸ h6), ?_⟩
  rw [mem_Mk, k1, k2, k3, k4, k5, k6]
  simp [h6, ht]

lemma lt10 : cl (Mk 1) ne1 < cl (Mk 0) ne0 := by
  refine lt_of_le_not_ge (closure_minimal sub10 isClosed_closure) fun h => ?_
  have hE : plucker (E 1 1 1) ≠ 0 := ne_of_P (by simp [P, E])
  have h1 : pt (E 1 1 1) hE ∈ closure (stratum (Mk 0)) :=
    subset_closure (by rw [mem_Mk]; simp [P, E])
  refine notMem_closure (M := Mk 1) (e := pr 0 3 (by decide)) ?_ hE ?_ (h h1)
  · rintro ⟨-, h2⟩
    exact absurd h2 (by change ¬ ((1 : Fin 4) ≤ 0); decide)
  · rw [pl2']; simp [P, E]

lemma lt21 : cl (Mk 2) ne2 < cl (Mk 1) ne1 := by
  refine lt_of_le_not_ge (closure_minimal sub21 isClosed_closure) fun h => ?_
  have hE : plucker (E 0 1 1) ≠ 0 := ne_of_P (by simp [P, E])
  have h1 : pt (E 0 1 1) hE ∈ closure (stratum (Mk 1)) :=
    subset_closure (by rw [mem_Mk]; simp [P, E])
  refine notMem_closure (M := Mk 2) (e := pr 1 3 (by decide)) ?_ hE ?_ (h h1)
  · rintro ⟨-, h2⟩
    exact absurd h2 (by change ¬ ((2 : Fin 4) ≤ 1); decide)
  · rw [pl2']; simp [P, E]

lemma card_compl : 3 ≤ (Mk 0)ᶜ.ncard := by
  have : Finite (Fin 2 ↪o Fin 4) :=
    Finite.of_injective (fun e => (e : Fin 2 → Fin 4)) DFunLike.coe_injective
  let g : Fin 3 → (Fin 2 ↪o Fin 4) :=
    ![pr 0 1 (by decide), pr 0 2 (by decide), pr 1 2 (by decide)]
  have hg : Function.Injective g := by
    intro a b hab
    have h0 := congrArg (fun e : Fin 2 ↪o Fin 4 => (e 0, e 1)) hab
    fin_cases a <;> fin_cases b <;> first
      | rfl
      | exact absurd h0 (by decide)
  have h1 : (Set.range g).ncard = 3 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hg]; simp
  refine h1.symm.le.trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro _ ⟨a, rfl⟩ ⟨h, -⟩
  revert h
  fin_cases a <;> (intro h; exact absurd h (by decide))

theorem codim_drop : ∃ M : Set (Fin 2 ↪o Fin 4), (stratum M).Nonempty ∧
    codim (stratum M) < (Mᶜ.ncard : ℕ∞) := by
  refine ⟨Mk 0, ne0, ?_⟩
  have h1 : codim (stratum (Mk 0)) ≤ Order.coheight (cl (Mk 0) ne0) :=
    iInf₂_le (cl (Mk 0) ne0) (Set.Subset.refl (closure (stratum (Mk 0))))
  have h2 := Order.coheight_add_one_le lt10
  have h3 := Order.coheight_add_one_le lt21
  have h4 : Order.coheight (cl (Mk 2) ne2) ≤ 4 := by
    refine coheight_le_four _ ⟨pt (E 0 0 1) (ne_of_P (by simp [P, E])), subset_closure ?_, ?_⟩
    · rw [mem_Mk]; simp [P, E]
    · rw [mem_D (MvPolynomial.isHomogeneous_X _ _), MvPolynomial.eval_X, e23, pl2']
      simp [P, E]
  have h5 : codim (stratum (Mk 0)) + 1 + 1 ≤ 4 :=
    (by gcongr : _ ≤ Order.coheight (cl (Mk 0) ne0) + 1 + 1).trans
      ((by gcongr : _ ≤ Order.coheight (cl (Mk 1) ne1) + 1).trans (h3.trans h4))
  have h6 : (3 : ℕ∞) ≤ ((Mk 0)ᶜ.ncard : ℕ∞) := by exact_mod_cast card_compl
  refine lt_of_lt_of_le ?_ h6
  generalize codim (stratum (Mk 0)) = c at *
  have hc : c ≠ ⊤ := by rintro rfl; simp at h5
  lift c to ℕ using hc
  norm_cast at *
  omega

end OMA.P_mo_211839_c2

theorem OMA.solution : type_of% @OMA.S_mo_211839_c2.main := by
  exact ⟨OMA.P_mo_211839_c2.codim_drop, OMA.P_mo_211839_c2.rank_two, OMA.P_mo_211839_c2.rank_three⟩
