import OMAStatements.S_mo_423566_c2
import Mathlib

namespace OMA.P_mo_423566_c2

open OMA.S_mo_423566_c2 MvPolynomial

/-- Triples of columns. -/
abbrev Tr : Type := Fin 3 ↪o Fin 7

/-- The first three rows. -/
def r3 : Tr := OrderEmbedding.ofStrictMono ![0, 1, 2] (by decide)

/-- The determinant of the first three rows and the columns `c`. -/
def D {R : Type} [CommRing R] (w : Fin 7 × Fin 7 → R) (c : Tr) : R :=
  (Matrix.of fun i j => w (r3 i, c j)).det

lemma aeval_minor {F : Type} [Field F] (w : Fin 7 × Fin 7 → F) (c : Tr) :
    aeval w (minor (n := 7) ⟨2, (r3, c)⟩) = D w c := by
  unfold minor D
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mvPolynomialX]

/-- The family of submatrices belonging to a set of triples. -/
def fam (S : Finset Tr) : Set (SquareSub 7) := {m | ∃ c ∈ S, m = ⟨2, (r3, c)⟩}

lemma vanish_iff {F : Type} [Field F] (S : Finset Tr) (w : Fin 7 × Fin 7 → F) :
    (∀ g ∈ minorIdeal (fam S), aeval w g = 0) ↔ ∀ c ∈ S, D w c = 0 := by
  constructor
  · intro h c hc
    rw [← aeval_minor]
    exact h _ (Ideal.subset_span ⟨_, ⟨c, hc, rfl⟩, rfl⟩)
  · intro h g hg
    have : minorIdeal (fam S) ≤
        RingHom.ker (aeval w : MvPolynomial (Fin 7 × Fin 7) ℤ →ₐ[ℤ] F).toRingHom := by
      unfold minorIdeal
      rw [Ideal.span_le]
      rintro _ ⟨m, ⟨c, hc, rfl⟩, rfl⟩
      change aeval w _ = 0
      rw [aeval_minor]
      exact h c hc
    exact this hg

lemma D_smul {F : Type} [Field F] (a : F) (w : Fin 7 × Fin 7 → F) (c : Tr) :
    D (a • w) c = a ^ 3 * D w c := by
  simp only [D, Matrix.det_fin_three, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Points of the affine cone and points of projective space. -/
lemma cone_card {F ι : Type} [Field F] [Finite F] [Finite ι] (P : (ι → F) → Prop) (h0 : P 0)
    (hs : ∀ (a : Fˣ) (w : ι → F), P w → P (a • w)) :
    Nat.card {w : ι → F // P w} =
      Nat.card {x : Projectivization F (ι → F) // P x.rep} * (Nat.card F - 1) + 1 := by
  classical
  have e1 : Nat.card ({x : Projectivization F (ι → F) // P x.rep} × Fˣ) =
      Nat.card {w : ι → F // P w ∧ w ≠ 0} := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun p => ⟨p.2 • p.1.1.rep, hs _ _ p.1.2, ?_⟩) ⟨?_, ?_⟩)
    · exact (smul_ne_zero_iff_ne _).2 p.1.1.rep_nonzero
    · rintro ⟨⟨x, hx⟩, u⟩ ⟨⟨y, hy⟩, v⟩ h
      have h1 : u • x.rep = v • y.rep := congrArg Subtype.val h
      have hxy : x = y := by
        rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff]
        exact ⟨u⁻¹ * v, by rw [mul_smul, ← h1, inv_smul_smul]⟩
      subst hxy
      have h2 : u = v := by
        ext
        exact smul_left_injective F x.rep_nonzero h1
      subst h2
      rfl
    · rintro ⟨w, hw, hw0⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F w hw0
      refine ⟨⟨⟨Projectivization.mk F w hw0, ?_⟩, a⁻¹⟩, ?_⟩
      · rw [← ha]; exact hs _ _ hw
      · apply Subtype.ext
        change a⁻¹ • (Projectivization.mk F w hw0).rep = w
        rw [← ha, inv_smul_smul]
  have e2 : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  rw [← e2, ← Nat.card_prod, e1]
  have h3 : {w : ι → F | P w} = insert 0 {w : ι → F | P w ∧ w ≠ 0} := by
    ext w
    by_cases hw : w = 0
    · simp [hw, h0]
    · simp [hw]
  have h4 := Set.ncard_insert_of_notMem (a := (0 : ι → F)) (s := {w : ι → F | P w ∧ w ≠ 0})
    (by simp) (Set.toFinite _)
  rw [← h3] at h4
  exact h4

/-- `N F S T` counts matrices whose minors in `S` vanish and whose minors in `T` do not. -/
noncomputable def N (F : Type) [Field F] (S T : Finset Tr) : ℕ :=
  Nat.card {w : Fin 7 × Fin 7 → F // (∀ c ∈ S, D w c = 0) ∧ ∀ c ∈ T, D w c ≠ 0}

lemma N_insert (F : Type) [Field F] [Finite F] (S T : Finset Tr) (c : Tr) :
    N F S T = N F (insert c S) T + N F S (insert c T) := by
  have := Set.ncard_union_eq (s := {w : Fin 7 × Fin 7 → F |
      (∀ c' ∈ insert c S, D w c' = 0) ∧ ∀ c ∈ T, D w c ≠ 0})
    (t := {w : Fin 7 × Fin 7 → F | (∀ c ∈ S, D w c = 0) ∧ ∀ c' ∈ insert c T, D w c' ≠ 0})
    (by
      rw [Set.disjoint_left]
      intro w h1 h2
      exact h2.2 c (Finset.mem_insert_self _ _) (h1.1 c (Finset.mem_insert_self _ _)))
    (Set.toFinite _) (Set.toFinite _)
  refine Eq.trans ?_ this
  change Set.ncard _ = _
  congr 1
  ext w
  change ((∀ c ∈ S, D w c = 0) ∧ ∀ c ∈ T, D w c ≠ 0) ↔
    ((∀ c' ∈ insert c S, D w c' = 0) ∧ ∀ c ∈ T, D w c ≠ 0) ∨
      ((∀ c ∈ S, D w c = 0) ∧ ∀ c' ∈ insert c T, D w c' ≠ 0)
  simp only [Finset.forall_mem_insert]
  tauto

lemma N_poly (h : type_of% @OMA.S_mo_423566_c2.main) (T : Finset Tr) : ∀ S : Finset Tr,
    ∃ g : Polynomial ℤ, ∀ (F : Type) [Field F] [Finite F],
      (N F S T : ℤ) = g.eval (Nat.card F : ℤ) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro S
    obtain ⟨f, hf⟩ := h 7 (fam S)
    refine ⟨f * (Polynomial.X - 1) + 1, fun F _ _ => ?_⟩
    have h1 := cone_card (F := F) (fun w : Fin 7 × Fin 7 → F => ∀ c ∈ S, D w c = 0)
      (by intro c _; simp [D, Matrix.det_fin_three])
      (by
        intro a w hw c hc
        change D ((a : F) • w) c = 0
        rw [D_smul, hw c hc, mul_zero])
    have h2 : N F S ∅ = Nat.card {w : Fin 7 × Fin 7 → F // ∀ c ∈ S, D w c = 0} := by
      unfold N
      simp
    have h3 : Nat.card (projPoints (minorIdeal (fam S)) F) =
        Nat.card {x : Projectivization F (Fin 7 × Fin 7 → F) // ∀ c ∈ S, D x.rep c = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => vanish_iff S x.rep)
    have h4 : 1 ≤ Nat.card F := Nat.card_pos
    have h5 := hf F
    rw [h3] at h5
    rw [h2, h1]
    push_cast [Nat.cast_sub h4]
    rw [h5]
    simp
  | insert c T _ ih =>
    intro S
    obtain ⟨g1, h1⟩ := ih S
    obtain ⟨g2, h2⟩ := ih (insert c S)
    refine ⟨g1 - g2, fun F _ _ => ?_⟩
    have := N_insert F S T c
    rw [Polynomial.eval_sub, ← h1 F, ← h2 F, this]
    push_cast
    ring

/-- The triple `a < b < c`. -/
def tr (a b c : Fin 7) (h : StrictMono ![a, b, c]) : Tr := OrderEmbedding.ofStrictMono _ h

/-- Seven vectors over the field with two elements that form the Fano plane. -/
def fano : Fin 7 × Fin 7 → ZMod 2 := fun p =>
  if h : p.1.1 < 3 then
    (![![1, 0, 0, 1, 1, 0, 1], ![0, 1, 0, 1, 0, 1, 1], ![0, 0, 1, 0, 1, 1, 1]] :
      Fin 3 → Fin 7 → ZMod 2) ⟨p.1.1, h⟩ p.2
  else 0

/-- The lines of the Fano plane. -/
noncomputable def L : Finset Tr := Finset.univ.filter fun c => D fano c = 0

/-- The other triples. -/
noncomputable def L' : Finset Tr := Finset.univ.filter fun c => D fano c ≠ 0

lemma N_two : 0 < N (ZMod 2) L L' := by
  have : Nonempty {w : Fin 7 × Fin 7 → ZMod 2 //
      (∀ c ∈ L, D w c = 0) ∧ ∀ c ∈ L', D w c ≠ 0} :=
    ⟨⟨fano, fun c hc => (Finset.mem_filter.1 hc).2, fun c hc => (Finset.mem_filter.1 hc).2⟩⟩
  exact Nat.card_pos

lemma fano_char {F : Type} [Field F] (w : Fin 7 × Fin 7 → F)
    (h : ∀ c ∈ L, D w c = 0) (h' : ∀ c ∈ L', D w c ≠ 0) : (2 : F) = 0 := by
  have key : ∀ c : Tr, (D fano c = 0 → D w c = 0) ∧ (D fano c ≠ 0 → D w c ≠ 0) := fun c =>
    ⟨fun hc => h c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩),
     fun hc => h' c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)⟩
  -- the columns, and the change of basis
  let P : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => w (r3 i, ![0, 1, 2] j)
  let V : Matrix (Fin 3) (Fin 7) F := Matrix.of fun i j => w (r3 i, j)
  have hP : P.det ≠ 0 := (key (tr 0 1 2 (by decide))).2 (by decide +kernel)
  let U : Matrix (Fin 3) (Fin 7) F := P⁻¹ * V
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  have hV : V = P * U := by
    simp only [U]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu, Matrix.one_mul]
  have hD : ∀ c : Tr, D w c = P.det * (U.submatrix id c).det := by
    intro c
    rw [← Matrix.det_mul]
    unfold D
    congr 1
    change V.submatrix id c = _
    rw [hV]
    ext i j
    simp [Matrix.mul_apply]
  have key2 : ∀ c : Tr, (D fano c = 0 → (U.submatrix id c).det = 0) ∧
      (D fano c ≠ 0 → (U.submatrix id c).det ≠ 0) := by
    intro c
    refine ⟨fun hc => ?_, fun hc h0 => ?_⟩
    · have := (key c).1 hc
      rw [hD] at this
      exact (mul_eq_zero.1 this).resolve_left hP
    · apply (key c).2 hc
      rw [hD, h0, mul_zero]
  have hU : U.submatrix id ![0, 1, 2] = 1 := by
    have : U.submatrix id ![0, 1, 2] = P⁻¹ * P := by
      ext i j
      simp [U, V, P, Matrix.mul_apply]
    rw [this, Matrix.nonsing_inv_mul _ hPu]
  have hU' : ∀ i j, U i (![0, 1, 2] j) = (1 : Matrix (Fin 3) (Fin 3) F) i j :=
    fun i j => congrFun (congrFun hU i) j
  have u00 : U 0 0 = 1 := by simpa using hU' 0 0
  have u10 : U 1 0 = 0 := by simpa using hU' 1 0
  have u20 : U 2 0 = 0 := by simpa using hU' 2 0
  have u01 : U 0 1 = 0 := by simpa using hU' 0 1
  have u11 : U 1 1 = 1 := by simpa using hU' 1 1
  have u21 : U 2 1 = 0 := by simpa using hU' 2 1
  have u02 : U 0 2 = 0 := by simpa using hU' 0 2
  have u12 : U 1 2 = 0 := by simpa using hU' 1 2
  have u22 : U 2 2 = 1 := by simpa using hU' 2 2
  have z1 := (key2 (tr 0 1 3 (by decide))).1 (by decide +kernel)
  have z2 := (key2 (tr 0 2 4 (by decide))).1 (by decide +kernel)
  have z3 := (key2 (tr 1 2 5 (by decide))).1 (by decide +kernel)
  have z4 := (key2 (tr 0 5 6 (by decide))).1 (by decide +kernel)
  have z5 := (key2 (tr 1 4 6 (by decide))).1 (by decide +kernel)
  have z6 := (key2 (tr 2 3 6 (by decide))).1 (by decide +kernel)
  have z7 := (key2 (tr 3 4 5 (by decide))).1 (by decide +kernel)
  have n1 := (key2 (tr 1 2 3 (by decide))).2 (by decide +kernel)
  have n2 := (key2 (tr 0 1 4 (by decide))).2 (by decide +kernel)
  have n3 := (key2 (tr 0 2 5 (by decide))).2 (by decide +kernel)
  have n4 := (key2 (tr 1 2 6 (by decide))).2 (by decide +kernel)
  have n5 := (key2 (tr 0 2 6 (by decide))).2 (by decide +kernel)
  have n6 := (key2 (tr 0 1 6 (by decide))).2 (by decide +kernel)
  simp [tr, Matrix.det_fin_three, u00, u10, u20, u01, u11, u21, u02, u12, u22]
    at z1 z2 z3 z4 z5 z6 z7 n1 n2 n3 n4 n5 n6
  simp only [z1, z2, z3] at z4 z5 z6 z7
  have hne : U 0 3 * U 2 4 * U 1 5 * (U 0 6 * U 1 6 * U 2 6) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3) (mul_ne_zero (mul_ne_zero n4 n5) n6)
  have : 2 * (U 0 3 * U 2 4 * U 1 5 * (U 0 6 * U 1 6 * U 2 6)) = 0 := by
    linear_combination (-(U 0 6 * U 1 6 * U 2 6)) * z7
      + (U 2 4 * U 0 6 * U 1 5 * U 2 6) * z6
      + (U 1 3 * U 0 6 * U 1 5 * U 2 6) * z5
      + (U 1 3 * U 0 6 * U 0 4 * U 2 6) * z4
  exact (mul_eq_zero.1 this).resolve_right hne

end OMA.P_mo_423566_c2

open OMA.S_mo_423566_c2 OMA.P_mo_423566_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423566_c2.main) := by
  intro h
  obtain ⟨g, hg⟩ := N_poly h L' L
  have hg0 : g = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ({p : ℕ | p.Prime} \ {2}).Infinite :=
      Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)
    refine (hinf.image (f := fun p : ℕ => (p : ℤ)) Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
    have : Fact p.Prime := ⟨hp⟩
    have h1 := hg (ZMod p)
    have h2 : N (ZMod p) L L' = 0 := by
      have : IsEmpty {w : Fin 7 × Fin 7 → ZMod p //
          (∀ c ∈ L, D w c = 0) ∧ ∀ c ∈ L', D w c ≠ 0} := by
        refine ⟨fun w => hp2 ?_⟩
        have h3 := fano_char w.1 w.2.1 w.2.2
        have h4 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
        rw [ZMod.natCast_eq_zero_iff] at h4
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4
      exact Nat.card_of_isEmpty
    rw [h2, Nat.card_zmod] at h1
    exact h1.symm
  have h1 := hg (ZMod 2)
  have h2 := N_two
  rw [hg0, Polynomial.eval_zero] at h1
  omega
