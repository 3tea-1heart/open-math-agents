import OMAStatements.S_mo_313763_c2

namespace OMA.P_mo_313763_c2

open MvPolynomial OMA.S_mo_313763_c2

/-- A group algebra over a group whose torsion is `p`-primary: zero is primary. -/
lemma groupAlg {K G : Type*} [Field K] [AddCommGroup G] [AddGroup.FG G] (p : ℕ) [ExpChar K p]
    (hT : ∀ g : G, (∃ m : ℕ, 0 < m ∧ m • g = 0) → ∃ e : ℕ, p ^ e • g = 0)
    (f g : AddMonoidAlgebra K G) (h : f * g = 0) : f = 0 ∨ ∃ N : ℕ, g ^ N = 0 := by
  classical
  have hp : 0 < p := expChar_pos K p
  let T := AddCommGroup.torsion G
  let ψ : G →+ G ⧸ T := QuotientAddGroup.mk' T
  have key : ∀ a : G, ψ a = 0 → ∃ e : ℕ, p ^ e • a = 0 := by
    intro a ha
    have : a ∈ T := (QuotientAddGroup.eq_zero_iff a).1 ha
    have h2 : IsOfFinAddOrder a := this
    obtain ⟨m, hm, h3⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h2
    exact hT a ⟨m, hm, h3⟩
  have key2 : ∀ s : Finset G, ∃ e : ℕ, ∀ a ∈ s, ψ a = 0 → p ^ e • a = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x s hx ih =>
      obtain ⟨e, he⟩ := ih
      by_cases h0 : ψ x = 0
      · obtain ⟨e', he'⟩ := key x h0
        refine ⟨e + e', fun a ha h1 => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rw [pow_add, mul_smul, he', smul_zero]
        · rw [pow_add, mul_comm, mul_smul, he a ha h1, smul_zero]
      · refine ⟨e, fun a ha h1 => ?_⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact absurd h1 h0
        · exact he a ha h1
  obtain ⟨e, he⟩ := key2 ((g.coeff.support ×ˢ g.coeff.support).image fun x => x.1 - x.2)
  have hg : g ^ p ^ e = ∑ a ∈ g.coeff.support, AddMonoidAlgebra.single (p ^ e • a) (g.coeff a ^ p ^ e) := by
    haveI : ExpChar (AddMonoidAlgebra K G) p := expChar_of_injective_algebraMap
      (algebraMap K (AddMonoidAlgebra K G)).injective p
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single g]
    rw [Finsupp.sum, ← iterateFrobenius_def p, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iterateFrobenius_def]
    rw [AddMonoidAlgebra.single_pow]
  set k := g ^ p ^ e with hk
  have hks : ∀ x ∈ k.coeff.support, ∃ a ∈ g.coeff.support, x = p ^ e • a := by
    intro x hx
    rw [hg, AddMonoidAlgebra.coeff_sum] at hx
    have := Finsupp.support_finsetSum hx
    obtain ⟨a, ha, h2⟩ := Finset.mem_biUnion.1 this
    exact ⟨a, ha, by simpa using Finsupp.support_single_subset (by simpa only [AddMonoidAlgebra.coeff_single] using h2)⟩
  have hinj : ∀ x ∈ k.coeff.support, ∀ y ∈ k.coeff.support, ψ x = ψ y → x = y := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := hks x hx
    obtain ⟨b, hb, rfl⟩ := hks y hy
    have h1 : ψ (p ^ e • (a - b)) = 0 := by rw [smul_sub, map_sub, hxy, sub_self]
    have h2 : a - b ∈ T := by
      obtain ⟨e', he'⟩ := key _ h1
      have : IsOfFinAddOrder (a - b) := isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨p ^ e' * p ^ e, by positivity, by rw [mul_smul]; exact he'⟩
      exact this
    have h3 := he (a - b) (Finset.mem_image.2 ⟨(a, b), Finset.mk_mem_product ha hb, rfl⟩)
      ((QuotientAddGroup.eq_zero_iff _).2 h2)
    rw [smul_sub] at h3
    exact sub_eq_zero.1 h3
  by_cases hk0 : k = 0
  · exact Or.inr ⟨_, hk0⟩
  left
  by_contra hf
  have hfk : f * k = 0 := by
    have : p ^ e = (p ^ e - 1) + 1 := by have : 0 < p ^ e := by positivity
                                         omega
    rw [hk, this, pow_succ', ← mul_assoc, h, zero_mul]
  haveI : IsAddTorsionFree (G ⧸ T) := inferInstance
  haveI : AddMonoid.FG (G ⧸ T) := inferInstance
  haveI : TwoUniqueSums (G ⧸ T) := inferInstance
  obtain ⟨a1, ha1, b1, hb1, hab⟩ := UniqueSums.uniqueAdd_of_nonempty (G := G ⧸ T)
    (A := f.coeff.support.image ψ) (B := k.coeff.support.image ψ)
    ((Finsupp.support_nonempty_iff.2 (by simpa using hf)).image _) ((Finsupp.support_nonempty_iff.2 (by simpa using hk0)).image _)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha1
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb1
  have hu : UniqueAdd f.coeff.support k.coeff.support a b := by
    intro x y hx hy hxy
    have := hab (Finset.mem_image_of_mem ψ hx) (Finset.mem_image_of_mem ψ hy)
      (by rw [← map_add, hxy, map_add])
    have hy' := hinj y hy b hb this.2
    subst hy'
    exact ⟨add_right_cancel hxy, rfl⟩
  have h4 := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu
  rw [hfk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h4
  rcases mul_eq_zero.1 h4.symm with h5 | h5
  · exact (Finsupp.mem_support_iff.1 ha) h5
  · exact (Finsupp.mem_support_iff.1 hb) h5

lemma split_exp {K : Type*} [Field K] (q : ℕ) [h : ExpChar K q] {m : ℕ} (hm : 0 < m) :
    ∃ e m' : ℕ, (m' : K) ≠ 0 ∧ m = m' * q ^ e := by
  cases h with
  | zero => exact ⟨0, m, by exact_mod_cast hm.ne', by simp⟩
  | prime hq =>
    obtain ⟨e, m', h1, h2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.ne_one
    exact ⟨e, m', by rwa [Ne, CharP.cast_eq_zero_iff K q], by rw [h2, mul_comm]⟩

section
variable {K : Type*} [Field K] {n : ℕ} {P : Set (Finset (Fin n) × Finset (Fin n))}

/-- All generators vanish at `(1, ..., 1)`. -/
lemma eval_one {f : MvPolynomial (Fin n) K} (hf : f ∈ binomialIdeal K P) :
    eval (fun _ => (1 : K)) f = 0 := by
  have : binomialIdeal K P ≤ RingHom.ker (eval (fun _ : Fin n => (1 : K))) := by
    refine Ideal.span_le.2 ?_
    rintro f ⟨q, _, rfl⟩
    simp [RingHom.mem_ker]
  exact this hf

lemma not_rad {f : MvPolynomial (Fin n) K} (h : eval (fun _ => (1 : K)) f ≠ 0) :
    f ∉ (binomialIdeal K P).radical := by
  rintro ⟨N, hN⟩
  have := eval_one hN
  rw [map_pow] at this
  exact h (eq_zero_of_pow_eq_zero this)

lemma var_nzd (hc : Cellular (binomialIdeal K P)) (i : Fin n) :
    Ideal.Quotient.mk (binomialIdeal K P) (X i) ∈ nonZeroDivisors _ := by
  refine (hc i).resolve_right ?_
  rintro ⟨N, hN⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hN
  exact not_rad (P := P) (K := K) (f := X i) (by simp) ⟨N, hN⟩

lemma cancel (hc : Cellular (binomialIdeal K P)) (m : Fin n →₀ ℕ) {f : MvPolynomial (Fin n) K}
    (h : monomial m 1 * f ∈ binomialIdeal K P) : f ∈ binomialIdeal K P := by
  have hm : Ideal.Quotient.mk (binomialIdeal K P) (monomial m 1) ∈ nonZeroDivisors _ := by
    rw [monomial_eq, Finsupp.prod, map_one, one_mul, map_prod]
    refine prod_mem fun i _ => ?_
    rw [map_pow]
    exact pow_mem (var_nzd hc i) _
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff hm).1 h

/-- Exponent vector of a monomial. -/
def ex (a : Fin n →₀ ℕ) : Fin n → ℤ := fun i => (a i : ℤ)

lemma prod_eq (A : Finset (Fin n)) :
    (∏ i ∈ A, X i : MvPolynomial (Fin n) K) = monomial (∑ i ∈ A, Finsupp.single i 1) 1 := by
  rw [monomial_sum_one]; rfl

lemma ex_ind (A : Finset (Fin n)) :
    ex (∑ i ∈ A, Finsupp.single i 1) = fun i => if i ∈ A then 1 else 0 := by
  funext i
  simp [ex, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma lattice_mem (hc : Cellular (binomialIdeal K P)) {v : Fin n → ℤ} (hv : v ∈ exponentLattice P) :
    ∀ a b : Fin n →₀ ℕ, ex a - ex b = v →
      (monomial a 1 - monomial b 1 : MvPolynomial (Fin n) K) ∈ binomialIdeal K P := by
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨q, hq, rfl⟩ := hv
    intro a b hab
    have h1 : (∏ i ∈ q.1, X i - ∏ j ∈ q.2, X j : MvPolynomial (Fin n) K) ∈ binomialIdeal K P :=
      Ideal.subset_span ⟨q, hq, rfl⟩
    rw [prod_eq, prod_eq] at h1
    set A : Fin n →₀ ℕ := ∑ i ∈ q.1, Finsupp.single i 1 with hA
    set B : Fin n →₀ ℕ := ∑ i ∈ q.2, Finsupp.single i 1 with hB
    have h2 : a + B = b + A := by
      ext i
      have := congrFun hab i
      have hA' := congrFun (ex_ind q.1) i
      have hB' := congrFun (ex_ind q.2) i
      rw [← hA] at hA'
      rw [← hB] at hB'
      simp only [ex, Pi.sub_apply] at this hA' hB'
      rw [← hA', ← hB'] at this
      simp only [Finsupp.add_apply]
      omega
    apply cancel hc B
    have : (monomial B 1 * (monomial a 1 - monomial b 1) : MvPolynomial (Fin n) K)
        = monomial b 1 * (monomial A 1 - monomial B 1) := by
      simp only [mul_sub, monomial_mul, mul_one]
      rw [add_comm B a, h2, add_comm B b]
    rw [this]
    exact Ideal.mul_mem_left _ _ h1
  | zero =>
    intro a b hab
    have : a = b := by
      ext i
      have := congrFun hab i
      simp only [ex, Pi.sub_apply, Pi.zero_apply] at this
      omega
    rw [this, sub_self]
    exact zero_mem _
  | add u w _ _ hu hw =>
    intro a b hab
    let s : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (u i).natAbs
    let c : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => ((a i : ℤ) + (u i).natAbs - u i).toNat
    have h1 := hu (s + a) c (by
      funext i
      simp only [ex, s, c, Pi.sub_apply, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega)
    have h2 := hw c (s + b) (by
      funext i
      have := congrFun hab i
      simp only [ex, s, c, Pi.sub_apply, Pi.add_apply, Finsupp.add_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply] at this ⊢
      omega)
    apply cancel hc s
    have h3 := add_mem h1 h2
    simpa only [sub_add_sub_cancel, mul_sub, monomial_mul, mul_one] using h3
  | neg u _ hu =>
    intro a b hab
    have := hu b a (by rw [← neg_sub, hab, neg_neg])
    rw [← neg_sub]
    exact neg_mem this

/-- The map to the group algebra of `ℤ^n / L`. -/
noncomputable def phi (K : Type*) [Field K] (P : Set (Finset (Fin n) × Finset (Fin n))) :
    MvPolynomial (Fin n) K →ₐ[K] AddMonoidAlgebra K ((Fin n → ℤ) ⧸ exponentLattice P) :=
  aeval fun i => AddMonoidAlgebra.single
    (QuotientAddGroup.mk' (exponentLattice P) (ex (Finsupp.single i 1))) 1

lemma ex_add (a b : Fin n →₀ ℕ) : ex (a + b) = ex a + ex b := by
  funext i; simp [ex]

lemma phi_monomial (a : Fin n →₀ ℕ) (c : K) :
    phi K P (monomial a c) = AddMonoidAlgebra.single (QuotientAddGroup.mk' (exponentLattice P) (ex a)) c := by
  have h1 : ∀ a : Fin n →₀ ℕ, phi K P (monomial a 1) =
      AddMonoidAlgebra.single (QuotientAddGroup.mk' (exponentLattice P) (ex a)) 1 := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero =>
      have : ex (0 : Fin n →₀ ℕ) = 0 := by funext i; simp [ex]
      rw [this, map_zero]
      exact map_one (phi K P)
    | add a b ha hb =>
      have : (monomial (a + b) 1 : MvPolynomial (Fin n) K) = monomial a 1 * monomial b 1 := by
        simp [monomial_mul]
      rw [this, map_mul, ha, hb, AddMonoidAlgebra.single_mul_single, ex_add, map_add, mul_one]
    | single i k =>
      have h2 : (monomial (Finsupp.single i k) 1 : MvPolynomial (Fin n) K) = X i ^ k := by
        rw [X_pow_eq_monomial]
      have h3 : ex (Finsupp.single i k) = k • ex (Finsupp.single i 1) := by
        funext j
        by_cases h : i = j <;> simp [ex, Finsupp.single_apply, h]
      rw [h2, map_pow, phi, aeval_X, AddMonoidAlgebra.single_pow, one_pow, h3, map_nsmul]
  have : (monomial a c : MvPolynomial (Fin n) K) = c • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, h1, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma phi_mem {f : MvPolynomial (Fin n) K} (hf : f ∈ binomialIdeal K P) : phi K P f = 0 := by
  have : binomialIdeal K P ≤ RingHom.ker (phi K P) := by
    refine Ideal.span_le.2 ?_
    rintro f ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, prod_eq, prod_eq, map_sub, phi_monomial, phi_monomial,
      sub_eq_zero]
    congr 1
    rw [← sub_eq_zero, ← map_sub]
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    rw [ex_ind, ex_ind]
    exact AddSubgroup.subset_closure ⟨q, hq, rfl⟩
  exact this hf

lemma mem_of_phi (hc : Cellular (binomialIdeal K P)) {f : MvPolynomial (Fin n) K}
    (hf : phi K P f = 0) : f ∈ binomialIdeal K P := by
  classical
  let I := binomialIdeal K P
  let r : ((Fin n → ℤ) ⧸ exponentLattice P) → MvPolynomial (Fin n) K ⧸ I := fun g =>
    if h : ∃ a : Fin n →₀ ℕ, QuotientAddGroup.mk' (exponentLattice P) (ex a) = g then
      Ideal.Quotient.mk I (monomial h.choose 1) else 0
  have hr : ∀ a : Fin n →₀ ℕ, r (QuotientAddGroup.mk' (exponentLattice P) (ex a)) =
      Ideal.Quotient.mk I (monomial a 1) := by
    intro a
    have h : ∃ b : Fin n →₀ ℕ, QuotientAddGroup.mk' (exponentLattice P) (ex b) =
      QuotientAddGroup.mk' (exponentLattice P) (ex a) := ⟨a, rfl⟩
    simp only [r]
    rw [dif_pos h]
    refine Ideal.Quotient.eq.2 (lattice_mem hc ?_ _ _ rfl)
    have := h.choose_spec
    rw [← sub_eq_zero, ← map_sub] at this
    exact (QuotientAddGroup.eq_zero_iff _).1 this
  have h1 : ∀ f : MvPolynomial (Fin n) K,
      Finsupp.linearCombination K r (phi K P f).coeff = Ideal.Quotient.mk I f := by
    intro f
    induction f using MvPolynomial.induction_on' with
    | monomial a c =>
      rw [phi_monomial]
      have : (monomial a c : MvPolynomial (Fin n) K) = c • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [this, AddMonoidAlgebra.coeff_single]
      refine (Finsupp.linearCombination_single K c _).trans ?_
      rw [hr]
      rfl
    | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, map_add, map_add, hp, hq]
  have h2 := h1 f
  rw [hf, AddMonoidAlgebra.coeff_zero, map_zero] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 h2.symm

lemma criterion (hc : Cellular (binomialIdeal K P)) :
    (binomialIdeal K P).IsPrimary ↔
      ∀ v : Fin n → ℤ, (∃ m : ℕ, 0 < m ∧ m • v ∈ exponentLattice P) →
        ∃ e : ℕ, ringExpChar K ^ e • v ∈ exponentLattice P := by
  classical
  constructor
  · rintro hI v ⟨m, hm, hv⟩
    obtain ⟨e, m', hm', hmm⟩ := split_exp (K := K) (ringExpChar K) hm
    refine ⟨e, ?_⟩
    set w := ringExpChar K ^ e • v with hw
    have hw' : m' • w ∈ exponentLattice P := by rw [hw, ← mul_smul, ← hmm]; exact hv
    let a : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (w i).toNat
    let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (-w i).toNat
    have hab : ex a - ex b = w := by
      funext i
      simp only [ex, a, b, Pi.sub_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      omega
    have hsm : ∀ c : Fin n →₀ ℕ, ex (m' • c) = m' • ex c := by
      intro c; funext i; simp [ex]
    have h1 := lattice_mem hc hw' (m' • a) (m' • b) (by rw [hsm, hsm, ← smul_sub, hab])
    have h2 : (monomial (m' • a) 1 - monomial (m' • b) 1 : MvPolynomial (Fin n) K) =
        (monomial a 1 - monomial b 1) *
          ∑ i ∈ Finset.range m', monomial a 1 ^ i * monomial b 1 ^ (m' - 1 - i) := by
      rw [mul_comm, (Commute.all _ _).geom_sum₂_mul, monomial_pow, monomial_pow, one_pow]
    rw [h2] at h1
    have h3 := (Ideal.isPrimary_iff.1 hI).2 h1
    have h4 := h3.resolve_right (not_rad (by
      simp only [map_sum, map_mul, map_pow, eval_monomial, one_pow, Finsupp.prod, Finset.prod_const_one,
        mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact hm'))
    have h5 := phi_mem h4
    rw [map_sub, phi_monomial, phi_monomial, sub_eq_zero] at h5
    have h6 := (AddMonoidAlgebra.single_left_inj (one_ne_zero : (1 : K) ≠ 0)).1 h5
    rw [← sub_eq_zero, ← map_sub, hab] at h6
    exact (QuotientAddGroup.eq_zero_iff _).1 h6
  · intro hL
    refine Ideal.isPrimary_iff.2 ⟨?_, ?_⟩
    · intro h
      have := eval_one (K := K) (P := P) (f := 1) (by rw [h]; trivial)
      simp at this
    · intro f g hfg
      have h1 := phi_mem hfg
      rw [map_mul] at h1
      haveI : AddGroup.FG ((Fin n → ℤ) ⧸ exponentLattice P) := inferInstance
      have := groupAlg (ringExpChar K) (G := (Fin n → ℤ) ⧸ exponentLattice P) ?_ _ _ h1
      · rcases this with h | ⟨N, h⟩
        · exact Or.inl (mem_of_phi hc h)
        · right
          exact ⟨N, mem_of_phi hc (by rw [map_pow]; exact h)⟩
      · intro x
        obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (exponentLattice P) x
        rintro ⟨m, hm, h⟩
        rw [← map_nsmul] at h
        obtain ⟨e, he⟩ := hL v ⟨m, hm, (QuotientAddGroup.eq_zero_iff _).1 h⟩
        refine ⟨e, ?_⟩
        rw [← map_nsmul]
        exact (QuotientAddGroup.eq_zero_iff _).2 he

end
/-- Two blocks of six variables. -/
def col (i : Fin 12) : Fin 2 := if i.1 < 6 then 0 else 1

/-- A representative of each block. -/
def rep (j : Fin 2) : Fin 12 := if j = 0 then 0 else 6

lemma col_rep (j : Fin 2) : col (rep j) = j := by revert j; decide

/-- Generators `x_i - x_j` inside the blocks, and the difference of the two block products. -/
def Q : Set (Finset (Fin 12) × Finset (Fin 12)) :=
  {q | (∃ i j, i ≠ j ∧ col i = col j ∧ q = ({i}, {j})) ∨
    q = (Finset.univ.filter (fun i => col i = 0), Finset.univ.filter (fun i => col i = 1))}

lemma Q_adm : Admissible Q := by
  rintro q (⟨i, j, hij, _, rfl⟩ | rfl)
  · exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _, by simpa using hij⟩
  · decide

lemma unit_mem (i j : Fin 12) (h : col i = col j) :
    (Pi.single i 1 - Pi.single j 1 : Fin 12 → ℤ) ∈ exponentLattice Q := by
  by_cases hij : i = j
  · rw [hij, sub_self]; exact zero_mem _
  · refine AddSubgroup.subset_closure ⟨({i}, {j}), Or.inl ⟨i, j, hij, h, rfl⟩, ?_⟩
    funext k
    simp [Pi.single_apply]

lemma six_mem : 6 • (Pi.single 0 1 - Pi.single 6 1 : Fin 12 → ℤ) ∈ exponentLattice Q := by
  have h1 : (fun i => (if i ∈ Finset.univ.filter (fun i => col i = 0) then 1 else 0) -
      (if i ∈ Finset.univ.filter (fun i => col i = 1) then 1 else 0) : Fin 12 → ℤ) ∈
      exponentLattice Q := AddSubgroup.subset_closure ⟨_, Or.inr rfl, rfl⟩
  have h2 : (∑ i ∈ Finset.univ.filter (fun i => col i = 0),
      (Pi.single 0 1 - Pi.single i 1) : Fin 12 → ℤ) ∈ exponentLattice Q :=
    sum_mem fun i hi => unit_mem _ _ (by rw [(Finset.mem_filter.1 hi).2]; rfl)
  have h3 : (∑ i ∈ Finset.univ.filter (fun i => col i = 1),
      (Pi.single i 1 - Pi.single 6 1) : Fin 12 → ℤ) ∈ exponentLattice Q :=
    sum_mem fun i hi => unit_mem _ _ (by rw [(Finset.mem_filter.1 hi).2]; rfl)
  have h4 := add_mem (add_mem h1 h2) h3
  convert h4 using 1
  decide +kernel

/-- Sum over the first block. -/
def ell : (Fin 12 → ℤ) →+ ZMod 6 where
  toFun v := ((∑ i ∈ Finset.univ.filter (fun i => col i = 0), v i : ℤ) : ZMod 6)
  map_zero' := by simp
  map_add' u v := by simp [Finset.sum_add_distrib]

lemma ell_mem {v : Fin 12 → ℤ} (hv : v ∈ exponentLattice Q) : ell v = 0 := by
  have : exponentLattice Q ≤ ell.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro v ⟨q, (⟨i, j, hij, h, rfl⟩ | rfl), rfl⟩
    · change ell _ = 0
      revert i j
      decide +kernel
    · change ell _ = 0
      decide +kernel
  exact this hv

section
variable (K : Type*) [Field K]

/-- Identify the variables of each block. -/
noncomputable def theta : MvPolynomial (Fin 12) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval fun i => X (col i)

/-- The section of `theta`. -/
noncomputable def sec : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 12) K :=
  aeval fun j => X (rep j)

lemma cardc (j : Fin 2) : (Finset.univ.filter (fun i => col i = j)).card = 6 := by
  revert j; decide

lemma prodc {R : Type*} [CommRing R] (j : Fin 2) (g : Fin 2 → R) :
    ∏ i ∈ Finset.univ.filter (fun i => col i = j), g (col i) = g j ^ 6 := by
  rw [Finset.prod_congr rfl (g := fun _ => g j) (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.prod_const, cardc]

lemma sec_theta (f : MvPolynomial (Fin 12) K) :
    Ideal.Quotient.mk (binomialIdeal K Q) (sec K (theta K f)) =
      Ideal.Quotient.mk (binomialIdeal K Q) f := by
  have : ((Ideal.Quotient.mkₐ K (binomialIdeal K Q)).comp ((sec K).comp (theta K))) =
      Ideal.Quotient.mkₐ K (binomialIdeal K Q) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, theta, sec, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    by_cases h : rep (col i) = i
    · rw [h]
    · refine Ideal.Quotient.eq.2 (Ideal.subset_span
        ⟨({rep (col i)}, {i}), Or.inl ⟨_, _, h, col_rep _, rfl⟩, by simp⟩)
  exact DFunLike.congr_fun this f

lemma mem_iff (f : MvPolynomial (Fin 12) K) :
    f ∈ binomialIdeal K Q ↔ (X 0 ^ 6 - X 1 ^ 6 : MvPolynomial (Fin 2) K) ∣ theta K f := by
  constructor
  · intro hf
    have : binomialIdeal K Q ≤
        (Ideal.span {(X 0 ^ 6 - X 1 ^ 6 : MvPolynomial (Fin 2) K)}).comap (theta K) := by
      refine Ideal.span_le.2 ?_
      rintro f ⟨q, (⟨i, j, hij, h, rfl⟩ | rfl), rfl⟩
      · simp [theta, h]
      · rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
        simp only [theta, map_sub, map_prod, aeval_X]
        rw [prodc 0 (fun j => (X j : MvPolynomial (Fin 2) K)),
          prodc 1 (fun j => (X j : MvPolynomial (Fin 2) K))]
    exact Ideal.mem_span_singleton.1 (this hf)
  · rintro ⟨g, hg⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← sec_theta, hg, map_mul, map_mul]
    have h0 : (∏ i ∈ Finset.univ.filter (fun i => col i = 0), X i -
        ∏ i ∈ Finset.univ.filter (fun i => col i = 1), X i : MvPolynomial (Fin 12) K) ∈
          binomialIdeal K Q := Ideal.subset_span ⟨_, Or.inr rfl, rfl⟩
    have h1 := Ideal.Quotient.eq_zero_iff_mem.2 h0
    rw [← sec_theta] at h1
    simp only [theta, map_sub, map_prod, aeval_X] at h1
    rw [prodc 0 (fun j => Ideal.Quotient.mk (binomialIdeal K Q) (sec K (X j))),
      prodc 1 (fun j => Ideal.Quotient.mk (binomialIdeal K Q) (sec K (X j)))] at h1
    rw [map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h1, zero_mul]

lemma Q_cell : Cellular (binomialIdeal K Q) := by
  intro i
  left
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_iff, map_mul] at hx
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_iff]
  have hX : theta K (X i) = X (col i) := by simp [theta]
  rw [hX] at hx
  obtain ⟨g, hg⟩ := hx
  have hp : Prime (X (col i) : MvPolynomial (Fin 2) K) := X_prime
  have hd : ¬ (X (col i) : MvPolynomial (Fin 2) K) ∣ (X 0 ^ 6 - X 1 ^ 6) := by
    intro h
    generalize col i = j at h hp
    have h01 : ¬ (X 0 : MvPolynomial (Fin 2) K) ∣ X 1 := by rw [X_dvd_X]; decide
    have h10 : ¬ (X 1 : MvPolynomial (Fin 2) K) ∣ X 0 := by rw [X_dvd_X]; decide
    fin_cases j
    · exact h01 (hp.dvd_of_dvd_pow ((dvd_sub_right (dvd_pow_self _ (by norm_num))).1 h))
    · exact h10 (hp.dvd_of_dvd_pow ((dvd_sub_left (dvd_pow_self _ (by norm_num))).1 h))
  have h2 : (X (col i) : MvPolynomial (Fin 2) K) ∣ (X 0 ^ 6 - X 1 ^ 6) * g :=
    ⟨theta K f, by rw [← hg, mul_comm]⟩
  obtain ⟨g', rfl⟩ := (hp.dvd_or_dvd h2).resolve_left hd
  refine ⟨g', mul_right_cancel₀ hp.ne_zero ?_⟩
  rw [hg]; ring

lemma Q_not : ¬ (binomialIdeal K Q).IsPrimary := by
  intro h
  obtain ⟨e, he⟩ := (criterion (Q_cell K)).1 h (Pi.single 0 1 - Pi.single 6 1)
    ⟨6, by norm_num, six_mem⟩
  have h1 := ell_mem he
  have h2 : ell (Pi.single 0 1 - Pi.single 6 1) = 1 := by decide +kernel
  rw [map_nsmul, h2, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  rcases expChar_is_prime_or_one K (ringExpChar K) with hp | hp
  · have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h1))
    have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1
      (Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by norm_num) h1))
    omega
  · rw [hp, one_pow] at h1
    omega

end

end OMA.P_mo_313763_c2

theorem OMA.solution : type_of% @OMA.S_mo_313763_c2.main := by
  intro K _
  exact ⟨⟨12, OMA.P_mo_313763_c2.Q, OMA.P_mo_313763_c2.Q_adm, OMA.P_mo_313763_c2.Q_cell K,
    OMA.P_mo_313763_c2.Q_not K⟩, fun n P _ hc => OMA.P_mo_313763_c2.criterion hc⟩
