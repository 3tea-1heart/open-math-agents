import OMAStatements.S_mo_172071_c2

namespace OMA.P_mo_172071_c2

open Polynomial OMA.S_mo_172071_c2
open scoped Kronecker

variable {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}

lemma sum_univ_split (F : Fin N × Fin N → R) (hF : ∀ i, F (i, i) = 0) :
    ∑ x, F x = ∑ p : Pairs N, (F p.1 + F p.1.swap) := by
  classical
  have h1 : ∑ p : Pairs N, F p.1 = ∑ x : Fin N × Fin N, if x.1 < x.2 then F x else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) _).symm
  have h2 : ∑ p : Pairs N, F p.1.swap = ∑ x : Fin N × Fin N, if x.2 < x.1 then F x else 0 := by
    have : ∑ p : Pairs N, F p.1.swap
        = ∑ x : Fin N × Fin N, if x.1 < x.2 then F x.swap else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun x : Fin N × Fin N => F x.swap)).symm
    rw [this, ← Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N))]
    simp
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨i, j⟩ := x
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.asymm]
  · subst h; simp [hF]
  · simp [h, h.asymm]

/-- summing a product of alternating expressions -/
lemma sum_alt (f g : Fin N × Fin N → R) :
    ∑ p : Pairs N, (f p.1 - f p.1.swap) * (g p.1 - g p.1.swap)
      = ∑ x, (f x - f x.swap) * g x := by
  rw [sum_univ_split (fun x => (f x - f x.swap) * g x) (by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.swap_swap]
  ring

/-- the second compound -/
def comp2 (V : Matrix (Fin N) (Fin N) R) : Matrix (Pairs N) (Pairs N) R :=
  fun p q => V p.1.1 q.1.1 * V p.1.2 q.1.2 - V p.1.1 q.1.2 * V p.1.2 q.1.1

lemma comp2_mul (V V' : Matrix (Fin N) (Fin N) R) : comp2 V * comp2 V' = comp2 (V * V') := by
  ext p r
  rw [Matrix.mul_apply]
  have := sum_alt (fun x => V p.1.1 x.1 * V p.1.2 x.2) (fun x => V' x.1 r.1.1 * V' x.2 r.1.2)
  simp only [Prod.fst_swap, Prod.snd_swap] at this
  have h2 : ∀ q : Pairs N, comp2 V p q * comp2 V' q r =
    (V p.1.1 q.1.1 * V p.1.2 q.1.2 - V p.1.1 q.1.2 * V p.1.2 q.1.1) *
      (V' q.1.1 r.1.1 * V' q.1.2 r.1.2 - V' q.1.2 r.1.1 * V' q.1.1 r.1.2) := by
    intro q; simp only [comp2]; ring
  rw [Finset.sum_congr rfl fun q _ => h2 q, this]
  simp only [comp2, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type, sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma comp2_smul_one (d : R) :
    comp2 (d • (1 : Matrix (Fin N) (Fin N) R)) = (d ^ 2) • (1 : Matrix (Pairs N) (Pairs N) R) := by
  ext ⟨⟨i, j⟩, h⟩ ⟨⟨k, l⟩, h'⟩
  simp only [comp2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Subtype.mk.injEq,
    Prod.mk.injEq]
  simp only at h h'
  by_cases a : i = k <;> by_cases b : j = l <;> by_cases c : i = l <;> by_cases e : j = k <;>
    simp_all [sq]
  all_goals omega

/-- left eigenvectors of the companion matrix -/
lemma vecMul_companion (P : R[X]) (hP : P.Monic) (hN : P.natDegree = N) (t : R)
    (ht : P.eval t = 0) :
    Matrix.vecMul (fun i : Fin N => t ^ (i : ℕ)) (companion N P)
      = t • (fun i : Fin N => t ^ (i : ℕ)) := by
  ext j
  simp only [Matrix.vecMul, dotProduct, companion, Pi.smul_apply, smul_eq_mul]
  by_cases h : (j : ℕ) + 1 = N
  · simp only [h, if_true]
    rw [eval_eq_sum_range, hN, Finset.sum_range_succ] at ht
    have h1 : P.coeff N = 1 := by rw [← hN]; exact hP
    rw [h1, one_mul, Finset.sum_range] at ht
    rw [← pow_succ', h]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [neg_eq_iff_add_eq_zero, ← ht]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp only [h, if_false]
    have hj : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hj⟩ : Fin N)]
    · simp [pow_succ']
    · intro b _ hb
      have : (b : ℕ) ≠ (j : ℕ) + 1 := fun hh => hb (Fin.ext hh)
      simp [this]
    · simp

lemma vecMul_kron (P : R[X]) (u v : Fin N → R) (x y : R)
    (hu : Matrix.vecMul u (companion N P) = x • u) (hv : Matrix.vecMul v (companion N P) = y • v) :
    Matrix.vecMul (fun k : Fin N × Fin N => u k.1 * v k.2) (kronSq N P)
      = (x - y) ^ 2 • (fun k : Fin N × Fin N => u k.1 * v k.2) := by
  have key : Matrix.vecMul (fun k : Fin N × Fin N => u k.1 * v k.2)
      (companion N P ⊗ₖ (1 : Matrix (Fin N) (Fin N) R) -
        (1 : Matrix (Fin N) (Fin N) R) ⊗ₖ companion N P)
      = (x - y) • (fun k : Fin N × Fin N => u k.1 * v k.2) := by
    ext ⟨r, s⟩
    have hu' := congrFun hu r
    have hv' := congrFun hv s
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hu' hv'
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.kroneckerMap_apply, mul_sub, Finset.sum_sub_distrib, Fintype.sum_prod_type,
      Matrix.one_apply]
    have a1 : ∑ k, ∑ l, u k * v l * (companion N P k r * if l = s then 1 else 0)
        = x * u r * v s := by
      rw [← hu', Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp; ring
    have a2 : ∑ k, ∑ l, u k * v l * ((if k = r then 1 else 0) * companion N P l s)
        = u r * (y * v s) := by
      rw [← hv', Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp; ring
    rw [a1, a2]; ring
  rw [kronSq, pow_two, ← Matrix.vecMul_vecMul, key, Matrix.smul_vecMul, key, smul_smul, pow_two]

lemma comp2_disc (P : R[X]) (V : Matrix (Fin N) (Fin N) R) (z : Fin N → R)
    (hV : ∀ i, Matrix.vecMul (V i) (companion N P) = z i • V i) :
    comp2 V * discMatrix N P
      = Matrix.diagonal (fun p : Pairs N => (z p.1.1 - z p.1.2) ^ 2) * comp2 V := by
  ext p r
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  have := sum_alt (fun x => V p.1.1 x.1 * V p.1.2 x.2) (fun x => kronSq N P x r.1)
  simp only [Prod.fst_swap, Prod.snd_swap] at this
  change ∑ q : Pairs N, (V p.1.1 q.1.1 * V p.1.2 q.1.2 - V p.1.1 q.1.2 * V p.1.2 q.1.1) *
    (kronSq N P q.1 r.1 - kronSq N P q.1.swap r.1) = _
  rw [this]
  have e1 := congrFun (vecMul_kron P _ _ _ _ (hV p.1.1) (hV p.1.2)) r.1
  have e2 := congrFun (vecMul_kron P _ _ _ _ (hV p.1.2) (hV p.1.1)) r.1
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at e1 e2
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [e1]
  have e3 : ∑ x : Fin N × Fin N, V p.1.1 x.2 * V p.1.2 x.1 * kronSq N P x r.1 =
      (z p.1.2 - z p.1.1) ^ 2 * (V p.1.2 r.1.1 * V p.1.1 r.1.2) := by
    rw [← e2]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e3, comp2]; ring

lemma charpoly_domain [IsDomain R] (P : R[X]) (hN : P.natDegree = N)
    (z : Fin N → R) (hz : Function.Injective z) (h : P = ∏ i, (X - C (z i))) :
    (discMatrix N P).charpoly = ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
  have hP : P.Monic := by rw [h]; exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hev : ∀ i, P.eval (z i) = 0 := by
    intro i
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set V : Matrix (Fin N) (Fin N) R := Matrix.vandermonde z with hVdef
  have hV : ∀ i, Matrix.vecMul (V i) (companion N P) = z i • V i := fun i =>
    vecMul_companion P hP hN (z i) (hev i)
  have hd : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hW : (comp2 V).det ≠ 0 := by
    have h1 : comp2 V * comp2 V.adjugate = (V.det ^ 2) • 1 := by
      rw [comp2_mul, Matrix.mul_adjugate, comp2_smul_one]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h2
    intro h0
    rw [h0, zero_mul] at h2
    exact pow_ne_zero _ (pow_ne_zero _ hd) h2.symm
  have hc := comp2_disc P V z hV
  rw [← Matrix.charpoly_diagonal (fun p : Pairs N => (z p.1.1 - z p.1.2) ^ 2)]
  set D := Matrix.diagonal (fun p : Pairs N => (z p.1.1 - z p.1.2) ^ 2)
  have h3 : (comp2 V).map C * (discMatrix N P).charmatrix = D.charmatrix * (comp2 V).map C := by
    have hc' := congrArg (fun M => M.map (C : R →+* R[X])) hc
    simp only [Matrix.map_mul] at hc'
    simp only [Matrix.charmatrix, mul_sub, sub_mul, RingHom.mapMatrix_apply]
    rw [hc', (Matrix.scalar_commute (X : R[X]) (fun r => mul_comm _ _) _).eq]
  have h4 := congrArg Matrix.det h3
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at h4
  have h5 : ((comp2 V).map C).det ≠ 0 := by
    have : ((comp2 V).map C).det = C (comp2 V).det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact C_ne_zero.mpr hW
  exact mul_right_cancel₀ h5 h4

lemma discMatrix_map (f : R →+* S) (P : R[X]) :
    (discMatrix N P).map f = discMatrix N (P.map f) := by
  have h0 : (companion N P).map f = companion N (P.map f) := by
    ext i j
    simp only [companion, Matrix.map_apply, coeff_map]
    split_ifs <;> simp
  have h1 : (kronSq N P).map f = kronSq N (P.map f) := by
    rw [kronSq, kronSq, ← h0, ← RingHom.mapMatrix_apply, map_pow, map_sub]
    congr 2
    · ext a b
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite f]
    · ext a b
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite f]
  ext p q
  have a := congrFun (congrFun h1 p.1) q.1
  have b := congrFun (congrFun h1 p.1.swap) q.1
  simp only [Matrix.map_apply] at a b
  simp only [discMatrix, Matrix.map_apply, map_sub, a, b]

lemma charpoly_all (z : Fin N → S) :
    (discMatrix N (∏ i, (X - C (z i)))).charpoly
      = ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
  let f : MvPolynomial (Fin N) ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) z
  have h := charpoly_domain (R := MvPolynomial (Fin N) ℤ) (N := N)
    (∏ i, (X - C (MvPolynomial.X i))) (by simp [natDegree_prod_of_monic, monic_X_sub_C])
    MvPolynomial.X (MvPolynomial.X_injective) rfl
  have h' := congrArg (Polynomial.map f) h
  rw [← Matrix.charpoly_map, discMatrix_map] at h'
  simpa [Polynomial.map_prod, f] using h'

lemma prod_univ_split (F : Fin N × Fin N → R) (hF : ∀ i, F (i, i) = 1) :
    ∏ x, F x = ∏ p : Pairs N, (F p.1 * F p.1.swap) := by
  classical
  have h1 : ∏ p : Pairs N, F p.1 = ∏ x : Fin N × Fin N, if x.1 < x.2 then F x else 1 := by
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype _ (by simp) _).symm
  have h2 : ∏ p : Pairs N, F p.1.swap = ∏ x : Fin N × Fin N, if x.2 < x.1 then F x else 1 := by
    have : ∏ p : Pairs N, F p.1.swap
        = ∏ x : Fin N × Fin N, if x.1 < x.2 then F x.swap else 1 := by
      rw [← Finset.prod_filter]
      exact (Finset.prod_subtype _ (by simp) (fun x : Fin N × Fin N => F x.swap)).symm
    rw [this, ← Equiv.prod_comp (Equiv.prodComm (Fin N) (Fin N))]
    simp
  rw [Finset.prod_mul_distrib, h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨i, j⟩ := x
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.asymm]
  · subst h; simp [hF]
  · simp [h, h.asymm]

lemma resultant_roots [Nontrivial S] (z : Fin N → S) (Q : S[X])
    (hQ : Q = ∏ i, (X - C (z i))) (hN : Q.natDegree = N) :
    resultant Q (derivative Q) N (N - 1)
      = ∏ p : Pairs N, (-((z p.1.1 - z p.1.2) ^ 2)) := by
  classical
  have hdeg : (derivative Q).natDegree ≤ N - 1 := by
    rw [← hN]; exact natDegree_derivative_le Q
  have h1 := resultant_prod_left (Finset.univ : Finset (Fin N)) (fun i => X - C (z i))
    (derivative Q) (N - 1) (by simp) hdeg
  rw [← hQ, hN] at h1
  rw [h1]
  have h2 : ∀ i : Fin N, (X - C (z i)).resultant (derivative Q) (X - C (z i)).natDegree (N - 1)
      = ∏ j, if i = j then 1 else z i - z j := by
    intro i
    rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg]
    have h3 := Lagrange.eval_nodal_derivative_eval_node_eq (s := Finset.univ) (v := z)
      (Finset.mem_univ i)
    rw [Lagrange.nodal, ← hQ] at h3
    rw [h3, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Lagrange.eval_nodal]
    simp only [if_true, one_mul]
    refine Finset.prod_congr (M := S) rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]
  rw [Finset.prod_congr rfl fun i _ => h2 i]
  have h4 := prod_univ_split
    (fun x : Fin N × Fin N => if x.1 = x.2 then (1 : S) else z x.1 - z x.2) (by simp)
  rw [Fintype.prod_prod_type] at h4
  rw [h4]
  refine Finset.prod_congr rfl fun p _ => ?_
  have := p.2.ne
  simp only [Prod.fst_swap, Prod.snd_swap, if_neg this, if_neg this.symm]
  ring

lemma discr_roots (f : R →+* S) (P : R[X]) (hP : P.Monic) (hN : P.natDegree = N)
    (z : Fin N → S) (h : P.map f = ∏ i, (X - C (z i))) :
    ∏ p : Pairs N, (-((z p.1.1 - z p.1.2) ^ 2)) = (-1) ^ (N * (N - 1) / 2) * f P.discr := by
  nontriviality S
  have : Nontrivial R := f.domain_nontrivial
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    have h1 : P = C 1 := by rw [C_1]; exact eq_one_of_monic_natDegree_zero hP hN
    have : IsEmpty (Pairs 0) := ⟨fun p => p.1.1.elim0⟩
    rw [h1, discr_C]
    simp
  · have h1 := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp (by omega))
    rw [hN, hP.leadingCoeff, mul_one] at h1
    have h2 := congrArg f h1
    rw [← resultant_map_map, ← derivative_map,
      resultant_roots z _ h (by rw [hP.natDegree_map, hN])] at h2
    rw [h2]; simp

end OMA.P_mo_172071_c2

open Polynomial OMA.S_mo_172071_c2 OMA.P_mo_172071_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_172071_c2.main := by
  intro R S _ _ _ N P z hP hN h
  have h1 : (discMatrix N P).charpoly.map (algebraMap R S) =
      ∏ p : Pairs N, (X - C ((z p.1.1 - z p.1.2) ^ 2)) := by
    rw [← Matrix.charpoly_map, discMatrix_map, h, charpoly_all]
  refine ⟨h1, ?_⟩
  rw [← coeff_map, h1, ← discr_roots _ P hP hN z h, coeff_zero_eq_eval_zero, eval_prod]
  exact Finset.prod_congr rfl fun p _ => by simp
