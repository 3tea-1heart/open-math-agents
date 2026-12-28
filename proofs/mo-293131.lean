import OMAStatements.S_mo_293131
import Mathlib

-- Problem: mo-293131
-- Upstream: https://mathoverflow.net/questions/293131
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_293131

open OMA.S_mo_293131 Polynomial LaurentPolynomial

theorem mem {a : LineBundleAtlas} (n : ℤ) (s : ∀ i, a.A i)
    (h : ∀ i j, ((a.g i j ^ n : (a.Aij i j)ˣ) : a.Aij i j) * a.resL i j (s i) = a.resR i j (s j)) :
    (fun i => AddMonoidAlgebra.single n (s i)) ∈ RegularFunctionOnZ a := fun i j d => by
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with hd
  · rw [← hd, h]
  · simp

noncomputable def piece (a : LineBundleAtlas) (k : ℤ) :
    GlobalSection a k →+ RegularFunctionOnZ a where
  toFun s := ⟨_, mem (-k) s.1 fun i j => by
    rw [s.2 i j, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]⟩
  map_zero' := Subtype.ext <| funext fun _ => AddMonoidAlgebra.single_zero _
  map_add' _ _ := Subtype.ext <| funext fun _ => AddMonoidAlgebra.single_add _ _ _

noncomputable def assemble (a : LineBundleAtlas) : SectionRing a →+* RegularFunctionOnZ a :=
  DirectSum.toSemiring (piece a) (Subtype.ext <| funext fun _ => rfl) fun s t => Subtype.ext <| funext fun i => by
    refine .trans ?_ (AddMonoidAlgebra.single_mul_single ..).symm
    rw [← neg_add]
    rfl

theorem assemble_coeff (a : LineBundleAtlas) (s : SectionRing a) (d : ℤ) (i : a.ι) :
    ((assemble a s).1 i).coeff d = (s (-d)).1 i := by
  classical
  induction s using DirectSum.induction_on with
  | zero => simp
  | of k x =>
    rw [assemble, DirectSum.toSemiring_of]
    change (AddMonoidAlgebra.single (-k) (x.1 i)).coeff d = _
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [neg_neg, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (by omega : -d ≠ k)]
      rfl
  | add x y hx hy => simp [hx, hy]

theorem assemble_bijective (a : LineBundleAtlas) : Function.Bijective (assemble a) := by
  classical
  refine ⟨fun s t h => ?_, fun f => ?_⟩
  · ext k i
    have := congrArg (fun f => (f.1 i).coeff (-k)) h
    rwa [assemble_coeff, assemble_coeff, neg_neg] at this
  let S : Finset ℤ := Finset.univ.biUnion fun i => (f.1 i).coeff.support.image Neg.neg
  refine ⟨DirectSum.mk _ S fun k => ⟨fun i => (f.1 i).coeff (-k), fun i j => by
    dsimp only
    rw [← f.2 i j, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]⟩,
    Subtype.ext (funext fun i => LaurentPolynomial.ext fun d => ?_)⟩
  rw [assemble_coeff]
  by_cases h : -d ∈ S
  · rw [DirectSum.mk_apply_of_mem h]
    simp
  · rw [DirectSum.mk_apply_of_notMem h]
    refine (Finsupp.notMem_support_iff.mp fun hd => h ?_).symm
    simp [S]
    exact ⟨i, Finsupp.mem_support_iff.mp hd⟩

variable {R : Type} [CommRing R]

theorem ev (p : R[X]) : aeval (T (R := R) 1) p = toLaurent p :=
  DFunLike.congr_fun (algHom_ext (by simp) : aeval (T (R := R) 1) = toLaurentAlg) p

theorem iv (p : R[X]) : aeval (T (R := R) (-1)) p = invert (toLaurent p) :=
  DFunLike.congr_fun (algHom_ext (by simp) :
    aeval (T (R := R) (-1)) = invert.toAlgHom.comp toLaurentAlg) p

theorem ai : Function.Injective (aeval (R := R) (T (R := R) (-1))) := fun p q h =>
  toLaurent_injective (invert.injective (by rwa [← iv, ← iv]))

theorem zT (u : (R[T;T⁻¹])ˣ) (e n : ℤ) (x : R[T;T⁻¹]) (h : (u : R[T;T⁻¹]) = T e) :
    ((u ^ n : (R[T;T⁻¹])ˣ) : R[T;T⁻¹]) * x = T (n * e) * x := by
  rw [show u = (AddMonoidAlgebra.of R ℤ).toHomUnits (.ofAdd e) from Units.ext h, ← map_zpow,
    ← ofAdd_zsmul]
  rfl

theorem memP (n : ℤ) (a : Bool → R[X])
    (h : aeval (T (R := R) 1) (a false) = T n * aeval (T (R := R) (-1)) (a true)) :
    (fun i => AddMonoidAlgebra.single n (a i)) ∈ RegularFunctionOnZ (p1TautologicalAtlas R) :=
  mem (a := p1TautologicalAtlas R) n a fun i j => by
    cases i <;> cases j
    · exact (show ((1 : (R[X])ˣ) ^ n).val * a false = a false by simp)
    · refine (zT ((p1TautologicalAtlas R).g false true) (-1) n (aeval (T (R := R) 1) (a false)) rfl).trans ?_
      rw [h, ← mul_assoc, ← T_add]
      simp
      rfl
    · refine (zT ((p1TautologicalAtlas R).g true false) 1 n (aeval (T (R := R) (-1)) (a true)) rfl).trans ?_
      rw [mul_one]
      exact h.symm
    · exact (show ((1 : (R[X])ˣ) ^ n).val * a true = a true by simp)

theorem key (p q : R[X]) (e : ℤ)
    (h : aeval (T (R := R) (-1)) q = T e * aeval (T (R := R) 1) p) (m : ℕ) (hm : 0 < e + m) :
    p.coeff m = 0 := by
  rw [iv, ev] at h
  have H := congrArg (fun f : R[T;T⁻¹] => f.coeff (e + m)) h
  simp only [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, invert_apply, coeff_toLaurent,
    neg_add_cancel_left] at H
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp; omega)] at H
  exact (Finsupp.mapDomain_apply Nat.castEmbedding.injective _ m).symm.trans H.symm

theorem chart_inj (F G : Bool → R[X][T;T⁻¹]) (hF : F ∈ RegularFunctionOnZ (p1TautologicalAtlas R))
    (hG : G ∈ RegularFunctionOnZ (p1TautologicalAtlas R)) (h : F false = G false) : F = G := by
  refine funext fun i => ?_
  cases i
  · exact h
  exact LaurentPolynomial.ext fun d => ai ((hF false true d).symm.trans (by rw [h]; exact hG false true d))

theorem pos (k : ℤ) (hk : 0 < k) (s : GlobalSection (p1TautologicalAtlas R) k) : s = 0 := by
  have h : aeval (T (R := R) (-1)) (s.1 true) = T (k * 1) * aeval (T (R := R) 1) (s.1 false) :=
    (s.2 true false).trans (zT _ 1 k _ rfl)
  have z : Eq (α := R[X]) (s.1 false) 0 := Polynomial.ext fun m =>
    (key _ _ _ h m (by omega)).trans (coeff_zero m).symm
  ext i : 2
  cases i
  · exact z
  rw [z, map_zero, mul_zero] at h
  exact ai (h.trans (map_zero _).symm)

theorem iso : Nonempty (RegularFunctionOnZ (p1TautologicalAtlas R) ≃+* MvPolynomial (Fin 2) R) := by
  let s (j : Fin 2) (i : Bool) : R[X] := if i = (j == 1) then 1 else X
  let φ : MvPolynomial (Fin 2) R →ₐ[R] Bool → R[X][T;T⁻¹] :=
    MvPolynomial.aeval fun j i => .single 1 (s j i)
  have mono : ∀ m r i, φ (MvPolynomial.monomial m r) i =
      .single (m 0 + m 1 : ℤ) (Polynomial.monomial (if i then m 0 else m 1) r) := fun m r i => by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
    congr 1
    · simp
    · cases i <;> simp [s, ← C_mul_X_pow_eq_monomial]
  have reg : ∀ p, φ p ∈ RegularFunctionOnZ (p1TautologicalAtlas R) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C]
      exact memP 0 (fun _ => Polynomial.C r) (by simp)
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p n hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (memP 1 (s n) (by fin_cases n <;> simp [s, -T_mul] <;> exact T_add (R := R) 1 (-1)))
  let f : MvPolynomial (Fin 2) R →+* RegularFunctionOnZ (p1TautologicalAtlas R) :=
    φ.toRingHom.codRestrict (RegularFunctionOnZ (p1TautologicalAtlas R)) reg
  refine ⟨(RingEquiv.ofBijective f ⟨fun p q h => ?_, fun F => ?_⟩).symm⟩
  · have key : ∀ p m, ((φ p false).coeff (m 0 + m 1 : ℤ)).coeff (m 1) = MvPolynomial.coeff m p := by
      intro p m
      induction p using MvPolynomial.induction_on' with
      | monomial n r =>
        have e : n = m ↔ n 0 + n 1 = m 0 + m 1 ∧ n 1 = m 1 := by
          simp [Finsupp.ext_iff, Fin.forall_fin_two]
          omega
        rw [mono, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial]
        simp [e, ite_and, apply_ite (Polynomial.coeff · (m 1)), Polynomial.coeff_monomial]
        norm_cast
      | add p q hp hq => simp [hp, hq]
    ext m
    rw [← key p, ← key q]
    have h' : φ p false = φ q false := congrArg (fun F => F.1 false) h
    rw [h']
  · obtain ⟨F, hF⟩ := F
    let G : Bool → R[X][T;T⁻¹] := F
    have : G false ∈ ((Pi.evalRingHom _ false).comp φ.toRingHom).range := by
      rw [← AddMonoidAlgebra.sum_coeff_single (G false)]
      refine sum_mem fun d _ => ?_
      rw [← AddMonoidAlgebra.singleAddHom_apply, ← Polynomial.sum_monomial_eq ((G false).coeff d),
        Polynomial.sum_def, map_sum]
      refine sum_mem fun n hn => ⟨MvPolynomial.monomial
        (Finsupp.single 0 (d - n).toNat + Finsupp.single 1 n) (((G false).coeff d).coeff n), ?_⟩
      have : (n : ℤ) ≤ d := le_of_not_gt fun h => Polynomial.mem_support_iff.mp hn
        (key _ _ _ ((hF false true d).symm.trans
          (zT _ (-1) d (aeval (T (R := R) 1) ((G false).coeff d)) rfl)) n (by omega))
      refine (mono _ _ false).trans ?_
      simp [show ((d.toNat - n : ℕ) : ℤ) + n = d by omega]
    obtain ⟨p, hp⟩ := this
    exact ⟨p, Subtype.ext (chart_inj (φ p) G (reg p) hF hp)⟩

end OMA.Aux_mo_293131

theorem OMA.solution : type_of% @OMA.S_mo_293131.main := by
  open OMA.Aux_mo_293131 in
  refine ⟨fun a => ?_, fun R _ => ⟨pos, iso⟩⟩
  classical
  obtain ⟨E, hE⟩ : ∃ E : OMA.S_mo_293131.SectionRing a ≃+* OMA.S_mo_293131.RegularFunctionOnZ a,
      ∀ s d i, ((E s).1 i).coeff d = (s (-d)).1 i :=
    ⟨RingEquiv.ofBijective _ (assemble_bijective a), assemble_coeff a⟩
  have key : ∀ f d i, ((E.symm f) (-d)).1 i = (f.1 i).coeff d := fun f d i => by
    rw [← hE, E.apply_symm_apply]
  refine ⟨E.symm, key, fun d f => ⟨fun h => ⟨E.symm f (-d), ?_⟩, fun ⟨s, hs⟩ i m hm => ?_⟩⟩
  · ext k i
    by_cases hk : k = -d
    · subst hk
      simp
    · have := key f (-k) i
      rw [neg_neg] at this
      rw [DirectSum.of_eq_of_ne _ _ _ hk, this, h i (-k) (by omega)]
      rfl
  · rw [← key, hs, DirectSum.of_eq_of_ne _ _ _ (by omega : -m ≠ -d)]
    rfl

