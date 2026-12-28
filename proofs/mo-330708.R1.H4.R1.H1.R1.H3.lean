import OMAReductions.R_mo_330708_R1_H4_R1_H1_R1

/-!
# A common affine chart via stationary contacts

Credit: @PythonProgrammer77
Source: https://github.com/lefttosolve2/open-math-agents/pull/382727
Source: https://github.com/lefttosolve2/open-math-agents/pull/382853
Source: https://github.com/lefttosolve2/open-math-agents/pull/383136

This reuses the generic variations, finiteness, conormal and DVR lemmas
from those proofs. Thanks to @SirMacke for the original reduction,
@Cameron-Lyons for the conormal idea and @Loungeless for the test forms.

Choose all coordinate ratios ahead of time, then choose primitive
representatives in the valuation ring. The generic first coordinates
are nonzero. If one vanishes upon reduction, every perturbation by a
multiple of the plane squared fixes that coordinate infinitesimally.
For marks this follows from the rank of the two restricted Hessian
rows, proved by varying the gradient while fixing the three values.
The stationary element gives descent of the perturbation. The conormal
then identifies the limiting plane with the distinguished one. Its
first coordinate is a unit and there is no fourth contact, including
at infinity, by the test with the square of a separating quadratic.
-/

noncomputable section
namespace Tri
open MvPolynomial TrivSqZeroExt
variable {k L : Type} [Field k] [Field L] [Algebra k L]

lemma smooth_field [CharZero L] : Algebra.FormallySmooth k L := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k L
  have := hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

lemma smooth_lift (B : Subalgebra k L) [Algebra.FormallySmooth B L]
    (f : B →ₐ[k] TrivSqZeroExt L L) (hf : ∀ b, (f b).fst = b.val) :
    ∃ D : Derivation k L L, ∀ b : B, D b.val = (f b).snd := by
  let : Algebra B (TrivSqZeroExt L L) := f.toAlgebra
  let g : TrivSqZeroExt L L →ₐ[B] L :=
    { (fstHom k L L).toRingHom with commutes' := hf }
  have h₁ : Function.Surjective g := fst_surjective
  have h₂ : IsNilpotent (RingHom.ker g.toRingHom) := ⟨2,kerIdeal_sq L L⟩
  let u := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id B L) g h₁ h₂
  have hu (x : L) : (u x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id B L) g h₁ h₂ x
  have he (b : B) : u b.val = f b := u.commutes b
  have hc (a : k) : u (algebraMap k L a) = algebraMap k (TrivSqZeroExt L L) a :=
    (he (algebraMap k B a)).trans (f.commutes a)
  let D : Derivation k L L :=
    { toFun := fun x => (u x).snd
      map_add' := by intro x y;rw [map_add];rfl
      map_smul' := by
        intro a x
        change (u (a • x)).snd = a • (u x).snd
        rw [Algebra.smul_def,map_mul,hc,← Algebra.smul_def]
        rfl
      map_one_eq_zero' := by change (u 1).snd = 0;rw [map_one];rfl
      leibniz' := by
        intro x y
        change (u (x*y)).snd = x • (u y).snd + y • (u x).snd
        rw [map_mul,snd_mul,hu,hu,op_smul_eq_smul] }
  exact ⟨D,fun b => congrArg TrivSqZeroExt.snd (he b)⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem prescribe [CharZero L] {ι : Type} (x : ι → L) (hx : AlgebraicIndependent k x)
    (v : ι → L) : ∃ D : Derivation k L L, ∀ i, D (x i) = v i := by
  let B := Algebra.adjoin k (Set.range x)
  let F := IntermediateField.adjoin k (Set.range x)
  have : Algebra.FormallySmooth B F := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallySmooth F L := smooth_field
  have : Algebra.FormallySmooth B L := .comp B F L
  let u := hx.aevalEquiv
  let p : MvPolynomial ι k →ₐ[k] TrivSqZeroExt L L := aeval (fun i => inl (x i) + inr (v i))
  let f : B →ₐ[k] TrivSqZeroExt L L := p.comp u.symm.toAlgHom
  have hp : (fstHom k L L).comp p = aeval x := by
    ext i;rw [AlgHom.comp_apply];unfold p;rw [aeval_X,aeval_X];simp
  have hf (b : B) : (f b).fst = b.val := by
    obtain ⟨w,rfl⟩ := u.surjective b
    change (fstHom k L L) (p (u.symm (u w))) = _
    rw [u.symm_apply_apply,← AlgHom.comp_apply,hp]
    rfl
  obtain ⟨D,hD⟩ := smooth_lift B f hf
  refine ⟨D,fun i => ?_⟩
  have h : (u (X i)).val = x i := aeval_X x i
  rw [← h,hD]
  change (p (u.symm (u (X i)))).snd = _
  rw [u.symm_apply_apply]
  unfold p
  rw [aeval_X]
  simp
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

def form (c : Monom4 d → L) : MvPolynomial (Fin 4) L :=
  ∑ i, monomial (monom4Exp i) (c i)

lemma form_map {E : Type} [Field E] (c : Monom4 d → L) (j : L →+* E) :
    MvPolynomial.map j (form c) = form (fun i => j (c i)) := by
  simp [form,map_sum,map_monomial]

lemma derive_eval (D : Derivation k L L) (p : MvPolynomial (Fin 4) L) (v : Fin 4 → L) :
    D (eval v p) = eval v (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom p) +
      ∑ i : Fin 4, D (v i)*eval v (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have he : (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (C a : MvPolynomial (Fin 4) L) :
        MvPolynomial (Fin 4) L) = C (D a) := by
      ext m;rw [coeff_addMonoidAlgebraMap,coeff_C,coeff_C];split <;> simp
    rw [he];simp
  | add p q hp hq =>
    rw [map_add,map_add,hp,hq,AddMonoidAlgebra.map_add,map_add]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have he : (AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (p * X j) :
        MvPolynomial (Fin 4) L) = AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      rw [coeff_addMonoidAlgebraMap,coeff_mul_X',coeff_mul_X']
      split <;> simp [coeff_addMonoidAlgebraMap]
    rw [map_mul,eval_X,D.leibniz,smul_eq_mul,smul_eq_mul,hp,he,map_mul,eval_X]
    have h : (∑ i : Fin 4, D (v i) * eval v p * eval v (pderiv i (X j))) = D (v j)*eval v p := by
      trans ∑ i : Fin 4, if i = j then D (v i)*eval v p else 0
      · apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = j
        · subst i;simp
        · simp [pderiv_X_of_ne (Ne.symm hi),hi]
      simp
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,← mul_assoc,Finset.sum_add_distrib,
      ← Finset.sum_mul,h]
    ring

lemma form_derivative (D : Derivation k L L) (c : Monom4 d → L) (v : Fin 4 → L) :
    D (eval v (form c)) = eval v (form (fun i => D (c i))) +
      ∑ i : Fin 4, D (v i)*eval v (pderiv i (form c)) := by
  rw [derive_eval]
  congr 2
  unfold form
  rw [AddMonoidAlgebra.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext m
  rw [coeff_addMonoidAlgebraMap,coeff_monomial,coeff_monomial]
  split <;> simp
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ}

lemma index_unique {a b : Monom4 d} (h : monom4Exp a = monom4Exp b) : a = b := by
  apply Subtype.ext
  ext i
  exact DFunLike.congr_fun h i

lemma index_exists (m : Fin 4 →₀ ℕ) (h : m.degree = d) :
    ∃ a : Monom4 d, monom4Exp a = m := by
  have hm (i) : m i ≤ d := by
    rw [← h,Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let a : Fin 4 → Fin (d+1) := fun i => ⟨m i,Nat.lt_succ_of_le (hm i)⟩
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four] at h
  refine ⟨⟨a,h⟩,?_⟩
  ext i;rfl

lemma form_eq (p : MvPolynomial (Fin 4) L) (hp : p.IsHomogeneous d) :
    form (d := d) (fun i => coeff (monom4Exp i) p) = p := by
  classical
  ext m
  unfold form
  rw [coeff_sum]
  by_cases h : m.degree = d
  · obtain ⟨i,rfl⟩ := index_exists m h
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [coeff_monomial,if_neg]
      exact fun h => hb (index_unique h)
    · simp
  rw [hp.coeff_eq_zero h]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_monomial]
  split
  · rename_i he
    change coeff (monom4Exp i) p = 0
    rw [he,hp.coeff_eq_zero h]
  · rfl

lemma separating_linear (v w : Fin 4 → L) (hw : w ≠ 0)
    (hne : ∀ a : L, a • w ≠ v) :
    ∃ p : MvPolynomial (Fin 4) L, p.IsHomogeneous 1 ∧ eval w p = 0 ∧ eval v p ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hne (v i / w i))
  refine ⟨C (w i)*X j-C (w j)*X i,
    ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).sub ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)),
    by simp [mul_comm],?_⟩
  simp only [map_sub,map_mul,eval_C,eval_X,ne_eq,sub_eq_zero]
  intro h
  apply hj
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (div_eq_iff hi).mpr (by rw [mul_comm (v i),← h,mul_comm])

lemma separating_triple (hd : 2 ≤ d) (v w z : Fin 4 → L)
    (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hw' : ∀ a : L, a • w ≠ v) (hz' : ∀ a : L, a • z ≠ v) :
    ∃ p : Monom4 d → L, eval v (form p) ≠ 0 ∧ eval w (form p) = 0 ∧ eval z (form p) = 0 := by
  obtain ⟨p,hp,hpw,hpv⟩ := separating_linear v w hw hw'
  obtain ⟨q,hq,hqz,hqv⟩ := separating_linear v z hz hz'
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let g := p*q*(X i)^(d-2)
  have hh : g.IsHomogeneous d := by
    have h := (hp.mul hq).mul ((isHomogeneous_X L i).pow (d-2))
    rwa [show 1+1+1*(d-2) = d by omega] at h
  refine ⟨fun i => coeff (monom4Exp i) g,?_⟩
  rw [form_eq _ hh]
  simp [g,hpw,hqz,hpv,hqv,pow_ne_zero _ hi]
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

def Contact (c : Monom4 d → L) (u v : Fin 4 → L) (a : L) : Prop :=
  u ⬝ᵥ v = 0 ∧ eval v (form c) = 0 ∧
  ∀ i, eval v (pderiv i (form c)) = a * u i

lemma contact_variation (D : Derivation k L L) (c : Monom4 d → L)
    (u v : Fin 4 → L) (a : L) (h : Contact c u v a) :
    (a • v) ⬝ᵥ (fun i => D (u i)) = eval v (form (fun i => D (c i))) := by
  have h₁ := congrArg D h.1
  rw [dotProduct,map_sum,map_zero] at h₁
  simp only [D.leibniz,smul_eq_mul,Finset.sum_add_distrib] at h₁
  have h₂ := form_derivative D c v
  rw [h.2.1,map_zero] at h₂
  have he : (∑ i, D (v i) * eval v (pderiv i (form c))) =
      a * ∑ i, u i * D (v i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h.2.2];ring
  rw [he] at h₂
  rw [smul_dotProduct,smul_eq_mul,dotProduct]
  linear_combination a*h₁ + h₂

lemma interpolate (hd : 2 ≤ d) (x y z : Fin 4 → L) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : ∀ i j : Fin 3, i ≠ j → ∀ a : L, a • ![x,y,z] j ≠ ![x,y,z] i)
    (a b c : L) :
    ∃ q : Monom4 d → L, eval x (form q) = a ∧ eval y (form q) = b ∧ eval z (form q) = c := by
  obtain ⟨p,h₁,h₂,h₃⟩ := separating_triple hd x y z hx hy hz (h 0 1 (by decide)) (h 0 2 (by decide))
  obtain ⟨q,h₄,h₅,h₆⟩ := separating_triple hd y x z hy hx hz (h 1 0 (by decide)) (h 1 2 (by decide))
  obtain ⟨r,h₇,h₈,h₉⟩ := separating_triple hd z x y hz hx hy (h 2 0 (by decide)) (h 2 1 (by decide))
  let A := a / eval x (form p)
  let B := b / eval y (form q)
  let E := c / eval z (form r)
  let P := fun i => A*p i+B*q i+E*r i
  have he : form P = C A * form p + C B * form q + C E * form r := by
    simp only [P,form,map_add,Finset.sum_add_distrib,Finset.mul_sum,C_mul_monomial]
  refine ⟨P,?_⟩
  simp only [he,map_mul,map_add,eval_C,h₂,h₃,h₅,h₆,h₈,h₉,mul_zero,zero_add,add_zero]
  exact ⟨div_mul_cancel₀ a h₁,div_mul_cancel₀ b h₄,div_mul_cancel₀ c h₇⟩

lemma variation_surjective [CharZero L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → L) (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i)
    (ht : ∀ i, Contact c u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) :
    Function.Surjective (Matrix.mulVec (Matrix.of ![a 0 • v 0,a 1 • v 1,a 2 • v 2,Pi.single r 1])) := by
  intro b
  have h' : ![v 0,v 1,v 2] = v := by funext i;fin_cases i <;> rfl
  obtain ⟨p,hp,hq,hs⟩ := interpolate hd (v 0) (v 1) (v 2) (hv 0) (hv 1) (hv 2)
    (by rw [h'];exact h) (b 0) (b 1) (b 2)
  obtain ⟨D,hD⟩ := prescribe c hi p
  let w := fun i => D (u i)
  refine ⟨w + b 3 • u,?_⟩
  have hw (i) : (a i • v i) ⬝ᵥ (w + b 3 • u) = eval₂ (RingHom.id L) (v i) (form p) := by
    have hh : (a i • v i) ⬝ᵥ w = eval₂ (RingHom.id L) (v i) (form p) := by
      rw [← show (fun j => D (c j)) = p from funext hD]
      exact contact_variation D c u _ _ (ht i)
    rw [dotProduct_add,hh,dotProduct_smul,smul_dotProduct,dotProduct_comm (v i), (ht i).1,
      smul_zero,smul_zero,add_zero]
  funext i
  fin_cases i
  · exact (hw 0).trans hp
  · exact (hw 1).trans hq
  · exact (hw 2).trans hs
  · change Pi.single r (1 : L) ⬝ᵥ (w+b 3 • u) = b 3
    simp [single_dotProduct,w,hr]
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] {d : ℕ}

lemma contact_fixed (D : Derivation k L L) (c : Monom4 d → L) (hc : ∀ i, D (c i) = 0)
    (u v : Fin 4 → L) (a : L) (h : Contact c u v a) :
    (a • v) ⬝ᵥ (fun i => D (u i)) = 0 := by
  rw [contact_variation D c u v a h]
  simp [form,hc]

lemma normalized_rigid [CharZero L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → L) (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i)
    (ht : ∀ i, Contact c u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) (A : Type) [Field A] [Algebra A L]
    (D : Derivation A L L) (hc : ∀ i, D (c i) = 0) (i : Fin 4) : D (u i) = 0 := by
  have h₁ := variation_surjective hd c hi u v a hv h ht r hr
  have h₂ := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h₁)
  suffices (fun j => D (u j)) = 0 from congrFun this i
  apply h₂
  rw [Matrix.mulVec_zero]
  funext j
  fin_cases j
  · exact contact_fixed D c hc u _ _ (ht 0)
  · exact contact_fixed D c hc u _ _ (ht 1)
  · exact contact_fixed D c hc u _ _ (ht 2)
  · change Pi.single r (1 : L) ⬝ᵥ (fun j => D (u j)) = 0
    simp [single_dotProduct,hr]

lemma fixed_in_base [CharZero L] [IsAlgClosed k] (x : L)
    (h : ∀ D : Derivation k L L, D x = 0) : ∃ a : k, algebraMap k L a = x := by
  have ha : IsAlgebraic k x := by
    by_contra hn
    have hh : AlgebraicIndependent k (fun _ : Unit => x) :=
      algebraicIndependent_unique_type_iff.mpr hn
    obtain ⟨D,hD⟩ := prescribe _ hh (fun _ => 1)
    exact zero_ne_one ((h D).symm.trans (hD ()))
  have hx : x ∈ algebraicClosure k L := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k L)] at hx
  exact hx

lemma plane_coords [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    [CharZero M] [IsAlgClosed L] (hd : 2 ≤ d) (c : Monom4 d → L)
    (hi : AlgebraicIndependent k c) (u : Fin 4 → M) (v : Fin 3 → Fin 4 → M) (a : Fin 3 → M)
    (hv : ∀ j, v j ≠ 0)
    (h : ∀ i j, i ≠ j → ∀ b : M, b • v j ≠ v i)
    (ht : ∀ i, Contact (fun j => algebraMap L M (c j)) u (v i) (a i))
    (r : Fin 4) (hr : u r = 1) (i : Fin 4) : ∃ b : L, algebraMap L M b = u i := by
  have hi' := hi.map' (f := IsScalarTower.toAlgHom k L M) (algebraMap L M).injective
  exact fixed_in_base _ fun D => normalized_rigid hd _ hi' u v a hv h ht r hr L D
    (fun j => D.map_algebraMap (c j)) i
end Tri

end

noncomputable section
namespace Tri
open Filter MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ}


def embed : L →+* (Germ (hyperfilter ℕ : Filter ℕ) L) := (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (algebraMap L (ℕ → L))

def liftVec (v : ℕ → Fin 4 → L) : Fin 4 → (Germ (hyperfilter ℕ : Filter ℕ) L) := fun i => ↑(fun j => v j i)

omit [Field L] in
lemma liftVec_eq (v w : ℕ → Fin 4 → L) (h : liftVec v = liftVec w) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v n = w n := by
  have h' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, v n i = w n i :=
    eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun h i)
  exact h'.mono fun _ h => funext h

lemma liftVec_ne (v : ℕ → Fin 4 → L) (h : ∀ n, v n ≠ 0) : liftVec v ≠ 0 := by
  intro e
  obtain ⟨n,hn⟩ := (liftVec_eq v (fun _ => 0) e).exists
  exact h n hn

lemma liftVec_sep (v w : ℕ → Fin 4 → L) (h : ∀ n, ∀ a : L, a • w n ≠ v n)
    (a : (Germ (hyperfilter ℕ : Filter ℕ) L)) : a • liftVec w ≠ liftVec v := by
  induction a using Germ.inductionOn with
  | h f =>
    intro e
    obtain ⟨n,hn⟩ := (liftVec_eq (fun i => f i • w i) v e).exists
    exact h n (f n) hn

lemma lift_eval (v : ℕ → Fin 4 → L) (p : MvPolynomial (Fin 4) L) :
    eval₂ (RingHom.id (Germ (hyperfilter ℕ : Filter ℕ) L)) (liftVec v) (MvPolynomial.map embed p) = (↑(fun j => eval₂ (RingHom.id L) (v j) p) : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [map_C,eval₂_C];rfl
  | add p q hp hq => simp only [map_add,eval₂_add,hp,hq];rfl
  | mul_X p i hp => simp only [map_mul,map_X,eval₂_mul,eval₂_X,hp];rfl

lemma lift_contact (c : Monom4 d → L)
    (u v : ℕ → Fin 4 → L) (a : ℕ → L) (h : ∀ n, Contact c (u n) (v n) (a n)) :
    Contact (fun i => embed (c i)) (liftVec u) (liftVec v) (↑a : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
  refine ⟨?_,?_,?_⟩
  · have he : liftVec u ⬝ᵥ liftVec v = (↑(fun n => u n ⬝ᵥ v n) : (Germ (hyperfilter ℕ : Filter ℕ) L)) := by
      simp only [dotProduct,Fin.sum_univ_four]
      rfl
    rw [he];simp only [fun n => (h n).1];rfl
  · rw [← form_map c embed,← eval₂_id,lift_eval]
    simp only [eval₂_id,fun n => (h n).2.1]
    rfl
  intro i
  rw [← form_map c embed,pderiv_map,← eval₂_id,lift_eval]
  simp only [eval₂_id,fun n => (h n).2.2 i]
  rfl
end Tri

end

noncomputable section
namespace Tri
open Filter MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero L] [IsAlgClosed L] {d : ℕ}


lemma no_sequence (hd : 2 ≤ d) (c : Monom4 d → L) (hi : AlgebraicIndependent k c)
    (u : ℕ → Fin 4 → L) (hu : Function.Injective u)
    (hr : ∀ n, ∃ i, u n i = 1)
    (v : ℕ → Fin 3 → Fin 4 → L) (a : ℕ → Fin 3 → L)
    (hv : ∀ n j, v n j ≠ 0)
    (h : ∀ n i j, i ≠ j → ∀ b : L, b • v n j ≠ v n i)
    (ht : ∀ n i, Contact c (u n) (v n i) (a n i)) : False := by
  let j : L →+* (Germ (hyperfilter ℕ : Filter ℕ) L) := embed
  let : Algebra L (Germ (hyperfilter ℕ : Filter ℕ) L) := j.toAlgebra
  let : Algebra k (Germ (hyperfilter ℕ : Filter ℕ) L) := (j.comp (algebraMap k L)).toAlgebra
  have hT := IsScalarTower.of_algebraMap_eq (R := k) (S := L) (A := (Germ (hyperfilter ℕ : Filter ℕ) L)) (fun _ => rfl)
  have : CharZero (Germ (hyperfilter ℕ : Filter ℕ) L) := ⟨fun m n h => Nat.cast_injective (R := L) (j.injective (by rw [map_natCast,map_natCast];exact h))⟩
  obtain ⟨r,hr'⟩ : ∃ r, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), u n r = 1 :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall hr)
  have hr'' : liftVec u r = 1 := Germ.coe_eq.mpr hr'
  let w := fun i => liftVec (fun n => v n i)
  let b := fun i => (↑(fun n => a n i) : (Germ (hyperfilter ℕ : Filter ℕ) L))
  have hw (i) : w i ≠ 0 := liftVec_ne _ (fun n => hv n i)
  have hs (i j) (hij : i ≠ j) (x : (Germ (hyperfilter ℕ : Filter ℕ) L)) : x • w j ≠ w i :=
    liftVec_sep _ _ (fun n => h n i j hij) x
  have ht' (i) : Contact (fun l => j (c l)) (liftVec u) (w i) (b i) :=
    lift_contact c u _ _ (fun n => ht n i)
  choose z hz using plane_coords (M := (Germ (hyperfilter ℕ : Filter ℕ) L)) hd c hi (liftVec u) w b hw hs ht' r hr''
  have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), z = u n :=
    liftVec_eq (fun _ => z) u (funext hz)
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨m,hm,hm'⟩ :=
    (he.and ((eventually_cofinite_ne n).filter_mono hyperfilter_le_cofinite)).exists
  exact hm' (hu (hm.symm.trans hn))
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] {d : ℕ}

lemma normalized_plane (H : ProjPlane L) :
    ∃ u : Fin 4 → L, ∃ hu : u ≠ 0, Projectivization.mk L u hu = H ∧ ∃ i, u i = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, H.rep i ≠ 0 := Function.ne_iff.mp H.rep_nonzero
  let u := (H.rep i)⁻¹ • H.rep
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hi) H.rep_nonzero
  exact ⟨u,hu,((Projectivization.mk_eq_mk_iff' L _ _ hu H.rep_nonzero).mpr
    ⟨(H.rep i)⁻¹,rfl⟩).trans H.mk_rep,i,inv_mul_cancel₀ hi⟩

lemma contact_rep (c : Monom4 d → L) (u : Fin 4 → L) (hu : u ≠ 0)
    (p : ProjPoint L) (hp : IsTangentAt (form c) (Projectivization.mk L u hu) p) :
    ∃ v : Fin 4 → L, ∃ h : v ≠ 0, Projectivization.mk L v h = p ∧ ∃ a, Contact c u v a := by
  obtain ⟨w,v,hw,hv,he,hv',h₁,h₂,a,h₃⟩ := hp
  obtain ⟨b,rfl⟩ := (Projectivization.mk_eq_mk_iff' L _ _ hw hu).mp he
  have hb : b ≠ 0 := by intro h;apply hw;rw [h,zero_smul]
  refine ⟨v,hv,hv',a*b,?_,h₂,fun i => ?_⟩
  · change b • u ⬝ᵥ v = 0 at h₁
    rw [smul_dotProduct,smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left hb
  · rw [h₃,Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma triple_rep (c : Monom4 d → L) (u : Fin 4 → L) (hu : u ≠ 0)
    (h : IsTritangentPlane (form c) (Projectivization.mk L u hu)) :
    ∃ (v : Fin 3 → Fin 4 → L) (a : Fin 3 → L), (∀ i, v i ≠ 0) ∧
      (∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i) ∧ ∀ i, Contact c u (v i) (a i) := by
  obtain ⟨p,q,r,hpq,hpr,hqr,hp,hq,hr⟩ := h
  let x := ![p,q,r]
  have ht (i) : IsTangentAt (form c) (Projectivization.mk L u hu) (x i) := by
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  have hh : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,hpq,hpr,hqr,Ne.symm hpq,Ne.symm hpr,Ne.symm hqr]
  choose v hv he ha using fun i => contact_rep c u hu (x i) (ht i)
  choose a h₁ using ha
  refine ⟨v,a,hv,?_,h₁⟩
  intro i j hij b hb
  exact hij (hh (by rw [← he i,← he j];exact
    (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨b,hb⟩))

theorem finite_planes [Algebra k L] [CharZero L] [IsAlgClosed L]
    (hd : 2 ≤ d) (c : Monom4 d → L) (hi : AlgebraicIndependent k c) :
    Finite {H : ProjPlane L // IsTritangentPlane (form c) H} := by
  by_contra hn
  let T := {H : ProjPlane L // IsTritangentPlane (form c) H}
  have : Infinite T := ⟨hn⟩
  let s : ℕ ↪ T := Infinite.natEmbedding _
  choose u hu he hr using fun n => normalized_plane (s n).val
  have hiu : Function.Injective u := by
    intro m n h
    apply s.injective
    apply Subtype.ext
    rw [← he m,← he n]
    exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨1,by rw [one_smul,h]⟩
  have ht (n) : IsTritangentPlane (form c) (Projectivization.mk L (u n) (hu n)) := by
    rw [he n];exact (s n).property
  choose v a hv h ht' using fun n => triple_rep c (u n) (hu n) (ht n)
  exact no_sequence hd c hi u hiu hr v a hv h ht'
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev V4 (L : Type) := Fin 4 → L
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}

structure Triple (c : Monom4 d → L) where
  u : V4 L
  v : Fin 3 → V4 L
  a : Fin 3 → L
  r : Fin 4
  hr : u r = 1
  hv : ∀ i, v i ≠ 0
  sep : ∀ i j, i ≠ j → ∀ b : L, b • v j ≠ v i
  touch : ∀ i, Contact c u (v i) (a i)

namespace Triple
variable (T : Triple c)

lemma hu : T.u ≠ 0 := fun he => zero_ne_one ((congrFun he T.r).symm.trans T.hr)
def plane : ProjPlane L := Projectivization.mk L T.u T.hu

def frame : Matrix (Fin 4) (Fin 4) L :=
  Matrix.of ![T.a 0 • T.v 0,T.a 1 • T.v 1,T.a 2 • T.v 2,Pi.single T.r 1]

def Full : Prop := Function.Surjective T.frame.mulVec

lemma full [CharZero L] (hd : 2 ≤ d) (hi : AlgebraicIndependent k c) : T.Full :=
  variation_surjective hd c hi T.u T.v T.a T.hv T.sep T.touch T.r T.hr

lemma frame_inj (h : T.Full) : Function.Injective T.frame.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp h)

lemma prescribe_rows (h : T.Full) (t : Fin 3 → L) :
    ∃ x : V4 L, ∀ i, T.a i * (T.v i ⬝ᵥ x) = t i := by
  obtain ⟨x,hx⟩ := h ![t 0,t 1,t 2,0]
  refine ⟨x,fun i => ?_⟩
  rw [← smul_eq_mul,← smul_dotProduct]
  fin_cases i
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hx 2

lemma ha (h : T.Full) (i) : T.a i ≠ 0 := by
  obtain ⟨x,hx⟩ := T.prescribe_rows h (fun _ => 1)
  exact left_ne_zero_of_mul ((hx i).trans_ne one_ne_zero)

lemma dual (h : T.Full) (t : Fin 3 → L) : ∃ x : V4 L, ∀ i, T.v i ⬝ᵥ x = t i := by
  obtain ⟨x,hx⟩ := T.prescribe_rows h (fun i => T.a i * t i)
  exact ⟨x,fun i => mul_left_cancel₀ (T.ha h i) (hx i)⟩

lemma annihilator (h : T.Full) (w : V4 L) (hw : ∀ i, w ⬝ᵥ T.v i = 0) :
    w = w T.r • T.u := by
  apply T.frame_inj h
  have he (i) : (T.a i • T.v i) ⬝ᵥ w = (T.a i • T.v i) ⬝ᵥ (w T.r • T.u) := by
    rw [smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_comm,hw,
      dotProduct_comm,(T.touch i).1,smul_zero,smul_zero,smul_zero]
  funext j
  fin_cases j
  · exact he 0
  · exact he 1
  · exact he 2
  · change Pi.single T.r (1 : L) ⬝ᵥ w = Pi.single T.r (1 : L) ⬝ᵥ (w T.r • T.u)
    simp [T.hr]

lemma stationary (h : T.Full) (D : Derivation k L L)
    (he : ∀ i, eval₂ (RingHom.id L) (T.v i) (form (fun j => D (c j))) = 0) :
    ∀ j, D (T.u j) = 0 := by
  have hw := T.annihilator h (fun j => D (T.u j)) (by
    intro i
    have h' := (contact_variation D c T.u _ _ (T.touch i)).trans (he i)
    rw [smul_dotProduct,smul_eq_mul,dotProduct_comm] at h'
    exact (mul_eq_zero.mp h').resolve_left (T.ha h i))
  rw [T.hr,Derivation.map_one_eq_zero,zero_smul] at hw
  exact fun j => congrFun hw j
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev Forms (L : Type) [Field L] := MvPolynomial (Fin 4) L
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ}

abbrev ev (v : V4 L) := eval v
def grad (p : Forms L) (v : V4 L) : V4 L := fun j => eval v (pderiv j p)
def lin (u : V4 L) : Forms L := ∑ i, C (u i) * X i

lemma lin_hom (u : V4 L) : (lin u).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)

lemma lin_val (u v : V4 L) : eval v (lin u) = v ⬝ᵥ u := by
  rw [dotProduct_comm]
  simp [lin,map_sum,dotProduct]

lemma lin_grad (u v : V4 L) : grad (lin u) v = u := by
  funext i
  unfold grad lin
  rw [map_sum,Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

lemma grad_mul (p q : Forms L) (v : V4 L) :
    grad (p*q) v = eval v p • grad q v + eval v q • grad p v := by
  ext i
  simp [grad]

lemma grad_smul (p : Forms L) (x : L) (v : V4 L) :
    grad (C x*p) v = x • grad p v := by
  ext i
  simp [grad]

lemma grad_radial {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) :
    v ⬝ᵥ grad p v = d * eval v p := by
  have h := congrArg (eval v) hp.sum_X_mul_pderiv
  simpa [map_sum,nsmul_eq_mul,grad,dotProduct] using h

def hess (p : Forms L) (v : V4 L) :=
  Matrix.of (fun i j => eval v (pderiv j (pderiv i p)))

lemma hess_radial {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) :
    (hess p v).mulVec v = ((d-1 : ℕ) : L) • grad p v := by
  funext i
  exact (dotProduct_comm _ _).trans (grad_radial (hp.pderiv (i := i)) v)

lemma derive_grad (D : Derivation k L L) (c : Monom4 d → L) (v : V4 L) :
    (fun i => D (grad (form c) v i)) = grad (form (fun i => D (c i))) v +
      (hess (form c) v).mulVec (fun i => D (v i)) := by
  funext i
  have he : AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (pderiv i (form c)) =
      pderiv i (form (fun i => D (c i))) := by
    have hf (m) : D (coeff m (form c)) = coeff m (form (fun i => D (c i))) := by
      simp only [form,coeff_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff_monomial,coeff_monomial]
      split <;> simp
    ext m
    rw [coeff_addMonoidAlgebraMap,coeff_pderiv,coeff_pderiv]
    change D (_ * _) = _
    rw [Derivation.leibniz,map_add,Derivation.map_natCast,Derivation.map_one_eq_zero,hf]
    simp [mul_comm]
  unfold grad
  rw [derive_eval,he,Pi.add_apply,Matrix.mulVec,dotProduct_comm]
  rfl
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

lemma four_rows (u b w z p : V4 L)
    (h₀ : ∀ a t : L, ∃ x, u ⬝ᵥ x = a ∧ b ⬝ᵥ x = t)
    (h₁ : ∀ a t : L, ∃ x, u ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0 ∧ w ⬝ᵥ x = a ∧ z ⬝ᵥ x = t)
    (hu : u ⬝ᵥ p = 0) (hb : b ⬝ᵥ p = 0) (hw : w ⬝ᵥ p = 0) (hz : z ⬝ᵥ p = 0) :
    p = 0 := by
  let M := Matrix.of ![u,b,w,z]
  have hs : Function.Surjective M.mulVec := by
    intro y
    obtain ⟨x,hx,hx'⟩ := h₀ (y 0) (y 1)
    obtain ⟨v,h₁,h₂,h₃,h₄⟩ := h₁ (y 2 - w ⬝ᵥ x) (y 3 - z ⬝ᵥ x)
    refine ⟨x+v,?_⟩
    funext i
    fin_cases i
    · change u ⬝ᵥ (x+v) = y 0
      rw [dotProduct_add,hx,h₁,add_zero]
    · change b ⬝ᵥ (x+v) = y 1
      rw [dotProduct_add,hx',h₂,add_zero]
    · change w ⬝ᵥ (x+v) = y 2
      rw [dotProduct_add,h₃];ring
    · change z ⬝ᵥ (x+v) = y 3
      rw [dotProduct_add,h₄];ring
  apply Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  rw [Matrix.mulVec_zero]
  funext i
  fin_cases i
  · exact hu
  · exact hb
  · exact hw
  · exact hz

lemma independent_pair (u b : V4 L) (r : Fin 4) (hr : u r = 1)
    (h : b ≠ b r • u) (a t : L) : ∃ x, u ⬝ᵥ x = a ∧ b ⬝ᵥ x = t := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  rw [Pi.smul_apply,smul_eq_mul] at hj
  let y := (t-b r*a) / (b j-b r*u j)
  refine ⟨Pi.single r (a-u j*y) + Pi.single j y,?_,?_⟩
  · rw [dotProduct_add,dotProduct_single,dotProduct_single,hr];ring
  · rw [dotProduct_add,dotProduct_single,dotProduct_single]
    have he : y * (b j - b r*u j) = t - b r*a := div_mul_cancel₀ _ (sub_ne_zero.mpr hj)
    linear_combination he

lemma form_hom (c : Monom4 d → L) : (form c).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
  exact i.property

namespace Triple
variable (T : Triple c)

def hrow (i j : Fin 3) : V4 L := Matrix.vecMul (T.v j) (hess (form c) (T.v i))

lemma hrow_radial (i j : Fin 3) : T.hrow i j ⬝ᵥ T.v i = 0 := by
  unfold hrow
  rw [← Matrix.dotProduct_mulVec,hess_radial (form_hom c)]
  have he : grad (form c) (T.v i) = T.a i • T.u := funext (T.touch i).2.2
  rw [he,dotProduct_smul,dotProduct_smul,dotProduct_comm,(T.touch j).1,smul_zero,smul_zero]

lemma hrow_variation {k : Type} [Field k] [Algebra k L]
    (D : Derivation k L L) (hD : ∀ j, D (T.u j) = 0) (i j : Fin 3) :
    T.hrow i j ⬝ᵥ (fun l => D (T.v i l)) =
      -(T.v j ⬝ᵥ grad (form (fun m => D (c m))) (T.v i)) := by
  have he := derive_grad D c (T.v i)
  have hf : (fun l => D (grad (form c) (T.v i) l)) = D (T.a i) • T.u := by
    ext l
    rw [grad,(T.touch i).2.2,Derivation.leibniz,hD,smul_zero,zero_add,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
  rw [hf] at he
  unfold hrow
  rw [← Matrix.dotProduct_mulVec,eq_sub_iff_add_eq'.mpr he.symm,
    dotProduct_sub,dotProduct_smul,dotProduct_comm,(T.touch j).1,smul_zero,zero_sub]
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

lemma rescale {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) (t : L) :
    ev (t • v) p = t^d * eval v p := by
  rw [← form_eq p hp,form,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (monom4Exp i).degree = d := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
    exact i.property
  simp only [ev,eval_monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finsupp.prod_mul]
  have ht : (monom4Exp i).prod (fun _ e => t^e) = t^d := by
    rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum]
    exact congrArg (t ^ ·) hd
  rw [ht]
  ring

lemma rescale_grad {p : Forms L} (hp : p.IsHomogeneous d) (v : V4 L) (t : L) :
    grad p (t • v) = t^(d-1) • grad p v := funext fun j => rescale (hp.pderiv (i := j)) v t

namespace Triple
variable (T W : Triple c)

lemma disjoint (hT : T.Full) (hne : T.plane ≠ W.plane) (i j) (t : L) :
    t • W.v j ≠ T.v i := by
  intro ht
  have he := rescale_grad (form_hom c) (W.v j) t
  rw [ht,show grad (form c) (T.v i) = T.a i • T.u from funext (T.touch i).2.2,
    show grad (form c) (W.v j) = W.a j • W.u from funext (W.touch j).2.2] at he
  apply hne
  apply (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr
  use (T.a i)⁻¹ * (t^(d-1)*W.a j)
  rw [mul_smul,mul_smul,← he,inv_smul_smul₀ (T.ha hT i)]

lemma linear_cut (h : T.Full) (p : V4 L) (hp : p ≠ 0) (hu : T.u ⬝ᵥ p = 0) :
    ∃ (j : Fin 3) (x : V4 L), p ⬝ᵥ x ≠ 0 ∧ ∀ i, i ≠ j → T.v i ⬝ᵥ x = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, p i ≠ 0 := Function.ne_iff.mp hp
  choose w hw using fun j : Fin 3 => T.dual h (fun i => if i = j then T.v i r else 0)
  let g := (Pi.single r 1 : V4 L) - ∑ i, w i
  have hg : ∀ i, g ⬝ᵥ T.v i = 0 := by
    intro i
    rw [dotProduct_comm]
    simp [g,dotProduct_sub,dotProduct_sum,hw]
  have hg' : g ⬝ᵥ p = 0 := by
    rw [T.annihilator h g hg,smul_dotProduct,hu,smul_zero]
  have he : ∃ j, p ⬝ᵥ w j ≠ 0 := by
    by_contra! hn
    rw [dotProduct_comm] at hg'
    simp [g,dotProduct_sub,dotProduct_sum,hn,hr] at hg'
  obtain ⟨j,hj⟩ := he
  exact ⟨j,w j,hj,fun i hi => by rw [hw,if_neg hi]⟩

lemma quad_cut (h : T.Full) (p : V4 L) (hp : p ≠ 0) (hu : T.u ⬝ᵥ p = 0)
    (hs : ∀ j, ∀ t : L, t • T.v j ≠ p) :
    ∃ q : Forms L, q.IsHomogeneous 2 ∧ eval p q ≠ 0 ∧ ∀ j, ev (T.v j) q = 0 := by
  obtain ⟨j,x,hx,he⟩ := T.linear_cut h p hp hu
  obtain ⟨f,hf,hj,hp'⟩ := separating_linear p (T.v j) (T.hv j) (hs j)
  refine ⟨lin x*f,(lin_hom _).mul hf,by rw [map_mul,lin_val];exact mul_ne_zero hx hp',?_⟩
  intro i
  by_cases hi : i = j
  · subst i;simp [ev,hj]
  · simp [ev,lin_val,he i hi]
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L : Type} [Field L] {d : ℕ} {c : Monom4 d → L}

namespace Triple
variable (T : Triple c)

lemma cut (h : T.Full) (i : Fin 3) :
    ∃ f : Forms L, f.IsHomogeneous 1 ∧ ev (T.v i) f = 1 ∧
      ∀ j, j ≠ i → ev (T.v j) f = 0 := by
  obtain ⟨x,hx⟩ := T.dual h (fun j => if j = i then 1 else 0)
  exact ⟨lin x,lin_hom _,by simp [ev,lin_val,hx],fun j hj => by simp [ev,lin_val,hx,hj]⟩

lemma perturb (hd : 4 ≤ d) (h : T.Full) (i : Fin 3)
    (q : Forms L) (hq : q.IsHomogeneous 2) (hn : ev (T.v i) q ≠ 0)
    (t : Fin 3 → L) (ht : t i = 0) :
    ∃ w : Monom4 d → L, (∀ j, ev (T.v j) (form w) = 0) ∧
      (∀ p, eval p q = 0 → eval p (form w) = 0) ∧
      ∀ j, T.v j ⬝ᵥ grad (form w) (T.v i) = t j := by
  obtain ⟨x,hx⟩ := T.dual h t
  obtain ⟨f,hf,hfi,hfj⟩ := T.cut h i
  let a := (ev (T.v i) q)⁻¹
  let g := C a * q * f^(d-3) * lin x
  have hg : g.IsHomogeneous d := by
    have hh := (((isHomogeneous_C _ a).mul hq).mul (hf.pow (d-3))).mul (lin_hom x)
    rwa [show 0+2+1*(d-3)+1 = d by omega] at hh
  refine ⟨fun m => coeff (monom4Exp m) g,?_⟩
  rw [form_eq _ hg]
  have hxi : ev (T.v i) (lin x) = 0 := (lin_val _ _).trans ((hx i).trans ht)
  refine ⟨fun j => ?_,fun p hp => by simp [g,hp],fun j => ?_⟩
  · by_cases hj : j = i
    · subst j;rw [show g = _ from rfl,map_mul,hxi,mul_zero]
    · simp only [g,map_mul,map_pow,hfj j hj,zero_pow (by omega : d-3 ≠ 0),mul_zero,zero_mul]
  · have h₁ : ev (T.v i) (C a * q * f^(d-3)) = 1 := by
      rw [map_mul,map_mul,map_pow,hfi,one_pow,mul_one]
      rw [show ev (T.v i) (C a) = a from eval_C a]
      exact inv_mul_cancel₀ hn
    have h₂ : grad g (T.v i) = x := by
      unfold g
      rw [grad_mul,lin_grad]
      change ev (T.v i) _ • x + ev (T.v i) (lin x) • _ = x
      rw [h₁,hxi,one_smul,zero_smul,add_zero]
    rw [h₂,hx]

lemma fixed_dot {k : Type} [Field k] [Algebra k L] (D : Derivation k L L)
    (u v : V4 L) (hu : ∀ i, D (u i) = 0) (h : u ⬝ᵥ v = 0) :
    u ⬝ᵥ (fun i => D (v i)) = 0 := by
  have he := congrArg D h
  simpa [dotProduct,map_sum,Derivation.leibniz,hu] using he
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero L] {d : ℕ} {c : Monom4 d → L}

namespace Triple
variable (T : Triple c)

lemma fixed_cut (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (i : Fin 3)
    (q : Forms L) (hq : q.IsHomogeneous 2) (hn : ev (T.v i) q ≠ 0)
    (b : V4 L) (hb : b ⬝ᵥ T.v i = 0)
    (hfixed : ∀ D : Derivation k L L, (∀ p, eval p q = 0 →
      eval p (form (fun m => D (c m))) = 0) → ∀ j, D (b j) = 0) :
    b = b T.r • T.u := by
  by_contra hne
  have hT := T.full (by omega) hi
  let j := i+1
  let l := i+2
  have hj : i ≠ j := by unfold j;fin_cases i <;> decide
  have hl : i ≠ l := by unfold l;fin_cases i <;> decide
  have hlj : l ≠ j := by unfold l j;fin_cases i <;> decide
  apply T.hv i
  refine four_rows T.u b (T.hrow i j) (T.hrow i l) (T.v i)
    (independent_pair _ _ _ T.hr hne) ?_ (T.touch i).1 hb (T.hrow_radial i j) (T.hrow_radial i l)
  intro a t
  let f := fun r : Fin 3 => if r = j then -a else if r = l then -t else 0
  obtain ⟨w,hw₁,hw₂,hw₃⟩ := T.perturb hd hT i q hq hn f (by simp [f,hj,hl])
  obtain ⟨D,hD⟩ := prescribe c hi w
  have he : (fun m => D (c m)) = w := funext hD
  have hu := T.stationary hT D (by rw [he];exact hw₁)
  have hb' := hfixed D (by rw [he];exact hw₂)
  refine ⟨fun m => D (T.v i m),fixed_dot D _ _ hu (T.touch i).1,
    fixed_dot D _ _ hb' hb,?_,?_⟩
  · rw [T.hrow_variation D hu,he,hw₃];simp [f]
  · rw [T.hrow_variation D hu,he,hw₃];simp [f,hlj]

lemma no_cross (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (W : Triple c)
    (hne : T.plane ≠ W.plane) (i) : W.u ⬝ᵥ T.v i ≠ 0 := by
  intro hc
  have hT := T.full (by omega) hi
  have hW := W.full (by omega) hi
  obtain ⟨q,hq,hn,hs⟩ := W.quad_cut hW (T.v i) (T.hv i) hc (T.disjoint W hT hne i)
  have he := T.fixed_cut hd hi i q hq hn W.u hc
    (fun D h => W.stationary hW D (fun j => h _ (hs j)))
  exact hne ((Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr ⟨_,he.symm⟩).symm

lemma nonzero_coord (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (i r) :
    T.v i r ≠ 0 := by
  intro hr
  have hT := T.full (by omega) hi
  obtain ⟨f,hf,hfi,_⟩ := T.cut hT i
  let b : V4 L := Pi.single r 1
  have hb : b ⬝ᵥ T.v i = 0 := by simp [b,hr]
  have he := T.fixed_cut hd hi i (f*f) (hf.mul hf) (by rw [map_mul,hfi,one_mul];exact one_ne_zero)
    b hb (by intro D _ j;simp [b,Pi.single_apply];split <;> simp)
  have hne : b ≠ 0 := by intro h;simpa [b] using congrFun h r
  have h₁ : b T.r ≠ 0 := by intro h;apply hne;rw [he,h,zero_smul]
  have h₂ : T.u = (b T.r)⁻¹ • b := by
    conv_rhs => rhs;rw [he]
    rw [inv_smul_smul₀ h₁]
  obtain ⟨D,hD⟩ := prescribe c hi (fun m => coeff (monom4Exp m) (f^d))
  have hg := contact_variation D c T.u _ _ (T.touch i)
  have hu (j) : D (T.u j) = 0 := by
    rw [h₂,Pi.smul_apply,smul_eq_mul]
    simp [b,Pi.single_apply,apply_ite]
  rw [show (fun m => D (c m)) = _ from funext hD,
    form_eq _ (by simpa using hf.pow d),map_pow] at hg
  have h' : (fun j => D (T.u j)) = 0 := funext hu
  rw [h',dotProduct_zero] at hg
  change 0 = ev (T.v i) f ^ d at hg
  rw [hfi,one_pow] at hg
  exact zero_ne_one hg
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
abbrev Closure (k : Type) [Field k] (d : ℕ) := AlgebraicClosure (GenericSurfaceField k d)

def coeffs (k : Type) [Field k] (d : ℕ) : Monom4 d → Closure k d :=
  algebraMap (GenericSurfaceField k d) (Closure k d) ∘
    (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) ∘ X)

lemma coeff_basis (k : Type) [Field k] (d : ℕ) : IsTranscendenceBasis k (coeffs k d) := by
  have : Algebra.IsAlgebraic (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) := by
    exact IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic (GenericSurfaceField k d) (GenericSurfaceField k d))
  have hb : IsTranscendenceBasis k (algebraMap (MvPolynomial (Monom4 d) k)
      (GenericSurfaceField k d) ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Monom4 d) k).algebraMap_comp
  exact hb.algebraMap_comp

end Tri
end
noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R : Type} [Field k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CharZero (ResidueField R)] [Algebra k R]

lemma reduce_uniformizer (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0) {p : R} (hp : Irreducible p) :
    residue R (D p) = 0 := by
  obtain ⟨n,u,h⟩ := eq_unit_mul_pow_irreducible hz hp
  have hu : residue R (u : R) ≠ 0 := ((isUnit_iff_ne_zero).mp (u.isUnit.map (residue R)))
  have h₀ : residue R p = 0 := by
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  cases n with
  | zero => rw [h,pow_zero,mul_one] at hm;exact (hu hm).elim
  | succ n =>
    rw [h,Derivation.leibniz,Derivation.leibniz_pow,Nat.succ_sub_one,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,smul_eq_mul] at hd
    have h₁ : (u : R) * (↑(n+1 : ℕ) * D p) + p * D u = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
      rw [mul_zero,← hd,pow_succ]
      ring
    have h₂ := congrArg (residue R) h₁
    rw [map_add,map_mul,map_mul,map_natCast,map_mul,h₀,zero_mul,add_zero,map_zero] at h₂
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hu)).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

lemma reduce_ideal (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0) (x : R) (hx : residue R x = 0) :
    residue R (D x) = 0 := by
  obtain ⟨p,hp⟩ := exists_irreducible R
  have h₀ : residue R p = 0 := by
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
    exact Ideal.subset_span rfl
  rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hx
  obtain ⟨u,rfl⟩ := hx
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,h₀,
    reduce_uniformizer D z hz hm hd hp,zero_mul,mul_zero,add_zero]
end Tri

end

noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R E : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]

lemma restrict_der (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (h : ∀ x, D (f x) ∈ Set.range f) :
    ∃ d : Derivation k R R, ∀ x, f (d x) = D (f x) := by
  choose g hg using h
  let d : Derivation k R R :=
    { toFun := g
      map_add' := by
        intro a b
        apply hf
        rw [hg,map_add,map_add,map_add,hg,hg]
      map_smul' := by
        intro a b
        apply hf
        simp [hg]
      map_one_eq_zero' := by
        change g 1 = 0
        apply hf
        rw [hg,map_one,Derivation.map_one_eq_zero,map_zero]
      leibniz' := by
        intro a b
        change g (a*b) = a • g b + b • g a
        apply hf
        simp [hg,Derivation.leibniz] }
  exact ⟨d,hg⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  {ι : Type} (c : ι → R)

lemma reduce_der (D : Derivation k R R) (z : R) (hz : z ≠ 0)
    (hm : residue R z = 0) (hd : D z = 0)
    (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, residue R (D (c i)) = 0) (x : R) : residue R (D x) = 0 := by
  let f := IsScalarTower.toAlgHom k R (ResidueField R)
  have hs : Function.Surjective f := residue_surjective
  have hi : ∀ y, f y = 0 → f (D y) = 0 := reduce_ideal D z hz hm hd
  let d := Derivation.liftOfSurjective hs hi
  have h (y) : d (residue R y) = residue R (D y) :=
    Derivation.liftOfSurjective_apply hs hi y
  exact (h x).symm.trans (hκ d (fun i => (h _).trans (hc i)) _)
end Tri

end

noncomputable section
namespace Tri
open IsLocalRing IsDiscreteValuationRing
variable {k R E ι : Type} [Field k] [CommRing R] [Algebra k R] [Field E] [Algebra k E]
  [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]

lemma lower_bound (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (hm : residue R z = 0) (hd : D (f z) = 0)
    (c : ι → R) (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, D (f (c i)) ∈ Set.range f) {p : R} (hp : Irreducible p) (n : ℕ)
    (hb : ∀ x, (f p)^n * D (f x) ∈ Set.range f) : ∀ x, D (f x) ∈ Set.range f := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    obtain ⟨d,he⟩ := restrict_der f hf ((f p)^(n+1) • D) hb
    have he' (x) : f (d x) = (f p)^(n+1) * D (f x) := he x
    have hz' : d z = 0 := by
      apply hf
      rw [he',hd,mul_zero,map_zero]
    have h₀ : residue R p = 0 := by
      rw [residue_eq_zero_iff,hp.maximalIdeal_eq]
      exact Ideal.subset_span rfl
    have hc' (i) : residue R (d (c i)) = 0 := by
      obtain ⟨y,hy⟩ := hc i
      have heq : d (c i) = p^(n+1)*y := by
        apply hf
        rw [he',map_mul,map_pow,hy]
      rw [heq,map_mul,map_pow,h₀,zero_pow (Nat.succ_ne_zero _),zero_mul]
    apply ih
    intro x
    have hx := reduce_der c d z hz hm hz' hκ hc' x
    rw [residue_eq_zero_iff,hp.maximalIdeal_eq,Ideal.mem_span_singleton] at hx
    obtain ⟨y,hy⟩ := hx
    refine ⟨y,?_⟩
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hf).mpr hp.ne_zero)
    rw [← map_mul,← hy,he',pow_succ',mul_assoc]

lemma stationary_dvr (f : R →ₐ[k] E) (hf : Function.Injective f) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (hm : residue R z = 0) (hd : D (f z) = 0)
    (c : ι → R) (hκ : ∀ d : Derivation k (ResidueField R) (ResidueField R),
      (∀ i, d (residue R (c i)) = 0) → ∀ x, d x = 0)
    (hc : ∀ i, D (f (c i)) ∈ Set.range f)
    (hb : ∃ a : R, a ≠ 0 ∧ ∀ x, f a * D (f x) ∈ Set.range f) :
    ∃ d : Derivation k (ResidueField R) (ResidueField R),
      ∀ x, ∃ y, f y = D (f x) ∧ residue R y = d (residue R x) := by
  obtain ⟨a,ha,hb⟩ := hb
  obtain ⟨p,hp⟩ := exists_irreducible R
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible ha hp
  have hg := lower_bound f hf D z hz hm hd c hκ hc hp n (by
    intro x
    obtain ⟨y,hy⟩ := hb x
    refine ⟨(↑u⁻¹ : R)*y,?_⟩
    rw [map_mul,hy,map_mul,map_pow,← mul_assoc,← mul_assoc,← map_mul,
      Units.inv_mul,map_one,one_mul])
  obtain ⟨d,he⟩ := restrict_der f hf D hg
  have hz' : d z = 0 := hf ((he z).trans (hd.trans (map_zero f).symm))
  let g := IsScalarTower.toAlgHom k R (ResidueField R)
  have hs : Function.Surjective g := residue_surjective
  have hi : ∀ y, g y = 0 → g (d y) = 0 := reduce_ideal d z hz hm hz'
  exact ⟨Derivation.liftOfSurjective hs hi,fun x => ⟨d x,he x,
    (Derivation.liftOfSurjective_apply hs hi x).symm⟩⟩
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

def SingularHessian : Prop :=
  ∃ b : L, Matrix.vecMul (T.v 1 + T.v 2) (hess (form c) (T.v 0)) = b • T.u

lemma plane_speed (ht : T.Full) (D : Derivation k L L) (i : Fin 3) :
    T.v i ⬝ᵥ (fun j => D (T.u j)) = ev (T.v i) (form (fun m => D (c m))) / T.a i := by
  have h := contact_variation D c _ _ _ (T.touch i)
  rw [smul_dotProduct,smul_eq_mul,mul_comm] at h
  exact (eq_div_iff (T.ha ht i)).mpr h
end Triple
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

def Allows (k : Type) [Field k] [Algebra k L] (c : Monom4 d → L) (x : V4 L) : Prop :=
  ∀ a b : V4 L, ∃ D : Derivation k L L,
    form (fun m => D (c m)) = lin x * lin x * lin a ^ (d-3) * lin b
end Triple
end Tri
end

noncomputable section
namespace Tri
open Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]

lemma derivative_mem (D : Derivation k E E) (s : Set E) (S : IntermediateField k E)
    (hs : s ⊆ S) (V : Submodule S E) (h : ∀ y ∈ s, D y ∈ V)
    (x : E) (hx : x ∈ S) (ha : IsAlgebraic (IntermediateField.adjoin k s) x) :
    D x ∈ V := by
  let A := IntermediateField.adjoin k s
  have hle : A ≤ S := IntermediateField.adjoin_le_iff.mpr hs
  have hm {a b : E} (hu : a ∈ S) (hv : b ∈ V) : a*b ∈ V := V.smul_mem (⟨a,hu⟩ : S) hv
  have hg {y : E} (hy : y ∈ A) : D y ∈ V := by
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy => exact h y hy
    | algebraMap r => rw [D.map_algebraMap];exact zero_mem _
    | add a b _ _ ha hb => rw [map_add];exact add_mem ha hb
    | inv a ha ih =>
      rw [Derivation.leibniz_inv,smul_eq_mul]
      exact hm (neg_mem (pow_mem (S.inv_mem (hle ha)) _)) ih
    | mul a b ha hb ia ib =>
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (hm (hle ha) ib) (hm (hle hb) ia)
  have hpoly (p : A[X]) :
      D (aeval x p) - aeval x (derivative p) * D x ∈ V := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,derivative_C,map_zero,zero_mul,sub_zero]
      exact hg a.property
    | add p q hp hq =>
      rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
      exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_add,
        map_mul (aeval x) _ X,map_mul (aeval x) _ X,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      convert hm hx ih using 1
      ring
  have hv := hpoly (minpoly A x)
  rw [minpoly.aeval,map_zero,zero_sub,neg_mem_iff] at hv
  have hn := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval A x)
  have he (p : A[X]) : aeval x p ∈ S := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C];exact hle a.property
    | add p q hp hq => rw [map_add];exact add_mem hp hq
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,aeval_X]
      exact mul_mem ih hx
  have hz := hm (S.inv_mem (he (derivative (minpoly A x)))) hv
  change aeval x (derivative (minpoly A x)) ≠ 0 at hn
  rwa [inv_mul_cancel_left₀ hn] at hz
end Tri

end

noncomputable section
namespace Tri
variable {k E R ι : Type} [Field k] [Field E] [Algebra k E] [CommRing R] [IsDomain R]
  [Algebra k R]

lemma kill_algebraic [CharZero E] (x : ι → E)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) E)
    (D : Derivation k E E) (h : ∀ i, D (x i) = 0) (y) : D y = 0 := by
  apply derivative_mem D (Set.range x) (⊤ : IntermediateField k E) (by simp)
    (⊥ : Submodule (⊤ : IntermediateField k E) E) _ y (by simp) (ha.isAlgebraic y)
  rintro _ ⟨i,rfl⟩
  exact h i

lemma clear_one (f : R →ₐ[k] E) {x : E} (hx : x ∈ IntermediateField.adjoin k (Set.range f)) :
    ∃ a : R, a ≠ 0 ∧ f a * x ∈ Set.range f := by
  have hle : Algebra.adjoin k (Set.range f) ≤ f.range := Algebra.adjoin_le (fun _ h => h)
  obtain ⟨r,hr,s,hs,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h : s = 0
  · exact ⟨1,one_ne_zero,0,by simp [h]⟩
  obtain ⟨a,rfl⟩ := hle hs
  refine ⟨a,fun he => h (by rw [he,map_zero]),?_⟩
  change f a * (r / f a) ∈ Set.range f
  change f a ≠ 0 at h
  rw [mul_div_cancel₀ _ h]
  exact hle hr

lemma clear_finite (f : R →ₐ[k] E) (w : R → E)
    (h : ∀ x, w x ∈ IntermediateField.adjoin k (Set.range f)) (s : Finset R) :
    ∃ a : R, a ≠ 0 ∧ ∀ x ∈ s, f a * w x ∈ Set.range f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | insert x s _ ih =>
    obtain ⟨a,ha,y,hy⟩ := clear_one f (h x)
    obtain ⟨b,hb,hb'⟩ := ih
    refine ⟨a*b,mul_ne_zero ha hb,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨b*y,by rw [map_mul,hy,map_mul];ring⟩
    obtain ⟨t,ht⟩ := hb' z hz
    exact ⟨a*t,by rw [map_mul,ht,map_mul,mul_assoc]⟩

lemma clear_all [CharZero E] [Algebra.EssFiniteType k R] (f : R →ₐ[k] E) (c : ι → R)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (f ∘ c))) E)
    (D : Derivation k E E) (hc : ∀ i, D (f (c i)) ∈ Set.range f) :
    ∃ a : R, a ≠ 0 ∧ ∀ x, f a * D (f x) ∈ Set.range f := by
  let S := IntermediateField.adjoin k (Set.range f)
  have hs (x) : f x ∈ S := IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩
  have h (x) : D (f x) ∈ S := by
    have hle : Set.range (f ∘ c) ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact hs _
    have hg : ∀ y ∈ Set.range (f ∘ c), D y ∈ LinearMap.range (Algebra.linearMap S E) := by
      rintro _ ⟨i,rfl⟩
      obtain ⟨y,hy⟩ := hc i
      exact ⟨⟨_,hs y⟩,hy⟩
    obtain ⟨b,hb⟩ := derivative_mem D _ S hle _ hg (f x) (hs x) (ha.isAlgebraic _)
    rw [← hb]
    exact b.property
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff k R).mp inferInstance
  obtain ⟨a,ha,he⟩ := clear_finite f (fun x => D (f x)) h s
  let d := f a • D
  have hm (x) (hx : x ∈ Algebra.adjoin k (s : Set R)) : d (f x) ∈ f.range := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact he y hy
    | algebraMap r =>
      rw [AlgHom.commutes,Derivation.map_algebraMap]
      exact zero_mem _
    | add y z _ _ hy hz => rw [map_add,map_add];exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact add_mem (mul_mem ⟨y,rfl⟩ hz) (mul_mem ⟨z,rfl⟩ hy)
  refine ⟨a,ha,fun x => ?_⟩
  obtain ⟨t,ht,hu,hxt⟩ := hs x
  have h₁ := hm _ hxt
  rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h₁
  have h₂ : f t * d (f x) ∈ f.range := by
    simpa using sub_mem h₁ (mul_mem (show f x ∈ f.range from ⟨x,rfl⟩) (hm _ ht))
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨b,hb⟩ := h₂
  change f b = f (↑u : R) * d (f x) at hb
  refine ⟨(↑u⁻¹ : R)*b,?_⟩
  rw [map_mul,hb,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  rfl
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L R : Type} [Field k] [Field L] [CommRing R] [Algebra k L]
  {d : ℕ} {c : Monom4 d → L}

def testProduct (d : ℕ) (x y a b : V4 R) : MvPolynomial (Fin 4) R :=
  let l := fun v : V4 R => ∑ i, C (v i) * X i
  l x * l y * l a ^ (d-3) * l b

def testCoeff (d : ℕ) (x y a b : V4 R) (i : Monom4 d) : R :=
  coeff (monom4Exp i) (testProduct d x y a b)

lemma test_map (hd : 4 ≤ d) (f : R →+* L) (x y a b : V4 R) :
    form (f ∘ testCoeff d x y a b) =
      lin (f ∘ x) * lin (f ∘ y) * lin (f ∘ a) ^ (d-3) * lin (f ∘ b) := by
  have hp : (testProduct d x y a b).IsHomogeneous d := by
    let l := fun v : V4 R => (∑ i, C (v i) * X i : MvPolynomial (Fin 4) R)
    have hl (v) : (l v).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun i _ =>
      (isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
    have h := (((hl x).mul (hl y)).mul ((hl a).pow (d-3))).mul (hl b)
    rwa [show 1+1+1*(d-3)+1 = d by omega] at h
  have he : MvPolynomial.map f (testProduct d x y a b) =
      lin (f ∘ x) * lin (f ∘ y) * lin (f ∘ a) ^ (d-3) * lin (f ∘ b) := by
    simp [testProduct,lin,map_sum]
  rw [← he,← form_eq _ (hp.map f)]
  simp [Function.comp_def,testCoeff,coeff_map]
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

lemma descend_variation (f : R →ₐ[k] E) (hf : Function.Injective f) (c : Monom4 d → R)
    (hc : IsTranscendenceBasis k (f ∘ c))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (D : Derivation k E E)
    (z : R) (hz : z ≠ 0) (h₀ : residue R z = 0) (hd : D (f z) = 0)
    (w : Monom4 d → R) (hw : ∀ i, D (f (c i)) = f (w i)) :
    ∃ δ : Derivation k (ResidueField R) (ResidueField R),
      ∀ i, δ (residue R (c i)) = residue R (w i) := by
  have h₁ : ∀ i, D (f (c i)) ∈ Set.range f := fun i => ⟨_,(hw i).symm⟩
  have h₂ := clear_all f c hc.isAlgebraic_field D h₁
  obtain ⟨δ,hδ⟩ := stationary_dvr f hf D z hz h₀ hd c
    (fun d h => kill_algebraic _ hκ d h) h₁ h₂
  refine ⟨δ,fun i => ?_⟩
  obtain ⟨y,hy,he⟩ := hδ (c i)
  rw [← he,hf (hy.trans (hw i))]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

def SingularHessianW (z : L) : Prop :=
  ∃ b : L, Matrix.vecMul (T.v 1 + z • T.v 2) (hess (form c) (T.v 0)) = b • T.u

lemma conormalW (ht : T.Full) {z : L} (hh : T.SingularHessianW z) (D : Derivation k L L)
    (G : Forms L) (hG : form (fun m => D (c m)) = G) (hp : ev (T.v 0) G = 0) :
    (T.v 1 + z • T.v 2) ⬝ᵥ grad G (T.v 0) =
      T.a 0 * (ev (T.v 1) G / T.a 1 + z * (ev (T.v 2) G / T.a 2)) := by
  let du := fun j => D (T.u j)
  let dp := fun j => D (T.v 0 j)
  have h₀ : T.v 0 ⬝ᵥ du = 0 := by
    unfold du
    rw [T.plane_speed ht D,hG,hp,zero_div]
  have h₁ := congrArg D (T.touch 0).1
  rw [dotProduct,map_sum,map_zero] at h₁
  simp only [Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib] at h₁
  change T.u ⬝ᵥ dp + T.v 0 ⬝ᵥ du = 0 at h₁
  rw [h₀,add_zero] at h₁
  have h₂ := derive_grad D c (T.v 0)
  have h₃ : (fun j => D (grad (form c) (T.v 0) j)) =
      T.a 0 • du + D (T.a 0) • T.u := by
    ext j
    rw [grad,(T.touch 0).2.2,Derivation.leibniz,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    simp [du,mul_comm]
  rw [h₃,hG] at h₂
  obtain ⟨b,hb⟩ := hh
  have hz : (T.v 1 + z • T.v 2) ⬝ᵥ T.u = 0 := by
    rw [dotProduct_comm,dotProduct_add,dotProduct_smul,(T.touch 1).1,(T.touch 2).1,smul_zero,zero_add]
  have he := congrArg (fun v => (T.v 1 + z • T.v 2) ⬝ᵥ v) h₂
  change (T.v 1 + z • T.v 2) ⬝ᵥ (T.a 0 • du + D (T.a 0) • T.u) =
    (T.v 1 + z • T.v 2) ⬝ᵥ (grad G (T.v 0) + (hess (form c) (T.v 0)).mulVec dp) at he
  rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hz,smul_zero,
    add_zero,Matrix.dotProduct_mulVec,hb,smul_dotProduct,h₁,smul_zero,add_zero,
    add_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
  unfold du at he
  rw [T.plane_speed ht D,T.plane_speed ht D,hG] at he
  exact he.symm
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} {c : Monom4 d → L}
namespace Triple
variable (T : Triple c)

lemma test_planeW (ht : T.Full) {z : L} (hh : T.SingularHessianW z) (x : V4 L)
    (h : Allows k c x) (a b : V4 L) (hb : T.v 0 ⬝ᵥ b = 0) :
    ((T.v 0 ⬝ᵥ x)^2 * (T.v 0 ⬝ᵥ a)^(d-3)) * (T.v 1 ⬝ᵥ b + z * (T.v 2 ⬝ᵥ b)) =
      T.a 0 * (((T.v 1 ⬝ᵥ x)^2 * (T.v 1 ⬝ᵥ a)^(d-3) * (T.v 1 ⬝ᵥ b)) / T.a 1 +
        z * (((T.v 2 ⬝ᵥ x)^2 * (T.v 2 ⬝ᵥ a)^(d-3) * (T.v 2 ⬝ᵥ b)) / T.a 2)) := by
  obtain ⟨D,hD⟩ := h a b
  have he := T.conormalW ht hh D _ hD (by simp [ev,lin_val,hb])
  rw [grad_mul,lin_grad] at he
  simpa only [ev,map_mul,map_pow,lin_val,hb,zero_smul,add_zero,dotProduct_smul,
    smul_eq_mul,add_dotProduct,smul_dotProduct,sq] using he

lemma recoverW {z : L} (hn : z ≠ 0) (hd : 4 ≤ d) (ht : T.Full) (hh : T.SingularHessianW z) (x : V4 L)
    (h : Allows k c x) : x = x T.r • T.u := by
  obtain ⟨u,hu⟩ := T.dual ht ![1,0,0]
  obtain ⟨v,hv⟩ := T.dual ht ![0,1,0]
  obtain ⟨w,hw⟩ := T.dual ht ![0,0,1]
  have hx : T.v 0 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h u v (hv 0)
    simpa [hu,hv,zero_pow (by omega : d-3 ≠ 0)] using he
  have hy : T.v 1 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h v v (hv 0)
    simpa [hv,hx,T.ha ht,div_eq_zero_iff] using he.symm
  have hz : T.v 2 ⬝ᵥ x = 0 := by
    have he := T.test_planeW ht hh x h w w (hw 0)
    simpa [hw,hn,hx,T.ha ht,div_eq_zero_iff] using he.symm
  apply T.annihilator ht
  intro i
  rw [dotProduct_comm]
  fin_cases i <;> assumption
end Triple
end Tri
end

noncomputable section
namespace Tri
open OMA.S_mo_330708 MvPolynomial
variable {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L] {d : ℕ}
    {c : Monom4 d → L} (a : Monom4 d)

lemma span_missing
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => c i))
    (H : Forms L) (hh : H.IsHomogeneous d)
    (hn : ∀ D : Derivation k L L, form (fun i => D (c i)) ≠ H)
    (G : Forms L) (hg : G.IsHomogeneous d) :
    ∃ (D : Derivation k L L) (t : L), form (fun i => D (c i)) = G + C t * H := by
  obtain ⟨E,hE⟩ := prescribe _ hi (fun i => coeff (monom4Exp i.val) H)
  obtain ⟨D,hD⟩ := prescribe _ hi (fun i => coeff (monom4Exp i.val) G)
  have he : E (c a) ≠ coeff (monom4Exp a) H := by
    intro he
    apply hn E
    have h : (fun i => E (c i)) = fun i => coeff (monom4Exp i) H := by
      funext i
      by_cases hi : i = a
      · subst i;exact he
      · exact hE ⟨i,hi⟩
    rw [h,form_eq H hh]
  let t := (coeff (monom4Exp a) G - D (c a)) / (E (c a) - coeff (monom4Exp a) H)
  have h : (fun i => (D + t • E) (c i)) = fun i => coeff (monom4Exp i) (G + C t * H) := by
    funext i
    rw [coeff_add,coeff_C_mul]
    change D (c i) + t * E (c i) = _
    by_cases h : i = a
    · subst i
      have ht : t * (E (c a) - coeff (monom4Exp a) H) = coeff (monom4Exp a) G - D (c a) :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr he)
      linear_combination ht
    · exact congrArg₂ (· + ·) (hD ⟨i,h⟩) (congrArg (t * ·) (hE ⟨i,h⟩))
  refine ⟨D + t • E,t,?_⟩
  have ht : (C t * H).IsHomogeneous d := by simpa using (isHomogeneous_C _ t).mul hh
  rw [h,form_eq _ (hg.add ht)]

namespace Triple
variable (S : Triple c)
lemma cusp_span (hd : 4 ≤ d) (hs : S.Full) {z : L} (hh : S.SingularHessianW z)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => c i))
    (G : Forms L) (hg : G.IsHomogeneous d)
    (h : ∀ i, ev (S.v i) G = 0) (h₀ : grad G (S.v 0) = 0) :
    ∃ D : Derivation k L L, form (fun i => D (c i)) = G := by
  obtain ⟨x,hx⟩ := S.dual hs ![1,0,0]
  obtain ⟨y,hy⟩ := S.dual hs ![0,1,0]
  let H := lin x ^ (d-1) * lin y
  have hH : H.IsHomogeneous d := by
    have ht := ((lin_hom x).pow (d-1)).mul (lin_hom y)
    rwa [show 1*(d-1)+1=d by omega] at ht
  have hv (i) : ev (S.v i) H = 0 := by
    fin_cases i <;> simp [H,ev,lin_val,hx,hy,zero_pow (by omega : d-1 ≠ 0)]
  have hG : grad H (S.v 0) = y := by
    unfold H
    rw [grad_mul,lin_grad]
    simp [lin_val,hx,hy]
  have hn (D : Derivation k L L) (he : form (fun i => D (c i)) = H) : False := by
    have ht := S.conormalW hs hh D _ he (hv 0)
    rw [hG,add_dotProduct,smul_dotProduct,hy,hy,hv,hv] at ht
    simp at ht
  obtain ⟨D,t,hD⟩ := span_missing a hi H hH hn G hg
  have hv' (i) : ev (S.v i) (G + C t * H) = 0 := by rw [map_add,h,map_mul,hv,mul_zero,add_zero]
  have ht := S.conormalW hs hh D _ hD (hv' 0)
  have hg' : grad (G + C t * H) (S.v 0) = grad G (S.v 0) + t • grad H (S.v 0) := by
    ext j;simp [grad]
  rw [hg',h₀,zero_add,hG,dotProduct_smul,add_dotProduct,smul_dotProduct,hy,hy,hv',hv'] at ht
  have hz : t = 0 := by simpa using ht
  exact ⟨D,by rw [hD,hz,map_zero,zero_mul,add_zero]⟩
end Triple
end Tri

end

noncomputable section
namespace Tri
open MvPolynomial OMA.S_mo_330708
variable {L R : Type} [Field L] [CommRing R] {d : ℕ}
def rawForm (c : Monom4 d → R) : MvPolynomial (Fin 4) R :=
  ∑ i, monomial (monom4Exp i) (c i)

lemma raw_map (f : R →+* L) (c : Monom4 d → R) :
    MvPolynomial.map f (rawForm c) = form (f ∘ c) := by
  simp [rawForm,form,map_sum,map_monomial]

lemma map_dot (f : R →+* L) (x y : V4 R) :
    f (x ⬝ᵥ y) = (f ∘ x) ⬝ᵥ (f ∘ y) := by simp [dotProduct,map_sum]

def Meets (F : MvPolynomial (Fin 4) R) (u p : V4 R) (a : R) : Prop :=
  u ⬝ᵥ p = 0 ∧ eval p F = 0 ∧ ∀ i, eval p (pderiv i F) = a * u i

end Tri
end

noncomputable section
namespace Tri.Triple
open OMA.S_mo_330708 MvPolynomial
variable {k L : Type} [Field k] [Field L] [CharZero L] [Algebra k L]
  {d : ℕ} {c : Monom4 d → L} (T : Triple c)

lemma still_point (hd : 4 ≤ d) (hi : AlgebraicIndependent k c) (i : Fin 3)
    (r : Fin 4) (hn : T.v i r = 1)
    (D : Derivation k L L) (hD : ∀ j, D (T.u j) = 0)
    (hG : grad (form (fun m => D (c m))) (T.v i) = 0) :
    (fun j => D (T.v i j)) = 0 := by
  let j := i+1
  let l := i+2
  have hj : i ≠ j := by unfold j;fin_cases i <;> decide
  have hl : i ≠ l := by unfold l;fin_cases i <;> decide
  have hlj : l ≠ j := by unfold l j;fin_cases i <;> decide
  have hT := T.full (by omega) hi
  let b : V4 L := Pi.single r 1
  have hb (x : V4 L) : b ⬝ᵥ x = x r := by simp [b]
  have hb' : b ≠ b T.r • T.u := by
    intro he
    have g := hb (T.v i)
    rw [he,smul_dotProduct,(T.touch i).1,smul_zero,hn] at g
    exact zero_ne_one g
  have hz (E : Derivation k L L) : b ⬝ᵥ (fun j => E (T.v i j)) = 0 := by
    rw [hb,hn,Derivation.map_one_eq_zero]
  refine four_rows T.u b (T.hrow i j) (T.hrow i l) _ (independent_pair _ _ _ T.hr hb') ?_
    (fixed_dot D _ _ hD (T.touch i).1) (hz D) ?_ ?_
  · intro a t
    let f := fun r : Fin 3 => if r = j then -a else if r = l then -t else 0
    obtain ⟨g,hg,hgi,_⟩ := T.cut hT i
    obtain ⟨w,hw,_,hg'⟩ := T.perturb hd hT i (g*g) (hg.mul hg)
      (by rw [map_mul,hgi,one_mul];exact one_ne_zero) f (by simp [f,hj,hl])
    obtain ⟨E,hE⟩ := prescribe c hi w
    have he : (fun m => E (c m)) = w := funext hE
    have hu := T.stationary hT E (by rw [he];exact hw)
    refine ⟨fun j => E (T.v i j),fixed_dot E _ _ hu (T.touch i).1,hz E,?_,?_⟩
    · rw [T.hrow_variation E hu,he,hg'];simp [f]
    · rw [T.hrow_variation E hu,he,hg'];simp [f,hlj]
  · rw [T.hrow_variation D hD,hG,dotProduct_zero,neg_zero]
  · rw [T.hrow_variation D hD,hG,dotProduct_zero,neg_zero]

lemma still_all (hd : 4 ≤ d) (hi : AlgebraicIndependent k c)
    (D : Derivation k L L) (a b : V4 L)
    (hD : form (fun m => D (c m)) = lin T.u * lin T.u * lin a ^ (d-3) * lin b) :
    (∀ j, D (T.u j) = 0) ∧ ∀ i r, T.v i r = 1 → ∀ j, D (T.v i j) = 0 := by
  have h₀ (i) : eval (T.v i) (lin T.u) = 0 := by rw [lin_val,dotProduct_comm,(T.touch i).1]
  have hu := T.stationary (T.full (by omega) hi) D (by
    intro i
    change eval (T.v i) _ = 0
    rw [hD,map_mul,map_mul,map_mul,h₀,zero_mul,zero_mul,zero_mul])
  refine ⟨hu,fun i r hr j => congrFun (T.still_point hd hi i r hr D hu ?_) j⟩
  rw [hD,grad_mul,grad_mul,grad_mul,map_mul,map_mul,h₀]
  simp
end Tri.Triple

end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing MvPolynomial
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

theorem recover_from_zero (hd : 4 ≤ d) (f : R →ₐ[k] E) (hf : Function.Injective f)
    (c : Monom4 d → R) (hc : IsTranscendenceBasis k (f ∘ c))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (S : Triple (residue R ∘ c)) (hs : S.Full) {z : ResidueField R}
    (hn : z ≠ 0) (hh : S.SingularHessianW z)
    (T : Triple (f ∘ c)) (x : V4 R) (hx : f ∘ x = T.u)
    (t : R) (ht : t ≠ 0) (ht' : residue R t = 0)
    (h : ∀ D : Derivation k E E, (∀ j, D (T.u j) = 0) →
      (∀ i r, T.v i r = 1 → ∀ j, D (T.v i j) = 0) → D (f t) = 0) :
    residue R ∘ x = (residue R (x S.r)) • S.u := by
  apply S.recoverW (k := k) hn hd hs hh
  intro a b
  choose u hu using fun i => residue_surjective (R := R) (a i)
  choose v hv using fun i => residue_surjective (R := R) (b i)
  let w := testCoeff d x x u v
  obtain ⟨D,hD⟩ := prescribe _ hc.1 (f ∘ w)
  have hw : form (fun i => D ((f ∘ c) i)) =
      lin T.u * lin T.u * lin (f ∘ u) ^ (d-3) * lin (f ∘ v) := by
    rw [show (fun i => D ((f ∘ c) i)) = f ∘ w from funext hD,← hx]
    exact test_map hd f.toRingHom x x u v
  obtain ⟨h₁,h₂⟩ := T.still_all hd hc.1 D _ _ hw
  obtain ⟨δ,hδ⟩ := descend_variation f hf c hc hκ D t ht ht' (h D h₁ h₂) w hD
  refine ⟨δ,?_⟩
  rw [show (fun i => δ ((residue R ∘ c) i)) = residue R ∘ w from funext hδ]
  unfold w
  rw [test_map hd,show residue R ∘ u = a from funext hu,show residue R ∘ v = b from funext hv]

variable {c : Monom4 d → E}
lemma no_infinite_contact (hd : 4 ≤ d) (a₀ : Monom4 d)
    (hi : AlgebraicIndependent k (fun i : {j // j ≠ a₀} => c i)) (T : Triple c)
    (hT : T.Full) {z : E} (hh : T.SingularHessianW z)
    (p : V4 E) (hp : p 0 = 0) (r : Fin 4) (hr : p r = 1) (hv : ∀ i, T.v i 0 = 1)
    (a : E) (ht : Contact c T.u p a) : False := by
  have hs (i) (t : E) : t • T.v i ≠ p := by
    intro he
    have hh := congrFun he 0
    rw [Pi.smul_apply,smul_eq_mul,hv,hp,mul_one] at hh
    rw [hh,zero_smul] at he
    simpa [hr] using congrFun he r
  have hn : p ≠ 0 := by intro he;rw [he,Pi.zero_apply] at hr;exact zero_ne_one hr
  obtain ⟨g,hg,hgp,hgi⟩ := T.quad_cut hT p hn ht.1 hs
  let q := g*g*X r^(d-4)
  have hq : q.IsHomogeneous d := by
    have hh := (hg.mul hg).mul ((isHomogeneous_X E r).pow (d-4))
    rwa [show 2+2+1*(d-4) = d by omega] at hh
  have hv' (i) : ev (T.v i) q = 0 := by
    unfold q
    rw [map_mul,map_mul,hgi,zero_mul,zero_mul]
  have hg' : grad q (T.v 0) = 0 := by
    unfold q
    rw [grad_mul,grad_mul,map_mul,show ev (T.v 0) g = 0 from hgi 0]
    simp
  obtain ⟨D,he⟩ := T.cusp_span a₀ hd hT hh hi q hq hv' hg'
  have hu := T.stationary hT D (fun i => by rw [he];exact hv' i)
  have hf := contact_variation D c _ _ _ ht
  rw [show (fun i => D (T.u i)) = 0 from funext hu,dotProduct_zero,he] at hf
  simp [q,hr] at hf
  exact hgp hf

end Tri

end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing MvPolynomial
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

lemma Triple.u_ne {c : Monom4 d → E} (T : Triple c) (hd : 4 ≤ d)
    (hi : AlgebraicIndependent k c) (r : Fin 4) : T.u r ≠ 0 := by
  intro h
  let x : V4 E := Pi.single r 1
  let b := fun i => (T.a i • T.v i) ⬝ᵥ x
  have h' : ![T.v 0,T.v 1,T.v 2] = T.v := by funext i;fin_cases i <;> rfl
  obtain ⟨p,hp,hq,hs⟩ := interpolate (by omega : 2 ≤ d) _ _ _ (T.hv 0) (T.hv 1) (T.hv 2)
    (by rw [h'];exact T.sep) (b 0) (b 1) (b 2)
  obtain ⟨D,hD⟩ := prescribe c hi p
  have hT := T.full (by omega) hi
  have he := T.annihilator hT (x - fun j => D (T.u j)) (by
    intro i
    have he := contact_variation D c _ _ _ (T.touch i)
    rw [show (fun j => D (c j)) = p from funext hD] at he
    have hb : eval (T.v i) (form p) = b i := by fin_cases i <;> assumption
    apply mul_left_cancel₀ (T.ha hT i)
    rw [mul_zero,sub_dotProduct,mul_sub,sub_eq_zero,dotProduct_comm x,
      dotProduct_comm _ (T.v i),← smul_eq_mul,← smul_eq_mul,← smul_dotProduct,← smul_dotProduct]
    exact (he.trans hb).symm)
  simpa [x,h] using congrFun he r

omit [CharZero E] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
    [Algebra.EssFiniteType k R] in
lemma pull_meets (f : R →ₐ[k] E) (hf : Function.Injective f) (c : Monom4 d → R)
    (x y : V4 R) (j : Fin 4) (hx : x j = 1)
    (a : E) (ht : Contact (f ∘ c) (f ∘ x) (f ∘ y) a) :
    Meets (rawForm c) x y (eval y (pderiv j (rawForm c))) := by
  have he (l) : eval (f.toRingHom ∘ y) (pderiv l (form (f.toRingHom ∘ c))) =
      a * f.toRingHom (x l) := ht.2.2 l
  refine ⟨hf ?_,hf ?_,fun i => hf ?_⟩
  · change f.toRingHom _ = f.toRingHom _
    rw [map_dot,map_zero]
    exact ht.1
  · change f.toRingHom _ = f.toRingHom _
    rw [map_eval,raw_map,map_zero]
    exact ht.2.1
  · change f.toRingHom _ = f.toRingHom _
    rw [map_eval,← pderiv_map,raw_map,he,map_mul,map_eval,← pderiv_map,raw_map,he,hx,map_one,mul_one]

theorem chart_units (hd : 4 ≤ d) (f : R →ₐ[k] E) (hf : Function.Injective f)
    (c : Monom4 d → R) (hc : IsTranscendenceBasis k (f ∘ c))
    (a : Monom4 d) (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (c i)))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (S : Triple (residue R ∘ c)) (hs : S.Full) {z : ResidueField R}
    (hn : z ≠ 0) (hh : S.SingularHessianW z) (hsu : S.u 0 = 1) (hsv : ∀ i, S.v i 0 = 1)
    (T : Triple (f ∘ c)) (x : V4 R) (hx : f ∘ x = T.u) (i : Fin 3)
    (y : V4 R) (hy : f ∘ y = T.v i) (r : Fin 4) (hr : y r = 1) :
    IsUnit (x 0) ∧ IsUnit (y 0) := by
  let π := residue R
  have hu : x T.r = 1 := hf ((congrFun hx T.r).trans (T.hr.trans (map_one f).symm))
  have hu' : (π ∘ x) T.r = 1 := by rw [Function.comp_apply,hu,map_one]
  have ux : IsUnit (x 0) := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h
    have hne : x 0 ≠ 0 := fun he => T.u_ne hd hc.1 0
      ((congrFun hx 0).symm.trans ((congrArg f he).trans (map_zero f)))
    have he := recover_from_zero hd f hf c hc hκ S hs hn hh T x hx (x 0) hne h
      (fun _ hd _ => by rw [show f (x 0) = T.u 0 from congrFun hx 0,hd])
    have hz := congrFun he 0
    rw [Function.comp_apply,h,Pi.smul_apply,smul_eq_mul,hsu,mul_one] at hz
    rw [← hz,zero_smul] at he
    exact zero_ne_one ((congrFun he T.r).symm.trans hu')
  refine ⟨ux,?_⟩
  rw [← residue_ne_zero_iff_isUnit]
  intro h
  have hne : y 0 ≠ 0 := fun he => T.nonzero_coord hd hc.1 i 0
    ((congrFun hy 0).symm.trans ((congrArg f he).trans (map_zero f)))
  have hv : T.v i r = 1 := (congrFun hy r).symm.trans ((congrArg f hr).trans (map_one f))
  have he := recover_from_zero hd f hf c hc hκ S hs hn hh T x hx (y 0) hne h
    (fun _ _ hd => by rw [show f (y 0) = T.v i 0 from congrFun hy 0,hd i r hv])
  have ht := pull_meets f hf c x y T.r hu (T.a i) (by rw [hx,hy];exact T.touch i)
  let b := eval y (pderiv T.r (rawForm c))
  have ht' : Contact (π ∘ c) (π ∘ x) (π ∘ y) (π b) := by
    refine ⟨by rw [← map_dot,ht.1,map_zero],?_,fun j => ?_⟩
    · rw [← raw_map,← map_eval,ht.2.1,map_zero]
    · rw [← raw_map,pderiv_map,← map_eval,ht.2.2,map_mul];rfl
  let t := π (x S.r)
  change π ∘ x = t • S.u at he
  rw [he] at ht'
  have hn' : t ≠ 0 := by
    intro h
    rw [h,zero_smul] at he
    exact zero_ne_one ((congrFun he T.r).symm.trans hu')
  apply no_infinite_contact (c := π ∘ c) (k := k) hd a hi S hs hh (π ∘ y) h r
    (by rw [Function.comp_apply,hr,map_one]) hsv (π b * t)
  refine ⟨?_,ht'.2.1,fun j => ?_⟩
  · have h₀ := ht'.1
    rw [smul_dotProduct,smul_eq_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left hn'
  · rw [ht'.2.2,Pi.smul_apply,smul_eq_mul,mul_assoc]
end Tri

end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing MvPolynomial
variable {k E R : Type} [Field k] [Field E] [Algebra k E]
  [CommRing R] [Algebra k R] {d : ℕ}

lemma primitive (f : R →ₐ[k] E) (hf : Function.Injective f)
    (p : V4 E) (hp : p ≠ 0)
    (h : ∀ i j, p i / p j ∈ f.range ∨ (p i / p j)⁻¹ ∈ f.range) :
    ∃ (x : V4 R) (j : Fin 4) (a : E), a ≠ 0 ∧ f ∘ x = a • p ∧ x j = 1 := by
  classical
  have H (s : Finset (Fin 4)) : ∃ j, p j ≠ 0 ∧ ∀ i ∈ s, p i / p j ∈ f.range := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
      exact ⟨j,hj,by simp⟩
    | insert i s _ ih =>
      obtain ⟨j,hj,he⟩ := ih
      by_cases hi : p i / p j ∈ f.range
      · exact ⟨j,hj,by simpa using And.intro hi he⟩
      have hn : p i ≠ 0 := by intro hz;apply hi;rw [hz,zero_div];exact zero_mem _
      have hm := (h i j).resolve_left hi
      rw [inv_div] at hm
      refine ⟨i,hn,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · rw [div_self hn];exact one_mem _
      · have hh := mul_mem (he l hl) hm
        rwa [div_mul_div_cancel₀ hj] at hh
  obtain ⟨j,hj,he⟩ := H Finset.univ
  choose x hx using fun i => show ∃ t, f t = p i / p j from he i (Finset.mem_univ _)
  refine ⟨x,j,(p j)⁻¹,inv_ne_zero hj,?_,hf (by rw [hx,div_self hj,map_one])⟩
  funext i
  rw [Function.comp_apply,hx,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

lemma reroot (f : R →ₐ[k] E) (x : V4 R) (hx : IsUnit (x 0)) :
    ∃ (y : V4 R) (a : E), a ≠ 0 ∧ f ∘ y = a • (f ∘ x) ∧ y 0 = 1 := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨(↑u⁻¹ : R) • x,f ↑u⁻¹,(u⁻¹.isUnit.map f).ne_zero,?_,?_⟩
  · ext i;simp
  · rw [Pi.smul_apply,smul_eq_mul,← hu,Units.inv_mul]

lemma reframe {c : Monom4 d → E} (T : Triple c)
    (x : V4 E) (y : Fin 3 → V4 E) (r : Fin 4)
    (a : E) (ha : a ≠ 0) (hx : x = a • T.u) (hr : x r = 1)
    (b : Fin 3 → E) (hb : ∀ i, b i ≠ 0) (hy : ∀ i, y i = b i • T.v i) :
    ∃ W : Triple c, W.plane = T.plane ∧ W.u = x ∧ W.v = y ∧ W.r = r := by
  let W : Triple c := {
    u := x
    v := y
    a := fun i => b i^(d-1) * T.a i / a
    r := r
    hr := hr
    hv := fun i => by rw [hy];exact smul_ne_zero (hb i) (T.hv i)
    sep := by
      intro i j h t ht
      rw [hy,hy] at ht
      apply T.sep i j h ((b i)⁻¹ * (t * b j))
      rw [mul_smul,mul_smul,ht,inv_smul_smul₀ (hb i)]
    touch := by
      intro i
      rw [hx,hy]
      refine ⟨?_,?_,?_⟩
      · rw [dotProduct_smul,smul_dotProduct,(T.touch i).1,smul_zero,smul_zero]
      · exact (rescale (form_hom c) (T.v i) (b i)).trans (by rw [(T.touch i).2.1,mul_zero])
      · intro j
        have he := congrFun (rescale_grad (form_hom c) (T.v i) (b i)) j
        rw [Pi.smul_apply,smul_eq_mul,show grad (form c) (T.v i) j = _ from (T.touch i).2.2 j] at he
        rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ ha,mul_assoc]
        exact he }
  exact ⟨W,(Projectivization.mk_eq_mk_iff' E _ _ W.hu T.hu).mpr ⟨a,hx.symm⟩,rfl,rfl,rfl⟩
end Tri

end

noncomputable section
namespace Tri
open OMA.S_mo_330708 IsLocalRing MvPolynomial
variable {k E R : Type} [Field k] [Field E] [CharZero E] [Algebra k E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero (ResidueField R)]
  [Algebra k R] [Algebra.EssFiniteType k R] {d : ℕ}

lemma one_chart (hd : 4 ≤ d) (f : R →ₐ[k] E) (hf : Function.Injective f)
    (c : Monom4 d → R) (hc : IsTranscendenceBasis k (f ∘ c))
    (a : Monom4 d) (hi : AlgebraicIndependent k (fun i : {j // j ≠ a} => residue R (c i)))
    (hκ : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range (residue R ∘ c)))
      (ResidueField R)) (S : Triple (residue R ∘ c)) (hs : S.Full) {z : ResidueField R}
    (hn : z ≠ 0) (hh : S.SingularHessianW z) (hsu : S.u 0 = 1) (hsv : ∀ i, S.v i 0 = 1)
    (T : Triple (f ∘ c)) (hu : ∀ i j, T.u i / T.u j ∈ f.range ∨ (T.u i / T.u j)⁻¹ ∈ f.range)
    (hv : ∀ l i j, T.v l i / T.v l j ∈ f.range ∨ (T.v l i / T.v l j)⁻¹ ∈ f.range) :
    ∃ (U : V4 R) (V : Fin 3 → V4 R) (m : Fin 3 → R),
      U 0 = 1 ∧ (∀ i, V i 0 = 1) ∧
      (∃ h, Projectivization.mk _ (f ∘ U) h = T.plane) ∧ Function.Injective V ∧
      ∀ i, Meets (rawForm c) U (V i) (m i) := by
  obtain ⟨x,r,b,hb,hx,hr⟩ := primitive f hf T.u T.hu hu
  choose y s t ht hy hsy using fun i => primitive f hf (T.v i) (T.hv i) (hv i)
  obtain ⟨W,hw,hwu,hwv,_⟩ := reframe T (f ∘ x) (fun i => f ∘ y i) r b hb hx
    (by simp [hr]) t ht hy
  have hunit (i) : IsUnit (x 0) ∧ IsUnit (y i 0) :=
    chart_units hd f hf c hc a hi hκ S hs hn hh hsu hsv W x hwu.symm i
      (y i) (congrFun hwv.symm i) (s i) (hsy i)
  obtain ⟨U,w,hw',hU,hU'⟩ := reroot f x (hunit 0).1
  choose V l hl hV hV' using fun i => reroot f (y i) (hunit i).2
  obtain ⟨Z,hz,hzu,hzv,_⟩ := reframe W (f ∘ U) (fun i => f ∘ V i) 0 w hw'
    (by rw [hwu];exact hU) (by simp [hU']) l hl (by rw [hwv];exact hV)
  refine ⟨U,V,fun i => eval (V i) (pderiv 0 (rawForm c)),hU',hV',?_,?_,fun i => ?_⟩
  · rw [← hzu]
    exact ⟨Z.hu,hz.trans hw⟩
  · intro i j hij
    by_contra hn'
    apply Z.sep i j hn' 1
    rw [one_smul,hzv]
    exact congrArg (f ∘ ·) hij.symm
  · exact pull_meets f hf c U (V i) 0 hU' (Z.a i) (by
      have ht := Z.touch i
      rw [hzu,hzv] at ht
      exact ht)

lemma bound_chart (d : ℕ) (P : TritangentPlanes k d) :
    ∃ T : Triple (coeffs k d), T.plane = P.val := by
  have he : genericSurfaceBar k d = form (coeffs k d) := form_map _ _
  have hp := P.property
  have hp : IsTritangentPlane (form (coeffs k d)) P.val := by rw [← he];exact hp
  obtain ⟨u,hu,hu',r,hr⟩ := normalized_plane P.val
  rw [← hu'] at hp
  obtain ⟨v,m,hv,hs,ht⟩ := triple_rep _ u hu hp
  exact ⟨Triple.mk u v m r hr hv hs ht,hu'⟩
end Tri

open Tri OMA.S_mo_330708 IsLocalRing MvPolynomial
set_option maxHeartbeats 700000 in
theorem OMA.solution : OMA.R_mo_330708_R1_H4_R1_H1_R1.H3 := by
  classical
  intro k _ _ d hd
  let T := TritangentPlanes k d
  let E := Closure k d
  have he : genericSurfaceBar k d = form (coeffs k d) := form_map _ _
  have : Finite T := by
    unfold T TritangentPlanes
    rw [he]
    exact finite_planes (by omega) _ (coeff_basis k d).1
  choose W hW using bound_chart (k := k) d
  let X : T × Fin 4 × Fin 4 → E := fun ⟨P,i,j⟩ => (W P).u i / (W P).u j
  let Y : T × Fin 3 × Fin 4 × Fin 4 → E := fun ⟨P,l,i,j⟩ => (W P).v l i / (W P).v l j
  refine ⟨Set.range X ∪ Set.range Y,(Set.finite_range X).union (Set.finite_range Y),?_⟩
  intro R _ _ _ _ _ _ f c a
  dsimp only
  intro hf hc hi hκ hS u v b hu hv hinj ht hs hh Q
  change f ∘ c = coeffs k d at hc
  have hb : IsTranscendenceBasis k (f ∘ c) := hc.symm ▸ coeff_basis k d
  change ∀ i, Meets (MvPolynomial.map (residue R) (rawForm c)) u (v i) (b i) at ht
  rw [raw_map] at ht
  let S : Triple (residue R ∘ c) := {
    u := u
    v := v
    a := b
    r := 0
    hr := hu
    hv := fun i h => zero_ne_one ((congrFun h 0).symm.trans (hv i))
    sep := by
      intro i j hij t ht'
      have ht₀ : t = 1 := by simpa [hv] using congrFun ht' 0
      rw [ht₀,one_smul] at ht'
      exact hij (hinj ht'.symm)
    touch := ht }
  change ∃ z s, z ≠ 0 ∧ Matrix.vecMul (v 1 + z • v 2)
    (hess (MvPolynomial.map (residue R) (rawForm c)) (v 0)) = s • u at hh
  rw [raw_map] at hh
  obtain ⟨z,s,hz,hs'⟩ := hh
  have H := one_chart hd f hf c hb a hi hκ S hs hz ⟨s,hs'⟩ hu hv
  rw [hc] at H
  have h := H (W Q) (fun i j => hS _ (Or.inl ⟨(Q,i,j),rfl⟩))
    (fun l i j => hS _ (Or.inr ⟨(Q,l,i,j),rfl⟩))
  rw [hW] at h
  exact h

end

