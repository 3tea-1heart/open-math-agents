import OMAReductions.R_mo_330708_R1_H4_R1_H1_R1

/-!
# A simple cusp on the incidence of marked tritangent planes

Credit: @PythonProgrammer77. The original reduction and suggestion to use a cusp
are due to @SirMacke. This proof uses the earlier proofs' derivations, implicit
function argument, form coordinates and polynomial arc calculus.
Source: https://github.com/lefttosolve2/open-math-agents/pull/382727
Source: https://github.com/lefttosolve2/open-math-agents/pull/382776
Source: https://github.com/lefttosolve2/open-math-agents/pull/383136

The marks and the plane are normalized in the same affine chart. Use their
two differences as tangent directions. At each mark impose plane incidence,
vanishing of the form and vanishing of both directional derivatives. The
thirteenth equation is the determinant of the first tangent Hessian. Allow
one coefficient of the form to vary with the twelve marked coordinates.

At an explicit example this augmented system is regular. Any infinitesimal
solution has stationary plane. The null row at the first mark makes the extra
coefficient stationary. Both nodes are then stationary and the cubic term
forces the remaining velocity to vanish.

The implicit argument first frees all other coefficients on the determinant
zero locus. It then frees the determinant itself, retaining a specialization
to the first solution. Off that locus all three tangent Hessians are
invertible. This makes the marked data algebraic over the coefficients and
allows the free determinant to be exchanged for the last coefficient.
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

end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k : Type} [Field k]
abbrev SystemRing (α β k : Type) [Field k] := MvPolynomial (α ⊕ β) k

def jac (E : β → SystemRing α β k) : Matrix β β (SystemRing α β k) :=
  Matrix.of fun i j => pderiv (Sum.inr j) (E i)

variable [Fintype β] [DecidableEq β] (E : β → SystemRing α β k) (a : α)
def implicitDer : Derivation k (SystemRing α β k) (SystemRing α β k) :=
  (jac E).det • pderiv (Sum.inl a) -
    ∑ j, ((jac E).adjugate.mulVec (fun i => pderiv (Sum.inl a) (E i))) j • pderiv (Sum.inr j)

omit [Fintype β] [DecidableEq β] in
lemma der_sum {ι : Type} (s : Finset ι)
    (D : ι → Derivation k (SystemRing α β k) (SystemRing α β k)) (p : SystemRing α β k) :
    (∑ j ∈ s, D j) p = ∑ j ∈ s, D j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi,ih]

lemma implicitDer_eq (i : β) : implicitDer E a (E i) = 0 := by
  let v := fun i => pderiv (Sum.inl a) (E i)
  have h : (jac E).mulVec ((jac E).adjugate.mulVec v) = (jac E).det • v := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  simp only [implicitDer,Derivation.sub_apply,der_sum,Derivation.smul_apply,smul_eq_mul,
    sub_eq_zero]
  refine (congrFun h i).symm.trans ?_
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

lemma implicitDer_param (q : MvPolynomial α k) :
    implicitDer E a (rename Sum.inl q) = (jac E).det * rename Sum.inl (pderiv a q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C b => simp [implicitDer]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    have hx : implicitDer E a (X (Sum.inl i)) =
        (jac E).det * rename Sum.inl (pderiv a (X i)) := by
      by_cases h : i = a
      · subst i;simp [implicitDer,der_sum]
      · simp [implicitDer,der_sum,h]
    rw [map_mul,rename_X,Derivation.leibniz,Derivation.leibniz,hx,hp]
    simp only [smul_eq_mul,map_add,map_mul,rename_X]
    ring

lemma implicitDer_mem {p : SystemRing α β k} (h : p ∈ Ideal.span (Set.range E)) :
    implicitDer E a p ∈ Ideal.span (Set.range E) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [implicitDer_eq]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add];exact add_mem hx hy
  | smul b x hx ih =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
lemma totalDegree_pderiv_lt {k : Type} [Field k] {α : Type}
    {p : MvPolynomial α k} {i : α} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  obtain ⟨a, ha, ha'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun d : α →₀ ℕ => d.sum fun _ e => e)
  have hc : coeff (a + Finsupp.single i 1) p ≠ 0 := by
    have hs := mem_support_iff.mp ha
    rw [coeff_pderiv] at hs
    exact left_ne_zero_of_mul hs
  have ht := le_totalDegree (mem_support_iff.mpr hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at ht
  change ((pderiv i p).support.sup _) < _
  rw [ha']
  omega

lemma eq_constant_of_pderiv_zero {k : Type} [Field k] [CharZero k] {α : Type}
    (p : MvPolynomial α k) (h : ∀ i, pderiv i p = 0) :
    p = C (coeff 0 p) := by
  classical
  ext a
  by_cases ha : a = 0
  · subst a
    simp
  · rw [coeff_C, if_neg (Ne.symm ha)]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hn
      exact ha (Finsupp.ext hn)
    let b := a - Finsupp.single i 1
    have hba : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have he := congrArg (coeff b) (h i)
    rw [coeff_pderiv, coeff_zero, hba] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero (b i))

variable {α β k L : Type} [Field k] [CharZero k] [Field L]
  [Fintype β] [DecidableEq β] (E : β → SystemRing α β k)
  (r : SystemRing α β k →+* L)

lemma no_eliminant (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0)
    (q : MvPolynomial α k) (s : SystemRing α β k) (hs : r s ≠ 0)
    (h : s * rename Sum.inl q ∈ Ideal.span (Set.range E)) : q = 0 := by
  induction q using WellFounded.induction (measure (fun q : MvPolynomial α k => q.totalDegree)).wf
      generalizing s with
  | h q ih =>
    have hq : ∀ i, pderiv i q = 0 := by
      intro i
      by_contra hn
      apply hn
      refine ih (pderiv i q) (totalDegree_pderiv_lt hn) (s^2 * (jac E).det)
        (by simp [hs,hd]) ?_
      have he := implicitDer_mem E i h
      rw [Derivation.leibniz,implicitDer_param,smul_eq_mul,smul_eq_mul] at he
      convert sub_mem (Ideal.mul_mem_left _ s he)
        (Ideal.mul_mem_left _ (implicitDer E i s) h) using 1
      ring
    have hz : r (s * rename Sum.inl q) = 0 := by
      have hle : Ideal.span (Set.range E) ≤ RingHom.ker r :=
        Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hr i)
      exact hle h
    rw [eq_constant_of_pderiv_zero q hq] at hz ⊢
    rw [map_mul,rename_C] at hz
    have he : (r.comp C) (coeff 0 q) = 0 := (mul_eq_zero.mp hz).resolve_left hs
    rw [(map_eq_zero_iff _ (r.comp C).injective).mp he,map_zero]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L : Type} [Field k] [CharZero k] [Field L]
  [Fintype β] [DecidableEq β] (E : β → SystemRing α β k)
  (r : SystemRing α β k →+* L)

lemma dominant (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0) :
    ∃ (F : Type) (_ : Field F) (g : SystemRing α β k →+* F),
      (∀ i, g (E i) = 0) ∧ (∀ h, r h ≠ 0 → g h ≠ 0) ∧
      Function.Injective (fun q : MvPolynomial α k => g (rename Sum.inl q)) := by
  let S : Submonoid (SystemRing α β k) :=
    { carrier := {x | ∃ (s : SystemRing α β k) (q : MvPolynomial α k),
                      r s ≠ 0 ∧ q ≠ 0 ∧ x = s * rename Sum.inl q}
      one_mem' := ⟨1,1,by simp,one_ne_zero,by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s,p,hs,hp,rfl⟩ ⟨t,q,ht,hq,rfl⟩
        exact ⟨s*t,p*q,by rw [map_mul];exact mul_ne_zero hs ht,mul_ne_zero hp hq,
          by rw [map_mul];ring⟩ }
  have hdis : Disjoint (Ideal.span (Set.range E) : Set (SystemRing α β k)) ↑S := by
    rw [Set.disjoint_left]
    rintro _ hj ⟨s,q,hs,hq,rfl⟩
    exact hq (no_eliminant E r hr hd q s hs hj)
  obtain ⟨P,hP,hle,hD⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  let F := FractionRing (SystemRing α β k ⧸ P)
  let g := (algebraMap _ F).comp (Ideal.Quotient.mk P)
  have hzero (x) : g x = 0 ↔ x ∈ P := by
    rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  have hn (x) (hx : x ∈ S) : g x ≠ 0 :=
    fun h => Set.disjoint_left.mp hD ((hzero x).mp h) hx
  refine ⟨F,inferInstance,g,fun i => (hzero _).mpr (hle (Ideal.subset_span ⟨i,rfl⟩)),
    fun x hx => hn x ⟨x,1,hx,one_ne_zero,by simp⟩,?_⟩
  intro p q he
  by_contra h
  apply hn (rename Sum.inl (p-q)) ⟨1,p-q,by simp,sub_ne_zero.mpr h,by simp⟩
  rw [map_sub,map_sub,sub_eq_zero]
  exact he
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L : Type} [Field k] [Field L] [Fintype β] [DecidableEq β]

def free (i : α) : SystemRing α β k := X (Sum.inl i)
def dep (j : β) : SystemRing α β k := X (Sum.inr j)

lemma implicit_point [CharZero k] (E : β → SystemRing α β k)
    (r : SystemRing α β k →+* L) (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (g : SystemRing α β k →ₐ[k] F),
      (∀ i, g (E i) = 0) ∧ (∀ h, r h ≠ 0 → g h ≠ 0) ∧
      AlgebraicIndependent k (g ∘ free) := by
  obtain ⟨F,_,f,hf,hn,hi⟩ := dominant E r hr hd
  let _ := (f.comp C).toAlgebra
  let g : SystemRing α β k →ₐ[k] F := { f with commutes' := fun _ => rfl }
  refine ⟨F,inferInstance,inferInstance,g,hf,hn,?_⟩
  have he : aeval (g ∘ free) = g.comp (rename Sum.inl) := by ext;simp [free]
  rw [algebraicIndependent_iff_injective_aeval,he]
  exact hi

variable [DecidableEq α]
def cl (a : α) (j : β) (i : α) : SystemRing α β k :=
  if i = a then dep j else free i

def erase (a : α) : SystemRing α β k →ₐ[k] SystemRing α β k :=
  aeval (fun i => if i = Sum.inl a then 0 else X i)

lemma two_points [CharZero k] (a : α) (j : β) (E : β → SystemRing α β k)
    (r : SystemRing α β k →+* L) (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0)
    (h0 : r (free a) = 0) (he : ∀ i, erase a (E i) = E i) :
    ∃ (F G : Type) (_ : Field F) (_ : Field G) (_ : Algebra k F) (_ : Algebra k G)
      (g : SystemRing α β k →ₐ[k] F) (s : SystemRing α β k →ₐ[k] G),
      (∀ i, g (E i) = if i = j then g (free a) else 0) ∧
      (∀ i, s (E i) = 0) ∧ s (free a) = 0 ∧
      (∀ h, r h ≠ 0 → s h ≠ 0) ∧ (∀ h, s h ≠ 0 → g h ≠ 0) ∧
      AlgebraicIndependent k (g ∘ free) ∧
      AlgebraicIndependent k (fun i : {l // l ≠ a} => s (cl a j i)) := by
  obtain ⟨G,_,_,b,hb,hn,hi⟩ := implicit_point E r hr hd
  let s := b.comp (erase a)
  have hz : s (free a) = 0 := by simp [s,erase,free]
  have hs (i) : s (E i) = 0 := by rw [AlgHom.comp_apply,he,hb]
  have hr' : r.comp (erase a).toRingHom = r := by
    apply ringHom_ext
    · intro i;simp [erase]
    · intro i
      by_cases h : i = Sum.inl a
      · subst i;simp [erase,show r (X (Sum.inl a)) = 0 from h0]
      · simp [erase,h]
  have hn' (x) (hx : r x ≠ 0) : s x ≠ 0 :=
    hn _ (by change (r.comp (erase a).toRingHom) x ≠ 0;rw [hr'];exact hx)
  let E' (i) := E i - if i = j then free a else 0
  have hh (i) : s (E' i) = 0 := by by_cases h : i = j <;> simp [E',h,hz,hs]
  have hj : jac E' = jac E := by
    ext i l
    by_cases h : i = j <;> simp [jac,E',h,free]
  obtain ⟨F,_,_,g,hg,hg',ig⟩ := implicit_point E' s.toRingHom hh (by rw [hj];exact hn' _ hd)
  refine ⟨F,G,inferInstance,inferInstance,inferInstance,inferInstance,g,s,?_,hs,hz,hn',hg',ig,?_⟩
  · intro i
    simpa only [E',map_sub,apply_ite g,map_zero,sub_eq_zero] using hg i
  · have h : (fun i : {l // l ≠ a} => s (cl a j i)) = (b ∘ free) ∘ Subtype.val := by
      funext i
      simp [cl,i.property,s,erase,free]
    rw [h]
    exact hi.comp _ Subtype.val_injective
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L F : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F]

lemma replace_free [DecidableEq α] (a : α) (u c : α → L)
    (hi : AlgebraicIndependent k u) (he : ∀ i, i ≠ a → c i = u i)
    (ha : IsAlgebraic (Algebra.adjoin k (Set.range c)) (u a)) :
    AlgebraicIndependent k c := by
  let v := fun i : {l // l ≠ a} => u i
  have hv : AlgebraicIndependent k v := hi.comp _ Subtype.val_injective
  have ht : Transcendental (Algebra.adjoin k (Set.range v)) (u a) := by
    apply (hv.option_iff_transcendental _).mp
    convert hi.comp _ (Equiv.optionSubtypeNe a).injective using 1
    funext i; cases i <;> rfl
  have hz : Transcendental (Algebra.adjoin k (Set.range v)) (c a) := by
    intro h
    apply ht
    apply ha.adjoin_of_forall_isAlgebraic
    rintro _ ⟨⟨i,rfl⟩,hne⟩
    by_cases h' : i = a
    · rw [h'];exact h
    · exact False.elim (hne ⟨⟨i,h'⟩,(he i h').symm⟩)
  have h := ((hv.option_iff_transcendental _).mpr hz).comp _ (Equiv.optionSubtypeNe a).symm.injective
  convert h using 1
  funext i
  by_cases hi' : i = a
  · subst i;simp
  · rw [Function.comp_apply,Equiv.optionSubtypeNe_symm_of_ne hi']
    exact he _ hi'

lemma realize [IsAlgClosed F] {A : Type} [CommRing A] [Algebra k A]
    (g : A →ₐ[k] L) (c : α → A) (x : α → F) (hi : AlgebraicIndependent k (g ∘ c))
    (hx : AlgebraicIndependent k x)
    (ha : ∀ p, IsAlgebraic (Algebra.adjoin k (Set.range (g ∘ c))) (g p)) :
    ∃ f : g.range →ₐ[k] F, Function.Injective f ∧ f ∘ g.rangeRestrict ∘ c = x := by
  let B := Algebra.adjoin k (Set.range (g ∘ c))
  have hle : B ≤ g.range := Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact ⟨_,rfl⟩)
  let _ := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower B g.range L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic B g.range := by
    constructor
    intro y
    apply (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom B g.range L) Subtype.val_injective).mp
    obtain ⟨p,hp⟩ := y.property
    change IsAlgebraic B y.val
    rw [← hp]
    exact ha _
  let w : B →ₐ[k] F := (aeval x).comp hi.aevalEquiv.symm.toAlgHom
  let _ := w.toAlgebra
  have : Module.IsTorsionFree B F := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraicIndependent_iff_injective_aeval.mp hx).comp hi.aevalEquiv.symm.injective)
  have : Module.IsTorsionFree B g.range := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subalgebra.inclusion_injective hle)
  let f : g.range →ₐ[B] F := IsAlgClosed.lift
  have : IsScalarTower k B F := IsScalarTower.of_algebraMap_eq (fun y => (w.commutes y).symm)
  have : IsScalarTower k B g.range := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨f.restrictScalars k,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    by_contra hn
    obtain ⟨b,hb,t,ht⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := B) y).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    have he := congrArg f ht
    change f y = 0 at hy
    rw [f.commutes,map_mul,hy,zero_mul] at he
    exact hb ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective B F)).mp he)
  · funext i
    have he : g.rangeRestrict (c i) = algebraMap B g.range (hi.aevalEquiv (X i)) := by
      exact Subtype.ext (aeval_X (g ∘ c) i).symm
    change f (g.rangeRestrict (c i)) = _
    rw [he,f.commutes]
    change aeval x (hi.aevalEquiv.symm (hi.aevalEquiv (X i))) = _
    rw [AlgEquiv.symm_apply_apply,aeval_X]
end Tri
end

noncomputable section
namespace Tri
open MvPolynomial
variable {α β k L F : Type} [Field k] [Field L] [Field F] [Algebra k F]

lemma rigid_algebraic [CharZero k] {A : Type} [CommRing A] [Algebra k A]
    (g : A →ₐ[k] F) (c : α → A)
    (h : ∀ D : Derivation k F F, (∀ i, D (g (c i)) = 0) → ∀ p, D (g p) = 0) (p : A) :
    IsAlgebraic (Algebra.adjoin k (Set.range (g ∘ c))) (g p) := by
  let B := IntermediateField.adjoin k (Set.range (g ∘ c))
  have : CharZero F := Algebra.charZero_of_charZero k F
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  by_contra hn
  have hi : AlgebraicIndependent B (fun _ : Unit => g p) :=
    algebraicIndependent_unique_type_iff.mpr hn
  obtain ⟨D,hD⟩ := prescribe _ hi (fun _ => 1)
  have hz := h (D.restrictScalars k) (fun i => D.map_algebraMap
    (⟨g (c i),IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ : B)) p
  exact zero_ne_one (hz.symm.trans (hD ()))

variable [DecidableEq α] [Fintype α] [Fintype β] [DecidableEq β]
lemma solve_family [CharZero k] [IsAlgClosed F] (x : α → F) (hx : AlgebraicIndependent k x)
    (a : α) (j : β) (E : β → SystemRing α β k)
    (r : SystemRing α β k →+* L) (hr : ∀ i, r (E i) = 0) (hd : r (jac E).det ≠ 0)
    (h0 : r (free a) = 0) (he : ∀ i, erase a (E i) = E i)
    (hreg : ∀ (M : Type) [Field M] [Algebra k M] (g : SystemRing α β k →ₐ[k] M),
      (∀ i, g (E i) = if i = j then g (free a) else 0) → g (free a) ≠ 0 →
      (∀ t, r t ≠ 0 → g t ≠ 0) →
      ∀ D : Derivation k M M, (∀ i, D (g (cl a j i)) = 0) → ∀ p, D (g p) = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.FiniteType k A)
      (f : A →ₐ[k] F) (p : Ideal A) (q : SystemRing α β k →ₐ[k] A),
      Function.Injective f ∧ f ∘ q ∘ cl a j = x ∧ p.IsPrime ∧ p ≠ ⊥ ∧
      AlgebraicIndependent k (fun i : {l // l ≠ a} => Ideal.Quotient.mk p (q (cl a j i))) ∧
      (∀ i, i ≠ j → q (E i) = 0) ∧
      ∀ (M : Type) [Field M] (z : A →+* M), RingHom.ker z = p →
      (∀ i, z (q (E i)) = 0) ∧ (∀ t, r t ≠ 0 → z (q t) ≠ 0) := by
  obtain ⟨M,N,_,_,_,_,g,s,hg,hs,hs0,hr',hn,ig,is'⟩ := two_points a j E r hr hd h0 he
  have ha := rigid_algebraic g (cl a j)
    (hreg M g hg (ig.ne_zero a) (fun t h => hn t (hr' t h)))
  have hi := replace_free a _ (g ∘ cl a j) ig (fun i h => by simp [cl,h]) (ha (free a))
  obtain ⟨f,hf,hx'⟩ := realize g _ x hi hx ha
  let q := g.rangeRestrict
  have hle : RingHom.ker q.toRingHom ≤ RingHom.ker s.toRingHom := by
    intro t ht
    exact not_not.mp (fun h => hn t h (congrArg Subtype.val (show q t = 0 from ht)))
  let u := AlgHom.liftOfSurjective q g.rangeRestrict_surjective s hle
  have hu (t) : u (q t) = s t := AlgHom.liftOfSurjective_apply _ _ _ _ _
  let p := RingHom.ker u.toRingHom
  refine ⟨g.range,inferInstance,inferInstance,Algebra.FiniteType.of_surjective q g.rangeRestrict_surjective,
    f,p,q,hf,hx',RingHom.ker_isPrime _,?_,?_,?_,?_⟩
  · intro e
    have hh : q (free a) ∈ p := (hu _).trans hs0
    rw [e] at hh
    exact ig.ne_zero a (congrArg Subtype.val (show q (free a) = 0 from hh))
  · let v := Ideal.Quotient.liftₐ p u (fun _ h => h)
    apply AlgebraicIndependent.of_comp v
    convert is' using 1
    funext i
    exact hu _
  · intro i h
    exact Subtype.ext ((hg i).trans (if_neg h))
  · intro T _ z hz
    have eq (t) : z (q t) = 0 ↔ s t = 0 := by
      rw [← RingHom.mem_ker,hz,← hu];rfl
    exact ⟨fun i => (eq _).mpr (hs i),fun t h => mt (eq _).mp (hr' t h)⟩
end Tri
end

noncomputable section
namespace Mark
open MvPolynomial OMA.S_mo_330708
abbrev V (R : Type) := Fin 4 → R
abbrev P (R : Type) [CommRing R] := MvPolynomial (Fin 4) R
variable {R S : Type} [CommRing R] [CommRing S]

def dir (x : V R) (F : P R) : P R := ∑ i, C (x i) * pderiv i F

lemma evdir (p x : V R) (F : P R) :
    eval p (dir x F) = x ⬝ᵥ (fun i => eval p (pderiv i F)) := by
  simp [dir,dotProduct,map_sum]

lemma mixed (i j : Fin 4) (F : P R) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q h g => simp only [map_add,h,g]
  | mul_X p k h =>
    have he (l : Fin 4) : pderiv l (X k : P R) = if k = l then 1 else 0 := by
      split
      · subst l;simp
      · rename_i he;exact pderiv_X_of_ne he
    simp only [pderiv_mul,map_add,h,he]
    split <;> split <;> simp
    ring

lemma pd_dir (i : Fin 4) (x : V R) (F : P R) :
    pderiv i (dir x F) = dir x (pderiv i F) := by
  simp only [dir,map_sum,pderiv_C_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mixed]

lemma swap (x y : V R) (F : P R) : dir x (dir y F) = dir y (dir x F) := by
  simp only [dir,map_sum,pderiv_C_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mixed,mul_left_comm]

lemma dir_add (x y : V R) (F : P R) : dir (x+y) F = dir x F + dir y F := by
  simp [dir,add_mul,Finset.sum_add_distrib]
lemma dir_sub (x y : V R) (F : P R) : dir (x-y) F = dir x F - dir y F := by
  simp [dir,sub_mul,Finset.sum_sub_distrib]
lemma dir_scale (a : R) (x : V R) (F : P R) : dir (a • x) F = C a * dir x F := by
  simp [dir,mul_assoc,Finset.mul_sum]
lemma dir_sum (x : V R) (F G : P R) : dir x (F+G) = dir x F + dir x G := by
  simp [dir,mul_add,Finset.sum_add_distrib]
lemma dir_diff (x : V R) (F G : P R) : dir x (F-G) = dir x F - dir x G := by
  simp [dir,mul_sub,Finset.sum_sub_distrib]
lemma dir_const (x : V R) (a : R) (F : P R) : dir x (C a * F) = C a * dir x F := by
  simp only [dir,pderiv_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
@[simp] lemma dir_zero (F : P R) : dir 0 F = 0 := by simp [dir]
@[simp] lemma dir_z (x : V R) : dir x 0 = 0 := by simp [dir]

lemma map_dir (f : R →+* S) (x : V R) (F : P R) :
    MvPolynomial.map f (dir x F) = dir (f ∘ x) (MvPolynomial.map f F) := by
  simp [dir,map_sum,pderiv_map]

def B (F : P R) (p x y : V R) := eval p (dir x (dir y F))
def T (F : P R) (p x : V R) := eval p (dir x (dir x (dir x F)))
def disc (F : P R) (p x y : V R) := B F p x x * B F p y y - B F p x y ^ 2

lemma sym (F : P R) (p x y : V R) : B F p x y = B F p y x := by rw [B,swap,B]
lemma mapB (f : R →+* S) (F : P R) (p x y : V R) :
    f (B F p x y) = B (MvPolynomial.map f F) (f ∘ p) (f ∘ x) (f ∘ y) := by
  rw [B,map_eval,map_dir,map_dir];rfl
lemma mapT (f : R →+* S) (F : P R) (p x : V R) :
    f (T F p x) = T (MvPolynomial.map f F) (f ∘ p) (f ∘ x) := by
  rw [T,map_eval,map_dir,map_dir,map_dir];rfl

lemma B_hess (F : P R) (p x y : V R) :
    B F p x y = x ⬝ᵥ (Matrix.of fun i j => eval p (pderiv j (pderiv i F))).mulVec y := by
  rw [B,evdir]
  apply congrArg (x ⬝ᵥ ·)
  funext i
  simp only [pd_dir,evdir]
  exact dotProduct_comm _ _
end Mark
end

noncomputable section
namespace Tri
open MvPolynomial IsLocalRing IsDiscreteValuationRing
variable {I R : Type} [Fintype I] [CommRing R]
def diffAt (x v : I → R) (p : MvPolynomial I R) : R :=
  ∑ i, eval x (pderiv i p) * v i
end Tri
namespace Tri
open Polynomial
variable {I R : Type} [CommRing R]

def substCurve (u : I → Polynomial R) := MvPolynomial.eval₂Hom C u

lemma eval_curve (u : I → Polynomial R) (p : MvPolynomial I R) (t : R) :
    eval t (substCurve u p) = MvPolynomial.eval₂Hom (RingHom.id R) (fun i => eval t (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => rw [map_add,eval_add,h,g,map_add]
  | mul_X p j h => rw [map_mul,eval_mul,h,map_mul,MvPolynomial.eval₂Hom_X'];simp [substCurve]

def arc {K : Type} [CommRing K] (a v w : I → K) (i : I) : Polynomial K :=
  C (a i) + X * C (v i) + X^2 * C (w i)
lemma arc0 (a v w : I → R) (i : I) : (arc a v w i).coeff 0 = a i := by
  simp [arc]
lemma arc1 (a v w : I → R) (i : I) : (arc a v w i).coeff 1 = v i := by
  simp only [arc,coeff_add,coeff_C,coeff_X_pow_mul',coeff_X_mul];simp
lemma arc2 (a v w : I → R) (i : I) : (arc a v w i).coeff 2 = w i := by
  simp only [arc,coeff_add,coeff_C,coeff_X_pow_mul',coeff_X_mul];simp
lemma arc_deriv (a v w : I → R) (i : I) :
    derivative (arc a v w i) = C (v i) + X * C (2*w i) := by
  simp only [arc,pow_two,map_add,derivative_mul,derivative_C,derivative_X,map_mul,map_ofNat]
  ring

lemma mul1 (p q : Polynomial R) : (p*q).coeff 1 =
    p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ]
lemma mul2 (p q : Polynomial R) : (p*q).coeff 2 =
    p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ,add_assoc]

variable [Fintype I]
lemma curve_deriv (u : I → Polynomial R) (p : MvPolynomial I R) :
    derivative (substCurve u p) =
      ∑ i, substCurve u (MvPolynomial.pderiv i p) * derivative (u i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [substCurve]
  | add p q h g => simp only [map_add,h,g,add_mul,Finset.sum_add_distrib]
  | mul_X p j h =>
    have he : ∑ i, substCurve u (MvPolynomial.pderiv i (MvPolynomial.X j)) *
        derivative (u i) = derivative (u j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi;simp [hi.symm]
      · simp
    simp only [map_mul,derivative_mul,h,MvPolynomial.pderiv_mul,map_add,add_mul,
      Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,he]
    simp only [substCurve,MvPolynomial.eval₂Hom_X']
    rw [Finset.sum_mul]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _;ring

omit [Fintype I] in
lemma arc_const (a v w : I → R) (p : MvPolynomial I R) :
    (substCurve (arc a v w) p).coeff 0 = MvPolynomial.eval a p := by
  rw [coeff_zero_eq_eval_zero,eval_curve]
  simp [arc]

lemma arc_diff (a v w : I → R) (p : MvPolynomial I R) :
    (substCurve (arc a v w) p).coeff 1 = diffAt a v p := by
  have he := congrArg (fun q : Polynomial R => q.coeff 0) (curve_deriv (arc a v w) p)
  simpa [coeff_derivative,finsetSum_coeff,coeff_mul,arc_const,arc1,diffAt] using he
end Tri
end
namespace Mark
open Tri Polynomial
variable {R : Type} [CommRing R]
lemma arc_dir (p x y : V R) (F : P R) :
    derivative (substCurve (arc p x y) F) =
    substCurve (arc p x y) (dir x F) + X * (C 2 * substCurve (arc p x y) (dir y F)) := by
  rw [curve_deriv]
  simp only [dir,map_sum,map_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [arc_deriv]
  simp only [substCurve,MvPolynomial.eval₂Hom_C,map_mul]
  ring
lemma first (p x y : V R) (F : P R) :
    (substCurve (arc p x y) F).coeff 1 = MvPolynomial.eval p (dir x F) := by
  have h := congrArg (fun f : R[X] => f.coeff 0) (arc_dir p x y F)
  simpa [coeff_derivative,arc_const] using h
lemma second (p x y : V R) (F : P R) :
    2*(substCurve (arc p x y) F).coeff 2 = B F p x x + 2 * MvPolynomial.eval p (dir y F) := by
  have h := congrArg (fun f : R[X] => f.coeff 1) (arc_dir p x y F)
  simpa [coeff_derivative,coeff_X_mul,coeff_C_mul,first,arc_const,B,mul_comm,one_add_one_eq_two] using h
lemma third (p x y : V R) (F : P R) :
    6*(substCurve (arc p x y) F).coeff 3 = T F p x + 6 * B F p x y := by
  have h := congrArg (fun f : R[X] => f.coeff 2) (arc_dir p x y F)
  simp only [coeff_derivative,coeff_add,coeff_X_mul,coeff_C_mul,first,Nat.cast_ofNat] at h
  have he := second p x y (dir x F)
  rw [swap y x] at he
  unfold T B
  unfold B at he
  linear_combination 2*h + he
end Mark

noncomputable section
namespace Mark
open MvPolynomial OMA.S_mo_330708
variable {R L : Type} [CommRing R] [Field L] {d : ℕ}

def raw (c : Monom4 d → R) : P R := ∑ i, monomial (monom4Exp i) (c i)
lemma raw_map (f : R →+* L) (c : Monom4 d → R) :
    MvPolynomial.map f (raw c) = raw (f ∘ c) := by simp [raw,map_sum,map_monomial]

structure Move (f : R →+* L) where
  val : R →+ L
  mul : ∀ x y, val (x*y) = f x * val y + f y * val x

namespace Move
variable {f : R →+* L} (D : Move f)
lemma one : D.val 1 = 0 := by
  have h := D.mul 1 1
  simpa using h.symm
lemma nat (n : ℕ) : D.val n = 0 := by
  induction n with
  | zero => simp
  | succ n h => simp [h,D.one]

def pol (F : P R) : P L := AddMonoidAlgebra.map D.val F
lemma co (F : P R) (m) : coeff m (D.pol F) = D.val (coeff m F) := coeff_addMonoidAlgebraMap _ _ _
lemma pd (F : P R) (j) : D.pol (pderiv j F) = pderiv j (D.pol F) := by
  ext m
  rw [co,coeff_pderiv,coeff_pderiv,D.mul,map_add,D.nat,D.one,map_add,map_natCast,map_one,co];ring
lemma dc (F : P R) (a) :
    D.pol (C a * F) = C (f a)*D.pol F + C (D.val a)*MvPolynomial.map f F := by
  ext m
  rw [co,coeff_C_mul,D.mul,coeff_add,coeff_C_mul,co,coeff_C_mul,coeff_map];ring
lemma dr (x : V R) (F : P R) :
    D.pol (dir x F) = dir (f ∘ x) (D.pol F) + dir (D.val ∘ x) (MvPolynomial.map f F) := by
  unfold dir
  ext m
  simp only [co,coeff_add,coeff_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← D.co,D.dc,D.pd,pderiv_map,coeff_add];rfl
lemma form (c : Monom4 d → R) : D.pol (raw c) = raw (D.val ∘ c) := by
  ext m
  simp only [co,raw,coeff_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_monomial,coeff_monomial]
  split <;> simp

lemma chain (F : P R) (v : V R) :
    D.val (eval v F) = eval (f ∘ v) (D.pol F) +
      eval (f ∘ v) (dir (D.val ∘ v) (MvPolynomial.map f F)) := by
  rw [evdir,dotProduct]
  induction F using MvPolynomial.induction_on with
  | C a =>
    have he : D.pol (C a) = C (D.val a) := by
      ext m;rw [co,coeff_C,coeff_C];split <;> simp
    rw [he];simp
  | add p q hp hq =>
    have he : D.pol (p+q) = D.pol p + D.pol q := by ext;simp [co]
    rw [map_add,map_add,hp,hq,he,map_add]
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have he : D.pol (p * X j) = D.pol p * X j := by
      ext m
      rw [co,coeff_mul_X',coeff_mul_X']
      split <;> simp [co]
    rw [map_mul,eval_X,D.mul,hp,he,map_mul,eval_X,map_mul,map_X,map_eval]
    have h : (∑ i : Fin 4, (D.val ∘ v) i * eval (f ∘ v) (MvPolynomial.map f p) *
        eval (f ∘ v) (pderiv i (X j))) = D.val (v j)*eval (f ∘ v) (MvPolynomial.map f p) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi;simp [hi.symm]
      · simp
    simp only [pderiv_mul,map_add,map_mul,eval_X,mul_add,← mul_assoc,Finset.sum_add_distrib,
      ← Finset.sum_mul,h]
    simp only [Function.comp_apply]
    ring

lemma dot (x y : V R) :
    D.val (x ⬝ᵥ y) = (f ∘ x) ⬝ᵥ (D.val ∘ y) + (D.val ∘ x) ⬝ᵥ (f ∘ y) := by
  simp only [dotProduct,map_sum,D.mul,Finset.sum_add_distrib,Function.comp_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end Move
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial Matrix OMA.S_mo_330708
variable {R L : Type} [CommRing R] [Field L] {d : ℕ}
abbrev Points (R : Type) := Fin 3 → V R
def Y (v : Points R) := v 1 - v 0
def Z (v : Points R) := v 2 - v 0
def mat (v : Points R) : Matrix (Fin 4) (Fin 4) R :=
  of ![v 0,v 1,v 2,Pi.single 0 1]
def normal (F : P R) (p : V R) : V R := fun j => eval p (pderiv j F)
lemma radial {F : P R} (hF : F.IsHomogeneous d) (p : V R) :
    p ⬝ᵥ normal F p = d * eval p F := by
  simpa [map_sum,nsmul_eq_mul,normal,dotProduct] using congrArg (eval p) hF.sum_X_mul_pderiv

structure Frame (u : V L) (v : Points L) : Prop where
  hu : u 0 = 1
  hv : ∀ i, v i 0 = 1
  onP : ∀ i, u ⬝ᵥ v i = 0
  unit : IsUnit (mat v)

namespace Frame
variable {u : V L} {v : Points L} (h : Frame u v)
include h

lemma unique (w : V L) (h0 : w 0 = 0) (hw : ∀ i, w ⬝ᵥ v i = 0) : w = 0 := by
  apply mulVec_injective_iff_isUnit.mpr h.unit
  rw [mulVec_zero]
  funext i
  change mat v i ⬝ᵥ w = 0
  rw [dotProduct_comm]
  fin_cases i
  · exact hw 0
  · exact hw 1
  · exact hw 2
  · change w ⬝ᵥ Pi.single 0 1 = 0
    rw [dotProduct_single,h0,zero_mul]

lemma parallel (w : V L) (i : Fin 3) (hi : v i ⬝ᵥ w = 0)
    (hy : Y v ⬝ᵥ w = 0) (hz : Z v ⬝ᵥ w = 0) : w = w 0 • u := by
  rw [Y,sub_dotProduct,sub_eq_zero] at hy
  rw [Z,sub_dotProduct,sub_eq_zero] at hz
  have hq (j : Fin 3) : v j ⬝ᵥ w = v 0 ⬝ᵥ w := by fin_cases j; rfl;exact hy;exact hz
  apply sub_eq_zero.mp
  apply h.unique
  · simp [h.hu]
  intro j
  rw [sub_dotProduct,smul_dotProduct,h.onP,smul_zero,sub_zero,dotProduct_comm,hq,← hq i,hi]

lemma span (w : V L) (h0 : w 0 = 0) (hw : u ⬝ᵥ w = 0) :
    ∃ a b : L, w = a • Y v + b • Z v := by
  obtain ⟨t,ht⟩ := vecMul_surjective_iff_isUnit.mpr h.unit w
  change t ᵥ* mat v = w at ht
  rw [vecMul_eq_sum,Fin.sum_univ_four] at ht
  change t 0 • v 0 + t 1 • v 1 + t 2 • v 2 + t 3 • Pi.single 0 1 = w at ht
  rw [← ht,dotProduct_add,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    dotProduct_smul,dotProduct_smul,h.onP,h.onP,h.onP,dotProduct_single,h.hu] at hw
  simp at hw
  rw [hw,zero_smul,add_zero] at ht
  rw [← ht] at h0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.hv,mul_one] at h0
  refine ⟨t 1,t 2,?_⟩
  rw [← ht,Y,Z]
  funext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination v 0 j * h0

lemma scaled (b : Fin 3 → L) (hb : ∀ i, b i ≠ 0) :
    Function.Surjective (mulVec (of ![b 0 • v 0,b 1 • v 1,b 2 • v 2,Pi.single 0 1])) := by
  rw [mulVec_surjective_iff_isUnit,← mulVec_injective_iff_isUnit]
  intro x y he
  apply mulVec_injective_iff_isUnit.mpr h.unit
  funext i
  have hh (j : Fin 3) (he : (b j • v j) ⬝ᵥ x = (b j • v j) ⬝ᵥ y) : v j ⬝ᵥ x = v j ⬝ᵥ y := by
    rw [smul_dotProduct,smul_dotProduct] at he
    exact mul_left_cancel₀ (hb j) he
  fin_cases i
  · exact hh 0 (congrFun he 0)
  · exact hh 1 (congrFun he 1)
  · exact hh 2 (congrFun he 2)
  · exact congrFun he 3

lemma inj [CharZero L] : Function.Injective v := by
  obtain ⟨w,hw⟩ := mulVec_surjective_iff_isUnit.mpr h.unit ![0,1,2,0]
  have hi (i : Fin 3) : v i ⬝ᵥ w = ![(0:L),1,2] i := by
    fin_cases i
    · exact congrFun hw 0
    · exact congrFun hw 1
    · exact congrFun hw 2
  intro i j h'
  have he := hi i
  rw [h',hi] at he
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at he

lemma Yzero : u ⬝ᵥ Y v = 0 := by rw [Y,dotProduct_sub,h.onP,h.onP,sub_zero]
lemma Zzero : u ⬝ᵥ Z v = 0 := by rw [Z,dotProduct_sub,h.onP,h.onP,sub_zero]
end Frame
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial Matrix OMA.S_mo_330708
variable {R L : Type} [CommRing R] [Field L] {d : ℕ}
def axis (F : P R) (p x y : V R) :=
  B F p x y • x - B F p x x • y
def H (F : P R) (p : V R) := of fun i j => eval p (pderiv j (pderiv i F))

lemma Bpair (F : P R) (p x y w : V R) (a b : R) :
    B F p w (a • x + b • y) = a*B F p w x + b*B F p w y := by
  simp [B,dir_add,dir_scale,dir_sum,dir_const]

lemma nonsing {F : P L} {p x y w : V L}
    (h : disc F p x y ≠ 0) (hs : ∃ a b : L, w = a • x + b • y)
    (h1 : B F p x w = 0) (h2 : B F p y w = 0) : w = 0 := by
  obtain ⟨a,b,rfl⟩ := hs
  rw [Bpair] at h1
  rw [Bpair,sym F p y] at h2
  have ha : a = 0 := by
    apply mul_left_cancel₀ h
    rw [mul_zero,disc]
    linear_combination B F p y y * h1 - B F p x y * h2
  have hb : b = 0 := by
    apply mul_left_cancel₀ h
    rw [mul_zero,disc]
    linear_combination B F p x x * h2 - B F p x y * h1
  rw [ha,hb,zero_smul,zero_smul,add_zero]

lemma along {F : P L} {p x y w : V L}
    (h : B F p x x ≠ 0) (hs : ∃ a b : L, w = a • x + b • y)
    (h1 : B F p x w = 0) : ∃ t : L, w = t • axis F p x y := by
  obtain ⟨a,b,rfl⟩ := hs
  rw [Bpair] at h1
  refine ⟨-b/B F p x x,?_⟩
  rw [axis,smul_sub,smul_smul,smul_smul,div_mul_cancel₀ _ h,neg_smul,sub_neg_eq_add]
  congr 2
  rw [div_mul_eq_mul_div,eq_div_iff h]
  linear_combination h1

structure Good (d : ℕ) (F : P L) (u : V L) (v : Points L) : Prop extends Frame u v where
  hom : F.IsHomogeneous d
  touch : ∀ i, eval (v i) F = 0 ∧ normal F (v i) = normal F (v i) 0 • u
  reg : ∀ i, normal F (v i) 0 ≠ 0
  node : ∀ i, i ≠ 0 → disc F (v i) (Y v) (Z v) ≠ 0
  xx : B F (v 0) (Y v) (Y v) ≠ 0
  xy : B F (v 0) (Y v) (Z v) ≠ 0
  coord : axis F (v 0) (Y v) (Z v) 2 ≠ 0
  cube : T F (v 0) (axis F (v 0) (Y v) (Z v)) ≠ 0

namespace Good
variable {F : P L} {u : V L} {v : Points L} (h : Good d F u v)
include h
lemma radialB (i : Fin 3) (x : V L) (hx : u ⬝ᵥ x = 0) : B F (v i) x (v i) = 0 := by
  have hr : (H F (v i)).mulVec (v i) =
      ((d-1 : ℕ) : L) • normal F (v i) := by
    funext j
    exact (dotProduct_comm _ _).trans (radial (h.hom.pderiv (i := j)) (v i))
  rw [B_hess,show (of fun l j => eval (v i) (pderiv j (pderiv l F))) = H F (v i) from rfl,
    hr,(h.touch i).2,dotProduct_smul,dotProduct_smul,dotProduct_comm,hx,smul_zero,smul_zero]

lemma weighted (hs : disc F (v 0) (Y v) (Z v) = 0) :
    ∃ z s : L, z ≠ 0 ∧ vecMul (v 1 + z • v 2) (H F (v 0)) = s • u := by
  let a := B F (v 0) (Y v) (Y v)
  let b := B F (v 0) (Y v) (Z v)
  let z := -a/b
  let w := v 1 + z • v 2
  have he : w = Y v + z • Z v + (1+z) • v 0 := by
    unfold w Y Z
    rw [smul_sub,add_smul,one_smul];abel
  have ha := h.xx
  have hb := h.xy
  have hw : u ⬝ᵥ w = 0 := by unfold w; rw [dotProduct_add,dotProduct_smul,h.onP,h.onP,smul_zero,add_zero]
  refine ⟨z,(vecMul w (H F (v 0))) 0,div_ne_zero (neg_ne_zero.mpr ha) hb,h.parallel _ 0 ?_ ?_ ?_⟩
  · rw [dotProduct_comm,← dotProduct_mulVec,H,← B_hess]
    exact h.radialB 0 _ hw
  · rw [dotProduct_comm,← dotProduct_mulVec,H,← B_hess]
    change B F (v 0) w (Y v) = 0
    rw [sym,he]
    have h0 := h.radialB 0 _ h.Yzero
    simp only [B,dir_add,dir_scale,dir_sum,dir_const] at h0 ⊢
    simp only [map_add,map_mul,eval_C]
    rw [h0,mul_zero,add_zero]
    change a + z*b = 0
    rw [show z*b = -a from div_mul_cancel₀ _ hb,add_neg_cancel]
  · rw [dotProduct_comm,← dotProduct_mulVec,H,← B_hess]
    change B F (v 0) w (Z v) = 0
    rw [sym,he]
    have h0 := h.radialB 0 _ h.Zzero
    have h1 := sym F (v 0) (Z v) (Y v)
    simp only [B,dir_add,dir_scale,dir_sum,dir_const] at h0 h1 ⊢
    simp only [map_add,map_mul,eval_C]
    rw [h0,mul_zero,add_zero,h1]
    change b + (-a/b)*B F (v 0) (Z v) (Z v) = 0
    change a*B F (v 0) (Z v) (Z v) - b^2 = 0 at hs
    have hb' : b ≠ 0 := hb
    field_simp
    linear_combination -hs

lemma kind (i : Fin 3) (x : V L) (l : L) (hx : x 0 = 0) (hu : u ⬝ᵥ x = 0)
    (hH : (H F (v i)).mulVec x = l • u) (hn : x ≠ 0) :
    i = 0 ∧ x 2 ≠ 0 ∧ ∀ y : V L, y 0 = 0 → u ⬝ᵥ y = 0 →
      (Tri.substCurve (Tri.arc (v i) x y) F).coeff 3 ≠ 0 := by
  have he (w : V L) (hw : u ⬝ᵥ w = 0) : B F (v i) w x = 0 := by
    rw [B_hess]
    change w ⬝ᵥ (H F (v i)).mulVec x = 0
    rw [hH,dotProduct_smul,dotProduct_comm,hw,smul_zero]
  have hi : i = 0 := by
    by_contra hi
    exact hn (nonsing (h.node i hi) (h.span _ hx hu) (he _ h.Yzero) (he _ h.Zzero))
  subst i
  obtain ⟨t,ht⟩ := along h.xx (h.span _ hx hu) (he _ h.Yzero)
  have ht' : t ≠ 0 := by intro e;rw [e,zero_smul] at ht;exact hn ht
  refine ⟨rfl,by rw [ht,Pi.smul_apply];exact mul_ne_zero ht' h.coord,?_⟩
  intro y _ hy hz
  have hh := third (v 0) x y F
  rw [hz,sym F (v 0) x y,he _ hy,mul_zero,add_zero,ht] at hh
  simp only [T,dir_scale,dir_const,map_mul,eval_C] at hh
  exact (mul_ne_zero ht' (mul_ne_zero ht' (mul_ne_zero ht' h.cube))) hh.symm
end Good
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial Matrix OMA.S_mo_330708
variable {R L S : Type} [CommRing R] [Field L] [CommRing S] {d : ℕ}

abbrev J := Fin 3 × Fin 4
abbrev I := Option J
def rows (F : P R) (u : V R) (v : Points R) (i : Fin 3) : V R :=
  ![u ⬝ᵥ v i,eval (v i) F,eval (v i) (dir (Y v) F),eval (v i) (dir (Z v) F)]
def eqn (F : P R) (u : V R) (v : Points R) : I → R
  | none => disc F (v 0) (Y v) (Z v)
  | some (i,l) => rows F u v i l

def pts (f : R →+* S) (v : Points R) (i : Fin 3) : V S := f ∘ v i
lemma my (f : R →+* S) (v : Points R) : f ∘ Y v = Y (pts f v) := by
  funext i; simp [Y,pts]
lemma mz (f : R →+* S) (v : Points R) : f ∘ Z v = Z (pts f v) := by
  funext i; simp [Z,pts]
lemma mb (f : R →+* L) (F : P R) (v : Points R) (i) :
    f (B F (v i) (Y v) (Z v)) = B (MvPolynomial.map f F) (pts f v i) (Y (pts f v)) (Z (pts f v)) := by
  rw [mapB,my,mz];rfl
lemma md (f : R →+* L) (F : P R) (v : Points R) (i) :
    f (disc F (v i) (Y v) (Z v)) = disc (MvPolynomial.map f F) (pts f v i) (Y (pts f v)) (Z (pts f v)) := by
  unfold disc;rw [map_sub,map_mul,map_pow,mapB,mapB,mapB,my,mz];rfl
lemma ma (f : R →+* L) (F : P R) (v : Points R) :
    f ∘ axis F (v 0) (Y v) (Z v) =
      axis (MvPolynomial.map f F) (pts f v 0) (Y (pts f v)) (Z (pts f v)) := by
  funext i
  simp only [axis,Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,mapB,my,mz]
  simp [Y,Z,pts]

lemma mmap (f : R →+* L) (v : Points R) :
    f (mat v).det = (mat (pts f v)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change f ((Pi.single 0 1 : V R) j) = (Pi.single 0 1 : V L) j
    by_cases hj : j = 0 <;> simp [hj]

lemma meqn (f : R →+* S) (F : P R) (u : V R) (v : Points R) (i) :
    f (eqn F u v i) = eqn (MvPolynomial.map f F) (f ∘ u) (pts f v) i := by
  rcases i with _|⟨i,l⟩
  · simp only [eqn,disc,map_sub,map_mul,map_pow,mapB,my,mz];rfl
  · fin_cases l
    · exact f.map_dotProduct u (v i)
    · exact map_eval f (v i) F
    · change f (eval (v i) (dir (Y v) F)) = _
      rw [map_eval,map_dir,my];rfl
    · change f (eval (v i) (dir (Z v) F)) = _
      rw [map_eval,map_dir,mz];rfl

lemma good_of_rows (F : P L) (u : V L) (v : Points L) (h : Frame u v) (hh : F.IsHomogeneous d)
    (hr : ∀ i l, rows F u v i l = 0) (i : Fin 3) :
    eval (v i) F = 0 ∧ normal F (v i) = normal F (v i) 0 • u := by
  have hv : eval (v i) F = 0 := hr i 1
  refine ⟨hv,h.parallel _ i (by rw [radial hh,hv,mul_zero]) ?_ ?_⟩
  · unfold normal;rw [← evdir];exact hr i 2
  · unfold normal;rw [← evdir];exact hr i 3

lemma good_transfer {K : Type} [Field K] (r : R →+* K) (f : R →+* L)
    (hn : ∀ t, r t ≠ 0 → f t ≠ 0) (F : P R) (u : V R) (v : Points R)
    (hu : u 0 = 1) (hv : ∀ i, v i 0 = 1)
    (h : Good d (MvPolynomial.map r F) (r ∘ u) (pts r v))
    (hh : (MvPolynomial.map f F).IsHomogeneous d)
    (hr : ∀ i l, f (rows F u v i l) = 0) :
    Good d (MvPolynomial.map f F) (f ∘ u) (pts f v) := by
  have hm (i l) : rows (MvPolynomial.map f F) (f ∘ u) (pts f v) i l = 0 :=
    (meqn f F u v (some (i,l))).symm.trans (hr i l)
  have hfr : Frame (f ∘ u) (pts f v) := by
    refine ⟨by simp [hu],by simp [pts,hv],fun i => hm i 0,?_⟩
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,← mmap]
    apply hn
    rw [mmap,← isUnit_iff_ne_zero,← isUnit_iff_isUnit_det]
    exact h.unit
  refine ⟨hfr,hh,good_of_rows _ _ _ hfr hh hm,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have H (K : Type) [Field K] (g : R →+* K) :
        g (normal F (v i) 0) = normal (MvPolynomial.map g F) (pts g v i) 0 := by
      rw [normal,map_eval,← pderiv_map];rfl
    rw [← H];apply hn;rw [H];exact h.reg i
  · intro i hi;rw [← md];apply hn;rw [md];exact h.node i hi
  · have H := hn (B F (v 0) (Y v) (Y v))
    rw [mapB,my,mapB,my] at H
    exact H h.xx
  · rw [← mb];apply hn;rw [mb];exact h.xy
  · rw [← ma];apply hn;exact (congrFun (ma r F v) 2).trans_ne h.coord
  · rw [← ma]
    change T _ (f ∘ v 0) _ ≠ _
    rw [← mapT];apply hn;rw [mapT,ma];exact h.cube
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial Matrix OMA.S_mo_330708
variable {R L : Type} [CommRing R] [Field L] {d : ℕ}

structure Motion (F Q : P L) (u : V L) (v : Points L) (du : V L) (w : Points L) : Prop where
  fix : du = 0
  tan : ∀ i, ∃ a b : L, w i = a • Y v + b • Z v
  left : ∀ i, eval (v i) (dir (Y v) Q) + B F (v i) (Y v) (w i) = 0
  right : ∀ i, eval (v i) (dir (Z v) Q) + B F (v i) (Z v) (w i) = 0

namespace Move
variable {f : R →+* L} (D : Move f) {F : P R} {u : V R} {v : Points R}

lemma motion (h : Good d (MvPolynomial.map f F) (f ∘ u) (pts f v))
    (hu : u 0 = 1) (hv : ∀ i, v i 0 = 1)
    (hr : ∀ i l, D.val (rows F u v i l) = 0)
    (hq : ∀ i, eval (pts f v i) (D.pol F) = 0) :
    Motion (MvPolynomial.map f F) (D.pol F) (f ∘ u) (pts f v) (D.val ∘ u)
      (fun i => D.val ∘ v i) := by
  let w (i) := D.val ∘ v i
  have hw (i) : (f ∘ u) ⬝ᵥ w i = 0 := by
    have e : D.val (eval (v i) F) = 0 := hr i 1
    rw [D.chain,evdir] at e
    change eval (pts f v i) (D.pol F) + w i ⬝ᵥ normal (MvPolynomial.map f F) (pts f v i) = 0 at e
    rw [hq,zero_add,(h.touch i).2,dotProduct_smul,dotProduct_comm] at e
    exact (mul_eq_zero.mp e).resolve_left (h.reg i)
  have hd (x : V R) (y : V L) (hx : f ∘ x = y)
      (h0 : (f ∘ u) ⬝ᵥ (D.val ∘ x) = 0) (i : Fin 3)
      (he : D.val (eval (v i) (dir x F)) = 0) :
      eval (pts f v i) (dir y (D.pol F)) + B (MvPolynomial.map f F) (pts f v i) y (w i) = 0 := by
    have hh : eval (pts f v i) (dir (D.val ∘ x) (MvPolynomial.map f F)) = 0 := by
      rw [evdir]
      change _ ⬝ᵥ normal (MvPolynomial.map f F) (pts f v i) = _
      rw [(h.touch i).2,dotProduct_smul,dotProduct_comm,h0,smul_zero]
    rw [D.chain,D.dr,map_add,map_dir,hx,swap (D.val ∘ v i) y] at he
    change eval (pts f v i) _ + eval (pts f v i) (dir (D.val ∘ x) (MvPolynomial.map f F)) + _ = _ at he
    rw [hh,add_zero] at he
    exact he
  have he (i j : Fin 3) : (f ∘ u) ⬝ᵥ (D.val ∘ (v i - v j)) = 0 := by
    rw [show D.val ∘ (v i - v j) = w i - w j by funext l;simp [w],dotProduct_sub,hw,hw,sub_zero]
  refine ⟨h.unique _ (by simp [hu,D.one]) ?_,fun i =>
    h.span _ (by simp [hv,D.one]) (hw i),fun i => hd _ _ (my f v) (he 1 0) i (hr i 2),
    fun i => hd _ _ (mz f v) (he 2 0) i (hr i 3)⟩
  intro i
  have e : D.val (u ⬝ᵥ v i) = 0 := hr i 0
  rw [D.dot,hw,zero_add] at e
  exact e

lemma bil (F : P R) (p x y : V R) (hQ : D.pol F = 0) :
    D.val (B F p x y) =
      B (MvPolynomial.map f F) (f ∘ p) (f ∘ x) (D.val ∘ y) +
      B (MvPolynomial.map f F) (f ∘ p) (D.val ∘ x) (f ∘ y) +
      eval (f ∘ p) (dir (D.val ∘ p) (dir (f ∘ x) (dir (f ∘ y) (MvPolynomial.map f F)))) := by
  rw [B,D.chain,D.dr,D.dr,hQ,dir_z,zero_add,map_dir,map_dir,map_dir,map_add];rfl
end Move

namespace Motion
variable {F Q : P L} {u du : V L} {v w : Points L} (m : Motion F Q u v du w)
include m
lemma flat (hq : Q = 0) (i) (h : disc F (v i) (Y v) (Z v) ≠ 0) : w i = 0 := by
  apply nonsing h (m.tan i)
  · simpa [hq] using m.left i
  · simpa [hq] using m.right i
end Motion
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial OMA.S_mo_330708
variable {R L : Type} [CommRing R] [Field L] {d : ℕ}

def mono (a : Monom4 d) : P L := monomial (monom4Exp a) 1

structure Seed (F : P L) (u : V L) (v : Points L) (a : Monom4 d) : Prop extends Good d F u v where
  a1 : B F (v 0) (Y v) (Y v) = 2
  a2 : B F (v 0) (Y v) (Z v) = -2
  a3 : B F (v 0) (Z v) (Z v) = 2
  a4 : T F (v 0) (Y v + Z v) ≠ 0
  a5 : ∀ i, eval (v i) (mono a) = 0
  a6 : eval (v 0) (dir (Y v + Z v) (mono a)) = 1

namespace Seed
variable {F : P L} {u du : V L} {v w : Points L} {a : Monom4 d} (h : Seed F u v a)
include h
lemma null (x : V L) (hs : ∃ b c : L, x = b • Y v + c • Z v) :
    B F (v 0) (Y v + Z v) x = 0 := by
  obtain ⟨b,c,rfl⟩ := hs
  rw [Bpair,sym _ _ _ (Y v),sym _ _ _ (Z v)]
  have he (w) : B F (v 0) w (Y v + Z v) = B F (v 0) w (Y v) + B F (v 0) w (Z v) := by
    rw [B,dir_add,dir_sum,map_add];rfl
  rw [he,he,sym _ _ (Z v) (Y v),h.a1,h.a2,h.a3];ring

lemma force {Q : P L} (m : Motion F Q u v du w)
    (t : L) (ht : Q = C t * mono a) : t = 0 := by
  have he := congrArg₂ (· + ·) (m.left 0) (m.right 0)
  have hn := h.null (w 0) (m.tan 0)
  rw [B,dir_add,map_add] at hn
  have hz := h.a6
  rw [dir_add,map_add] at hz
  rw [ht,dir_const,dir_const,map_mul,map_mul,eval_C] at he
  unfold B at he
  linear_combination he - hn - t*hz

lemma parallel [CharZero L] (m : Motion F 0 u v du w) :
    ∃ t : L, w 0 = t • (Y v + Z v) := by
  obtain ⟨b,c,he⟩ := m.tan 0
  have hm := m.left 0
  rw [dir_z,map_zero,zero_add,he,Bpair,h.a1,h.a2] at hm
  have hc : b = c := by linear_combination hm / 2
  exact ⟨c,by rw [he,hc,smul_add]⟩

lemma critical : disc F (v 0) (Y v) (Z v) = 0 := by rw [disc,h.a1,h.a2,h.a3];ring
end Seed

namespace Move
variable {f : R →+* L} (D : Move f) {F : P R} {u : V R} {v : Points R} {a : Monom4 d}

lemma disc_dir (p x y : V R) (ha : f (B F p x x) = 2) (hb : f (B F p x y) = -2)
    (hc : f (B F p y y) = 2) (hd : D.val (disc F p x y) = 0) :
    2 * D.val (B F p (x+y) (x+y)) = 0 := by
  have he : B F p (x+y) (x+y) = B F p x x + B F p y x + B F p x y + B F p y y := by
    simp only [B,dir_add,dir_sum,map_add];ring
  rw [disc,pow_two,map_sub,D.mul,D.mul,ha,hb,hc] at hd
  rw [he,sym F p y x,map_add,map_add,map_add]
  linear_combination hd

lemma fold [CharZero L] (h : Seed (MvPolynomial.map f F) (f ∘ u) (pts f v) a)
    (hu : u 0 = 1) (hv : ∀ i, v i 0 = 1)
    (hr : ∀ i, D.val (eqn F u v i) = 0)
    (t : L) (ht : D.pol F = C t * mono a) :
    t = 0 ∧ D.val ∘ u = 0 ∧ ∀ i, D.val ∘ v i = 0 := by
  have m := D.motion h.toGood hu hv (fun i l => hr (some (i,l))) (fun i => by
    rw [ht,map_mul,h.a5,mul_zero])
  have hz := h.force m t ht
  rw [hz,map_zero,zero_mul] at ht
  rw [ht] at m
  have hn (i) (hi : i ≠ 0) := m.flat rfl i (h.node i hi)
  refine ⟨hz,m.fix,?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    have hh := D.disc_dir (F := F) (v 0) (Y v) (Z v)
      (by rw [mapB,my];exact h.a1) (by rw [mapB,my,mz];exact h.a2) (by rw [mapB,mz];exact h.a3) (hr none)
    rw [D.bil _ _ _ _ ht] at hh
    have hf : f ∘ (Y v + Z v) = Y (pts f v) + Z (pts f v) := by
      rw [← my,← mz];funext i;simp
    let w := D.val ∘ v 0
    have hw : D.val ∘ (Y v + Z v) = -(w+w) := by
      have h1 := hn 1 (by decide)
      have h2 := hn 2 (by decide)
      funext l
      have h1' : D.val (v 1 l) = 0 := congrFun h1 l
      have h2' : D.val (v 2 l) = 0 := congrFun h2 l
      simp [Y,Z,w,h1',h2']
    have h0 := h.null (-(w+w)) (h.span _ (by simp [w,hv,D.one]) (by
      obtain ⟨b,c,e⟩ := m.tan 0
      change w = _ at e
      rw [e,dotProduct_neg,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
        h.Yzero,h.Zzero];simp))
    rw [hf,hw,sym _ _ (-(w+w)),show f ∘ v 0 = pts f v 0 from rfl,h0,add_zero,zero_add] at hh
    obtain ⟨b,hb⟩ := h.parallel m
    change D.val ∘ v 0 = _ at hb
    rw [hb,dir_scale,map_mul,eval_C] at hh
    have hb0 := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by norm_num))).resolve_right h.a4
    rw [hb,hb0,zero_smul]
  · exact hn i hi
end Move
end Mark
end

noncomputable section
namespace VertexFamily
variable {A : Type} [CommRing A]

def sectionForm (n : ℕ) (x y z : A) :=
  x^(n+2)*(y-z)^2 + x^(n+1)*y^2*z + y^(n+2)*z^2 +
    if n = 0 then 0 else z^(n+2)*y^2 + y^(n+2)*x^2 + z^(n+2)*x^2

def surface (n : ℕ) (x y z w : A) :=
  sectionForm n x y z + w*(x^(n+3)+y^(n+3)+z^(n+3))

lemma natural {B : Type} [CommRing B] (f : A →+* B) (n) (x y z w : A) :
    f (surface n x y z w) = surface n (f x) (f y) (f z) (f w) := by
  simp [surface,sectionForm,apply_ite f]

def q (n : ℕ) (a b : A) := a^2 + (if n = 0 then a*b else 0) + b^2

variable {t : A}
lemma nil_mul (e : ℕ) (h : t^e = 0) (x : A) (n : ℕ) : (t*x)^(n+e) = 0 := by
  rw [pow_add,mul_pow t _ e,h,zero_mul,mul_zero]

lemma quad_p (h : t^3 = 0) (n : ℕ) (a b : A) :
    sectionForm n 1 (t*a) (t*b) = t^2*(a-b)^2 := by
  cases n with
  | zero =>
    simp only [sectionForm,if_true,one_pow,zero_add]
    linear_combination (a^2*b + t*a^2*b^2)*h
  | succ n =>
    simp only [sectionForm,if_neg (Nat.succ_ne_zero n),one_pow,show n+1+2 = n+3 by omega,
      nil_mul 3 h]
    linear_combination a^2*b*h

lemma quad_q (h : t^3 = 0) (n : ℕ) (a b : A) :
    sectionForm n (t*a) 1 (t*b) = t^2*q n a b := by
  cases n with
  | zero =>
    simp only [sectionForm,q,if_true,one_pow,zero_add]
    linear_combination (-2*a^2*b + t*a^2*b^2)*h
  | succ n =>
    simp only [sectionForm,q,if_neg (Nat.succ_ne_zero n),one_pow,show n+1+2 = n+3 by omega,
      nil_mul 3 h,show n+1+1 = n+2 by omega]
    rw [pow_add]
    linear_combination (t*a)^n*a^2*b*h

lemma quad_r (h : t^3 = 0) (n : ℕ) (a b : A) :
    sectionForm n (t*a) (t*b) 1 = t^2*(a^2+b^2) := by
  cases n with
  | zero =>
    simp only [sectionForm,if_true,one_pow,zero_add]
    linear_combination (-2*a^2*b + t*a^2*b^2 + a*b^2)*h
  | succ n =>
    simp only [sectionForm,if_neg (Nat.succ_ne_zero n),one_pow,show n+1+2 = n+3 by omega,
      nil_mul 3 h,show n+1+1 = n+2 by omega]
    rw [pow_add]
    linear_combination (t*a)^n*t*a^2*b^2*h
end VertexFamily
end

noncomputable section
namespace VertexFamily
variable {A : Type} [CommRing A] {t : A}

lemma cubic_terms (h : t^4 = 0) (a b c : A) :
    let y := t * (a+t*b)
    let z := t * (a+t*c)
    (y-z)^2 = 0 ∧ y^2*z = t^3*a^3 ∧ y^3 = t^3*a^3 ∧
    z^3 = t^3*a^3 ∧ ∀ n : ℕ, y^(n+2)*z^2 = 0 ∧ z^(n+2)*y^2 = 0 := by
  dsimp only
  have hh (u v w : A) :
      (t*(a+t*u)) * (t*(a+t*v)) * (t*(a+t*w)) = t^3*a^3 := by
    linear_combination (a^2*(u+v+w)+t*a*(u*v+u*w+v*w)+t^2*u*v*w)*h
  have hz (u v : A) (n : ℕ) : (t*u)^(n+2)*(t*v)^2 = 0 := by
    rw [pow_add,mul_assoc,← mul_pow,show t*u*(t*v) = t^2*(u*v) by ring,mul_pow (t^2),← pow_mul]
    rw [show 2*2 = 4 by decide,h,zero_mul,mul_zero]
  refine ⟨?_,?_,?_,?_,fun n => ⟨hz _ _ n,hz _ _ n⟩⟩
  · linear_combination (b-c)^2*h
  · rw [sq,hh]
  · rw [pow_succ,sq,hh]
  · rw [pow_succ,sq,hh]

lemma cusp_arc (h : t^4 = 0) (n : ℕ) (a b c : A) :
    sectionForm n 1 (t*a+t^2*b) (t*a+t^2*c) =
      t^3*((if n = 1 then 3 else 1)*a^3) := by
  obtain ⟨he,hy,hu,hv,hz⟩ := cubic_terms h a b c
  rw [show t*a+t^2*b = t*(a+t*b) by ring,show t*a+t^2*c = t*(a+t*c) by ring]
  simp only [sectionForm,one_pow,one_mul,he,hy,(hz n).1,(hz n).2]
  match n with
  | 0 => simp
  | 1 => simp only [show 1+2 = (3:ℕ) by rfl,hu,hv,if_neg (by decide : (1:ℕ) ≠ 0),if_true];ring
  | n+2 =>
    rw [show n+2+2 = n+4 by omega,nil_mul 4 h,nil_mul 4 h]
    simp

lemma cubic_nonzero {K : Type} [Field K] [CharZero K] (n : ℕ) {a : K} (ha : a ≠ 0) :
    (if n = 1 then 3 else 1) * a^3 ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ ha)
  split <;> norm_num
end VertexFamily
end

noncomputable section
namespace VertexFamily
open Polynomial
variable {K : Type} [Field K]

lemma extract (p : K[X]) (n : ℕ) (z : K)
    (h : ∀ (R : Type) [CommRing R] (f : K[X] →+* R), f X ^ (n+1) = 0 →
      f p = f X ^ n * f (C z)) : p.coeff n = z := by
  let I := Ideal.span ({X^(n+1)} : Set K[X])
  let f := Ideal.Quotient.mk I
  have hx : f X ^ (n+1) = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have he : f p = f (X^n * C z) := by rw [h _ _ hx,map_mul,map_pow]
  have hd : X^(n+1) ∣ p - X^n * C z :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hc := X_pow_dvd_iff.mp hd n (by omega)
  simpa [coeff_sub,coeff_X_pow_mul'] using sub_eq_zero.mp ((coeff_sub _ _ n).symm.trans hc)

lemma quadratic_p (n : ℕ) (a b : K) :
    (surface n 1 (X*C a) (X*C b) 0).coeff 2 = (a-b)^2 := by
  apply extract
  intro R _ f h
  rw [natural,map_one,map_zero,map_mul,map_mul,surface,zero_mul,add_zero,quad_p h,map_pow,map_sub,map_pow,map_sub]

lemma quadratic_q (n : ℕ) (a b : K) :
    (surface n (X*C a) 1 (X*C b) 0).coeff 2 = q n a b := by
  apply extract
  intro R _ f h
  rw [natural,map_one,map_zero,map_mul,map_mul,surface,zero_mul,add_zero,quad_q h]
  by_cases hn : n = 0 <;> simp [q,hn]

lemma quadratic_r (n : ℕ) (a b : K) :
    (surface n (X*C a) (X*C b) 1 0).coeff 2 = a^2+b^2 := by
  apply extract
  intro R _ f h
  rw [natural,map_one,map_zero,map_mul,map_mul,surface,zero_mul,add_zero,quad_r h]
  simp

lemma cubic_p (n : ℕ) (a b c : K) :
    (surface n 1 (X*C a+X^2*C b) (X*C a+X^2*C c) 0).coeff 3 =
      (if n = 1 then 3 else 1)*a^3 := by
  apply extract
  intro R _ f h
  rw [natural]
  simp only [map_one,map_zero,map_mul,map_add,map_pow,surface,zero_mul,add_zero]
  rw [cusp_arc h]
  split
  · rw [show C (3 : K) = 1+1+1 by rw [show (3 : K) = 1+1+1 by norm_num,map_add,map_add,map_one],map_add,map_add,map_one];ring
  · rw [map_one,map_one]
end VertexFamily
end

noncomputable section
namespace Mark.Ex
open MvPolynomial VertexFamily
variable {L : Type} [Field L]
def u (L : Type) [Field L] : V L := ![1,-1,-1,-1]
def v (L : Type) [Field L] : Points L := ![![1,1,0,0],![1,0,1,0],![1,0,0,1]]
def ex (L : Type) [Field L] (n : ℕ) : P L :=
  surface n (X 1) (X 2) (X 3) (X 0-X 1-X 2-X 3)
lemma frame (L : Type) [Field L] : Frame (u L) (v L) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i;fin_cases i <;> rfl
  · intro i;fin_cases i <;> simp [u,v,dotProduct,Fin.sum_univ_four]
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  have h0 := congrFun h 3
  change Pi.single 0 (1:L) ⬝ᵥ x = Pi.single 0 (1:L) ⬝ᵥ y at h0
  rw [single_dotProduct,single_dotProduct,one_mul,one_mul] at h0
  have hw (i : Fin 3) : v L i ⬝ᵥ x = v L i ⬝ᵥ y := by
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  have h1 := hw 0
  have h2 := hw 1
  have h3 := hw 2
  simp [dotProduct,Fin.sum_univ_four,v,h0] at h1 h2 h3
  funext j
  fin_cases j <;> assumption
lemma hom (n) : (ex L n).IsHomogeneous (n+4) := by
  have h (i : Fin 4) : (X i : MvPolynomial (Fin 4) L).IsHomogeneous 1 :=
    isHomogeneous_X _ _
  have hx := h 1
  have hy := h 2
  have hz := h 3
  have ha (i j) : ((X i : MvPolynomial (Fin 4) L)^(n+2)*X j^2).IsHomogeneous (n+4) := by
    simpa using ((h i).pow (n+2)).mul ((h j).pow 2)
  unfold ex surface sectionForm
  apply IsHomogeneous.add
  · apply IsHomogeneous.add
    · apply IsHomogeneous.add
      · apply IsHomogeneous.add
        · simpa using (hx.pow (n+2)).mul ((hy.sub hz).pow 2)
        · simpa using ((hx.pow (n+1)).mul (hy.pow 2)).mul hz
      · exact ha _ _
    · split
      · exact isHomogeneous_zero (Fin 4) L _
      · exact ((ha _ _).add (ha _ _)).add (ha _ _)
  · have hh := ((((h 0).sub hx).sub hy).sub hz).mul (((hx.pow (n+3)).add (hy.pow (n+3))).add (hz.pow (n+3)))
    rwa [show 1+1*(n+3) = n+4 by omega] at hh

lemma val (n : ℕ) (i : Fin 3) : eval (v L i) (ex L n) = 0 := by
  rw [ex,natural]
  fin_cases i <;> simp [v,surface,sectionForm,zero_pow (show n+2 ≠ 0 by omega)]

lemma gradient (n : ℕ) (i : Fin 3) : normal (ex L n) (v L i) = u L := by
  let w : P L := X 0-X 1-X 2-X 3
  let g : P L := X 1^(n+3)+X 2^(n+3)+X 3^(n+3)
  have hw : eval (v L i) w = 0 := by fin_cases i <;> simp [w,v]
  have hg : eval (v L i) g = 1 := by fin_cases i <;> simp [g,v,zero_pow (show n+3 ≠ 0 by omega)]
  funext j
  have he : eval (v L i) (pderiv j w) = u L j := by fin_cases j <;> simp [w,u]
  let s : P L := sectionForm n (X 1) (X 2) (X 3)
  have hz : eval (v L i) (pderiv j s) = 0 := by
    have hf (a b : Fin 4) : pderiv b (X a : P L) = if b = a then 1 else 0 := by
      split
      · subst b;simp
      · rename_i h;exact pderiv_X_of_ne (Ne.symm h)
    have eh (a b : Fin 4) : eval (v L i) (if b = a then 1 else 0) = if b = a then 1 else 0 := by split <;> simp
    unfold s sectionForm
    split <;> simp only [map_add,map_sub,pderiv_mul,pderiv_pow,hf] <;>
      simp only [map_add,map_sub,map_mul,map_pow,eval_X,eh,map_natCast] <;>
      fin_cases i <;> simp [v,zero_pow (show n+2 ≠ 0 by omega)]
  change eval (v L i) (pderiv j (s + w*g)) = _
  rw [map_add,pderiv_mul,map_add,map_add,map_mul,map_mul,hw,hg,he,hz];ring

lemma yx : Y (v L) = ![0,-1,1,0] := by funext i;fin_cases i <;> simp [Y,v]
lemma zx : Z (v L) = ![0,-1,0,1] := by funext i;fin_cases i <;> simp [Z,v]
end Mark.Ex
end

noncomputable section
namespace Mark
open MvPolynomial
variable {L : Type} [Field L] {d : ℕ} {F : P L}

lemma hom_dir (h : F.IsHomogeneous d) (x : V L) : (dir x F).IsHomogeneous (d-1) := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_C _ (x i)).mul (h.pderiv (i := i))

lemma radial_step (h : F.IsHomogeneous d) (p x : V L) (a : L) (he : eval p F = 0) :
    eval p (dir (x + a • p) F) = eval p (dir x F) := by
  rw [dir_add,dir_scale,map_add,map_mul,evdir p p]
  change _ + _ * (p ⬝ᵥ normal F p) = _
  rw [radial h,he,mul_zero,mul_zero,add_zero]

lemma radial_pair (h : F.IsHomogeneous d) (p x : V L) (a : L)
    (he : eval p F = 0) (hx : eval p (dir x F) = 0) :
    B F p (x + a • p) (x + a • p) = B F p x x := by
  unfold B
  rw [radial_step (hom_dir h _) _ _ _ ((radial_step h _ _ _ he).trans hx),
    swap x (x + a • p),radial_step (hom_dir h _) _ _ _ hx]

lemma radial_three (h : F.IsHomogeneous d) (p x : V L) (a : L)
    (he : eval p F = 0) (hx : eval p (dir x F) = 0) (hh : B F p x x = 0) :
    T F p (x + a • p) = T F p x := by
  let z := x + a • p
  have h1 : eval p (dir z (dir z F)) = 0 := (radial_pair h p x a he hx).trans hh
  have h2 : eval p (dir x (dir z F)) = 0 := by
    rw [swap,radial_step (hom_dir h x) p x a hx];exact hh
  change eval p (dir z (dir z (dir z F))) = _
  rw [radial_step (hom_dir (hom_dir h _) _) _ _ _ h1,
    swap x z,radial_step (hom_dir (hom_dir h _) _) _ _ _ h2,swap x z F,swap x z,
    radial_step (hom_dir (hom_dir h _) _) _ _ _ hh]
  rfl

namespace Ex
open VertexFamily Tri
def step (i : Fin 3) (a b : L) : V L :=
  ![a • v L 1 + b • v L 2, a • v L 0 + b • v L 2, a • v L 0 + b • v L 1] i

lemma step_dir (n) (i : Fin 3) (a b : L) :
    MvPolynomial.eval (v L i) (dir (step i a b) (ex L n)) = 0 := by
  rw [evdir]
  change _ ⬝ᵥ normal (ex L n) (v L i) = _
  rw [gradient,dotProduct_comm]
  have hf := frame L
  fin_cases i <;> simp [step,dotProduct_add,dotProduct_smul,hf.onP]

lemma step_curve (n) (i : Fin 3) (a b : L) :
    substCurve (arc (v L i) (step i a b) 0) (ex L n) =
    ![surface n 1 (Polynomial.X*Polynomial.C a) (Polynomial.X*Polynomial.C b) 0,surface n (Polynomial.X*Polynomial.C a) 1 (Polynomial.X*Polynomial.C b) 0,
      surface n (Polynomial.X*Polynomial.C a) (Polynomial.X*Polynomial.C b) 1 0] i := by
  rw [ex,natural]
  fin_cases i <;> simp [substCurve,arc,step,v] <;> congr 1 <;> ring

lemma step_B (n) (i : Fin 3) (a b : L) :
    B (ex L n) (v L i) (step i a b) (step i a b) = 2 * ![(a-b)^2, q n a b,a^2+b^2] i := by
  have hh := second (v L i) (step i a b) 0 (ex L n)
  rw [dir_zero,map_zero,mul_zero,add_zero,step_curve] at hh
  rw [← hh]
  fin_cases i
  · exact congrArg (2 * ·) (quadratic_p n a b)
  · exact congrArg (2 * ·) (quadratic_q n a b)
  · exact congrArg (2 * ·) (quadratic_r n a b)
end Ex
end Mark
end

noncomputable section
namespace Mark.Ex
open VertexFamily Tri
variable {L : Type} [Field L]
def basis (i : Fin 3) (a b : L) : L := ![a,-(a+b),-(a+b)] i
def basis' (i : Fin 3) (a b : L) : L := ![b,b,a] i
def adjust (i : Fin 3) (a b : L) : L := ![-(a+b),a,b] i
lemma decomp (i : Fin 3) (a b : L) :
    a • Y (v L) + b • Z (v L) =
    step i (basis i a b) (basis' i a b) + adjust i a b • v L i := by
  rw [yx,zx]
  funext j
  fin_cases i <;> fin_cases j <;> simp [step,basis,basis',adjust,v] <;> ring

def rhs (n : ℕ) (i : Fin 3) (a b : L) : L :=
  2 * ![(a-b)^2, q n (-(a+b)) b, (-(a+b))^2+a^2] i

lemma valueB (n) (i : Fin 3) (a b : L) :
    B (ex L n) (v L i) (a • Y (v L) + b • Z (v L)) (a • Y (v L) + b • Z (v L)) =
    rhs n i a b := by
  rw [decomp,radial_pair (hom n) _ _ _ (val n i) (step_dir n i _ _),step_B]
  fin_cases i <;> rfl

lemma byy (n) (i : Fin 3) : B (ex L n) (v L i) (Y (v L)) (Y (v L)) = rhs n i 1 0 := by
  simpa using valueB n i (1:L) 0
lemma bzz (n) (i : Fin 3) : B (ex L n) (v L i) (Z (v L)) (Z (v L)) = rhs n i 0 1 := by
  simpa using valueB n i (0:L) 1
lemma byz [CharZero L] (n) (i : Fin 3) :
    B (ex L n) (v L i) (Y (v L)) (Z (v L)) = (rhs n i 1 1 - rhs n i 1 0 - rhs n i 0 1)/2 := by
  have he := valueB n i (1:L) 1
  have hx := byy (L := L) n i
  have hy := bzz (L := L) n i
  have hs := sym (ex L n) (v L i) (Z (v L)) (Y (v L))
  simp only [one_smul,B,dir_add,dir_sum,map_add] at he hx hy hs ⊢
  linear_combination (he - hx - hy - hs) / 2

lemma nodes [CharZero L] (n) (i : Fin 3) (hi : i ≠ 0) :
    disc (ex L n) (v L i) (Y (v L)) (Z (v L)) ≠ 0 := by
  rw [disc,byy,bzz,byz]
  fin_cases i
  · exact False.elim (hi rfl)
  · by_cases hn : n = 0 <;> norm_num [rhs,q,hn]
  · norm_num [rhs]

lemma cubic [CharZero L] (n) :
    T (ex L n) (v L 0) (Y (v L) + Z (v L)) ≠ 0 := by
  have he := decomp 0 (1:L) 1
  rw [one_smul,one_smul] at he
  change _ = step 0 (1:L) 1 + _ at he
  have hb : B (ex L n) (v L 0) (step 0 1 1) (step 0 1 1) = 0 := by
    rw [step_B];simp
  rw [he,radial_three (hom n) _ _ _ (val n _) (step_dir n _ _ _) hb]
  have hh := third (v L 0) (step 0 1 1) 0 (ex L n)
  have hz : B (ex L n) (v L 0) (step 0 1 1) 0 = 0 := by simp [B]
  rw [hz,mul_zero,add_zero,step_curve] at hh
  have hc := cubic_p n (1:L) 0 0
  simp only [map_zero,mul_zero,add_zero] at hc
  rw [← hh]
  apply mul_ne_zero (by norm_num)
  exact hc.trans_ne (cubic_nonzero n one_ne_zero)
end Mark.Ex
end

noncomputable section
namespace Mark.Ex
open MvPolynomial OMA.S_mo_330708 Tri
variable {L : Type} [Field L] [CharZero L]

omit [CharZero L] in
lemma direction (n : ℕ) :
    ∃ a : Monom4 (n+4), (∀ i, eval (v L i) (mono a) = 0) ∧
      eval (v L 0) (dir (Y (v L) + Z (v L)) (mono a)) = 1 := by
  obtain ⟨a,ha⟩ := index_exists (d := n+4)
    (Finsupp.single 1 (n+3) + Finsupp.single 2 1) (by rw [map_add,Finsupp.degree_single,Finsupp.degree_single])
  have he : (mono a : P L) = X 1^(n+3) * X 2 := by
    rw [mono,ha,X_pow_eq_monomial,show (X 2 : P L) = monomial (Finsupp.single 2 1) 1 from rfl,
      monomial_mul,one_mul]
  refine ⟨a,?_,?_⟩
  · intro i;rw [he];fin_cases i <;> simp [v,zero_pow (show n+3 ≠ 0 by omega)]
  rw [he,yx,zx,evdir]
  simp [dotProduct,Fin.sum_univ_four,v]

lemma make (L : Type) [Field L] [CharZero L] (n : ℕ) :
    ∃ a : Monom4 (n+4), Seed (ex L n) (u L) (v L) a := by
  obtain ⟨a,ha,hb⟩ := direction (L := L) n
  have h1 : B (ex L n) (v L 0) (Y (v L)) (Y (v L)) = 2 := by rw [byy];norm_num [rhs]
  have h2 : B (ex L n) (v L 0) (Y (v L)) (Z (v L)) = -2 := by rw [byz];norm_num [rhs]
  have h3 : B (ex L n) (v L 0) (Z (v L)) (Z (v L)) = 2 := by rw [bzz];norm_num [rhs]
  have he : axis (ex L n) (v L 0) (Y (v L)) (Z (v L)) = (-2:L) • (Y (v L) + Z (v L)) := by
    rw [axis,h1,h2,smul_add,neg_smul,neg_smul,sub_eq_add_neg]
  refine ⟨a,⟨⟨frame L,hom n,?_,?_,nodes n,?_,?_,?_,?_⟩,h1,h2,h3,cubic n,ha,hb⟩⟩
  · intro i
    refine ⟨val n i,?_⟩
    rw [gradient,show u L 0 = 1 from rfl,one_smul]
  · intro i;rw [gradient];exact one_ne_zero
  · rw [h1];norm_num
  · rw [h2];norm_num
  · rw [he,yx,zx];norm_num;exact one_ne_zero
  · rw [he,T,dir_scale,dir_scale,dir_scale,dir_const,dir_const,dir_const,map_mul,eval_C,map_mul,eval_C,
      map_mul,eval_C]
    have hn : (-2:L) ≠ 0 := by norm_num
    exact mul_ne_zero hn (mul_ne_zero hn (mul_ne_zero hn (cubic n)))

lemma seed (L : Type) [Field L] [CharZero L] (d : ℕ) (hd : 4 ≤ d) :
    ∃ (c : Monom4 d → L) (u : V L) (v : Points L) (a : Monom4 d), Seed (raw c) u v a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨a,ha⟩ := make L n
  refine ⟨fun i => coeff (monom4Exp i) (ex L n),u L,v L,a,?_⟩
  rw [show raw (d := n+4) (fun i => coeff (monom4Exp i) (ex L n)) = ex L n from form_eq _ (hom n)]
  exact ha
end Mark.Ex
end

noncomputable section
namespace Mark
open Tri MvPolynomial OMA.S_mo_330708
variable {k L : Type} [Field k] [Field L] {d : ℕ}
abbrev RingOf (k : Type) [Field k] (d : ℕ) := SystemRing (Monom4 d) I k
def U : V (RingOf k d) := Fin.cases 1 (fun l => dep (some (l,0)))
def W (i : Fin 3) : V (RingOf k d) := Fin.cases 1 (fun l => dep (some (l,i.succ)))
def coeffs (a : Monom4 d) : Monom4 d → RingOf k d := cl a none
def form (k : Type) [Field k] (a : Monom4 d) : P (RingOf k d) := raw (coeffs a)
def sys (k : Type) [Field k] (a : Monom4 d) := eqn (form k a) U W
lemma u0 : (U (k := k) (d := d)) 0 = 1 := rfl
lemma w0 (i) : W (k := k) (d := d) i 0 = 1 := rfl

lemma map_form (a : Monom4 d) (f : RingOf k d →+* L) :
    (MvPolynomial.map f (form k a)).IsHomogeneous d := by
  rw [form,raw_map]
  apply IsHomogeneous.sum
  intro i _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_four]
  exact i.property

lemma clear (a : Monom4 d) (i) : Tri.erase a (sys k a i) = sys k a i := by
  let r : RingOf k d →+* RingOf k d := (Tri.erase a).toRingHom
  have hx (j : I) : r (dep j) = dep j := by simp [r,Tri.erase,dep]
  have hu : r ∘ U = U := by
    funext i
    cases i using Fin.cases
    · exact map_one r
    · exact hx _
  have hv : pts r W = W := by
    funext i j
    cases j using Fin.cases
    · exact map_one r
    · exact hx _
  have hc (i) : r (coeffs a i) = coeffs a i := by
    by_cases h : i = a
    · simp only [coeffs,cl,if_pos h];exact hx _
    · simp [coeffs,cl,h,r,Tri.erase,free]
  have hF : MvPolynomial.map r (form k a) = form k a := by simp [form,raw,map_sum,map_monomial,hc]
  exact (meqn r (form k a) U W i).trans (by rw [hu,hv,hF];rfl)

lemma start (k : Type) [Field k] [CharZero k] (d : ℕ) (hd : 4 ≤ d) :
    ∃ (a : Monom4 d) (r : RingOf k d →+* k), r (free a) = 0 ∧
      Seed (MvPolynomial.map r (form k a)) (r ∘ U) (pts r W) a := by
  obtain ⟨c,u,v,a,h⟩ := Ex.seed k d hd
  let x : I → k
    | none => c a
    | some (l,i) => Fin.cases (u l.succ) (fun j => v j l.succ) i
  let r : RingOf k d →+* k := eval (Sum.elim (fun i => if i = a then 0 else c i) x)
  have hx (j : I) : r (dep j) = x j := by simp [r,dep]
  have hc : r ∘ coeffs a = c := by
    funext i
    by_cases hi : i = a
    · subst i;exact (show r (coeffs a a) = c a by rw [coeffs,cl,if_pos rfl,hx])
    · simp [r,coeffs,cl,free,hi]
  have hu : r ∘ U = u := by
    funext i
    cases i using Fin.cases with
    | zero => exact (map_one r).trans h.hu.symm
    | succ l => exact hx (some (l,0))
  have hv : pts r W = v := by
    funext i j
    cases j using Fin.cases with
    | zero => exact (map_one r).trans (h.hv i).symm
    | succ l => exact hx (some (l,i.succ))
  refine ⟨a,r,by simp [r,free],?_⟩
  rw [form,raw_map,hc,hu,hv]
  exact h

lemma seed_zero {a : Monom4 d} {r : RingOf k d →+* k}
    (h : Seed (MvPolynomial.map r (form k a)) (r ∘ U) (pts r W) a) (i) :
    r (sys k a i) = 0 := by
  rw [sys,meqn]
  rcases i with _|⟨i,j⟩
  · exact h.critical
  have he (x) (hx : (r ∘ U) ⬝ᵥ x = 0) :
      eval (pts r W i) (dir x (MvPolynomial.map r (form k a))) = 0 := by
    rw [evdir]
    change x ⬝ᵥ normal _ _ = 0
    rw [(h.touch i).2,dotProduct_smul,dotProduct_comm,hx,smul_zero]
  fin_cases j
  · exact h.onP i
  · exact (h.touch i).1
  · exact he _ h.Yzero
  · exact he _ h.Zzero

lemma dep_zero {f : RingOf k d →+* L} (D : Move f)
    (hu : D.val ∘ U = 0) (hv : ∀ i, D.val ∘ W i = 0) (j : J) :
    D.val (dep (some j)) = 0 := by
  obtain ⟨l,i⟩ := j
  cases i using Fin.cases with
  | zero => exact congrFun hu l.succ
  | succ i => exact congrFun (hv i) l.succ
end Mark
end

noncomputable section
namespace Mark
open Tri MvPolynomial OMA.S_mo_330708 Matrix
variable {k : Type} [Field k] {d : ℕ}
def shift (r : RingOf k d →+* k) (w : I → k) : Move r where
  val := {
    toFun := fun p => ∑ j, r (pderiv (Sum.inr j) p) * w j
    map_zero' := by simp
    map_add' := by intros;simp [add_mul,Finset.sum_add_distrib] }
  mul := by
    intro p q
    change (∑ j, r (pderiv (Sum.inr j) (p*q)) * w j) = r p * (∑ j, r (pderiv (Sum.inr j) q) * w j) + r q * (∑ j, r (pderiv (Sum.inr j) p) * w j)
    simp only [pderiv_mul,map_add,map_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

variable (r : RingOf k d →+* k) (w : I → k)
lemma shift_dep (i : I) : (shift r w).val (dep i) = w i := by
  change ∑ j, r (pderiv (Sum.inr j) (dep i)) * w j = w i
  rw [Finset.sum_eq_single i]
  · simp [dep]
  · intro j _ hj;simp [dep,hj.symm]
  · simp

lemma shift_form (a : Monom4 d) :
    (shift r w).pol (form k a) = C (w none) * mono a := by
  have hc (i) : ((shift r w).val ∘ coeffs a) i = if i = a then w none else 0 := by
    by_cases hi : i = a
    · simp [coeffs,cl,hi,shift_dep]
    · simp [coeffs,cl,hi,free,shift]
  rw [form,Move.form,raw,Finset.sum_eq_single a]
  · rw [hc,if_pos rfl,mono,C_mul_monomial,mul_one]
  · intro i _ hi;rw [hc,if_neg hi,map_zero]
  · simp

lemma seed_regular [CharZero k] {a : Monom4 d}
    (h : Seed (MvPolynomial.map r (form k a)) (r ∘ U) (pts r W) a) :
    r (jac (sys k a)).det ≠ 0 := by
  rw [RingHom.map_det,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  have hz (x : I → k) (hx : (r.mapMatrix (jac (sys k a))).mulVec x = 0) : x = 0 := by
    obtain ⟨ht,hu,hv⟩ := (shift r x).fold h u0 w0 (fun i => congrFun hx i) _ (shift_form r x a)
    funext i
    cases i with
    | none => exact ht
    | some j => exact (shift_dep r x (some j)).symm.trans (dep_zero _ hu hv j)
  intro x y he
  exact sub_eq_zero.mp (hz (x-y) (by rw [mulVec_sub,he,sub_self]))
end Mark
end

noncomputable section
namespace Mark
open Tri MvPolynomial OMA.S_mo_330708
variable {k : Type} [Field k] {d : ℕ}
lemma generic {a : Monom4 d} {r : RingOf k d →+* k}
    (h : Seed (MvPolynomial.map r (form k a)) (r ∘ U) (pts r W) a)
    (M : Type) [Field M] [Algebra k M] (g : RingOf k d →ₐ[k] M)
    (hg : ∀ i, g (sys k a i) = if i = none then g (free a) else 0)
    (hz : g (free a) ≠ 0) (hn : ∀ t, r t ≠ 0 → g t ≠ 0)
    (D : Derivation k M M) (hc : ∀ i, D (g (cl a none i)) = 0) (p : RingOf k d) :
    D (g p) = 0 := by
  let f := g.toRingHom
  let b : Move f := {
    val := D.toLinearMap.toAddMonoidHom.comp g.toRingHom.toAddMonoidHom
    mul := by
      intro x y
      change D (g (x*y)) = g x * D (g y) + g y * D (g x)
      rw [map_mul,Derivation.leibniz];rfl }
  have hr (i l) : g (rows (form k a) U W i l) = 0 := hg (some (i,l))
  have H := good_transfer r f hn (form k a) U W u0 w0 h.toGood (map_form a f) hr
  have hQ : b.pol (form k a) = 0 := by
    rw [form,Move.form]
    have he : b.val ∘ coeffs a = 0 := funext hc
    rw [he]
    simp [raw]
  have hm := b.motion H u0 w0 (fun i l => (congrArg D (hr i l)).trans (map_zero D))
    (fun _ => by rw [hQ,map_zero])
  have hw (i) : b.val ∘ W i = 0 := by
    apply hm.flat hQ
    by_cases he : i = 0
    · subst i
      rw [← md]
      exact (hg none).trans_ne hz
    exact H.node i he
  have hd (j : I) : D (g (dep j)) = 0 := by
    cases j with
    | none => simpa only [cl,if_true] using hc a
    | some j => exact dep_zero b hm.fix hw j
  have hl (q : RingOf k d) (he : Tri.erase a q = q) : D (g q) = 0 := by
    rw [← he]
    clear he
    induction q using MvPolynomial.induction_on with
    | C x => simp [Tri.erase,show ∀ y, g (C y) = algebraMap k M y from g.commutes,D.map_algebraMap]
    | add p q hp hq => simp only [map_add,hp,hq,add_zero]
    | mul_X p i hp =>
      have hX : D (g (Tri.erase a (X i))) = 0 := by
        rcases i with i|i
        · by_cases hi : i = a
          · simp [Tri.erase,hi]
          · simpa [cl,hi,free,Tri.erase] using hc i
        · simpa [Tri.erase,dep] using hd i
      rw [map_mul,map_mul,Derivation.leibniz,hp,hX,smul_zero,smul_zero,zero_add]
  have ha : D (g (free a)) = 0 := by
    rw [← show g (sys k a none) = g (free a) from hg none]
    exact hl _ (clear a _)
  induction p using MvPolynomial.induction_on with
  | C x => exact (congrArg D (g.commutes x)).trans (D.map_algebraMap x)
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X p i hp =>
    have hX : D (g (X i)) = 0 := by
      rcases i with i|i
      · by_cases hi : i = a
        · subst i;exact ha
        · simpa [cl,hi,free] using hc i
      · exact hd i
    rw [map_mul,Derivation.leibniz,hp,hX,smul_zero,smul_zero,zero_add]
end Mark
end

noncomputable section
namespace Mark
open MvPolynomial OMA.S_mo_330708
variable {k A L : Type} [Field k] [CommRing A] [Algebra k A] [Field L] {d : ℕ}

lemma base (a : Monom4 d) (q : RingOf k d →ₐ[k] A) (z : A →+* L) :
    MvPolynomial.map z (raw (q ∘ coeffs a)) =
      MvPolynomial.map (z.comp q.toRingHom) (form k a) := by
  rw [form,raw_map,raw_map];rfl

lemma survives {a : Monom4 d} {r : RingOf k d →+* k}
    (h : Seed (MvPolynomial.map r (form k a)) (r ∘ U) (pts r W) a)
    (q : RingOf k d →ₐ[k] A) (z : A →+* L) (hn : ∀ t, r t ≠ 0 → z (q t) ≠ 0)
    (he : ∀ i, i ≠ none → q (sys k a i) = 0) :
    Good d (MvPolynomial.map z (raw (q ∘ coeffs a))) (z ∘ q ∘ U)
      (fun i => z ∘ q ∘ W i) := by
  rw [base]
  exact good_transfer r (z.comp q.toRingHom) hn _ _ _ u0 w0 h.toGood (map_form a _) (fun i l =>
    (congrArg z (he (some (i,l)) (by simp))).trans (map_zero z))

lemma normal_map (F : P A) (p : V A) (z : A →+* L) (i) :
    z (normal F p i) = normal (MvPolynomial.map z F) (z ∘ p) i := by
  rw [normal,map_eval,← pderiv_map];rfl
end Mark
open Mark OMA.S_mo_330708 OMA.R_mo_330708_R1_H4_R1_H1_R1 MvPolynomial

theorem OMA.solution : OMA.R_mo_330708_R1_H4_R1_H1_R1.H1 := by
  intro k _ _ d hd
  let K := GenericSurfaceField k d
  let E := AlgebraicClosure K
  obtain ⟨a,r,h0,h⟩ := start k d hd
  obtain ⟨A,_,_,_,f,p,q,hf,hc,hp,hne,hi,he,hs⟩ :=
    Tri.solve_family _ (coeff_basis k d).1 a none (sys k a) r (seed_zero h)
      (seed_regular r h) h0 (Mark.clear a) (generic h)
  let c := q ∘ Mark.coeffs a
  let F := raw c
  let u := q ∘ U
  let v := fun i => q ∘ W i
  let m := fun i => normal F (v i) 0
  have hn (t) (ht : r t ≠ 0) : f (q t) ≠ 0 := by
    let z := (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p)
    have hk : RingHom.ker z = p := by
      ext x
      rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
        Ideal.Quotient.eq_zero_iff_mem]
    intro hz
    exact (hs _ z hk).2 t ht (by rw [(map_eq_zero_iff _ hf).mp hz,map_zero])
  have hg := survives h q f.toRingHom hn he
  refine ⟨A,inferInstance,inferInstance,inferInstance,f,p,c,a,u,v,m,hf,hc,hp,hne,hi,
    map_one q,fun _ => map_one q,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_⟩
    · apply hf
      rw [map_zero]
      exact (f.toRingHom.map_dotProduct u (v i)).trans (hg.onP i)
    · apply hf
      rw [map_zero]
      exact (map_eval f.toRingHom (v i) F).trans (hg.touch i).1
    · intro l
      apply hf
      rw [map_mul]
      have h1 := normal_map F (v i) f.toRingHom l
      have h2 := normal_map F (v i) f.toRingHom 0
      exact h1.trans ((congrFun (hg.touch i).2 l).trans (congrArg (· * f (u l)) h2.symm))
  · intro L _ z hz
    have : CharZero L := by
      let e := z.comp (algebraMap k A)
      refine ⟨fun a b h => Nat.cast_injective (R := k) (e.injective ?_)⟩
      rw [map_natCast,map_natCast,h]
    obtain ⟨h1,h2⟩ := hs L z hz
    have H := survives h q z h2 he
    have hb (i) : z (m i) ≠ 0 := (normal_map F (v i) z 0).trans_ne (H.reg i)
    have ht : disc (MvPolynomial.map z F) (z ∘ v 0) (Y (fun i => z ∘ v i)) (Z (fun i => z ∘ v i)) = 0 := by
      change disc (MvPolynomial.map z (raw (q ∘ Mark.coeffs a))) _ _ _ = 0
      rw [base]
      exact (md (z.comp q.toRingHom) (form k a) W 0).symm.trans (h1 none)
    exact ⟨H.inj,H.scaled (z ∘ m) hb,H.weighted ht,2,H.kind⟩
end

